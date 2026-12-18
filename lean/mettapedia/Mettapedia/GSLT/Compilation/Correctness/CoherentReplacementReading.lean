module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementActions

/-!
# Interpreting into the installed declarations

The replacement constructs templates over the list of rewritten declarations.
The installed list can have different positions if a repeated declaration was
shared. Locate each actual target operator there. The arity action and the
selected rule action both continue to use the original replacement plan.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Term DerivedSigMor SigMor)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open CompilationMorphisms (RealizesAction)
open ReplacementInterpretations (Image)
open AuthoredStages (Stage)
open AuthoredStages.Structural (Event)

variable {r t : List GrammarRule} {old new : GrammarRule}

/-- Structural checks only. The receiver can reorder or share entries.
The last check allows reuse of the plan's original arity table. -/
structure Layout (r t : List GrammarRule) (old new : GrammarRule) : Prop where
  selected : ∀ i : Fin r.length, (r.get i).label = old.label → r.get i = old
  present : (old.label, old.params.length) ∈ declaredArities r
  fresh : ∀ x ∈ r, x.label = new.label → x.label = old.label
  source : consistent r
  installed : replaceRules r old new ⊆ t
  covered : ∀ x ∈ t, (x.label,x.params.length) ∈ declaredArities (replaceRules r old new)

def check (r t : List GrammarRule) (old new : GrammarRule) : Bool :=
  decide (∀ i : Fin r.length, (r.get i).label = old.label → r.get i = old) &&
  decide ((old.label, old.params.length) ∈ declaredArities r) &&
  decide (∀ x ∈ r, x.label = new.label → x.label = old.label) &&
  consistent r && (replaceRules r old new).all t.contains &&
  t.all fun x => (declaredArities (replaceRules r old new)).contains (x.label,x.params.length)

theorem check_iff : check r t old new ↔ Layout r t old new := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨⟨⟨⟨⟨s,p⟩,f⟩,c⟩,i⟩,a⟩ => ⟨s,p,f,c,fun _ => i _,a⟩,
    fun h => ⟨⟨⟨⟨⟨h.selected,h.present⟩,h.fresh⟩,h.source⟩,fun _ hx => h.installed hx⟩,h.covered⟩⟩

namespace Layout

variable (L : Layout r t old new) (plan : Image old new)

include L in
theorem receiver : Declares t (declaredArities (replaceRules r old new)) := by
  intro x hx n
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (L.covered x hx)
  obtain ⟨label,len⟩ := Prod.mk.inj eq
  rw [← label, ← len]
  exact target L.fresh L.source y hy n

def index (installed : r ⊆ t) (i : Fin r.length) : Fin t.length :=
  ⟨t.idxOf (r.get i), List.idxOf_lt_length_of_mem (installed (List.get_mem _ i))⟩

theorem indexed (installed : r ⊆ t) (i : Fin r.length) :
    t.get (index installed i) = r.get i :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (installed (List.get_mem _ i)))

abbrev inclusion (installed : r ⊆ t) := importSigMor r t (index installed) (indexed installed)

private theorem cast {a : List (String × Nat)} (h : Declares t a) {s z : ValueSort}
    (e : s = z) (o : TypedOp t s) :
    h.operator (castOpSort (S := typedSignature t) e o) = h.operator o := by
  subst z
  rfl

theorem reindex {a : List (String × Nat)} (installed : r ⊆ t)
    (src : Declares r a) (tgt : Declares t a) :
    OnGenerators src tgt (inclusion installed).toDerived (DerivedSigMor.ident _) := by
  apply OnGenerators.strict _ _ (inclusion installed) (SigMor.ident _)
  intro _ op
  cases op with
  | ctor i slots ok =>
    dsimp only [inclusion, importSigMor]
    erw [cast]
    simp [Declares.operator]
    exact congrArg GrammarRule.label (indexed installed i)
  | coll | lam | mlam | subst => rfl

def interpretation : SourceInterpretation r t (replacementSourceArities r old new)
    (declaredArities (replaceRules r old new)) :=
  let I := SourceInterpretation.ofReplacement r old new plan L.selected L.present L.fresh
  { I with typed := I.typed.comp (inclusion L.installed).toDerived }

theorem generators :
    OnGenerators ((source_iff L.fresh).mpr L.source) L.receiver
      (L.interpretation plan).typed (L.interpretation plan).erased := by
  have square := (OnGenerators.ofReplacement plan L.selected L.present L.fresh L.source).comp
    (reindex L.installed _ L.receiver)
  rw [DerivedSigMor.comp_ident] at square
  exact square

theorem executable : RealizesAction (L.interpretation plan).erased plan.action :=
  realizes plan L.present L.fresh

theorem atTerm {v : String → ValueSort} {Γ : List ValueSort} {s : ValueSort}
    (x : Term (Scoped r v) Γ s) :
    let I := L.interpretation plan
    pattern (v := v) (act I.typed x) = term plan.action (pattern x) ∧
      I.applyPattern (pattern x) = .ok (pattern (v := v) (act I.typed x)) := by
  let real := (L.executable plan).toRealizesPattern
  exact ⟨(L.generators plan).readback real x, (L.generators plan).applyErased_eq real x⟩

open AuthoredStages.HeadRule (Specification Checked)

/-- The target signature is the actual grammar of the receiving stage.
The check used for the proof table also supplies the executable event. -/
theorem operation {A B : Stage} (layout : Layout A.definition.terms B.definition.terms old new)
    (spec : Specification) (images : spec.images = plan.action) (checked : Checked A B spec)
    {v : String → ValueSort} {Γ Δ : List ValueSort} {s z : ValueSort}
    {x : Term (Scoped A.definition.terms v) Γ s} {y : Term (Scoped A.definition.terms v) Δ z}
    (e : Firing A) (first : e.val.start = pattern x) (last : e.val.finish = pattern y) :
    let I := layout.interpretation plan
    let out := (sent checked e).val
    spec.event B.definition e.val = some out ∧ Event.program B out ∧
      (out.start, out.finish) =
        (pattern (v := v) (act I.typed x), pattern (v := v) (act I.typed y)) ∧
      I.applyPattern e.val.start = .ok out.start ∧ I.applyPattern e.val.finish = .ok out.finish :=
  operation_readback (I := layout.interpretation plan) (layout.generators plan)
    (images.symm ▸ layout.executable plan) checked e first last

end Layout

section Reader

open Mettapedia.GSLT.LanguageDef.ModuleSource (Value Item Decl LabelKind termRules
  elaborateReplacement recheck mapM_specItem_mem)
open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport
  (checkTermLabelsCoherent checkTermLabelsCoherent_iff TermLabelsCoherent raw_term_member)
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
  (specItem elaborateReplacement_meets_spec)

variable {v result : Value} {row : LanguageDef.ModuleSource.Replacement}
  {mapped : List Item} {plan : Image old row.rule}

private theorem rechecked (ok : recheck mapped = .ok result.entries) :
    LanguageDef.ModuleAlgebra.Valid mapped.toFinset ∧
      ∀ x, x ∈ result.entries ↔ x ∈ mapped := by
  unfold recheck at ok
  split at ok
  · rename_i ys checked
    have same := Except.ok.inj ok
    subst ys
    refine ⟨(LanguageDef.ModuleAlgebra.orderedCheck_isSome_iff _).mp
      (Option.isSome_iff_exists.mpr ⟨_,checked⟩), fun x => ?_⟩
    rw [← List.mem_toFinset, ← List.mem_toFinset,
      LanguageDef.ModuleAlgebra.orderedCheck_toFinset _ _ checked]
  · cases ok

private theorem original {xs ys : List Item} (all : xs.mapM (specItem plan row) = some ys)
    {y : Item} (member : y ∈ ys) : ∃ x ∈ xs, specItem plan row x = some y := by
  have pairs := List.mapM_eq_some_iff_forall₂.mp all
  clear all
  induction pairs with
  | nil => cases member
  | cons pair _ ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨_,List.mem_cons_self,pair⟩
    · obtain ⟨x,hx,eq⟩ := ih rest
      exact ⟨x,List.mem_cons_of_mem _ hx,eq⟩

private abbrev changed (old new x : GrammarRule) :=
  if x.label == old.label then renameUnitInAlgebra old.label new.label new
  else renameUnitInAlgebra old.label new.label x

private theorem forward (labels : TermLabelsCoherent v) (name : old.label = row.old)
    (pairs : v.entries.mapM (specItem plan row) = some mapped)
    (x : GrammarRule) (hx : x ∈ termRules v.entries) :
    ∃ y ∈ mapped, y.label = (.term,(changed old row.rule x).label) ∧
      y.body = .term (changed old row.rule x) := by
  obtain ⟨item,member,body⟩ := (raw_term_member "" v x).mp hx
  obtain ⟨y,hy,step⟩ := mapM_specItem_mem pairs member
  have key := labels item member x body
  refine ⟨y,hy,?_⟩
  by_cases same : x.label = old.label
  · simp only [specItem,key,same,name,↓reduceIte,Option.some.injEq] at step
    subst y
    simp [changed,same,name,renameUnitInAlgebra]
  · simp only [specItem,key,Prod.mk.injEq,← name,same,and_false,↓reduceIte,body,
      Option.some.injEq] at step
    subst y
    simp [changed,same,renameUnitInAlgebra]

private theorem backward (labels : TermLabelsCoherent v) (name : old.label = row.old)
    (member : old ∈ termRules v.entries)
    (pairs : v.entries.mapM (specItem plan row) = some mapped)
    {y : Item} (hy : y ∈ mapped) {x : GrammarRule} (body : y.body = .term x) :
    x ∈ replaceRules (termRules v.entries) old row.rule := by
  obtain ⟨entry,hin,step⟩ := original pairs hy
  change x ∈ (termRules v.entries).map (changed old row.rule)
  unfold specItem at step
  split at step
  · have eq := Option.some.inj step
    subst y
    cases body
    exact List.mem_map.mpr ⟨old,member,by simp [changed,name]⟩
  · rename_i other
    cases originalBody : entry.body with
    | sort =>
      simp only [originalBody, Option.some.injEq] at step
      subst y
      rw [originalBody] at body
      cases body
    | term rule =>
      simp only [originalBody, Option.some.injEq] at step
      subst y
      cases body
      have different : rule.label ≠ old.label :=
        fun eq => other ((labels entry hin _ originalBody).trans (congrArg
          (fun n => (LabelKind.term,n)) (eq.trans name)))
      exact List.mem_map.mpr ⟨rule,(raw_term_member "" v _).mpr ⟨_,hin,originalBody⟩,by
        simp only [changed,beq_iff_eq,different,↓reduceIte,← name]⟩
    | equation | rewrite =>
      simp only [originalBody, Option.map_eq_some_iff] at step
      obtain ⟨_,_,rfl⟩ := step
      cases body

private theorem source_consistent (labels : TermLabelsCoherent v) (name : old.label = row.old)
    (selected : ∀ i : Fin (termRules v.entries).length,
      ((termRules v.entries).get i).label = old.label → (termRules v.entries).get i = old)
    (pairs : v.entries.mapM (specItem plan row) = some mapped)
    (valid : LanguageDef.ModuleAlgebra.Valid mapped.toFinset) : consistent (termRules v.entries) := by
  simp only [consistent,List.all_eq_true,decide_eq_true_eq]
  intro x hx y hy same
  by_cases replaced : y.label = old.label
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy
    subst x y
    rw [selected i (same.trans replaced),selected j replaced]
  · obtain ⟨left,hl,keyL,bodyL⟩ := forward labels name pairs x hx
    obtain ⟨right,hr,keyR,bodyR⟩ := forward labels name pairs y hy
    simp only [changed,beq_iff_eq,same,replaced,↓reduceIte,renameUnitInAlgebra] at keyL keyR bodyL bodyR
    have eq := valid left (List.mem_toFinset.mpr hl) right (List.mem_toFinset.mpr hr)
      (.inr (keyL.trans keyR.symm))
    subst right
    exact congrArg (fun z => z.params.length) (Decl.term.inj (bodyL.symm.trans bodyR))

/-- Invert the live producer. The inputs checked here concern only the
labels of the source declarations. Successful rechecking supplies the
single-arity property, even if a declaration occurs more than once. -/
theorem from_reader (accepted : elaborateReplacement v row = .ok result)
    (keys : checkTermLabelsCoherent v) :
    ∃ (old : GrammarRule) (plan : Image old row.rule),
      old.label = row.old ∧ buildReplacementPlan old row.rule = some plan ∧
      Layout (termRules v.entries) (termRules result.entries) old row.rule := by
  have labels := (checkTermLabelsCoherent_iff v).mp keys
  obtain ⟨entry,old,plan,mapped,found,body,name,_,_,pairs,checked,_⟩ :=
    elaborateReplacement_meets_spec v row accepted
  have member : old ∈ termRules v.entries :=
    (raw_term_member "" v _).mpr ⟨entry,List.mem_of_find?_eq_some found,body⟩
  obtain ⟨valid,mem⟩ := rechecked (result := result) checked
  unfold elaborateReplacement at accepted
  split at accepted
  · cases accepted
  rename_i e he
  have eq := Option.some.inj (found.symm.trans he)
  subst e
  split at accepted
  swap
  · cases accepted
  rename_i rule hr
  have eq := Decl.term.inj (body.symm.trans hr)
  subst rule
  simp only [ite_eq_left name] at accepted
  have selected : ∀ i : Fin (termRules v.entries).length,
      ((termRules v.entries).get i).label = old.label → (termRules v.entries).get i = old := by
    by_contra absent
    rw [dite_eq_right absent] at accepted
    cases accepted
  rw [dite_eq_left selected] at accepted
  have fresh : ∀ x ∈ termRules v.entries, x.label = row.rule.label → x.label = old.label := by
    by_contra occupied
    rw [dite_eq_right occupied] at accepted
    cases accepted
  refine ⟨old,plan,name,buildReplacementPlan_complete plan,selected,
    List.mem_map.mpr ⟨old,member,rfl⟩,fresh,source_consistent labels name selected pairs valid,?_,?_⟩
  · intro x hx
    obtain ⟨rule,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy,_,out⟩ := forward labels name pairs rule hr
    exact (raw_term_member "" result _).mpr ⟨y,(mem y).mpr hy,out⟩
  · intro x hx
    obtain ⟨y,hy,out⟩ := (raw_term_member "" result _).mp hx
    exact List.mem_map.mpr ⟨x,backward labels name member pairs ((mem y).mp hy) out,rfl⟩

/-- One plan recovered from the authored edit works for every free-name
typing, ambient context and result sort, in the rechecked target grammar. -/
theorem reader_readback (accepted : elaborateReplacement v row = .ok result)
    (keys : checkTermLabelsCoherent v) :
    ∃ (old : GrammarRule) (plan : Image old row.rule)
      (layout : Layout (termRules v.entries) (termRules result.entries) old row.rule),
      old.label = row.old ∧ buildReplacementPlan old row.rule = some plan ∧
      ∀ {env : String → ValueSort} {Γ : List ValueSort} {s : ValueSort}
        (x : Term (Scoped (termRules v.entries) env) Γ s),
        let I := layout.interpretation plan
        pattern (v := env) (act I.typed x) = term plan.action (pattern x) ∧
          I.applyPattern (pattern x) = .ok (pattern (v := env) (act I.typed x)) := by
  obtain ⟨selectedRule,chosen,label,seen,layout⟩ := from_reader accepted keys
  exact ⟨selectedRule,chosen,layout,label,seen,fun {_ _ _} x => layout.atTerm chosen x⟩

end Reader

#print axioms check_iff
#print axioms Layout.generators
#print axioms Layout.atTerm
#print axioms Layout.operation
#print axioms from_reader
#print axioms reader_readback

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement
