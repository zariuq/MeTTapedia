module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentActions

/-!
# Coherence of constructor replacement

Erasing a slot preserves its position. This suffices for arbitrary typed
tuples of positions, including the empty tuple. The named permutation
and the binary collection plan use the same positions on the two sides
of the signature square.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Signature SigMor Term Args MetaArity DerivedSigMor
  withMetas castArgsArity mapArities mapArity mapVar ContextualAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation

variable {r t : List GrammarRule} {a b : List (String × Nat)}
  {old new : GrammarRule}

namespace Replacement

section Templates

variable {S T : Signature} {M N : List (MetaArity S)} {s : S.Srt}

private theorem cast_slots (e : M = N) (x : Term (withMetas S M) [] s) :
    HEq (castTemplateSlots (S := S) e x) x := by
  subst N
  rfl

private theorem map_slots (g : DerivedSigMor S T) (e : M = N) (x : Term (withMetas S M) [] s) :
    HEq (g.mapTemplate (castTemplateSlots (S := S) e x)) (g.mapTemplate x) := by
  subst N
  rfl

private theorem map_sort (g : DerivedSigMor S T) {z : S.Srt}
    (e : s = z) (x : Term (withMetas S M) [] s) :
    HEq (g.mapTemplate (castTermSort (S := withMetas S M) e x)) (g.mapTemplate x) := by
  subst z
  rfl

private theorem cast_args (e : M = N) (xs : Args S M []) :
    HEq (castArgsArity (T := S) e xs) xs := by
  subst N
  rfl

private theorem empty_args (e : M = []) (x y : Args S M []) : x = y := by
  subst M
  cases x
  cases y
  rfl

private theorem probe_slot (i : Fin M.length) (flat : (M.get i).1 = []) :
    DerivedSigMor.probe (metaSlotTerm (U := S) i flat rfl) =
      .op (.inr (.mk i)) (castArgsArity (T := signature S M.get)
        (by change [] = (M.get i).1.map fun u => ([],u); rw [flat]; rfl) .nil) := by
  simp only [metaSlotTerm, castTermSort, DerivedSigMor.probe, DerivedSigMor.fill,
    DerivedSigMor.relabel, ContextualAssignment.instantiate, DerivedSigMor.apply_generic]
  exact congrArg (Term.op (S := signature S M.get) (.inr (.mk i)))
    (empty_args (by rw [flat]; rfl) _ _)

private theorem abstract_slot (i : Fin M.length) {m : MetaArity S} (e : M.get i = m)
    (flat : (M.get i).1 = []) {z : S.Srt} (sort : (M.get i).2 = z)
    (xs : Args (withMetas S M) (m.1.map fun u => ([],u)) []) :
    HEq (DerivedSigMor.Positions.call i e xs) (metaSlotTerm (U := S) i flat sort) := by
  subst m z
  unfold metaSlotTerm
  have unique := empty_args (S := withMetas S M) (by rw [flat]; rfl) xs
    (castArgsArity (T := withMetas S M) (by rw [flat]; rfl) .nil)
  rw [unique]
  rfl

private theorem slot_choice (i : Fin M.length) (flat : (M.get i).1 = [])
    (sort : (M.get i).2 = s) (j : Fin N.length) (flat' : (N.get j).1 = [])
    (sort' : (N.get j).2 = s) (eq : M = N) (same : i.val = j.val) :
    HEq (metaSlotTerm (U := S) i flat sort) (metaSlotTerm (U := S) j flat' sort') := by
  subst N
  cases Fin.ext same
  rfl

private theorem abstract_cast {V : Type} {d : V → MetaArity S} {K : List (MetaArity S)}
    (p : DerivedSigMor.Positions d K) (e : M = N) (xs : Args (signature S d) M []) :
    HEq (p.abstractArgs (castArgsArity (T := signature S d) e xs)) (p.abstractArgs xs) := by
  subst N
  rfl

private theorem map_operator (g : SigMor S T) (op : S.Op s)
    (xs : Args (withMetas S M) (S.arity op) []) :
    g.toDerived.mapTemplate (Term.op (S := withMetas S M) (.inl op) xs) =
      .op (.inl (g.opMap op))
        (castArgsArity (T := withMetas T (mapArities g.sortMap M))
          (g.carriesArity op).symm (g.toDerived.mapTemplates xs)) := by
  have probe : DerivedSigMor.probe (Term.op (S := withMetas S M) (.inl op) xs) =
      Term.op (S := signature S M.get) (.inl op) (DerivedSigMor.probeArgs xs) := rfl
  unfold DerivedSigMor.mapTemplate
  rw [probe, g.mapTerm_toDerived, DerivedSigMor.Positions.abstractTerm]
  apply congrArg (Term.op (S := withMetas T (mapArities g.sortMap M)) (.inl (g.opMap op)))
  exact eq_of_heq ((abstract_cast _ _ _).trans (cast_args _ _).symm)

end Templates

variable (q : Declares t b)

private theorem shape (xs : List ValueSort) {n : Nat} (e : xs.length = n) :
    mapArities (fun _ : ValueSort => ()) (xs.map fun s => ([],s)) =
      List.replicate n ([],()) := by
  subst n
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons ([],())) ih

private theorem flat_slot {ss : List (typedSignature t).Srt} {n : Nat} (e : ss.length = n)
    (i : Fin ss.length) (j : Fin n) (eq : i.val = j.val) :
    HEq (q.forget.toDerived.mapTemplate (flatSlot (U := typedSignature t) (slots := ss) i))
      (unitSlot (declared := b) j) := by
  let M : List (MetaArity (typedSignature t)) := ss.map fun s => ([],s)
  let k : Fin M.length := ⟨i.val, by simp [M]⟩
  have flat : (M.get k).1 = [] := by simp [k,M]
  have sort : (M.get k).2 = ss.get i := by simp [k,M]
  let f := q.forget.toDerived
  let p := f.mapped M
  have flat' : ((mapArities f.sortMap M).get (p.slot k)).1 = [] := by
    rw [p.valid]
    change (M.get k).1.map f.sortMap = []
    rw [flat]; rfl
  refine (map_sort f sort (metaSlotTerm (U := typedSignature t) k flat rfl)).trans ?_
  unfold DerivedSigMor.mapTemplate
  erw [probe_slot k flat, DerivedSigMor.mapTerm, DerivedSigMor.Positions.abstractTerm]
  refine (abstract_slot (p.slot k) (p.valid k) flat' (z := ()) rfl _).trans ?_
  have size : mapArities f.sortMap M = List.replicate n ([],()) := shape ss e
  exact slot_choice (S := aritySignature b) (N := List.replicate n ([],())) (s := ())
    (p.slot k) flat' rfl ⟨j.val, by simp⟩ (by simp [List.get_eq_getElem]) rfl size eq

section Congruence

variable {M N xs ys : List (MetaArity (aritySignature b))}

private theorem empty (e : M = N) :
    HEq (Args.nil (S := withMetas (aritySignature b) M) (Γ := []))
      (Args.nil (S := withMetas (aritySignature b) N) (Γ := [])) := by
  subst N
  rfl

private theorem cons (slots : M = N) (types : xs = ys)
    {x : Term (withMetas (aritySignature b) M) [] ()}
    {y : Term (withMetas (aritySignature b) N) [] ()}
    {left : Args (withMetas (aritySignature b) M) xs []}
    {right : Args (withMetas (aritySignature b) N) ys []}
    (head : HEq x y) (tail : HEq left right) :
    HEq (Args.cons (bs := []) x left) (Args.cons (bs := []) y right) := by
  subst N ys
  rw [eq_of_heq head, eq_of_heq tail]

private theorem application (slots : M = N) {x y : ArityOp b} (op : x = y)
    {left : Args (withMetas (aritySignature b) M) (arityOpArity b x) []}
    {right : Args (withMetas (aritySignature b) N) (arityOpArity b y) []}
    (args : HEq left right) :
    HEq (Term.op (S := withMetas (aritySignature b) M) (s := ()) (.inl x) left)
      (Term.op (S := withMetas (aritySignature b) N) (s := ()) (.inl y) right) := by
  subst N y
  rw [eq_of_heq args]

end Congruence

/-- Arbitrary position tuples commute with erasure, even for an empty
tuple or for repeated slots. A replacement reader imposes its own
additional name and permutation checks. -/
theorem positions {ss : List ValueSort} {n : Nat} (e : ss.length = n) :
    ∀ (ts : List ValueSort) (ps : List (Fin ss.length)) (len : ps.length = ts.length)
      (sorts : ∀ j : Fin ts.length,
        ss.get (ps.get ⟨j.val, len.symm ▸ j.isLt⟩) = ts.get j),
      HEq (q.forget.toDerived.mapTemplates (buildPermuteTypedArgs (tgt := t) ts ps len sorts))
        (unitSlotArgs (declared := b) (n := n) (ps.map fun i => ⟨i.val, e ▸ i.isLt⟩))
  | [], [], _, _ => empty (shape ss e)
  | s::ts, i::is, len, sorts => by
    have first : ss.get i = s := sorts ⟨0, Nat.succ_pos _⟩
    have rest : is.length = ts.length := Nat.succ.inj len
    have head := (map_sort q.forget.toDerived first (flatSlot (U := typedSignature t) i)).trans
      (flat_slot q e i ⟨i.val, e ▸ i.isLt⟩ rfl)
    have tail := positions e ts is rest fun j => sorts ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩
    exact cons (shape ss e) (shape ts (by simp [rest])) head tail

private theorem applied {x y : String} {m n : Nat}
    {left : ∀ k, (x,k) ∈ b → m = k} {right : ∀ k, (y,k) ∈ b → n = k}
    (label : x = y) (count : m = n) :
    ArityOp.apply x m left = ArityOp.apply y n right := by
  subst y n
  rfl

/-- The typed and arity templates built from a single plan agree, including
the constructor used to package a pair as a collection. -/
theorem template (plan : ReplacementPlan old new)
    (i : Fin t.length) (label : (t.get i).label = new.label)
    (category : (t.get i).category = new.category) (params : (t.get i).params = new.params)
    {ss : List ValueSort} (source : paramSlots old.params = some ss)
    (ok : ∀ k, (new.label,k) ∈ b → new.params.length = k) :
    HEq (q.forget.toDerived.mapTemplate (replacementTypedTemplate plan i category params source))
      (replacementErasedTemplate plan ok) := by
  cases plan with
  | permute os ns oldOk newOk _ _ _ ps len _ sorts =>
    unfold replacementTypedTemplate replacementErasedTemplate
    refine (map_slots _ _ _).trans <| (map_sort _ _ _).trans ?_
    erw [map_operator]
    refine application (shape os (paramSlots_length oldOk))
      (applied label (paramSlots_length newOk)) ?_
    exact (cast_args _ _).trans <| (positions q (paramSlots_length oldOk) ns ps len sorts).trans
      (cast_args _ _).symm
  | pack k elem name _ _ _ oldOk newOk =>
    unfold replacementTypedTemplate replacementErasedTemplate
    refine (map_slots _ _ _).trans <| (map_sort _ _ _).trans <| HEq.trans ?_ (cast_slots _ _).symm
    erw [map_operator]
    exact application rfl (applied label rfl) HEq.rfl

private theorem kept (i : Fin t.length) (ss : List ValueSort)
    (ok : paramSlots (t.get i).params = some ss) {label : String}
    (same : (t.get i).label = label) (valid : ∀ n, (label,n) ∈ b → ss.length = n) :
    HEq (q.forget.toDerived.mapTemplate
        (strictTemplate (U := typedSignature t) (.ctor i ss ok)))
      (strictTemplate (U := aritySignature b) (s := ()) (.apply label ss.length valid)) := by
  have eq : q.operator (.ctor i ss ok) = .apply label ss.length valid := applied same rfl
  rw [← eq]
  exact q.strict (.ctor i ss ok)

/-- A table can contain several declarations of the same symbol at the
same arity. Only a disagreement in length prevents this erasure. -/
def consistent (rules : List GrammarRule) : Bool :=
  rules.all fun x => rules.all fun y => decide (x.label = y.label → x.params.length = y.params.length)

theorem consistent_iff :
    consistent r ↔ Declares r (declaredArities r) := by
  simp only [consistent, List.all_eq_true, decide_eq_true_eq]
  refine ⟨Declares.of_labels, ?_⟩
  intro table x hx y hy same
  exact (table y hy _).mp (List.mem_map.mpr ⟨x,hx,Prod.ext same rfl⟩)

private theorem listed {x : String × Nat} (h : x ∈ declaredArities r) (old new : GrammarRule) :
    x ∈ replacementSourceArities r old new := by
  unfold replacementSourceArities
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem source_iff (fresh : ∀ x ∈ r, x.label = new.label → x.label = old.label) :
    Declares r (replacementSourceArities r old new) ↔ consistent r := by
  rw [consistent_iff]
  constructor
  · intro table x hx n
    exact ⟨fun h => (table x hx n).mp (listed h _ _), fun eq =>
      List.mem_map.mpr ⟨x,hx,Prod.ext rfl eq.symm⟩⟩
  · intro table x hx n
    unfold replacementSourceArities
    split
    · exact table x hx n
    · rename_i different
      have ne : x.label ≠ new.label :=
        fun eq => different (beq_iff_eq.mpr (eq.symm.trans (fresh _ hx eq)))
      simpa only [List.mem_cons, Prod.mk.injEq, ne, false_and, false_or] using table x hx n

theorem target (fresh : ∀ x ∈ r, x.label = new.label → x.label = old.label)
    (table : consistent r) :
    Declares (replaceRules r old new) (declaredArities (replaceRules r old new)) := by
  simp only [consistent, List.all_eq_true, decide_eq_true_eq] at table
  apply Declares.of_labels
  intro x hx y hy
  obtain ⟨x,first,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,second,rfl⟩ := List.mem_map.mp hy
  simp only [beq_iff_eq]
  split <;> split
  · exact fun _ => rfl
  · rename_i _ ne
    exact fun eq => (ne (fresh y second eq.symm)).elim
  · rename_i ne _
    exact fun eq => (ne (fresh x first eq)).elim
  · exact table x first y second

variable (plan : ReplacementPlan old new)
  (selected : ∀ i : Fin r.length, (r.get i).label = old.label → r.get i = old)
  (present : (old.label, old.params.length) ∈ declaredArities r)
  (fresh : ∀ x ∈ r, x.label = new.label → x.label = old.label)

theorem generators (p : Declares r (replacementSourceArities r old new))
    (q : Declares (replaceRules r old new) (declaredArities (replaceRules r old new))) :
    let I := SourceInterpretation.ofReplacement r old new plan selected present fresh
    OnGenerators p q I.typed I.erased := by
  apply (OnGenerators.iff_templates _ _ _ _).mpr
  intro s op
  cases op with
  | coll k n rest t => exact q.strict (.coll k n rest t)
  | lam name d c => exact q.strict (.lam name d c)
  | mlam n ns d c => exact q.strict (.mlam n ns d c)
  | subst d c => exact q.strict (.subst d c)
  | ctor i ss ok =>
    let ix : Fin (replaceRules r old new).length := ⟨i.val, by simp [replaceRules]⟩
    dsimp only [SourceInterpretation.ofReplacement, replacementTypedMor, replacementErasedMor,
      Declares.operator, replacementErasedOpTemplate]
    by_cases label : (r.get i).label = old.label
    · have changed : ((replaceRules r old new).get ix).label = new.label := by
        simp only [ix, replaceRules, List.get_eq_getElem, List.getElem_map]
        simp only [List.get_eq_getElem] at label
        simp [label,renameUnitInAlgebra]
      simp only [dite_eq_left label]
      erw [dite_eq_left label]
      refine (map_slots _ _ _).trans <| (map_sort _ _ _).trans <| HEq.trans ?_ (cast_slots _ _).symm
      exact template q plan ix changed _ _ _ _
    · have retained : ((replaceRules r old new).get ix).label = (r.get i).label := by
        simp only [ix, replaceRules, List.get_eq_getElem, List.getElem_map]
        simp only [List.get_eq_getElem] at label
        simp [label,renameUnitInAlgebra]
      simp only [dite_eq_right label]
      erw [dite_eq_right label]
      exact (map_sort _ _ _).trans (kept q ix ss _ retained _)

#print axioms positions
#print axioms template
#print axioms generators

end Replacement

theorem OnGenerators.ofReplacement (plan : ReplacementPlan old new)
    (selected : ∀ i : Fin r.length, (r.get i).label = old.label → r.get i = old)
    (present : (old.label, old.params.length) ∈ declaredArities r)
    (fresh : ∀ x ∈ r, x.label = new.label → x.label = old.label)
    (table : Replacement.consistent r) :
    let I := SourceInterpretation.ofReplacement r old new plan selected present fresh
    OnGenerators ((Replacement.source_iff fresh).mpr table) (Replacement.target fresh table)
      I.typed I.erased :=
  Replacement.generators plan selected present fresh _ _

#print axioms OnGenerators.ofReplacement

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations
