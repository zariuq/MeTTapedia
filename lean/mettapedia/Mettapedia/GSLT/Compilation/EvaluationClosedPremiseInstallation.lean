module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseWire
public import Mettapedia.GSLT.Compilation.RecursiveGuestIsolation
public import Mettapedia.OSLF.Framework.GeneralReferenceAgreement
import all Mettapedia.GSLT.Compilation.EvaluationControlSelection
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseRounds
import all Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
import all Mettapedia.GSLT.Compilation.EvaluationRootProfile

/-! # Connecting the closed table to the guarded CEK root

The first rows are the raw guest rules. At a selected value root, all
candidate wrappers occur in guest order followed by one guarded return.
The private relation answers the very same raw-step question as the
combined machine, including at recursively requested guest terms.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (ruleCore)
open EvaluationMachineLowering
open EvaluationStructuralValues (NativeTable.layout)

def combined (l : LanguageDef.Source) (packet : Wire.Packet) := {l with rewrites := packet.table.rows}
def raw (l : LanguageDef.Source) (packet : Wire.Packet) := {l with rewrites := packet.table.rows.take l.rewrites.length}
def alphabet (l : LanguageDef.Source) := (Physical.headers l).map (fun h => (h.label,h.arity))

open Mettapedia.GSLT.Compilation.ConstructorEquality.Wire (known)
open private child_typed from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseRounds
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution (rankedList_iff)

theorem typed_ground {l sort t} (typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature l) sort t) :
    RootExecution.Ground (alphabet l) t := by
  induction t using Pattern.inductionOn generalizing sort with
  | happly h xs ih =>
    cases typed with
    | app decl kids =>
      have ctor : Constructor l h xs.length := ⟨_,_,(List.mem_filter.mp (known decl)).1,kids.length.symm⟩
      obtain ⟨hd,inside,head,arity⟩ := Physical.header_known.mp ctor
      apply Bool.and_eq_true_iff.mpr
      refine ⟨List.contains_iff_mem.mpr (List.mem_map.mpr ⟨hd,inside,Prod.ext head arity⟩),rankedList_iff xs |>.mpr ?_⟩
      intro x m
      obtain ⟨_,obj⟩ := child_typed kids m
      exact ih x m obj
  | hbvar | hfvar | hlambda | hmultiLambda | hsubst | hcollection => cases typed

def captures (l : LanguageDef.Source) :=
  ∀ r ∈ l.rewrites, readsByCapture r = true ∧ leftByCapture r = true

instance decCaptures (l : LanguageDef.Source) : Decidable (captures l) :=
  inferInstanceAs (Decidable (∀ r ∈ l.rewrites, readsByCapture r = true ∧ leftByCapture r = true))

def prefixTypes (l : LanguageDef.Source) (packet : Wire.Packet) :=
  ((raw l packet).rewrites.zip l.rewrites).all fun (w,r) =>
    decide (w.typeContext.Perm r.typeContext ∧ w.name ∉ l.rewrites.map RewriteRule.name)

structure Prefix (l : LanguageDef.Source) (packet : Wire.Packet) : Type where
  cores : (raw l packet).rewrites.map ruleCore = l.rewrites.map ruleCore
  types : prefixTypes l packet = true
  sourceReads : captures l
  rawReads : captures (raw l packet)
  isolated : RecursiveGuestLowering.Isolation.check (alphabet l) (raw l packet) (combined l packet) = true

def prefix? (l : LanguageDef.Source) (packet : Wire.Packet) : Except String (Prefix l packet) :=
  if ok : (raw l packet).rewrites.map ruleCore = l.rewrites.map ruleCore ∧ prefixTypes l packet = true ∧ captures l ∧ captures (raw l packet) ∧
      RecursiveGuestLowering.Isolation.check (alphabet l) (raw l packet) (combined l packet) = true then
    .ok ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  else .error "native raw prefix changes a guest occurrence or permits interference on its constructor alphabet"

open private possible_of_match from Mettapedia.GSLT.Compilation.EvaluationControlSelection
open RootExecution (Ground Alphabet ranked ground_root)
open LanguageDef.BagNormalForm (hasCanonicalBinderMetadataList_iff)

private theorem canonical {a : Alphabet} {t} (g : Ground a t) : t.hasCanonicalBinderMetadata := by
  induction t using Pattern.inductionOn with
  | happly _ xs children =>
    exact hasCanonicalBinderMetadataList_iff.mpr fun x h =>
      children x h ((rankedList_iff xs).mp (Bool.and_eq_true_iff.mp g).2 x h)
  | _ => simp [Ground,ranked] at g

private theorem subterm {a : Alphabet} {t x} (path : Relation.ReflTransGen Child x t)
    (g : Ground a t) : Ground a x := by
  induction path with
  | refl => exact g
  | tail _ one ih =>
    obtain ⟨_,xs,rfl,mem⟩ := one
    exact ih ((rankedList_iff xs).mp (Bool.and_eq_true_iff.mp g).2 _ mem)

/-- A successful selection on a guest subterm cannot use an added control row. -/
private theorem Prefix.inside {l packet} (s : Prefix l packet) {t} {k : Nat} {r b}
    (ground : Ground (alphabet l) t) (atRow : (combined l packet).rewrites[k]? = some r)
    (hit : b ∈ Inputs.schematic.matchLeft r t) : k < l.rewrites.length := by
  by_contra! h
  have rest := (Bool.and_eq_true_iff.mp s.isolated).2
  have bound : (raw l packet).rewrites.length ≤ k :=
    by rw [raw]; simp only [List.length_take]; exact le_trans (Nat.min_le_left _ _) h
  have past : ((combined l packet).rewrites.drop (raw l packet).rewrites.length)[k - (raw l packet).rewrites.length]? = some r := by
    rwa [List.getElem?_drop,Nat.add_sub_of_le bound]
  obtain ⟨head,xs,rfl,decl⟩ := ground_root ground
  have disjoint := List.all_eq_true.mp rest r (List.mem_of_getElem? past)
  have no := List.all_eq_true.mp disjoint (head,xs.length) decl
  simp [possible_of_match hit] at no

private theorem Prefix.rows {l packet} (s : Prefix l packet) (p : Program l) {k : Nat}
    (h : k < l.rewrites.length) :
    ∃ a : Arm, ∃ r, l.rewrites[k]? = some a.rule ∧ (combined l packet).rewrites[k]? = some r ∧
      a.presents r := by
  have nt := congrArg List.length s.cores
  simp only [List.length_map] at nt
  have k' : k < (raw l packet).rewrites.length := nt.symm ▸ h
  have rawAt := List.getElem?_eq_getElem k'
  have existsArm : ∃ a : Arm, l.rewrites[k]? = some a.rule := by
    rw [←p.inventory] at h ⊢
    rw [List.length_map] at h
    exact ⟨p.arms[k],by rw [List.getElem?_map,List.getElem?_eq_getElem h]; rfl⟩
  obtain ⟨a,atRow⟩ := existsArm
  have law := congrArg (fun rows => rows[k]?) s.cores
  simp only [List.getElem?_map,rawAt,atRow,Option.map_some,Option.some.injEq,ruleCore,
    Prod.mk.injEq] at law
  have closed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp s.isolated).1).2 _ (List.mem_of_getElem? rawAt)
  have plain := Option.isNone_iff_eq_none.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).1
  refine ⟨a,_,atRow,?_,plain,law.1,law.2.1,law.2.2⟩
  simpa only [raw,combined,List.getElem?_take_of_lt h] using rawAt

theorem Prefix.witnesses {l packet} (s : Prefix l packet) (p : Program l)
    (env : Engine.RelationEnv) {t v w} (ground : Ground (alphabet l) t) :
    StepValid env (combined l packet) t w v ↔ StepValid env l t w v := by
  constructor
  · intro step
    refine (transfer (m := l) .schematic (canonical ground) ?_ step).2
    intro x path k r chosen b hit
    obtain ⟨a,q,row,found,same⟩ := s.rows p (s.inside (subterm path ground) chosen hit)
    obtain rfl := Option.some.inj (found.symm.trans chosen)
    exact ⟨a,_,same,row,a.self⟩
  · intro step
    refine (transfer (m := combined l packet) .schematic (canonical ground) ?_ step).2
    intro _ _ k r chosen _ _
    obtain ⟨a,q,row,found,same⟩ := s.rows p (List.getElem?_eq_some_iff.mp chosen).choose
    obtain rfl := Option.some.inj (row.symm.trans chosen)
    exact ⟨a,q,a.self,found,same⟩

#print axioms Prefix.witnesses

def wrap (c : String) (t : Pattern) (k : String) := Pattern.apply c [t,.fvar k]

open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (FirstOrder)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar applyBindings_eq_of_agree_isMatchCorrect)

/-- One fresh register stores the continuation through all child requests. -/
def Hit (stage sort : String) (a w : Arm) (k : String) :=
  w.rule.name = a.rule.name ∧ w.qs = a.qs ∧ w.rule.premises = a.rule.premises ∧
  w.rule.left = wrap stage a.rule.left k ∧ w.rule.right = wrap (NativeTable.layout.eval sort) a.rule.right k ∧
  k ∉ freeVars a.rule.left ++ freeVars a.rule.right ++ inputs a.qs ++ outputs a.qs ++ a.rule.typeContext.map Prod.fst ∧
  w.rule.typeContext.Perm (a.rule.typeContext ++ [(k,TypeExpr.base (NativeTable.layout.kont sort))])

instance (stage sort : String) (a w : Arm) (k : String) : Decidable (Hit stage sort a w k) := by
  unfold Hit; infer_instance

def hit (stage sort : String) (r row : RewriteRule) : Bool := Id.run do
  let some a := arm? r | return false
  let some w := arm? row | return false
  let .apply _ [_,.fvar k] := row.left | return false
  return decide (Hit stage sort a w k)

private theorem fresh_lookup (b : Bindings) (k x : String) (outer : Pattern) (hk : k ≠ x) :
    lookupOrFvar ((k,outer)::b) x = lookupOrFvar b x := by simp [lookupOrFvar,applyBindings,hk]

private theorem fresh_apply (b : Bindings) (k : String) (outer t : Pattern) (fo : FirstOrder t)
    (fresh : k ∉ freeVars t) : applyBindings ((k,outer)::b) t = applyBindings b t := by
  apply applyBindings_eq_of_agree_isMatchCorrect fo.isMatchCorrect
  intro x mem
  exact fresh_lookup b k x outer (fun eq => fresh (eq ▸ mem))

private theorem fill_wrap (b : Bindings) (c k : String) (t : Pattern) :
    applyBindings b (wrap c t k) = .apply c [applyBindings b t,lookupOrFvar b k] := by
  unfold wrap
  rw [applyBindings.eq_def]
  rfl

theorem Hit.fires {stage sort a w k} (h : Hit stage sort a w k) (R : Relation_) (t outer out : Pattern) :
    w.fires R (.apply stage [t,outer]) out ↔
      ∃ v, a.fires R t v ∧ out = .apply (NativeTable.layout.eval sort) [v,outer] := by
  obtain ⟨_,qs,_,lhs,rhs,free,_⟩ := h
  simp only [List.mem_append,not_or] at free
  constructor
  · rintro ⟨b,left,reads,right⟩
    rw [lhs,fill_wrap] at left
    obtain ⟨input,cont⟩ : applyBindings b a.rule.left = t ∧ lookupOrFvar b k = outer := by simpa using left
    refine ⟨_,⟨b,input,qs ▸ reads,rfl⟩,?_⟩
    rw [←right,rhs,fill_wrap,cont]
  · rintro ⟨v,⟨b,input,reads,rfl⟩,rfl⟩
    refine ⟨(k,outer)::b,?_,?_,?_⟩
    · rw [lhs,fill_wrap,fresh_apply b k outer a.rule.left a.firstOrder free.1.1.1.1,input]
      simp [lookupOrFvar,applyBindings]
    · rw [qs]; intro q member
      have inputFree : k ≠ q.input := fun eq => free.1.1.2 (eq ▸ List.mem_map_of_mem member)
      have targetFree : k ∉ freeVars q.target := fun mem => free.1.2 (List.mem_flatMap.mpr ⟨q,member,mem⟩)
      simpa only [fresh_lookup b k q.input outer inputFree,
        fresh_apply b k outer q.target (a.targets q member) targetFree] using reads q member
    · rw [rhs,fill_wrap,fresh_apply b k outer a.rule.right a.resultFO free.1.1.1.2]
      simp [lookupOrFvar,applyBindings]

theorem Hit.offers {stage sort a w k} (h : Hit stage sort a w k)
    (call : Pattern → EvaluationPremiseMachine.Answers) (guest physical : Nat) (t outer out : Pattern) :
    (∃ e, (e,out) ∈ (EvaluationPremiseMachine.Clause.mk w.rule w.qs).fire physical call (.apply stage [t,outer])) ↔
      ∃ v, (∃ e, (e,v) ∈ (EvaluationPremiseMachine.Clause.mk a.rule a.qs).fire guest call t) ∧
        out = .apply (NativeTable.layout.eval sort) [v,outer] := by
  simp_rw [← Arm.fires_iff]
  exact h.fires _ t outer out

def guardRow (stage sort head : String) (fieldSorts : List String) : RewriteRule :=
  let ids := ConstructorEquality.numbered "cekArg" fieldSorts.length
  let t := Pattern.apply head (ids.map Pattern.fvar)
  {name := Wire.missName head, typeContext := ids.zip (fieldSorts.map TypeExpr.base) ++ [("cekK",.base (NativeTable.layout.kont sort))],
   premises := [.relationQuery (Wire.relationName sort) [t]],left := wrap stage t "cekK", right := wrap (NativeTable.layout.ret sort) t "cekK"}

def rootRows (p : EvaluationLocalWords.Program) (mode : String) (packet : Wire.Packet) (h : Physical.Header) : Bool := Id.run do
  let .ok site := NativeRootFallback.site p mode h.label | return false
  let some (sort,fields) := ConstructorEquality.Wire.signature p.presentation h.label | return false
  let src := p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt h.label)
  let selected := packet.table.rows.filter (fun r => (Administration.ControlShape.first site.stage h.label).admits r.left)
  return sort == h.sort && site.constructor.category == sort && fields.length == h.arity &&
    site.frames (combined p.presentation packet) && selected.length == src.length + 1 &&
    (src.zip selected).all (fun (r,w) => hit site.stage sort r w) &&
    selected.drop src.length == [guardRow site.stage sort h.label fields]

structure Installed (p : EvaluationLocalWords.Program) (mode : String) (packet : Wire.Packet) where
  service : Wire.Service p mode packet
  prefix_ : Prefix p.presentation packet
  rawGood : EvaluationPremiseMachine.Admitted (raw p.presentation packet)
  roots : ∀ h ∈ service.links, rootRows p mode packet h = true
  unique : (packet.table.rows.map RewriteRule.name).Nodup
  privateNames : ∀ n ∈ packet.guards, n ∉ p.presentation.rewrites.map RewriteRule.name

def qualify (p : EvaluationLocalWords.Program) (mode theoryName : String) (packet : Wire.Packet) :
    Except String (Installed p mode packet) := do
  let service ← Wire.qualify p mode theoryName packet
  let pre ← prefix? p.presentation packet
  if allowed : ∀ r ∈ (raw p.presentation packet).rewrites, (EvaluationPremiseMachine.requests? r).isSome = true then
   if valid : (∀ h ∈ service.links, rootRows p mode packet h = true) ∧ (packet.table.rows.map RewriteRule.name).Nodup ∧
      (∀ n ∈ packet.guards, n ∉ p.presentation.rewrites.map RewriteRule.name) then
     return ⟨service,pre,allowed,valid.1,valid.2.1,valid.2.2⟩
   else throw "guarded root differs in order, guest premises, frames, private guard, result or continuation"
  else throw "a raw guest premise cannot be scanned"

/-- The guard settles exactly when the full physical language has no raw
witness on the requested term. The observer may cut off earlier. -/
theorem Installed.miss_exact {p mode packet} (s : Installed p mode packet) (a : Nat → Pattern → Prop)
    (allowed : ∀ n t, a n t → ∃ h ∈ s.service.links, h.accepts t) (env : Engine.RelationEnv) {sort t}
    (typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature p.presentation) sort t)
    {n}
    (asked : Wire.execute s.service.physical a n (.ask t)) :
    Wire.execute s.service.physical a (n + 3 * LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.sourceHeight t + 2) (.miss t) ↔
      ¬∃ v, Step env (combined p.presentation packet) t v := by
  rw [s.service.miss_exact a allowed n env t typed asked]
  apply not_congr; apply exists_congr; intro v
  exact exists_congr (fun w => (s.prefix_.witnesses s.service.program env (v := v) (w := w) (typed_ground typed)).symm)

end Mettapedia.GSLT.Compilation.ClosedPremises.Installation
