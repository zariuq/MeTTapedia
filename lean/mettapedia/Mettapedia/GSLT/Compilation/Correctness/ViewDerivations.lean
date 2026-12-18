module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.OrderedDerivations
public import Mettapedia.GSLT.Compilation.Correctness.ReplyOrigins

/-!
# Surviving derivations of store views

A rule witness can cite store rows. Premise witnesses make their own
citations, in premise order. Filter the rule system by the available
citations before making derivations. Forgetting the availability proofs
then picks out exactly the original trees whose whole list of citations
is available. A replay therefore preserves every node and its call trace.

The criterion is for positive views with fixed rules. An ambient premise
requires continued availability. An explicit occurrence citation also
requires the same creation. Negative conditions need separate treatment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ViewDerivations

open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
open Mettapedia.TypeTheory (IndexedPolynomial)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open OccurrenceAllocationRenaming (Cursor Name erase finish)

universe u v w

variable {Q A S : Type u} {D : Type w} (sys : OrderedRuleSystem.{u,v} Q A S)
  (reads : ∀ {i}, sys.Rule i → List D) (allow : D → Prop)

/-- Restrict the choices of rule witnesses without changing the order
or sorts of their premises. -/
def view : OrderedRuleSystem Q A S where
  Rule i := {rule : sys.Rule i // ∀ d ∈ reads rule, allow d}
  site rule := sys.site rule.val
  premises rule := sys.premises rule.val

noncomputable def citations {i : Q × A} (tree : sys.signature.Fix () i) : List D :=
  IndexedPolynomial.Fix.fold sys.signature (fun _ _ ⟨rule,children⟩ =>
    reads rule ++ (List.ofFn children).flatten) () i tree

noncomputable def forget {i : Q × A} (tree : (view sys reads allow).signature.Fix () i) :
    sys.signature.Fix () i := by
  refine IndexedPolynomial.Fix.eliminate (view sys reads allow).signature
    (fun _ i _ => sys.signature.Fix () i) ?_ () i tree
  intro _ _ rule _ children
  exact .roll rule.val children

theorem checked {i : Q × A} (tree : (view sys reads allow).signature.Fix () i) :
    ∀ d ∈ citations sys reads (forget sys reads allow tree), allow d := by
  refine IndexedPolynomial.Fix.eliminate (view sys reads allow).signature
    (fun _ _ t => ∀ d ∈ citations sys reads (forget sys reads allow t), allow d) ?_ () i tree
  intro _ _ rule children ih
  change ∀ d ∈ reads rule.val ++ (List.ofFn (fun j =>
    citations sys reads (forget sys reads allow (children j)))).flatten, allow d
  intro d h
  rcases List.mem_append.mp h with own | deeper
  · exact rule.property d own
  · obtain ⟨_,mem,hit⟩ := List.mem_flatten.mp deeper
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    exact ih j d hit

noncomputable def restore {i : Q × A} (tree : sys.signature.Fix () i) :
    (∀ d ∈ citations sys reads tree, allow d) → (view sys reads allow).signature.Fix () i := by
  refine IndexedPolynomial.Fix.eliminate sys.signature
    (fun _ i t => (∀ d ∈ citations sys reads t, allow d) →
      (view sys reads allow).signature.Fix () i) ?_ () i tree
  intro _ _ rule children ih valid
  change ∀ d ∈ reads rule ++ (List.ofFn (fun j => citations sys reads (children j))).flatten, allow d at valid
  exact .roll ⟨rule,fun d h => valid d (List.mem_append_left _ h)⟩ fun j =>
    ih j fun d h => valid d (List.mem_append_right _
      (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩))

theorem forget_restore {i : Q × A} (tree : sys.signature.Fix () i) :
    ∀ ok, forget sys reads allow (restore sys reads allow tree ok) = tree := by
  refine IndexedPolynomial.Fix.eliminate sys.signature
    (fun _ _ t => ∀ ok, forget sys reads allow (restore sys reads allow t ok) = t) ?_ () i tree
  intro _ _ rule children ih ok
  exact congrArg (IndexedPolynomial.Fix.roll rule) (funext fun j => ih j _)

theorem restore_forget {i : Q × A} (tree : (view sys reads allow).signature.Fix () i) :
    restore sys reads allow (forget sys reads allow tree) (checked sys reads allow tree) = tree := by
  refine IndexedPolynomial.Fix.eliminate (view sys reads allow).signature
    (fun _ _ t => restore sys reads allow (forget sys reads allow t) (checked sys reads allow t) = t)
    ?_ () i tree
  intro _ _ rule children ih
  exact congrArg (IndexedPolynomial.Fix.roll rule) (funext ih)

/-- Restriction cannot create duplicates of a proof. Two different
supporting rows may already give two witnesses of a single rule. -/
noncomputable def validTrees (i : Q × A) :
    (view sys reads allow).signature.Fix () i ≃
      {t : sys.signature.Fix () i // ∀ d ∈ citations sys reads t, allow d} where
  toFun t := ⟨forget sys reads allow t, checked sys reads allow t⟩
  invFun v := restore sys reads allow v.val v.property
  left_inv t := restore_forget sys reads allow t
  right_inv v := Subtype.ext (forget_restore sys reads allow v.val v.property)

open OrderedRuleSystem (Derivation)

theorem trace [DecidableEq A] {i : Q × A} (tree : (view sys reads allow).signature.Fix () i) :
    Derivation.trace sys (q := i.1) (value := i.2) (forget sys reads allow tree) =
      Derivation.trace (view sys reads allow) (q := i.1) (value := i.2) tree := by
  refine IndexedPolynomial.Fix.eliminate (view sys reads allow).signature
    (fun _ j t => Derivation.trace sys (q := j.1) (value := j.2) (forget sys reads allow t) =
       Derivation.trace (view sys reads allow) (q := j.1) (value := j.2) t) ?_ () i tree
  intro _ j rule children ih
  exact congrArg (fun calls => Event.enter (sys.site rule.val) ::
      OrderedRuleSystem.premiseTrace (sys.premises rule.val) calls j.2) (funext ih)

theorem exists_unique_iff {i : Q × A} (t : sys.signature.Fix () i) :
    (∃! u, forget sys reads allow u = t) ↔ ∀ d ∈ citations sys reads t, allow d := by
  constructor
  · rintro ⟨u,rfl,_⟩
    exact checked sys reads allow u
  · intro ok
    refine ⟨restore sys reads allow t ok,forget_restore sys reads allow t ok,?_⟩
    intro u eq
    apply (validTrees sys reads allow i).injective
    exact Subtype.ext (eq.trans (forget_restore sys reads allow t ok).symm)

#print axioms validTrees
#print axioms trace

universe uO uT uH uS uF

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Interface.Frames Tm Hom} {State : Type uS} {O : Type} [DecidableEq O]
  {Firing : State → Type uF} {P : Interface.Step X O State Firing} {start : State}

variable (uses : D → List (Name O))

/-- The service may also impose a condition on the data at the
current state, for example whether a cited tuple is still offered. -/
def current (c : Cursor O) (present : Finset O) (offer : D → Prop) (d : D) : Prop :=
  offer d ∧ ∀ x ∈ uses d, erase x ∈ present ∧ c.current (erase x) = x

def support (ds : List D) : Finset O := ((ds.flatMap uses).map erase).toFinset

theorem mem_support {ds : List D} {o : O} :
    o ∈ support uses ds ↔ ∃ d ∈ ds, ∃ x ∈ uses d, erase x = o := by
  simp only [support,List.mem_toFinset,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨x,⟨d,h,g⟩,eq⟩
    exact ⟨d,h,x,g,eq⟩
  · rintro ⟨d,h,x,g,eq⟩
    exact ⟨x,⟨d,h,g⟩,eq⟩

/-- Each reference in the tree denotes its original creation.
Availability alone permits withdrawal and reinstatement. -/
theorem survives_iff {c : Cursor O} {i : Q × A} (r : P.Run start)
    (after : D → Prop)
    (proof : (view sys reads (current uses c (P.present start) allow)).signature.Fix () i) :
    let tree := forget sys reads (current uses c (P.present start) allow) proof
    let later := current uses (finish c r.allocations) (P.present r.last) after
    (∃! target, forget sys reads later target = tree) ↔
      Interface.Step.Run.continuous (support uses (citations sys reads tree)) r ∧
        ∀ d ∈ citations sys reads tree, after d := by
  intro tree later
  have issued := checked sys reads _ proof
  rw [exists_unique_iff,Interface.Step.Run.continuous_iff_creations r c]
  constructor
  · intro valid
    refine ⟨?_,fun d h => (valid d h).1⟩
    intro o h
    obtain ⟨d,mem,x,g,rfl⟩ := (mem_support uses).mp h
    obtain ⟨live,now⟩ := (valid d mem).2 x g
    exact ⟨live,now.trans ((issued d mem).2 x g).2.symm⟩
  · rintro ⟨kept,offered⟩ d h
    refine ⟨offered _ h,fun x g => ?_⟩
    obtain ⟨live,same⟩ := kept _ ((mem_support uses).mpr ⟨d,h,x,g,rfl⟩)
    exact ⟨live,same.trans ((issued _ h).2 _ g).2⟩

/-- A surviving proof runs the very same call sequence. -/
theorem evaluate [DecidableEq A] {q : Q} {a : A} (source : sys.Derivation q a)
    (ok : ∀ d ∈ citations sys reads source, allow d) :
    Evaluation (view sys reads allow).calls (.call q) a (Derivation.trace sys source) := by
  let target := restore sys reads allow source ok
  have same := trace sys reads allow target
  rw [show forget sys reads allow target = source from forget_restore sys reads allow source ok] at same
  rw [same]
  exact Derivation.evaluation _ target

#print axioms survives_iff
#print axioms evaluate
/-- The selected witness suffices for the target call even when
other witnesses of the same original judgment lose support. -/
theorem replay [DecidableEq A] {c : Cursor O} {q : Q} {a : A} (r : P.Run start)
    (after : D → Prop)
    (proof : (view sys reads (current uses c (P.present start) allow)).Derivation q a)
    (live : Interface.Step.Run.continuous (support uses
      (citations sys reads (forget sys reads (current uses c (P.present start) allow) proof))) r)
    (offered : ∀ d ∈ citations sys reads (forget sys reads (current uses c (P.present start) allow) proof),
      after d) :
    Evaluation (view sys reads (current uses (finish c r.allocations) (P.present r.last) after)).calls
      (.call q) a (Derivation.trace (view sys reads (current uses c (P.present start) allow)) proof) := by
  let later := current uses (finish c r.allocations) (P.present r.last) after
  have one := (survives_iff sys reads allow uses (c := c) r after proof).mpr ⟨live,offered⟩
  have valid := (exists_unique_iff sys reads later _).mp one
  rw [← trace sys reads (current uses c (P.present start) allow) proof]
  exact evaluate sys reads later _ valid

#print axioms replay

namespace RelayExample

open RuleSyntax.RuleOccurrences (track)
open RuleSyntax.RuleOccurrences.TrackedExamples (recycledRun)
open RedexSupport.Examples (readyUse)

abbrev Id := ℕ ⊕ ℕ
abbrev Item := Name Id

/-- A parent asks the same question twice. Each leaf can be
supported by the message at 0 or by the standing rule at 0. -/
def system : OrderedRuleSystem Bool Unit Bool where
  Rule j := if j.1 then Unit else Bool
  site {j} _ := j.1
  premises {j} _ := if j.1 then [(false,()),(false,())] else []

def row : Item := .inl (.inl 0)
def rule : Item := .inl (.inr 0)

def source : ∀ {i}, system.Rule i → List Item
  | (true,_),_ => []
  | (false,_),which => cond which [rule] [row]

def leaf (which : Bool) : system.Derivation false () :=
  .roll which fun j => Fin.elim0 j

def pair (which : Bool) : system.Derivation true () :=
  .roll () fun j => by
    change Fin 2 at j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun e => Fin.elim0 e) k) j
    · exact leaf true
    · exact leaf which

def offered (x : Item) := (erase x,readyUse) ∈ RelationReads.Citation.Examples.offers

def before := current (fun k : Item => [k]) Cursor.initial
  ((RuleSyntax.RuleOccurrences.Relay.start 2).present.disjSum (RuleSyntax.RuleOccurrences.Relay.start 2).rules)
  offered

def after := current (fun k : Item => [k]) (finish Cursor.initial (track recycledRun).allocations)
  (recycledRun.last.present.disjSum recycledRun.last.rules) offered

theorem lists :
    citations system source (pair false) = [rule,row] ∧
    citations system source (pair true) = [rule,rule] := by
  constructor <;> rfl

theorem before_both (which : Bool) : ∃! u, forget system source before u = pair which := by
  rw [exists_unique_iff]
  cases which
  · rw [lists.1]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl | rfl) <;> unfold before current offered <;> simp only [List.mem_singleton,forall_eq] <;> decide +kernel
  · rw [lists.2]
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self,forall_eq]
    unfold before current offered
    simp only [List.mem_singleton,forall_eq]
    decide +kernel

/-- Equal ordinary traces and two reads in each tree. Both proofs
were available. After reuse only the proof citing the rule twice
has an image with its original support. -/
theorem one_survives :
    Derivation.trace system (pair false) = Derivation.trace system (pair true) ∧
    (¬ ∃ u, forget system source after u = pair false) ∧
    (∃! u, forget system source after u = pair true) := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨u,h⟩
    have ok := checked system source after u
    rw [h,lists.1] at ok
    have old := (ok row (by simp)).2 row (by simp)
    exact (by decide +kernel : ¬(finish Cursor.initial (track recycledRun).allocations).current
      (erase row) = row) old.2
  · rw [exists_unique_iff,lists.2]
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self,forall_eq]
    unfold after current offered
    simp only [List.mem_singleton,forall_eq]
    decide +kernel

#print axioms before_both
#print axioms one_survives

end RelayExample

end Mettapedia.GSLT.Compilation.Correctness.ViewDerivations
