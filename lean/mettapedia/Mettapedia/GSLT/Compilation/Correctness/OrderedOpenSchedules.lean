module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenHeaders

/-!
# Specializing an open schedule

Prepare a single proof with compatible capture depths at its selected
sites. Local acceptance of an assignment checks every rule head and
every nonrecursive condition in the parent and its receiving phases.
Each phase has one open derivation over the full accepted assignment
domain. Only at specialization are the indexed children discharged.
All of their programs are obtained from the selected source legs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

open EngineCoded.Schematic.Uniform
open Conversion (Claim Label rules dataOf)

open Structural (Event)
open Change (assign send)

def prepare (n : Nat) (r : Schedule) (L K : LanguageDef.Source) (a : Call) : Option Application := do
  let t ← annotate L a
  guard (t.scoped n)
  guard (r.phases.all fun p => decide (Respects K p t))
  return t

variable {v : View} {r : Schedule} {E F : RelationEnv} {L K : LanguageDef.Source}
    {a : Call} {t : Application} {p : Layout} {n m : Nat}

theorem prepare_iff :
    prepare n r L K a = some t ↔ annotate L a = some t ∧ t.scoped n ∧
      ∀ p ∈ r.phases, Respects K p t := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,seen,_,ok,_,sent,rfl⟩
    exact ⟨seen,passed ok,fun p part => of_decide_eq_true (List.all_eq_true.mp (passed sent) p part)⟩
  · rintro ⟨seen,ok,sent⟩
    have yes : r.phases.all (fun p => decide (Respects K p t)) := by
      simp only [List.all_eq_true,decide_eq_true_eq]
      exact sent
    exact ⟨_,seen,(),by simp [guard,ok],(),by simp [guard,yes],rfl⟩

theorem prepared (ok : prepare n r L K a = some t) (σ : Context n m) :
    prepare m r L K (t.specialize σ.val) = some ((assign σ.val).act t) ∧
    ∀ p ∈ r.phases, ((send p).act ((assign σ.val).act t)).scoped m ∧
      p.send (t.specialize σ.val) = ((send p).act t).specialize (p.image.plan.term ∘ σ.val) := by
  obtain ⟨seen,scope,valid⟩ := prepare_iff.mp ok
  have inside := (Change.assignment σ).act scope
  exact ⟨prepare_iff.mpr ⟨reread σ.val seen,inside,fun d hd => (valid d hd).assigned σ.val⟩,
    fun d _ => ⟨(Change.interpretation d).act inside,specialize d σ.val t⟩⟩

variable {D : Type} (σ : D → Context n m) (i : D → Nat) (xs : D → List (List Mark))

theorem open_source (ok : prepare n r L K a = some t)
    (localReads : ∀ δ, header v r E L F K (t.specialize (σ δ).val) = some (i δ,xs δ)) :
    ∃ slots, (∀ δ, calls (xs δ).flatten = slots.map (· δ)) ∧
      Open E L (requests slots) (fun δ => (t.specialize (σ δ).val).claim) :=
  (build (fun δ => (σ δ).val) (prepare_iff.mp ok).1
    (fun δ => read_flatten (header_iff.mp (localReads δ)).1)).opened

theorem open_phase (ok : prepare n r L K a = some t)
    (localReads : ∀ δ, header v r E L F K (t.specialize (σ δ).val) = some (i δ,xs δ))
    (part : p ∈ r.phases) :
    ∃ slots, (∀ δ, calls (p.deliver (i δ) (xs δ)).flatten = slots.map (· δ)) ∧
      Open F K (requests slots) (fun δ => (p.send (t.specialize (σ δ).val)).claim) := by
  have stored := (prepare_iff.mp ok).2.2 p part
  have each (δ : D) : read v F K (((send p).act t).specialize (p.image.plan.term ∘ (σ δ).val)) =
      some (p.deliver (i δ) (xs δ)).flatten := by
    rw [← specialize]
    exact read_flatten ((header_iff.mp (localReads δ)).2.2.1 p part)
  simp only [specialize]
  exact (build (fun δ => p.image.plan.term ∘ (σ δ).val) stored each).opened

variable {A B : Stage}

theorem commit (mode : B.reading = .equational)
    (ok : prepare n r A.definition B.definition a = some t)
    (localReads : ∀ δ, header v r A.provider A.definition B.provider B.definition
      (t.specialize (σ δ).val) = some (i δ,xs δ))
    (δ : D) (supply : Supplied v r A.provider A.definition B.provider B.definition (i δ) (xs δ)) :
    Schedule.Related v r A B (t.specialize (σ δ).val) ∧
    ∀ d ∈ r.phases, Event.program B (d.send (t.specialize (σ δ).val)).event := by
  refine ⟨join (localReads δ) supply,?_⟩
  intro d part
  obtain ⟨slots,listed,proof⟩ := open_phase σ i xs ok localReads part
  refine discharge (q := fun e => d.send (t.specialize (σ e).val)) mode proof δ ?_
  intro j
  apply supply.phase part
  rw [listed]
  exact List.mem_map_of_mem (List.get_mem slots j)

/-- An assignment belongs to the domain before any subderivation is
required. In particular failure of one query can exclude an assignment
without affecting the open proof over all the remaining ones. -/
def Domain (v : View) (r : Schedule) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (t : Application) (n m : Nat) :=
  {σ : Context n m // (header v r E L F K (t.specialize σ.val)).isSome}

namespace Domain

abbrev context (δ : Domain v r E L F K t n m) : Context n m := δ.val

def receipt (δ : Domain v r E L F K t n m) :=
  (header v r E L F K (t.specialize δ.context.val)).get δ.property

theorem localReads (δ : Domain v r E L F K t n m) :
    header v r E L F K (t.specialize δ.context.val) = some (δ.receipt.1,δ.receipt.2) :=
  (Option.some_get _).symm

theorem all_assignments (m : Nat) (ok : prepare n r L K a = some t) (part : p ∈ r.phases) :
    ∃ slots : List (Domain v r E L F K t n m → Call),
      (∀ δ, calls (p.deliver δ.receipt.1 δ.receipt.2).flatten = slots.map (· δ)) ∧
      Open F K (requests slots) (fun δ => (p.send (t.specialize δ.context.val)).claim) :=
  open_phase context (fun δ => δ.receipt.1) (fun δ => δ.receipt.2) ok localReads part

theorem issue (mode : B.reading = .equational)
    (ok : prepare n r A.definition B.definition a = some t)
    (δ : Domain v r A.provider A.definition B.provider B.definition t n m)
    (supply : Supplied v r A.provider A.definition B.provider B.definition
      δ.receipt.1 δ.receipt.2) :
    Schedule.Related v r A B (t.specialize δ.context.val) ∧
    ∀ d ∈ r.phases, Event.program B (d.send (t.specialize δ.context.val)).event :=
  commit context (fun δ => δ.receipt.1) (fun δ => δ.receipt.2) mode ok localReads δ supply

end Domain

#print axioms prepared
#print axioms open_phase
#print axioms Domain.all_assignments
#print axioms Domain.issue

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
