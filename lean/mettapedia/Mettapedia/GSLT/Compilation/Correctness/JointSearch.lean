module

public import Mettapedia.GSLT.Compilation.Correctness.JointDerivation
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-!
# Fair search in the joint calculus

At a finite round, list candidate inference instances and offers for
individual relation reads. Every offer names a judgment. Only previously
established judgments supply tuples. Each earlier table remains available
as further rounds of scoped resolution explore it.

The effective presentation concerns only single local choices. Neither
a listing of derivations nor a decision procedure for the generated
conversion is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JointDerivation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open RelationReads (Use extend image)
open ConversionReads (Supply)
open ScopedPremiseCorrespondence (Response answer)

namespace Search

local instance : DecidableEq Witness := witnessEq

def readWitness (t : Pattern) : Response → Option Witness
  | .inl (.reduced (w,y)) => if y = t then some w else none
  | _ => none

theorem readWitness_iff {t : Pattern} {v w} :
    readWitness t v = some w ↔ v = answer (w,t) := by
  rcases v with (⟨⟨a,y⟩⟩ | ⟨xs,bs⟩) | bs <;> simp [readWitness,answer,ite_eq_iff]
  tauto

variable (l : LanguageDef.Source) (env : Engine.RelationEnv)

def witnesses (s t : Pattern) (n : Nat) : List Witness :=
  (ScopedSearch.level (image env l) (ConditionalSearch.representatives [s] env l) n
    (.inl s)).filterMap (readWitness t)

theorem witnesses_exact (s t : Pattern) :
    Enumerates (witnesses l env s t) fun w =>
      StepValid env l s w t (.equational (equivalentSetoid env l)) := by
  have turns := ScopedSearch.returns (T := equivalentSetoid env l)
    (ConditionalSearch.representatives_exact [s] env l) (image env l) (.inl s)
  constructor
  · intro n w observed
    obtain ⟨v,h,ok⟩ := List.mem_filterMap.mp observed
    rw [readWitness_iff.mp ok] at h
    exact (CallConversion.returns_iff_valid_at _ env l .schematic s t w).mp (turns.sound n _ h)
  · intro w ok
    obtain ⟨n,later⟩ := turns.complete _
      ((CallConversion.returns_iff_valid_at _ env l .schematic s t w).mpr ok)
    exact ⟨n,fun b k => List.mem_filterMap.mpr ⟨_,later b k,readWitness_iff.mpr rfl⟩⟩

/-- The current term is already available as a candidate. Its rank
in a universal enumeration need not be small. Every other candidate
retains its ordinary place in the search. -/
def next (n : Nat) (s : Pattern) :=
  ConditionalSearch.steps [s] env l .equational n s

theorem steps (s : Pattern) :
    Enumerates (fun n => next l env n s)
      (StepModulo env l s) :=
  ConditionalSearch.steps_exact [s] env l .equational s

theorem paths (s : Pattern) :
    Enumerates (fun n => boundedEndpoints (next l env) n s)
      (Relation.ReflTransGen (StepModulo env l) s) :=
  endpoints_enumerate (steps l env) s

variable {Context Judgment Instance Label : Type}

/-- Proofs in the presentation concern the request, its tuple and the
originating sequent. The sequent need not have an answer. -/
structure Offer (G : System Context Judgment Instance Label) (γ : Context) where
  use : Use
  goal : Judgment
  issued : G.requests γ use goal

structure Presentation (G : System Context Judgment Instance Label) where
  instances : Nat → List Instance
  facts : (γ : Context) → Nat → List (Offer G γ)

variable {G : System Context Judgment Instance Label}

def Covers (L : Presentation G) :=
  (∀ i, ∃ n, i ∈ L.instances n) ∧
  (∀ γ (o : Offer G γ), ∃ n, o ∈ L.facts γ n)

abbrev Table (Context : Type) := Context → List Use

structure Round (Context Judgment : Type) where
  known : List Judgment
  tables : List (Table Context)

variable [DecidableEq Judgment]

def through {α : Type} (offer : Nat → List α) (n : Nat) : List α :=
  (List.range (n+1)).flatMap offer

theorem later {α : Type} {offer : Nat → List α} {x k} (atLevel : x ∈ offer k) :
    ∀ n ≥ k, x ∈ through offer n :=
  fun _ h => List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h),atLevel⟩

def table (L : Presentation G) (known : List Judgment) (n : Nat) : Table Context :=
  fun γ => (through (L.facts γ) n).filterMap fun o =>
    if o.goal ∈ known then some o.use else none

def provider (G : System Context Judgment Instance Label) (m : Table Context) (γ : Context) :=
  extend (G.ambient γ) (m γ)

def probe (G : System Context Judgment Instance Label) (r : Round Context Judgment)
    (n : Nat) : Goal Context Judgment → Bool
  | .claim j => decide (j ∈ r.known)
  | .equal γ s t => r.tables.any fun m =>
      decide (t ∈ ConditionalSearch.representatives [s] (provider G m γ) (G.language γ) n s)
  | .contract γ s w t => r.tables.any fun m =>
      decide (w ∈ witnesses (G.language γ) (provider G m γ) s t n)
  | .step γ s t => r.tables.any fun m =>
      decide (t ∈ next (G.language γ) (provider G m γ) n s)
  | .path γ s t => r.tables.any fun m =>
      decide (t ∈ boundedEndpoints
        (next (G.language γ) (provider G m γ)) n s)

def advance (L : Presentation G) (r : Round Context Judgment) (n : Nat) : Round Context Judgment :=
  let added := (through L.instances n).filter (fun i => (G.premises i).all (probe G r n))
  { known := r.known ++ added.map G.conclusion, tables := table L r.known n :: r.tables }

def round (L : Presentation G) : Nat → Round Context Judgment
  | 0 => ⟨[],[]⟩
  | n+1 => advance L (round L n) n

def check (L : Presentation G) (n : Nat) : Goal Context Judgment → Bool := probe G (round L n) n

def Justified (G : System Context Judgment Instance Label) (D : Judgment → Prop)
    (r : Round Context Judgment) : Prop :=
  (∀ j ∈ r.known, D j) ∧ (∀ m ∈ r.tables, ∀ γ, ∀ u ∈ m γ, (G.supply D γ).grant u)

variable {D : Judgment → Prop} {r : Round Context Judgment}

theorem probe_sound {n q} (ok : Justified G D r) (result : probe G r n q = true) :
    G.holds D q := by
  cases q with
  | claim j => exact ok.1 _ (of_decide_eq_true result)
  | equal γ s t =>
    obtain ⟨m,mem,hit⟩ := List.any_eq_true.mp result
    exact ⟨⟨m γ,ok.2 m mem γ⟩,(ConditionalSearch.representatives_exact [s] (provider G m γ)
      (G.language γ) s).sound n t (of_decide_eq_true hit)⟩
  | contract γ s w t =>
    obtain ⟨m,mem,hit⟩ := List.any_eq_true.mp result
    exact ⟨⟨m γ,ok.2 m mem γ⟩,
      (witnesses_exact (G.language γ) (provider G m γ) s t).sound n w (of_decide_eq_true hit)⟩
  | step γ s t =>
    obtain ⟨m,mem,hit⟩ := List.any_eq_true.mp result
    exact ⟨⟨m γ,ok.2 m mem γ⟩,(steps (G.language γ) (provider G m γ) s).sound n t (of_decide_eq_true hit)⟩
  | path γ s t =>
    obtain ⟨m,mem,hit⟩ := List.any_eq_true.mp result
    exact ((G.supply D γ).path_iff).mp ⟨⟨m γ,ok.2 m mem γ⟩,
      (paths (G.language γ) (provider G m γ) s).sound n t (of_decide_eq_true hit)⟩

theorem table_sound (L : Presentation G) (n : Nat) (ok : ∀ j ∈ r.known, D j)
    (γ : Context) {u} (read : u ∈ table L r.known n γ) :
    (G.supply D γ).grant u := by
  obtain ⟨offer,_,accept⟩ := List.mem_filterMap.mp read
  split at accept
  next seen =>
    cases Option.some.inj accept
    exact ⟨offer.goal,offer.issued,ok _ seen⟩
  next => contradiction

theorem invariant (L : Presentation G) (model : G.Model D) (n : Nat) :
    Justified G D (round L n) := by
  induction n with
  | zero => simp [Justified,round]
  | succ n ih =>
    rw [round,advance]
    constructor
    · intro j seen
      rcases List.mem_append.mp seen with old | new
      · exact ih.1 j old
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp new
      apply model i
      exact fun q m => probe_sound ih (List.all_eq_true.mp (List.mem_filter.mp h).2 q m)
    · intro m present
      rcases List.mem_cons.mp present with rfl | earlier
      · intro γ u read
        exact table_sound L n (r := round L n) ih.1 γ read
      · exact ih.2 m earlier

theorem sound (L : Presentation G) {n q} (found : check L n q = true) : G.Valid q :=
  fun _ model => probe_sound (invariant L model n) found

/-- An empty finite level supplies no negative information. A positive
answer remains available to all later rounds. -/
theorem grow (L : Presentation G) {k n} (le : k ≤ n) :
    (round L k).known ⊆ (round L n).known ∧
    (round L k).tables ⊆ (round L n).tables := by
  induction le with
  | refl => exact ⟨List.Subset.refl _,List.Subset.refl _⟩
  | step _ ih => exact ⟨fun _ h => List.mem_append_left _ (ih.1 h),
      fun _ h => List.mem_cons_of_mem _ (ih.2 h)⟩

def Seen (L : Presentation G) (j : Judgment) : Prop := ∃ n, j ∈ (round L n).known

private theorem common {α : Type} {xs : List α} {P : Nat → α → Prop}
    (eventual : ∀ a ∈ xs, ∃ k, ∀ n ≥ k, P n a) :
    ∃ k, ∀ n ≥ k, ∀ a ∈ xs, P n a := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    rw [List.forall_mem_cons] at eventual
    obtain ⟨left,h⟩ := eventual.1
    obtain ⟨right,g⟩ := ih eventual.2
    exact ⟨max left right,fun n le => List.forall_mem_cons.mpr
      ⟨h n (le_trans (le_max_left ..) le),g n (le_trans (le_max_right ..) le)⟩⟩

variable {L : Presentation G} (cover : Covers L)

include cover in
theorem offered (γ : Context) {u} (granted : (G.supply (Seen L) γ).grant u) :
    ∃ k, ∀ n ≥ k, u ∈ table L (round L n).known n γ := by
  obtain ⟨j,issue,k,valid⟩ := granted
  let o : Offer G γ := ⟨u,j,issue⟩
  obtain ⟨m,hit⟩ := cover.2 γ o
  refine ⟨max k m,fun n le => List.mem_filterMap.mpr
    ⟨o,later hit n (le_trans (le_max_right ..) le),?_⟩⟩
  exact ite_eq_left ((grow L (le_trans (le_max_left ..) le)).1 valid)

include cover in
theorem snapshot {γ} (f : (G.supply (Seen L) γ).Batch) :
    ∃ (m : Table Context) (b : (G.supply (Seen L) γ).Batch) (k : Nat),
      b.rows = m γ ∧ f.rows ⊆ b.rows ∧ ∀ n ≥ k, m ∈ (round L n).tables := by
  obtain ⟨k,ready⟩ := common (P := fun n u => u ∈ table L (round L n).known n γ)
    (xs := f.rows) (fun u present => offered cover γ (f.approved u present))
  let m := table L (round L k).known k
  have authorized : ∀ u ∈ m γ, (G.supply (Seen L) γ).grant u :=
    fun _ h => table_sound L k (r := round L k) (fun _ known => ⟨k,known⟩) γ h
  exact ⟨m,⟨m γ,authorized⟩,k+1,rfl,ready k le_rfl,fun _ le =>
    (grow L le).2 (List.mem_cons_self ..)⟩

def Eventually (L : Presentation G) (q : Goal Context Judgment) : Prop :=
  ∃ k, ∀ n ≥ k, check L n q = true

private theorem observe {α : Type} [DecidableEq α] {γ} {q : Goal Context Judgment}
    {values : Engine.RelationEnv → Nat → List α} {a : α}
    (test : ∀ n, check L n q = ((round L n).tables.any fun m => decide (a ∈ values (provider G m γ) n)))
    (f : (G.supply (Seen L) γ).Batch)
    (accept : ∀ b : (G.supply (Seen L) γ).Batch, f.rows ⊆ b.rows →
      ∃ k, ∀ n ≥ k, a ∈ values b.provider n)
    (cover : Covers L) : Eventually L q := by
  obtain ⟨m,b,k,eq,grows,present⟩ := snapshot cover f
  obtain ⟨j,recognized⟩ := accept b grows
  refine ⟨max k j,fun n le => ?_⟩
  rw [test]
  refine List.any_eq_true.mpr ⟨m,present n (le_trans (le_max_left ..) le),decide_eq_true ?_⟩
  simpa only [Supply.Batch.provider,provider,eq,System.supply] using
    recognized n (le_trans (le_max_right ..) le)

include cover in
theorem eventual (q : Goal Context Judgment) (ok : G.holds (Seen L) q) :
    Eventually L q := by
  cases q with
  | claim j =>
    obtain ⟨k,h⟩ := ok
    exact ⟨k,fun _ le => decide_eq_true ((grow L le).1 h)⟩
  | equal γ s t =>
    obtain ⟨f,eq⟩ := ok
    apply observe (γ := γ) (a := t)
      (values := fun e n => ConditionalSearch.representatives [s] e (G.language γ) n s)
      (fun _ => rfl) f _ cover
    exact fun b h => (ConditionalSearch.representatives_exact [s] b.provider (G.language γ) s).complete t
      (Supply.Batch.mono h _ _ eq)
  | contract γ s w t =>
    obtain ⟨f,hit⟩ := ok
    apply observe (γ := γ) (a := w)
      (values := fun e => witnesses (G.language γ) e s t) (fun _ => rfl) f _ cover
    exact fun b h => (witnesses_exact (G.language γ) b.provider s t).complete w
      ((G.supply (Seen L) γ).contract_mono h hit)
  | step γ s t =>
    obtain ⟨f,hit⟩ := ok
    apply observe (γ := γ) (a := t)
      (values := fun e n => next (G.language γ) e n s)
      (fun _ => rfl) f _ cover
    exact fun b h => (steps (G.language γ) b.provider s).complete t ((G.supply (Seen L) γ).step_mono h hit)
  | path γ s t =>
    obtain ⟨f,p⟩ := ((G.supply (Seen L) γ).path_iff).mpr ok
    apply observe (γ := γ) (a := t)
      (values := fun e n => boundedEndpoints (next (G.language γ) e) n s)
      (fun _ => rfl) f _ cover
    intro b h
    apply (paths (G.language γ) b.provider s).complete t
    refine Relation.ReflTransGen.mono ?_ _ _ p
    intro a b x
    exact (G.supply (Seen L) γ).step_mono h x

include cover in
theorem model : G.Model (Seen L) := by
  intro i premises
  obtain ⟨k,all⟩ := common (P := fun n q => check L n q = true) (xs := G.premises i)
    (fun q m => eventual cover q (premises q m))
  obtain ⟨j,found⟩ := cover.1 i
  let n := max j k
  refine ⟨n+1,List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩)⟩
  · exact later found n (le_max_left ..)
  · exact List.all_eq_true.mpr (all n (le_max_right ..))

include cover in
theorem search_iff (q : Goal Context Judgment) :
    (∃ n, check L n q = true) ↔ G.Valid q := by
  constructor
  · exact fun ⟨_,h⟩ => sound L h
  · intro h
    obtain ⟨k,answer⟩ := eventual cover q (h _ (model cover))
    exact ⟨k,answer k le_rfl⟩

include cover in
theorem returns_iff (q : Goal Context Judgment) :
    (∃ tree, JudgmentCalls.returns G.layout q tree) ↔ ∃ n, check L n q = true :=
  (G.answers_iff q).trans (search_iff cover q).symm

end Search
end Mettapedia.GSLT.Compilation.Correctness.JointDerivation
