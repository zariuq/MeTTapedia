module

public import Mathlib.Data.List.Basic

/-!
# Local observations of a derivation under binders

A question asks for one aspect of a row in a context. Its reply can be
absent. A rule has to be valid at every context after its premises have
been supplied. Binding a row discharges only the questions about that
row and reindexes the outer ones. Two occurrences remain two questions,
even when both refer to the same entry.

The ordered list records what suffices to move a particular argument.
An alternative argument for the same proposition can use different
observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ContextReads

variable {D K V : Type} {Γ Δ : List D} {a b : List (Nat × K)}
    {P Q R : List D → Prop}

def reply (view : K → D → V) (ctx : List D) (q : Nat × K) :=
  ctx[q.1]?.map (view q.2)

def Agrees (view : K → D → V) (Γ Δ : List D) (qs : List (Nat × K)) :=
  ∀ q ∈ qs, reply view Δ q = reply view Γ q

def discharge (qs : List (Nat × K)) :=
  qs.filterMap fun
    | (0, _) => none
    | (i+1, k) => some (i,k)

theorem mem_discharge (i : Nat) (k : K) :
    (i,k) ∈ discharge a ↔ (i+1,k) ∈ a := by
  constructor
  · intro h
    obtain ⟨⟨j,l⟩,member,eq⟩ := List.mem_filterMap.mp h
    cases j with
    | zero => cases eq
    | succ j =>
      cases Option.some.inj eq
      exact member
  · exact fun h => List.mem_filterMap.mpr ⟨(i+1,k),h,rfl⟩

variable {view : K → D → V}

theorem agrees_cons (d : D) :
    Agrees view (d :: Γ) (d :: Δ) a ↔ Agrees view Γ Δ (discharge a) := by
  constructor
  · rintro same ⟨i,k⟩ h
    exact same (i+1,k) ((mem_discharge i k).mp h)
  · rintro same ⟨i,k⟩ h
    cases i with
    | zero => rfl
    | succ i => exact same (i,k) ((mem_discharge i k).mpr h)

theorem agrees_append :
    Agrees view Γ Δ (a ++ b) ↔ Agrees view Γ Δ a ∧ Agrees view Γ Δ b := by
  simp [Agrees, List.mem_append, or_imp, forall_and]

/-- Assumptions are made only through queries. The other constructors
compose inferences that hold uniformly over their ambient context. -/
inductive Uses (view : K → D → V) : List D → List (Nat × K) → (List D → Prop) → Prop
  | ask {Γ : List D} (q : Nat × K) :
      Uses view Γ [q] (fun Δ => reply view Δ q = reply view Γ q)
  | pure {Γ : List D} {P : List D → Prop} (build : ∀ Δ, P Δ) : Uses view Γ [] P
  | map {Γ : List D} {a : List (Nat × K)} {P Q : List D → Prop} (rule : ∀ Δ, P Δ → Q Δ) :
      Uses view Γ a P → Uses view Γ a Q
  | join {Γ : List D} {a b : List (Nat × K)} {P Q R : List D → Prop} (rule : ∀ Δ, P Δ → Q Δ → R Δ) :
      Uses view Γ a P → Uses view Γ b Q → Uses view Γ (a ++ b) R
  | under {Γ : List D} {a : List (Nat × K)} {P : List D → Prop} (d : D) :
      Uses view (d :: Γ) a P → Uses view Γ (discharge a) (fun Δ => P (d :: Δ))

theorem Uses.move (derivation : Uses view Γ a P) : Agrees view Γ Δ a → P Δ := by
  induction derivation generalizing Δ with
  | ask q => exact fun same => same q (by simp)
  | pure build => exact fun _ => build _
  | map rule _ ih => exact fun same => rule _ (ih same)
  | join rule _ _ left right =>
    intro same
    obtain ⟨l,r⟩ := agrees_append.mp same
    exact rule _ (left l) (right r)
  | under d _ ih => exact fun same => ih ((agrees_cons d).mpr same)

theorem Uses.holds (derivation : Uses view Γ a P) : P Γ :=
  derivation.move fun _ _ => rfl

theorem Uses.ignores (derivation : Uses view Γ a P) (i : Nat)
    (miss : ∀ k, (i,k) ∉ a) (d : D) : P (Γ.set i d) := by
  apply derivation.move
  rintro ⟨j,k⟩ hit
  have ne : j ≠ i := by rintro rfl; exact miss k hit
  simp [reply, Ne.symm ne]

/-- Hide the list when constructing a derivation by induction on a
proof whose type carries no read information. -/
def Tracked (view : K → D → V) (Γ : List D) (P : List D → Prop) :=
  ∃ a, Uses view Γ a P

theorem Tracked.pure (build : ∀ Δ, P Δ) : Tracked view Γ P :=
  ⟨_, .pure build⟩

theorem Tracked.map (p : Tracked view Γ P) (rule : ∀ Δ, P Δ → Q Δ) :
    Tracked view Γ Q := by
  obtain ⟨_,arg⟩ := p
  exact ⟨_, .map rule arg⟩

theorem Tracked.join (p : Tracked view Γ P) (q : Tracked view Γ Q)
    (rule : ∀ Δ, P Δ → Q Δ → R Δ) : Tracked view Γ R := by
  obtain ⟨_,left⟩ := p
  obtain ⟨_,right⟩ := q
  exact ⟨_, .join rule left right⟩

theorem Tracked.under {d : D} (p : Tracked view (d :: Γ) P) :
    Tracked view Γ (fun Δ => P (d :: Δ)) := by
  obtain ⟨_,arg⟩ := p
  exact ⟨_, .under d arg⟩

theorem Tracked.pair (p : Tracked view Γ P) (q : Tracked view Γ Q) :
    Tracked view Γ (fun Δ => P Δ ∧ Q Δ) :=
  p.join q fun _ => And.intro

theorem Tracked.onlyIf {guard : Prop} (p : guard → Tracked view Γ P) :
    Tracked view Γ (fun Δ => guard → P Δ) := by
  by_cases h : guard
  · exact (p h).map fun _ yes _ => yes
  · exact .pure fun _ cond => (h cond).elim

theorem Tracked.family {n : Nat} {test : Fin n → List D → Prop}
    (p : ∀ i, Tracked view Γ (test i)) : Tracked view Γ (fun Δ => ∀ i, test i Δ) := by
  induction n with
  | zero => exact .pure fun _ i => i.elim0
  | succ n ih =>
    have tail := ih (test := fun i => test i.succ) (fun i => p i.succ)
    exact (p 0).join tail fun _ h t => Fin.cases h t

theorem hidden_row_and_repetition (k l : K) :
    discharge [(1,k),(0,l),(1,k)] = [(0,k),(0,k)] := rfl

/-- Extending a context changes a negative lookup even if every
previously present entry still has its old value. -/
theorem missing_matters (read : K → D → V) (k : K) (d : D) :
    ¬Agrees read [] [d] [(0,k)] := by
  intro same
  cases same (0,k) (by simp)

end Mettapedia.Machines.Places.ContextReads
