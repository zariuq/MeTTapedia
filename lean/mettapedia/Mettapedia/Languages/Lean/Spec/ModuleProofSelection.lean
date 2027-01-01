module

public import Mettapedia.Languages.Lean.Spec.ModuleProofAccess
public import Mettapedia.Machines.ProviderChoice

/-!
# Repeated theorem names in an import table

Consider a compatible class after the conflict check has established
one name, universe arity and statement. Each provider has a proof.
The public entry can be either that proof or its signature. Selection
prefers a proof and breaks ties in module order. A retained index for
the first occurrence can thus refer to a different proof.

Keep selection, checking the selected provider, and permission to read
the checked body separate. The proof of the common statement and the
identity of the proof supplied by a particular module are distinct
observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Repeated

open _root_.Lean (Name)
open Mettapedia.Machines.ProviderChoice

structure Entry (K : Type) where
  token : K
  owner : Name
  proof : Expr
  full : Bool

variable {K : Type} {a b : Entry K} {as : List (Entry K)}
  {n : Name} {u : Nat} {t : Expr} {r : Revision}

def actual (n : Name) (u : Nat) (t : Expr) (x : Entry K) :=
  ConstInfo.thmInfo n u t x.proof

def interface (n : Name) (u : Nat) (t : Expr) (x : Entry K) :=
  showProof x.full (actual n u t x)

theorem granted (x : Entry K) :
    Presents (actual n u t x) (interface n u t x) := by
  cases h : x.full
  · simpa [interface,actual,showProof,h] using Presents.theoremBody n u t x.proof
  · simpa [interface,actual,showProof,h] using Presents.full (actual n u t x)

theorem grant (x : Entry K) :
    Grants x.full (actual n u t x) (interface n u t x) := by
  intro _ _ _ _ _
  cases h : x.full <;> simp [actual,interface,showProof,h,header,statement]

/-- At the interface alone a signature may come from either provider.
A visible proof has to be the very proof in its implementation. -/
theorem first_iff :
    Presents (actual n u t a) (interface n u t b) ↔ b.full = false ∨ a.proof = b.proof := by
  cases h : b.full with
  | false =>
    refine iff_of_true ?_ (Or.inl rfl)
    simpa [interface,actual,showProof,h,header,statement,ConstInfo.name,
      ConstInfo.type,ConstInfo.uvars,ConstInfo.isPartial,ConstInfo.isUnsafe] using
      Presents.theoremBody n u t a.proof
  | true =>
    simp only [interface,actual,showProof,h,↓reduceIte,Bool.true_eq_false,false_or]
    constructor
    · intro offered
      have eq := offered.sufficient (Presents.full _) (r := .v436) rfl
      simpa [exposed,eq_comm] using eq
    · intro same
      rw [same]
      exact .full _

/-- A proof body can be observed through the earlier kernel precisely
when this client received it. After provider checking, the newer
revision hides it even from a full import. -/
theorem identical_iff :
    exposed r (showProof b.full (actual n u t a)) = exposed r (interface n u t b) ↔
      r = .v438 ∨ b.full = false ∨ a.proof = b.proof := by
  cases r <;> cases h : b.full <;>
    simp [actual,interface,showProof,h,exposed,header,statement,ConstInfo.name,
      ConstInfo.type,ConstInfo.uvars,ConstInfo.isPartial,ConstInfo.isUnsafe]

abbrev pick (first : Entry K) (rest : List (Entry K)) := winner Entry.full first rest

theorem visibility :
    (pick a as).full = true ↔ ∃ x ∈ a :: as, x.full = true := full_iff

theorem precedence (a b : Entry K) :
    pick a [b] = if b.full || !a.full then b else a := rfl

theorem join (a b : Entry K) (as bs : List (Entry K)) :
    pick a (as ++ b :: bs) = prefer Entry.full (pick a as) (pick b bs) :=
  regroup _ _ _ _ _

/-- A provider lookup itself may fail. Its result can encode the
complete declaration check, with an independent failure reason. -/
def consult {R : Type} (inspect : Name → ConstInfo → R)
    (n : Name) (u : Nat) (t : Expr) (x : Entry K) :=
  inspect x.owner (actual n u t x)

theorem resolve [DecidableEq K] {R : Type} (inspect : Name → ConstInfo → R)
    (identity : ∀ i ∈ a :: as, ∀ j ∈ a :: as, i.token = j.token →
      i.owner = j.owner ∧ i.proof = j.proof) :
    recover Entry.token (consult inspect n u t) (a :: as) (pick a as) =
      some (inspect (pick a as).owner (actual n u t (pick a as))) := by
  apply selected (strong := Entry.full) (see := consult inspect n u t)
  intro x hx y hy same
  obtain ⟨owner,proof⟩ := identity x hx y hy same
  simp only [consult,actual,owner,proof]

/-- The selected entry is usable exactly when an observer's status
for that provider is positive. No alternative proof gets a vote. -/
theorem check_iff [DecidableEq K] (check : Name → ConstInfo → Bool)
    (identity : ∀ i ∈ a :: as, ∀ j ∈ a :: as, i.token = j.token →
      i.owner = j.owner ∧ i.proof = j.proof) :
    recover Entry.token (consult check n u t) (a :: as) (pick a as) = some true ↔
      check (pick a as).owner (actual n u t (pick a as)) = true := by
  rw [resolve check identity,Option.some.injEq]

/-- Installing the provider's representation gives exactly the
declaration observable by this caller, including any permitted body. -/
theorem selected_interface (x : Entry K) :
    exposed r (showProof x.full (store (hasDefinition (interface n u t x)) (actual n u t x))) =
      exposed r (interface n u t x) :=
  recovered (granted x) (grant x)

/-- Already with two visible proofs, retaining the first module index
and matching only the statement loses a valid interface. -/
theorem wrong_first (full : b.full = true) (different : a.proof ≠ b.proof) :
    ¬ Presents (actual n u t a) (interface n u t (pick a [b])) ∧
    Presents (actual n u t b) (interface n u t (pick a [b])) := by
  have won : pick a [b] = b := by simp [precedence,full]
  rw [won]
  exact ⟨fun h => (first_iff.mp h).elim (by simp [full]) different,granted b⟩

/-- A former signature does not take precedence over a later body.
A later signature cannot erase an earlier body. -/
theorem orders (full : a.full = true) (hidden : b.full = false) :
    pick a [b] = a ∧ pick b [a] = a := by
  simp [precedence,full,hidden]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Repeated
