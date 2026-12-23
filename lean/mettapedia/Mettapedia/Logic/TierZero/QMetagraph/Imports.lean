module

public import Mettapedia.Logic.TierZero.QMetagraph.Projection

/-!
# Linking a proof article at a receiver

The sender requests an ordered vector of judgments. Each lookup key narrows
a local candidate set. The receiver checks the *whole* judgment in its own
selected world. The world must identify all relevant theory, policy and
provenance conditions. The result uses article-local positions. A physical
slot of the sender is never a citation.

No property of a key function is used. Even constant keys are safe when the
index contains only locally licensed entries. They can make retrieval slow.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Imports

open Mettapedia.Logic QDag

variable {K D J : Type}

abbrev Index (K D J : Type) := D → List (K × J)
abbrev Request (D J : Type) := List (D × J)

def Available (world : K) (index : Index K D J) (req : Request D J) : Prop :=
  ∀ r ∈ req, (world,r.2) ∈ index r.1

def Sound (world : K) (index : Index K D J) (valid : J → Prop) : Prop :=
  ∀ key claim, (world,claim) ∈ index key → valid claim

def bank (xs : List J) : Store Unit J :=
  ⟨fun _ => [], fun _ => xs.map some⟩

theorem at_local (xs : List J) (i : Nat) :
    Bank.lookup ((bank xs).bank ()) i = xs[i]? := by
  simp only [Bank.lookup, bank, List.getElem?_map]
  cases xs[i]? <;> rfl

/-- Local resolution supplies a relocation into any receiver store whose
index is backed by actual entries. The function can alias equal rows. It
preserves the full ordered vector, even in the presence of repeated uses. -/
theorem relocation {world : K} {index : Index K D J} {req : Request D J}
    {store : List J} (localOK : Sound world index (· ∈ store))
    (available : Available world index req) :
    ∃ move : Nat → Nat, ∀ i, i < req.length →
      store[move i]? = (req.map Prod.snd)[i]? := by
  induction req with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons r rs ih =>
    have mem := localOK _ _ (available r (List.mem_cons_self ..))
    obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨f,tail⟩ := ih (fun p h => available p (List.mem_cons_of_mem _ h))
    refine ⟨(fun i => Nat.casesOn i k f), ?_⟩
    intro i hi
    cases i with
    | zero => exact hit
    | succ i => exact tail i (Nat.lt_of_succ_lt_succ hi)

variable [DecidableEq K] [DecidableEq J]

def resolve (world : K) (index : Index K D J) : Request D J → Option (List J)
  | [] => some []
  | (key,j) :: req =>
    if (world,j) ∈ index key then (resolve world index req).map (j :: ·) else none

theorem resolve_iff {world : K} {index : Index K D J} {req : Request D J} {xs : List J} :
    resolve world index req = some xs ↔ Available world index req ∧ xs = req.map Prod.snd := by
  induction req generalizing xs with
  | nil => simp [resolve,Available,eq_comm]
  | cons r rs ih =>
    obtain ⟨key,j⟩ := r
    by_cases h : (world,j) ∈ index key
    · simp [resolve,h,ih,Available,eq_comm]
    · simp [resolve,h,Available]

theorem resolved {world : K} {index : Index K D J} {req : Request D J} {xs : List J}
    {valid : J → Prop} (localOK : Sound world index valid)
    (ok : resolve world index req = some xs) : ∀ x ∈ xs, valid x := by
  obtain ⟨present,rfl⟩ := resolve_iff.mp ok
  intro x mem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  exact localOK _ _ (present r hr)

/-- Successful receivers recover identical operands including duplicates,
even if they use different indexing schemes and worlds. Their authority
to use the operands is a separate, local question. -/
theorem order_agreement {L E : Type} [DecidableEq L]
    {world : K} {other : L} {i : Index K D J} {j : Index L E J}
    {a : Request D J} {b : Request E J} {xs ys}
    (same : a.map Prod.snd = b.map Prod.snd)
    (one : resolve world i a = some xs) (two : resolve other j b = some ys) : xs = ys :=
  (resolve_iff.mp one).2.trans (same.trans (resolve_iff.mp two).2.symm)

theorem licensed {world : K} {index : Index K D J} {req : Request D J} {xs}
    {rules : List J → J → Prop} (trusted : Sound world index (Derives rules))
    (ok : resolve world index req = some xs) :
    Authority.Licensed rules (bank xs).bank := by
  rintro ⟨⟩ i x h
  rw [at_local] at h
  exact resolved trusted ok x (List.mem_of_getElem? h)

variable {rules : List J → J → Prop} (w : RuleWitness.{0,0} rules)

def deliver (world : K) (index : Index K D J) (req : Request D J)
    (body : Authority.Proof w Unit) : Option J := do
  let xs ← resolve world index req
  let (claim,_) ← Authority.evaluate w (bank xs) body
  return claim

theorem deliver_sound {world : K} {index : Index K D J} {req : Request D J}
    {body : Authority.Proof w Unit} {claim}
    (trusted : Sound world index (Derives rules))
    (ok : deliver w world index req body = some claim) :
    Derives rules claim := by
  simp [deliver, Option.bind_eq_some_iff] at ok
  obtain ⟨xs,linked,_,checked⟩ := ok
  exact (Authority.sound w (licensed trusted linked) checked).1

theorem deliver_iff (world : K) (index : Index K D J) (req : Request D J) (claim : J)
    (trusted : Sound world index (Derives rules)) :
    (∃ body, deliver w world index req body = some claim) ↔
      Available world index req ∧ Derives rules claim := by
  constructor
  · rintro ⟨body, h⟩
    refine ⟨?_,deliver_sound w trusted h⟩
    simp [deliver, Option.bind_eq_some_iff] at h
    obtain ⟨_,ok,_⟩ := h
    exact (resolve_iff.mp ok).1
  · rintro ⟨hits,d⟩
    have link := resolve_iff.mpr ⟨hits, rfl⟩
    obtain ⟨body,h⟩ := (Authority.exact_at w (fun _ => ()) (bank _)
      (licensed trusted link) claim).mpr d
    exact ⟨body, by simp [deliver,link,h]⟩

end Mettapedia.Logic.TierZero.QMetagraph.Imports
