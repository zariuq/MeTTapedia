module

public import Mettapedia.Machines.BinderDemand
public import Mettapedia.Machines.EqualityOptimality

/-!
# Solving a suspended substitution against a fixed target

A slot under d binders must be the lift by d of a term in the
argument row. Lower the proposed subtree and check the lift to rule
out capture. An index beyond the end of the row is rigid. Every
occurrence of a slot contributes a requirement, so an inconsistent
pair of occurrences rules out every row, before any row is read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Plans.Target

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms (lower lower_lift)

variable {H : Type}

abbrev Row (H : Type) := Nat → Term H
abbrev Entries (H : Type) := List (Nat × Term H)

def satisfies (row : Row H) (entries : Entries H) :=
  ∀ c ∈ entries, row c.1 = c.2

def fits (row : Row H) : Option (Entries H) → Prop
  | none => False
  | some entries => satisfies row entries

def join (xs ys : Option (Entries H)) : Option (Entries H) := do
  let left ← xs
  let right ← ys
  return left ++ right

theorem fits_join (row : Row H) (xs ys : Option (Entries H)) :
    fits row (join xs ys) ↔ fits row xs ∧ fits row ys := by
  cases xs <;> cases ys <;> simp [fits,join]
  exact List.forall_mem_append

variable [DecidableEq H]

def rigid (x y : Term H) : Option (Entries H) :=
  if Images.same x y then some [] else none

theorem fits_rigid (row : Row H) (x y : Term H) :
    fits row (rigid x y) ↔ x = y := by
  simp only [rigid]
  split <;> simp_all [fits,satisfies,Images.same_iff]

def slot (width i d : Nat) (t : Term H) : Option (Entries H) :=
  if i < width then
    let x := lower 0 d t
    if Images.same (Term.lift 0 d x) t then some [(i,x)] else none
  else rigid (.idx (i - width + d)) t

theorem fits_slot (row : Row H) (width i d : Nat) (t : Term H) :
    fits row (slot width i d t) ↔ Term.lift 0 d (atWidth width row i) = t := by
  by_cases inside : i < width
  · simp only [slot,inside,↓reduceIte,atWidth]
    constructor
    · intro ok
      split at ok
      · rename_i hit
        have eq := ok _ List.mem_cons_self
        change row i = lower 0 d t at eq
        rw [eq]
        exact (Images.same_iff ..).mp hit
      · contradiction
    · rintro rfl
      rw [lower_lift]
      simp [Images.same_iff,fits,satisfies]
  · simp [slot,inside,atWidth,fits_rigid,Term.lift]

mutual
  def collect (width : Nat) : Plan H → Term H → Option (Entries H)
    | .keep x, y => rigid x y
    | .argument i d, y => slot width i d y
    | .rebuild h ps, .node g ys => if h = g then collectFields width ps ys else none
    | .rebuild .., .idx _ => none

  def collectFields (width : Nat) : Parts H → Fields H → Option (Entries H)
    | .nil, .nil => some []
    | .cons n p ps, .cons m t ys =>
      if n = m then join (collect width p t) (collectFields width ps ys) else none
    | _, _ => none
end

mutual
  theorem correct (width : Nat) (row : Row H) : ∀ (p : Plan H) (t : Term H),
      fits row (collect width p t) ↔ run (atWidth width row) p = t
    | .keep x, y => fits_rigid row x y
    | .argument i d, y => fits_slot row width i d y
    | .rebuild h ps, .node g ys => by
      by_cases eq : h = g
      · simp [collect,eq,run,correctFields width row ps ys]
      · simp [collect,eq,run,fits]
    | .rebuild .., .idx _ => by simp [collect,run,fits]

  theorem correctFields (width : Nat) (row : Row H) : ∀ (ps : Parts H) (ys : Fields H),
      fits row (collectFields width ps ys) ↔ runFields (atWidth width row) ps = ys
    | .nil, .nil => by simp [collectFields,fits,satisfies,runFields]
    | .cons n p ps, .cons m t ys => by
      by_cases eq : n = m
      · simp [collectFields,eq,fits_join,correct width row p t,correctFields width row ps ys,runFields]
      · simp [collectFields,eq,runFields,fits]
    | .cons .., .nil | .nil, .cons .. => by simp [collectFields,runFields,fits]
end

/-- Only supported entries have prescribed values. -/
def assign : Entries H → Row H
  | [] => Term.idx
  | (i,x) :: rest => Function.update (assign rest) i x

omit [DecidableEq H] in
theorem solved {row : Row H} {cs : Entries H} (ok : satisfies row cs) :
    satisfies (assign cs) cs := by
  induction cs with
  | nil => simp [satisfies]
  | cons c cs ih =>
    obtain ⟨i,x⟩ := c
    have head : row i = x := ok _ List.mem_cons_self
    have prior := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    rintro ⟨j,t⟩ hit
    have current : row j = t := ok (j,t) hit
    by_cases same : j = i
    · subst j
      simpa [assign] using head.symm.trans current
    · have inside : (j,t) ∈ cs := (List.mem_cons.mp hit).resolve_left (by simp [same])
      simpa [assign,same] using prior (j,t) inside

def solve (width : Nat) (p : Plan H) (t : Term H) : Option (Row H) := do
  let requirements ← collect width p t
  let answer := assign requirements
  if requirements.all (fun c => Images.same (answer c.1) c.2) then some answer else none

theorem found {width : Nat} {p : Plan H} {t : Term H} {row : Row H}
    (hit : solve width p t = some row) : image width p row = t := by
  apply (correct width row p t).mp
  cases h : collect width p t with
  | none => simp [solve,h] at hit
  | some xs =>
    simp [solve,h,List.all_eq_true,Images.same_iff] at hit
    obtain ⟨ok,rfl⟩ := hit
    exact fun c hit => ok c.1 c.2 hit

theorem complete {width : Nat} {p : Plan H} {t : Term H} {row : Row H}
    (eq : image width p row = t) : (solve width p t).isSome := by
  have yes := (correct width row p t).mpr eq
  cases h : collect width p t with
  | none => rw [h] at yes; contradiction
  | some xs =>
    rw [h] at yes
    have ok : xs.all (fun c => Images.same (assign xs c.1) c.2) = true :=
      List.all_eq_true.mpr (fun c used => (Images.same_iff ..).mpr (solved yes c used))
    simp [solve,h,ok]

end Mettapedia.Machines.Delayed.BindingTrees.Plans.Target
