module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.MultipleMovements

/-!
# A finite path to an argument of an open expression

At a constructor, choose a licensed field and leave the other
arguments fixed. At a binder, move the hole into the extended
context. A path ends exactly at the chosen variable with the required
type and binding width.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column.Hole

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

variable {P : Program} {active : Bool} {n k m w : Nat} {i : Hole k} {t v : Term k}

/-- The outer constructor can already be displayed at a type
convertible to its inferred type. -/
def Around (P : Program) (active : Bool) (i : Hole k) (v : Term k) :=
  ∀ {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {σ τ : Assignment k n} {x y : P.State} {u z : Endpoint n}
    (l : AtPoint P.root ⟨_,Γ,hs,u⟩) (r : AtPoint P.root ⟨_,Γ,hs,z⟩),
    i.SameElsewhere σ τ →
    View i.width Γ hs (i.endpoint σ) (i.endpoint τ) x y →
    u.value = subst σ v → z.value = subst τ v →
    SameFibre (P := P) ⟨_,l⟩ ⟨_,r⟩ → Passage active x y ⟨_,l⟩ ⟨_,r⟩

theorem Around.transmits (ok : Around P active i v) (t : Term k) :
    Transmits P active i 0 t v := by
  intro n Γ hs σ τ x y off link same typed typed'
  have level : Level (P := P) ⟨_,typed⟩ ⟨_,typed'⟩ :=
    (Program.level_iff (P := P) (x := ⟨_,typed⟩) (y := ⟨_,typed'⟩) rfl rfl).mpr same
  exact ⟨_,_,⟨_,rfl,rfl⟩,ok typed typed' off link rfl rfl level.compatible⟩

local instance : DecidableEq ConstructorNames.Interpretation := DependentGuardStageTransport.decEqInterp

/-- Only use fields of the very same interpreted constructor.
Coincidence of their printed names is insufficient. -/
def matching (op : ConstructorNames.Interpretation) (j : Fin op.before.arity) (d : Column) :
    Option Nat :=
  if eq : d.head = op then
    if (eq ▸ d.slot : Fin op.before.arity) = j then some d.width else none
  else none

theorem matching_iff {op : ConstructorNames.Interpretation} {j : Fin op.before.arity}
    {d : Column} {w : Nat} : matching op j d = some w ↔ d = ⟨op,j,w⟩ := by
  obtain ⟨p,l,v⟩ := d
  by_cases eq : p = op
  · subst p
    simp [matching]
  · simp [matching,eq]

def everyCopy (P : Program) (active : Bool) (i : Hole k) (v : Term k)
    (check : Nat → Term k → Term k → Bool) :=
  (available P active).any fun anchor =>
    (unpack anchor.head v).any fun xs =>
      (List.finRange anchor.head.before.arity).all fun j =>
        decide (i.slot ∉ (xs j).support) ||
          (available P active).any fun d =>
            d.independent && (matching anchor.head j d).any fun w =>
              check w (subst xs (anchor.head.before.arguments.lookup j)) (xs j)

theorem everyCopy_sound (h : Region P) {check : Nat → Term k → Term k → Bool}
    (sound : ∀ {w t v}, check w t v → Transmits P active i w t v) (chosen : everyCopy P active i v check) :
    Around P active i v := by
  obtain ⟨anchor,_,hit⟩ := List.any_eq_true.mp chosen
  obtain ⟨xs,read,ok⟩ := (Option.any_eq_true ..).mp hit
  have found := unpack_head _ _ _ read
  intro n Γ hs σ τ x y u z l r off link left right common
  obtain ⟨s,v⟩ := u
  obtain ⟨t,v'⟩ := z
  dsimp only at left right
  subst v v'
  revert l r
  rw [← found,substitute_constructor,substitute_constructor]
  intro l r common
  let op := anchor.head
  let a := fun j => subst σ (xs j)
  let b := fun j => subst τ (xs j)
  have independent (j) (ne : a j ≠ b j) :
      ∃ w, (⟨op,j,w⟩ : Column) ∈ available P active ∧ Independent op j ∧
        check w (subst xs (op.before.arguments.lookup j)) (xs j) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok j (List.mem_finRange _)) with absent | use
    · exact (ne (i.unaffected off (of_decide_eq_true absent))).elim
    obtain ⟨d,mem,test⟩ := List.any_eq_true.mp use
    obtain ⟨free,width⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨w,here,works⟩ := (Option.any_eq_true ..).mp width
    obtain rfl := matching_iff.mp here
    exact ⟨_,mem,by simpa [Column.independent,Independent,op] using free,works⟩
  have same (j) : subst a (op.before.arguments.lookup j) = subst b (op.before.arguments.lookup j) := by
    refine (subst_eq_iff_agree_freeVariables ..).mpr fun q mem => ?_
    by_contra changed
    obtain ⟨_,_,known,_⟩ := independent q changed
    exact known.2 j mem
  have moves : Copies active x y Γ hs op a b := by
    intro j ne
    obtain ⟨w,mem,free,next⟩ := independent j ne
    have current := visible mem
    have p := argument current l (unpack_apply op a)
    have q := argument current r (unpack_apply op b)
    have go := sound next off link
    simp only [subst_comp] at go
    exact ⟨free,w,mem,go (same j) p q⟩
  have types := (Program.sameFibre_iff (P := P) (x := ⟨_,l⟩) (y := ⟨_,r⟩) rfl rfl).mp common
  have last := Alternatives.exchange h.retypes (.computation (.symm _ _ types)) r l
  exact (moves.pass h l last).display (t := ⟨s,ConstructorNames.apply op b⟩) h
    (.refl _) ⟨.computation types,.same _⟩

def enter (P : Program) (active : Bool) (i : Hole k) (v : Term k)
    (check : Nat → Term k → Term k → Bool) :=
  ((available P active).any fun c =>
    (unpack c.head v).any fun fields =>
      decide (∀ j, j ≠ c.slot → i.slot ∉ (fields j).support) &&
      check c.width (subst fields c.sort) (fields c.slot)) ||
  everyCopy P active i v check

theorem enter_sound (h : Region P) {check : Nat → Term k → Term k → Bool}
    (sound : ∀ {w t v}, check w t v → Transmits P active i w t v) (chosen : enter P active i v check) :
    Around P active i v := by
  rcases Bool.or_eq_true_iff.mp chosen with one | many
  case inr => exact everyCopy_sound h sound many
  obtain ⟨c,mem,hit⟩ := List.any_eq_true.mp one
  obtain ⟨xs,read,ok⟩ := (Option.any_eq_true ..).mp hit
  obtain ⟨free,test⟩ := Bool.and_eq_true_iff.mp ok
  have found := unpack_head _ _ _ read
  intro n Γ hs σ τ x y u z l r off link left right common
  let a := fun j => subst σ (xs j)
  let b := fun j => subst τ (xs j)
  have readAt {ρ : Assignment k n} : unpack c.head (subst ρ v) = some (fun j => subst ρ (xs j)) := by
    rw [← found,substitute_constructor,unpack_apply]
  have first : unpack c.head u.value = some a := left ▸ readAt
  have last : unpack c.head z.value = some b := right ▸ readAt
  have fixed (j) (ne : j ≠ c.slot) : a j = b j :=
    i.unaffected off ((of_decide_eq_true free) j ne)
  have typed : subst a c.sort = subst b c.sort :=
    lookup_agrees _ c.slot fun j lower => fixed j (ne_of_gt lower)
  have here := visible mem
  have src := argument here l first
  have dst := argument here r last
  have step := sound test (Γ := Γ) off link
  simp only [subst_comp] at step
  obtain ⟨X,Y,opened,output⟩ := step typed src dst
  have inside := View.atSlot (V := l) (W := r) first last (erase_agrees fixed) opened
  exact output.compose (inside.passage h mem common)

def follows (P : Program) (active : Bool) :
    Nat → {k : Nat} → Hole k → Nat → Term k → Term k → Bool
  | 0,_,_,_,_,_ => false
  | fuel+1,_,i,w,t,v =>
    if decide (w = i.width ∧ t = i.type ∧ v = .var i.slot) then true
    else match w,t,v with
    | 0,_,_ => enter P active i v (follows P active fuel i)
    | w+1,.pi _ b,.lam u => follows P active fuel i.lift w b u
    | _,_,_ => false

theorem follows_sound (h : Reopening.Admissible P) (fuel : Nat)
    (seen : follows P active fuel i w t v) : Transmits P active i w t v := by
  induction fuel generalizing k w with
  | zero => contradiction
  | succ f ih =>
    rw [follows.eq_def] at seen
    dsimp only at seen
    split at seen
    · rename_i last
      obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true last
      exact here P active i
    · split at seen
      · exact Around.transmits (enter_sound h.toRegion (fun yes => ih yes) seen) _
      · exact bind h (ih seen)
      · contradiction

/-- Descending through a constructor consumes an application. Passing
a local abstraction consumes a lambda. Variable and constant leaves
need one final inspection. -/
def depth : {k : Nat} → Term k → Nat
  | _,.app g x => max (depth g) (depth x) + 1
  | _,.lam x => depth x + 1
  | _,_ => 1

def encloses (P : Program) (active : Bool) (i : Hole k) (v : Term k) :=
  enter P active i v (follows P active (depth v) i)

theorem encloses_sound (h : Reopening.Admissible P) (yes : encloses P active i v) :
    Around P active i v :=
  enter_sound h.toRegion (fun checked => follows_sound h _ checked) yes

#print axioms encloses_sound

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column.Hole
