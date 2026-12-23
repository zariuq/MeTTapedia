module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoTheory

/-!
# Formulas of the Peano page and instances of its axioms

The 18 operations of the page as functions on its terms (`Im`, `No`, …, `Mul`), and instances of the definitions and
axioms: those that are needed to replace a number by an equal one, and `peano1` with the definition of `!=`. The
instances are read off the clauses that are computed from the table (`tablePage`), at arbitrary terms of the page.

`Holds D p` says that the set of sequents `D` contains `theorem(p)`, whatever the hypotheses are.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (Instances Equality equation writtenAt writtenAtVar writtenBelow one two three four
  written_eq writtenAt_eq writtenAtVar_eq writtenBelow_eq)

variable {V : Type} {B : Frame (Constructor.signature (Terms constructors) V)} {Ω Ω' : List (Ty H V)}

/-! ## Operations -/

/-- The table on the page. -/
abbrev Λ : Layout peano.termSignature constructors V := layout noSort

/-- A term of the page at a sort of the table. -/
abbrev E (B : Frame (Constructor.signature (Terms constructors) V)) (Ω : List (Ty H V)) (s : Nat) := Tm B Ω (Λ.srt s)

/-- The signature of the terms. -/
abbrev Sg (B : Frame (Constructor.signature (Terms constructors) V)) := ParametricSource.ParameterTerms (Terms constructors) B

def Im (p q : E B Ω wff) : E B Ω wff :=
  Λ.applied ⟨0, ⟨[may wff, may wff], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! p) (kernel! q))
def No (p : E B Ω wff) : E B Ω wff := Λ.applied ⟨1, ⟨[may wff], wff, ∅⟩, by kernel_rfl, rfl⟩ (one (kernel! p))
def An (p q : E B Ω wff) : E B Ω wff :=
  Λ.applied ⟨2, ⟨[may wff, may wff], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! p) (kernel! q))
def Iff (p q : E B Ω wff) : E B Ω wff :=
  Λ.applied ⟨3, ⟨[may wff, may wff], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! p) (kernel! q))
def Tru : E B Ω wff := Λ.applied ⟨4, ⟨[], wff, ∅⟩, by kernel_rfl, rfl⟩ fun i => i.elim0
def Al (p : E B (sortOf nat :: Ω) wff) : E B Ω wff :=
  Λ.applied ⟨5, ⟨[.bound nat, may wff {0}], wff, ∅⟩, by kernel_rfl, rfl⟩ (one (kernel! p))
def Ex (p : E B (sortOf nat :: Ω) wff) : E B Ω wff :=
  Λ.applied ⟨6, ⟨[.bound nat, may wff {0}], wff, ∅⟩, by kernel_rfl, rfl⟩ (one (kernel! p))
def Eq (a b : E B Ω nat) : E B Ω wff :=
  Λ.applied ⟨7, ⟨[may nat, may nat], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! a) (kernel! b))
def Ne (a b : E B Ω nat) : E B Ω wff :=
  Λ.applied ⟨8, ⟨[may nat, may nat], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! a) (kernel! b))
def Sb (a : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) : E B Ω wff :=
  Λ.applied ⟨9, ⟨[may nat, .bound nat, may wff {1}], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! a) (kernel! p))
def Ab (p : E B (sortOf nat :: Ω) wff) : E B Ω set :=
  Λ.applied ⟨10, ⟨[.bound nat, may wff {0}], set, ∅⟩, by kernel_rfl, rfl⟩ (one (kernel! p))
def El (a : E B Ω nat) (A : E B Ω set) : E B Ω wff :=
  Λ.applied ⟨11, ⟨[may nat, may set], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! a) (kernel! A))
def Eqs (A C : E B Ω set) : E B Ω wff :=
  Λ.applied ⟨12, ⟨[may set, may set], wff, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! A) (kernel! C))
def Zero : E B Ω nat := Λ.applied ⟨13, ⟨[], nat, ∅⟩, by kernel_rfl, rfl⟩ fun i => i.elim0
def Suc (a : E B Ω nat) : E B Ω nat := Λ.applied ⟨14, ⟨[may nat], nat, ∅⟩, by kernel_rfl, rfl⟩ (one (kernel! a))
def The (A : E B Ω set) : E B Ω nat := Λ.applied ⟨15, ⟨[may set], nat, ∅⟩, by kernel_rfl, rfl⟩ (one (kernel! A))
def Add (a b : E B Ω nat) : E B Ω nat :=
  Λ.applied ⟨16, ⟨[may nat, may nat], nat, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! a) (kernel! b))
def Mul (a b : E B Ω nat) : E B Ω nat :=
  Λ.applied ⟨17, ⟨[may nat, may nat], nat, ∅⟩, by kernel_rfl, rfl⟩ (two (kernel! a) (kernel! b))

/-- A term below a new number variable. -/
abbrev up {s : Nat} (t : E B Ω s) : E B (sortOf nat :: Ω) s := weaken (S := Sg B) t

/-- The new number variable. -/
abbrev new : E B (sortOf nat :: Ω) nat := .var .zero

section
variable (ρ : Ren (Sg B) Ω Ω')
theorem rename_Im (p q : E B Ω wff) : rename ρ (Im p q) = Im (rename ρ p) (rename ρ q) := by kernel_rfl
theorem rename_No (p : E B Ω wff) : rename ρ (No p) = No (rename ρ p) := by kernel_rfl
theorem rename_Iff (p q : E B Ω wff) : rename ρ (Iff p q) = Iff (rename ρ p) (rename ρ q) := by kernel_rfl
theorem rename_Al (p : E B (sortOf nat :: Ω) wff) : rename ρ (Al p) = Al (rename (liftRen ρ [sortOf nat]) p) := by
  kernel_rfl
theorem rename_Ex (p : E B (sortOf nat :: Ω) wff) : rename ρ (Ex p) = Ex (rename (liftRen ρ [sortOf nat]) p) := by
  kernel_rfl
theorem rename_Eq (a b : E B Ω nat) : rename ρ (Eq a b) = Eq (rename ρ a) (rename ρ b) := by kernel_rfl
theorem rename_Ab (p : E B (sortOf nat :: Ω) wff) : rename ρ (Ab p) = Ab (rename (liftRen ρ [sortOf nat]) p) := by
  kernel_rfl
theorem rename_El (a : E B Ω nat) (A : E B Ω set) : rename ρ (El a A) = El (rename ρ a) (rename ρ A) := by kernel_rfl
theorem rename_Eqs (A C : E B Ω set) : rename ρ (Eqs A C) = Eqs (rename ρ A) (rename ρ C) := by kernel_rfl
theorem rename_Zero : rename ρ (Zero : E B Ω nat) = Zero := by kernel_rfl
theorem rename_Suc (a : E B Ω nat) : rename ρ (Suc a) = Suc (rename ρ a) := by kernel_rfl
theorem rename_The (A : E B Ω set) : rename ρ (The A) = The (rename ρ A) := by kernel_rfl
theorem rename_Add (a b : E B Ω nat) : rename ρ (Add a b) = Add (rename ρ a) (rename ρ b) := by kernel_rfl
theorem rename_Mul (a b : E B Ω nat) : rename ρ (Mul a b) = Mul (rename ρ a) (rename ρ b) := by kernel_rfl
end

/-! ## Instances -/

/-- The set contains the theorem, whatever the hypotheses are. -/
def Holds (D : Query Judged B → Prop) (p : E B Ω wff) : Prop := ∀ hs : Facts Judged B Ω, D ⟨Ω, hs, theoremOf p⟩

variable {D : Query Judged B → Prop}

/-- An axiom without parameters, at given terms. -/
theorem axiom_at (written : (tablePage.Written Λ B).Holds D) (k : Fin 26) (h : (axiomOf k.val).isSome = true)
    (none : ((axiomOf k.val).get h).parameters = []) (hs : Facts Judged B Ω)
    (θ : Supply Λ ((axiomOf k.val).get h).arguments B Ω) {ps : List (Query Judged B)}
    (same : (((axiomOf k.val).get h).premises.map fun p => p.sequent Λ hs θ (noneOf none)) = ps) (all : ∀ q ∈ ps, D q) :
    D ⟨Ω, hs, theoremOf (Λ.fill θ (fun _ v => v) (noneOf none) ((axiomOf k.val).get h).conclusion)⟩ := by
  refine written _ _ (.axiom (c := (axiomOf k.val).get h) (mem_table_axioms.mpr ⟨k, (Option.some_get h).symm⟩) hs θ
    (noneOf none) ?_) (same ▸ all)
  have absurd : ∀ {s : Nat}, Var (sorts ((axiomOf k.val).get h).arguments ((axiomOf k.val).get h).parameters ++ []) s →
      False := by
    rw [none]
    exact fun v => nomatch v
  exact ⟨fun v => (absurd v).elim, fun _ _ v => (absurd v).elim⟩

/-- A definition, at given terms. -/
theorem definition_at (written : (tablePage.Written Λ B).Holds D) (j : Fin 6) (h : (definitionOf (defined j)).isSome = true)
    (hs : Facts Judged B Ω) (θ : Supply Λ ((definitionOf (defined j)).get h).declaration.arguments B Ω) :
    D ⟨Ω, hs, equation (js := coreJudgments)
      (Λ.applied ⟨((definitionOf (defined j)).get h).symbol, ((definitionOf (defined j)).get h).declaration,
        ((definitionOf (defined j)).get h).known, rfl⟩ θ)
      (Λ.fill θ (fun _ v => v) noVariables ((definitionOf (defined j)).get h).right)⟩ :=
  written [] _ (.definition (show _ ∈ tablePage.definitions from mem_definitions.mpr ⟨j, (Option.some_get h).symm⟩) hs θ)
    (by simp)

/-- An unknown with one argument, applied to the inner of two new variables. -/
def writtenInside (p : E B (sortOf nat :: Ω) wff) : E B (sortOf nat :: sortOf nat :: Ω) wff :=
  bind (ContextualAssignment.joinSub (dependencies := [sortOf nat])
    (argsToSub (S := Sg B) (bs := [sortOf nat]) (.cons (bs := []) (.var .zero) .nil))
    (fun _ v => .var (.succ (.succ v)))) (show Term (Sg B) ([sortOf nat] ++ Ω) (sortOf wff) from p)

theorem writtenInside_eq (p : E B (sortOf nat :: Ω) wff) :
    writtenInside p = rename (liftRen (fun _ v => .succ v) [sortOf nat]) p :=
  (congrArg (fun σ => bind (S := Sg B) σ p) (funext fun _ => funext fun v => by cases v <;> rfl)).trans
    (bind_var_eq_rename (S := Sg B) _ p)

section
variable (written : (tablePage.Written Λ B).Holds D)
include written

theorem ax_1 (p q : E B Ω wff) : Holds D (Im p (Im q p)) := fun hs => by
  have h := axiom_at written 0 (by kernel_rfl) (by kernel_rfl) hs (two (kernel! p) (kernel! q)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (FamilyFormation.written p) (Im (FamilyFormation.written q)
    (FamilyFormation.written p)))⟩ := kernel! h
  simpa only [written_eq] using h

theorem ax_2 (p q r : E B Ω wff) : Holds D (Im (Im p (Im q r)) (Im (Im p q) (Im p r))) := fun hs => by
  have h := axiom_at written 1 (by kernel_rfl) (by kernel_rfl) hs (three (kernel! p) (kernel! q) (kernel! r)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Im (FamilyFormation.written p) (Im (FamilyFormation.written q)
    (FamilyFormation.written r))) (Im (Im (FamilyFormation.written p) (FamilyFormation.written q))
      (Im (FamilyFormation.written p) (FamilyFormation.written r))))⟩ := kernel! h
  simpa only [written_eq] using h

theorem ax_3 (p q : E B Ω wff) : Holds D (Im (Im (No p) (No q)) (Im q p)) := fun hs => by
  have h := axiom_at written 2 (by kernel_rfl) (by kernel_rfl) hs (two (kernel! p) (kernel! q)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Im (No (FamilyFormation.written p)) (No (FamilyFormation.written q)))
    (Im (FamilyFormation.written q) (FamilyFormation.written p)))⟩ := kernel! h
  simpa only [written_eq] using h

theorem ax_mp {p q : E B Ω wff} (hpq : Holds D (Im p q)) (hp : Holds D p) : Holds D q := fun hs => by
  have h := axiom_at written 3 (by kernel_rfl) (by kernel_rfl) hs (two (kernel! p) (kernel! q))
    (ps := [⟨Ω, FamilyFormation.writtenHyps hs, theoremOf (Im (FamilyFormation.written p) (FamilyFormation.written q))⟩,
      ⟨Ω, FamilyFormation.writtenHyps hs, theoremOf (FamilyFormation.written p)⟩]) (by kernel_rfl) (by
        simp only [List.forall_mem_cons, written_eq]
        exact ⟨hpq _, hp _, by simp⟩)
  have h : D ⟨Ω, hs, theoremOf (FamilyFormation.written q)⟩ := kernel! h
  simpa only [written_eq] using h

theorem ax_gen {p : E B (sortOf nat :: Ω) wff} (h : Holds D p) : Holds D (Al p) := fun hs => by
  have h := axiom_at written 5 (by kernel_rfl) (by kernel_rfl) hs (one (kernel! p))
    (ps := [⟨sortOf nat :: Ω, weakened [sortOf nat] hs, theoremOf (writtenAtVar p)⟩]) (by kernel_rfl)
    (List.forall_mem_singleton.mpr (by rw [writtenAtVar_eq]; exact h _))
  have h : D ⟨Ω, hs, theoremOf (Al (writtenAtVar p))⟩ := kernel! h
  simpa only [writtenAtVar_eq] using h

theorem ax_4 (p q : E B (sortOf nat :: Ω) wff) : Holds D (Im (Al (Im p q)) (Im (Al p) (Al q))) := fun hs => by
  have h := axiom_at written 6 (by kernel_rfl) (by kernel_rfl) hs (two (kernel! p) (kernel! q)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Al (Im (writtenAtVar p) (writtenAtVar q)))
    (Im (Al (writtenAtVar p)) (Al (writtenAtVar q))))⟩ := kernel! h
  simpa only [writtenAtVar_eq] using h

theorem ax_5 (p : E B Ω wff) : Holds D (Im p (Al (up p))) := fun hs => by
  have h := axiom_at written 7 (by kernel_rfl) (by kernel_rfl) hs (one (kernel! p)) (ps := []) (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (FamilyFormation.written p) (Al (writtenBelow (sortOf nat) p)))⟩ := kernel! h
  simpa only [written_eq, writtenBelow_eq] using h

theorem ax_6 (a : E B Ω nat) : Holds D (Ex (Eq new (up a))) := fun hs => by
  have h := axiom_at written 8 (by kernel_rfl) (by kernel_rfl) hs (one (kernel! a)) (ps := []) (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Ex (Eq new (writtenBelow (sortOf nat) a)))⟩ := kernel! h
  simpa only [writtenBelow_eq] using h

theorem ax_7 (a b c : E B Ω nat) : Holds D (Im (Eq a b) (Im (Eq a c) (Eq b c))) := fun hs => by
  have h := axiom_at written 9 (by kernel_rfl) (by kernel_rfl) hs (three (kernel! a) (kernel! b) (kernel! c)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Eq (FamilyFormation.written a) (FamilyFormation.written b))
    (Im (Eq (FamilyFormation.written a) (FamilyFormation.written c))
      (Eq (FamilyFormation.written b) (FamilyFormation.written c))))⟩ := kernel! h
  simpa only [written_eq] using h

theorem elab_axiom (a : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) : Holds D (Iff (El a (Ab p)) (Sb a p)) := fun hs => by
  have h := axiom_at written 13 (by kernel_rfl) (by kernel_rfl) hs (two (kernel! a) (kernel! p)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Iff (El (FamilyFormation.written a) (Ab (writtenAtVar p)))
    (Sb (FamilyFormation.written a) (writtenAtVar p)))⟩ := kernel! h
  simpa only [written_eq, writtenAtVar_eq] using h

theorem ax_8 (a b : E B Ω nat) (A : E B Ω set) : Holds D (Im (Eq a b) (Im (El a A) (El b A))) := fun hs => by
  have h := axiom_at written 14 (by kernel_rfl) (by kernel_rfl) hs (three (kernel! a) (kernel! b) (kernel! A)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Eq (FamilyFormation.written a) (FamilyFormation.written b))
    (Im (El (FamilyFormation.written a) (FamilyFormation.written A))
      (El (FamilyFormation.written b) (FamilyFormation.written A))))⟩ := kernel! h
  simpa only [written_eq] using h

theorem peano1 (a : E B Ω nat) : Holds D (Ne (Suc a) Zero) := fun hs => by
  have h := axiom_at written 15 (by kernel_rfl) (by kernel_rfl) hs (one (kernel! a)) (ps := []) (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Ne (Suc (FamilyFormation.written a)) Zero)⟩ := kernel! h
  simpa only [written_eq] using h

theorem peano2 (a b : E B Ω nat) : Holds D (Iff (Eq (Suc a) (Suc b)) (Eq a b)) := fun hs => by
  have h := axiom_at written 16 (by kernel_rfl) (by kernel_rfl) hs (two (kernel! a) (kernel! b)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Iff (Eq (Suc (FamilyFormation.written a)) (Suc (FamilyFormation.written b)))
    (Eq (FamilyFormation.written a) (FamilyFormation.written b)))⟩ := kernel! h
  simpa only [written_eq] using h

theorem theid (A : E B Ω set) (a : E B Ω nat) : Holds D (Im (Eqs A (Ab (Eq new (up a)))) (Eq (The A) a)) := fun hs => by
  have h := axiom_at written 18 (by kernel_rfl) (by kernel_rfl) hs (two (kernel! A) (kernel! a)) (ps := [])
    (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Eqs (FamilyFormation.written A) (Ab (Eq new (writtenBelow (sortOf nat) a))))
    (Eq (The (FamilyFormation.written A)) (FamilyFormation.written a)))⟩ := kernel! h
  simpa only [written_eq, writtenBelow_eq] using h

/-- The set `{x | x = y}` for the new variable `y`. -/
abbrev only : E B (sortOf nat :: Ω) set := Ab (Eq new (up new))

theorem the0 (A : E B Ω set) : Holds D (Im (No (Ex (Eqs (up A) only))) (Eq (The A) Zero)) := fun hs => by
  have h := axiom_at written 19 (by kernel_rfl) (by kernel_rfl) hs (one (kernel! A)) (ps := []) (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (No (Ex (Eqs (writtenBelow (sortOf nat) A) only)))
    (Eq (The (FamilyFormation.written A)) Zero))⟩ := kernel! h
  simpa only [written_eq, writtenBelow_eq] using h

theorem addeq (a b c d : E B Ω nat) : Holds D (Im (Eq a b) (Im (Eq c d) (Eq (Add a c) (Add b d)))) := fun hs => by
  have h := axiom_at written 20 (by kernel_rfl) (by kernel_rfl) hs (four (kernel! a) (kernel! b) (kernel! c) (kernel! d))
    (ps := []) (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Eq (FamilyFormation.written a) (FamilyFormation.written b))
    (Im (Eq (FamilyFormation.written c) (FamilyFormation.written d))
      (Eq (Add (FamilyFormation.written a) (FamilyFormation.written c))
        (Add (FamilyFormation.written b) (FamilyFormation.written d)))))⟩ := kernel! h
  simpa only [written_eq] using h

theorem muleq (a b c d : E B Ω nat) : Holds D (Im (Eq a b) (Im (Eq c d) (Eq (Mul a c) (Mul b d)))) := fun hs => by
  have h := axiom_at written 21 (by kernel_rfl) (by kernel_rfl) hs (four (kernel! a) (kernel! b) (kernel! c) (kernel! d))
    (ps := []) (by kernel_rfl) (by simp)
  have h : D ⟨Ω, hs, theoremOf (Im (Eq (FamilyFormation.written a) (FamilyFormation.written b))
    (Im (Eq (FamilyFormation.written c) (FamilyFormation.written d))
      (Eq (Mul (FamilyFormation.written a) (FamilyFormation.written c))
        (Mul (FamilyFormation.written b) (FamilyFormation.written d)))))⟩ := kernel! h
  simpa only [written_eq] using h

/-! ## Definitions -/

theorem an_def (p q : E B Ω wff) (hs : Facts Judged B Ω) :
    D ⟨Ω, hs, equation (js := coreJudgments) (An p q) (No (Im p (No q)))⟩ := by
  have h := definition_at written 0 (by kernel_rfl) hs (two (kernel! p) (kernel! q))
  have h : D ⟨Ω, hs, equation (js := coreJudgments) (An p q)
    (No (Im (FamilyFormation.written p) (No (FamilyFormation.written q))))⟩ := kernel! h
  simpa only [written_eq] using h

theorem iff_def (p q : E B Ω wff) (hs : Facts Judged B Ω) :
    D ⟨Ω, hs, equation (js := coreJudgments) (Iff p q) (An (Im p q) (Im q p))⟩ := by
  have h := definition_at written 1 (by kernel_rfl) hs (two (kernel! p) (kernel! q))
  have h : D ⟨Ω, hs, equation (js := coreJudgments) (Iff p q)
    (An (Im (FamilyFormation.written p) (FamilyFormation.written q))
      (Im (FamilyFormation.written q) (FamilyFormation.written p)))⟩ := kernel! h
  simpa only [written_eq] using h

theorem ex_def (p : E B (sortOf nat :: Ω) wff) (hs : Facts Judged B Ω) :
    D ⟨Ω, hs, equation (js := coreJudgments) (Ex p) (No (Al (No p)))⟩ := by
  have h := definition_at written 2 (by kernel_rfl) hs (one (kernel! p))
  have h : D ⟨Ω, hs, equation (js := coreJudgments) (Ex p) (No (Al (No (writtenAtVar p))))⟩ := kernel! h
  simpa only [writtenAtVar_eq] using h

theorem ne_def (a b : E B Ω nat) (hs : Facts Judged B Ω) :
    D ⟨Ω, hs, equation (js := coreJudgments) (Ne a b) (No (Eq a b))⟩ := by
  have h := definition_at written 3 (by kernel_rfl) hs (two (kernel! a) (kernel! b))
  have h : D ⟨Ω, hs, equation (js := coreJudgments) (Ne a b)
    (No (Eq (FamilyFormation.written a) (FamilyFormation.written b)))⟩ := kernel! h
  simpa only [written_eq] using h

theorem sb_def (a : E B Ω nat) (p : E B (sortOf nat :: Ω) wff) (hs : Facts Judged B Ω) :
    D ⟨Ω, hs, equation (js := coreJudgments) (Sb a p) (Al (Im (Eq new (up a)) (Al (Im (Eq new (up new))
      (rename (liftRen (fun _ v => .succ v) [sortOf nat]) p)))))⟩ := by
  have h := definition_at written 4 (by kernel_rfl) hs (two (kernel! a) (kernel! p))
  have h : D ⟨Ω, hs, equation (js := coreJudgments) (Sb a p)
    (Al (Im (Eq new (writtenBelow (sortOf nat) a)) (Al (Im (Eq new (up new)) (writtenInside p)))))⟩ := kernel! h
  simpa only [writtenBelow_eq, writtenInside_eq] using h

theorem eqs_def (A C : E B Ω set) (hs : Facts Judged B Ω) :
    D ⟨Ω, hs, equation (js := coreJudgments) (Eqs A C) (Al (Iff (El new (up A)) (El new (up C))))⟩ := by
  have h := definition_at written 5 (by kernel_rfl) hs (two (kernel! A) (kernel! C))
  have h : D ⟨Ω, hs, equation (js := coreJudgments) (Eqs A C)
    (Al (Iff (El new (writtenBelow (sortOf nat) A)) (El new (writtenBelow (sortOf nat) C))))⟩ := kernel! h
  simpa only [writtenBelow_eq] using h

end

/-! The comparison of two formulas stops at the names of the operations. -/

attribute [irreducible] Im No An Iff Tru Al Ex Eq Ne Sb Ab El Eqs Zero Suc The Add Mul

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
