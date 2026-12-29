module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ProvedInequalities
public import Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Operators that replace others

One language declares the sort `Proc`, the constants `A`, `B`, `Nil` and an
operator `Union` on sets that splices nested sets and has the unit `Nil`. The
others declare the sort `Old`, the constant `Zero` and the operator `Set`,
export the sort as `Proc` and replace the constant by `Nil` and the operator
by `Union`. The laws are the same if the replacement states them, whichever
of the two is replaced first, and also if the old operator had none.

So `Union(#{A,A})` and `A` are the same term. It moves where `A` moves, and no
inequality between the two is provable. The term `Union(#{A,B})` does not
move, and it is told apart from `A`.

A replacement that says nothing about the laws of an operator that has some is
not read, and then no inequality is provable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.ReplacedOperators

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section)
open DependentJudgments
open ConstructorNames (collLit)
open Motion (Typed)
open Motion.Display (Related hasValues typedLaws laws)
open Observations.ConservativeGrowth (closed_step_witness_of_no_eq_rules)

/-- The language with the final names, the same language with its operator or
its unit replaced first, a replacement that is silent about the laws, and one
that states laws which the old operator did not have. -/
inductive Form where
  | direct | operatorFirst | unitFirst | silent | stated
  deriving DecidableEq

def constant (sort name : String) : GrammarRule :=
  { label := name, category := sort, params := [], syntaxPattern := [] }

/-- An operator on sets, with the unit of its laws if it has laws. -/
def operator (sort name : String) (unit : Option String) : GrammarRule :=
  { label := name, category := sort,
    params := [.simple "xs" (.collection .hashSet (.base sort))], syntaxPattern := [],
    algebra? := unit.map fun u => { flatten := true, unit := some u } }

/-- The declarations under the old names, then the export of the sort. -/
def old (unit : Option String) (rows : List Replacement) : List Section :=
  [.objects (.types [.plain "Old"]),
    .objects (.terms [constant "Old" "A",constant "Old" "B",constant "Old" "Zero",
      operator "Old" "Set" unit] []),
    .objects (.exports [⟨"Old",some "Proc"⟩]),.objects (.replacements rows)]

def parts : Form → List Section
  | .direct => [.objects (.types [.plain "Proc"]),
      .objects (.terms [constant "Proc" "A",constant "Proc" "B",constant "Proc" "Nil",
        operator "Proc" "Union" (some "Nil")] [])]
  | .operatorFirst => old (some "Zero")
      [⟨"Set",operator "Proc" "Union" (some "Zero")⟩,⟨"Zero",constant "Proc" "Nil"⟩]
  | .unitFirst => old (some "Zero")
      [⟨"Zero",constant "Proc" "Nil"⟩,⟨"Set",operator "Proc" "Union" (some "Nil")⟩]
  | .silent => old (some "Zero")
      [⟨"Zero",constant "Proc" "Nil"⟩,⟨"Set",operator "Proc" "Union" none⟩]
  | .stated => old none
      [⟨"Zero",constant "Proc" "Nil"⟩,⟨"Set",operator "Proc" "Union" (some "Nil")⟩]

/-- The rule `A ~> B`. -/
def move (f : Form) : MovementTelescopes.Site :=
  ⟨⟨[],0,"ReplacedOperators",0,0,0⟩,
    .movement ⟨"Move",[],[],false,.apply "A" [],.apply "B" [],[]⟩,(parts f).length⟩

def selection (f : Form) : MovementTelescopes.Selection where
  target := ["ReplacedOperators"]
  parts := parts f
  sites := [move f]
  distinct := by simp

set_option maxRecDepth 100000

theorem decoded (f : Form) :
    (assemble (selection f).parts (Motion.collections (selection f))).toOption.isSome := by
  cases f <;> kernel_reflexivity

variable {n : Nat}

def proc : Term n := .const `Proc
def a : Term n := .const `A
def b : Term n := .const `B
def nothing : Term n := .const `Nil
def union (xs : List (Term n)) : Term n := .app (.const `Union) (collLit .hashSet proc xs)

def theory (f : Form) : Motion.Theory where
  source := selection f
  entry := (assemble (selection f).parts (Motion.collections (selection f))).toOption.get (decoded f)
  judgments := []
  sites := [⟨0,.nil,Motion.together [],.step ⟨proc,a⟩ ⟨proc,b⟩⟩]
  advice := fun _ _ {_} _ _ => some proc
  objects := by cases f <;> kernel_reflexivity
  headers := by cases f <;> kernel_reflexivity
  installed := by cases f <;> kernel_reflexivity

def program (f : Form) : Program := ⟨selection f,theory f,by cases f <;> kernel_reflexivity,[]⟩

/-! ### The laws after a replacement -/

theorem same_laws {f : Form} (read : f ≠ .silent) :
    laws (theory f) = laws (theory .direct) ∧ hasValues (theory f) ∧ typedLaws (theory f) := by
  cases f with
  | silent => exact absurd rfl read
  | _ => exact ⟨by kernel_reflexivity,by kernel_reflexivity,by kernel_reflexivity⟩

theorem silent_not_read : hasValues (theory .silent) = false := by kernel_reflexivity

/-! ### Inequalities -/

/-- The inequality is a well-typed question. -/
abbrev Asked (f : Form) (t x y : Term 0) : Prop := Typed (theory f) ⟨0,.nil,[],.apart t x y⟩

def Unequal (f : Form) (t x y : Term 0) : Prop :=
  ∃ typed : Asked f t x y, (program f).closed ⟨_,typed⟩

theorem checked {f : Form} {qs : List Check} (found : (propose (theory f).entry 30 qs).isSome) :
    Valid (theory f).entry qs :=
  (Option.isSome_iff_exists.mp found).elim fun _ proof => proposed _ _ _ proof

theorem shown {f : Form} {x y : Term 0}
    (found : (Motion.Display.compare (theory f) 8 x y).isSome) : Related (theory f) x y :=
  ((Motion.Display.compare (theory f) 8 x y).get found).down

theorem not_unequal {f : Form} {t x y : Term 0} (same : Related (theory f) x y) :
    ¬ Unequal f t x y := fun ⟨_,proof⟩ => Program.inequality_sound proof same

theorem constants {f : Form} (read : f ≠ .silent) : Unequal f proc a b := by
  cases f with
  | silent => exact absurd rfl read
  | _ => exact ⟨checked (by kernel_reflexivity),
      Program.closed_of_separated (by kernel_reflexivity)⟩

/-- A set with the member `A`, and perhaps the unit, stands for `A`. -/
theorem one_member {f : Form} (read : f ≠ .silent) {xs : List (Term 0)}
    (members : ∀ x, x ∈ xs ↔ x ∈ [a,nothing]) : Related (theory f) (union xs) a := by
  refine .trans (.app (.same _) (.set proc members)) ?_
  cases f with
  | silent => exact absurd rfl read
  | _ => exact shown (by kernel_reflexivity)

/-- A repetition does not count, and without the unit the set stands for its
member as well. -/
theorem repeated_member {f : Form} (read : f ≠ .silent) :
    Asked f proc (union [a,a]) a ∧ ¬ Unequal f proc (union [a,a]) a := by
  have once : Related (theory f) (n := 0) (union [a]) a := by
    cases f with
    | silent => exact absurd rfl read
    | _ => exact shown (by kernel_reflexivity)
  have twice : Related (theory f) (n := 0) (union [a,a]) (union [a]) :=
    .app (.same _) (.set proc fun x => by simp)
  refine ⟨?_,not_unequal (twice.trans once)⟩
  cases f with
  | silent => exact absurd rfl read
  | _ => exact checked (by kernel_reflexivity)

/-- The unit goes by its new name. -/
theorem unit_as_a_member {f : Form} (read : f ≠ .silent) :
    Asked f proc (union [a,nothing]) a ∧ ¬ Unequal f proc (union [a,nothing]) a := by
  refine ⟨?_,not_unequal (one_member read fun _ => Iff.rfl)⟩
  cases f with
  | silent => exact absurd rfl read
  | _ => exact checked (by kernel_reflexivity)

theorem other_member {f : Form} (read : f ≠ .silent) : Unequal f proc (union [a,b]) a := by
  cases f with
  | silent => exact absurd rfl read
  | _ => exact ⟨checked (by kernel_reflexivity),
      Program.closed_of_separated (by kernel_reflexivity)⟩

theorem silent_refuses {t x y : Term 0} : ¬ Unequal .silent t x y := fun ⟨_,proof⟩ =>
  have ⟨_,_,_,_,_,_,_,apart⟩ := (Program.inequality_test _).mp proof
  Bool.false_ne_true (silent_not_read.symm.trans (Motion.Display.differ_values apart))

/-! ### Steps -/

def step (x y : Term 0) (f : Form) : Motion.Query (theory f) :=
  ⟨0,.nil,[],.step ⟨proc,x⟩ ⟨proc,y⟩⟩

def Moves (f : Form) (x y : Term 0) : Prop := ∃ typed, (program f).closed ⟨step x y f,typed⟩

theorem moves_by_rule (f : Form) : Moves f a b := by
  cases f <;>
  exact ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨0,by decide⟩,0,.nil,[],
    Fin.elim0,rfl,rfl,checked (by kernel_reflexivity),fun _ mem => nomatch mem⟩⟩

/-- The set has one member, which is `A`. -/
theorem moves_as_its_member {f : Form} (read : f ≠ .silent) : Moves f (union [a,nothing,a]) b := by
  obtain ⟨start,proof⟩ := moves_by_rule f
  have same : Related (theory f) (n := 0) (union [a,nothing,a]) a := one_member read fun x => by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto
  have typed : Typed (theory f) (step (union [a,nothing,a]) b f) := by
    cases f with
    | silent => exact absurd rfl read
    | _ => exact checked (by kernel_reflexivity)
  have shows : Program.Shows (P := program f) ⟨step a b f,start⟩
      ⟨step (union [a,nothing,a]) b f,typed⟩ := by
    refine Motion.Display.agrees_complete (theory f) (fun _ => Iff.rfl)
      (g := .step ⟨proc,a⟩ ⟨proc,b⟩) (h := .step ⟨proc,union [a,nothing,a]⟩ ⟨proc,b⟩)
      (ps := [(proc,proc),(a,union [a,nothing,a]),(proc,proc),(b,b)]) rfl ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.same _,.symm same,.same _,.same _⟩
  exact ⟨typed,Program.closed_of_shows shows proof⟩

/-- No rule moves a set with two members. -/
theorem two_members_stay {f : Form} (read : f ≠ .silent) (y : Term 0) :
    ¬ Moves f (union [a,b]) y := by
  rintro ⟨typed,proof⟩
  have ends := (Motion.step_points (theory f) (q := step (union [a,b]) y f) rfl).mp typed
  obtain ⟨q,l,r,seen,⟨i,m,Δ,ks,σ,made,_⟩,left,_⟩ := closed_step_witness_of_no_eq_rules (program f)
    (by rintro ⟨i,below⟩ t u v
        obtain rfl : i = 0 := Nat.lt_one_iff.mp below
        exact nofun)
    (by cases f <;> rfl) rfl _ proof (u := ⟨_,ends.1⟩) (v := ⟨_,ends.2⟩) rfl
  obtain ⟨n,Γ,hs,hs',x,z,first,last,_,_,same⟩ := left
  cases first
  obtain ⟨i,below⟩ := i
  obtain rfl : i = 0 := Nat.lt_one_iff.mp below
  rw [made] at seen
  have start := (PathPremises.Shape.step.inj seen).1
  cases start.trans last
  revert same
  change Related (theory f) (n := 0) (union [a,b]) a → False
  cases f with
  | silent => exact absurd rfl read
  | _ => exact Motion.Display.differ_sound (by kernel_reflexivity)

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.ReplacedOperators
