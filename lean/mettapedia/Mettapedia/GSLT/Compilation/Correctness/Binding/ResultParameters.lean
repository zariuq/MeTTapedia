module

public import Mettapedia.GSLT.Compilation.Correctness.ApartValues
public import Mettapedia.GSLT.Compilation.Correctness.ContextualLinks
public import Mettapedia.GSLT.Compilation.Correctness.EmptySorts
public import Mettapedia.GSLT.Compilation.Correctness.TypedValues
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
# Parameters that only the result of a rule names

A language has the sorts `T` and `V`, the constants `A` and `B` of sort `T`,
and `Tag`, which makes a `T` from a `V`. Its two rules are

    Choose . y:T |- A ~> y
    Never  . v:V |- B ~> Tag(v)

A rule holds for all values of its context. So `A` steps to every term of sort
`T`, in every context, and the name of the parameter does not matter. The
context can leave the name out: a bare side has the sort of the other side.
No declaration gives a `V`. So `Never` has no instance in the empty context,
and `B` is at rest there. In a context with a variable of sort `V` it moves.

The other reading fixes such a name to a value of its own, a new constant for
each name. It differs in both directions: `A` no longer steps to `B`, and `B`
steps although nobody has given a `V`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.ResultParameters

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open Motion (Typed)
open Motion.Display (Related emptySort)
open Observations.ConservativeGrowth (closed_step_witness_of_no_eq_rules)

/-- The rules as they are written, with another name for the parameter of the
first one, and with a constant in the place of each name. -/
inductive Reading where
  | parameter | renamed | fixed
  deriving DecidableEq

def constant (sort name : String) : GrammarRule :=
  { label := name, category := sort, params := [], syntaxPattern := [] }

def tagRule : GrammarRule :=
  { label := "Tag", category := "T", params := [.simple "v" (.base "V")], syntaxPattern := [] }

/-- The constants for the names `y` of sort `T` and `v` of sort `V`. -/
def names : List GrammarRule := [constant "T" "$$nyT#1",constant "V" "$$nvV#1"]

def parts (r : Reading) : List JudgmentTelescopes.Section :=
  [.objects (.types [.plain "T",.plain "V"]),
    .objects (.terms ([constant "T" "A",constant "T" "B",tagRule] ++
      if r = .fixed then names else []) [])]

def site (position : Nat) (name : String) (context : List (String × TypeExpr))
    (left right : Pattern) : MovementTelescopes.Site :=
  ⟨⟨[],0,"Results",position,0,0⟩,.movement (.ofSyntax ⟨name,context,[],false,left,right⟩),2⟩

/-- The context of the first rule can leave out its parameter. -/
def selection (r : Reading) (declared : Bool := true) : MovementTelescopes.Selection where
  target := ["Results"]
  parts := parts r
  sites :=
    let choose := fun x => site 0 "Choose" (if declared then [(x,.base "T")] else [])
      (.apply "A" []) (.fvar x)
    let never := site 1 "Never" [("v",.base "V")] (.apply "B" []) (.apply "Tag" [.fvar "v"])
    match r with
    | .parameter => [choose "y",never]
    | .renamed => [choose "z",never]
    | .fixed => [site 0 "Choose" [] (.apply "A" []) (.apply "$$nyT#1" []),
        site 1 "Never" [] (.apply "B" []) (.apply "Tag" [.apply "$$nvV#1" []])]
  distinct := by cases r <;> simp [site]

set_option maxRecDepth 100000

/-- The reader keeps the parameters and completes the context. -/
theorem read (declared : Bool) :
    Links.resolve (selection .parameter declared) Motion.infer = .ok (selection .parameter) ∧
    Links.resolve (selection .renamed declared) Motion.infer = .ok (selection .renamed) := by
  constructor <;> cases declared <;> kernel_reflexivity

theorem decoded (r : Reading) :
    (assemble (selection r).parts (Motion.collections (selection r))).toOption.isSome := by
  cases r <;> kernel_reflexivity

variable {n : Nat}

def sortT : Term n := .const `T
def sortV : Term n := .const `V
def a : Term n := .const `A
def b : Term n := .const `B
def tag (x : Term n) : Term n := .app (.const `Tag) x
def nameY : Term n := .const (.str .anonymous "$$nyT#1")
def nameV : Term n := .const (.str .anonymous "$$nvV#1")

def move (size : Nat) (Γ : Context size) (x y : Term size) : Motion.Scheme [] :=
  ⟨size,Γ,Motion.together [],.step ⟨sortT,x⟩ ⟨sortT,y⟩⟩

/-- The first two readings have the same rules: a rule does not keep the names
of its parameters. -/
def theory (r : Reading) : Motion.Theory where
  source := selection r
  entry := (assemble (selection r).parts (Motion.collections (selection r))).toOption.get (decoded r)
  judgments := []
  sites := match r with
    | .fixed => [move 0 .nil a nameY,move 0 .nil b (tag nameV)]
    | _ => [move 1 (.snoc .nil sortT) a (.var 0),move 1 (.snoc .nil sortV) b (tag (.var 0))]
  advice := Motion.infer
  objects := by cases r <;> kernel_reflexivity
  headers := by cases r <;> kernel_reflexivity
  installed := by cases r <;> kernel_reflexivity

def program (r : Reading) : Program := ⟨selection r,theory r,by cases r <;> kernel_reflexivity,[]⟩

def step (Γ : Context n) (x y : Term n) (r : Reading) : Motion.Query (theory r) :=
  ⟨n,Γ,[],.step ⟨sortT,x⟩ ⟨sortT,y⟩⟩

def Moves (r : Reading) (Γ : Context n) (x y : Term n) : Prop :=
  ∃ typed, (program r).closed ⟨step Γ x y r,typed⟩

theorem checked {r : Reading} {qs : List Check} (found : (propose (theory r).entry 30 qs).isSome) :
    Valid (theory r).entry qs :=
  (Option.isSome_iff_exists.mp found).elim fun _ proof => proposed _ _ _ proof

def first (r : Reading) : (theory r).Index := ⟨0,by cases r <;> decide⟩
def second (r : Reading) : (theory r).Index := ⟨1,by cases r <;> decide⟩

/-! ### What the rules allow -/

/-- `A` steps to every term of its sort, in every context. -/
theorem chooses {Γ : Context n} {x : Term n}
    (typed : Typed (theory .parameter) (step Γ a x .parameter)) : Moves .parameter Γ a x := by
  have right := ((Motion.step_points (theory .parameter) (q := step Γ a x .parameter) rfl).mp typed).2
  have value : FormationSensitive.Judgment (rules (theory .parameter).entry) Γ x sortT :=
    (DependentFormation.answers_iff ..).mp
      (right (.field Γ x sortT) (List.mem_append_right _ (by simp [Motion.Endpoint.requirements])))
  exact ⟨typed,Program.closed_by_instance ⟨first .parameter,n,Γ,[],fun _ => x,rfl,rfl,
    List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
      ⟨(slots_iff (Δ := .snoc .nil sortT) ..).mpr
        ⟨value.context,fun | ⟨0,_⟩ => value.typing⟩,typed⟩,fun _ mem => nomatch mem⟩,
    fun _ mem => nomatch mem⟩⟩

theorem chooses_the_other : Moves .parameter .nil a b :=
  chooses (checked (by kernel_reflexivity))

/-- No declaration gives a term of sort `V`. -/
theorem no_value (x : Term 0) :
    ¬FormationSensitive.Judgment (rules (theory .parameter).entry) .nil x sortV :=
  emptySort.no_term (by kernel_reflexivity) x

theorem moves_with_a_value : Moves .parameter (.snoc .nil sortV) b (tag (.var 0)) :=
  ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨second .parameter,1,.snoc .nil sortV,[],
    ids,rfl,rfl,checked (by kernel_reflexivity),fun _ mem => nomatch mem⟩⟩

/-! ### Where a step comes from -/

private theorem written_ends {k : Nat} {Δ : Context k} {ks : List (Call [] k)} {g : Motion.Goal [] k}
    {x y : Motion.Point []} (seen : Motion.observe ⟨k,Δ,ks,g⟩ = .step x y) :
    ∃ u v, g = .step u v ∧ x = ⟨k,Δ,ks,u⟩ ∧ y = ⟨k,Δ,ks,v⟩ := by
  cases g with
  | step u v =>
    obtain ⟨one,two⟩ := PathPremises.Shape.step.inj seen
    exact ⟨u,v,rfl,one.symm,two.symm⟩
  | _ => cases seen

/-- A step is an instance of one of the two rules, up to the way its ends are
written. -/
theorem witness {r : Reading} {Γ : Context n} {x y : Term n} (moves : Moves r Γ x y) :
    ∃ (i : (theory r).Index) (σ : Assignment ((theory r).atIndex i).size n) (u v : Motion.Endpoint n),
      ((theory r).atIndex i).conclusion.atSub σ = .step u v ∧
      FormationSensitive.CtxMor (rules (theory r).entry) ((theory r).atIndex i).telescope Γ σ ∧
      Related (theory r) x u.value ∧ Related (theory r) v.value y := by
  obtain ⟨typed,proof⟩ := moves
  have ends := (Motion.step_points (theory r) (q := step Γ x y r) rfl).mp typed
  obtain ⟨q,l,m,seen,⟨i,k,Δ,ks,σ,made,_,checks,_⟩,left,right⟩ :=
    closed_step_witness_of_no_eq_rules (program r)
      (by cases r <;> (rintro ⟨i,below⟩ t u v; match i,below with
        | 0,_ => exact nofun
        | 1,_ => exact nofun))
      (by cases r <;> rfl) rfl _ proof (u := ⟨_,ends.1⟩) (v := ⟨_,ends.2⟩) rfl
  rw [made] at seen
  obtain ⟨u,v,shape,one,two⟩ := written_ends seen
  obtain ⟨n,Γ,_,_,_,_,start,atLeft,_,_,before⟩ := left
  obtain ⟨n',Γ',_,_,_,_,atRight,finish,_,_,after⟩ := right
  cases start
  cases finish
  cases one.symm.trans atLeft
  cases two.symm.trans atRight
  exact ⟨i,σ,_,_,shape,((slots_iff ..).mp fun q mem => checks q
    (List.mem_append_left _ (List.mem_append_left _ mem))).2,before,after⟩

/-- Without a term of sort `V` the second rule has no instance. -/
theorem rests (y : Term 0) : ¬Moves .parameter .nil b y := fun moves => by
  obtain ⟨⟨i,below⟩,σ,u,v,shape,values,before,_⟩ := witness moves
  match i,below with
  | 0,_ =>
    cases shape
    exact Motion.Display.differ_sound (T := theory .parameter) (n := 0) (x := b) (y := a)
      (by kernel_reflexivity) before
  | 1,_ => exact no_value _ ⟨.nil,values (0 : Fin 1)⟩

/-! ### The other reading -/

/-- With a constant for `y`, a closed step of `A` leads to that constant alone. -/
theorem fixed_result {y : Term 0} (moves : Moves .fixed .nil a y) :
    Related (theory .fixed) nameY y := by
  obtain ⟨⟨i,below⟩,σ,u,v,shape,_,before,after⟩ := witness moves
  match i,below with
  | 0,_ => cases shape; exact after
  | 1,_ =>
    cases shape
    exact (Motion.Display.differ_sound (T := theory .fixed) (n := 0) (x := a) (y := b)
      (by kernel_reflexivity) before).elim

theorem fixed_does_not_choose : ¬Moves .fixed .nil a b := fun moves =>
  Motion.Display.differ_sound (T := theory .fixed) (n := 0) (x := nameY) (y := b)
    (by kernel_reflexivity) (fixed_result moves)

/-- With a constant for `v`, `B` moves in the empty context. -/
theorem fixed_moves : Moves .fixed .nil b (tag nameV) :=
  ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨second .fixed,0,.nil,[],
    Fin.elim0,rfl,rfl,checked (by kernel_reflexivity),fun _ mem => nomatch mem⟩⟩

/-! ### The languages with bags -/

open Observations.ConservativeGrowth.Controls in
/-- The reader leaves these languages as they are written. So the parameter
`x` of the rule `Choose`, which puts `x` into a bag, stands for every value. -/
theorem read_flat (v : FlatGrowth.Variant) :
    Formation.assembleSites (FlatGrowth.selection v) [] Motion.infer = .ok (FlatGrowth.selection v) := by
  cases v <;> kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.ResultParameters
