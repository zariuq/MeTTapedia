module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualLinks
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
# Parameters inside a test on the members

A language has one sort `T`, constants `A`, `B`, `C`, `D` and `Done`, the
operators `Box` on bags and `Keep`, and the rules

    One  . |- A ~> C
    Two  . |- B ~> D
    Each . xs:HashBag(T), y:T | forAll(xs, x, x ~> y) |- Box(xs) ~> Done
    Same . xs:HashBag(T), y:T | forAll(xs, x, x ~> y) |- Box(xs) ~> Keep(y)

In `Each` the name `y` stands only in the test, so each member may step to a
term of its own: `Box({A,B})` steps to `Done`. In `Same` the result names `y`
too, so all members have to step to the same term. `Box({A,A})` steps to
`Keep(C)`, but `Box({A,B})` steps to no `Keep(t)`. The context can declare
`y` or leave it out.

A second language shows two tests on collections below one binder. They
speak of the same bound name.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.MemberParameters

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Goal Hypothesis)
open DependentJudgments
open Motion (Typed applyAt LocalReplies.level)
open Motion.Display (Related arrange arrange_eq_iff mapM_iff)
open ConstructorNames (collLit)
open Observations.ConservativeGrowth (closed_step_witness_of_no_eq_rules)

/-! ### Which parameters have a value for each member -/

def becomes (x y : String) : Hypothesis TypeExpr := .proving (.holds .step) [] none (.fvar x) (.fvar y)

def done : Goal := .rewriting (.apply "Box" [.fvar "xs"]) (.apply "Done" [])

example : LocalReplies.level done [.each "xs" "x" (becomes "x" "y")] "y" = 1 := by decide
example : LocalReplies.level done [.each "xs" "x" (becomes "x" "y")] "xs" = 0 := by decide

/-- A test inside a test. -/
example : LocalReplies.level done
    [.each "rows" "xs" (.each "xs" "x" (becomes "x" "y"))] "y" = 2 := by decide

/-- The result has one `y` for all members, and so has a second premise. -/
example : LocalReplies.level (.rewriting (.apply "Box" [.fvar "xs"]) (.apply "Keep" [.fvar "y"]))
    [.each "xs" "x" (becomes "x" "y")] "y" = 0 := by decide

example : LocalReplies.level done
    [.each "xs" "x" (becomes "x" "y"),.call ⟨"good",[.fvar "y"]⟩] "y" = 0 := by decide

example : LocalReplies.level done
    [.each "xs" "x" (becomes "x" "y"),.each "zs" "z" (becomes "z" "y")] "y" = 0 := by decide

/-- Two premises inside one test speak about the same member. -/
example : LocalReplies.level done [.each "xs" "x"
    (.assuming ⟨"held",[.fvar "x"]⟩ [becomes "x" "y",.call ⟨"good",[.fvar "y"]⟩])] "y" = 1 := by decide

/-- The premises of `forAll(xs, x, x ~> y), z # y` that are places of `y`: an
exclusion about a binder is none. -/
def places (z : String) : List (Hypothesis TypeExpr) :=
  [.each "xs" "x" (becomes "x" "y"),.absent z (.fvar "y")].filter fun p => (Captures.own p).isNone

/-- An exclusion about a binder of the rule only takes the binder away from
`y`, so `y` still has a value for each member. Any other exclusion speaks of
one value. -/
theorem excluded_binder :
    LocalReplies.level done (places (Captures.binderName "" "b")) "y" = 1 ∧
      LocalReplies.level done (places "n") "y" = 0 := by
  have binder : places (Captures.binderName "" "b") = [.each "xs" "x" (becomes "x" "y")] := by
    simp [places,Captures.own]
  have name : places "n" = [.each "xs" "x" (becomes "x" "y"),.absent "n" (.fvar "y")] := by
    have h : Captures.binder? "n" = none := by decide +kernel
    simp [places,Captures.own,h]
  rw [binder,name]
  decide

/-! ### The language -/

def constant (name : String) : GrammarRule :=
  { label := name, category := "T", params := [], syntaxPattern := [] }

def operator (name : String) (argument : TypeExpr) : GrammarRule :=
  { label := name, category := "T", params := [.simple "a" argument], syntaxPattern := [] }

def parts : List JudgmentTelescopes.Section :=
  [.objects (.types [.plain "T"]),
    .objects (.terms [constant "A",constant "B",constant "C",constant "D",constant "Done",
      operator "Box" (.collection .hashBag (.base "T")),operator "Keep" (.base "T")] [])]

def site (position : Nat) (name : String) (context : List (String × TypeExpr))
    (premises : List (Hypothesis TypeExpr)) (left right : Pattern) : MovementTelescopes.Site :=
  ⟨⟨[],0,"Members",position,0,0⟩,.movement (.ofSyntax ⟨name,context,premises,false,left,right⟩),2⟩

def selection : MovementTelescopes.Selection where
  target := ["Members"]
  parts := parts
  sites :=
    let context := [("xs",TypeExpr.collection .hashBag (.base "T")),("y",.base "T")]
    let test := [Hypothesis.each "xs" "x" (becomes "x" "y")]
    [site 0 "One" [] [] (.apply "A" []) (.apply "C" []),
      site 1 "Two" [] [] (.apply "B" []) (.apply "D" []),
      site 2 "Each" context test (.apply "Box" [.fvar "xs"]) (.apply "Done" []),
      site 3 "Same" context test (.apply "Box" [.fvar "xs"]) (.apply "Keep" [.fvar "y"])]
  distinct := by simp [site]

set_option maxRecDepth 100000

/-- The context of a rule can leave out the reply. A step can change the sort,
so there is one reading for each sort. Here that is one. -/
theorem opened : (Ordinary.openings (Ordinary.grammar selection 2)
    ⟨"Each",[("xs",.collection .hashBag (.base "T"))],[.each "xs" "x" (becomes "x" "y")],false,
      .apply "Box" [.fvar "xs"],.apply "Done" []⟩).map (·.context) =
    [[("xs",.collection .hashBag (.base "T")),("y",.base "T")]] := by
  kernel_reflexivity

theorem decoded :
    (assemble selection.parts (Motion.collections selection)).toOption.isSome := by
  kernel_reflexivity

variable {n : Nat}

def sort : Term n := .const `T
def a : Term n := .const `A
def b : Term n := .const `B
def c : Term n := .const `C
def d : Term n := .const `D
def finished : Term n := .const `Done
def box (x : Term n) : Term n := .app (.const `Box) x
def keep (x : Term n) : Term n := .app (.const `Keep) x
def bag (xs : List (Term n)) : Term n := collLit .hashBag sort xs

def fact (x y : Term 0) : Motion.Scheme [] :=
  ⟨0,.nil,Motion.together [],.step ⟨sort,x⟩ ⟨sort,y⟩⟩

/-- The telescope holds the replies in a vector. The premise about a member
uses the entry at the position of that member. -/
def each : Motion.Scheme [] :=
  ⟨2,.snoc (.snoc .nil (ConstructorNames.collTy .hashBag sort)) (ConstructorNames.collTy .vec sort),
    Motion.together [
      Motion.eachApplied .hashBag sort (.var 1) fun j => Motion.entry sort (.var 1) j
        (Motion.Guard.ask (.step ⟨sort,.var 1⟩ ⟨sort,.var 0⟩)),
      Motion.together []],
    .step ⟨sort,box (.var 1)⟩ ⟨sort,finished⟩⟩

/-- The telescope holds one reply. -/
def same : Motion.Scheme [] :=
  ⟨2,.snoc (.snoc .nil (ConstructorNames.collTy .hashBag sort)) sort,
    Motion.together [
      Motion.eachApplied .hashBag sort (.var 1) fun _ =>
        Motion.Guard.ask (.step ⟨sort,.var 0⟩ ⟨sort,.var 1⟩),
      Motion.together []],
    .step ⟨sort,box (.var 1)⟩ ⟨sort,keep (.var 0)⟩⟩

def theory : Motion.Theory where
  source := selection
  entry := (assemble selection.parts (Motion.collections selection)).toOption.get decoded
  judgments := []
  sites := [fact a c,fact b d,each,same]
  advice := Motion.infer
  objects := by kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by kernel_reflexivity

def program : Program := ⟨selection,theory,by kernel_reflexivity,[]⟩

def step (x y : Term 0) : Motion.Query theory := ⟨0,.nil,[],.step ⟨sort,x⟩ ⟨sort,y⟩⟩

/-- The step `x ~> y` is a theorem of the language. -/
def Moves (x y : Term 0) : Prop := ∃ typed, program.closed ⟨step x y,typed⟩

theorem checked {qs : List Check} (found : (propose theory.entry 30 qs).isSome) :
    Valid theory.entry qs :=
  (Option.isSome_iff_exists.mp found).elim fun _ proof => proposed _ _ _ proof

/-! ### What the rules allow -/

theorem one : Moves a c :=
  ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨0,by decide⟩,0,.nil,[],ids,rfl,rfl,
    checked (by kernel_reflexivity),fun _ mem => nomatch mem⟩⟩

theorem two : Moves b d :=
  ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨1,by decide⟩,0,.nil,[],ids,rfl,rfl,
    checked (by kernel_reflexivity),fun _ mem => nomatch mem⟩⟩

/-- The values of the two parameters. -/
def values {n : Nat} (xs y : Term n) : Assignment 2 n := Fin.cases y fun _ => xs

/-- Each member has a reply of its own. -/
theorem different_replies : Moves (box (bag [a,b])) finished := by
  refine ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨2,by decide⟩,0,.nil,[],
    values (bag [a,b]) (collLit .vec sort [c,d]),rfl,rfl,checked (by kernel_reflexivity),?_⟩⟩
  have asked : (applyAt each .nil [] (values (bag [a,b]) (collLit .vec sort [c,d]))).obligations.children =
      [step a c,step b d] := by kernel_reflexivity
  intro q mem
  change q ∈ (applyAt each .nil [] _).obligations.children at mem
  rw [asked] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact one
  · obtain rfl := List.mem_singleton.mp mem
    exact two

/-- One reply for all members. -/
theorem common_reply : Moves (box (bag [a,a])) (keep c) := by
  refine ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨3,by decide⟩,0,.nil,[],
    values (bag [a,a]) c,rfl,rfl,checked (by kernel_reflexivity),?_⟩⟩
  have asked : (applyAt same .nil [] (values (bag [a,a]) c)).obligations.children =
      [step a c,step a c] := by kernel_reflexivity
  intro q mem
  change q ∈ (applyAt same .nil [] _).obligations.children at mem
  rw [asked] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact one
  · obtain rfl := List.mem_singleton.mp mem
    exact one

/-! ### Where a step comes from -/

private theorem written_ends {k : Nat} {Δ : Context k} {ks : List (Call [] k)} {g : Motion.Goal [] k}
    {x y : Motion.Point []} (seen : Motion.observe ⟨k,Δ,ks,g⟩ = .step x y) :
    ∃ u v, g = .step u v ∧ x = ⟨k,Δ,ks,u⟩ ∧ y = ⟨k,Δ,ks,v⟩ := by
  cases g with
  | step u v =>
    obtain ⟨one,two⟩ := PathPremises.Shape.step.inj seen
    exact ⟨u,v,rfl,one.symm,two.symm⟩
  | _ => cases seen

/-- A step is an instance of a rule whose premises are theorems, up to the way
its ends are written. -/
theorem witness {x y : Term 0} (moves : Moves x y) :
    ∃ (i : theory.Index) (σ : Assignment (theory.atIndex i).size 0) (u v : Motion.Endpoint 0),
      (theory.atIndex i).conclusion.atSub σ = .step u v ∧
      Motion.Tasks.Holds theory.entry (fun q => ∃ ok, program.closed ⟨q,ok⟩)
        ((theory.atIndex i).premises σ .nil []) ∧
      Related theory x u.value ∧ Related theory v.value y := by
  obtain ⟨typed,proof⟩ := moves
  have ends := (Motion.step_points theory (q := step x y) rfl).mp typed
  obtain ⟨q,l,m,seen,⟨i,k,Δ,ks,σ,made,none,checks,children⟩,left,right⟩ :=
    closed_step_witness_of_no_eq_rules program
      (by rintro ⟨i,below⟩ t u v; match i,below with
        | 0,_ | 1,_ | 2,_ | 3,_ => exact nofun)
      (by rfl) rfl _ proof (u := ⟨_,ends.1⟩) (v := ⟨_,ends.2⟩) rfl
  rw [made] at seen
  obtain ⟨u,v,shape,one,two⟩ := written_ends seen
  obtain ⟨n,Γ,_,_,_,_,start,atLeft,facts,_,before⟩ := left
  obtain ⟨n',Γ',_,_,_,_,atRight,finish,_,_,after⟩ := right
  cases start
  cases finish
  cases one.symm.trans atLeft
  cases two.symm.trans atRight
  cases List.eq_nil_iff_forall_not_mem.mpr fun c mem => nomatch (facts c).mpr mem
  exact ⟨i,σ,_,_,shape,⟨none,(List.forall_mem_append.mp checks).2,children⟩,before,after⟩

/-! ### Values

Terms that display one another have the same value, so different values
separate them. -/

open Motion.Display.Values

noncomputable def value (x : Term 0) : Option (Term 0) := run [] 0 x []

theorem value_related {x y : Term 0} (h : Related theory x y) : value x = value y := by
  have laws : Motion.Display.laws theory = [] := by kernel_reflexivity
  have same := related_run (T := theory) (by kernel_reflexivity) (by kernel_reflexivity) h []
  rwa [laws] at same

theorem value_constant (c : DeclName) : value (.const c) = some (.const c) :=
  (run_ordinary (by rfl) (by rfl)).trans (plug_done (by rfl))

theorem value_applied (c : DeclName) (x : Term 0) :
    value (.app (.const c) x) = (value x).map (.app (.const c)) := by
  unfold value
  rw [run_app,run_ordinary (by rfl) (by rfl),plug_arg]
  cases run [] 0 x [] with
  | none => rfl
  | some v => exact plug_done (by rfl)

theorem value_literal (k : CollType) (A : Term 0) (xs : List (Term 0)) :
    value (collLit k A xs) = (value A).bind fun b => (xs.mapM value).bind fun vs =>
      some (collLit k b (arrange k vs)) := by
  unfold value
  rw [run_literal (by rfl) not_meets]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => plug_done (by rfl)))

/-- `A` steps to `C` alone. -/
theorem reply_of_a {w y : Term 0} (moves : Moves w y) (seen : value w = some a) :
    value y = some c := by
  obtain ⟨⟨i,below⟩,σ,u,v,shape,_,before,after⟩ := witness moves
  have left := (value_related before).symm.trans seen
  match i,below with
  | 0,_ => cases shape; exact (value_related after).symm.trans (value_constant _)
  | 1,_ => cases shape; exact absurd ((value_constant _).symm.trans left) (by decide)
  | 2,_ | 3,_ =>
    cases shape
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp ((value_applied ..).symm.trans left)
    cases bad

theorem reply_of_b {w y : Term 0} (moves : Moves w y) (seen : value w = some b) :
    value y = some d := by
  obtain ⟨⟨i,below⟩,σ,u,v,shape,_,before,after⟩ := witness moves
  have left := (value_related before).symm.trans seen
  match i,below with
  | 0,_ => cases shape; exact absurd ((value_constant _).symm.trans left) (by decide)
  | 1,_ => cases shape; exact (value_related after).symm.trans (value_constant _)
  | 2,_ | 3,_ =>
    cases shape
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp ((value_applied ..).symm.trans left)
    cases bad

theorem value_bag : value (bag [a,b]) = some (collLit .hashBag sort (arrange .hashBag [a,b])) := by
  have members : [a,b].mapM value = some [a,b] := by
    rw [List.mapM_cons,List.mapM_cons,show value a = some a from value_constant _,
      show value b = some b from value_constant _]
    rfl
  rw [bag,value_literal,show value sort = some sort from value_constant _,Option.bind_some,members]
  rfl

theorem member_value {A v : Term 0} {ws : List (Term 0)}
    (h : value (bag [a,b]) = value (collLit .hashBag A ws)) (mem : v ∈ [a,b]) :
    ∃ w ∈ ws, value w = some v := by
  rw [value_bag,value_literal] at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h.symm
  obtain ⟨vs,all,h⟩ := Option.bind_eq_some_iff.mp h
  have like := arrange_eq_iff.mp (literal_injective (Option.some.inj h)).2.2
  obtain ⟨_,rfl⟩ := mapM_iff.mp all
  exact List.mem_filterMap.mp ((like.mem_iff v).mpr mem)

/-- The members `A` and `B` have no reply in common. -/
theorem no_common_reply (y : Term 0) : ¬Moves (box (bag [a,b])) (keep y) := fun moves => by
  obtain ⟨⟨i,below⟩,σ,u,v,shape,rest,before,after⟩ := witness moves
  have left := (value_applied ..).symm.trans (value_related before)
  match i,below with
  | 0,_ | 1,_ =>
    cases shape
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp (left.trans (value_constant _))
    cases bad
  | 2,_ =>
    cases shape
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp
      ((value_applied ..).symm.trans ((value_related after).symm.trans (value_constant _)))
    cases bad
  | 3,_ =>
    cases shape
    have inner := Option.map_injective (fun _ _ h => (Tm.app.inj h).2) (left.trans (value_applied ..))
    obtain ⟨_,A,ws,literal,_,members⟩ := (Motion.eachApplied_iff ..).mp
      ((Motion.Tasks.holds_all ..).mp rest _ List.mem_cons_self)
    have opened : Related theory (σ (1 : Fin 2)) (collLit .hashBag A ws) :=
      literal ▸ .computation (ConversionCoherence.stepStar_implies_conv (Motion.applySlots_steps _))
    have reply {v : Term 0} (mem : v ∈ [a,b]) : ∃ w, value w = some v ∧ Moves w (σ (0 : Fin 2)) := by
      obtain ⟨w,here,seen⟩ := member_value (inner.trans (value_related opened)) mem
      obtain ⟨j,place⟩ := List.mem_iff_getElem?.mp here
      exact ⟨w,seen,(members place).2.2 _ List.mem_cons_self⟩
    obtain ⟨_,first,fromA⟩ := reply (v := a) List.mem_cons_self
    obtain ⟨_,second,fromB⟩ := reply (v := b) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd ((reply_of_a fromA first).symm.trans (reply_of_b fromB second)) (by decide)

/-! ### Two tests below one binder

    Stay . n:Name |- Var(n) ~> Var(n)
    Both . forAll(xs, a, forAll(ys, b, a ~> b)) |- Lam(^x.Two(xs,ys)) ~> Done

A variable steps only to itself. The inner test stays below the binder of the
outer one, so a member of `xs` and a member of `ys` can be the same `Var(x)`. -/

namespace BelowABinder

def bags : TypeExpr := .arrow (.base "Name") (.collection .hashBag (.base "T"))

def below (xs : String) : Pattern := DeclaredApplications.applyAt xs [.bvar 0]

def selection : MovementTelescopes.Selection where
  target := ["Members"]
  parts := [.objects (.types [.plain "Name",.plain "T"]),
    .objects (.terms [
      { label := "Var", category := "T", params := [.simple "n" (.base "Name")], syntaxPattern := [] },
      { label := "Lam", category := "T",
        params := [.abstraction "p" (.arrow (.base "Name") (.base "T"))], syntaxPattern := [] },
      { label := "Two", category := "T", params := [.simple "p" (.collection .hashBag (.base "T")),
        .simple "q" (.collection .hashBag (.base "T"))], syntaxPattern := [] },
      constant "Done"] [])]
  sites := [
    site 0 "Stay" [("n",.base "Name")] [] (.apply "Var" [.fvar "n"]) (.apply "Var" [.fvar "n"]),
    site 1 "Both" [("xs",bags),("ys",bags)]
      [.fresh (scopeSlot 0) (.base "Name") [.each "xs" "a" (.each "ys" "b" (becomes "a" "b"))]]
      (.apply "Lam" [.lambda (some "x") (.apply "Two" [below "xs",below "ys"])]) (.apply "Done" [])]
  distinct := by simp [site]

theorem decoded : (assemble selection.parts (Motion.collections selection)).toOption.isSome := by
  kernel_reflexivity

variable {n : Nat}

def name : Term n := .const `Name
def var (x : Term n) : Term n := .app (.const `Var) x
def coll : Term n := ConstructorNames.collTy .hashBag sort

def stay : Motion.Scheme [] :=
  ⟨1,.snoc .nil name,Motion.together [],.step ⟨sort,var (.var 0)⟩ ⟨sort,var (.var 0)⟩⟩

/-- Both collections are applied to the one bound name. -/
def both : Motion.Scheme [] :=
  ⟨2,.snoc (.snoc .nil (.pi name coll)) (.pi name coll),
    Motion.together [
      Motion.fresh name (Motion.together [
        Motion.eachApplied .hashBag sort (.app (.var 2) (.var 0)) fun _ =>
          Motion.eachApplied .hashBag sort (.app (.var 2) (.var 1)) fun _ =>
            Motion.Guard.ask (.step ⟨sort,.var 1⟩ ⟨sort,.var 0⟩),
        Motion.together []]),
      Motion.together []],
    .step ⟨sort,.app (.const `Lam)
        (.lam (.app (.app (.const `Two) (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0))))⟩
      ⟨sort,finished⟩⟩

def theory : Motion.Theory where
  source := selection
  entry := (assemble selection.parts (Motion.collections selection)).toOption.get decoded
  judgments := []
  sites := [stay,both]
  advice := Motion.infer
  objects := by kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by kernel_reflexivity

def program : Program := ⟨selection,theory,by kernel_reflexivity,[]⟩

def Moves {n : Nat} (Γ : Context n) (x y : Term n) : Prop :=
  ∃ typed, program.closed ⟨⟨n,Γ,[],.step ⟨sort,x⟩ ⟨sort,y⟩⟩,typed⟩

theorem checked {qs : List Check} (found : (propose theory.entry 30 qs).isSome) :
    Valid theory.entry qs :=
  (Option.isSome_iff_exists.mp found).elim fun _ proof => proposed _ _ _ proof

theorem itself : Moves (.snoc .nil name) (var (.var 0)) (var (.var 0)) :=
  ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨0,by decide⟩,1,.snoc .nil name,[],
    fun _ => .var 0,rfl,rfl,checked (by kernel_reflexivity),fun _ mem => nomatch mem⟩⟩

def single : Term 0 := .lam (collLit .hashBag sort [var (.var 0)])

theorem same_name : Moves .nil
    (.app (.const `Lam) (.lam (.app (.app (.const `Two) (.app (rename wk single) (.var 0)))
      (.app (rename wk single) (.var 0))))) finished := by
  refine ⟨checked (by kernel_reflexivity),Program.closed_by_instance ⟨⟨1,by decide⟩,0,.nil,[],
    values single single,rfl,rfl,checked (by kernel_reflexivity),?_⟩⟩
  have asked : (applyAt both .nil [] (values single single)).obligations.children =
      [⟨1,.snoc .nil name,[],.step ⟨sort,var (.var 0)⟩ ⟨sort,var (.var 0)⟩⟩] := by
    kernel_reflexivity
  intro q mem
  change q ∈ (applyAt both .nil [] _).obligations.children at mem
  rw [asked] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact itself

end BelowABinder

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.MemberParameters
