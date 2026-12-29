module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AnsweredRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OrdinaryServices
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionReadback
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# A path premise at a bag-indexed sort

A cell is indexed by a bag of names, so `Cell {P,Q}` and `Cell {Q,P}` are
two spellings of one sort. The judgment `joined(x,y)` holds if a path leads
from `x` to `y`, whatever their sorts are.

Suppose that any two cells of one sort move to each other. Then a variable
of the first sort moves to the cell that `Make` builds, this cell can be
written at the second sort, and from there it moves to a variable of the
second sort. This is one proof of a path, and the two variables are joined.

Suppose instead that any two cells of one sort are equal. The same three
links answer the question about the path, but each of them is a proof of
its own. The equations are at different spellings of the sort, and no
single proof covers both. The rule for `joined` has its premise answered and
still cannot be used. So already the map that changes no name does not act
on answers, and the condition on path premises cannot be left out.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CellPaths

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType Pattern TypeExpr)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section Header)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint Query AtPoint observe InstanceAt Point)
open Motion.Display (Related)
open PathPremises (Shape)
open Program (Shows Reads closed_by_instance closed_of_shows closed_path_iff)
open Observations.CollectionRetypes
open Relation (ReflTransGen)
open FamilyReading.Receiving (Acts ActionOf Plain PathInputs)

/-! ### The two theories -/

/-- Two cells of one sort move to each other, or they are equal. -/
inductive Mode where
  | steps | equations
  deriving DecidableEq

def names : InductiveSyntax.Term := .app (.name "HashBag") (.name "Proc")

def objects : Section := .objects (.inductives [
  ⟨"Proc",[],[],.name "Type",[⟨"P",[],.name "Proc"⟩,⟨"Q",[],.name "Proc"⟩]⟩,
  ⟨"Cell",[],[⟨"ps",names⟩],.name "Type",
    [⟨"Make",[⟨"ps",names⟩],.app (.name "Cell") (.name "ps")⟩]⟩])

def joined : Header :=
  ⟨"joined",[⟨"X",[],.name "Type"⟩,⟨"Y",[],.name "Type"⟩,⟨"x",[],.name "X"⟩,⟨"y",[],.name "Y"⟩],
    [],.ordinary,none,false⟩

/-- `Same[X] . x:X, y:X |- x ~> y`, or the equation. -/
def sameSite (m : Mode) : MovementTelescopes.Site :=
  ⟨⟨[],0,"CellPaths",0,0,0⟩,
    .movement ⟨"Same",[("X",.inr (.name "Type")),("x",.inl (.base "X")),("y",.inl (.base "X"))],
      [],m = .equations,.fvar "x",.fvar "y",[]⟩,1⟩

/-- `Join[X,Y] . x:X, y:Y | [X,Y] x ~>* y |- joined(x,y)`. -/
def joinSite : MovementTelescopes.Site :=
  ⟨⟨[],0,"CellPaths",1,0,0⟩,
    .inference ⟨"Join",[⟨"X",[],.name "Type"⟩,⟨"Y",[],.name "Type"⟩,⟨"x",[],.name "X"⟩,
        ⟨"y",[],.name "Y"⟩],
      [.proving .path (.base "X") (.base "Y") (.fvar "x") (.fvar "y")],
      ⟨"joined",[.fvar "X",.fvar "Y",.fvar "x",.fvar "y"]⟩,none,[]⟩,1⟩

def selection (m : Mode) : MovementTelescopes.Selection where
  target := ["CellPaths"]
  parts := [objects,.judgments [joined]]
  sites := [sameSite m,joinSite]
  distinct := by simp [sameSite,joinSite]

section Reading
set_option maxRecDepth 100000

theorem decoded (m : Mode) :
    (assemble (selection m).parts (Motion.collections (selection m))).toOption.isSome := by
  cases m <;> kernel_reflexivity

def entry (m : Mode) : Entry :=
  (assemble (selection m).parts (Motion.collections (selection m))).toOption.get (decoded m)

def sorts {n : Nat} : Term n := .head (.sort Tower.zero)

def places : Context 4 := .snoc (.snoc (.snoc (.snoc .nil sorts) sorts) (.var 1)) (.var 1)

def sig : Signature := [⟨joined,4,places⟩]

def join {n : Nat} (X Y x y : Term n) : Call sig n :=
  ⟨⟨0,by decide⟩,(vector 4 [X,Y,x,y]).get (by simp [vector])⟩

def sameScheme (m : Mode) : Motion.Scheme sig :=
  ⟨3,.snoc (.snoc (.snoc .nil sorts) (.var 0)) (.var 1),Motion.together [],
    match m with
    | .steps => .step ⟨.var 2,.var 1⟩ ⟨.var 2,.var 0⟩
    | .equations => .equation (.var 2) (.var 1) (.var 0)⟩

def joinScheme : Motion.Scheme sig :=
  ⟨4,places,Motion.together [Motion.Guard.ask (.path ⟨.var 3,.var 1⟩ ⟨.var 2,.var 0⟩),
    Motion.together []],.judgment (join (.var 3) (.var 2) (.var 1) (.var 0))⟩

/-- A variable has the type that its context gives. -/
def advice : Motion.Advice := fun _ _ {_} Γ t =>
  match t with
  | .var i => some (Γ.lookup i)
  | _ => none

theorem same_read (m : Mode) : Motion.lower (entry m) sig (advice (entry m) (sameSite m)) (sameSite m) =
    some (sameScheme m) := by cases m <;> kernel_reflexivity

theorem join_clause : Motion.clause joinSite.statement = some
    ⟨[⟨"X",[],.name "Type"⟩,⟨"Y",[],.name "Type"⟩,⟨"x",[],.name "X"⟩,⟨"y",[],.name "Y"⟩],
      [.proving .path [] (some (.base "X",.base "Y")) (.fvar "x") (.fvar "y")],
      .judgment ⟨"joined",[.fvar "X",.fvar "Y",.fvar "x",.fvar "y"]⟩,[]⟩ := by
  simp [Motion.clause,joinSite,JudgmentFormation.premise]

theorem join_read (m : Mode) : Motion.lower (entry m) sig (advice (entry m) joinSite) joinSite =
    some joinScheme := by
  unfold Motion.lower Motion.openClause
  simp only [join_clause]
  cases m <;> kernel_reflexivity

def theory (m : Mode) : Motion.Theory where
  source := selection m
  entry := entry m
  judgments := sig
  sites := [sameScheme m,joinScheme]
  advice := advice
  objects := by cases m <;> kernel_reflexivity
  headers := by cases m <;> kernel_reflexivity
  installed := by
    change List.mapM _ [sameSite m,joinSite] = _
    simp [same_read m,join_read m]

def program (m : Mode) : Program where
  source := selection m
  root := theory m
  selected := by cases m <;> kernel_reflexivity
  services := []

end Reading

-- The entry is a computed value. Only the kernel evaluates it.
attribute [local irreducible] entry

variable {n : Nat} {m : Mode}

/-! ### Two cells and their contents -/

def proc : Term n := .const `Proc
def pq : List (Term n) := [.const `P,.const `Q]
def qp : List (Term n) := [.const `Q,.const `P]
def cell (xs : List (Term n)) : Term n := .app (.const `Cell) (ConstructorNames.collLit .hashBag proc xs)
def make (xs : List (Term n)) : Term n := .app (.const `Make) (ConstructorNames.collLit .hashBag proc xs)

/-- `x : Cell {P,Q}, y : Cell {Q,P}`. -/
def two : Context 2 := .snoc (.snoc .nil (cell pq)) (cell qp)

def start : Endpoint 2 := ⟨cell pq,.var 1⟩
def made : Endpoint 2 := ⟨cell pq,make pq⟩
def shown : Endpoint 2 := ⟨cell qp,make qp⟩
def finish : Endpoint 2 := ⟨cell qp,.var 0⟩

/-- A question in this context, with no assumptions. -/
def ask (m : Mode) (g : Motion.Goal sig 2) : Query (theory m) := ⟨2,two,[],g⟩

def question (m : Mode) : Query (theory m) :=
  ask m (.judgment (join (cell pq) (cell qp) (.var 1) (.var 0)))

def three (X x y : Term 2) : Assignment 3 2 := (vector 3 [X,x,y]).get (by simp [vector])
def four (X Y x y : Term 2) : Assignment 4 2 := (vector 4 [X,Y,x,y]).get (by simp [vector])

theorem valid {qs : List Check} (fuel : Nat) (h : (propose (entry m) fuel qs).isSome) :
    Valid (entry m) qs := by
  obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp h
  exact proposed _ _ _ proof

section Formation
set_option maxRecDepth 100000

theorem at_start : AtPoint (theory m) ⟨2,two,[],start⟩ :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem at_made : AtPoint (theory m) ⟨2,two,[],made⟩ :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem at_shown : AtPoint (theory m) ⟨2,two,[],shown⟩ :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem at_finish : AtPoint (theory m) ⟨2,two,[],finish⟩ :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem asked : Motion.Typed (theory m) (question m) :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem same_first : Valid (entry m) (Motion.applyAt (sameScheme m) two []
    (three (cell pq) (.var 1) (make pq))).obligations.checks :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem same_last : Valid (entry m) (Motion.applyAt (sameScheme m) two []
    (three (cell qp) (make qp) (.var 0))).obligations.checks :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem join_checks : Valid (entry m) (Motion.applyAt joinScheme two []
    (four (cell pq) (cell qp) (.var 1) (.var 0))).obligations.checks :=
  valid 20 (by cases m <;> kernel_reflexivity)

theorem quiet : FamilyReading.Receiving.isolated (program m) := by
  cases m <;> kernel_reflexivity

theorem plain : Motion.Display.plainTerms (theory m) := by
  cases m <;> kernel_reflexivity

/-- The map that changes no name, from either theory to the second one. -/
theorem unchanged_checks (m : Mode) : Valid (entry .equations)
    (OpenAction.checks (program m).root.signature (program .equations).root.signature
      (OpenAction.identity sig)) :=
  valid (m := .equations) 20 (by cases m <;> kernel_reflexivity)

end Formation

theorem cells : Related (theory m) (cell pq : Term 2) (cell qp) :=
  .app (.same _) (.bag _ (List.Perm.swap _ _ _))

theorem makes : Related (theory m) (make pq : Term 2) (make qp) :=
  .app (.same _) (.bag _ (List.Perm.swap _ _ _))

/-! ### The rules and the judgment -/

abbrev ruleSame (m : Mode) : (theory m).Index := ⟨0,by simp [theory,selection]⟩
abbrev ruleJoin (m : Mode) : (theory m).Index := ⟨1,by simp [theory,selection]⟩

theorem site_cases (i : (theory m).Index) : i = ruleSame m ∨ i = ruleJoin m := by
  obtain ⟨i,h⟩ := i
  have : i < 2 := by simpa [theory,selection] using h
  simp only [Fin.mk.injEq]
  omega

theorem join_at (σ : Assignment 4 n) :
    (join (.var 3) (.var 2) (.var 1) (.var 0) : Call sig 4).atSub σ =
      join (σ 3) (σ 2) (σ 1) (σ 0) := by
  refine congrArg (Call.mk (⟨0,by decide⟩ : Fin sig.length)) (funext fun i => ?_)
  obtain ⟨i,h⟩ := i
  have h : i < 4 := h
  interval_cases i <;> rfl

/-- There is one judgment, and it has four arguments. -/
theorem join_eta (c : Call sig n) : ∃ X Y x y, c = join X Y x y := by
  obtain ⟨⟨i,h⟩,vs⟩ := c
  have h' : i < 1 := h
  obtain rfl : i = 0 := by omega
  refine ⟨vs (⟨3,by decide⟩ : Fin 4),vs (⟨2,by decide⟩ : Fin 4),vs (⟨1,by decide⟩ : Fin 4),
    vs (⟨0,by decide⟩ : Fin 4),?_⟩
  refine congrArg (Call.mk (⟨0,by decide⟩ : Fin sig.length)) (funext fun i => ?_)
  obtain ⟨i,h⟩ := i
  have h : i < 4 := h
  interval_cases i <;> rfl

theorem join_fields (X Y x y X' Y' x' y' : Term n) :
    Motion.fields (.judgment (join X Y x y) : Motion.Goal sig n) (.judgment (join X' Y' x' y')) =
      some [(X,X'),(Y,Y'),(x,x'),(y,y')] := rfl

private def field (c : Call sig n) (k : Nat) : Option (Term n) :=
  if h : k < (sig.get c.index).count then some (c.values ⟨k,h⟩) else none

theorem join_values {X Y x y X' Y' x' y' : Term n} (same : join X Y x y = join X' Y' x' y') :
    x = x' ∧ y = y' :=
  ⟨Option.some.inj (congrArg (field · 1) same),Option.some.inj (congrArg (field · 0) same)⟩

theorem typed_step {a b : Endpoint 2} (one : AtPoint (theory m) ⟨2,two,[],a⟩)
    (last : AtPoint (theory m) ⟨2,two,[],b⟩) : Motion.Typed (theory m) (ask m (.step a b)) :=
  (Motion.step_points (theory m) (x := ⟨2,two,[],a⟩) (y := ⟨2,two,[],b⟩) rfl).mpr ⟨one,last⟩

theorem typed_path {a b : Endpoint 2} (one : AtPoint (theory m) ⟨2,two,[],a⟩)
    (last : AtPoint (theory m) ⟨2,two,[],b⟩) : Motion.Typed (theory m) (ask m (.path a b)) :=
  (Motion.path_points (x := ⟨2,two,[],a⟩) (y := ⟨2,two,[],b⟩) rfl).mpr ⟨one,last⟩

theorem typed_law {T x y : Term 2} (one : AtPoint (theory m) ⟨2,two,[],⟨T,x⟩⟩)
    (last : AtPoint (theory m) ⟨2,two,[],⟨T,y⟩⟩) :
    Motion.Typed (theory m) (ask m (.equation T x y)) := by
  intro c mem
  simp only [ask,Motion.Sequent.requirements,List.flatMap_nil,List.nil_append,
    Motion.Goal.requirements,List.mem_cons,List.not_mem_nil,or_false] at mem
  have first (c) (h : c ∈ Motion.Endpoint.requirements two ⟨T,x⟩) := one c (List.mem_append_right _ h)
  have second (c) (h : c ∈ Motion.Endpoint.requirements two ⟨T,y⟩) := last c (List.mem_append_right _ h)
  rcases mem with rfl | rfl | rfl
  · exact first _ (by simp [Motion.Endpoint.requirements])
  · exact first _ (by simp [Motion.Endpoint.requirements])
  · exact second _ (by simp [Motion.Endpoint.requirements])

def origin (m : Mode) : (program m).State := ⟨⟨2,two,[],start⟩,at_start⟩
def target (m : Mode) : (program m).State := ⟨⟨2,two,[],finish⟩,at_finish⟩
def middle (m : Mode) : (program m).State := ⟨⟨2,two,[],made⟩,at_made⟩
def retyped (m : Mode) : (program m).State := ⟨⟨2,two,[],shown⟩,at_shown⟩

/-- `x ~>* y`. -/
def route (m : Mode) : (program m).Claim := ⟨ask m (.path start finish),typed_path at_start at_finish⟩

/-- `joined(x,y)`. -/
def verdict (m : Mode) : (program m).Claim := ⟨question m,asked⟩

/-! ### The path is one proof where the cells move -/

theorem first_step : (program .steps).closed
    ⟨ask .steps (.step start made),typed_step at_start at_made⟩ :=
  closed_by_instance ⟨ruleSame .steps,2,two,[],three (cell pq) (.var 1) (make pq),rfl,rfl,
    same_first,nofun⟩

/-- The end of a step can be written at the other spelling of its sort. -/
theorem second_step : (program .steps).closed
    ⟨ask .steps (.step start shown),typed_step at_start at_shown⟩ := by
  refine closed_of_shows (r := ⟨ask .steps (.step start made),typed_step at_start at_made⟩) ?_ first_step
  refine Motion.Display.agrees_complete _ (fun _ => Iff.rfl) rfl ?_
  simp only [List.forall_mem_cons]
  exact ⟨.same _,.same _,cells,makes,nofun⟩

theorem third_step : (program .steps).closed
    ⟨ask .steps (.step shown finish),typed_step at_shown at_finish⟩ :=
  closed_by_instance ⟨ruleSame .steps,2,two,[],three (cell qp) (make qp) (.var 0),rfl,rfl,
    same_last,nofun⟩

theorem route_of_steps : (program .steps).closed (route .steps) := by
  refine (closed_path_iff (x := origin .steps) (y := target .steps) rfl).mpr
    ⟨route .steps,origin .steps,target .steps,.refl,rfl,.inl ?_⟩
  exact .tail (.single ⟨⟨ask .steps (.step start shown),typed_step at_start at_shown⟩,
      ((program .steps).view_step _ (origin .steps) (retyped .steps)).mpr rfl,second_step⟩)
    ⟨⟨ask .steps (.step shown finish),typed_step at_shown at_finish⟩,
      ((program .steps).view_step _ (retyped .steps) (target .steps)).mpr rfl,third_step⟩

/-- The rule for `joined` uses the path as one premise. -/
theorem joined_of_route : (program m).system.Derives (· ∈ [route m]) (verdict m) := by
  refine ((program m).derives_iff _ _).mpr fun D facts rules _ => rules _ asked ?_
  change Motion.Direct (theory m) _ (question m)
  refine .source ⟨ruleJoin m,2,two,[],four (cell pq) (cell qp) (.var 1) (.var 0),
    ?_,rfl,join_checks,?_⟩
  · exact congrArg (fun c => (⟨2,two,[],.judgment c⟩ : Query (theory m)))
      (join_at (four (cell pq) (cell qp) (.var 1) (.var 0))).symm
  · intro q mem
    obtain rfl := List.mem_singleton.mp (show q ∈ [(route m).val] from mem)
    exact facts (route m) (List.mem_singleton.mpr rfl)

theorem joined_of_steps : (program .steps).closed (verdict .steps) := by
  refine fun D none rules permit =>
    ((program .steps).derives_iff _ _).mp joined_of_route D (fun q mem => ?_) rules permit
  obtain rfl := List.mem_singleton.mp mem
  exact route_of_steps D none rules permit

/-! ### The path is an answer where the cells are equal -/

theorem first_law : (program .equations).closed
    ⟨ask .equations (.equation (cell pq) (.var 1) (make pq)),typed_law at_start at_made⟩ :=
  closed_by_instance ⟨ruleSame .equations,2,two,[],three (cell pq) (.var 1) (make pq),rfl,rfl,
    same_first,nofun⟩

theorem last_law : (program .equations).closed
    ⟨ask .equations (.equation (cell qp) (make qp) (.var 0)),typed_law at_shown at_finish⟩ :=
  closed_by_instance ⟨ruleSame .equations,2,two,[],three (cell qp) (make qp) (.var 0),rfl,rfl,
    same_last,nofun⟩

/-- One state written at both spellings of its sort. -/
theorem middle_shown : (program m).closed
    ⟨ask m (.path made shown),typed_path at_made at_shown⟩ := by
  refine closed_of_shows (r := ⟨ask m (.path made made),typed_path at_made at_made⟩) ?_ ?_
  · refine Motion.Display.agrees_complete _ (fun _ => Iff.rfl) rfl ?_
    simp only [List.forall_mem_cons]
    exact ⟨.same _,.same _,cells,makes,nofun⟩
  · exact (closed_path_iff (x := middle m) (y := middle m) rfl).mpr
      ⟨_,middle m,middle m,.refl,rfl,.inl .refl⟩

theorem route_answered : Reads (.any (program .equations)) (route .equations) := by
  refine .path (x := origin .equations) (y := target .equations) rfl ?_
  have one : (program .equations).Reaches (origin .equations) (middle .equations) :=
    .of_conversion (((program .equations).law_iff _ rfl).mpr first_law)
  have two' : (program .equations).Reaches (middle .equations) (retyped .equations) :=
    .of_path rfl middle_shown
  have three' : (program .equations).Reaches (retyped .equations) (target .equations) :=
    .of_conversion (((program .equations).law_iff _ rfl).mpr last_law)
  exact (one.trans two').trans three'

/-! ### No single proof of the path exists there -/

/-- Nothing moves in the second theory. -/
theorem still {q : (program .equations).Claim} (proof : (program .equations).closed q) :
    ∀ x y, observe q.val ≠ .step x y := by
  refine Program.closed_induction (M := fun q => ∀ x y, observe q.val ≠ .step x y) ?_ ?_ proof
  · intro q go x y seen
    unfold Motion.Advance at go
    rw [seen] at go
    obtain ⟨_,_,_,⟨r,here,i,n,Γ,hs,σ,rfl,_⟩,_⟩ := go
    rcases site_cases i with rfl | rfl
    · exact nomatch (show (none : Option (_ × _)) = some _ from here)
    · exact nomatch (show (none : Option (_ × _)) = some _ from here)
  · intro q use granted available x y seen
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · exact (FamilyReading.Receiving.no_child quiet k ((program .equations).central granted)).elim
    · obtain ⟨_,_,_,path,_⟩ := ((program .equations).conversion_iff .modulo q law).mp granted
      rw [seen] at path
      cases path
    · obtain ⟨_,found,_⟩ := ((program .equations).provider_iff .modulo q i j ps).mp granted
      simp [program] at found
    · obtain ⟨u,v,shape⟩ := Motion.Display.shows_step (Program.display_iff.mp granted) seen
      exact (available r List.mem_cons_self).2 u v shape
    · obtain ⟨_,_,inside⟩ := ((program .equations).congruence_iff .modulo q r i).mp granted
      rcases q with ⟨⟨n,Γ,hs,g⟩,_⟩
      cases g with
      | step => simp [equationContext] at inside
      | _ => cases seen

/-- What displays a path question of this context is a path question of
this context, and its ends display the ends. -/
theorem ends_shown {r q : (program m).Claim} {a b : Endpoint 2}
    (run : ReflTransGen Shows r q) (seen : q.val = ask m (.path a b)) :
    ∃ a' b', r.val = ask m (.path a' b') ∧ Related (theory m) a'.type a.type ∧
      Related (theory m) a'.value a.value ∧ Related (theory m) b'.type b.type ∧
        Related (theory m) b'.value b.value := by
  induction run using ReflTransGen.head_induction_on with
  | refl => exact ⟨a,b,seen,.same _,.same _,.same _,.same _⟩
  | @head r s first _ ih =>
    obtain ⟨a',b',here,t₁,v₁,t₂,v₂⟩ := ih
    obtain ⟨fuel,ok⟩ := first
    obtain ⟨g,hs,ps,eq,facts,fields,all⟩ := Motion.Display.agrees_sound (theory m) ok
    rw [here] at eq
    obtain ⟨⟨n,Γ,ks,g₀⟩,formed⟩ := r
    dsimp only at eq facts fields
    cases eq
    have none : ks = [] := List.eq_nil_iff_forall_not_mem.mpr fun p mem =>
      List.not_mem_nil ((facts p).mp mem)
    subst none
    cases g₀ with
    | path x y =>
      cases fields
      simp only [List.forall_mem_cons] at all
      obtain ⟨r₁,r₂,r₃,r₄,_⟩ := all
      exact ⟨x,y,rfl,r₁.trans t₁,r₂.trans v₁,r₃.trans t₂,r₄.trans v₂⟩
    | _ => simp [Motion.fields] at fields

theorem to_variable {x : Term n} {i : Fin n} (h : Related (theory m) x (.var i)) :
    ConversionCoherence.StepStar Tower.rules x (.var i) := by
  have conv := (related_to_conv_of_bagSetFreeNormalizable_right plain h
    (bagSetFreeNormalizable_of_free (bagSetLitFree_var i))).1
  obtain ⟨w,left,right⟩ :=
    EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric conv
  exact normalForm_stepStar_eq (normalForm_var i) right ▸ left

theorem normal_cell {a b : String} :
    NormalForm (cell [.const (.mkSimple a),.const (.mkSimple b)] : Term n) := by
  refine normalForm_app (normalForm_const _) (normalForm_collLit _ (normalForm_const _) ?_) nofun
  simp only [List.forall_mem_cons]
  exact ⟨normalForm_const _,normalForm_const _,nofun⟩

/-- No spelling of a sort fits both variables. -/
theorem no_common_sort {T x y : Term 2} (one : AtPoint (theory m) ⟨2,two,[],⟨T,x⟩⟩)
    (last : AtPoint (theory m) ⟨2,two,[],⟨T,y⟩⟩)
    (left : Related (theory m) x (.var 1)) (right : Related (theory m) y (.var 0)) : False := by
  obtain ⟨_,_,hx⟩ := formed_iff.mp one
  obtain ⟨_,_,hy⟩ := formed_iff.mp last
  have h1 := (OperatorSubstitution.preserves hx (to_variable left)).typing
  have h0 := (OperatorSubstitution.preserves hy (to_variable right)).typing
  have c1 : Conv Tower.rules.headEq (cell pq : Term 2) T Tower.rules.computation :=
    (var_typing_generation h1).toConvOfSourceDisjointHeads
      (fun _ => normalForm_not_conv_head (normal_cell (a := "P") (b := "Q")) nofun)
  have c0 : Conv Tower.rules.headEq (cell qp : Term 2) T Tower.rules.computation :=
    (var_typing_generation h0).toConvOfSourceDisjointHeads
      (fun _ => normalForm_not_conv_head (normal_cell (a := "Q") (b := "P")) nofun)
  have same : (cell pq : Term 2) = cell qp :=
    normalForm_conv_eq (normal_cell (a := "P") (b := "Q")) (normal_cell (a := "Q") (b := "P"))
      (.trans _ _ _ c1 (.symm _ _ c0))
  simp [cell,pq,qp,ConstructorNames.collLit,ConstructorNames.collCons] at same

theorem no_route {q : (program .equations).Claim} {a b : Endpoint 2}
    (seen : q.val = ask .equations (.path a b))
    (left : Related (theory .equations) a.value (.var 1))
    (right : Related (theory .equations) b.value (.var 0)) : ¬ (program .equations).closed q := by
  intro proof
  have shape₀ : observe q.val = .path (⟨2,two,[],a⟩ : Point sig) ⟨2,two,[],b⟩ := by rw [seen]; rfl
  obtain ⟨hx,hy⟩ := (Motion.path_points shape₀).mp q.property
  obtain ⟨r,⟨u,hu⟩,⟨v,hv⟩,shown,shape,chain⟩ :=
    (closed_path_iff (x := ⟨_,hx⟩) (y := ⟨_,hy⟩) shape₀).mp proof
  obtain ⟨a',b',here,_,v₁,_,v₂⟩ := ends_shown shown seen
  rw [here] at shape
  obtain ⟨one,two⟩ := Shape.path.inj shape
  dsimp only at one two
  subst one two
  have ends : ∃ w, (⟨2,CellPaths.two,[],b'⟩ : Point sig) = ⟨2,CellPaths.two,[],⟨a'.type,w⟩⟩ := by
    rcases chain with run | same
    · rcases run.cases_head with eq | ⟨w,⟨e,edge,done⟩,_⟩
      · exact ⟨a'.value,(congrArg Subtype.val eq).symm⟩
      · exact absurd (((program .equations).view_step ..).mp edge) (still done _ _)
    · exact Program.Level.of_conversion same
  obtain ⟨w,eq⟩ := ends
  obtain rfl : b' = ⟨a'.type,w⟩ := eq_of_heq (Motion.Point.mk.inj eq).2.2.2
  exact no_common_sort hu hv (v₁.trans left) (v₂.trans right)

theorem route_unproved : ¬ (program .equations).closed (route .equations) :=
  no_route rfl (.same _) (.same _)

/-- The rule for `joined` cannot be used, although its premise is answered. -/
theorem not_joined : ¬ (program .equations).closed (verdict .equations) := by
  intro proof
  suffices all : ∀ X Y x y : Term 2,
      (verdict .equations).val = ask .equations (.judgment (join X Y x y)) →
        Related (theory .equations) x (.var 1) → Related (theory .equations) y (.var 0) → False from
    all _ _ _ _ rfl (.same _) (.same _)
  refine Program.closed_induction (M := fun q => ∀ X Y x y : Term 2,
    q.val = ask .equations (.judgment (join X Y x y)) →
      Related (theory .equations) x (.var 1) → Related (theory .equations) y (.var 0) → False)
    ?_ ?_ proof
  · rintro ⟨q,ok⟩ go X Y x y here one last
    dsimp only at here go
    subst here
    change Motion.Direct (theory .equations) _ ⟨2,two,[],.judgment (join X Y x y)⟩ at go
    cases go with
    | source inst =>
      obtain ⟨i,n,Γ,hs,σ,eq,_,_,children⟩ := inst
      rcases site_cases i with rfl | rfl
      · have kind := congrArg (fun q : Query (theory .equations) => match q.goal with
          | .judgment _ => true
          | _ => false) eq
        exact Bool.noConfusion (show true = false from kind)
      · change Assignment 4 n at σ
        have eq : (⟨2,two,[],.judgment (join X Y x y)⟩ : Query (theory .equations)) =
            ⟨n,Γ,hs,.judgment (join (σ 3) (σ 2) (σ 1) (σ 0))⟩ :=
          eq.trans (congrArg (fun c => (⟨n,Γ,hs,.judgment c⟩ : Query (theory .equations)))
            (join_at σ))
        injection eq with d c h g
        subst d
        obtain rfl := eq_of_heq c
        obtain rfl := eq_of_heq h
        obtain ⟨hx,hy⟩ := join_values (Motion.Goal.judgment.inj (eq_of_heq g))
        obtain ⟨ok,done,_⟩ := children ⟨2,two,[],.path ⟨σ 3,σ 1⟩ ⟨σ 2,σ 0⟩⟩
          (List.mem_singleton.mpr rfl)
        exact no_route rfl (hx ▸ one) (hy ▸ last) done
    | assumption _ _ _ mem => cases mem
    | structural _ different _ => cases different
  · rintro ⟨q,ok⟩ use granted available X Y x y here one last
    dsimp only at here
    subst here
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · exact (FamilyReading.Receiving.no_child quiet k ((program .equations).central granted)).elim
    · obtain ⟨_,_,_,path,_⟩ := ((program .equations).conversion_iff .modulo _ law).mp granted
      cases path
    · obtain ⟨_,found,_⟩ := ((program .equations).provider_iff .modulo _ i j ps).mp granted
      simp [program] at found
    · obtain ⟨g,hs,ps,eq,facts,fields,all⟩ :=
        Motion.Display.agrees_sound (theory .equations) (Program.display_iff.mp granted)
      have ready := (available r List.mem_cons_self).2
      obtain ⟨⟨n,Γ,ks,g₀⟩,formed⟩ := r
      dsimp only [ask] at eq facts fields
      cases eq
      have none : ks = [] := List.eq_nil_iff_forall_not_mem.mpr fun p mem =>
        List.not_mem_nil ((facts p).mp mem)
      subst none
      cases g₀ with
      | judgment c =>
        obtain ⟨X',Y',x',y',rfl⟩ := join_eta c
        cases (join_fields X' Y' x' y' X Y x y).symm.trans fields
        simp only [List.forall_mem_cons] at all
        obtain ⟨_,_,r₃,r₄,_⟩ := all
        exact ready X' Y' x' y' rfl (r₃.trans one) (r₄.trans last)
      | _ => simp [Motion.fields] at fields
    · obtain ⟨_,_,inside⟩ := ((program .equations).congruence_iff .modulo _ r i).mp granted
      simp [ask,equationContext] at inside

/-! ### The map that changes no name -/

/-- The map that changes no name, from either theory to the second one. -/
def unchanged (m : Mode) : ActionOf (program m) (program .equations) :=
  ⟨OpenAction.identity sig,OpenAction.checked (L := (program m).root.signature)
    (K := (program .equations).root.signature) (unchanged_checks m)⟩

theorem not_acts : ¬ Acts (unchanged m) := by
  intro act
  have image {q : (program m).Claim} {r : (program .equations).Claim} (same : q.val = r.val) :
      (unchanged m).claim q = r :=
    Subtype.ext ((OpenAction.identity_sequent (ds := sig) q.val).trans same)
  have answer := act [route m] (verdict m)
    (fun p mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨by simp [FamilyReading.Receiving.positive,route,ask,Motion.structural],nofun⟩)
    ⟨by simp [FamilyReading.Receiving.positive,verdict,question,ask,Motion.structural],nofun⟩
    joined_of_route (fun p mem => by
      obtain rfl := List.mem_singleton.mp mem
      rw [image (q := route m) (r := route .equations) rfl]
      exact route_answered)
  rw [image (q := verdict m) (r := verdict .equations) rfl] at answer
  cases answer with
  | step seen => cases seen
  | path seen => cases seen
  | proved proof => exact not_joined proof

end Mettapedia.GSLT.Compilation.Correctness.CellPaths
