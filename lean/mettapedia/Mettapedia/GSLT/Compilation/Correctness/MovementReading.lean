module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleOrigins
public import Mettapedia.GSLT.Compilation.Correctness.FormationChoices
public import Mettapedia.GSLT.Compilation.Correctness.FamilyPaths
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations

/-!
# Reading a mixed presentation at a selected application

The constructor signature and the attached declarations have the same
owner-sensitive application. A movement or an inference occupies one
position, regardless of the number of its conditions. Views of a
collection are chosen at its written occurrence. Each choice is checked
by reconstructing the terms and the whole premise tree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource.Movements (Movement Section)
open Mettapedia.OSLF.MeTTaIL
open Syntax (LanguageDef.Source Pattern TypeExpr)
open LbnfDecode (Decode)
open ParametricDecode (Context Hypothesis Rule heads)
open JudgmentViews (views call)
open CollectionViews (term)

inductive Statement where
  | inference (r : Judgments.Inference)
  | movement (r : Movement)

def Statement.name : Statement → String
  | .inference r => r.name
  | .movement r => r.label

def contents : Section → List Statement
  | .judgments claims => claims.inferences.map .inference
  | .movement m => [.movement m]

def names (t : Pattern) := (CoreReduction.bindNames [] t).freeFvarNames

def inPremise : Hypothesis TypeExpr → List String
  | .call c => c.args.flatMap names
  | .proving _ _ _ l r => names l ++ names r
  | .absent _ t => names t
  | .fresh x _ ps => (ps.flatMap inPremise).filter (· != x)
  | .assuming h ps => h.args.flatMap names ++ ps.flatMap inPremise
  | .each xs name p => xs :: (inPremise p).filter (· != name)

def missing (m : Movement) :=
  (names m.left ++ m.premises.flatMap inPremise ++ names m.right).eraseDups.filter
    (fun x => !(m.context.map Prod.fst).contains x)

variable (l : LanguageDef.Source)

def conditions : Hypothesis TypeExpr → List (Hypothesis TypeExpr)
  | .call c => (call l c).map .call
  | .proving claim bs ends x y => do
    return .proving claim bs ends (← term (views l) x) (← term (views l) y)
  | .absent x t => (term (views l) t).map (.absent x)
  | .fresh x t ps => (ps.mapM conditions).map (.fresh x t)
  | .assuming c ps => do return .assuming (← call l c) (← ps.mapM conditions)
  | .each xs name p => (conditions p).map (.each xs name)

def readings (m : Movement) (level : Nat) : List Movement := do
  let written := l.terms.flatMap (fun rule => rule.params.map Syntax.TermParam.typeExpr)
  let stock := (SortEnumeration.ordinary l.typeNames level ++ written).eraseDups
  let extra ← FormationChoices.contexts stock (missing m)
  let ps ← m.premises.mapM (conditions l)
  let x ← term (views l) m.left
  let y ← term (views l) m.right
  return {m with context := m.context ++ extra,premises := ps,left := x,right := y}

theorem shape {m result : Movement} {n : Nat} (ok : result ∈ readings l m n) :
    result.label = m.label ∧ result.producesEquation = m.producesEquation ∧ m.context <+: result.context := by
  unfold readings at ok
  simp only [bind,pure,List.mem_flatMap,List.mem_singleton] at ok
  obtain ⟨extra,_,ps,_,x,_,y,_,rfl⟩ := ok
  exact ⟨rfl,rfl,extra,rfl⟩

variable {H : Sorts}

def prepare (H : Sorts) (m : Movement) : Decode (Scheme H Rule) := do
  unless (m.context.map Prod.fst).Nodup do throw s!"duplicate variable in {m.label}"
  return ⟨[],.nil,← ParametricDeclarations.rule (ParametricImports.ordinarySort H) m.rule⟩

def provisional (H : Sorts) : Statement → Decode (Scheme H Rule)
  | .inference r => JudgmentFormation.inference H r
  | .movement m => prepare H m

/-- A bare variable in an ordinary step or path premise calls the
captured body in place. A later call can also address a variable first
received there. An explicit application specifies its own operands. -/
def inheritScope {V : Type} (known : ImplicitArguments.Readings H V) :
    List (Hypothesis (Ty H V)) → List (Hypothesis (Ty H V))
  | [] => []
  | .proving what ds ends x y :: ps =>
    let scope := match ds,ends,x with
      | [],none,.fvar name => (known.lookup name).getD []
      | _,_,_ => ds
    let later := match y with
      | .fvar name => known ++ [(name,scope)]
      | _ => known
    .proving what scope ends x y :: inheritScope later ps
  | p :: ps => p :: inheritScope known ps

theorem inherited {V : Type} (known : ImplicitArguments.Readings H V) (x y : String)
    (claim : Judgments.Claim) (ps : List (Hypothesis (Ty H V))) :
    inheritScope known (.proving claim [] none (.fvar x) (.fvar y) :: ps) =
      let ds := (known.lookup x).getD []
      .proving claim ds none (.fvar x) (.fvar y) :: inheritScope (known ++ [(y,ds)]) ps := by
  simp [inheritScope]

def vocabulary (parts : List Section) : Decode Context := do
  let claims := parts.filterMap fun
    | .judgments b => some b
    | .movement _ => none
  let base ← JudgmentFormation.read l claims
  let rs ← (parts.flatMap contents).mapM (provisional (heads base.context.families))
  ParametricRelations.supply
    ⟨base.context.families,{base.context.signature with rules := rs}⟩

structure Assembly where
  entry : Entry
  family : Owned.Family Section
  typed : Context
  admitted : FamilyFormation.Admissible typed.signature

abbrev Authored := Owned.Source Section

def modules (files : Files Authored) : Files Document :=
  ⟨files.library.map (fun x => (x.1,x.2.document)),files.main.document⟩

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements
