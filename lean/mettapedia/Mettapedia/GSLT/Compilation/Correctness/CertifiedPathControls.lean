module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceStepControls
public import Mettapedia.Tools.KernelReflexivity

/-!
# Replay controls for primitive judgment gates

The first judgment checks the actual conditional call of Attestations.
The second checks a two-link path crossing sorts. Its second link
requires a nonreflexive conversion to the redex. Changing the sort at
the join produces two individually accepted links but no path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EngineCoded.Schematic.Uniform
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments
open Paths

namespace Example

def direct : Chain Witness := [((T,call.start),call.proof,(T,call.finish))]

def suppliedPath := (observed .path).supplied ([],[],[direct])

theorem one_link :
    Paths.replay (Mode.step .presentation Phase.start.provider Phase.start.stage.definition)
      (T,call.start) direct (T,call.finish) := by
  have one : Mode.step .presentation Phase.start.provider Phase.start.stage.definition
      (T,call.start) call.proof (T,call.finish) :=
    Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true
      ((checkStep_eq_some_iff _ _ _).mpr transferred.2.sound.1)⟩
  exact (snoc _ _ _ [] ((T,call.start),call.proof,(T,call.finish))).mpr
    ⟨(empty ..).mpr rfl,one,rfl⟩

theorem path_instance :
    suppliedPath.replay (asks .path) (leaf 0) = some (evidence .path path) := by
  let inst := statementAt .path path
  have ready : suppliedPath.activate (asks .path) ⟨0,by decide⟩ [] = some inst := by
    refine (suppliedPath.activate_iff _ _).mpr ⟨rfl,by simp,rfl,?_⟩
    intro c h
    change c ∈ [Meaning.Condition.mk [] .path T T call.start call.finish] at h
    obtain rfl := List.mem_singleton.mp h
    change [direct].any (fun links => Paths.replay
      (Mode.step .presentation Phase.start.provider Phase.start.stage.definition)
      (T,call.start) links (T,call.finish)) = true
    exact List.any_eq_true.mpr ⟨direct,List.mem_cons_self,one_link⟩
  unfold leaf
  erw [Family.replay,dite_eq_left (show 0 < suppliedPath.rules.length by decide)]
  refine Option.bind_eq_some_iff.mpr ⟨_,ready,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,rfl,?_⟩
  apply congrArg some
  unfold evidence
  congr 1
  funext i
  exact Fin.elim0 i

end Example

namespace Paths.Example

def input := TypeExpr.base "Input"
def middle := TypeExpr.base "Middle"
def output := TypeExpr.base "Output"
def value (name : String) := Pattern.apply name []
def A := value "A"
def B := value "B"
def C := value "C"
def D := value "D"

def symbol (key sort : String) : GrammarRule where
  label := key
  category := sort
  params := []
  syntaxPattern := [.terminal key]

def beginRule : RewriteRule := ⟨"Begin",[],[],A,B,none⟩
def endRule : RewriteRule := ⟨"End",[],[],D,C,none⟩
def bridgeLaw : Equation := ⟨"Bridge",[],[],B,D,none⟩

def language := LanguageDef.Source.ofRows "Crossing" [.plain "Input",.plain "Middle",.plain "Output"]
  [symbol "A" "Input",symbol "B" "Middle",symbol "D" "Middle",symbol "C" "Output"]
  [bridgeLaw] [beginRule,endRule]

def endpoint (i : Nat) := Witness.rule i [] []

def law : Lines :=
  [(.premises (Inputs.schematic.start (ScopedEquationExecution.orientedRule bridgeLaw .forward)) [] [] [] [],.nil),
   (.conv B D,.edge [] B D (.raw 0 .forward [] [] []))]

def beginLines : Lines :=
  [(.conv A A,.refl),
   (.premises (Inputs.schematic.start beginRule) [] [] [] [],.nil),
   (.step A (endpoint 0) B,.rule []),
   (.conv B B,.refl),
   (.modulo A B,.modulo A (endpoint 0) B)]

def endLines : Lines :=
  [(.premises (Inputs.schematic.start endRule) [] [] [] [],.nil),
   (.step D (endpoint 1) C,.rule []),
   (.conv C C,.refl),
   (.modulo B C,.modulo D (endpoint 1) C)]

def first : Link Lines := ((input,A),beginLines,(middle,B))
def last (joinAt : TypeExpr) (evidence : Lines) : Link Lines :=
  ((joinAt,B),evidence ++ endLines,(output,C))
def full : Chain Lines := [first,last middle law]
def verify := Mode.step .modulo .empty language
def pathCheck (p : Chain Lines) := replay verify (input,A) p (output,C)

def inquiry : Steps where
  headers := [⟨"arrived",[],[],.ordinary⟩]
  rules := [⟨"Via",[],[.proving .path input output A C],⟨"arrived",[]⟩⟩]
  env := .empty
  language := language
  mode := .modulo
def familyFor (p : Chain Lines) := inquiry.supplied ([],[],[p])
def run (p : Chain Lines) := (familyFor p).check (.rule 0 [] [])

theorem accepted :
    pathCheck full = true ∧ run full = some ⟨"arrived",[]⟩ ∧
    equation .empty language (middle,B) law (middle,D) = true ∧
    Mode.step .declared .empty language (input,A) (endpoint 0,beginLines) (middle,B) = true := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem distinct_boundaries :
    Mode.step .presentation .empty language (middle,B) (endpoint 1) (output,C) = false ∧
    Mode.step .declared .empty language (middle,B) (endpoint 1,law ++ endLines) (output,C) = false ∧
    verify (middle,B) (law ++ endLines) (output,C) = true := by
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem disconnected :
    verify first.1 first.2.1 first.2.2 = true ∧
    verify (input,B) (law ++ endLines) (output,C) = true ∧
    pathCheck [first,last input law] = false ∧ run [first,last input law] = none := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem rejected :
    [pathCheck [],pathCheck [first],pathCheck [first,last middle []],
     pathCheck [first,last middle law.reverse],pathCheck full.reverse,
     pathCheck [first,last middle (law.take 1)]] =
    [false,false,false,false,false,false] := by kernel_reflexivity

theorem apart_control :
    apart 0 (input,.bvar 0) (input,.bvar 1) = false ∧
    apart 1 (input,.bvar 0) (input,.bvar 1) = true := by
  constructor <;> kernel_reflexivity

end Paths.Example
end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
