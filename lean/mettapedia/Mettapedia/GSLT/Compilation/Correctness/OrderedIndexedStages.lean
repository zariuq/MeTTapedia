module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedReplay
public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedScopes
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementStages
import all Init.Data.List.SplitOn.Basic
import all Init.Data.Nat.ToString
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Meta.Defs
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# The two installed dependent theories

Load the same two source trees twice. In each selection the movement
compiler synthesizes endpoint types. Each header also records its position after the imported object block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

def pick (image : Bool) := if image then "Shifted" else "Converted"

open LanguageDef.ModuleSource
open IndCompiler.Contextual
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open MovementTelescopes (Selection)

def z := Pattern.apply "Zero" []
def s (x : Pattern) := Pattern.apply "Succ" [x]
def t (x : Pattern) := Pattern.apply "Tag" [x]

def guardAt (image : Bool) : Judgments.Call :=
  if image then ⟨"view",[s z,t (s z)]⟩
  else ⟨"mark",[z,.lambda (some "i") (t z)]⟩

def header (image : Bool) : JudgmentTelescopes.Header :=
  { (if image then target else Rows.functionHeader false) with afterObjects := some 1 }

def selection (image : Bool) (equation : Bool := true) (step : Bool := false) : Selection where
  target := [pick image]
  parts := [Rows.objects,.judgments [header image]]
  sites :=
    [⟨⟨[],0,pick image,0,0,0⟩,.movement ⟨"Down",[],[],equation,s z,z,[]⟩,1⟩,
     ⟨⟨[],0,pick image,1,0,0⟩,.movement ⟨"Ask",[],[.call (guardAt image)],step,z,s z,[]⟩,1⟩]
  distinct := by simp

set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem decoded (image : Bool) :
    MovementTelescopes.select trees.library trees.main (some (pick image)) =
      .ok (selection image) := by
  have eq : "EqNamedCore".startsWith "Eq" = true := by
    rw [String.startsWith_string_iff]
    decide +kernel
  have rw : "RwNamedCoreIf".startsWith "Eq" = false := by
    rw [String.startsWith_string_eq_false_iff]
    decide +kernel
  have shape : MovementTelescopes.select trees.library trees.main (some (pick image)) =
      .ok (selection image ("EqNamedCore".startsWith "Eq") ("RwNamedCoreIf".startsWith "Eq")) := by
    cases image <;> kernel_reflexivity
  rw [eq,rw] at shape
  exact shape

theorem kinds (image : Bool) : collections (selection image) = [] := by
  cases image <;> kernel_reflexivity

def movementAsk (image : Bool) : Movements.Movement :=
  ⟨"Ask",[],[.call (guardAt image)],false,z,s z⟩

/-- Constructor names resolve to themselves in this small grammar. -/
theorem settled (image : Bool) :
    Ordinary.lexical (Ordinary.grammar (selection image) 1) (movementAsk image) = movementAsk image := by
  have call : Movements.resolvePremise (S := Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr)
      [] [] (.call (guardAt image)) = .call (guardAt image) := by
    rw [Movements.resolvePremise]
    cases image <;> kernel_reflexivity
  have names : ((Ordinary.grammar (selection image) 1).terms.filter (fun f => f.params.isEmpty)).map
      Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule.label = [] := by
    cases image <;> kernel_reflexivity
  have closed : ((movementAsk image).premises.isEmpty ||
      !Captures.implicit (Lexical.term [] [] z) (Lexical.term [] [] (s z))
        (movementAsk image).premises) = true := by
    cases image <;> kernel_reflexivity
  simp only [movementAsk] at closed
  simp only [Ordinary.lexical,Movements.resolve,names,movementAsk,List.map_nil,List.map_cons,
    call,closed,ite_true,Movements.change,Movements.move]
  cases image <;> rfl

/-- The relation query is the only premise, so no name in it is literal. -/
theorem unregistered (image : Bool) :
    (selection image).sites.flatMap (Ordinary.registrations (selection image)) = [] := by
  have first : Ordinary.registrations (selection image)
      ⟨⟨[],0,pick image,0,0,0⟩,.movement ⟨"Down",[],[],true,s z,z,[]⟩,1⟩ = [] := by
    cases image <;> kernel_reflexivity
  have written : Ordinary.ordinary
      ⟨⟨[],0,pick image,1,0,0⟩,.movement ⟨"Ask",[],[.call (guardAt image)],false,z,s z,[]⟩,1⟩ =
        some (movementAsk image) := by
    cases image <;> kernel_reflexivity
  have literal (bound : List String) :
      (movementAsk image).premises.flatMap (Ordinary.literalNames bound) = [] := by
    simp [movementAsk,Ordinary.literalNames,LocalReplies.fold]
  change Ordinary.registrations _ _ ++ (Ordinary.registrations _ _ ++ []) = []
  rw [first]
  simp only [Ordinary.registrations,written,settled,literal]
  rfl

def sourceSig : Signature :=
  [⟨header false,2,.snoc (.snoc .nil nat) (.pi nat (value (.var 1)))⟩]

def sig (image : Bool) := if image then Rows.pair (header true) else sourceSig

def displayed : (image : Bool) → Call (sig image) 0
  | false => ⟨⟨0,by decide⟩,(outer zero (tag zero)).values⟩
  | true => row (header true) (succ zero)

def rawGuard (image : Bool) := readCall (n := 0) entry (sig image) (fun _ => none) (guardAt image)

theorem present (image : Bool) : (rawGuard image).isSome := by
  cases image <;> kernel_reflexivity

def guardCall (image : Bool) := (rawGuard image).get (present image)

theorem exact_guard (image : Bool) : guardCall image = displayed image := by
  cases image <;> (apply congrArg (Call.mk _);funext i;change Fin 2 at i;fin_cases i <;> rfl)

def schemes (image : Bool) : List (Scheme (sig image)) :=
  [⟨0,.nil,together [],.equation nat (succ zero) zero⟩,
   ⟨0,.nil,together [one (.judgment (guardCall image)),together []],
    .step ⟨nat,zero⟩ ⟨nat,succ zero⟩⟩]

def theory (image : Bool) : Motion.Theory where
  source := selection image
  entry := entry
  judgments := sig image
  sites := schemes image
  advice := Motion.infer
  objects := by rw [kinds];cases image <;> kernel_reflexivity
  headers := by cases image <;> kernel_reflexivity
  installed := by cases image <;> kernel_reflexivity

/-- The selected blocks are indexed declarations with explicit
judgments. None of the auxiliary readings adds an occurrence. -/
theorem resolved (image : Bool) :
    resolveSelection trees.library trees.main (some (pick image)) (selection image) infer =
      .ok (selection image) := by
  have ap : Blocks.prepare (selection image) = .ok (selection image) := by
    cases image <;> kernel_reflexivity
  have guarded : Ordinary.protect (selection image) = .ok (selection image) := by
    cases image <;> kernel_reflexivity
  have choices : Ordinary.enumerate (selection image) = .ok (selection image) := by
    cases image <;> kernel_reflexivity
  have noTerms : (Ordinary.grammar (selection image) (selection image).parts.length).terms = [] := by
    cases image <;> kernel_reflexivity
  have positive : withDenials (selection image) = .ok (selection image) := by
    cases image <;> kernel_reflexivity
  have unchanged : Links.resolve (selection image) infer = .ok (selection image) := by
    simp only [Links.resolve,Ordinary.resolve,kinds,choices,positive,unregistered,noTerms,
      bind,Except.bind,pure,Except.pure]
    cases image <;> kernel_reflexivity
  have noProfile : ProfileMessages.expand (selection image) = none := by
    cases image <;> kernel_reflexivity
  have linked : Links.ordinary trees.library trees.main (some (pick image)) (selection image) infer =
      .ok (selection image) := by
    simp only [Links.ordinary,ap,guarded,kinds,unchanged,bind,Except.bind]
    cases image <;> kernel_reflexivity
  have inherited : DependentFormation.Inherited.check trees.library trees.main
      (some (pick image)) = .ok () := by
    cases image <;> kernel_reflexivity
  have sorts : supplyResults (selection image) = selection image := by
    cases image <;> kernel_reflexivity
  simp only [resolveSelection,resolveRaw,inherited,kinds,noProfile,sorts,linked,bind,Except.bind]
  cases image <;> rfl

theorem read (image : Bool) :
    Motion.load (some (pick image)) Motion.infer trees = some (theory image) :=
  (load_iff ..).mpr ⟨by
    rw [Motion.selectSites_before (decoded image),resolved]
    rfl, Advice.exactly _⟩

theorem formed (image : Bool) : (theory image).Formed := by
  apply (Motion.Theory.declared _).mp
  change Valid entry _
  apply good
  cases image <;> kernel_reflexivity

def stage (image : Bool) : Consequences.Stage where
  parser := Notation.reader
  input := files
  selection := some (pick image)
  theory := theory image
  original := ⟨trees,(ModuleGrammar.Reader.fileTrees_iff ..).mp ⟨parse,parsed⟩,
    (load_iff ..).mp (read image)⟩
  formed := formed image

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
