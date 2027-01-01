module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryLibrary
public import Mettapedia.GSLT.LanguageDef.NamedPresentation

/-!
# Named readers and supplied code

The executable result of a named read comes from its checked core. The
number of clauses survives both binding projection and query emission.
An application that already supplied templates can lower those same
templates in place. The two routes give identical vectors and both
orientations of identical laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

namespace Scoped

open ScopedPremiseCorrespondence
open ToTransform (Image Test Code)
open ReferenceStep (Frame Inputs)
open EquationFirings (Law Reading)
open PathsModulo (Library)
open ScopedEquationExecution (Orientation orientedRule)

/-- Recode an already prepared schematic template. Literal readers
have a different source contract and are excluded by the theorem. -/
def emitTest (k : Nat) : Test → Test
  | .fresh (.scoped x) (.scoped t) => .relation (key k x.name) (columns x t)
  | .each d xs x p => .each d xs x (emitTest k p)
  | .solve xs p => .solve xs (emitTest k p)
  | other => other

def emitCode (k : Nat) (c : Code) := {c with tests := c.tests.map (emitTest k)}

def emitSide (k : Nat) : Reading → Reading
  | .disabled => .disabled
  | .rule domain code => .rule domain (emitCode k code)
  | .scoped mode spec left tests right => .scoped mode spec left (tests.map (emitTest k)) right

def emitLaw (k : Nat) (law : Law) : Law := ⟨emitSide k law.forward,emitSide k law.reverse⟩

def issue {n : Nat} (k : Nat) (lib : Library n) : Library n :=
  ⟨⟨lib.image.rules.map (emitCode k), table k lib.image.query⟩,
    lib.laws.map (emitLaw k),lib.structural⟩

variable (k : Nat)

theorem port_exact (f : Frame) (p : Premise) (safe : avoids k p) :
    emitTest k (RequestInputs.port .schematic f p) = port k f (lower k p) := by
  induction p generalizing f with
  | freshness c =>
    simp only [lower,port,read_key,RequestInputs.port,Test.ofCall,Inputs.scope,← expression_correct,
      ScopedPatterns.nameOperand,emitTest]
    rfl
  | relationQuery label args =>
    have plain : read? k label = none := safe (label,args.length) List.mem_cons_self
    simp only [lower,port,plain,RequestInputs.port,Test.ofCall,Inputs.scope,emitTest]
  | forAll xs x p ih =>
    simp only [lower,port,nested k (p := p) safe,RequestInputs.port,emitTest,ih _ safe]
  | _ => rfl

theorem ports_exact (f : Frame) (ps : List Premise) (safe : ∀ p ∈ ps, avoids k p) :
    (RequestInputs.tests .schematic f ps).map (emitTest k) = ports k f (ps.map (lower k)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, RequestInputs.tests, ports, port_exact k _ p (safe _ List.mem_cons_self),
      ih _ (fun q h => safe q (List.mem_cons_of_mem _ h))]

theorem code_exact (r : RewriteRule) (safe : ∀ p ∈ r.premises, avoids k p) :
    emitCode k (RequestInputs.encode .schematic r) = compile k r := by
  simp only [emitCode,RequestInputs.encode,ports_exact k _ _ safe,compile,rule]

theorem orient_exact (e : Equation) (dir : Orientation) (safe : ∀ p ∈ e.premises, avoids k p) :
    emitSide k (EquationFirings.orient e dir .schematic) =
      side k e (e.premises.map (lower k)) dir := by
  simp only [side,assembleSide,EquationFirings.orient]
  by_cases raw : ReferenceStep.readsRaw e = true
  · simp only [ite_eq_left raw]
    simp only [ReferenceStep.EquationClosure.usable,ite_true,EquationFirings.ordinary,emitSide,emitCode,
      ScopedEquationExecution.orientedRule_premises,ports_exact k _ _ safe]
  · simp only [ite_eq_right raw]
    by_cases solve : ReferenceStep.EquationClosure.needsAssignment .schematic (orientedRule e dir) = true
    · simp only [solve,ite_true,RequestInputs.encode,emitSide,emitCode,
        ScopedEquationExecution.orientedRule_premises,ports_exact k _ _ safe]
    · simp only [ite_eq_right solve]
      cases spec : (orientedRule e dir).bindings with
      | none => rfl
      | some b =>
        by_cases ok : admittedFor (orientedRule e dir) b = true
        · simp only [ok,ite_true,EquationFirings.declared,emitSide,
            ScopedEquationExecution.orientedRule_premises,ports_exact k _ _ safe]
        · simp [ok,emitSide]

theorem issue_eq (env : Engine.RelationEnv) (l : LanguageDef.Source) :
    issue (width l) (ScopedContexts.compile env l) = program env l := by
  have rs : ((RequestInputs.translate .schematic env l).rules.map (emitCode (width l))) =
      (translate env l).rules := by
    apply Vector.ext
    intro i hi
    have safe : ∀ p ∈ l.rewrites[i].premises, avoids (width l) p := fun p hp =>
      separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,hp⟩))
    simp [RequestInputs.translate,translate,code_exact _ _ safe]
  have es : (l.equations.map (EquationFirings.declareWith .schematic)).map (emitLaw (width l)) =
      l.equations.map (fun e => equation (width l) e (e.premises.map (lower (width l)))) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    have safe : ∀ p ∈ e.premises, avoids (width l) p := fun p hp =>
      separated (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,he,hp⟩))
    simp only [Function.comp_def,EquationFirings.declareWith,emitLaw,orient_exact _ _ _ safe,equation]
  simp only [issue,ScopedContexts.compile,ConditionalClosure.compile,rs,es]
  rfl

#print axioms issue_eq

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

namespace Mettapedia.GSLT.LanguageDef.NamedPresentation

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.GSLT.Compilation.Correctness
open PathsModulo (Library)

private theorem same_index {m n : Nat} (a : Library m) (b : Library n) (size : m = n)
    (same : (⟨m,a⟩ : Σ n, Library n) = ⟨n,b⟩) : (size ▸ a : Library n) = b := by
  subst n
  cases same
  rfl

/-- Issue one executable library from the checked core, retaining the
source indexing for the parser and the formation reader. -/
def compile (p : NamedPresentation) (env : Engine.RelationEnv) : Library p.nameless.rewrites.length :=
  let size : p.toCore.rewrites.length = p.nameless.rewrites.length := List.length_map _
  size ▸ p.toCore.library env

theorem compile_eq (p : NamedPresentation) (env : Engine.RelationEnv) :
    p.compile env = ResidualQueries.Scoped.program env p.nameless := by
  have obs := p.toCore.library_exact env (fun {n} lib => (⟨n,lib⟩ : Σ n, Library n))
  rw [nameless_exact] at obs
  exact same_index _ _ (List.length_map _) obs

#print axioms compile_eq

end Mettapedia.GSLT.LanguageDef.NamedPresentation
