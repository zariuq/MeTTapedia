module

public import Mettapedia.GSLT.Compilation.Correctness.FiringInterpretation
public import Mettapedia.GSLT.Compilation.Correctness.ScopedReplyMatching

/-!
# Scoped rule syntax and its interpretation

A clause has one occurrence in the program. Its local variables stand
for a choice of input match, a stack and a history. A term applies the
input or output of a named instruction to local variables. Substitution
acts on the variables. Neither the syntax of a rewrite instruction nor
its execution needs a source rule.

The operational observation reads the produced atom at the very
solution that matched the consumed atom. This keeps the resulting
continuation, local evidence and choice of match together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SyntacticCalls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open CallFirings (Space Family Reindex point extend families Site)

abbrev Config := CallFirings.Configuration Question Response Position
abbrev History := CallFirings.Log Question Response Position
abbrev Stack := CallFirings.Stack Question Response
abbrev Return := CallReturn.Frame Question Response Empty

/-- Only the rewrite instruction varies from rule to rule. -/
inductive Instruction where
  | rewrite (index : Nat) (code : ToTransform.Code)
  | query (provider : Provider)
  | inspect
  | push
  | yield
  | pop

/-- Rule-local choices are positions in the list of answers. -/
abbrev Choice {Key : Type} (menu : Key → List (Position × Response)) :=
  (k : Key) × Fin (menu k).length

def Inputs : Instruction → Type
  | .rewrite _ code => Input code × Stack × History
  | .query p => Choice (relationResults p) × Stack × History
  | .inspect => Choice localResults × Stack × History
  | .push => Question × Return × Stack × History
  | .yield => Response × Stack × History
  | .pop => Response × Return × Stack × History

def locals (op : Instruction) : Space := ⟨Option (Inputs op), ⟨none⟩⟩

def take : (op : Instruction) → Inputs op → Config
  | .rewrite _ _, (arg,k,h) => (⟨.call (.inl (.step arg.1)), k⟩, h)
  | .query _, (⟨(name,current,args),_⟩,k,h) =>
    (⟨.call (.inl (.relation name current args)), k⟩, h)
  | .inspect, (arg,k,h) => (⟨.call (.inr arg.1), k⟩, h)
  | .push, (q,f,k,h) => (⟨.run (.invoke q f), k⟩, h)
  | .yield, (v,k,h) => (⟨.run (.yield v), k⟩, h)
  | .pop, (v,f,k,h) => (⟨.returned v, f :: k⟩, h)

def publish (result : Position × Response) (k : Stack) (h : History) : Config :=
  (⟨.run (.yield result.2), k⟩, .enter result.1 :: h)

def make : (op : Instruction) → Inputs op → Config
  | .rewrite i code, (arg,k,h) =>
    let bs := bindingsAt (code := code) arg
    (⟨.run (code.start i bs), k⟩, .enter (.inl (.rewrite i arg.2.val)) :: h)
  | .query provider, (arg,k,h) => publish ((relationResults provider arg.1).get arg.2) k h
  | .inspect, (arg,k,h) => publish ((localResults arg.1).get arg.2) k h
  | .push, (q,f,k,h) => (⟨.call q, f :: k⟩, .push q :: h)
  | .yield, (v,k,h) => (⟨.returned v, k⟩, .yield v :: h)
  | .pop, (v,f,k,h) => (⟨.run (f v), k⟩, .pop v :: h)

/-- A term in a context. The same instruction can be applied in any
context giving values to its locals. -/
inductive Term (a : Space) where
  | literal (x : Config)
  | input (op : Instruction) (args : Reindex (locals op) a)
  | output (op : Instruction) (args : Reindex (locals op) a)

variable {a b : Space}

def substitute (σ : Reindex a b) : Term a → Term b
  | .literal x => .literal x
  | .input op args => .input op (args ∘ σ)
  | .output op args => .output op (args ∘ σ)

def interpret : Term a → Family Config a
  | .literal x => fun _ => some x
  | .input op args => fun u => (args u).map (take op)
  | .output op args => fun u => (args u).map (make op)

theorem natural (σ : Reindex a b) (t : Term a) :
    interpret (substitute σ t) = interpret t ∘ σ := by cases t <;> rfl

/-- Equality is agreement at all assignments, including the absence of
a match. The instruction itself is retained by substitution. -/
def frames : Interface.Frames Term Reindex where
  E p q := ∀ u, interpret p u = interpret q u
  equivalence _ := ⟨fun _ _ => rfl, fun h u => (h u).symm, fun h k u => (h u).trans (k u)⟩
  act := substitute
  id _ := id
  comp g f := f ∘ g
  act_id t := by cases t <;> rfl
  act_comp _ _ t := by cases t <;> rfl
  preserves σ := by
    intro p q eq u
    rw [natural, natural]
    exact eq (σ u)

def semantics : Interpretation frames (families Config) where
  term := interpret
  natural := natural
  faithful _ _ := ⟨congrFun, funext⟩

def rule (op : Instruction) : Rule Term where
  locals := locals op
  body := ⟨[.input op id], [], [], [], [.output op id]⟩
  collect := []

variable {size : Nat}

def instruction (image : Image size) : Site (Index size) → Instruction
  | .enter (.rule i) => .rewrite i.val (image.rules.get i)
  | .enter .relation => .query image.query
  | .enter .inspection => .inspect
  | .push => .push
  | .yield => .yield
  | .pop => .pop

def program (image : Image size) : Program.{1,0,0} Term :=
  ⟨Site (Index size), fun site => rule (instruction image site)⟩

def state (x : Config) : State Term Bool := ⟨point, [], {false}, fun _ => .literal x⟩

theorem state_image (x : Config) : semantics.state (state x) = CallFirings.state x := rfl

theorem rewrite_image (i : Nat) (code : ToTransform.Code) :
    semantics.rule (rule (.rewrite i code)) =
      (CallFirings.machine (fun _ : Unit => lower i code) (.enter ())).rule := by
  let op := Instruction.rewrite i code
  let target := CallFirings.machine (fun _ : Unit => lower i code) (.enter ())
  have writes : make op = target.make := by
    funext a
    obtain ⟨arg, k, h⟩ := a
    change ((⟨.run (code.start i (bindingsAt (code := code) arg)), k⟩, .enter (.inl (.rewrite i arg.2.val)) :: h) : Config) =
      ((⟨.run ((lower i code).body arg), k⟩, .enter (.inl (.rewrite i arg.2.val)) :: h) : Config)
    rw [lower_body]
  exact congrArg (fun output : Inputs op → Config =>
    (Rule.mk (locals op) ⟨[Option.map (take op)], [], [], [], [Option.map output]⟩ [] : Rule (Family Config))) writes

theorem rule_image (image : Image size) (site : Site (Index size)) :
    semantics.rule ((program image).rule site) =
      (CallFirings.machine (instructions image) site).rule := by
  cases site with
  | enter ix =>
    cases ix with
    | rule i => exact rewrite_image i.val (image.rules.get i)
    | relation => rfl
    | inspection => rfl
  | push | yield | pop => rfl

theorem program_image (image : Image size) :
    semantics.program (program image) = CallFirings.program (CallFirings.machine (instructions image)) :=
  congrArg (Program.mk (Site (Index size))) (funext (rule_image image))

#print axioms program_image

/-- Keep the same choice of constraint solution for the observation.
The atom made by a rule cannot be read with a second match. -/
def At (P : Program.{1,0,0} Term) (x : Config) (i : P.Site) (y : Config) : Prop :=
  ∃ (f : Firing Bool extend P (state x).frame) (σ : Reindex (extend.target f.ext) point) (made : Bool),
    f.site = i ∧ (step frames Bool extend P).Admits (s := state x) f ∧
    frames.Models σ (f.information frames (state x)) ∧ made ∈ f.selection.made ∧
    interpret ((f.result frames (state x)).label made) (σ ()) = some y

theorem label {P : Program.{1,0,0} Term} (x : Config) (f : Firing Bool extend P (state x).frame)
    (o : Bool) :
    ((semantics.firing f).result (families Config) (CallFirings.state x)).label o =
      interpret ((f.result frames (state x)).label o) := by
  change ((semantics.firing f).result (families Config) (semantics.state (state x))).label o = _
  unfold Firing.result
  rw [semantics.opened]
  exact semantics.labels (state x) f _ (f.opened frames).produce o

theorem at_iff (P : Program.{1,0,0} Term) (x : Config) (i : P.Site) (y : Config) :
    At P x i y ↔ CallFirings.AtSite (semantics.program P) x i y := by
  constructor
  · rintro ⟨f, σ, made, site, enabled, solves, present, out⟩
    refine ⟨semantics.firing f, σ, made, site, (semantics.admits_iff _ _).mpr enabled,
      (semantics.solved _ _ _).mpr solves, present, ?_⟩
    exact (congrFun (label x f made) (σ ())).trans out
  · rintro ⟨g, σ, made, site, enabled, solves, present, out⟩
    obtain ⟨f, rfl⟩ := semantics.lift_firing (a := (state x).frame) g
    exact ⟨f, σ, made, site, (semantics.admits_iff (state x) f).mp enabled,
      (semantics.solved (state x) f σ).mp solves, present,
      (congrFun (label x f made) (σ ())).symm.trans out⟩

def Move (P : Program.{1,0,0} Term) (x y : Config) := ∃ i, At P x i y

theorem moves (P : Program.{1,0,0} Term) :
    Move P = CallFirings.Move (semantics.program P) :=
  funext fun x => funext fun y => propext (exists_congr fun i => at_iff P x i y)

def Returns (P : Program.{1,0,0} Term) (q : Question) (v : Response) : Prop :=
  ∃ log, Relation.ReflTransGen (Move P) (⟨.call q, []⟩, []) (⟨.returned v, []⟩, log)

theorem returns_iff (image : Image size) (q : Question) (v : Response) :
    Returns (program image) q v ↔ CallFirings.Returns
      (CallFirings.program (CallFirings.machine (instructions image))) q v := by
  rw [Returns, moves, program_image]
  rfl

variable (env : Engine.RelationEnv) (lang : LanguageDef)

def compile := program (translate env lang)

theorem returns_iff_valid (subject target : Pattern) (proof : Witness) :
    Returns (compile env lang) (.inl (.step subject)) (answer (proof, target)) ↔
      StepValid env lang subject proof target := by
  rw [compile, returns_iff]
  exact ToTransform.returns_iff_valid env lang subject target proof

theorem returns_iff_step (subject target : Pattern) :
    (∃ proof, Returns (compile env lang) (.inl (.step subject)) (answer (proof, target))) ↔
      ReferenceStep.Step env lang subject target :=
  exists_congr fun proof => returns_iff_valid env lang subject target proof

#print axioms at_iff
#print axioms returns_iff_valid
#print axioms returns_iff_step

/-- The executable reading needs no depth guess to check a particular
witness. Each selected answer occurs by the depth of its own proof. -/
theorem returns_iff_enumerated (s t : Pattern) (w : Witness) :
    Returns (compile env lang) (.inl (.step s)) (answer (w,t)) ↔
      answer (w,t) ∈ enumerate (translate env lang) w.depth (.inl (.step s)) := by
  rw [returns_iff_valid, enumerate_exact]
  simp only [List.mem_map, answer, Sum.inl.injEq, Reply.reduced.injEq, exists_eq_right]
  exact ⟨fun valid => mem_stepsAt_of_stepValid env lang valid le_rfl, stepValid_of_mem_stepsAt env lang⟩

theorem returns_iff_checked (s t : Pattern) (w : Witness) :
    Returns (compile env lang) (.inl (.step s)) (answer (w,t)) ↔
      checkStep env lang s w = some t :=
  (returns_iff_valid env lang s t w).trans (checkStep_eq_some_iff env lang w).symm

section Typed
open CoreRewrites
open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.LanguageDef.BindingSyntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open ScopedStepInference (claim)

theorem returns_iff_typed (ok : acceptsBindings lang = true)
    {Γ : List TypeExpr} {ty : TypeExpr}
    {s : Mettapedia.OSLF.Binding.Term (signatureOf (withBindings lang)) Γ ty}
    (canonical : CanonicalObject s) (p : Pattern) :
    (∃ proof, Returns (compile env lang) (.inl (.step (erase s))) (answer (proof, p))) ↔
    (∃ t : Mettapedia.OSLF.Binding.Term (signatureOf (withBindings lang)) Γ ty,
      ((presentation (withBindings lang)).firings (CoreRewrites.label (withBindings lang))).calls.leastModel
        (claim (F := objectFrame (signatureOf (withBindings lang)))
          (includeTerm (noMetas (signatureOf (withBindings lang))) s)
          (includeTerm (noMetas (signatureOf (withBindings lang))) t)) () ∧ erase t = p) :=
  (returns_iff_step env lang (erase s) p).trans
    (transform_adequate_of_inferred_bindings env ok canonical p).symm

end Typed

open Mettapedia.OSLF.Framework.DerivedModalities

/-- Edges remember completed proof witnesses. Quantification over the
targets distinguishes a possible outcome from an invariant. -/
structure Edge (P : Program.{1,0,0} Term) where
  source : Pattern
  target : Pattern
  proof : Witness
  returned : Returns P (.inl (.step source)) (answer (proof, target))

def span (P : Program.{1,0,0} Term) : ReductionSpan Pattern where
  Edge := Edge P
  source e := e.source
  target e := e.target

theorem diamond (s : Pattern) (φ : Pattern → Prop) :
    derivedDiamond (span (compile env lang)) φ s ↔
      ∃ t, Step env lang s t ∧ φ t := by
  constructor
  · rintro ⟨e, rfl, holds⟩
    exact ⟨e.target, (returns_iff_step env lang _ _).mp ⟨e.proof,e.returned⟩, holds⟩
  · rintro ⟨t, valid, holds⟩
    obtain ⟨w, returned⟩ := (returns_iff_step env lang s t).mpr valid
    exact ⟨⟨s,t,w,returned⟩, rfl, holds⟩

theorem forward_box (s : Pattern) (φ : Pattern → Prop) :
    derivedForwardBox (span (compile env lang)) φ s ↔
      ∀ t, Step env lang s t → φ t := by
  constructor
  · intro all t valid
    obtain ⟨w, returned⟩ := (returns_iff_step env lang s t).mpr valid
    exact all ⟨s,t,w,returned⟩ rfl
  · intro all e source
    subst s
    exact all e.target ((returns_iff_step env lang _ _).mp ⟨e.proof,e.returned⟩)

#print axioms returns_iff_enumerated
#print axioms returns_iff_checked
#print axioms returns_iff_typed
#print axioms diamond
#print axioms forward_box

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom selection)

def observation (a b : String) : List Pattern :=
  let image := translate Engine.RelationEnv.empty (selection (atom a) (atom b))
  (enumerate image 2 (.inl (.step (atom "Eligible")))).filterMap fun
    | .inl (.reduced (_, target)) => some target
    | _ => none

/-- Only the later choice passes, two equal choices both pass, and
without B there is no way to satisfy the second premise. -/
theorem later_choice :
    observation "A" "B" = [atom "B"] ∧
    observation "B" "B" = [atom "B", atom "B"] ∧
    observation "A" "A" = [] := by
  decide +kernel

end Examples

#print axioms Examples.later_choice

end Mettapedia.GSLT.Compilation.Correctness.SyntacticCalls
