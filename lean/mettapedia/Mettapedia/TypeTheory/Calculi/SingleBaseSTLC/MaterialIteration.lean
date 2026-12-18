module

public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.FiniteIterationRealization
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.HOLComparison
public import Mettapedia.Logic.HOL.Embedding.ZFSetSimpleTypeInterpretation
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Actual function graphs for typed iteration

Use the existing embedding into HOL syntax and the HOL interpreter
on material function graphs. The comparison with direct evaluation
is by induction on the original typed term. No encoding of arbitrary
functions by programs is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.MaterialIteration

open Mettapedia.Logic
open HOL.Embedding ZFSetDependentProducts
open IntrinsicSTT

noncomputable section

universe u

variable {Γ : List Ty} {A B : Ty} (D : ZFSet.{u+1})

abbrev Bases (ground : ZFSet.{u+1}) : Unit → ZFSet.{u+1} := fun _ => ground

abbrev code (D : ZFSet.{u+1}) (A : Ty) : ZFSet.{u+1} :=
  ZFSetHOLTypeInterpretation.simpleTypeCode (Bases D) (HOLComparison.type () A)

abbrev Member (D : ZFSet.{u+1}) (A : Ty) := Elements (code D A)

abbrev Assignment (D : ZFSet.{u+1}) (Γ : List Ty) :=
  ZFSetSimpleTypeInterpretation.Valuation (Bases D) (HOLComparison.context () Γ)

def read : (A : Ty) → Member D A ≃ A.denote (Elements D)
  | .atom => Equiv.refl _
  | .arr A B => (piEquiv (code D A) (fun _ => code D B)).trans
      (ZFSetHOLTypeInterpretation.functionEquiv (read A) (read B))

def decodeEnv (ρ : Assignment D Γ) : Environment (Elements D) Γ :=
  ⟨fun {A} i => read D A (ρ (HOLComparison.toVar () i))⟩

def emit (t : Term Γ A) (ρ : Assignment D Γ) : Member D A :=
  ZFSetSimpleTypeInterpretation.interpret (Const := fun _ => Empty)
    (Bases D) (fun c => nomatch c) (HOLComparison.term () t) ρ

theorem read_app (f : Member D (.arr A B)) (a : Member D A) :
    read D B (graphValue (a := code D A) (b := fun _ => code D B) f a) =
      read D (.arr A B) f (read D A a) := by
  change _ = read D B (graphValue (a := code D A) (b := fun _ => code D B) f
    ((read D A).symm (read D A a)))
  rw [Equiv.symm_apply_apply]

theorem read_lam (body : Member D A → Member D B) :
    read D (.arr A B) (encodeFunction (a := code D A) (b := fun _ => code D B) body) =
      fun x => read D B (body ((read D A).symm x)) := by
  funext x
  change read D B (graphValue (encodeFunction (a := code D A) (b := fun _ => code D B) body)
    ((read D A).symm x)) = _
  rw [congrFun (decode_encode_function (a := code D A) (b := fun _ => code D B) body) _]

def extend (ρ : Assignment D Γ) (y : Member D A) : Assignment D (A :: Γ) :=
  ZFSetSimpleTypeInterpretation.extend (Bases D) ρ y

theorem read_extend (ρ : Assignment D Γ) (y : Member D A) :
    decodeEnv D (extend D ρ y) = Environment.extend (read D A y) (decodeEnv D ρ) := by
  apply Environment.ext
  intro type i
  cases i <;> rfl

theorem agree (t : Term Γ A) (ρ : Assignment D Γ) :
    read D A (emit D t ρ) = t.denote (decodeEnv D ρ) := by
  induction t with
  | var i => rfl
  | @app Γ A B f x ihf ihx =>
    change read D B (graphValue (a := code D A) (b := fun _ => code D B)
      (emit D f ρ) (emit D x ρ)) = f.denote _ (x.denote _)
    rw [read_app,ihf,ihx]
  | @lam A Γ B t ih =>
    change read D (.arr A B) (encodeFunction (a := code D A) (b := fun _ => code D B)
      (fun y => emit D t (extend D ρ y))) = _
    rw [read_lam]
    funext x
    rw [ih,read_extend,Equiv.apply_symm_apply]
    rfl

open ProofByReflection (numeralType emptyEnvironment)

def vacant : Assignment D [] := fun i => nomatch i

def evaluator (p : Iteration.Program) : Member D numeralType :=
  emit D p (vacant D)

def ends (D : ZFSet.{u+1}) : ZFSet.{u+1} := piSet D (fun _ => D)

theorem graph_member (p : Iteration.Program) :
    (evaluator D p).val ∈ ends (ends D) := (evaluator D p).property

theorem read_evaluator (p : Iteration.Program) :
    read D numeralType (evaluator D p) =
      fun f x => f^[Iteration.length p] x := by
  have empty : decodeEnv D (vacant D) = emptyEnvironment (Elements D) :=
    Environment.ext (fun _ i => nomatch i)
  rw [evaluator,agree,empty]
  funext f x
  exact Iteration.fundamental p _ f x

def apply (p : Iteration.Program) (f : Elements (ends D)) (x : Elements D) :=
  graphValue (a := D) (b := fun _ => D)
    (graphValue (a := ends D) (b := fun _ => ends D) (evaluator D p) f) x

theorem application (p : Iteration.Program) (f : Elements (ends D)) (x : Elements D) :
    apply D p f x =
      (graphValue (a := D) (b := fun _ => D) f)^[Iteration.length p] x := by
  have eq := congrFun (congrFun (read_evaluator D p) (read D (.arr .atom .atom) f)) x
  exact (congrFun (read_app D (A := .arr .atom .atom) (B := .arr .atom .atom)
    (evaluator D p) f) x).trans eq

def asGraph (f : Elements D → Elements D) : Elements (ends D) :=
  encodeFunction (a := D) (b := fun _ => D) f

theorem graph_as (f : Elements D → Elements D) (x : Elements D) :
    graphValue (a := D) (b := fun _ => D) (asGraph D f) x = f x :=
  congrFun (decode_encode_function (a := D) (b := fun _ => D) f) x

theorem encoded_application (p : Iteration.Program) (f : Elements D → Elements D)
    (x : Elements D) :
    apply D p (asGraph D f) x = f^[Iteration.length p] x := by
  rw [application]
  have dec : graphValue (a := D) (b := fun _ => D) (asGraph D f) = f :=
    funext (graph_as D f)
  rw [dec]

/-- Every input endomorphism is sent to the same constant endomorphism. -/
def reset (x : Elements D) : Elements (ends (ends D)) :=
  asGraph (ends D) (fun _ => asGraph D (fun _ => x))

theorem not_definable (x y : Elements D) (ne : x ≠ y) :
    ¬ ∃ p : Iteration.Program, (evaluator D p).val = (reset D x).val := by
  rintro ⟨p,h⟩
  have yes := encoded_application D p id y
  have eq : (evaluator D p : Elements (ends (ends D))) = reset D x := Subtype.ext h
  change graphValue (a := D) (b := fun _ => D)
    (graphValue (a := ends D) (b := fun _ => ends D)
      (evaluator D p : Elements (ends (ends D))) (asGraph D id)) y = _ at yes
  rw [eq, reset, graph_as, graph_as] at yes
  exact ne (by simpa using yes)

theorem admitted_not_programmed :
    ∃ a : Elements (ends (ends ZFSetHOLTypeInterpretation.truthCode.{u+1})),
      ¬ ∃ p : Iteration.Program,
        (evaluator ZFSetHOLTypeInterpretation.truthCode p).val = a.val := by
  open ZFSetHOLTypeInterpretation in
    exact ⟨_,not_definable _ falseValue trueValue
      (fun h => falseSet_ne_trueSet (congrArg Subtype.val h))⟩

def naturals : ZFSet.{u+1} :=
  ZFSet.range (fun n : ℕ => Ordinal.toZFSet (n : Ordinal.{u+1}))

def natural (n : ℕ) : Elements naturals.{u} :=
  ⟨Ordinal.toZFSet (n : Ordinal.{u+1}),ZFSet.mem_range.mpr ⟨n,rfl⟩⟩

def numbers : ℕ ≃ Elements naturals.{u} :=
  Equiv.ofBijective natural
    ⟨fun _ _ h => Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨n,h⟩ := ZFSet.mem_range.mp x.property
        exact ⟨n, Subtype.ext h⟩⟩

abbrev Maps (A B : ZFSet.{u+1}) := Elements (piSet A (fun _ => B))

abbrev Family := ∀ A : ZFSet.{u+1}, Elements (ends (ends A))

def act {A B : ZFSet.{u+1}} (g : Maps A B) : Elements A → Elements B :=
  graphValue (a := A) (b := fun _ => B) g

def draw {A B : ZFSet.{u+1}} (f : Elements A → Elements B) : Maps A B :=
  encodeFunction (a := A) (b := fun _ => B) f

theorem act_draw {A B : ZFSet.{u+1}} (f : Elements A → Elements B) :
    act (draw f) = f := decode_encode_function (a := A) (b := fun _ => B) f

theorem act_injective {A B : ZFSet.{u+1}} :
    Function.Injective (@act A B) := (piEquiv A (fun _ => B)).injective

def Transportable (f : Family.{u}) : Prop :=
  ∀ (A B : ZFSet.{u+1}) (a : Maps A A) (b : Maps B B) (h : Maps A B),
    Function.Semiconj (act h) (act a) (act b) →
      Function.Semiconj (act h)
        (act (act (A := ends A) (B := ends A) (f A) a))
        (act (act (A := ends B) (B := ends B) (f B) b))

def program (p : Iteration.Program) : Family.{u} := fun A => evaluator A p

theorem act_program (p : Iteration.Program) (a : Maps D D) :
    act (act (A := ends D) (B := ends D) (program p D) a) =
      (act a)^[Iteration.length p] := funext (application D p a)

theorem transports (p : Iteration.Program) : Transportable.{u} (program p) := by
  intro A B a b h law
  rw [act_program, act_program]
  exact law.iterate_right _

def successor : Maps naturals.{u} naturals.{u} :=
  draw (fun x => numbers (numbers.symm x + 1))

def index (f : Family.{u}) : ℕ :=
  numbers.symm
    (act (act (A := ends naturals) (B := ends naturals) (f naturals) successor) (numbers 0))

theorem realize (f : Family.{u}) (law : Transportable f) (b : Maps D D) (x : Elements D) :
    act (act (A := ends D) (B := ends D) (f D) b) x = (act b)^[index f] x := by
  let h : Maps naturals.{u} D := draw (fun i => (act b)^[numbers.symm i] x)
  have link : Function.Semiconj (act h) (act successor) (act b) := by
    intro i
    simp only [h, successor, act_draw, Equiv.symm_apply_apply, Function.iterate_succ_apply']
  have transfer := law naturals D successor b h link (numbers 0)
  simp only [h, act_draw, Equiv.symm_apply_apply, Function.iterate_zero_apply] at transfer
  exact transfer.symm

theorem transportable_iff (f : Family.{u}) :
    Transportable f ↔ ∃ p : Iteration.Program, program p = f := by
  constructor
  · intro law
    refine ⟨ProofByReflection.numeral (index f),?_⟩
    funext A
    apply act_injective (A := ends A) (B := ends A)
    funext b
    apply act_injective (A := A) (B := A)
    have eq := act_program A (ProofByReflection.numeral (index f)) b
    rw [Iteration.length_numeral] at eq
    exact eq.trans (funext (realize A f law b)).symm
  · rintro ⟨p,rfl⟩
    exact transports _

open Mettapedia.Computability.FiniteIteration

def label (p : Probe) (x : p.State) : ZFSet.{u+1} :=
  (natural (Finite.equivFin p.State x).val).val

def domain (p : Probe) : ZFSet.{u+1} := ZFSet.range (label p)

def representation (p : Probe) : p.State ≃ Elements (domain.{u} p) :=
  Equiv.ofBijective
    (fun x => ⟨label p x,ZFSet.mem_range.mpr ⟨x,rfl⟩⟩)
    ⟨fun x y h => (Finite.equivFin p.State).injective
      (Fin.ext (Nat.cast_injective (R := Ordinal.{u+1})
        (Ordinal.toZFSet_injective (show label p x = label p y from congrArg (fun z : Elements (domain.{u} p) => z.val) h)))),
      fun x => by
        obtain ⟨s,h⟩ := ZFSet.mem_range.mp x.property
        exact ⟨s,Subtype.ext h⟩⟩

def stepGraph (p : Probe) : Maps (domain.{u} p) (domain p) :=
  draw (fun x => representation p (p.tick ((representation p).symm x)))

def observe (F : Family.{u}) : Response := fun p =>
  (representation p).symm (act (act (A := ends (domain p)) (B := ends (domain p))
    (F (domain p)) (stepGraph p)) (representation p p.start))

theorem observe_program (p : Iteration.Program) :
    observe (program.{u} p) = Iteration.tested p := by
  funext t
  have move : Function.Semiconj (representation.{u} t) t.tick (act (stepGraph.{u} t)) := by
    intro x
    simp [stepGraph,act_draw]
  have result := (move.iterate_right (Iteration.length p)) t.start
  have main := act_program (domain.{u} t) p (stepGraph t)
  unfold observe
  rw [main,← result,Equiv.symm_apply_apply]
  exact (Iteration.fundamental p t.State t.tick t.start).symm

/-- Compatibility within finite sets is weaker than compatibility
with the actual material successor graph. -/
theorem extend_iff (x : Response) :
    (∃ f : Family.{u}, Transportable f ∧ observe f = x) ↔
      Uniform x ∧ ∃ k, prefixAt x k < k := by
  rw [← Iteration.definable_iff]
  constructor
  · rintro ⟨f, ok, rfl⟩
    obtain ⟨p,rfl⟩ := (transportable_iff _).mp ok
    exact ⟨p,(observe_program p).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨program p,transports p,observe_program p⟩

theorem finite_only :
    (∀ d, ∃ f : Family.{u}, Transportable f ∧
      ∀ p : Probe, size p ≤ d → observe f p = zeroPhase.response p) ∧
    ¬ ∃ f : Family.{u}, Transportable f ∧ observe f = zeroPhase.response := by
  constructor
  · intro d
    obtain ⟨p,h⟩ := Iteration.coherent_not_definable.1 d
    exact ⟨program p, transports p, by rw [observe_program]; exact h⟩
  · intro e
    obtain ⟨_,k,seen⟩ := (extend_iff _).mp e
    rw [zeroPhase.capped] at seen
    exact Nat.lt_irrefl k seen

end
end Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.MaterialIteration
