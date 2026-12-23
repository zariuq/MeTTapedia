module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.FiniteTables
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OpenActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadGenerators

/-!
# Judgment ports in a family interpretation

Read a call at the entire telescope of the source declaration. An
unwritten image has the same spelling and argument order. An explicit
port is an open term over the source arguments, checked in the target
presentation. The two reversals below have different purposes. Written
port numbers count from the left, while the newest telescope entry has
index zero. The receiving vector is stored in this same telescope order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments
open IndCompiler.Contextual
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open Mettapedia.GSLT.LanguageDef.ModuleSource

variable {x y : Program} {h : Hop} {d : Declaration} {n : Nat}

/-- The variables here have already been resolved by the embedded
pattern reader, including lexical shadowing in nested binders. -/
def portTerm (e : Entry) (n : Nat) (op : Rule) : Option (Term n) := do
  guard (op.arity == n)
  let t ← expression e (n := n) (fun _ => none) op.image
  return rename Fin.rev t

def portValues (e : Entry) (n : Nat) : Option (List Rule) → Option (List (Term n))
  | none => some (forward ids)
  | some terms => terms.mapM (portTerm e n)

def binding (h : Hop) (d : Declaration) : PortImage :=
  (h.modes.lookup d.header.name).getD ⟨d.header.name,d.count,none⟩

def targetIndex (y : Program) (name : String) : Option (Fin y.root.judgments.length) :=
  (List.finRange y.root.judgments.length).find? fun j =>
    (y.root.judgments.get j).header.name == name

theorem targetIndex_name {name : String} {i : Fin y.root.judgments.length}
    (ok : targetIndex y name = some i) : (y.root.judgments.get i).header.name = name := by
  unfold targetIndex at ok
  have seen := List.find?_some ok
  exact eq_of_beq seen

def compatible (d t : Declaration) : Bool :=
  d.header.observation == .ordinary || d.header.observation == t.header.observation

def portCall (h : Hop) (y : Program) (d : Declaration) :
    Option (Call y.root.judgments d.count) := do
  let p := binding h d
  guard (p.arity == d.count)
  let j ← targetIndex y p.name
  guard (compatible d (y.root.judgments.get j))
  let args ← portValues y.root.entry d.count p.terms
  return ⟨j,← DependentJudgments.vector (y.root.judgments.get j).count args⟩

theorem portTerm_iff {e : Entry} {op : Rule} {t : Term n} :
    portTerm e n op = some t ↔ op.arity = n ∧
      ∃ raw : Term n, expression e (fun _ => none) op.image = some raw ∧
        rename Fin.rev raw = t := by
  simp [portTerm,Option.bind_eq_some_iff]

theorem portCall_iff {q : Call y.root.judgments d.count} :
    portCall h y d = some q ↔
      (binding h d).arity = d.count ∧
      targetIndex y (binding h d).name = some q.index ∧
      compatible d (y.root.judgments.get q.index) ∧
      portValues y.root.entry d.count (binding h d).terms = some (forward q.values) := by
  unfold portCall
  dsimp only
  constructor
  · intro ok
    obtain ⟨_,arity,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨j,target,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,compat,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨args,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨σ,checked,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact ⟨by simpa using arity,target,by simpa using compat,
      by rwa [← (vector_iff ..).mp checked]⟩
  · rintro ⟨arity,target,compat,read⟩
    have same := (DependentJudgments.vector_iff _ q.values).mpr rfl
    simp only [arity,beq_self_eq_true,guard,↓reduceIte,target,compat,read,same,
      pure,Option.bind,bind]

theorem implicit_ports {q : Call y.root.judgments d.count}
    (seen : portCall h y d = some q) (absent : h.modes.lookup d.header.name = none) :
    (y.root.judgments.get q.index).header.name = d.header.name ∧ forward q.values = forward ids := by
  obtain ⟨_,target,_,read⟩ := portCall_iff.mp seen
  simp only [binding,absent,Option.getD_none,portValues] at target read
  exact ⟨targetIndex_name target,(Option.some.inj read).symm⟩

def withPorts (h : Hop) (x y : Program) (images : ConstantExpansion.Bodies Tower.Head) :
    Option (OpenAction x.root.judgments y.root.judgments) := do
  let table ← Direct.collect (fun i => portCall h y (x.root.judgments.get i))
  return ⟨images,table⟩

theorem withPorts_iff {images : ConstantExpansion.Bodies Tower.Head}
    {f : OpenAction x.root.judgments y.root.judgments} :
    withPorts h x y images = some f ↔ f.symbols = images ∧
      ∀ i, portCall h y (x.root.judgments.get i) = some (f.ports i) := by
  rcases f with ⟨b,t⟩
  simp [withPorts,Option.bind_eq_some_iff,Direct.collect_iff,eq_comm (a := b),and_comm]

/-- The receiving vector of every application is determined at the
declaration. Each slot is then specialized by the same assignment. -/
theorem application {images : ConstantExpansion.Bodies Tower.Head}
    {f : OpenAction x.root.judgments y.root.judgments}
    (seen : withPorts h x y images = some f)
    (q : Call x.root.judgments n) :
    let d := x.root.judgments.get q.index
    let j := f.call q
    (y.root.judgments.get j.index).header.name = (binding h d).name ∧
    ∃ args, portValues y.root.entry d.count (binding h d).terms = some args ∧
      forward j.values = args.map (subst (fun i => ConstantExpansion.expand images (q.values i))) := by
  obtain ⟨symbols,ports⟩ := withPorts_iff.mp seen
  obtain ⟨_,target,_,read⟩ := portCall_iff.mp (ports q.index)
  refine ⟨targetIndex_name target,_,read,?_⟩
  simp only [OpenAction.call,Call.atSub,forward,List.map_ofFn,Function.comp_def,← symbols]
  rfl

#print axioms application

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
