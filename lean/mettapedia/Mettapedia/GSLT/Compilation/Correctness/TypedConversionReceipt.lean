module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversion

/-! # The finite data of a typed conditional call

A step witness records the answer seen by the caller and the matched
bindings. It does not record the changed redex and contractum, the
representative matched on return or the actual tuples read. The tree
below retains these data. Its ordinary witness, visited sites and
ordered conversion ports are projections of the same tree.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Formation Sites Typing Context Demand compatible nested)
open TypedFirings (compile fits available)
open EquationClosure (Theory)
open ConversionReads (Ports)
open ScopedPremiseCorrespondence

structure Query where
  use : RelationReads.Use
  shown : List Pattern
  extra : Bindings
  filled : List Pattern

structure Passage where
  input : Pattern
  redex : Pattern
  contractum : Pattern
  output : Pattern
  shown : Pattern

/-- Only conversions and selections have to be supplied. An unknown
in an input is still determined by the recorded final assignment. -/
inductive Tree (I : Type) where
  | rule (site : I) (initial : Bindings) (guards : List (Tree I))
  | fresh (final : Bindings)
  | query (q : Query) (final : Bindings)
  | call (p : Passage) (child : Tree I) (matched final : Bindings)
  | each (members : List (Tree I))

variable {I : Type}

namespace Tree

def returned (before : Bindings) : Tree I → Bindings
  | .fresh bs | .query _ bs | .call _ _ _ bs => bs
  | _ => before

def finish (before : Bindings) : List (Tree I) → Bindings
  | [] => before
  | w :: ws => finish (returned before w) ws

variable (index : I → Nat)

mutual
def witness : Tree I → Witness
  | .rule i bs ws => .rule (index i) bs (witnesses ws)
  | .fresh bs | .query _ bs => .base bs
  | .call p w matched final => .premiseStep (witness w) p.output matched final
  | .each ws => .forAll (witnesses ws)
termination_by structural w => w

def witnesses : List (Tree I) → List Witness
  | [] => []
  | w :: ws => witness w :: witnesses ws
termination_by structural ws => ws
end

mutual
def visits : Tree I → List I
  | .rule i _ ws => i :: sites ws
  | .fresh .. | .query .. => []
  | .call _ w .. => visits w
  | .each ws => sites ws
termination_by structural w => w

def sites : List (Tree I) → List I
  | [] => []
  | w :: ws => visits w ++ sites ws
termination_by structural ws => ws
end

def join (p q : Ports) : Ports :=
  ⟨p.queries ++ q.queries,p.equalities ++ q.equalities⟩

@[simp] theorem join_empty (p : Ports) : join p .nil = p := by simp [join,Ports.nil]
@[simp] theorem empty_join (p : Ports) : join .nil p = p := rfl
theorem join_assoc (p q r : Ports) : join (join p q) r = join p (join q r) := by
  simp only [join,List.append_assoc]

/- The entry of a child records both changes of representative before
the child's own calls. Capture is a separate read after its return. -/
mutual
def ports : Tree I → Ports
  | .rule _ _ ws | .each ws => obligations ws
  | .fresh _ => .nil
  | .query q _ => ⟨[q.use],q.use.result.zip q.shown⟩
  | .call p w .. =>
    join ⟨[],[(p.input,p.redex),(p.contractum,p.output)]⟩
      (join (ports w) ⟨[],[(p.output,p.shown)]⟩)
termination_by structural w => w

def obligations : List (Tree I) → Ports
  | [] => .nil
  | w :: ws => join (ports w) (obligations ws)
termination_by structural ws => ws
end

theorem finish_eq (bs : Bindings) (ws : List (Tree I)) :
    finish bs ws = ModuleReplay.finish bs (witnesses index ws) := by
  induction ws generalizing bs with
  | nil => rfl
  | cons w tail ih =>
    rw [finish,witnesses,ModuleReplay.finish,ih]
    cases w <;> rfl

mutual
theorem visit_order (w : Tree I) :
    w.visits.map index = AuthoredStages.RuleObservations.positions (witness index w) := by
  cases w with
  | rule i _ gs =>
    rw [visits,List.map_cons,witness,AuthoredStages.RuleObservations.positions,site_order gs]
  | fresh | query => rfl
  | call _ child _ _ => exact visit_order child
  | each ws => exact site_order ws
termination_by structural w

theorem site_order (ws : List (Tree I)) :
    (sites ws).map index = AuthoredStages.RuleObservations.sequence (witnesses index ws) := by
  cases ws with
  | nil => rfl
  | cons w tail =>
    rw [sites,List.map_append,witnesses,AuthoredStages.RuleObservations.sequence,
      visit_order w,site_order tail]
termination_by structural ws
end

end Tree

/-- The presentation reader checks the instantiated arguments.
Checking all answers additionally checks the provider values and
the representatives submitted to the matcher at these same sorts.
The original request may still contain unknowns. -/
inductive Columns where
  | instantiated
  | all

def Columns.checked (policy : Columns) (judge : Typing) (Γ : List TypeExpr) (q : Query)
    (types : List TypeExpr) : Prop :=
  match policy with
  | .instantiated => List.Forall₂ (judge Γ) q.filled types
  | .all => List.Forall₂ (judge Γ) q.filled types ∧
      List.Forall₂ (judge Γ) q.use.result types ∧ List.Forall₂ (judge Γ) q.shown types

variable (P : Operations I) (policy : Columns) (judge : Typing) (T : Theory)

def Query.accepts (Γ : List TypeExpr) (types : List TypeExpr)
    (before after : Bindings) (name : String) (offer : Bindings → Option (List Pattern))
    (answer : Bindings → List (List Pattern)) (receive : Bindings → List Pattern → List Bindings)
    (q : Query) : Prop :=
  q.use.relation = name ∧ offer before = some q.use.request ∧ q.use.result ∈ answer before ∧
    List.Forall₂ T.r q.use.result q.shown ∧ q.extra ∈ receive before q.shown ∧
    mergeBindings before q.extra = some after ∧ offer after = some q.filled ∧
    policy.checked judge Γ q types

/-- The child derivation checks its own redex and contractum.
Every change of presentation stays at the declared endpoint sort. -/
def Passage.accepts (Γ : List TypeExpr) (a b : TypeExpr) (p : Passage) : Prop :=
  judge Γ p.input a ∧ T.r p.input p.redex ∧ T.r p.contractum p.output ∧
    judge Γ p.output b ∧ T.r p.output p.shown ∧ judge Γ p.shown b

mutual
def Step (Γ : List TypeExpr) (a b : TypeExpr) (s t : Pattern) : Tree I → Prop
  | .rule i initial gs =>
    let f := P.formation i
    a = f.input ∧ b = f.output ∧ judge Γ s f.input ∧ initial ∈ P.enter i s ∧
      available judge Γ f.locals initial ∧
      Sequence Γ f.locals initial (P.tests i) f.premises gs ∧
      P.emit i (Tree.finish initial gs) = some t ∧ judge Γ t f.output
  | _ => False
termination_by structural w => w

def Action (Γ Ω : List TypeExpr) (before : Bindings) : Port → Demand → Tree I → Prop
  | .fresh read,.fresh,.fresh final => final ∈ read before
  | .relation j offer answer receive,.relation types,.query q final =>
    q.accepts policy judge T (Ω ++ Γ) types before final j offer answer receive
  | .call n scope send receive merge,.call Δ a b,.call p child matched final =>
    fits Ω n scope Δ a b ∧ send before final = some p.input ∧
      p.accepts judge T (Δ ++ Γ) a b ∧ Step (Δ ++ Γ) a b p.redex p.contractum child ∧
      matched ∈ receive before final p.shown ∧ merge before matched final = some final
  | .each depth c x body,.each Λ a d,.each children =>
    ∃ k elems, before.lookup c = some (.collection k elems none) ∧ compatible Ω Λ depth ∧
      Members Γ (nested Ω Λ) Λ before x a body d elems children
  | _,_,_ => False
termination_by structural _ _ w => w

def Members (Γ Ω Λ : List TypeExpr) (before : Bindings) (x : String) (a : TypeExpr)
    (body : Port) (d : Demand) : List Pattern → List (Tree I) → Prop
  | us,[] => us.isEmpty
  | u :: us,w :: ws =>
    judge (Λ ++ Γ) u a ∧ Action Γ Ω (bindParameter before x u) body d w ∧
      Members Γ Ω Λ before x a body d us ws
  | _,_ => False
termination_by structural _ ws => ws

def Sequence (Γ : List TypeExpr) (locals : Context) (before : Bindings) :
    List Port → List Demand → List (Tree I) → Prop
  | ps,ds,[] => ps.isEmpty ∧ ds.isEmpty ∧ TypedOccurrences.Residual judge Γ locals before
  | p :: ps,d :: ds,w :: ws =>
    Action Γ [] before p d w ∧ available judge Γ locals (Tree.returned before w) ∧
      Sequence Γ locals (Tree.returned before w) ps ds ws
  | _,_,_ => False
termination_by structural _ _ ws => ws
end

variable {l : LanguageDef.Source} (env : RelationEnv) (S : Sites l)

theorem step_iff (Γ a b s t w) :
    Step (machine (compile env S)) policy judge T Γ a b s t w ↔
      Step (source env S) policy judge T Γ a b s t w := by
  rw [operations_exact]

theorem sequence_iff (Γ locals before site ps ds ws) :
    Sequence (machine (compile env S)) policy judge T Γ locals before
      ((RequestInputs.tests .schematic site ps).map (test (compile env S).query)) ds ws ↔
    Sequence (source env S) policy judge T Γ locals before (premises env l site ps) ds ws := by
  rw [operations_exact,tests_exact]

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
