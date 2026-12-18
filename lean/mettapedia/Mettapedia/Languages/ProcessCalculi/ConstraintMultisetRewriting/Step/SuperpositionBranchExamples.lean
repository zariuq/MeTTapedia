module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionStrategyExamples
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionFiringReplay

/-!
# Independent instantiations and a stale proof

Superpose into two denials against the same universal equation, one at a
time. Each generated proposal is an admitted firing. Sharing its
answer as a global assignment to a parent variable would prevent
the other instantiation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.SearchExamples

open Mettapedia.Logic.LP
open Resolution (A)
open LiftingControls Agenda Instruction

local instance : LinearOrder (GroundTerm csig) := params.order
local instance : WellFoundedLT (GroundTerm csig) := params.order_wellFounded
local instance : GroundSimplification csig := params.order_simplification

abbrev Ticket := Proposal params.grounded.toStableOrder ℕ

def denial (v : Term csig) : C := [⟨true,p v,v⟩]

def candidates (v : Term csig) :=
  Agenda.generate params.grounded.toStableOrder freshNames (1,denial v) [(0,pxx)]

def labels (v : Term csig) (z : Ticket) : ℕ → Term csig
  | 0 => code.encode pxx
  | 1 => code.encode (denial v)
  | _ => code.encode (written params.grounded.toStableOrder z.recipe.μ z.recipe.focus)

def localFrame (s : Finset ℕ) : Configuration (Term csig) ℕ := ⟨[],s⟩

def tells (z : Ticket) (v : Term csig) :=
  z.inputs.map Prod.fst = [0,1] ∧ z.recipe.μ 0 = v ∧
  z.recipe.focus.equation = (p (x 0),p v) ∧ z.recipe.child = [⟨true,v,v⟩]

instance (z : Ticket) (v : Term csig) : Decidable (tells z v) := by
  unfold tells
  infer_instance

theorem computed :
    ((candidates a).map (fun z => decide (tells z a))) = [true] ∧
    ((candidates b).map (fun z => decide (tells z b))) = [true] := by
  decide +kernel

def validAt (z : Ticket) (v : Term csig) (present : Finset ℕ) :=
  Realized code z.inputs 2 z.recipe (labels v z) (localFrame present) (Subst.id csig)

theorem life {v : Term csig} {z : Ticket} (inBatch : z ∈ candidates v)
    (report : tells z v) (s : Finset ℕ) :
    validAt z v s ↔ 0 ∈ s ∧ 1 ∈ s ∧ 2 ∉ s := by
  have lab : ∀ t ∈ z.inputs, labels v z t.1 = code.encode t.2 := by
    intro t ht
    have mem := (generate_source freshNames inBatch).2.1 ht
    rw [List.mem_cons,List.mem_singleton] at mem
    rcases mem with rfl|rfl <;> rfl
  rw [validAt,replay_iff code 2 (labels v z) _ freshNames inBatch rfl lab]
  have read : (∀ q ∈ z.inputs, q.1 ∈ s) ↔ 0 ∈ s ∧ 1 ∈ s := by
    have congr : (∀ q ∈ z.inputs, q.1 ∈ s) ↔ ∀ i ∈ z.inputs.map Prod.fst, i ∈ s := by
      simp only [List.forall_mem_map]
    rw [congr,report.1]
    simp
  change (∀ q ∈ z.inputs, q.1 ∈ s) ∧ 2 ∉ s ∧ _ ↔ _
  rw [read]
  simp [labels,and_assoc]

theorem real_branches :
    ∃ z ∈ candidates a, ∃ w ∈ candidates b, tells z a ∧ tells w b ∧
      validAt z a {0,1} ∧ validAt w b {0,1} ∧
      validAt z a {0,1,7} ∧ ¬ validAt z a {1,7} ∧ ¬ validAt w b {0,1,2} := by
  obtain ⟨z,m,yes⟩ := List.mem_map.mp (computed.1.symm ▸ (List.mem_cons_self : true ∈ [true]) :
    true ∈ (candidates a).map (fun z => decide (tells z a)))
  obtain ⟨w,n,ok⟩ := List.mem_map.mp (computed.2.symm ▸ (List.mem_cons_self : true ∈ [true]) :
    true ∈ (candidates b).map (fun z => decide (tells z b)))
  have za := of_decide_eq_true yes
  have wb := of_decide_eq_true ok
  exact ⟨z,m,w,n,za,wb,by simp [life m za,life n wb]⟩

/-- The two equations are separately solvable but have no joint
solution on that same name. The obstruction is not inconsistency of
the universal equation: it is aliasing its two uses. -/
theorem one_frame_fails {z w : Ticket} (za : tells z a) (wb : tells w b) :
    ¬ ∃ δ, (A csig).Models δ [z.recipe.focus.equation,w.recipe.focus.equation] := by
  rw [za.2.2.1,wb.2.2.1]
  rintro ⟨δ,model⟩
  have ha : p (δ 0) = p a := model _ List.mem_cons_self
  have hb : p (δ 0) = p b := model _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have impossible : p a = p b := ha.symm.trans hb
  exact (by decide +kernel : p a ≠ p b) impossible

/-- Alternatively the same two demands can coexist by separating
the two uses with distinct names in one equation store. -/
theorem separate_names :
    ∃ δ, (A csig).Models δ [(p (x 0),p a),(p (x 1),p b)] := by
  refine ⟨(fun i => if i = 0 then a else b),?_⟩
  intro e h
  rw [List.mem_cons,List.mem_singleton] at h
  rcases h with rfl|rfl <;> rfl

/-- Can two local refutation verdicts decide the union? The exact
answer does not depend on either heuristic, but a cross-input
inference is invisible to either verdict alone. -/
def refutes (ds : List C) := Maintenance.Refutes params.grounded freshNames balanced ds

theorem refutes_iff (ds : List C) :
    refutes ds ↔ ¬ ∃ I : Congruence csig, ∀ c ∈ ds, ∀ θ : Grounding csig,
      Models I.rel (NClause.ground θ c) :=
  Maintenance.policy_iff params.grounded freshNames balanced ds
    (Contraction.checked params.grounded.toStableOrder) θb
    (Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance.Scheduled.balanced pureWeight score
      3 (by decide : 0 < 2))

theorem local_denial : ¬ refutes [pbNeB] := by
  intro denied
  let eq : Congruence csig := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩,fun c _ _ h => congrArg c.fill h⟩
  apply (refutes_iff _).mp denied
  refine ⟨eq,?_⟩
  intro c mem θ
  rw [List.mem_singleton.mp mem,pbNeB,NClause.ground_cons,models_cons]
  left
  rw [NLit.ground,Lit.holds_make (fun _ _ h => eq.equivalence.symm h)]
  exact (by decide +kernel : gp gb ≠ gb)

theorem local_equation : ¬ refutes [pxx] := by
  intro denied
  apply (refutes_iff _).mp denied
  refine ⟨quotientModel,?_⟩
  intro c mem θ
  rw [List.mem_singleton.mp mem]
  exact consistent θ

theorem combined : refutes ([pxx] ++ [pbNeB]) :=
  (refutes_iff _).mpr incompatible

theorem verdicts_do_not_compose :
    ¬ ∃ join : Prop → Prop → Prop, ∀ ds es : List C,
      refutes (ds ++ es) ↔ join (refutes ds) (refutes es) := by
  rintro ⟨join,works⟩
  have one := (works _ _).mp combined
  have same : refutes [pbNeB] = refutes [pxx] :=
    propext ⟨fun h => (local_denial h).elim,fun h => (local_equation h).elim⟩
  rw [same] at one
  have wrong := (works [pxx] [pxx]).mpr one
  apply (refutes_iff _).mp wrong
  refine ⟨quotientModel,?_⟩
  intro c mem θ
  have e : c = pxx := by simpa using mem
  rw [e]
  exact consistent θ

namespace UnitExample

/-- Interpret f and g by the signature's two unary symbols q and p;
Q(t) is a predicate encoded by R(t,top) ≈ top with a fixed binary
symbol R. The occurrence labels are not premises of this calculus. -/
def atom (t : Term csig) : Term csig := .app Fn.cons ![t,top]
def equation : C := [posLit (q (x 0)) (p (x 0))]
def goal : C := [⟨true,atom (q a),top⟩]
def fact : C := [posLit (atom (p a)) top]
def rewritten : C := [⟨true,atom (p a),top⟩]
def first := Agenda.generate params.grounded.toStableOrder freshNames (1,goal) [(0,equation)]
def next := Agenda.generate params.grounded.toStableOrder freshNames (2,rewritten) [(3,fact)]

/-- Independently compute the unit rewrite in the programming
example: f(X) = g(X), ¬Q(f(a)) gives ¬Q(g(a)) with X := a.
The second superposition is the calculus's encoding of unit resolution. -/
theorem rewrite_and_close :
    first.map (fun z => z.inputs.map Prod.fst) = [[0,1]] ∧
    first.map (fun z => z.recipe.focus.equation) = [(q (x 0),q a)] ∧
    first.map (fun z => z.recipe.μ 0) = [a] ∧
    first.map (fun z => z.recipe.child) = [rewritten] ∧
    next.map (fun z => z.inputs.map Prod.fst) = [[3,2]] ∧
    next.map (fun z => z.recipe.child) = [[⟨true,top,top⟩]] ∧
    simplify [⟨true,top,top⟩] [] = some [[]] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem searched :
    answer balanced [equation,fact,goal] 4 = .suspended ∧
    answer balanced [equation,fact,goal] 5 = .commit := by
  unfold answer balanced
  unfold Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance.Scheduled.balance pureWeight weight
    Mettapedia.GSLT.Core.GivenClauseLoop.Generation.age
  simp only [Mettapedia.GSLT.Core.GivenClauseLoop.Timed.sorted_eq]
  decide +kernel

/-- Two equal subterms still occupy two distinct positions. -/
def both (u v : Term csig) : Term csig := .app Fn.cons ![u,v]
def repeated : C := [⟨true,both (q a) (q a),top⟩]

theorem two_positions :
    calculus.binary equation repeated =
      [[⟨true,both (p a) (q a),top⟩],[⟨true,both (q a) (p a),top⟩]] := by
  decide +kernel

/-- Filling one context cannot replace two sibling occurrences. -/
theorem one_hole_only :
    ¬ ∃ z : FirstOrderRewriting.Context csig,
      z.fill (q a) = both (q a) (q a) ∧ z.fill (p a) = both (p a) (p a) := by
  rintro ⟨z,left,right⟩
  obtain ⟨d,h,eq⟩ := Focus.located z (q a)
  rw [left] at h
  have wrong : both (p a) (p a) ∈ (Focus.spots (both (q a) (q a))).map
      (fun slot => slot.1.fill (p a)) :=
    List.mem_map.mpr ⟨(d,q a),h,(eq _).trans right⟩
  exact (by decide +kernel : both (p a) (p a) ∉ (Focus.spots (both (q a) (q a))).map
    (fun slot => slot.1.fill (p a))) wrong

/-- The order on equal weights must also count repeated variables.
Here the first head outranks the second, but a substitution changes
the weights from 3:3 to 5:7. -/
def doubled (u : Term csig) : Term csig := .app (.lit false) ![u,u]

theorem multiplicity :
    params.prior (both (x 0) b) (doubled (x 0)) = true ∧
    params.w (both (x 0) b) = 3 ∧ params.w (doubled (x 0)) = 3 ∧
    ¬ params.Gt (both (x 0) b) (doubled (x 0)) ∧
    params.w (both (both b b) b) = 5 ∧ params.w (doubled (both b b)) = 7 ∧
    params.Gt (doubled (both b b)) (both (both b b) b) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end UnitExample

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.SearchExamples
