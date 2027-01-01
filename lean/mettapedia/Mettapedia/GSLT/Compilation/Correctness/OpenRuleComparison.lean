module

public import Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching
public import Mettapedia.Computability.FragmentwiseComputationalTrinity

/-!
# Three readings of an open rule conclusion

The operation returns a residual problem. The dependent reading records
a pair of assignments witnessing a match. The set consists of the common
instances of the requested and supplied judgments satisfying the constraints.
In particular its elements do not identify a rule assignment.

All three readings vary with the frame of possible future unknowns. A
substitution may identify names or send them to terms with binding. The
comparison is about matching, before discharging the premises of a rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)
open ContextualResidual (Problem Models models_compose)
open HypotheticalJudgments (JudgmentAt)
open Mettapedia.Computability.ComputationalTrinity
open _root_.CategoryTheory

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
  {D B E F G : Frame S} {Γ : Ctx S}

/-- Context maps point towards the context whose names are being filled. -/
structure Context (S : Signature) where
  frame : Frame S

instance : Category.{0} (Context S) where
  Hom X Y := Assignment Y.frame.arity X.frame.arity
  id X := generator X.frame.arity
  comp f g := Assignment.compose f g
  id_comp f := Assignment.compose_identity_left f
  comp_id f := Assignment.compose_identity_right f
  assoc f g h := (Assignment.compose_associative h g f).symm

/-- Substitution in the solution of a residual, including its private names. -/
def Completion.move {job : Attempt D} (c : Completion job E) (f : Assignment E.arity F.arity) :
    Completion job F :=
  ⟨c.equations, c.update, c.returned, Assignment.compose f c.fill, models_compose c.solves f⟩

theorem Completion.read_move {job : Attempt D} (c : Completion job E) (f : Assignment E.arity F.arity) :
    (c.move f).read = Assignment.compose f c.read :=
  (Assignment.compose_associative c.update.answer c.fill f).symm

def residuals (job : Attempt D) : Face.{1,0,1} (Context S) where
  obj X := Completion job X.unop.frame
  map f := ↾(fun c => c.move f.unop)
  map_id X := by
    ext c
    change c.move (generator _) = c
    unfold Completion.move
    simp only [Assignment.compose_identity_left]
  map_comp f g := by
    ext c
    change c.move (Assignment.compose g.unop f.unop) = (c.move f.unop).move g.unop
    unfold Completion.move
    simp only [Assignment.compose_associative]

theorem applyRule_move (p : JudgmentAt arity D []) (θ : OpenAssignment D.arity E.arity Γ)
    (f : Assignment E.arity F.arity) :
    (applyRule θ p).instantiate f = applyRule (fun i => instantiate f (θ i)) p := by
  refine congrArg (JudgmentAt.mk p.head) ?_
  unfold applyRule
  rw [OpenAssignment.instantiateArgs_actArgs]
  exact congrArg (fun κ => OpenAssignment.actArgs (fun i => instantiate f (θ i))
    (fun _ x => .var x) κ p.arguments) (funext fun _ => funext fun v => nomatch v)

theorem together_move (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ)
    (f : Assignment E.arity F.arity) :
    Assignment.compose f (together a θ) =
      together (Assignment.compose f a) (fun i => instantiate f (θ i)) := by
  funext i
  cases i <;> rfl

variable (p : JudgmentAt arity D []) (q : JudgmentAt arity B Γ)
  (extra : Problem (joint D B Γ).arity)

@[ext] structure Witness (E : Frame S) : Type 1 where
  caller : Assignment B.arity E.arity
  values : OpenAssignment D.arity E.arity Γ
  matchesGoal : applyRule values p = q.instantiate caller
  respects : Models (together caller values) extra

/-- The spatial reading is given independently as a constrained intersection. -/
def common (E : Frame S) : Set (JudgmentAt arity E Γ) :=
  {j | ∃ (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ),
    q.instantiate a = j ∧ applyRule θ p = j ∧ Models (together a θ) extra}

@[ext] structure Answer (E : Frame S) : Type 1 where
  term : JudgmentAt arity E Γ
  belongs : term ∈ common p q extra E

variable {p q extra}

def Witness.move (w : Witness p q extra E) (f : Assignment E.arity F.arity) :
    Witness p q extra F where
  caller := Assignment.compose f w.caller
  values i := instantiate f (w.values i)
  matchesGoal := by
    rw [← applyRule_move, w.matchesGoal, JudgmentAt.instantiate_instantiate]
  respects := by
    rw [← together_move]
    exact models_compose w.respects f

def Answer.move (x : Answer p q extra E) (f : Assignment E.arity F.arity) :
    Answer p q extra F where
  term := x.term.instantiate f
  belongs := by
    obtain ⟨a,θ,h,k,model⟩ := x.belongs
    refine ⟨Assignment.compose f a, fun i => instantiate f (θ i), ?_, ?_, ?_⟩
    · rw [← h, JudgmentAt.instantiate_instantiate]
    · rw [← applyRule_move, k]
    · rw [← together_move]
      exact models_compose model f

variable (p q extra)

def witnesses : Face.{1,0,1} (Context S) where
  obj X := Witness p q extra X.unop.frame
  map f := ↾(fun w => w.move f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro w
    apply Witness.ext
    · exact Assignment.compose_identity_left w.caller
    · exact funext fun i => instantiate_identity (w.values i)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro w
    apply Witness.ext
    · exact (Assignment.compose_associative w.caller f.unop g.unop).symm
    · exact funext fun i => Assignment.instantiate_compose g.unop f.unop (w.values i)

def answers : Face.{1,0,1} (Context S) where
  obj X := Answer p q extra X.unop.frame
  map f := ↾(fun x => x.move f.unop)
  map_id X := by
    ext x
    exact congrArg (JudgmentAt.mk x.term.head) (instantiateArgs_identity x.term.arguments)
  map_comp f g := by
    ext x
    exact (JudgmentAt.instantiate_instantiate f.unop g.unop x.term).symm

variable {p q extra}

/-- Read off the conclusion using the rule and its supplied parameters. -/
def Witness.answer (w : Witness p q extra E) : Answer p q extra E :=
  ⟨applyRule w.values p, w.caller, w.values, w.matchesGoal.symm, rfl, w.respects⟩

variable (p q extra)

def forget : witnesses p q extra ⟶ answers p q extra where
  app _ := ↾Witness.answer
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro w
    exact Answer.ext (applyRule_move p w.values f.unop).symm

section Solving
variable [DecidableEq Head] [∀ s, DecidableEq (S.Op s)] [DecidableEq S.Srt]
  [DecidableEq B.Names] [DecidableEq D.Names] (first later : Nat)

abbrev Job := search p q first later extra

/-- This witness comes from solving the remaining equations, with the
compiler's private variables eliminated. -/
def explain (c : Completion (Job p q extra first later) E) : Witness p q extra E := by
  have ok := (solutions p q first later extra c.caller c.localValues).mp
    ((Completion.pair_iff _ _).mp ⟨c,rfl,rfl⟩)
  exact ⟨c.caller,c.localValues,ok.1,ok.2⟩

/-- The direct observation uses the original *request* with the caller's
answers. It need not reconstruct the rule's local substitution to report it. -/
def report (c : Completion (Job p q extra first later) E) : Answer p q extra E :=
  ⟨q.instantiate c.caller, c.caller, c.localValues, rfl,
    (solutions p q first later extra c.caller c.localValues).mp
      ((Completion.pair_iff _ _).mp ⟨c,rfl,rfl⟩)⟩

def recover : residuals (Job p q extra first later) ⟶ witnesses p q extra where
  app _ := ↾(explain p q extra first later)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Witness.ext
    · exact funext fun i => congrFun (c.read_move f.unop) (.inl i)
    · exact funext fun i => congrFun (c.read_move f.unop) (.inr i)

def direct : residuals (Job p q extra first later) ⟶ answers p q extra where
  app _ := ↾(report p q extra first later)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Answer.ext
    exact (congrArg (fun a => q.instantiate a)
      (funext fun i => congrFun (c.read_move f.unop) (.inl i))).trans
      (JudgmentAt.instantiate_instantiate c.caller f.unop q).symm

/-- The two routes agree under arbitrary further contextual instantiation. -/
def comparison : Comparison.{1,0,1} (Context S) where
  program := residuals (Job p q extra first later)
  logic := witnesses p q extra
  space := answers p q extra
  programToLogic := recover p q extra first later
  logicToSpace := forget p q extra
  programToSpace := direct p q extra first later
  coherence := by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro c
    exact Answer.ext (explain p q extra first later c).matchesGoal

theorem covers_witness (w : Witness p q extra E) :
    ∃ c : Completion (Job p q extra first later) E, explain p q extra first later c = w := by
  obtain ⟨c,h,k⟩ := (Completion.pair_iff _ _).mpr
    ((solutions p q first later extra w.caller w.values).mpr ⟨w.matchesGoal,w.respects⟩)
  exact ⟨c, Witness.ext h k⟩

theorem covers_answer (x : Answer p q extra E) :
    ∃ c : Completion (Job p q extra first later) E, report p q extra first later c = x := by
  obtain ⟨a,θ,h,k,model⟩ := x.belongs
  obtain ⟨c,ha,_⟩ := (Completion.pair_iff _ _).mpr
    ((solutions p q first later extra a θ).mpr ⟨k.trans h.symm,model⟩)
  exact ⟨c, Answer.ext ((congrArg (fun z => q.instantiate z) ha).trans h)⟩

end Solving

#print axioms comparison
#print axioms covers_answer
#print axioms covers_witness


open Mettapedia.Computability.FragmentwiseComputationalTrinity
open ContextualAnswerRefinement (diagram)

variable {p q extra}

def Witness.assignment (w : Witness p q extra E) := together w.caller w.values

theorem Witness.assignment_move (w : Witness p q extra E) (f : Assignment E.arity F.arity) :
    (w.move f).assignment = Assignment.compose f w.assignment :=
  (together_move w.caller w.values f).symm

variable (p q extra)

/-- Adding equations is a substitution-stable restriction on witnesses. -/
def refineBy (more : Problem (joint D B Γ).arity) : Constraint (witnesses p q extra) where
  holds _ w := Models w.assignment more
  map_closed := by
    intro X Y f w model
    change Models (w.move f.unop).assignment more
    exact (congrArg (fun a => Models a more) (Witness.assignment_move w f.unop)).mpr
      (models_compose model f.unop)

/-- Keeping a witness, filtering it, then forgetting gives exactly the
common instances of the strengthened question. -/
theorem refine_iff (more : Problem (joint D B Γ).arity) (x : Answer p q extra E) :
    ((refineBy p q extra more).pushforward (forget p q extra)).holds
      (Opposite.op ⟨E⟩) x ↔ x.term ∈ common p q (extra ++ more) E := by
  constructor
  · rintro ⟨w,ok,rfl⟩
    exact ⟨w.caller,w.values,w.matchesGoal.symm,rfl,
      (ContextualResidual.models_append _ _ _).mpr ⟨w.respects,ok⟩⟩
  · rintro ⟨a,θ,h,k,model⟩
    obtain ⟨old,now⟩ := (ContextualResidual.models_append _ _ _).mp model
    exact ⟨⟨a,θ,k.trans h.symm,old⟩,now,Answer.ext k⟩

/-- The answer alone suffices to decide which witnesses survive *every*
further equation packet exactly when coincident answers agree on all
equalities of the original observations, in every future frame. -/
theorem forget_iff :
    (∀ more, (refineBy p q extra more).Equivalent
      ((refineBy p q extra more).saturate (forget p q extra))) ↔
    ∀ (E : Frame S) (x y : Witness p q extra E), x.answer = y.answer →
      diagram x.assignment = diagram y.assignment := by
  simp only [Constraint.equivalent_saturate_iff_fibreClosed]
  constructor
  · intro every E x y same
    have includes (v w : Witness p q extra E) (eq : v.answer = w.answer) :
        diagram v.assignment ⊆ diagram w.assignment := by
      intro pair member
      have yes : Models v.assignment [pair] := by
        intro e mem
        exact (List.mem_singleton.mp mem).symm ▸ member
      exact every [pair] (Opposite.op ⟨E⟩) v w eq yes pair (List.mem_singleton_self _)
    exact Set.Subset.antisymm (includes x y same) (includes y x same.symm)
  · intro determines more X x y same old eq mem
    change eq ∈ diagram y.assignment
    rw [← determines X.unop.frame x y same]
    exact old eq mem

#print axioms refine_iff
#print axioms forget_iff

/-- If a common answer has two witnesses, the solver also has
distinguishable completions for that answer at every fuel split. -/
theorem loses_of_collision [DecidableEq Head] [∀ s, DecidableEq (S.Op s)] [DecidableEq S.Srt]
    [DecidableEq B.Names] [DecidableEq D.Names] (first later : Nat)
    {x y : Witness p q extra E} (different : x ≠ y) (same : x.answer = y.answer) :
    (comparison p q extra first later).LosesProgramInformation := by
  obtain ⟨a,ha⟩ := covers_witness p q extra first later x
  obtain ⟨b,hb⟩ := covers_witness p q extra first later y
  refine ⟨Opposite.op ⟨E⟩,a,b,?_,?_⟩
  · intro eq
    exact different (ha.symm.trans ((congrArg (explain p q extra first later) eq).trans hb))
  · have comm (c : Completion (Job p q extra first later) E) :
        (explain p q extra first later c).answer = report p q extra first later c :=
      Answer.ext (explain p q extra first later c).matchesGoal
    change report p q extra first later a = report p q extra first later b
    rw [← comm, ← comm, ha, hb, same]

#print axioms loses_of_collision

namespace Projections

/-! A diagonal call hides which argument the function uses. No concrete
constants or ground terms of the chosen sort are needed. -/

variable (s : S.Srt)

abbrev closed (S : Signature) : Frame S := ⟨Empty, fun i => nomatch i⟩

abbrev binary : Frame S := ⟨Unit, fun _ => ([s,s],s)⟩

abbrev field : Unit → List (MetaArity S) := fun _ => [([s],s)]

/-- The pattern under the binder is F(z,z). -/
def diagonal : JudgmentAt (field s) (binary s) [] :=
  ⟨(), .cons (.op (.inr (.mk ())) (.cons (.var .zero) (.cons (.var .zero) .nil))) .nil⟩

def identityGoal : JudgmentAt (field s) (closed S) [] :=
  ⟨(), .cons (.var .zero) .nil⟩

def left : Witness (diagonal s) (identityGoal s) [] (closed S) :=
  ⟨generator _, fun _ => .var .zero, rfl, by simp [Models]⟩

def right : Witness (diagonal s) (identityGoal s) [] (closed S) :=
  ⟨generator _, fun _ => .var (.succ .zero), rfl, by simp [Models]⟩

theorem same_answer : (left s).answer = (right s).answer := Answer.ext rfl

theorem distinct : left s ≠ right s := by
  intro eq
  have wrong := congrArg (fun w : Witness (diagonal s) (identityGoal s) [] (closed S) => w.values ()) eq
  cases wrong

/-- Ask F(x,y) = x with two independent variables. -/
def atDistinct : Problem (joint (binary s) (closed S) []).arity :=
  [(observe (generator (joint (binary s) (closed S) []).arity (.inr ())),
    observe (Γ := [s,s]) (sort := s) (Term.var .zero))]

theorem separates :
    Models (left s).assignment (atDistinct s) ∧ ¬ Models (right s).assignment (atDistinct s) := by
  have probe (w : Witness (diagonal s) (identityGoal s) [] (closed S)) :
      Models w.assignment (atDistinct s) ↔ w.assignment (.inr ()) = .var .zero := by
    refine (ContextualResidual.models_observed_iff w.assignment
      (generator (joint (binary s) (closed S) []).arity (.inr ())) (.var .zero)).trans ?_
    rw [instantiate_generator]
    rfl
  rw [probe, probe]
  constructor
  · rfl
  · intro wrong
    cases wrong

theorem cannot_forget :
    ¬ (refineBy (diagonal s) (identityGoal s) [] (atDistinct s)).FibreClosed
      (forget (diagonal s) (identityGoal s) []) := by
  intro ok
  exact (separates s).2 (ok (Opposite.op ⟨closed S⟩) (left s) (right s)
    (same_answer s) (separates s).1)

theorem loss [DecidableEq S.Srt] [∀ t, DecidableEq (S.Op t)] (first later : Nat) :
    (comparison (diagonal s) (identityGoal s) [] first later).LosesProgramInformation :=
  loses_of_collision _ _ _ first later (distinct s) (same_answer s)

/-- In the opposite direction the unknown belongs to the caller.
Solving for it is possible. An unchanged caller cannot cite this rule. -/
theorem fixed_or_open [DecidableEq S.Srt] [∀ t, DecidableEq (S.Op t)] (fuel : Nat) :
    (∃ (a : Assignment (binary s).arity (closed S).arity)
       (θ : OpenAssignment (closed S).arity (closed S).arity []),
       represents (search (identityGoal s) (diagonal s) fuel 0 []) (together a θ)) ∧
    ¬ ∃ θ : OpenAssignment (closed S).arity (binary s).arity [],
       represents (search (identityGoal s) (diagonal s) fuel 0 []) (together (generator _) θ) := by
  constructor
  · refine ⟨fun _ => .var .zero, (fun i => nomatch i), ?_⟩
    rw [solutions]
    exact ⟨rfl, by simp [Models]⟩
  · rintro ⟨θ,h⟩
    rw [fixed] at h
    cases h

#print axioms cannot_forget
#print axioms loss
#print axioms fixed_or_open

end Projections

end Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching
