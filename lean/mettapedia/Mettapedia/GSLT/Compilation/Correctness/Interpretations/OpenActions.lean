module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Movements

/-!
# Interpreting a dependent presentation by open operations

A closed abstraction supplies the image of each object constant. A
judgment has a target call in its source parameter telescope. The two
tables suffice for all contexts, including the later types in a telescope,
the open hypotheses of a rule and both endpoints of a change of sort.

A judgment can repeat a port, omit it or pass a term computed from several
ports. The substitution law below holds for all three cases. It concerns
the syntax of a guard. Whether the guard still holds after substitution
is a separate question.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (Bodies expand expandCtx TypedInterpretation)
open Motion (Endpoint Goal Sequent Point)
open OperatorSubstitution (signatureChecks signature_iff)

structure OpenAction (ds ts : Signature) where
  symbols : Bodies Tower.Head
  ports : (i : Fin ds.length) → Call ts (ds.get i).count

namespace OpenAction

variable {ds ts us vs : Signature} {n m k : Nat}
  (f : OpenAction ds ts) (g : OpenAction ts us)

def arguments (σ : Assignment n m) : Assignment n m :=
  fun i => expand f.symbols (σ i)

def call (q : Call ds n) : Call ts n :=
  (f.ports q.index).atSub (f.arguments q.values)

def endpoint (x : Endpoint n) : Endpoint n :=
  ⟨expand f.symbols x.type, expand f.symbols x.value⟩

def goal : Goal ds n → Goal ts n
  | .judgment q => .judgment (f.call q)
  | .step x y => .step (f.endpoint x) (f.endpoint y)
  | .path x y => .path (f.endpoint x) (f.endpoint y)
  | .absent x y => .absent (f.endpoint x) (f.endpoint y)
  | .equation a x y => .equation (expand f.symbols a) (expand f.symbols x) (expand f.symbols y)
  | .apart a x y => .apart (expand f.symbols a) (expand f.symbols x) (expand f.symbols y)

def sequent (q : Sequent ds) : Sequent ts :=
  ⟨q.depth,expandCtx f.symbols q.context,q.assumptions.map f.call,f.goal q.goal⟩

def point (x : Point ds) : Point ts :=
  ⟨x.depth,expandCtx f.symbols x.context,x.assumptions.map f.call,f.endpoint x.endpoint⟩

theorem observe (q : Sequent ds) :
    Motion.observe (f.sequent q) = (Motion.observe q).map f.point := by
  rcases q with ⟨_,_,_,q⟩
  cases q <;> rfl

theorem atSub (σ : Assignment n m) (q : Call ds n) :
    f.call (q.atSub σ) = (f.call q).atSub (f.arguments σ) := by
  unfold call Call.atSub arguments
  simp only [ConstantExpansion.expand_subst,subst_comp]

theorem lift (σ : Assignment n m) : f.arguments (liftSub σ) = liftSub (f.arguments σ) :=
  ConstantExpansion.expand_liftSub ..

theorem goal_subst (σ : Assignment n m) (q : Goal ds n) :
    f.goal (q.atSub σ) = (f.goal q).atSub (f.arguments σ) := by
  cases q <;> simp only [goal,Goal.atSub,atSub,endpoint,Endpoint.atSub,
    ConstantExpansion.expand_subst] <;> rfl

def identity (ds : Signature) : OpenAction ds ds :=
  ⟨fun name => .const name,fun i => ⟨i,ids⟩⟩

def thenMap : OpenAction ds us :=
  ⟨ConstantExpansion.andThen f.symbols g.symbols,fun i => g.call (f.ports i)⟩

theorem identity_call (q : Call ds n) : (identity ds).call q = q := by
  cases q
  simp [call,identity,Call.atSub,arguments,ids]

theorem generic_call (i : Fin ds.length) :
    f.call (⟨i,ids⟩ : Call ds (ds.get i).count) = f.ports i := by
  have same : f.arguments (ids (n := (ds.get i).count)) = ids := rfl
  simp only [call,same,Call.atSub,subst_ids]

theorem composite_call (q : Call ds n) :
    (f.thenMap g).call q = g.call (f.call q) := by
  change (g.call (f.ports q.index)).atSub ((f.thenMap g).arguments q.values) =
    g.call ((f.ports q.index).atSub (f.arguments q.values))
  rw [g.atSub]
  unfold arguments thenMap
  simp only [ConstantExpansion.expand_andThen]

theorem ext {h : OpenAction ds ts} (symbols : ∀ a, f.symbols a = h.symbols a)
    (ports : ∀ i, f.ports i = h.ports i) : f = h := by
  have one := funext symbols
  have two := funext ports
  cases f
  cases h
  cases one
  cases two
  rfl

theorem identity_left : (identity ds).thenMap f = f :=
  ext _ (congrFun (ConstantExpansion.andThen_identity_left f.symbols)) f.generic_call

theorem identity_right : f.thenMap (identity ts) = f :=
  ext _ (congrFun (ConstantExpansion.andThen_identity_right f.symbols))
    (fun _ => identity_call _)

theorem associative (h : OpenAction us vs) :
    (f.thenMap g).thenMap h = f.thenMap (g.thenMap h) :=
  ext _ (congrFun (ConstantExpansion.andThen_associative ..))
    (fun _ => (g.composite_call h _).symm)

theorem identity_ctx (Γ : Context n) : expandCtx (fun name => .const name) Γ = Γ := by
  induction Γ <;> simp_all [expandCtx]

theorem identity_sequent (q : Sequent ds) : (identity ds).sequent q = q := by
  have same : (identity ds).call (n := q.depth) = id := funext identity_call
  have one (a : Goal ds q.depth) : (identity ds).goal a = a := by
    cases a <;> simp only [goal,identity_call] <;> simp [endpoint,identity]
  simp only [sequent,same,List.map_id_fun,id_eq,one]
  rw [show (identity ds).symbols = (fun name => .const name) from rfl,identity_ctx]

theorem composite_sequent (q : Sequent ds) :
    (f.thenMap g).sequent q = g.sequent (f.sequent q) := by
  have one (a : Goal ds q.depth) : (f.thenMap g).goal a = g.goal (f.goal a) := by
    cases a <;> simp only [goal,composite_call] <;>
      simp only [endpoint,thenMap,ConstantExpansion.expand_andThen]
  have two : (f.thenMap g).call (n := q.depth) = g.call ∘ f.call :=
    funext (f.composite_call g)
  simp only [sequent,one,two,List.map_map]
  exact congrArg (fun Γ => Sequent.mk _ Γ _ _) (ConstantExpansion.expandCtx_andThen ..)

variable {L K J : Language} {f : OpenAction L.judgments K.judgments}
  {g : OpenAction K.judgments J.judgments}

/-- The obligations are on registered bodies and generic calls. -/
structure Typed (L K : Language) (f : OpenAction L.judgments K.judgments) : Prop where
  constants : TypedInterpretation (rules L.entry) (rules K.entry) f.symbols
  fields : ∀ i, FormationSensitive.CtxMor (rules K.entry)
    (K.judgments.get (f.ports i).index).telescope
    (expandCtx f.symbols (L.judgments.get i).telescope) (f.ports i).values

def checks (L K : Language) (f : OpenAction L.judgments K.judgments) : List Check :=
  signatureChecks L.entry f.symbols ++ (List.finRange L.judgments.length).flatMap fun i =>
    (f.ports i).requirements (expandCtx f.symbols (L.judgments.get i).telescope)

theorem checked (valid : Valid K.entry (checks L K f)) : Typed L K f := by
  obtain ⟨constants,ports⟩ := List.forall_mem_append.mp valid
  refine ⟨signature_iff.mp constants,fun i => ?_⟩
  have row : Valid K.entry ((f.ports i).requirements
      (expandCtx f.symbols (L.judgments.get i).telescope)) :=
    fun _ mem => ports _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,mem⟩)
  exact ((slots_iff _ _ _ _).mp row).2

theorem checks_iff (formed : Formed L) : Valid K.entry (checks L K f) ↔ Typed L K f := by
  refine ⟨checked,fun h => List.forall_mem_append.mpr ⟨signature_iff.mpr h.constants,?_⟩⟩
  intro c mem
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp mem
  exact (slots_iff _ _ _ _).mpr
    ⟨h.constants.context (formed.judgments _ (List.get_mem L.judgments i)),h.fields i⟩ c inside

theorem eventually_checked (formed : Formed L) :
    (∃ limit, ∀ k ≥ limit, (resolveChecks K.entry (checks L K f) k).isSome) ↔ Typed L K f := by
  rw [← checks_iff formed, resolves_iff]
  simp only [Option.isSome_iff_exists]

namespace Typed

variable (h : Typed L K f)

include h

theorem requirements {q : Call L.judgments n} {Γ : Context n}
    (seen : Valid L.entry (q.requirements Γ)) :
    Valid K.entry ((f.call q).requirements (expandCtx f.symbols Γ)) := by
  obtain ⟨valid,typed⟩ := (slots_iff _ _ _ _).mp seen
  exact (slots_iff _ _ _ _).mpr ⟨h.constants.context valid,
    typedSubstitution (h.fields q.index) (h.constants.contextMorphism typed)⟩

theorem compose (second : Typed K J g) : Typed L J (f.thenMap g) := by
  refine ⟨h.constants.andThen second.constants,fun i => ?_⟩
  simp only [thenMap,ConstantExpansion.expandCtx_andThen]
  exact typedSubstitution (second.fields _) (second.constants.contextMorphism (h.fields i))

theorem assumptions {Γ : Context n} {hs : List (Call L.judgments n)}
    (ok : Valid L.entry (hs.flatMap (Call.requirements Γ))) :
    Valid K.entry ((hs.map f.call).flatMap (Call.requirements (expandCtx f.symbols Γ))) := by
  intro c mem
  obtain ⟨_,mapped,cmem⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,old,rfl⟩ := List.mem_map.mp mapped
  exact h.requirements (fun z p => ok z (List.mem_flatMap.mpr ⟨q,old,p⟩)) _ cmem

omit h in
private theorem expand_valid {e e' : Entry} {b : Bodies Tower.Head}
    (constants : TypedInterpretation (rules e) (rules e') b)
    {cs : List Check} (ok : Valid e cs) :
    Valid e' (cs.map (fun
      | .scope Γ => .scope (expandCtx b Γ)
      | .field Γ x a => .field (expandCtx b Γ) (expand b x) (expand b a))) := by
  intro c mem
  obtain ⟨d,inside,rfl⟩ := List.mem_map.mp mem
  have seen := ok d inside
  cases d <;> simp only [Check.answer,DependentFormation.answers_iff] at seen ⊢
  · exact constants.context seen
  · exact constants.judgment seen

theorem sequent {q : Sequent L.judgments}
    (ok : Valid L.entry q.requirements) : Valid K.entry (f.sequent q).requirements := by
  rcases q with ⟨n,Γ,hs,a⟩
  obtain ⟨before,body⟩ := List.forall_mem_append.mp ok
  refine List.forall_mem_append.mpr ⟨h.assumptions before,?_⟩
  cases a with
  | judgment q => exact h.requirements body
  | _ => exact expand_valid h.constants body

end Typed

theorem Typed.point {T U : Motion.Theory} {a : OpenAction T.judgments U.judgments}
    (typed : Typed T.signature U.signature a) {x : Point T.judgments}
    (ok : Motion.AtPoint T x) : Motion.AtPoint U (a.point x) := by
  obtain ⟨before,here⟩ := List.forall_mem_append.mp ok
  exact List.forall_mem_append.mpr ⟨typed.assumptions before,Typed.expand_valid typed.constants here⟩

#print axioms goal_subst
#print axioms eventually_checked
#print axioms Typed.compose
#print axioms Typed.sequent

end OpenAction
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
