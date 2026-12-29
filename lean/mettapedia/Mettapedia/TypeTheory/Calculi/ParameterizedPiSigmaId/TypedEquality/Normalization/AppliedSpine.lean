module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenChecking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenPrefix
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription

/-!
# Cutting an application after checking it

Some prefixes have no synthesized type on their own. Infer from the
whole call, specialize just the prefix, and leave the outstanding
operands attached. A caller may then refine free variables. These
operations need not commute as syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.AppliedSpine

open Mettapedia.TypeTheory.UniverseLevel
open WrittenPrefix

variable {H L : Type} [LevelOrder L] {n m : Nat}

def cut (f : ATm H n) (early later : List (ATm H n)) :=
  spine (specialize f early) later

theorem suffix {root : RootComputation H} {eq : H → H → Prop}
    {f g : ATm H n} (steps : ATm.Steps root eq f g) (xs : List (ATm H n)) :
    ATm.Steps root eq (spine f xs) (spine g xs) := by
  induction xs generalizing f g with
  | nil => exact steps
  | cons a _ ih =>
    unfold ATm.Steps at steps
    exact ih (steps.lift (fun t => ATm.app t a) (fun _ _ h => ATm.Step.congAppFun h))

theorem moves (root : RootComputation H) (eq : H → H → Prop)
    (f : ATm H n) (early later : List (ATm H n)) :
    ATm.Steps root eq (spine f (early ++ later)) (cut f early later) := by
  unfold cut spine
  rw [List.foldl_append]
  exact suffix (contract root eq f early) later

theorem refine (root : RootComputation H) (eq : H → H → Prop)
    (σ : ATm.ASub H n m) (f : ATm H n) (early later : List (ATm H n)) :
    ATm.Steps root eq (ATm.subst σ (cut f early later))
      (cut (ATm.subst σ f) (early.map (ATm.subst σ)) (later.map (ATm.subst σ))) := by
  rw [cut,cut,subst_spine]
  exact suffix (refine_steps root eq σ f early) _

variable {S : Setting H L} {Γ : Ctx H n} {Δ : Ctx H m}
  {f : ATm H n} {early later : List (ATm H n)} {T : Tm H n}
  (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
/-- A proof of an exact cut counts actual beta steps. It cannot
silently count an application at a neutral operator as a contraction. -/
inductive Peel : ATm H n → Nat → ATm H n → Prop where
  | start (f : ATm H n) : Peel f 0 f
  | bare {f : ATm H n} {k b} (x) : Peel f k (.lamBare b) →
      Peel (.app f x) (k+1) (ATm.inst0 x b)
  | written {f : ATm H n} {k A b} (x) : Peel f k (.lamTyped A b) →
      Peel (.app f x) (k+1) (ATm.inst0 x b)

inductive Residual : ATm H n → Nat → Nat → ATm H n → Prop where
  | here {f : ATm H n} {k u} : Peel f k u → Residual f k 0 u
  | later {f : ATm H n} {k l u} (x) : Residual f k l u →
      Residual (.app f x) k (l+1) (.app u x)

def ready (f : ATm H n) : List (ATm H n) → Prop
  | [] => True
  | x :: xs => lambda f = true ∧ ready (feed f x) xs

theorem ready_snoc (x : ATm H n) : ready f (early ++ [x]) ↔
    ready f early ∧ lambda (specialize f early) = true := by
  induction early generalizing f with
  | nil => simp [ready,specialize]
  | cons a xs ih =>
    rw [List.cons_append, ready, ih, ready]
    exact and_assoc.symm

theorem peel_step {g x u : ATm H n} {k : Nat} :
    Peel (.app g x) (k+1) u ↔
      ∃ v, Peel g k v ∧ lambda v = true ∧ feed v x = u := by
  constructor
  · intro step
    cases step with
    | bare x before => exact ⟨_,before,rfl,rfl⟩
    | written x before => exact ⟨_,before,rfl,rfl⟩
  rintro ⟨v,h,isLam,rfl⟩
  cases v <;> try contradiction
  · exact .bare _ h
  · exact .written _ h

theorem peel_iff {u : ATm H n} :
    Peel (spine f early) early.length u ↔ ready f early ∧ specialize f early = u := by
  induction early using List.reverseRecOn generalizing u with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨trivial,rfl⟩
    rintro ⟨_,rfl⟩
    exact .start _
  | append_singleton before x ih =>
    rw [ready_snoc,WrittenPrefix.append,List.length_append]
    have snoc : spine f (before ++ [x]) = .app (spine f before) x := by
      simp [spine]
    rw [snoc,List.length_singleton,peel_step]
    simp only [ih]
    simp [specialize,and_assoc]

theorem residual_iff {u : ATm H n} :
    Residual (spine f (early ++ later)) early.length later.length u ↔
      ready f early ∧ cut f early later = u := by
  induction later using List.reverseRecOn generalizing u with
  | nil =>
    rw [List.append_nil, List.length_nil]
    constructor
    · have invert {g : ATm H n} {k} (h : Residual g k 0 u) : Peel g k u := by
        cases h with
        | here before => exact before
      exact fun h => peel_iff.mp (invert h)
    exact fun h => .here (peel_iff.mpr h)
  | append_singleton before x ih =>
    have step : spine f (early ++ (before ++ [x])) =
        .app (spine f (early ++ before)) x := by simp [spine]
    have last : cut f early (before ++ [x]) =
        .app (cut f early before) x := by simp [cut,spine]
    rw [step,List.length_append,List.length_singleton,last]
    constructor
    · intro h
      cases h with
      | later _ prev =>
        obtain ⟨r,rfl⟩ := ih.mp prev
        exact ⟨r,rfl⟩
    rintro ⟨r,rfl⟩
    exact .later x (ih.mpr ⟨r,rfl⟩)

/-! ## Reading the function from a requested result

A proposed product telescope can keep the requested result fixed or
abstract a supplied operand in it. Reapplying every argument recovers
the request before conversion. This structural fact does not suffice
for typing. The function, including all its annotations, and the inputs
must independently fit the proposed telescope. -/

variable {F E : ATm H n} {xs : List (ATm H n)}

/-- The result after consuming a telescope is purely syntactic. -/
inductive Opens : ATm H n → List (ATm H n) → ATm H n → Prop where
  | nil (E : ATm H n) : Opens E [] E
  | cons {W x : ATm H n} {B : ATm H (n+1)} {xs : List (ATm H n)} {E : ATm H n} :
      Opens (ATm.inst0 x B) xs E → Opens (.pi W B) (x::xs) E

theorem Opens.substitute (openings : Opens F xs E) (σ : ATm.ASub H n m) :
    Opens (ATm.subst σ F) (xs.map (ATm.subst σ)) (ATm.subst σ E) := by
  induction openings with
  | nil => exact .nil _
  | cons _ ih => rw [ATm.subst_inst0] at ih; exact .cons ih

/-- Each new domain is interpreted in the extended context, whereas
the remaining inputs come from the caller and must be weakened. -/
def pull [DecidableEq H] (dependent : Bool) (x E : ATm H n) : ATm H (n+1) :=
  if dependent then NativeSyntax.abstractOperand x E else ATm.rename wk E

theorem instantiate_pull [DecidableEq H] (dependent : Bool) (x E : ATm H n) :
    ATm.inst0 x (pull dependent x E) = E := by
  cases dependent
  · exact ATm.inst0_rename_wk x E
  exact NativeSyntax.abstractOperand_inst x E

inductive Proposal [DecidableEq H] : {n : ℕ} → ATm H n → List (ATm H n) → ATm H n → Prop where
  | nil {n : ℕ} (E : ATm H n) : Proposal E [] E
  | cons {n : ℕ} {W x E : ATm H n} {B : ATm H (n+1)} {xs : List (ATm H n)}
      (dependent : Bool) :
      Proposal B (xs.map (ATm.rename wk)) (pull dependent x E) → Proposal (.pi W B) (x::xs) E

theorem Proposal.opens [DecidableEq H] (route : Proposal F xs E) : Opens F xs E := by
  induction route with
  | nil => exact .nil _
  | @cons _ _ x E _ _ dep _ ih =>
    have next := ih.substitute (ATm.subst0 x)
    have cancel : (fun t => ATm.subst (ATm.subst0 x) (ATm.rename wk t)) = id :=
      funext fun t => ATm.inst0_rename_wk x t
    have result : ATm.subst (ATm.subst0 x) (pull dep x E) = E := instantiate_pull dep x E
    rw [List.map_map,Function.comp_def,cancel,List.map_id,result] at next
    exact .cons next

/-- A written domain always takes precedence. A missing one may use
the type synthesized for the operand in the caller's context. -/
def binder? (f : ATm H n) (hint : Option (ATm H n)) : Option (ATm H n × ATm H (n+1)) :=
  match f with
  | .lamTyped W body => some (W,body)
  | .lamBare body => hint.map (·,body)
  | _ => none

/-- Infer a product from the function, the operands paired with their
optional synthesized types, and the requested result. Under a binder
only the new body is local. All later operands and hints must move. -/
def propose [DecidableEq H] (dep : Bool) {n : ℕ} (f : ATm H n)
    (args : List (ATm H n × Option (ATm H n))) (E : ATm H n) : Option (ATm H n) :=
  match args with
  | [] => some E
  | (x,hint)::tail => do
    let (W,b) ← binder? f hint
    let rest := tail.map (Prod.map (ATm.rename wk) (Option.map (ATm.rename wk)))
    let B ← propose dep b rest (pull dep x E)
    return .pi W B
termination_by args.length

theorem propose_sound [DecidableEq H] (dep : Bool) {n : ℕ} {f E F : ATm H n}
    {args : List (ATm H n × Option (ATm H n))}
    (ok : propose dep f args E = some F) : Proposal F (args.map Prod.fst) E := by
  cases args with
  | nil =>
    rw [propose,Option.some.injEq] at ok
    subst F
    exact .nil _
  | cons a tail =>
    rcases a with ⟨x,hint⟩
    rw [propose] at ok
    obtain ⟨⟨W,b⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨B,found,out⟩ := Option.bind_eq_some_iff.mp next
    have eq : ATm.pi W B = F := Option.some.inj out
    subst F
    rw [List.map_cons]
    apply Proposal.cons dep
    simpa only [List.map_map,Function.comp_def,Prod.map] using propose_sound dep found
termination_by args.length

private theorem typed_head {R : Rules H} (typed : ATyped R Γ (spine f xs) T) :
    ∃ U, ATyped R Γ f U := by
  induction xs generalizing f with
  | nil => exact ⟨_,typed⟩
  | cons a xs ih =>
    obtain ⟨_,app⟩ := ih (f := .app f a) typed
    obtain ⟨_,_,head,_,_⟩ := app.generation
    exact ⟨_,head⟩

section Inference

include facts

private theorem least_ascription (wf : CtxFormed S.R Γ)
    (typed : ATyped S.R Γ (ATm.ascribe F f) T) : TypeLe S.R Γ F.erase T := by
  obtain ⟨_,_,fn,x,le⟩ := typed.generation
  obtain ⟨_,domain,bound⟩ := ATyped.lamTyped_inv facts fn wf
  have move := TypeLe.instantiate bound.generation x.erase
  rw [Ctx.lookup_snoc_zero,inst0_rename_wk] at move
  exact TypeLe.trans domain.toLe (TypeLe.trans move le)

/-- The domain of each input is forced by the head ascription, even
if the result type itself was accepted by cumulativity. -/
theorem Opens.inputs (wf : CtxFormed S.R Γ) (openings : Opens F xs E)
    (least : ∀ {U}, ATyped S.R Γ f U → TypeLe S.R Γ F.erase U)
    (typed : ATyped S.R Γ (spine f xs) T) :
    Arguments S.R Γ F xs E ∧ TypeLe S.R Γ E.erase T := by
  induction openings generalizing f with
  | nil => exact ⟨.nil _,least typed⟩
  | @cons W x B xs E _ ih =>
    obtain ⟨_,app⟩ := typed_head (f := .app f x) (xs := xs) typed
    obtain ⟨_,_,fn,arg,_⟩ := app.generation
    have parts := TypeLe.pi_parts facts (least fn) (Typed.isType fn.erase wf) wf
    have atW := ATyped.convTypeEq arg parts.1.symm
    have next : ∀ {U}, ATyped S.R Γ (.app f x) U → TypeLe S.R Γ (ATm.inst0 x B).erase U := by
      intro U other
      obtain ⟨_,_,g,_,le⟩ := other.generation
      have tail := (TypeLe.pi_parts facts (least g) (Typed.isType g.erase wf) wf).2
      rw [ATm.erase_inst0]
      exact .sub (Derivable.substitutes tail (SubstMor.single atW.erase)) le
    obtain ⟨rest,less⟩ := ih next typed
    exact ⟨.cons atW rest,less⟩

theorem ascribed_iff (wf : CtxFormed S.R Γ) (openings : Opens F xs E) :
    ATyped S.R Γ (spine (ATm.ascribe F f) xs) E.erase ↔
      (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ F (.head u)) ∧
      ATyped S.R Γ f F.erase ∧ Arguments S.R Γ F xs E := by
  constructor
  · intro typed
    obtain ⟨_,head⟩ := typed_head typed
    obtain ⟨ty,fn,_⟩ := ATm.ascribe_inv facts wf head
    exact ⟨ty,fn,(Opens.inputs facts wf openings (fun h => least_ascription facts wf h) typed).1⟩
  · rintro ⟨⟨_,hu,ty⟩,fn,args⟩
    exact (args.apply facts wf (ATm.ascribe_equal S hu ty fn)).1

/-- Checking the ascribed application establishes typing of the
original application at the requested type, with judgmental equality
between them, regardless of which operands were abstracted. -/
theorem recover [DecidableEq H] (wf : CtxFormed S.R Γ) (route : Proposal F xs E)
    (typed : ATyped S.R Γ (spine (ATm.ascribe F f) xs) E.erase) :
    AEqual S.R Γ (spine (ATm.ascribe F f) xs) (spine f xs) E.erase := by
  obtain ⟨⟨_,hu,ty⟩,fn,args⟩ := (ascribed_iff facts wf route.opens).mp typed
  exact (args.apply facts wf (ATm.ascribe_equal S hu ty fn)).trans
    (args.apply facts wf (AEqual.refl fn)).symm

end Inference

include facts roots heads

theorem preserves (formed : CtxFormed S.R Γ)
    (call : ATyped S.R Γ (spine f (early ++ later)) T) :
    AEqual S.R Γ (spine f (early ++ later)) (cut f early later) T :=
  AEqual.of_steps facts roots heads formed (moves _ _ f early later) call

/-- Neither the head nor the early application is required to synthesize.
The type retained through the square is that of the complete call. -/
theorem square (formed : CtxFormed S.R Γ) (changed : CtxFormed S.R Δ)
    (call : ATyped S.R Γ (spine f (early ++ later)) T)
    {σ : ATm.ASub H n m} (env : ASubstMor S.R Γ Δ σ) :
    AEqual S.R Δ (ATm.subst σ (cut f early later))
      (cut (ATm.subst σ f) (early.map (ATm.subst σ)) (later.map (ATm.subst σ)))
      (subst (fun i => (σ i).erase) T) := by
  have residual := (preserves facts roots heads formed call).2.1
  exact AEqual.of_steps facts roots heads changed (refine _ _ σ f early later)
    (residual.substitute env)

/-- A positive answer of the executable checker supplies all source
premises, including formation of the caller's context. The same judgment
applies after any typed change of the yet unknown inputs. -/
theorem checked [DecidableEq H] [DecidableRel S.R.headEq]
    [∀ h, Decidable (S.R.isUniverse h)] [DecidableRel S.R.cumulative]
    (algebra : CumulativeAlgebra S.R) (declared : DeclaredTypesFormed S.R)
    (choices : ExecutableChecking.HeadChoices S.R)
    (evaluator : ExecutableReduction.Reducer S.R)
    {context : ExecutableWrittenChecking.SourceContext H n} {fuel : Nat}
    (result : ExecutableWrittenChecking.inferSource S facts roots heads algebra declared
      choices evaluator fuel context (spine f (early ++ later)) = some T) :
    context.Formed S.R ∧
    AEqual S.R context.erase (spine f (early ++ later)) (cut f early later) T ∧
    ∀ {k} {target : Ctx H k} (σ : ATm.ASub H n k), CtxFormed S.R target →
      ASubstMor S.R context.erase target σ →
      AEqual S.R target (ATm.subst σ (cut f early later))
        (cut (ATm.subst σ f) (early.map (ATm.subst σ)) (later.map (ATm.subst σ)))
        (subst (fun i => (σ i).erase) T) := by
  obtain ⟨good,typed⟩ := ExecutableWrittenChecking.inferSource_sound S facts roots heads
    algebra declared choices evaluator result
  exact ⟨good, preserves facts roots heads good.erase typed,
    fun _ target env => square facts roots heads good.erase target typed env⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.AppliedSpine
