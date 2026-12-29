module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.EtaExpansion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenDomains
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorSystemDevelopment

/-!
# Specializing a written function before all inputs are known

Only contract the lambdas at the supplied prefix. In particular a
computation mentioned in a result type is not normalized by taking
a prefix. Instantiating a free variable can expose a new lambda:
substitution commutes with the prefix operation by directed beta
steps, not in general by literal equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenPrefix

variable {H : Type} {n m : Nat}

def feed (f a : ATm H n) : ATm H n :=
  match f with
  | .lamBare body | .lamTyped _ body => ATm.inst0 a body
  | g => .app g a

def specialize (f : ATm H n) (xs : List (ATm H n)) := xs.foldl feed f

def spine (f : ATm H n) (xs : List (ATm H n)) := xs.foldl ATm.app f

theorem append (f : ATm H n) (xs ys : List (ATm H n)) :
    specialize f (xs ++ ys) = specialize (specialize f xs) ys := by
  simp [specialize]

theorem retained (f a : ATm H n) (xs : List (ATm H n)) :
    specialize (.app f a) xs = spine (.app f a) xs := by
  induction xs generalizing f a with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

variable (root : RootComputation H) (headEq : H → H → Prop)

theorem contract (f : ATm H n) (xs : List (ATm H n)) :
    ATm.Steps root headEq (spine f xs) (specialize f xs) := by
  induction xs generalizing f with
  | nil => exact .refl
  | cons a xs ih =>
    have step : ATm.Steps root headEq (.app f a) (feed f a) := by
      cases f <;> try exact .refl
      · exact Relation.ReflTransGen.single (.betaBare _ _)
      · exact Relation.ReflTransGen.single (.betaTyped _ _ _)
    have lift {g h : ATm H n} (move : ATm.Steps root headEq g h) (ys : List (ATm H n)) :
        ATm.Steps root headEq (spine g ys) (spine h ys) := by
      induction ys generalizing g h with
      | nil => exact move
      | cons x _ next =>
        unfold ATm.Steps at move
        exact next (move.lift (fun t => ATm.app t x) (fun _ _ s => ATm.Step.congAppFun s))
    exact (lift step xs).trans (ih _)

theorem subst_spine (σ : ATm.ASub H n m) (f : ATm H n) (xs : List (ATm H n)) :
    ATm.subst σ (spine f xs) = spine (ATm.subst σ f) (xs.map (ATm.subst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- Every newly visible contraction is on the path from the retained
prefix after substitution to the prefix evaluated with the new input. -/
theorem refine_steps (σ : ATm.ASub H n m) (f : ATm H n) (xs : List (ATm H n)) :
    ATm.Steps root headEq (ATm.subst σ (specialize f xs))
      (specialize (ATm.subst σ f) (xs.map (ATm.subst σ))) := by
  induction xs generalizing f with
  | nil => exact .refl
  | cons a xs ih =>
    change ATm.Steps _ _ (ATm.subst σ (specialize (feed f a) xs))
      (specialize (feed (ATm.subst σ f) (ATm.subst σ a)) (xs.map (ATm.subst σ)))
    have stuck (e : feed f a = .app f a) :
        ATm.Steps root headEq (ATm.subst σ (specialize (feed f a) xs))
          (specialize (feed (ATm.subst σ f) (ATm.subst σ a)) (xs.map (ATm.subst σ))) := by
      rw [e, retained, subst_spine]
      exact contract root headEq _ (ATm.subst σ a :: xs.map (ATm.subst σ))
    cases f <;> try exact stuck rfl
    all_goals
      simp only [feed, ATm.subst, ← ATm.subst_inst0]
      exact ih _


/-! ## Supplying trailing arguments at an expected product -/

/-- Count only the visible binders and never introduce more than the
number of unfilled slots. An open codomain can reveal more later. -/
def slots : {n : Nat} → Nat → Tm H n → Nat
  | _, k+1, .pi _ B => slots k B + 1
  | _, _, _ => 0

def expand : {n : Nat} → Nat → ATm H n → ATm H n
  | _, 0, f => f
  | _, k+1, f => .lamBare (expand k (.app (ATm.rename wk f) (.var 0)))

theorem subst_expand (σ : ATm.ASub H n m) (k : Nat) (f : ATm H n) :
    ATm.subst σ (expand k f) = expand k (ATm.subst σ f) := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    simp only [expand, ATm.subst, ih, ATm.subst_liftSub_wk]
    rfl

/-- Supplying any initial segment of the new arguments leaves exactly
the remaining binders. Even the annotations on the old arguments are
unchanged. No computation in the original function is needed. -/
theorem supply_expand (f : ATm H n) (xs : List (ATm H n)) (k : Nat) :
    specialize (expand (k + xs.length) f) xs = expand k (spine f xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change specialize (ATm.inst0 x (expand (k + xs.length) (.app (ATm.rename wk f) (.var 0)))) xs =
      expand k (spine (.app f x) xs)
    have one : ATm.inst0 x (.app (ATm.rename wk f) (.var 0)) = .app f x := by
      change ATm.app (ATm.inst0 x (ATm.rename wk f)) x = _
      rw [ATm.inst0_rename_wk]
    unfold ATm.inst0 at one ⊢
    rw [subst_expand, one]
    exact ih _

/-- The expected type can depend both on surrounding variables and
on the missing arguments. Expand an already resolved prefix at this
type without losing its written domains. -/
theorem expand_equal {R : Rules H} {Γ : Ctx H n} {T : Tm H n} {f : ATm H n}
    (k : Nat) (formed : IsType R Γ T) (fn : ATyped R Γ f T) :
    AEqual R Γ f (expand (slots k T) f) T := by
  induction k generalizing n with
  | zero => exact .refl fn
  | succ k ih =>
    cases T <;> try exact .refl fn
    rename_i A B
    obtain ⟨_,hu,pi⟩ := formed
    obtain ⟨_,v,_,_,_,cod,hv,_,_⟩ := pi.generation
    have lifted : ATyped R (.snoc Γ A) (ATm.rename wk f)
        (.pi (Presentation.rename wk A) (Presentation.rename (liftRen wk) B)) := fn.weaken
    have body := ATyped.appElim lifted (.var 0)
    rw [ATm.erase,inst0_var_rename_liftRen_wk] at body
    have under := ih ⟨v,hv,cod⟩ body
    refine ⟨fn,.lamBare pi hu under.2.1,?_⟩
    refine .trans (eta_expansion pi hu fn.erase) (.lamCong pi hu ?_)
    simpa only [ATm.erase,ATm.erase_rename] using under.2.2

/-- Omitting binders on either side neither creates nor destroys an
equation between two resolved and independently typed prefixes. -/
theorem expand_iff {R : Rules H} {Γ : Ctx H n} {T : Tm H n} {f g : ATm H n}
    (k j : Nat) (formed : IsType R Γ T) (left : ATyped R Γ f T) (right : ATyped R Γ g T) :
    AEqual R Γ (expand (slots k T) f) (expand (slots j T) g) T ↔ AEqual R Γ f g T := by
  have a := expand_equal k formed left
  have b := expand_equal j formed right
  exact ⟨fun h => a.trans (h.trans b.symm),fun h => a.symm.trans (h.trans b)⟩

def lambda : ATm H n → Bool
  | .lamBare _ | .lamTyped _ _ => true
  | _ => false

private theorem atomic (σ : Sub H n m) (atoms : ∀ i, ConstructorSystem.nodeCount (σ i) = 1)
    (t : Tm H n) : ConstructorSystem.nodeCount (subst σ t) = ConstructorSystem.nodeCount t := by
  induction t generalizing m with
  | var i => exact atoms i
  | pi _ _ l r | sigma _ _ l r =>
    simp only [subst, ConstructorSystem.nodeCount, l σ atoms]
    congr 2
    exact r (liftSub σ) (fun i => Fin.cases rfl
      (fun j => (ConstructorSystem.nodeCount_rename wk (σ j)).trans (atoms j)) i)
  | lam _ ih =>
    simp only [subst, ConstructorSystem.nodeCount]
    rw [ih (liftSub σ) (fun i => Fin.cases rfl
      (fun j => (ConstructorSystem.nodeCount_rename wk (σ j)).trans (atoms j)) i)]
  | _ => simp_all [subst, ConstructorSystem.nodeCount]

private theorem contracts_atom {f : ATm H m} (k : DeclName)
    (fixed : ATm.app f (.const k) = feed f (.const k)) : lambda f = false := by
  have preserve (t : Tm H (m+1)) :
      ConstructorSystem.nodeCount (inst0 (.const k) t) = ConstructorSystem.nodeCount t :=
    atomic _ (fun i => Fin.cases rfl (fun _ => rfl) i) t
  have size := congrArg (fun u => ConstructorSystem.nodeCount (ATm.erase u)) fixed
  cases f <;> try rfl
  all_goals
    simp only [feed, ATm.erase_inst0, ATm.erase, preserve, ConstructorSystem.nodeCount] at size
    omega

/-- Renamings are a special case. For arbitrary substitutions, testing
one application to an atom at each free variable already suffices. -/
theorem literal_iff (σ : ATm.ASub H n m) :
    (∀ f xs, ATm.subst σ (specialize f xs) =
      specialize (ATm.subst σ f) (xs.map (ATm.subst σ))) ↔
    ∀ i, lambda (σ i) = false := by
  constructor
  · intro every i
    exact contracts_atom `probe (every (.var i) [.const `probe])
  · intro quiet f xs
    induction xs generalizing f with
    | nil => rfl
    | cons a xs ih =>
      have same : ATm.subst σ (feed f a) = feed (ATm.subst σ f) (ATm.subst σ a) := by
        cases f with
        | var i =>
          have h := quiet i
          change ATm.app (σ i) _ = feed (σ i) _
          generalize σ i = g at h ⊢
          cases g <;> first | rfl | contradiction
        | lamBare | lamTyped => exact ATm.subst_inst0 _ _ _
        | _ => rfl
      have moved := ih (feed f a)
      rw [same] at moved
      exact moved


inductive Arguments (R : Rules H) (Γ : Ctx H n) :
    ATm H n → List (ATm H n) → ATm H n → Prop where
  | nil (T) : Arguments R Γ T [] T
  | cons {A x : ATm H n} {B : ATm H (n+1)} {xs T} :
      ATyped R Γ x A.erase → Arguments R Γ (ATm.inst0 x B) xs T →
      Arguments R Γ (.pi A B) (x :: xs) T

open Mettapedia.TypeTheory.UniverseLevel

variable {L : Type} [LevelOrder L] {S : Setting H L}
    {Γ : Ctx H n} {Δ : Ctx H m} {f : ATm H n}

theorem one (facts : FormFacts S.R S.roles) (wf : CtxFormed S.R Γ) {a : ATm H n} {T : Tm H n}
    (call : ATyped S.R Γ (.app f a) T) : AEqual S.R Γ (.app f a) (feed f a) T := by
  cases f <;> try exact AEqual.refl call
  · refine ⟨call, ATyped.betaBare_preserve facts wf call, ?_⟩
    rw [feed, ATm.erase_inst0]
    exact (Typed.beta_preserve facts wf call.erase).2
  · refine ⟨call, ATyped.betaTyped_preserve facts wf call, ?_⟩
    rw [feed, ATm.erase_inst0]
    exact (Typed.beta_preserve facts wf call.erase).2


variable {A T : ATm H n} {xs : List (ATm H n)}

/-- Comparing with ordinary application checks each argument before
substitution, even if the body contains no occurrence of that slot. -/
theorem Arguments.apply (facts : FormFacts S.R S.roles) (wf : CtxFormed S.R Γ)
    (args : Arguments S.R Γ A xs T) {g : ATm H n} (functions : AEqual S.R Γ f g A.erase) :
    AEqual S.R Γ (spine f xs) (specialize g xs) T.erase := by
  induction args generalizing f g with
  | nil => exact functions
  | @cons B x C ys U given _ ih =>
    have use : AEqual S.R Γ (.app f x) (.app g x) (ATm.inst0 x C).erase := by
      rw [ATm.erase_inst0]
      exact ⟨.appElim functions.1 given, .appElim functions.2.1 given,
        .appCong functions.2.2 (.refl given.erase)⟩
    exact ih (use.trans (one facts wf use.2.1))

theorem Arguments.substitute {σ : ATm.ASub H n m} {R : Rules H}
    (args : Arguments R Γ A xs T) (env : ASubstMor R Γ Δ σ) :
    Arguments R Δ (ATm.subst σ A) (xs.map (ATm.subst σ)) (ATm.subst σ T) := by
  induction args with
  | nil => exact .nil _
  | cons h _ ih =>
    apply Arguments.cons
    · rw [ATm.erase_subst]; exact h.substitute env
    · rwa [ATm.subst_inst0] at ih

/-- The two paths around the refinement square are judgmentally equal
at the substituted result type. Only beta preservation is needed. -/
theorem typed_square (facts : FormFacts S.R S.roles)
    (source : CtxFormed S.R Γ) (target : CtxFormed S.R Δ)
    (fn : ATyped S.R Γ f A.erase) (args : Arguments S.R Γ A xs T)
    {σ : ATm.ASub H n m} (env : ASubstMor S.R Γ Δ σ) :
    AEqual S.R Δ (ATm.subst σ (specialize f xs))
      (specialize (ATm.subst σ f) (xs.map (ATm.subst σ))) (ATm.subst σ T).erase := by
  have before := args.apply facts source (.refl fn)
  have f' : ATyped S.R Δ (ATm.subst σ f) (ATm.subst σ A).erase := by
    rw [ATm.erase_subst]; exact fn.substitute env
  have after := (args.substitute env).apply facts target (.refl f')
  refine AEqual.trans ?_ after
  rw [← subst_spine, ATm.erase_subst]
  refine ⟨before.2.1.substitute env, before.1.substitute env, ?_⟩
  rw [ATm.erase_subst, ATm.erase_subst]
  exact .symm (before.2.2.substitute env.erase)


/-- Renaming does not expose a redex at any head variable. -/
theorem rename (ρ : Ren n m) (g : ATm H n) (ys : List (ATm H n)) :
    ATm.rename ρ (specialize g ys) =
      specialize (ATm.rename ρ g) (ys.map (ATm.rename ρ)) := by
  let σ : ATm.ASub H n m := fun i => .var (ρ i)
  have exactSub := (literal_iff σ).mpr (by intro i; rfl) g ys
  have move : ATm.subst σ = ATm.rename ρ := by
    funext y
    have e := ATm.subst_rename (ATm.ids (Head := H)) ρ y
    rw [ATm.subst_ids] at e
    exact e.symm
  rwa [move] at exactSub

theorem delayed_identity (d : H) :
    let σ : ATm.ASub H 1 0 := fun _ => .lamTyped (.head d) (.var 0)
    let x : ATm H 1 := .var 0
    let a : ATm H 1 := .const `arg
    ATm.subst σ (specialize x [a]) ≠ specialize (ATm.subst σ x) [ATm.subst σ a] ∧
    specialize (ATm.subst σ x) [ATm.subst σ a] = .const `arg := by
  exact ⟨by intro h; contradiction, rfl⟩


end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenPrefix
