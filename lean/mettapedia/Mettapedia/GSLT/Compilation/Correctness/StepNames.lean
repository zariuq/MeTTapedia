module

public import Mettapedia.GSLT.Compilation.Correctness.GuardNames
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearch

/-!
# A finite support for asking open questions

The provider fixes the literal names it can distinguish. A rule can
add finitely many literal names of its own. Swapping names anywhere
else carries an entire proof to another proof of the same rule, with
exactly the same premise order, choices and local binding structure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Substitution (freeVars)
open Engine (RelationEnv)

variable (σ : Equiv.Perm String)

def ports : Premise → List String
  | .freshness c => c.varName :: freeVars c.term
  | .relationQuery _ ps => ps.flatMap freeVars
  | .congruence s _ => freeVars s
  | .scopedStep p => freeVars p.source
  | .forAll _ _ p => ports p

/-- This upper bound also counts formal names for which a value may be
unavailable at an occurrence. The fresh opening avoids all of them. -/
def literals (r : RewriteRule) : List String :=
  specNames r ++ r.premises.flatMap ports ++ freeVars r.right

def proof : Witness → Witness
  | .base bs => .base (values σ bs)
  | .premiseStep w z m b => .premiseStep (proof w) (renameFVars σ z) (values σ m) (values σ b)
  | .rule i a ws => .rule i (values σ a) (ws.map fun w => proof w)
  | .forAll ws => .forAll (ws.map fun w => proof w)
termination_by w => sizeOf w

def Carries (E : Setoid Pattern) : Prop :=
  ∀ x y, E.r x y → E.r (renameFVars σ x) (renameFVars σ y)

variable {σ} {E : Setoid Pattern} {l : LanguageDef.Source} {env : RelationEnv}

theorem Fixes.head {p : Premise} {s t : Pattern} (h : Fixes σ (ports p))
    (endpoints : stepEndpoints p = some (s,t)) : Fixes σ (freeVars s) := by
  cases p <;> simp only [stepEndpoints] at endpoints <;> cases endpoints <;> exact h

theorem Carries.tuple (h : Carries σ E) {xs ys} (seen : List.Forall₂ E.r xs ys) :
    List.Forall₂ E.r (xs.map (renameFVars σ)) (ys.map (renameFVars σ)) := by
  induction seen with
  | nil => exact .nil
  | cons head _ tail => exact .cons (h _ _ head) tail

structure Action (σ : Equiv.Perm String) (env : RelationEnv) (l : LanguageDef.Source)
    (E : Setoid Pattern) : Prop where
  provider : Offers σ env
  rewrites : Fixes σ (l.rewrites.flatMap literals)
  equations : Carries σ E

namespace Action

variable (h : Action σ env l E)

include h in
theorem query {f : Frame} {bs result : Bindings} {n : String} {ps : List Pattern}
    (ok : AtFrame σ f) (fixed : Fixes σ (ps.flatMap freeVars))
    (seen : PresentedQuery E env l bs n ps result (some f)) :
    PresentedQuery E env l (values σ bs) n ps (values σ result) (some f) := by
  obtain ⟨tuple,available,shown,view,added,matched,merged⟩ := seen
  refine ⟨_,h.provider.provided fixed available,_,h.equations.tuple view,values σ added,?_,?_⟩
  · simp only [Guard.accept,ok.fields]
    exact List.mem_map.mpr ⟨_,matched,rfl⟩
  · rw [merge_exact,merged,Option.map_some]

mutual
theorem fires (h : Action σ env l E) {s t : Pattern} (w : Witness)
    (valid : StepValid env l s w t (.equational E)) :
    StepValid env l (renameFVars σ s) (proof σ w) (renameFVars σ t) (.equational E) := by
  cases valid with
  | @equationalRule _ _ _ i r initial final ws found matched checked wrote =>
    have fixed : Fixes σ (literals r) := h.rewrites.part (List.mem_of_getElem? found)
    unfold literals at fixed
    obtain ⟨before,result⟩ := fixed.append
    obtain ⟨spec,calls⟩ := before.append
    rw [proof]
    refine .equationalRule found ?_ (premises h spec.start calls ws checked) ?_
    · rw [spec.initial]
      exact List.mem_map.mpr ⟨_,matched,rfl⟩
    · rw [reduct r final spec result,wrote,Option.map_some]
termination_by sizeOf w

theorem premise (h : Action σ env l E) {f : Frame} {a b : Bindings} {p : Premise} (ok : AtFrame σ f)
    (fixed : Fixes σ (ports p)) (w : Witness)
    (valid : PremiseValid env l f a p w b (.equational E)) :
    PremiseValid env l f (values σ a) p (proof σ w) (values σ b) (.equational E) := by
  cases valid with
  | equationalFreshness yes =>
    rw [proof]
    apply Inputs.PremiseValid.equationalFreshness
    rw [Inputs.scope,Guard.read_fresh,Fixes.fresh fixed]
    exact List.mem_map.mpr ⟨_,yes,rfl⟩
  | equationalQuery seen =>
    rw [proof]
    exact .equationalQuery (h.query ok fixed seen)
  | @equationalStep _ _ _ matched _ _ source target actual first last candidate child ends moved pre step post accepted merged =>
    obtain ⟨shown,view,output⟩ := accepted
    have read := fixed.head ends
    rw [proof]
    refine .equationalStep ends ?_ (h.equations _ _ pre) (fires h child step) (h.equations _ _ post)
      ⟨_,h.equations _ _ view,?_⟩ ?_
    · rw [read.ask,moved,Option.map_some]
    · rw [enter, ok.outputs]
      exact List.mem_map.mpr ⟨_,output,rfl⟩
    · rw [resolve,merged,Option.map_some]
  | @equationalForAll _ _ _ collection parameter body kind _ _ captured checks =>
    rw [ports] at fixed
    rw [proof]
    refine .equationalForAll (kind := kind) ?_ (members h (ok.member collection parameter body) fixed _ checks)
    rw [lookup,captured,Option.map_some,renameFVars]
termination_by sizeOf w

theorem premises (h : Action σ env l E) {f : Frame} {a b : Bindings} {ps : List Premise} (ok : AtFrame σ f)
    (fixed : Fixes σ (ps.flatMap ports)) (ws : List Witness)
    (valid : PremisesValid env l f a ps ws b (.equational E)) :
    PremisesValid env l f (values σ a) ps (ws.map (proof σ)) (values σ b) (.equational E) := by
  cases valid with
  | equationalNil => exact .equationalNil _
  | equationalCons head tail =>
    rw [List.flatMap_cons] at fixed
    exact .equationalCons (premise h ok fixed.append.1 _ head)
      (premises h ok.next fixed.append.2 _ tail)
termination_by sizeOf ws

theorem members (h : Action σ env l E) {f : Frame} {a : Bindings} {x : String} {p : Premise} {xs : List Pattern}
    (ok : AtFrame σ f) (fixed : Fixes σ (ports p)) (ws : List Witness)
    (valid : ForAllValid env l f a x p xs ws (.equational E)) :
    ForAllValid env l f (values σ a) x p (xs.map (renameFVars σ)) (ws.map (proof σ)) (.equational E) := by
  cases valid with
  | equationalNil => exact .equationalNil
  | equationalCons head tail =>
    rw [List.map_cons,List.map_cons]
    have moved := premise h ok fixed _ head
    rw [← localValue] at moved
    exact .equationalCons moved (members h ok fixed _ tail)
termination_by sizeOf ws
end

end Action

theorem base (σ : Equiv.Perm String) : Carries σ ⊥ :=
  fun _ _ h => congrArg (renameFVars σ) h

/-- The selected rule position and proof alternatives are retained even
when several rules yield the same pair of endpoints. -/
theorem step {s t : Pattern} {w : Witness}
    (service : Offers σ env) (rules : Fixes σ (l.rewrites.flatMap literals))
    (valid : StepValid env l s w t) :
    StepValid env l (renameFVars σ s) (proof σ w) (renameFVars σ t) := by
  have act : Action σ env l ⊥ := ⟨service,rules,base σ⟩
  exact stepValid_presentation_of_equational (fun _ _ => Iff.rfl) _
    (act.fires _ (stepValid_equational_of_presentation ⊥ _ valid))

#print axioms Action.fires
#print axioms step


/-- The extra information needed about an external relation is precisely
how it responds away from its own finitely many literal names. -/
def ProviderSupport (env : RelationEnv) (xs : List String) : Prop :=
  ∀ a b, a ∉ xs → b ∉ xs → Offers (Equiv.swap a b) env

theorem provider_empty : ProviderSupport RelationEnv.empty [] :=
  fun _ _ _ _ => empty _

theorem swap_avoids {a b : String} {xs : List String} (ha : a ∉ xs) (hb : b ∉ xs) :
    Fixes (Equiv.swap a b) xs := by
  intro x hx
  rw [Equiv.swap_apply_def,ite_eq_right (by rintro rfl; contradiction),ite_eq_right (by rintro rfl; contradiction)]

theorem swapped {a b : String} (x : Pattern) :
    renameFVars (Control.swapName a b) x = renameFVars (Equiv.swap a b) x := by
  have same : Control.swapName a b = ⇑(Equiv.swap a b) := by
    funext y
    rw [Control.swapName,Equiv.swap_apply_def]
  rw [same]

theorem supported {xs : List String} (service : ProviderSupport env xs) (l : LanguageDef.Source) :
    Control.SupportedBy (xs ++ l.rewrites.flatMap literals) (Step env l) := by
  rintro a b ha hb s t ⟨w,ok⟩
  rw [swapped,swapped]
  have fixed := (swap_avoids ha hb).append.2
  have allowed := service a b (fun m => ha (List.mem_append_left _ m))
    (fun m => hb (List.mem_append_left _ m))
  exact ⟨_,step allowed fixed ok⟩

/-- This guide uses the module and provider, with the places the
language actually declares. The proof of equivariance is derived. -/
def guide (A : AuthoredStages.Stage) (policy : A.reading = .presentation)
    (locations : A.places.Equivariant) (xs : List String) (service : ProviderSupport A.provider xs) :
    AuthoredStages.Stage.Guide A where
  literals := xs ++ A.definition.rewrites.flatMap literals
  supported := .inr ⟨locations,by
    simp only [AuthoredStages.Stage.root,policy,ScopedContexts.policy]
    exact supported service A.definition⟩

#print axioms supported
#print axioms guide

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
