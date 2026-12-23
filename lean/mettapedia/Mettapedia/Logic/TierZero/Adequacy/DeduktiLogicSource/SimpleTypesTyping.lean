module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesTheory
public import Mettapedia.GSLT.Dedukti.StepScope

/-!
# Typing in simple type theory

What the nine constants and the four rewrite rules of `simpleTypes` give, in the form in which it is used: a typing
for each constant applied to its arguments, and a conversion for each rule. The conversions hold in every theory that
has the rule. `cover` makes the test for normal terms of the library available. `scoped_of_typing` says that in a
context in scope typed terms and their types are in scope; it holds for every theory whose declared types are closed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst subst0 ctxLookup)
open Mettapedia.GSLT
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.Relation (IsNormal)
open Calculus

variable {Γ : Ctx} {a b p q A t : LF.Term}

/-! ## The constants applied -/

theorem set_typed : LambdaPiModulo simpleTypes Γ set (.srt .type) := .con rfl

theorem el_typed (h : LambdaPiModulo simpleTypes Γ a set) : LambdaPiModulo simpleTypes Γ (el a) (.srt .type) :=
  .app (.con (type := .pi set (.srt .type)) rfl) h

theorem prop_typed : LambdaPiModulo simpleTypes Γ prop (.srt .type) := .con rfl

theorem prf_typed (h : LambdaPiModulo simpleTypes Γ p prop) : LambdaPiModulo simpleTypes Γ (prf p) (.srt .type) :=
  .app (.con (type := .pi prop (.srt .type)) rfl) h

theorem imp_typed (h : LambdaPiModulo simpleTypes Γ p prop) (k : LambdaPiModulo simpleTypes Γ q prop) :
    LambdaPiModulo simpleTypes Γ (imp p q) prop :=
  .app (.app (.con (type := .pi prop (.pi prop prop)) rfl) h) k

theorem all_typed (h : LambdaPiModulo simpleTypes Γ a set) (k : LambdaPiModulo simpleTypes Γ p (.pi (el a) prop)) :
    LambdaPiModulo simpleTypes Γ (all a p) prop :=
  .app (.app (.con (type := .pi set (.pi (.pi (el (.var 0)) prop) prop)) rfl) h) k

theorem i_typed : LambdaPiModulo simpleTypes Γ i set := .con rfl

theorem o_typed : LambdaPiModulo simpleTypes Γ o set := .con rfl

theorem arr_typed (h : LambdaPiModulo simpleTypes Γ a set) (k : LambdaPiModulo simpleTypes Γ b set) :
    LambdaPiModulo simpleTypes Γ (arr a b) set :=
  .app (.app (.con (type := .pi set (.pi set set)) rfl) h) k

/-! ## The rules as conversions -/

section
variable {Θ : Theory}

/-- `Prf (p ⇒ q)` is `Prf p → Prf q`. -/
theorem prf_imp (member : Θ.rule impRule) (p q : LF.Term) :
    Conv Θ (prf (imp p q)) (.pi (prf p) (prf (lift 1 0 q))) := by
  have h := Conv.rule member fun i => if i = 0 then q else p
  simpa [impRule, prf, imp, inst, instantiate, Mettapedia.GSLT.Dedukti.lift_zero] using h

/-- `Prf (∀ a p)` is `Πz:El a. Prf (p z)`. -/
theorem prf_all (member : Θ.rule allRule) (a p : LF.Term) :
    Conv Θ (prf (all a p)) (.pi (el a) (prf (.app (lift 1 0 p) (.var 0)))) := by
  have h := Conv.rule member fun i => if i = 0 then p else a
  simpa [allRule, prf, all, el, inst, instantiate, Mettapedia.GSLT.Dedukti.lift_zero] using h

/-- For a predicate that is written as an abstraction, `Prf (∀ a (λz:A. p))` is `Πz:El a. Prf p`. -/
theorem prf_all_lam (member : Θ.rule allRule) (a A p : LF.Term) :
    Conv Θ (prf (all a (.lam A p))) (.pi (el a) (prf p)) := by
  have contracted : Conv Θ (.app (.lam (lift 1 0 A) (lift 1 1 p)) (.var 0)) p := by
    have h := Conv.beta (theory := Θ) (lift 1 0 A) (lift 1 1 p) (.var 0)
    rwa [subst0_var_lift] at h
  exact .trans _ _ _ (prf_all member a (.lam A p)) (Conv.pi (.refl _) (Conv.app (.refl _) contracted))

/-- `El o` is `Prop`. -/
theorem el_o (member : Θ.rule oRule) : Conv Θ (el o) prop := Conv.rule member fun _ => prop

/-- `El (a ⤳ b)` is `El a → El b`. -/
theorem el_arr (member : Θ.rule arrRule) (a b : LF.Term) :
    Conv Θ (el (arr a b)) (.pi (el a) (el (lift 1 0 b))) := by
  have h := Conv.rule member fun i => if i = 0 then b else a
  simpa [arrRule, arr, el, inst, instantiate, Mettapedia.GSLT.Dedukti.lift_zero] using h

end

theorem impRule_mem : simpleTypes.rule impRule := by simp [simpleTypes, Theory.ofSig, rewriteRules]
theorem allRule_mem : simpleTypes.rule allRule := by simp [simpleTypes, Theory.ofSig, rewriteRules]
theorem oRule_mem : simpleTypes.rule oRule := by simp [simpleTypes, Theory.ofSig, rewriteRules]
theorem arrRule_mem : simpleTypes.rule arrRule := by simp [simpleTypes, Theory.ofSig, rewriteRules]

/-- A quantified formula whose predicate is an abstraction over a type `A` that is `El a`. -/
theorem all_lam_typed (h : LambdaPiModulo simpleTypes Γ a set) (domain : LambdaPiModulo simpleTypes Γ A (.srt .type))
    (same : Conv simpleTypes A (el a)) (k : LambdaPiModulo simpleTypes (A :: Γ) p prop) :
    LambdaPiModulo simpleTypes Γ (all a (.lam A p)) prop :=
  all_typed h (.conv (.lam domain prop_typed arrow_rule k) (Conv.pi same (.refl _))
    (.pi (el_typed h) prop_typed arrow_rule))

/-! ## Normal terms -/

/-- What the test for normal terms has to know: there are no definitions, and these are the rules. -/
def cover : simpleTypes.Cover := Theory.coverOfRules declarations rewriteRules undefined

theorem prop_normal : IsNormal (Dedukti.Step simpleTypes) prop := normal_of_normalTest cover prop (by decide)

/-- `El i` is not a redex: the individuals have no rewrite rule. -/
theorem el_i_normal : IsNormal (Dedukti.Step simpleTypes) (el i) := normal_of_normalTest cover (el i) (by decide)

theorem prf_var_normal (i : Nat) : IsNormal (Dedukti.Step simpleTypes) (prf (.var i)) :=
  normal_of_normalTest cover (prf (.var i)) rfl

/-! ## Typed terms are in scope -/

theorem inScope_get : ∀ {Δ : Ctx}, InScope Δ → ∀ {i : Nat} {B : LF.Term}, Δ[i]? = some B →
    LF.WellScoped (Δ.length - (i + 1)) B
  | [], _, _, _, found => by cases found
  | _ :: _, context, 0, _, found => by
    cases found
    exact context.1
  | _ :: Δ, context, i + 1, _, found => by
    have h := inScope_get (Δ := Δ) context.2 (i := i) found
    rwa [List.length_cons, Nat.add_sub_add_right]

/-- **Typed terms are in scope**, and so are their types, in a context that is in scope. -/
theorem scoped_of_typing {Θ : Theory} (types : Θ.ClosedTypes) {Δ : Ctx} {t A : LF.Term}
    (typing : LambdaPiModulo Θ Δ t A) : InScope Δ → LF.WellScoped Δ.length t ∧ LF.WellScoped Δ.length A := by
  induction typing with
  | sort _ => exact fun _ => ⟨.srt, .srt⟩
  | @var Δ i B found =>
    intro context
    rw [ctxLookup_eq_getElem?] at found
    obtain ⟨B', at_, rfl⟩ := Option.map_eq_some_iff.mp found
    have bound : i < Δ.length := (List.getElem?_eq_some_iff.mp at_).1
    refine ⟨.var bound, ?_⟩
    have h := wellScoped_lift (inScope_get context at_) (i + 1) 0
    rwa [Nat.sub_add_cancel bound] at h
  | con found => exact fun _ => ⟨.con, (types _ _ found).mono (Nat.zero_le _)⟩
  | pi _ _ _ domain body =>
    intro context
    have inDomain := (domain context).1
    exact ⟨.pi inDomain (body ⟨inDomain, context⟩).1, .srt⟩
  | lam _ _ _ _ domain _ body =>
    intro context
    have inDomain := (domain context).1
    have inBody := body ⟨inDomain, context⟩
    exact ⟨.lam inDomain inBody.1, .pi inDomain inBody.2⟩
  | app _ _ function argument =>
    intro context
    have inFunction := function context
    have inArgument := argument context
    cases inFunction.2 with
    | pi _ body => exact ⟨.app inFunction.1 inArgument.1, wellScoped_subst body (Nat.zero_le _) inArgument.1⟩
  | conv _ _ _ term target => exact fun context => ⟨(term context).1, (target context).1⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
