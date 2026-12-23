module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesTyping
public import Mettapedia.GSLT.Dedukti.HOLHubProofs

/-!
# The proofs of simple type theory as terms of `simpleTypes`

The library has simple type theory as a logic of its own: typed terms (`HOL.Term`) and natural deduction for `⇒` and
`∀` with conversion (`HOL.ProofSyntaxModulo`). It also has a theorem that compiles its proofs into terms of any theory
of the λΠ-calculus modulo rewriting that declares the types, the connectives and the proofs in the expected way
(`HOLHub.ProofHub.compile_typed`). This file applies that theorem to `simpleTypes`:

* `term_typed`: a term of the simple type `σ` is a term of type `El σ`;
* `proof_typed`: a proof of `φ` from hypotheses is a term of type `Prf φ`, in a context that has a variable of type
  `Prf δ` for each hypothesis `δ` and a variable of type `El σ` for each free variable of type `σ`.

The simple types are the ones that `simpleTypes` has: `i` for the individuals, `o`, and the types of functions. There
are no constants; free variables take their place.

The library expects two things that `simpleTypes` does not have: names for `⊤ ⊥ ∧ ∨ ¬ = ∃`, and declared types that are
written with `El`, such as `El (o ⤳ o ⤳ o)` for `⇒` in place of `Prop → Prop → Prop`. So the theorem is applied to
`extended`, which has these names and types and the rewrite rules of `simpleTypes`. Then `definitions` replaces the
seven names by their usual definitions with `⇒` and `∀` (`truth`, …, `existence`). This keeps conversions and types
(`definitions_respects`, `definitions_typed`), so the result is a statement about `simpleTypes` alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.Logic
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst subst0)
open Mettapedia.GSLT.Dedukti hiding Step
open Mettapedia.GSLT.Dedukti.HOLHub (Encoding Symbol varIndex Declares ProofHub Layout compile)
open Calculus

/-! ## The seven further connectives, by their definitions -/

/-- `⊤` is `∀p. p ⇒ p`. -/
def truth : LF.Term := all o (.lam prop (imp (.var 0) (.var 0)))
/-- `⊥` is `∀p. p`. -/
def falsity : LF.Term := all o (.lam prop (.var 0))
/-- `p ∧ q` is `∀r. (p ⇒ q ⇒ r) ⇒ r`. -/
def conjunction : LF.Term :=
  .lam prop (.lam prop (all o (.lam prop (imp (imp (.var 2) (imp (.var 1) (.var 0))) (.var 0)))))
/-- `p ∨ q` is `∀r. (p ⇒ r) ⇒ (q ⇒ r) ⇒ r`. -/
def disjunction : LF.Term :=
  .lam prop (.lam prop (all o (.lam prop
    (imp (imp (.var 2) (.var 0)) (imp (imp (.var 1) (.var 0)) (.var 0))))))
/-- `¬ p` is `p ⇒ ⊥`. -/
def negation : LF.Term := .lam prop (imp (.var 0) falsity)
/-- `x = y` at the type `a` is `∀P:a ⤳ o. P x ⇒ P y`. -/
def equality : LF.Term :=
  .lam set (.lam (el (.var 0)) (.lam (el (.var 1)) (all (arr (.var 2) o)
    (.lam (.pi (el (.var 2)) prop) (imp (.app (.var 0) (.var 2)) (.app (.var 0) (.var 1)))))))
/-- `∃x:a. P x` is `∀r. (∀x:a. P x ⇒ r) ⇒ r`. -/
def existence : LF.Term :=
  .lam set (.lam (.pi (el (.var 0)) prop) (all o (.lam prop
    (imp (all (.var 2) (.lam (el (.var 2)) (imp (.app (.var 2) (.var 0)) (.var 1)))) (.var 0)))))

section
variable {Γ : Ctx} {a b : LF.Term}

theorem o_prop : Conv simpleTypes prop (el o) := .symm _ _ (el_o oRule_mem)

theorem truth_typed : LambdaPiModulo simpleTypes Γ truth prop :=
  all_lam_typed o_typed prop_typed o_prop (imp_typed (.var rfl) (.var rfl))

theorem falsity_typed : LambdaPiModulo simpleTypes Γ falsity prop :=
  all_lam_typed o_typed prop_typed o_prop (.var rfl)

theorem conjunction_typed : LambdaPiModulo simpleTypes Γ conjunction (.pi prop (.pi prop prop)) :=
  .lam prop_typed (.pi prop_typed prop_typed arrow_rule) arrow_rule (.lam prop_typed prop_typed arrow_rule
    (all_lam_typed o_typed prop_typed o_prop
      (imp_typed (imp_typed (.var rfl) (imp_typed (.var rfl) (.var rfl))) (.var rfl))))

theorem disjunction_typed : LambdaPiModulo simpleTypes Γ disjunction (.pi prop (.pi prop prop)) :=
  .lam prop_typed (.pi prop_typed prop_typed arrow_rule) arrow_rule (.lam prop_typed prop_typed arrow_rule
    (all_lam_typed o_typed prop_typed o_prop
      (imp_typed (imp_typed (.var rfl) (.var rfl)) (imp_typed (imp_typed (.var rfl) (.var rfl)) (.var rfl)))))

theorem negation_typed : LambdaPiModulo simpleTypes Γ negation (.pi prop prop) :=
  .lam prop_typed prop_typed arrow_rule (imp_typed (.var rfl) falsity_typed)

theorem equality_typed :
    LambdaPiModulo simpleTypes Γ equality (.pi set (.pi (el (.var 0)) (.pi (el (.var 1)) prop))) := by
  refine .lam set_typed (.pi (el_typed (.var rfl)) (.pi (el_typed (.var rfl)) prop_typed arrow_rule) arrow_rule)
    arrow_rule (.lam (el_typed (.var rfl)) (.pi (el_typed (.var rfl)) prop_typed arrow_rule) arrow_rule
      (.lam (el_typed (.var rfl)) prop_typed arrow_rule (all_lam_typed (arr_typed (.var rfl) o_typed)
        (.pi (el_typed (.var rfl)) prop_typed arrow_rule) ?_ (imp_typed ?_ ?_))))
  · exact .symm _ _ (.trans _ _ _ (el_arr arrRule_mem (.var 2) o) (Conv.pi (.refl _) (el_o oRule_mem)))
  · exact .app (domain := el (.var 3)) (bodyType := prop) (.var rfl) (.var rfl)
  · exact .app (domain := el (.var 3)) (bodyType := prop) (.var rfl) (.var rfl)

theorem existence_typed :
    LambdaPiModulo simpleTypes Γ existence (.pi set (.pi (.pi (el (.var 0)) prop) prop)) := by
  have family {Δ : Ctx} {i : Nat} (h : LambdaPiModulo simpleTypes Δ (.var i) set) :
      LambdaPiModulo simpleTypes Δ (.pi (el (.var i)) prop) (.srt .type) := .pi (el_typed h) prop_typed arrow_rule
  refine .lam set_typed (.pi (family (.var rfl)) prop_typed arrow_rule) arrow_rule
    (.lam (family (.var rfl)) prop_typed arrow_rule (all_lam_typed o_typed prop_typed o_prop
      (imp_typed (all_lam_typed (.var rfl) (el_typed (.var rfl)) (.refl _) (imp_typed ?_ (.var rfl))) (.var rfl))))
  exact .app (domain := el (.var 3)) (bodyType := prop) (.var rfl) (.var rfl)

/-- `El (a ⤳ b)` for types `a` and `b` that are read as `A` and `B`. -/
theorem el_arr_conv {A B : LF.Term} (left : Conv simpleTypes (el a) A) (right : Conv simpleTypes (el (lift 1 0 b)) B) :
    Conv simpleTypes (el (arr a b)) (.pi A B) :=
  .trans _ _ _ (el_arr arrRule_mem a b) (Conv.pi left right)

end

/-! ## The names of the encoding -/

/-- There are no constants. The simple types are built over one base type, for the individuals. -/
abbrev NoConstant : HOL.Ty Unit → Type := fun _ => Empty

/-- The name of each symbol. The first five are declared by `simpleTypes`, the others stand for the definitions. -/
def spelling : Symbol Unit NoConstant → String
  | .sort _ => "i"
  | .bool => "o"
  | .arrow => "arr"
  | .imp => "imp"
  | .all => "all"
  | .top => "⊤"
  | .bot => "⊥"
  | .and => "∧"
  | .or => "∨"
  | .not => "¬"
  | .eq => "="
  | .ex => "∃"

theorem spelling_injective : Function.Injective spelling := by
  intro s s' same
  cases s with
  | const c => exact Empty.elim c
  | _ =>
    cases s' with
    | const c => exact Empty.elim c
    | _ => first | rfl | exact absurd same (by simp [spelling])

/-- The encoding of simple type theory with the names of `simpleTypes`. -/
def encoding : Encoding Unit NoConstant := ⟨"El", spelling, spelling_injective⟩

theorem spelling_fresh (s : Symbol Unit NoConstant) :
    spelling s ≠ "Set" ∧ spelling s ≠ "El" ∧ spelling s ≠ "Prf" ∧ spelling s ≠ "Prop" := by
  cases s with
  | const c => exact Empty.elim c
  | _ => simp [spelling]

/-! ## The theory with names for the further connectives -/

/-- `Prf` with its type, the one constant beside the encoding. -/
def proofs (name : String) : Option LF.Term :=
  if name = "Prf" then some (.pi (el o) (.srt .type)) else none

/-- The symbols of the encoding, `Set`, `El` and `Prf`, with the rewrite rules of `simpleTypes`. -/
noncomputable def extended : Theory := encoding.typedTheory simpleTypes "Set" proofs

theorem extended_closedBodies : extended.ClosedBodies := closedBodies

theorem extended_constType {name : String} {type : LF.Term} (found : extended.constType name = some type) :
    (∃ s, spelling s = name ∧ type = encoding.declaredType set s) ∨ (name = "Set" ∧ type = .srt .type) ∨
      (name = "El" ∧ type = .pi set (.srt .type)) ∨ (name = "Prf" ∧ type = .pi (el o) (.srt .type)) := by
  simp only [extended, Encoding.typedTheory, proofs] at found
  split_ifs at found with named isSet isEl isPrf
  · exact .inl ⟨named.choose, named.choose_spec, (Option.some.inj found).symm⟩
  · exact .inr (.inl ⟨isSet, (Option.some.inj found).symm⟩)
  · exact .inr (.inr (.inl ⟨isEl, (Option.some.inj found).symm⟩))
  · exact .inr (.inr (.inr ⟨isPrf, (Option.some.inj found).symm⟩))

theorem extended_closedTypes : extended.ClosedTypes := by
  intro name type found
  rcases extended_constType found with ⟨s, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact encoding.declaredType_closed "Set" s
  · exact .srt
  · exact .pi .con .srt
  · exact .pi (.app .con .con) .srt

/-- **`simpleTypes`, with names for the further connectives and types written with `El`, is a theory of proofs in the
sense of the library.** -/
theorem extended_proofs : ProofHub encoding extended "Set" "Prf" where
  codes_type := encoding.typedTheory_codes simpleTypes proofs fun s => (spelling_fresh s).1
  el_type := encoding.typedTheory_el simpleTypes proofs (fun s => (spelling_fresh s).2.1) (by decide)
  symbol_type := encoding.typedTheory_symbol simpleTypes "Set" proofs
  arrow_conv σ τ := .rel _ _ (encoding.step_El_code_arr (theory := extended) arrRule_mem σ τ)
  closedBodies := extended_closedBodies
  closedTypes := extended_closedTypes
  proof_type := by
    have unnamed : ¬ ∃ s, encoding.name s = "Prf" := fun ⟨s, same⟩ => (spelling_fresh s).2.2.1 same
    simp only [extended, Encoding.typedTheory, dite_eq_right unnamed]
    rfl
  impRule := impRule_mem
  allRule := allRule_mem

/-! ## The names replaced by the definitions -/

/-- The definition of each further connective. Every other name stays. -/
def definition : String → LF.Term
  | "⊤" => truth
  | "⊥" => falsity
  | "∧" => conjunction
  | "∨" => disjunction
  | "¬" => negation
  | "=" => equality
  | "∃" => existence
  | name => .con name

theorem definition_closed (name : String) : Dedukti.Closed (definition name) := by
  unfold definition
  split <;> first | exact .con | exact wellScoped_of_test _ 0 (by decide)

/-- The replacement of the seven names. -/
def definitions : Interpretation := ⟨definition, definition_closed⟩

/-- It keeps the conversions: the rewrite rules do not mention the seven names. -/
theorem definitions_respects : definitions.Respects extended simpleTypes where
  body name _ found := by
    rw [show extended.body name = none from undefined name] at found
    cases found
  rule r member assignment := by
    have member : r ∈ rewriteRules := member
    simp only [rewriteRules, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [inst, inst, definitions.apply_instantiate, definitions.apply_instantiate]
    rcases member with rfl | rfl | rfl | rfl
    · exact Conv.rule impRule_mem _
    · exact Conv.rule allRule_mem _
    · exact Conv.rule oRule_mem _
    · exact Conv.rule arrRule_mem _

/-- Each definition has the type that is declared for the name. -/
theorem definition_typed (s : Symbol Unit NoConstant) {Γ : Ctx} :
    LambdaPiModulo simpleTypes Γ (definition (spelling s)) (definitions.apply (encoding.declaredType set s)) := by
  have unary : Conv simpleTypes (.pi prop prop) (el (arr o o)) :=
    .symm _ _ (el_arr_conv (el_o oRule_mem) (el_o oRule_mem))
  have binary : Conv simpleTypes (.pi prop (.pi prop prop)) (el (arr o (arr o o))) :=
    .symm _ _ (el_arr_conv (el_o oRule_mem) (el_arr_conv (el_o oRule_mem) (el_o oRule_mem)))
  have quantifier : Conv simpleTypes (.pi set (.pi (.pi (el (.var 0)) prop) prop))
      (.pi set (el (arr (arr (.var 0) o) o))) :=
    Conv.pi (.refl _) (.symm _ _ (el_arr_conv (el_arr_conv (.refl _) (el_o oRule_mem)) (el_o oRule_mem)))
  have quantifier_formed : LambdaPiModulo simpleTypes Γ (.pi set (el (arr (arr (.var 0) o) o))) (.srt .type) :=
    .pi set_typed (el_typed (arr_typed (arr_typed (.var rfl) o_typed) o_typed)) arrow_rule
  cases s with
  | sort _ => exact i_typed
  | const c => exact Empty.elim c
  | bool => exact o_typed
  | arrow => exact .con rfl
  | top => exact .conv truth_typed o_prop (el_typed o_typed)
  | bot => exact .conv falsity_typed o_prop (el_typed o_typed)
  | and => exact .conv conjunction_typed binary (el_typed (arr_typed o_typed (arr_typed o_typed o_typed)))
  | or => exact .conv disjunction_typed binary (el_typed (arr_typed o_typed (arr_typed o_typed o_typed)))
  | imp =>
    exact .conv (.con (name := "imp") rfl) binary (el_typed (arr_typed o_typed (arr_typed o_typed o_typed)))
  | not => exact .conv negation_typed unary (el_typed (arr_typed o_typed o_typed))
  | eq =>
    exact .conv equality_typed (Conv.pi (.refl _) (.symm _ _ (el_arr_conv (.refl _)
      (el_arr_conv (.refl _) (el_o oRule_mem)))))
      (.pi set_typed (el_typed (arr_typed (.var rfl) (arr_typed (.var rfl) o_typed))) arrow_rule)
  | all => exact .conv (.con (name := "all") rfl) quantifier quantifier_formed
  | ex => exact .conv existence_typed quantifier quantifier_formed

theorem definitions_typed : definitions.Typed LFProfile.standardLF extended simpleTypes where
  constType name type found context := by
    rcases extended_constType found with ⟨s, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact definition_typed s
    · exact set_typed
    · exact .con rfl
    · exact .conv (.con (name := "Prf") rfl) (Conv.pi o_prop (.refl _))
        (.pi (resultSort := .kind) (el_typed o_typed) (.sort rfl) (by decide))

/-! ## Types, terms and formulas in `simpleTypes` -/

/-- A simple type as a term of type `Set`. -/
def codeOf : HOL.Ty Unit → LF.Term
  | .prop => o
  | .base _ => i
  | .arr σ τ => arr (codeOf σ) (codeOf τ)

/-- A term of simple type theory, and so also a formula. Variables are indices, a binder carries `El` of its type. -/
def termOf : {Γ : HOL.Ctx Unit} → {τ : HOL.Ty Unit} → HOL.Term NoConstant Γ τ → LF.Term
  | _, _, .var v => .var (varIndex v)
  | _, _, .const c => Empty.elim c
  | _, _, .app f a => .app (termOf f) (termOf a)
  | _, _, .lam (σ := σ) t => .lam (el (codeOf σ)) (termOf t)
  | _, _, .imp p q => imp (termOf p) (termOf q)
  | _, _, .all (σ := σ) p => all (codeOf σ) (.lam (el (codeOf σ)) (termOf p))
  | _, _, .top => truth
  | _, _, .bot => falsity
  | _, _, .and p q => .app (.app conjunction (termOf p)) (termOf q)
  | _, _, .or p q => .app (.app disjunction (termOf p)) (termOf q)
  | _, _, .not p => .app negation (termOf p)
  | _, _, .eq (τ := τ) s t => .app (.app (.app equality (codeOf τ)) (termOf s)) (termOf t)
  | _, _, .ex (σ := σ) p => .app (.app existence (codeOf σ)) (.lam (el (codeOf σ)) (termOf p))

theorem definitions_code : ∀ σ : HOL.Ty Unit, definitions.apply (encoding.code σ) = codeOf σ
  | .prop => rfl
  | .base _ => rfl
  | .arr σ τ => congrArg₂ arr (definitions_code σ) (definitions_code τ)

/-- This is the encoding of the library, with the definitions in place of the seven names. -/
theorem definitions_translate : ∀ {Γ : HOL.Ctx Unit} {τ : HOL.Ty Unit} (t : HOL.Term NoConstant Γ τ),
    definitions.apply (encoding.translate t) = termOf t := by
  intro Γ τ t
  induction t with
  | var _ => rfl
  | const c => exact Empty.elim c
  | app _ _ f a => exact congrArg₂ LF.Term.app f a
  | @lam σ _ _ _ t => exact congrArg₂ (fun A b => LF.Term.lam (el A) b) (definitions_code σ) t
  | top => rfl
  | bot => rfl
  | and _ _ p q => exact congrArg₂ (fun x y => LF.Term.app (.app conjunction x) y) p q
  | or _ _ p q => exact congrArg₂ (fun x y => LF.Term.app (.app disjunction x) y) p q
  | imp _ _ p q => exact congrArg₂ imp p q
  | not _ p => exact congrArg (LF.Term.app negation) p
  | @eq _ σ _ _ s t =>
    exact congrArg₂ LF.Term.app (congrArg₂ (fun A x => LF.Term.app (.app equality A) x) (definitions_code σ) s) t
  | @all σ _ _ p => exact congrArg₂ (fun A b => all A (.lam (el A) b)) (definitions_code σ) p
  | @ex σ _ _ p => exact congrArg₂ (fun A b => LF.Term.app (.app existence A) (.lam (el A) b)) (definitions_code σ) p

/-- The free variables of a formula, each with `El` of its type. -/
def objects (Γ : HOL.Ctx Unit) : Ctx := Γ.map fun σ => el (codeOf σ)

theorem definitions_objects (Γ : HOL.Ctx Unit) : (encoding.ctx Γ).map definitions.apply = objects Γ := by
  simp only [Encoding.ctx, objects, List.map_map]
  exact List.map_congr_left fun σ _ => congrArg el (definitions_code σ)

/-- **A term of the simple type `σ` is a term of type `El σ`.** -/
theorem term_typed {Γ : HOL.Ctx Unit} {τ : HOL.Ty Unit} (t : HOL.Term NoConstant Γ τ) :
    LambdaPiModulo simpleTypes (objects Γ) (termOf t) (el (codeOf τ)) := by
  have h := definitions_respects.hasType definitions_typed (extended_proofs.toDeclares.translate_typed t)
  rw [definitions_objects, definitions_translate] at h
  exact (congrArg (LambdaPiModulo simpleTypes (objects Γ) (termOf t)) (congrArg el (definitions_code τ))).mp h

/-! ## Proofs -/

variable {Γ : HOL.Ctx Unit}

/-- The context of a proof: a variable of type `Prf δ` for each hypothesis `δ`, the newest first, and then the free
variables. -/
def contextOf : List (HOL.Formula NoConstant Γ) → Ctx
  | [] => objects Γ
  | δ :: Δ => prf (lift Δ.length 0 (termOf δ)) :: contextOf Δ

/-- The hypotheses in the order in which the compiler of the library brings them into scope. -/
def layout : List (HOL.Formula NoConstant Γ) → Layout NoConstant Γ
  | [] => .base Γ
  | δ :: Δ => .hyp (layout Δ) δ

theorem layout_place : ∀ (Δ : List (HOL.Formula NoConstant Γ)) (k : Nat) (t : LF.Term),
    (layout Δ).place k t = lift Δ.length k t
  | [], k, t => (Mettapedia.GSLT.Dedukti.lift_zero t k).symm
  | _ :: Δ, k, t => by
    rw [layout, Layout.place, layout_place Δ, lift_lift_same, List.length_cons, Nat.add_comm]

theorem layout_context : ∀ Δ : List (HOL.Formula NoConstant Γ),
    ((layout Δ).lfCtx encoding "Prf").map definitions.apply = contextOf Δ
  | [] => definitions_objects Γ
  | δ :: Δ => by
    rw [layout, Layout.lfCtx, List.map_cons, layout_context Δ, layout_place]
    refine congrArg (· :: contextOf Δ) (congrArg prf ?_)
    exact (definitions.apply_lift _ _ _).trans (congrArg (lift Δ.length 0) (definitions_translate δ))

theorem layout_lookup : ∀ (Δ : List (HOL.Formula NoConstant Γ)) (i : Fin Δ.length),
    LFTyping.ctxLookup ((layout Δ).lfCtx encoding "Prf") i =
      some (.app (.con "Prf") ((layout Δ).place 0 (encoding.translate (Δ.get i))))
  | [], i => i.elim0
  | _ :: _, ⟨0, _⟩ => rfl
  | δ :: Δ, ⟨i + 1, bound⟩ => by
    rw [layout, Layout.lfCtx]
    refine (HOLHub.lookup_cons_succ _ _ i).trans ?_
    rw [layout_lookup Δ ⟨i, Nat.lt_of_succ_lt_succ bound⟩]
    rfl

/-- **The term of a proof.** A hypothesis is its variable, an introduction is an abstraction, an elimination is an
application, and a conversion leaves the term as it is. -/
def proofTerm {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (proof : HOL.ProofSyntaxModulo [] Δ φ) : LF.Term :=
  definitions.apply (compile encoding "Prf" proof (layout Δ) fun i => i)

/-- **A proof of `φ` from hypotheses is a term of type `Prf φ`**, in the context of the hypotheses. -/
theorem proof_typed {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (proof : HOL.ProofSyntaxModulo [] Δ φ) :
    LambdaPiModulo simpleTypes (contextOf Δ) (proofTerm proof) (prf (lift Δ.length 0 (termOf φ))) := by
  have h := definitions_respects.hasType definitions_typed
    (extended_proofs.compile_typed proof (layout Δ) (fun i => i) (layout_lookup Δ))
  rw [layout_context, layout_place] at h
  refine (congrArg (LambdaPiModulo simpleTypes (contextOf Δ) (proofTerm proof)) (congrArg prf ?_)).mp h
  exact (definitions.apply_lift _ _ _).trans (congrArg (lift Δ.length 0) (definitions_translate φ))

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
