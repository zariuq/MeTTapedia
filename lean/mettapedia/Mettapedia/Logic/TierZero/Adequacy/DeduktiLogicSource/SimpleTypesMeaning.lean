module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesConservativity
public import Mettapedia.Logic.HOL.ImpredicativeProofModulo

/-!
# What the page's example of simple type theory means

The example `SimpleTypeTheory` represents simple type theory: its terms are typed, its proofs are terms, and it proves
nothing else.

* `term_derived`: a term of the simple type `σ` is a term of type `El σ`.
* `proof_derived`: a proof of `φ` in simple type theory gives a term of type `Prf φ` (`proofOnPage`). The context has a
  variable of type `Prf δ` for each hypothesis `δ` and a variable of type `El σ` for each free variable of type `σ`.
* `proves_iff`: in this context the example derives `t ∈ Prf φ` for some expression `t` exactly when simple type theory
  proves `φ` from the hypotheses. Here `t` is any expression of the page, normal or not. The hypotheses and `φ` contain
  no logical symbols but `⇒` and `∀`.
* `falsity_not_derived`: the example is consistent, no expression has the type `Prf (∀p. p)`.
* `derives_of_connective_proof`: the proofs with `⊤ ⊥ ∧ ∨ ¬ ∃` give terms too, when these connectives are written out by
  their usual definitions with `⇒` and `∀`.
* `equal_iff_beta`: for terms with `⇒` and `∀` only, the example derives `s == t` exactly when `s` and `t` are
  β-convertible.

Simple type theory is the logic of the library: typed terms (`HOL.Term`) and natural deduction for `⇒` and `∀` with
β-conversion (`HOL.ProofSyntaxModulo []`), over the simple types that the example has: `i` for the individuals, `o`, and
the types of functions. There are no constants; free variables take their place.

That the example proves nothing else is the conservativity of this embedding of simple type theory; its proof is in
`SimpleTypesConservativity`. A. Assaf proved conservativity for the embeddings of functional pure type systems
(*Conservativity of embeddings in the λΠ calculus modulo rewriting*, TLCA 2015).

Not covered: the inferences for equality (extensionality, `η`), and for the defined connectives the direction from terms
to proofs that use the inferences of these connectives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.Logic
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.GSLT.Dedukti (LambdaPiModulo wellScoped_lift)
open Mettapedia.GSLT.Dedukti.HOLHub (BetaConv)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open FamilyFormation (equation)

variable {Γ : HOL.Ctx Unit}

/-! ## Types, terms and contexts are in scope and use the nine constants only -/

theorem codeOf_over : ∀ σ : HOL.Ty Unit, Over (· ∈ constants) (codeOf σ)
  | .prop => by simp [codeOf, Over, constants, Calculus.o]
  | .base _ => by simp [codeOf, Over, constants, Calculus.i]
  | .arr σ τ => ⟨⟨by simp [Over, constants], codeOf_over σ⟩, codeOf_over τ⟩

theorem objects_inScope : ∀ Γ : HOL.Ctx Unit, InScope (objects Γ)
  | [] => trivial
  | σ :: Γ => ⟨.app .con ((codeOf_closed σ).mono (Nat.zero_le _)), objects_inScope Γ⟩

theorem objects_length (Γ : HOL.Ctx Unit) : (objects Γ).length = Γ.length := List.length_map _

theorem objects_over : ∀ A ∈ objects Γ, Over (· ∈ constants) A := by
  intro A member
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp member
  exact ⟨by simp [Over, constants], codeOf_over σ⟩

theorem termOf_scoped {τ : HOL.Ty Unit} (t : HOL.Term NoConstant Γ τ) : LF.WellScoped Γ.length (termOf t) :=
  objects_length Γ ▸ (scoped_of_typing closedTypes (term_typed t) (objects_inScope Γ)).1

theorem termOf_over {τ : HOL.Ty Unit} (t : HOL.Term NoConstant Γ τ) : Over (· ∈ constants) (termOf t) :=
  (over_constants_of_typing objects_over (term_typed t)).1

theorem contextOf_length : ∀ Δ : List (HOL.Formula NoConstant Γ), (contextOf Δ).length = Γ.length + Δ.length
  | [] => objects_length Γ
  | _ :: Δ => congrArg (· + 1) (contextOf_length Δ)

theorem contextOf_inScope : ∀ Δ : List (HOL.Formula NoConstant Γ), InScope (contextOf Δ)
  | [] => objects_inScope Γ
  | δ :: Δ => ⟨.app .con (contextOf_length Δ ▸ wellScoped_lift (termOf_scoped δ) Δ.length 0), contextOf_inScope Δ⟩

theorem contextOf_over : ∀ (Δ : List (HOL.Formula NoConstant Γ)), ∀ A ∈ contextOf Δ, Over (· ∈ constants) A
  | [] => objects_over
  | δ :: Δ => List.forall_mem_cons.mpr
      ⟨⟨by simp [Over, constants], (termOf_over δ).lift _ 0⟩, contextOf_over Δ⟩

/-! ## Types, terms and formulas on the page -/

section
variable {V : Type}

/-- A simple type on the page. -/
def typeOnPage {Γ : List (Ty H V)} : HOL.Ty Unit → T (names (V := V) Empty) Γ expr
  | .prop => o
  | .base _ => i
  | .arr σ τ => App (App arr (typeOnPage σ)) (typeOnPage τ)

theorem encode_codeOf {Γ : List (Ty H V)} (κ : Choice Empty Γ) :
    ∀ σ : HOL.Ty Unit, encode unnamed κ (codeOf σ) = typeOnPage σ
  | .prop => rfl
  | .base _ => rfl
  | .arr σ τ => congrArg₂ (fun x y => App (App arr x) y) (encode_codeOf κ σ) (encode_codeOf κ τ)

/-- A term of simple type theory on the page, in the context of its free variables. -/
def termOnPage {τ : HOL.Ty Unit} (t : HOL.Term NoConstant Γ τ) :
    T (names (V := V) Empty) (scopeOf (objects Γ)) expr :=
  encode unnamed (variableAt (objects Γ)) (termOf t)

/-- A formula on the page, in the context of hypotheses. -/
def formulaOnPage (Δ : List (HOL.Formula NoConstant Γ)) (φ : HOL.Formula NoConstant Γ) :
    T (names (V := V) Empty) (scopeOf (contextOf Δ)) expr :=
  encode unnamed (variableAt (contextOf Δ)) (lift Δ.length 0 (termOf φ))

/-! The operations of the page do what their names say. -/

theorem termOnPage_app {σ τ : HOL.Ty Unit} (f : HOL.Term NoConstant Γ (.arr σ τ)) (a : HOL.Term NoConstant Γ σ) :
    termOnPage (V := V) (.app f a) = App (termOnPage f) (termOnPage a) := rfl

theorem termOnPage_lam {σ τ : HOL.Ty Unit} (t : HOL.Term NoConstant (σ :: Γ) τ) :
    termOnPage (V := V) (.lam t) = Lam (App el (typeOnPage σ)) (termOnPage t) :=
  congrArg (fun A => Lam (App el A) (termOnPage t)) (encode_codeOf _ σ)

theorem termOnPage_imp (p q : HOL.Formula NoConstant Γ) :
    termOnPage (V := V) (.imp p q) = App (App imp (termOnPage p)) (termOnPage q) := rfl

theorem termOnPage_all {σ : HOL.Ty Unit} (p : HOL.Formula NoConstant (σ :: Γ)) :
    termOnPage (V := V) (.all p) =
      App (App all (typeOnPage σ)) (Lam (App el (typeOnPage σ)) (termOnPage p)) :=
  congrArg (fun A => App (App all A) (Lam (App el A) (termOnPage p))) (encode_codeOf _ σ)

theorem formulaOnPage_nil (φ : HOL.Formula NoConstant Γ) : formulaOnPage (V := V) [] φ = termOnPage φ :=
  congrArg (encode unnamed (variableAt (objects Γ))) (Mettapedia.GSLT.Dedukti.lift_zero _ 0)

theorem formulaOnPage_imp (Δ : List (HOL.Formula NoConstant Γ)) (p q : HOL.Formula NoConstant Γ) :
    formulaOnPage (V := V) Δ (.imp p q) = App (App imp (formulaOnPage Δ p)) (formulaOnPage Δ q) := rfl

/-- The term of a proof on the page. -/
def proofOnPage {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (proof : HOL.ProofSyntaxModulo [] Δ φ) : T (names (V := V) Empty) (scopeOf (contextOf Δ)) expr :=
  encode unnamed (variableAt (contextOf Δ)) (proofTerm proof)

/-- The newest free variable, of the simple type `σ`, is a variable of type `El σ`. -/
theorem hypotheses_objects_cons (σ : HOL.Ty Unit) (Γ : HOL.Ctx Unit) :
    hypotheses (V := V) unnamed (objects (σ :: Γ)) =
      assuming (App el (typeOnPage σ)) (hypotheses unnamed (objects Γ)) :=
  congrArg (fun A => assuming (App el A) (hypotheses unnamed (objects Γ))) (encode_codeOf _ σ)

/-- The newest hypothesis `δ` of a context is a variable of type `Prf δ`. -/
theorem hypotheses_cons (δ : HOL.Formula NoConstant Γ) (Δ : List (HOL.Formula NoConstant Γ)) :
    hypotheses (V := V) unnamed (contextOf (δ :: Δ)) =
      assuming (App prf (formulaOnPage Δ δ)) (hypotheses unnamed (contextOf Δ)) := rfl
end

/-! ## Terms and proofs on the page -/

section
variable {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) Empty))

/-- What is typed in the calculus is derived on the page. -/
theorem derives_of_typing {Δ : Ctx} (context : InScope Δ) (known : ∀ A ∈ Δ, Over (· ∈ constants) A) {t A : LF.Term}
    (typing : LambdaPiModulo simpleTypes Δ t A) :
    Derives C ⟨scopeOf Δ, hypotheses unnamed Δ,
      typed (encode unnamed (variableAt Δ) t) (encode unnamed (variableAt Δ) A)⟩ :=
  have inScope := scoped_of_typing closedTypes typing context
  have declaredOnly := over_constants_of_typing known typing
  (agreement_over_constants C context known inScope.1 inScope.2 declaredOnly.1 declaredOnly.2).mpr typing

/-- **A term of the simple type `σ` is a term of type `El σ` on the page.** -/
theorem term_derived {τ : HOL.Ty Unit} (t : HOL.Term NoConstant Γ τ) :
    Derives C ⟨scopeOf (objects Γ), hypotheses unnamed (objects Γ), typed (termOnPage t) (App el (typeOnPage τ))⟩ :=
  (congrArg (fun A => Derives C ⟨scopeOf (objects Γ), hypotheses unnamed (objects Γ),
    typed (termOnPage t) (App el A)⟩) (encode_codeOf _ τ)).mp
      (derives_of_typing C (objects_inScope Γ) objects_over (term_typed t))

/-- **The term of a proof of `φ` has the type `Prf φ` on the page**, in the context of the hypotheses. -/
theorem proof_derived {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (proof : HOL.ProofSyntaxModulo [] Δ φ) :
    Derives C ⟨scopeOf (contextOf Δ), hypotheses unnamed (contextOf Δ),
      typed (proofOnPage proof) (App prf (formulaOnPage Δ φ))⟩ :=
  derives_of_typing C (contextOf_inScope Δ) (contextOf_over Δ) (proof_typed proof)

/-- **If simple type theory proves `φ` from hypotheses, then the page's example derives `t ∈ Prf φ` for some `t`.** The
context has a variable of type `Prf δ` for each hypothesis `δ`, and behind them a variable of type `El σ` for each free
variable of the simple type `σ`. -/
theorem derives_of_proof {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (proof : HOL.ProofSyntaxModulo [] Δ φ) :
    ∃ t, Derives C ⟨scopeOf (contextOf Δ), hypotheses unnamed (contextOf Δ), typed t (App prf (formulaOnPage Δ φ))⟩ :=
  ⟨_, proof_derived C proof⟩

/-- A theorem without hypotheses and free variables: a closed term of type `Prf φ`. -/
theorem derives_of_theorem {φ : HOL.Formula NoConstant []}
    (proof : HOL.ProofSyntaxModulo [] ([] : List (HOL.Formula NoConstant [])) φ) :
    ∃ t, Derives C ⟨[], [], typed t (App prf (termOnPage φ))⟩ := by
  obtain ⟨t, derived⟩ := derives_of_proof C proof
  exact ⟨t, (congrArg (fun A => Derives C ⟨[], [], typed t (App prf A)⟩) (formulaOnPage_nil φ)).mp derived⟩

open Mettapedia.Logic.HOL.ImpredicativeConnectives (expandInline connectiveFragment expandProofModulo?_derivable) in
/-- **The same with all connectives.** A proof with the inferences for `⊤ ⊥ ∧ ∨ ¬ ⇒ ∀ ∃` gives a term of type `Prf φ'`,
where `φ'` is `φ` with `⊤ ⊥ ∧ ∨ ¬ ∃` written out by their definitions (`expandInline`), and so for the hypotheses. The
fragment leaves out the inferences for equality only. -/
theorem derives_of_connective_proof {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (proof : HOL.ProofSyntax NoConstant Δ φ) (fragment : connectiveFragment proof = true) :
    ∃ t, Derives C ⟨scopeOf (contextOf (Δ.map expandInline)), hypotheses unnamed (contextOf (Δ.map expandInline)),
      typed t (App prf (formulaOnPage (Δ.map expandInline) (expandInline φ)))⟩ :=
  let ⟨expanded⟩ := expandProofModulo?_derivable (eqs := []) proof fragment
  derives_of_proof C expanded

/-! ## The converse, for every expression of the page -/

/-- **What the page derives is typed in the calculus.** The expression `t` is any expression of the page, not only the
image of a term. It is read as a term of the calculus, and this term has the type. -/
theorem typing_of_derives {Δ : Ctx} (context : InScope Δ) (known : ∀ A ∈ Δ, Over (· ∈ constants) A) {A : LF.Term}
    (type : LF.WellScoped Δ.length A) (inType : Over (· ∈ constants) A)
    {t : T (names (V := V) Empty) (scopeOf Δ) expr}
    (derived : Derives C ⟨scopeOf Δ, hypotheses unnamed Δ, typed t (encode unnamed (variableAt Δ) A)⟩) :
    LambdaPiModulo simpleTypes Δ (read self (indices Δ) ((toCore Empty.elim).term t)) A := by
  have written {t : LF.Term} (h : Over (· ∈ constants) t) : Over (Written unnamed Empty.elim) t := h.mono fun _ => .inl
  have valid := DeduktiLogicSource.valid_of_derives closedBodies closedTypes
    (derives_toCore (C' := anyInterpretation) Empty.elim derived) Δ (indices Δ) (sorted_indices Δ)
    fun j member => hypotheses_hold closedBodies closedTypes context j
      ((congrArg (j ∈ ·) (toCore_hypotheses fun A member => written (known A member))).mp member)
  have typing := (says_typed self simpleTypes ((toCore Empty.elim).term t)
    ((toCore Empty.elim).term (encode unnamed (variableAt Δ) A))).mp valid
  rwa [toCore_written (written inType), read_term type] at typing

/-- **The page's example proves `φ` exactly when simple type theory does.** In the context of the hypotheses `Δ`, some
expression of the page has the type `Prf φ` if and only if simple type theory proves `φ` from `Δ`. The hypotheses and
`φ` contain no logical symbols but `⇒` and `∀`. -/
theorem proves_iff {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (minimalHypotheses : ∀ δ ∈ Δ, Minimal δ) (minimal : Minimal φ) :
    (∃ t, Derives C ⟨scopeOf (contextOf Δ), hypotheses unnamed (contextOf Δ),
      typed t (App prf (formulaOnPage Δ φ))⟩) ↔ Nonempty (HOL.ProofSyntaxModulo [] Δ φ) := by
  constructor
  · rintro ⟨t, derived⟩
    have inScope : LF.WellScoped (contextOf Δ).length (Calculus.prf (lift Δ.length 0 (termOf φ))) :=
      .app .con (contextOf_length Δ ▸ wellScoped_lift (termOf_scoped φ) Δ.length 0)
    have inType : Over (· ∈ constants) (Calculus.prf (lift Δ.length 0 (termOf φ))) :=
      ⟨by simp [Over, constants], (termOf_over φ).lift _ 0⟩
    exact proof_of_typing minimalHypotheses minimal
      (typing_of_derives C (contextOf_inScope Δ) (contextOf_over Δ) inScope inType derived)
  · rintro ⟨proof⟩
    exact derives_of_proof C proof

/-- Simple type theory does not prove `∀p. p`: the formula is false in the standard model. -/
theorem falsity_unprovable :
    ¬ Nonempty (HOL.ProofSyntaxModulo [] ([] : List (HOL.Formula NoConstant [])) (.all (σ := .prop) (.var .vz))) := by
  rintro ⟨proof⟩
  have holds := HOL.Soundness.proofSyntaxModulo_sound proof
    (M := HOL.HenkinModel.standard.{0, 0, 0} (fun _ => PUnit.{2}) fun c => Empty.elim c)
    (fun _ listed => absurd listed List.not_mem_nil) (ρ := fun v => nomatch v) (fun v => nomatch v)
    (fun _ listed => absurd listed List.not_mem_nil)
  exact holds (ULift.up False) trivial

/-- **The example is consistent**: no expression of the page has the type `Prf (∀p. p)`. -/
theorem falsity_not_derived (t : T (names (V := V) Empty) [] expr) :
    ¬ Derives C ⟨[], [], typed t (App prf (App (App all o) (Lam (App el o) (.var .zero))))⟩ := fun derived =>
  falsity_unprovable ((proves_iff (Γ := []) C (Δ := []) (φ := .all (σ := .prop) (.var .vz))
    (fun _ listed => absurd listed List.not_mem_nil) trivial).mp ⟨t, derived⟩)

/-! ### Two examples -/

/-- The proof of `∀p. p ⇒ p` by natural deduction. -/
def identityProof : HOL.ProofSyntaxModulo [] ([] : List (HOL.Formula NoConstant []))
    (.all (σ := .prop) (.imp (.var .vz) (.var .vz))) := .allI (.impI (.hyp (Δ := [.var .vz]) 0))

/-- Its term on the page is `λp:El o. λh:Prf p. h`, of type `Prf (∀p. p ⇒ p)`. -/
theorem identityProof_derived :
    Derives C ⟨[], [], typed (Lam (App el o) (Lam (App prf (.var .zero)) (.var .zero)))
      (App prf (App (App all o) (Lam (App el o) (App (App imp (.var .zero)) (.var .zero)))))⟩ :=
  proof_derived C identityProof

/-- The proof of `∀x:i. ∀P:i⤳o. P x ⇒ P x` by natural deduction. -/
def reflexivityProof : HOL.ProofSyntaxModulo [] ([] : List (HOL.Formula NoConstant []))
    (.all (σ := .base ()) (.all (σ := .arr (.base ()) .prop)
      (.imp (.app (.var .vz) (.var (.vs .vz))) (.app (.var .vz) (.var (.vs .vz)))))) :=
  .allI (.allI (.impI (.hyp (Δ := [.app (.var .vz) (.var (.vs .vz))]) 0)))

/-- Its term on the page is `λx:El i. λP:El (i ⤳ o). λh:Prf (P x). h`, of type `Prf (∀x:i. ∀P:i⤳o. P x ⇒ P x)`. -/
theorem reflexivityProof_derived :
    Derives C ⟨[], [], typed
      (Lam (App el i) (Lam (App el (App (App arr i) o))
        (Lam (App prf (App (.var .zero) (.var (.succ .zero)))) (.var .zero))))
      (App prf (App (App all i) (Lam (App el i) (App (App all (App (App arr i) o)) (Lam (App el (App (App arr i) o))
        (App (App imp (App (.var .zero) (.var (.succ .zero)))) (App (.var .zero) (.var (.succ .zero)))))))))⟩ :=
  proof_derived C reflexivityProof
end

/-! ## Equality of terms is β-conversion -/

/-- **On terms of simple type theory `==` is β-conversion.** For terms with `⇒` and `∀` only, the page's example derives
`s == t` exactly when `s` and `t` are β-convertible. -/
theorem equal_iff_beta {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) Empty))
    {τ : HOL.Ty Unit} {s t : HOL.Term NoConstant Γ τ} (left : Minimal s) (right : Minimal t) :
    Derives C ⟨scopeOf (objects Γ), hypotheses unnamed (objects Γ), equation (termOnPage s) (termOnPage t)⟩ ↔
      BetaConv s t :=
  (agreement_equal_over_constants C (objects_inScope Γ) objects_over
    (objects_length Γ ▸ termOf_scoped s) (objects_length Γ ▸ termOf_scoped t) (termOf_over s) (termOf_over t)).trans
      (conv_iff left right)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
