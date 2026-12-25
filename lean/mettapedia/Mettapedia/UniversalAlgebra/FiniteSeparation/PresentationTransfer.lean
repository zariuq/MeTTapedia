module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.ExchangeRules
public import Mettapedia.UniversalAlgebra.FiniteSeparation.OneHoleLaws.RotationIncomplete
public import Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Undecidable

/-!
# Which presentations keep finite separation

Finite separation of two terms can be asked for a theory, for an extension by new symbols, for a
stronger theory, and for the finite images of one countermodel. For exact presentations by rewrite
rules see `Magma.Rewriting`.

* `defExt_finSep_iff`: a definitional extension keeps finite separation in both directions.
* `xr_eq_conservative_over_ab`, `conservative_extension_changes_finSep`: a conservative extension
  keeps it in one direction only. The system `g(f(x)) → x`, `a(b(f(x))) → f(x)` identifies no two
  different words in `a` and `b`, but it destroys a finite countermodel.
* `stronger_theory_finSep_transfer`, `stronger_theory_converse_fails`: for a stronger theory, one
  direction only.
* `finite_surjective_image_implies_finSep`, `particular_countermodel_images_incomplete`: a finite
  image of one countermodel suffices, but another finite model may separate the terms when no finite
  image of this countermodel does.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.PresentationTransfer

open Magma Encodings.BinaryConstantFree Encodings.ExchangeRules Encodings.OneVariableIdentities
open GuardedMonoidPresentations FixedRewriteSystem SingleLaw.Undecidable
open OneHoleLaws.RotationIncomplete Relation

/-! ## 1. Definitional extensions and conservative extensions -/

/-- Magma terms extended by one extra binary symbol `f`. -/
inductive ExtendedTerm : Type
  | var : ℕ → ExtendedTerm
  | ap : ExtendedTerm → ExtendedTerm → ExtendedTerm
  | f : ExtendedTerm → ExtendedTerm → ExtendedTerm

def toExtended : MagmaTerm → ExtendedTerm
  | .var n => .var n
  | .ap a b => .ap (toExtended a) (toExtended b)

def ExtendedTerm.eval {M : Type} (op opF : M → M → M) (γ : ℕ → M) : ExtendedTerm → M
  | .var n => γ n
  | .ap a b => op (a.eval op opF γ) (b.eval op opF γ)
  | .f a b => opF (a.eval op opF γ) (b.eval op opF γ)

theorem eval_toExt {M : Type} (op opF : M → M → M) (γ : ℕ → M) :
    ∀ t : MagmaTerm, (toExtended t).eval op opF γ = t.eval op γ
  | .var _ => rfl
  | .ap a b => by simp only [toExtended, ExtendedTerm.eval, MagmaTerm.eval, eval_toExt op opF γ a, eval_toExt op opF γ b]

/-- Models of a definitional extension `E ∪ { f(x, y) ≈ defT(x, y) }` where `defT` uses only variables `0, 1`. -/
def ModelsDefExt {M : Type} (op opF : M → M → M) (E : List (MagmaTerm × MagmaTerm)) (defT : MagmaTerm) : Prop :=
  MModels op E ∧ ∀ x y : M, opF x y = defT.eval op (fun i => if i = 0 then x else y)

def FinSepDefExt (E : List (MagmaTerm × MagmaTerm)) (defT : MagmaTerm) (s t : ExtendedTerm) : Prop :=
  ∃ (M : Type) (_ : Finite M) (op opF : M → M → M),
    ModelsDefExt op opF E defT ∧ ∃ γ : ℕ → M, s.eval op opF γ ≠ t.eval op opF γ

/-- Adding a defined operation `f(x,y) = defT(x,y)` does not change finite separation of terms
without it. -/
theorem defExt_finSep_iff (E : List (MagmaTerm × MagmaTerm)) (defT s t : MagmaTerm) :
    FinSepDefExt E defT (toExtended s) (toExtended t) ↔ FinSepM E s t := by
  constructor
  · rintro ⟨M, hfin, op, opF, ⟨hE, -⟩, γ, hne⟩
    rw [eval_toExt, eval_toExt] at hne
    exact ⟨M, hfin, op, hE, γ, hne⟩
  · rintro ⟨M, hfin, op, hE, γ, hne⟩
    let opF : M → M → M := fun x y => defT.eval op (fun i => if i = 0 then x else y)
    refine ⟨M, hfin, op, opF, ⟨hE, fun _ _ => rfl⟩, γ, ?_⟩
    rwa [eval_toExt, eval_toExt]

/-- A conservative extension that changes finite separation: over the empty theory on `{a, b}`, the
terminating and confluent system `XR = { g(f(x)) → x, a(b(f(x))) → f(x) }`, whose rules do not
overlap. -/
def PureAB (u : List XL) : Prop := ∀ c ∈ u, c = .a ∨ c = .b

/-- Every rule of `XR` strictly decreases word length, hence `Step XR` is terminating. -/
theorem xr_step_length_lt {u v : List XL} (h : Step XR u v) : v.length < u.length := by
  rcases h with ⟨r, hr, pre, suf, rfl, rfl⟩
  simp only [XR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · simp; omega
  · simp

theorem xr_terminating : WellFounded (fun v u => Step XR u v) :=
  Subrelation.wf (fun h => xr_step_length_lt h) (InvImage.wf List.length Nat.lt_wfRel.wf)

/-- Any word over `{a, b}` alone has no `f`, hence is an `XR`-normal form. -/
theorem pureAB_no_step {u v : List XL} (hu : PureAB u) (h : Step XR u v) : False := by
  rcases h with ⟨r, hr, pre, suf, heq, _⟩
  simp only [XR, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hf_mem : XL.f ∈ u := by
    rw [heq]
    rcases hr with rfl | rfl <;> simp
  rcases hu .f hf_mem with h | h <;> cases h

/-- `Step XR` has the diamond property up to `ReflGen`, since the rules of `XR` do not overlap. -/
private theorem xr_rule_at_index {u v : List XL} (h : Step XR u v) :
    (∃ pre suf, u = pre ++ [.g, .f] ++ suf ∧ v = pre ++ suf) ∨
    (∃ pre suf, u = pre ++ [.a, .b, .f] ++ suf ∧ v = pre ++ [.f] ++ suf) := by
  rcases h with ⟨r, hr, pre, suf, rfl, rfl⟩
  simp only [XR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨pre, suf, rfl, by simp⟩
  · exact Or.inr ⟨pre, suf, rfl, rfl⟩

/-- The normal form of a word for `XR`, computed from right to left with `gf → ε` and `abf →
f`. It is invariant under `Step XR`. -/
def normXR : List XL → List XL
  | [] => []
  | .g :: rest =>
      match normXR rest with
      | .f :: tail => tail
      | r => .g :: r
  | .a :: rest =>
      match normXR rest with
      | .b :: .f :: tail => .f :: tail
      | r => .a :: r
  | c :: rest => c :: normXR rest

private theorem normXR_pureAB : ∀ u : List XL, PureAB u → normXR u = u
  | [], _ => rfl
  | c :: rest, hu => by
      have hc : c = .a ∨ c = .b := hu c List.mem_cons_self
      have hrest : PureAB rest := fun x hx => hu x (List.mem_cons_of_mem _ hx)
      have ih := normXR_pureAB rest hrest
      rcases hc with rfl | rfl
      · simp only [normXR, ih]
        cases hrest' : rest with
        | nil => rfl
        | cons x xs =>
            cases x with
            | b =>
                cases xs with
                | nil => rfl
                | cons y ys =>
                    have hy : y = .a ∨ y = .b := hrest y (by rw [hrest']; simp)
                    rcases hy with rfl | rfl <;> rfl
            | a | f | g => rfl
      · simp [normXR, ih]

private theorem normXR_step_head (w : List XL) :
    normXR (.g :: .f :: w) = normXR w ∧ normXR (.a :: .b :: .f :: w) = normXR (.f :: w) := by
  refine ⟨?_, ?_⟩
  · simp [normXR]
  · simp [normXR]

private theorem normXR_prepend_eq {u v : List XL} (h : normXR u = normXR v) :
    ∀ pre : List XL, normXR (pre ++ u) = normXR (pre ++ v)
  | [] => h
  | c :: pre => by
      have ih := normXR_prepend_eq h pre
      cases c <;> simp [normXR, ih]

theorem normXR_invariant {u v : List XL} (h : Step XR u v) : normXR u = normXR v := by
  rcases xr_rule_at_index h with ⟨pre, suf, rfl, rfl⟩ | ⟨pre, suf, rfl, rfl⟩
  · simpa [List.append_assoc] using normXR_prepend_eq (normXR_step_head suf).1 pre
  · simpa [List.append_assoc] using normXR_prepend_eq (normXR_step_head suf).2 pre

theorem normXR_eqvGen {u v : List XL} (h : EqvGen (Step XR) u v) : normXR u = normXR v := by
  induction h with
  | rel _ _ hs => exact normXR_invariant hs
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem stepStar_cons (c : XL) {u v : List XL} (h : ReflTransGen (Step XR) u v) :
    ReflTransGen (Step XR) (c :: u) (c :: v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨r, hr, pre, suf, rfl, rfl⟩
      exact ReflTransGen.tail ih ⟨r, hr, c :: pre, suf, rfl, rfl⟩

/-- Every word `u` rewrites to `normXR u`. -/
theorem stepStar_normXR : ∀ u : List XL, ReflTransGen (Step XR) u (normXR u)
  | [] => ReflTransGen.refl
  | c :: rest => by
      have hcons : ReflTransGen (Step XR) (c :: rest) (c :: normXR rest) :=
        stepStar_cons c (stepStar_normXR rest)
      cases c with
      | b | f => exact hcons
      | g =>
          simp only [normXR]
          generalize hr : normXR rest = r at hcons ⊢
          cases r with
          | nil => exact hcons
          | cons x xs =>
              cases x with
              | f =>
                  exact ReflTransGen.tail hcons
                    ⟨⟨[.g, .f], []⟩, List.mem_cons_self, [], xs, rfl, by simp⟩
              | a | b | g => exact hcons
      | a =>
          simp only [normXR]
          generalize hr : normXR rest = r at hcons ⊢
          cases r with
          | nil => exact hcons
          | cons x xs =>
              cases x with
              | b =>
                  cases xs with
                  | nil => exact hcons
                  | cons y ys =>
                      cases y with
                      | f =>
                          exact ReflTransGen.tail hcons
                            ⟨⟨[.a, .b, .f], [.f]⟩, List.mem_cons_of_mem _ List.mem_cons_self, [], ys, rfl, rfl⟩
                      | a | b | g => exact hcons
              | a | f | g => exact hcons

private theorem reflTransGen_to_eqvGen {α : Type} {R : α → α → Prop} {a b : α}
    (h : ReflTransGen R a b) : EqvGen R a b := by
  induction h with
  | refl => exact EqvGen.refl _
  | tail _ hstep ih => exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ hstep)

/-- `XR` is confluent: equivalent words rewrite to the same `normXR`. -/
theorem xr_confluent (a b c : List XL)
    (hab : ReflTransGen (Step XR) a b) (hac : ReflTransGen (Step XR) a c) :
    ∃ d, ReflTransGen (Step XR) b d ∧ ReflTransGen (Step XR) c d := by
  have hb : normXR a = normXR b := normXR_eqvGen (reflTransGen_to_eqvGen hab)
  have hc : normXR a = normXR c := normXR_eqvGen (reflTransGen_to_eqvGen hac)
  refine ⟨normXR a, ?_, ?_⟩
  · rw [hb]; exact stepStar_normXR b
  · rw [hc]; exact stepStar_normXR c

/-- `XR` is conservative over `{a, b}`: it identifies two words over `{a, b}` only if they are the
same word. -/
theorem xr_eq_conservative_over_ab {u v : List XL} (hu : PureAB u) (hv : PureAB v) :
    SourceConsequence XR u v ↔ SourceConsequence ([] : List (Rule XL)) u v := by
  constructor
  · intro hcons
    have hsyn := hcons (Quot (Step XR)) (synAct XR) (synAct_models XR) (Quot.mk _ [])
    rw [synAct_evalW, synAct_evalW, List.append_nil, List.append_nil] at hsyn
    have heq := normXR_eqvGen (Quot.eqvGen_exact hsyn)
    rw [normXR_pureAB u hu, normXR_pureAB v hv] at heq
    subst heq
    intro _ _ _ _; rfl
  · intro hcons D act _ c
    exact hcons D act (fun _ hr => absurd hr List.not_mem_nil) c

/-- `XR` is a terminating and confluent conservative extension of the empty theory on `{a,
b}`. A finite separator for `XR` gives one for the empty theory. The converse fails: a finite model
of the empty theory separates `O2 = [b, a]` from `[]`, but no finite model of `XR` does. -/
theorem conservative_extension_changes_finSep :
    (∀ u v, PureAB u → PureAB v → (SourceConsequence XR u v ↔ SourceConsequence ([] : List (Rule XL)) u v)) ∧
    (∀ u v, FinSepU XR u v → FinSepU ([] : List (Rule XL)) u v) ∧
    (PureAB O2 ∧ PureAB [] ∧ FinSepU ([] : List (Rule XL)) O2 [] ∧ ¬ FinSepU XR O2 []) := by
  refine ⟨fun u v hu hv => xr_eq_conservative_over_ab hu hv, ?_, ?_, ?_, ?_, not_finSep_O2⟩
  · rintro u v ⟨D, hfin, act, c, -, hne⟩
    exact ⟨D, hfin, act, c, fun _ hr => absurd hr List.not_mem_nil, hne⟩
  · intro c hc; simp only [O2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  · intro c hc; exact absurd hc List.not_mem_nil
  · refine ⟨Bool, inferInstance, (fun x _ => match x with | .b => true | _ => false), false,
      fun _ hr => absurd hr List.not_mem_nil, ?_⟩
    simp [O2, evalW]

/-! ## 2. Stronger theories -/

/-- If every model of `E'` satisfies `E`, a finite separator for `E'` is one for `E`. -/
theorem stronger_theory_finSep_transfer {E E' : List (MagmaTerm × MagmaTerm)}
    (himp : ∀ (M : Type) (op : M → M → M), MModels op E' → MModels op E)
    (s t : MagmaTerm) : FinSepM E' s t → FinSepM E s t := by
  rintro ⟨M, hfin, op, hE', γ, hne⟩
  exact ⟨M, hfin, op, himp M op hE', γ, hne⟩

/-- The converse fails, even if an infinite model of `E'` separates the pair. Take `E = []`, `E' =
[rotationGapLaw]` and the pair `(rotationGapLeft,
rotationGapRight)`: a finite magma separates it, the model `(ℕ, rotationGapOp)` of the law separates
it, but no finite model of the law does. -/
theorem stronger_theory_converse_fails :
    FinSepM [] rotationGapLeft rotationGapRight ∧
    (MModels rotationGapOp [rotationGapLaw] ∧ rotationGapLeft.eval rotationGapOp (fun _ => 0) ≠ rotationGapRight.eval rotationGapOp (fun _ => 0)) ∧
    ¬ FinSepM [rotationGapLaw] rotationGapLeft rotationGapRight := by
  have hmodC1 : MModels rotationGapOp [rotationGapLaw] := fun r hr => rotationGapOp_models_all r (by simp_all)
  refine ⟨?_, ⟨hmodC1, rotationGapOp_separates⟩, rotationGap_not_finSepM⟩
  refine ⟨Bool, inferInstance, (fun _ _ => true), fun _ hr => absurd hr List.not_mem_nil,
    fun _ => false, ?_⟩
  simp [rotationGapLeft, rotationGapRight, sqT, MagmaTerm.eval]

/-! ## 3. Finite images of one countermodel -/

/-- A surjective magma homomorphism from `(A, opA)` onto a finite magma `(Q, opQ)` that separates
`s` and `t` under assignment `γ`. -/
def HasSeparatingFiniteImage {A : Type} (opA : A → A → A) (γ : ℕ → A) (s t : MagmaTerm) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (opQ : Q → Q → Q) (h : A → Q),
    Function.Surjective h ∧ (∀ x y, h (opA x y) = opQ (h x) (h y)) ∧
    h (s.eval opA γ) ≠ h (t.eval opA γ)

private theorem hom_eval {A Q : Type} (opA : A → A → A) (opQ : Q → Q → Q) (h : A → Q)
    (hhom : ∀ x y, h (opA x y) = opQ (h x) (h y)) (γ : ℕ → A) :
    ∀ u : MagmaTerm, h (u.eval opA γ) = u.eval opQ (fun n => h (γ n))
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.eval, hhom, hom_eval opA opQ h hhom γ a, hom_eval opA opQ h hhom γ b]

/-- Surjective homomorphic images preserve satisfaction of every equational law list `E`. -/
theorem surjective_image_models {A Q : Type} {opA : A → A → A} {opQ : Q → Q → Q}
    {E : List (MagmaTerm × MagmaTerm)} (hA : MModels opA E) (h : A → Q)
    (hsurj : Function.Surjective h) (hhom : ∀ x y, h (opA x y) = opQ (h x) (h y)) :
    MModels opQ E := by
  intro r hr δ
  choose sec hsec using hsurj
  have hδ : δ = fun n => h (sec (δ n)) := funext fun n => (hsec (δ n)).symm
  rw [hδ, ← hom_eval opA opQ h hhom, ← hom_eval opA opQ h hhom, hA r hr]

/-- Transfer Law 3d (Finite Image of a Countermodel): If `A ⊨ E` has a separating finite
surjective homomorphic image for `(s, t)`, then `FinSepM E s t` (one-way). -/
theorem finite_surjective_image_implies_finSep {A : Type} {opA : A → A → A} {E : List (MagmaTerm × MagmaTerm)}
    (hA : MModels opA E) (γ : ℕ → A) {s t : MagmaTerm}
    (himg : HasSeparatingFiniteImage opA γ s t) : FinSepM E s t := by
  obtain ⟨Q, hfin, opQ, h, hsurj, hhom, hne⟩ := himg
  refine ⟨Q, hfin, opQ, surjective_image_models hA h hsurj hhom, fun n => h (γ n), ?_⟩
  rwa [← hom_eval opA opQ h hhom, ← hom_eval opA opQ h hhom]

/-- Finite images of one countermodel are not enough, even for the empty theory and the pair
`(rotationGapLeft, rotationGapRight)`:
1. a finite magma separates the pair;
2. `(ℕ, rotationGapOp)` separates it at `fun _ => 0`;
3. no finite homomorphic image of `(ℕ, rotationGapOp)` separates it. -/
theorem particular_countermodel_images_incomplete :
    FinSepM [] rotationGapLeft rotationGapRight ∧
    (MModels rotationGapOp [] ∧ rotationGapLeft.eval rotationGapOp (fun _ => 0) ≠ rotationGapRight.eval rotationGapOp (fun _ => 0)) ∧
    ¬ HasSeparatingFiniteImage rotationGapOp (fun _ => 0) rotationGapLeft rotationGapRight := by
  have hmodC1 : MModels rotationGapOp [rotationGapLaw] := fun r hr => rotationGapOp_models_all r (by simp_all)
  refine ⟨stronger_theory_converse_fails.1,
    ⟨fun _ hr => absurd hr List.not_mem_nil, rotationGapOp_separates⟩, ?_⟩
  intro himg
  exact rotationGap_not_finSepM (finite_surjective_image_implies_finSep hmodC1 (fun _ => 0) himg)

/-- For `undecidableLaw` and an accepting input `0 ∈ U e`, the countable model `(InfCarrier,
infOp)` separates `(lawInputTerm e, lawAcceptTerm)`, but no finite homomorphic image of it does. -/
theorem undecidableLaw_inf_countermodel_no_finite_image (e : ℕ) (h0 : 0 ∈ U e) :
    (MModels infOp [undecidableLaw] ∧
      (lawInputTerm e).eval infOp (fun _ => .inr .c) ≠ lawAcceptTerm.eval infOp (fun _ => .inr .c)) ∧
    ¬ HasSeparatingFiniteImage infOp (fun _ => .inr .c) (lawInputTerm e) lawAcceptTerm :=
  ⟨⟨undecidableLaw_fixed_infinite_separator.2.1, undecidableLaw_fixed_infinite_separator.2.2 e⟩,
   fun himg => undecidableLaw_not_finSep_of_accept h0
     (finite_surjective_image_implies_finSep undecidableLaw_fixed_infinite_separator.2.1 (fun _ => .inr .c) himg)⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.PresentationTransfer
