module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.KernelTerms

/-!
# What the page derives, HOL Light proves

A sequent of the page has variables. It holds in HOL Light if every choice of closed kernel terms for them
turns it into a provable sequent. HOL Light has the ten inferences in this sense (`valid_closed`), for any
axioms. If it also has the further inferences of a theory, it proves whatever the theory derives
(`valid_of_derives`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open GuardedPremises (Query Facts)
open FamilyFormation (below)

variable {E : Extension} [Operations E] {B : Frame (Constructor.signature (Terms E) AtomicTy)}
  (nm : B.Names → Const) {Γ : List (Srt E)}

/-- A judgment of the page as a kernel term: a theorem's proposition, or an equation. -/
def sentenceOf : (i : Fin 2) → (Parameter ((judgments E).get i).names → Srt E) →
    List (List Meaning → Meaning) → DBTerm
  | 0, _, [p] => p [] 0
  | 1, τ, [s, t] => equalityDB (kind (τ A₁)) (s [] 0) (t [] 0)
  | _, _, _ => blank .bool 0

def sentence (θ : Point Γ) : J B Γ → DBTerm
  | ⟨⟨.inl i, τ⟩, args⟩ => sentenceOf i τ (readArgs nm θ.env args)
  | ⟨⟨.inr _, _⟩, _⟩ => blank .bool 0

@[simp] theorem sentence_theorem (θ : Point Γ) (p : T B Γ bool) :
    sentence nm θ («theorem» p) = value nm θ p := by kernel_rfl

@[simp] theorem sentence_equal (θ : Point Γ) {a : Srt E} (s t : T B Γ a) :
    sentence nm θ (equal s t) = equalityDB (kind a) (value nm θ s) (value nm θ t) := by kernel_rfl

theorem sentence_weaken (θ : Point Γ) {a : Srt E} (u : DBTerm) (typed : u.inferType [] = some (kind a)) :
    (j : J B Γ) → sentence nm (θ.cons u typed)
      (show J B ([a] ++ Γ) from HypotheticalJudgments.JudgmentAt.weaken [a] j) = sentence nm θ j
  | ⟨⟨.inl i, τ⟩, args⟩ => kernel! (congrArg (sentenceOf i τ)
      (readArgs_rename nm (Γ := Γ) (Δ := a :: Γ) (fun _ x => .succ x) (θ.cons u typed).env args))
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

theorem finitely_many (θ : Point Γ) : ∃ us : List DBTerm, ∀ s x, θ.term s x ∈ us := by
  suffices h : ∀ (Γ : List (Srt E)) (f : ∀ s, Var Γ s → DBTerm), ∃ us : List DBTerm, ∀ s x, f s x ∈ us from
    h Γ θ.term
  intro Γ
  induction Γ with
  | nil => exact fun _ => ⟨[], fun _ x => nomatch x⟩
  | cons a Γ ih =>
      intro f
      obtain ⟨us, h⟩ := ih fun s x => f s (.succ x)
      refine ⟨f a .zero :: us, fun s x => ?_⟩
      cases x with
      | zero => exact List.mem_cons_self
      | succ x => exact List.mem_cons_of_mem _ (h s x)

variable (policy : AxiomPolicy)

/-- A sequent of the page holds in HOL Light if, for all closed terms put for its variables, every set
of hypotheses that proves its hypotheses proves its conclusion. -/
def Valid (q : Query (Judged E) B) : Prop :=
  ∀ (θ : Point q.context) (hyp : Finset CanonicalTerm), (∀ term ∈ hyp, term.IsBool) →
    (∀ j ∈ q.hypotheses, KernelProvable policy hyp (sentence nm θ j)) →
      KernelProvable policy hyp (sentence nm θ q.conclusion)

theorem below_provable {a : Srt E} {hs : Facts (Judged E) B Γ} {θ : Point Γ} {hyp : Finset CanonicalTerm}
    (given : ∀ j ∈ hs, KernelProvable policy hyp (sentence nm θ j)) (u : DBTerm)
    (typed : u.inferType [] = some (kind a)) :
    ∀ j ∈ below a hs, KernelProvable policy hyp (sentence nm (θ.cons u typed) j) := by
  intro j mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact (sentence_weaken nm θ u typed i).symm ▸ given i original

theorem inferType_free {a : Srt E} {v : SourceVar} (same : v.ty = kind a) :
    (DBTerm.free v).inferType [] = some (kind a) := by simp [same]

/-- **HOL Light has the ten inferences of the page.** -/
theorem valid_closed : Closed (Valid nm policy) where
  hypothesis mem _ _ _ given := given _ mem
  mkEq hs a s t h θ hyp bools given := by
    have h := h θ hyp bools given
    rw [sentence_equal] at h
    rw [sentence_theorem, value_Comb, value_Comb, value_Equal]
    exact h
  destEq hs a s t h θ hyp bools given := by
    have h := h θ hyp bools given
    rw [sentence_theorem, value_Comb, value_Comb, value_Equal] at h
    rw [sentence_equal]
    exact h
  nonempty hs a p h θ hyp bools given := by
    have typed := inferType_free (a := a) (v := ⟨Name.global "", kind a⟩) rfl
    have h := h (θ.cons _ typed) hyp bools (below_provable nm policy given _ typed)
    rw [sentence_theorem, value_weaken] at h
    rwa [sentence_theorem]
  refl hs a t θ hyp bools given := by
    rw [sentence_equal]
    exact (KernelProvable.refl (inferType_value nm θ t)).weaken (Finset.empty_subset hyp) bools
  trans hs a s t u h h' θ hyp bools given := by
    have h := h θ hyp bools given
    have h' := h' θ hyp bools given
    rw [sentence_equal] at h h' ⊢
    exact (h.trans h').congr_hyp (Finset.union_self hyp)
  mkComb hs a b f g x y h h' θ hyp bools given := by
    have h := h θ hyp bools given
    have h' := h' θ hyp bools given
    rw [sentence_equal] at h h' ⊢
    rw [kind_fn] at h
    rw [value_Comb, value_Comb]
    exact (h.mkComb h').congr_hyp (Finset.union_self hyp)
  abs hs a b s t h θ hyp bools given := by
    obtain ⟨us, all⟩ := finitely_many θ
    obtain ⟨v, same, fresh, apart⟩ := exists_fresh_var (kind a) hyp us
    have typed := inferType_free (a := a) same
    have h := h (θ.cons _ typed) hyp bools (below_provable nm policy given _ typed)
    rw [sentence_equal] at h ⊢
    rw [kind_fn, value_Abs, value_Abs]
    have h := h.abs v fresh
    rw [same] at h
    have away := fun s x => apart _ (all s x)
    rwa [body_close nm θ s v same away, body_close nm θ t v same away] at h
  beta hs a b t x θ hyp bools given := by
    rw [sentence_equal, value_inst, value_Comb, value_Abs]
    refine (KernelProvable.betaConv ?_).weaken (Finset.empty_subset hyp) bools
    have typed := inferType_value nm θ (Comb (Abs t) x)
    rwa [value_Comb, value_Abs] at typed
  eqMp hs p q h h' θ hyp bools given := by
    have h := h θ hyp bools given
    have h' := h' θ hyp bools given
    rw [sentence_equal, kind_bool] at h
    rw [sentence_theorem] at h' ⊢
    exact (h.eqMp h').congr_hyp (Finset.union_self hyp)
  deductAntisym hs p q h h' θ hyp bools given := by
    let left : CanonicalTerm := ⟨value nm θ p, .bool, inferType_value nm θ p⟩
    let right : CanonicalTerm := ⟨value nm θ q, .bool, inferType_value nm θ q⟩
    have extended : ∀ (c : CanonicalTerm), c.IsBool → ∀ term ∈ insert c hyp, term.IsBool := by
      intro c bool term mem
      rcases Finset.mem_insert.mp mem with rfl | mem
      · exact bool
      · exact bools term mem
    have step : ∀ (c : CanonicalTerm) (r : T B _ bool), c.IsBool → c.term = value nm θ r →
        ∀ j ∈ «theorem» r :: hs, KernelProvable policy (insert c hyp) (sentence nm θ j) := by
      intro c r bool same j mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [sentence_theorem, ← same]
        exact (KernelProvable.assume c bool).weaken
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c hyp)) (extended c bool)
      · exact (given j mem).weaken (Finset.subset_insert c hyp) (extended c bool)
    have h := h θ (insert right hyp) (extended right rfl) (step right q rfl rfl)
    have h' := h' θ (insert left hyp) (extended left rfl) (step left p rfl rfl)
    rw [sentence_theorem] at h h'
    rw [sentence_equal, kind_bool]
    refine (KernelProvable.deductAntisym left right h h').weaken ?_ bools
    intro term mem
    rcases Finset.mem_union.mp mem with mem | mem <;> rw [Finset.mem_erase, Finset.mem_insert] at mem <;>
      exact mem.2.resolve_left mem.1

/-- **What a theory derives, HOL Light proves**, for all closed terms put for the variables, if HOL Light has
the theory's further inferences. -/
theorem valid_of_derives [DecidableEq AtomicTy] {C : GuardedPremises.Interpretation B}
    {further : List (FamilyFormation.Reading (signature E))} (read : E.Reads further)
    (holds : ∀ r ∈ further, r.Holds B C (Valid nm policy)) {q : Query (Judged E) B}
    (derived : FamilyFormation.Derives (signature E) B C q) : Valid nm policy q :=
  (derives_iff read q).mp derived _ (valid_closed nm policy) holds

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
