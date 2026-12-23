module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Derivations

/-!
# What Megalodon's kernel accepts

The kernel derives judgments about normal forms, with a bound on the steps of a normalization. `Accepts` is this
relation for hypotheses and a proposition as they are written: from some bound on all of them have normal forms, and
the kernel derives the one from the others (`accepts_iff_final`). A larger bound accepts no less (`rule_mono`), and only
the normal forms count (`accepts_congr`).

From some bound on the kernel computes the normal form of every term that has a reading as a simply typed term
(`Reads.computes`). It is the one of the reading, so terms with convertible readings have the same
(`sameNormal_of_conv`).

A proposition with free type variables is accepted together with a quantifier over each (`Accepts.typeAlls`), and what
is accepted without hypotheses has a proof that the checker accepts (`hasProof_of_accepts`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic (Derives)
open Mettapedia.Logic.HOL (Ctx)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open Mettapedia.Logic.TierZero.Certification.Systems.MegalodonProofs (Rule derives_iff_proposition proposition?)
open Mettapedia.Languages.Megalodon.ProofJudgment (Context)

variable {d : Nat} {environment : Environment}

/-! ## Terms of a given type -/

theorem fits_reify (Δ : Ctx (Fin d ⊕ Nat)) : Fits (generic d) (Δ.map reify) Δ :=
  List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun a _ => reify_at a)

/-- A term of the kernel with the type of a simple type has a reading. -/
theorem exists_reading_generic (closed : ClosedTypes environment) {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {t : Tm}
    (typed : inferTerm environment d (Δ.map reify) t = some (reify a)) :
    ∃ m : STerm environment Δ a, Reads environment (generic d) [] t m :=
  (exists_reading closed typed generic_length (fits_reify Δ)).2 (reify_at a)

/-- Plain types of the kernel are simple types. -/
theorem exists_types : ∀ {Θ : List Tp}, (∀ a ∈ Θ, a.plainWellFormed d = true) →
    ∃ Γ : List (Simple d), Γ.map reify = Θ
  | [], _ => ⟨[], rfl⟩
  | a :: Θ, plain => by
    obtain ⟨Γ, rfl⟩ := exists_types fun b mem => plain b (.tail _ mem)
    obtain ⟨b, one⟩ := TypeAt.exists_of_plain (σ := generic d) (by rw [generic_length]; exact plain a (.head _))
    exact ⟨b :: Γ, by rw [List.map_cons, one.eq_reify rfl]⟩

/-! ## Normal forms -/

/-- From some bound on, the kernel computes the normal form `u` of `t`. -/
def Computes (environment : Environment) (t u : Tm) : Prop :=
  ∃ bound, ∀ fuel, bound ≤ fuel → MathdataKernel.normalize environment fuel t = some u

theorem Computes.unique {t u v : Tm} (one : Computes environment t u) (two : Computes environment t v) : u = v := by
  obtain ⟨m, one⟩ := one
  obtain ⟨n, two⟩ := two
  exact Option.some.inj ((one _ (Nat.le_max_left m n)).symm.trans (two _ (Nat.le_max_right m n)))

open Classical in
/-- The normal form of a term; a term without one stands for itself. -/
noncomputable def final (environment : Environment) (t : Tm) : Tm :=
  if h : ∃ u, Computes environment t u then h.choose else t

theorem Computes.final_eq {t u : Tm} (h : Computes environment t u) : final environment t = u := by
  have found : ∃ u, Computes environment t u := ⟨u, h⟩
  rw [final, dite_eq_left found]
  exact found.choose_spec.unique h

theorem normalize_mono {fuel fuel' : Nat} (le : fuel ≤ fuel') {t u : Tm}
    (h : MathdataKernel.normalize environment fuel t = some u) :
    MathdataKernel.normalize environment fuel' t = some u := by
  obtain ⟨v, first, second⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨v, delta_mono le first, beta_mono le second⟩

theorem final_of_normalize {fuel : Nat} {t u : Tm} (h : MathdataKernel.normalize environment fuel t = some u) :
    final environment t = u :=
  Computes.final_eq ⟨fuel, fun _ le => normalize_mono le h⟩

/-- The kernel computes the same normal form for two terms. -/
def SameNormal (environment : Environment) (t u : Tm) : Prop :=
  ∃ r, Computes environment t r ∧ Computes environment u r

theorem SameNormal.final_eq {t u : Tm} (same : SameNormal environment t u) :
    final environment t = final environment u := by
  obtain ⟨r, one, two⟩ := same
  rw [one.final_eq, two.final_eq]

theorem SameNormal.computes {t u : Tm} (same : SameNormal environment t u) :
    Computes environment t (final environment t) ∧ Computes environment u (final environment u) := by
  obtain ⟨r, one, two⟩ := same
  rw [one.final_eq, two.final_eq]
  exact ⟨one, two⟩

section
variable {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {t u : Tm} {m n : STerm environment Δ a}

theorem Reads.computes (checked : Checked environment) (h : Reads environment (generic d) [] t m) :
    Computes environment t (erase (normal m)) := by
  obtain ⟨bound, u, found, written⟩ := h.normalizes checked
  exact ⟨bound, fun fuel le => (found fuel le).trans (congrArg some written.eq_erase)⟩

/-- **The normal form of a term is the one of its reading.** -/
theorem Reads.final_eq (checked : Checked environment) (h : Reads environment (generic d) [] t m) :
    final environment t = erase (normal m) := (h.computes checked).final_eq

theorem Reads.computes_final (checked : Checked environment) (h : Reads environment (generic d) [] t m) :
    Computes environment t (final environment t) := by
  rw [h.final_eq checked]
  exact h.computes checked

/-- The normal form of a reading uses the constructors of the page only. -/
theorem Reads.pure_normal (checked : Checked environment) (h : Reads environment (generic d) [] t m) :
    Pure (normal m) := by
  obtain ⟨_, _, _, written⟩ := h.normalizes checked
  exact written.reads.pure

/-- The normal form is read as the normal form of the reading. -/
theorem Reads.reads_final (checked : Checked environment) (h : Reads environment (generic d) [] t m) :
    Reads environment (generic d) [] (final environment t) (normal m) := by
  rw [h.final_eq checked]
  exact reads_erase (h.pure_normal checked)

/-- **Terms with convertible readings have the same normal form.** -/
theorem sameNormal_of_conv (checked : Checked environment) (one : Reads environment (generic d) [] t m)
    (two : Reads environment (generic d) [] u n) (conv : BetaEtaConv (expand m) (expand n)) :
    SameNormal environment t u := by
  refine ⟨final environment u, ?_, two.computes_final checked⟩
  rw [two.final_eq checked, ← normal_eq conv, ← one.final_eq checked]
  exact one.computes_final checked
end

/-! ## Acceptance -/

/-- With a larger bound the kernel accepts no less. -/
theorem rule_mono {fuel fuel' : Nat} (le : fuel ≤ fuel') {premises : List BorrowedProofCursor.Judgment}
    {judgment : BorrowedProofCursor.Judgment} (rule : Rule environment fuel premises judgment) :
    Rule environment fuel' premises judgment := by
  cases rule with
  | hyp found => exact .hyp found
  | known found computed => exact .known found (normalize_mono le computed)
  | termApp typed delta computed => exact .termApp typed (delta_mono le delta) (normalize_mono le computed)
  | proofApp => exact .proofApp
  | termLam plain => exact .termLam plain
  | proofLam typed computed => exact .proofLam typed (normalize_mono le computed)
  | typeApp plain => exact .typeApp plain
  | typeLam terms hypotheses => exact .typeLam terms hypotheses

/-- **Megalodon accepts the proposition `p` from the hypotheses of `Γ`**: for some bound on the steps of a
normalization, the hypotheses and `p` have normal forms, and the kernel derives the one from the others. -/
def Accepts (environment : Environment) (Γ : Context) (p : Tm) : Prop :=
  ∃ (fuel : Nat) (hs : List Tm) (q : Tm),
    List.Forall₂ (fun h h' => MathdataKernel.normalize environment fuel h = some h') Γ.hypotheses hs ∧
      MathdataKernel.normalize environment fuel p = some q ∧
        Derives (Rule environment fuel) ⟨⟨Γ.typeDepth, Γ.terms, hs⟩, q⟩

theorem exists_bound : ∀ {ts : List Tm}, (∀ t ∈ ts, Computes environment t (final environment t)) →
    ∃ bound, ∀ fuel, bound ≤ fuel → ∀ t ∈ ts, MathdataKernel.normalize environment fuel t = some (final environment t)
  | [], _ => ⟨0, by simp⟩
  | t :: ts, all => by
    obtain ⟨m, one⟩ := all t (.head _)
    obtain ⟨n, rest⟩ := exists_bound fun t mem => all t (.tail _ mem)
    refine ⟨max m n, fun fuel le t mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one fuel (Nat.le_trans (Nat.le_max_left _ _) le)
    · exact rest fuel (Nat.le_trans (Nat.le_max_right _ _) le) t mem

/-- When the hypotheses and the proposition have normal forms, the kernel is asked about these. -/
theorem accepts_iff_final {Γ : Context} {p : Tm}
    (computes : ∀ t ∈ p :: Γ.hypotheses, Computes environment t (final environment t)) :
    Accepts environment Γ p ↔ ∃ fuel, Derives (Rule environment fuel)
      ⟨⟨Γ.typeDepth, Γ.terms, Γ.hypotheses.map (final environment)⟩, final environment p⟩ := by
  constructor
  · rintro ⟨fuel, hs, q, hypotheses, goal, derived⟩
    have same : Γ.hypotheses.map (final environment) = hs := by
      refine (congrFun (congrFun List.forall₂_eq_eq_eq _) _).mp (List.forall₂_map_left_iff.mpr ?_)
      exact hypotheses.imp fun _ _ h => final_of_normalize h
    rw [same, final_of_normalize goal]
    exact ⟨fuel, derived⟩
  · rintro ⟨fuel, derived⟩
    obtain ⟨bound, all⟩ := exists_bound computes
    have large := all (max fuel bound) (Nat.le_max_right _ _)
    refine ⟨max fuel bound, _, _, ?_, large p (.head _),
      derived.mono fun _ _ => rule_mono (Nat.le_max_left _ _)⟩
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun t mem => large t (.tail _ mem))

/-- For hypotheses and a proposition that are normal forms, the kernel is asked about them as they are. -/
theorem accepts_iff_derives {Γ : Context} {p : Tm} (normal : ∀ t ∈ p :: Γ.hypotheses, Computes environment t t) :
    Accepts environment Γ p ↔ ∃ fuel, Derives (Rule environment fuel) ⟨Γ, p⟩ := by
  have same : ∀ t ∈ p :: Γ.hypotheses, final environment t = t := fun t mem => (normal t mem).final_eq
  have hypotheses : Γ.hypotheses.map (final environment) = Γ.hypotheses :=
    (List.map_congr_left fun t mem => same t (.tail _ mem)).trans (List.map_id _)
  rw [accepts_iff_final fun t mem => (same t mem).symm ▸ normal t mem, same p (.head _), hypotheses]

theorem finals_eq : ∀ {H H' : List Tm}, List.Forall₂ (SameNormal environment) H H' →
    H.map (final environment) = H'.map (final environment) ∧
      (∀ t ∈ H, Computes environment t (final environment t)) ∧
        ∀ t ∈ H', Computes environment t (final environment t)
  | [], [], .nil => ⟨rfl, by simp, by simp⟩
  | _ :: _, _ :: _, .cons same rest => by
    obtain ⟨eq, one, two⟩ := finals_eq rest
    exact ⟨by rw [List.map_cons, List.map_cons, same.final_eq, eq],
      List.forall_mem_cons.mpr ⟨same.computes.1, one⟩, List.forall_mem_cons.mpr ⟨same.computes.2, two⟩⟩

/-- **Acceptance depends on normal forms only.** -/
theorem accepts_congr {n : Nat} {Θ : List Tp} {H H' : List Tm} {p p' : Tm} (same : SameNormal environment p p')
    (hypotheses : List.Forall₂ (SameNormal environment) H H') :
    Accepts environment ⟨n, Θ, H⟩ p ↔ Accepts environment ⟨n, Θ, H'⟩ p' := by
  obtain ⟨eq, one, two⟩ := finals_eq (.cons same hypotheses)
  rw [accepts_iff_final one, accepts_iff_final two, same.final_eq, (List.cons.inj eq).2]

/-! ## Quantifiers over types in front -/

/-- A proof abstracts over type variables one by one. -/
theorem derives_typeAlls {fuel : Nat} : ∀ (n m : Nat) {q : Tm}, Derives (Rule environment fuel) ⟨⟨m + n, [], []⟩, q⟩ →
    Derives (Rule environment fuel) ⟨⟨m, [], []⟩, typeAlls n q⟩
  | 0, _, _, h => h
  | n + 1, m, q, h => .node [⟨Context.typeBinder ⟨m, [], []⟩, typeAlls n q⟩] _
      (.typeLam (Γ := ⟨m, [], []⟩) rfl rfl) (by
        rw [List.forall_mem_singleton]
        exact derives_typeAlls n (m + 1) (by rw [Nat.add_right_comm]; exact h))

theorem Computes.typeAlls {t u : Tm} (computes : Computes environment t u) (n : Nat) :
    Computes environment (typeAlls n t) (typeAlls n u) := by
  obtain ⟨bound, all⟩ := computes
  exact ⟨bound, fun fuel le => by rw [normalize_typeAlls, all fuel le]; rfl⟩

theorem SameNormal.typeAlls {t u : Tm} (same : SameNormal environment t u) (n : Nat) :
    SameNormal environment (typeAlls n t) (typeAlls n u) := by
  obtain ⟨r, one, two⟩ := same
  exact ⟨_, one.typeAlls n, two.typeAlls n⟩

/-- What is accepted for type variables is accepted with a quantifier over each. -/
theorem Accepts.typeAlls {p : Tm} (accepted : Accepts environment ⟨d, [], []⟩ p) :
    Accepts environment ⟨0, [], []⟩ (typeAlls d p) := by
  obtain ⟨fuel, hs, q, none, computed, derived⟩ := accepted
  cases none
  exact ⟨fuel, [], _, .nil, by rw [normalize_typeAlls, computed]; rfl,
    derives_typeAlls d 0 (by rwa [Nat.zero_add])⟩

/-! ## Proofs that the checker accepts -/

/-- The checker accepts a proof of the closed proposition `p`, with some bound on the steps of a normalization. The
type arguments in the proof are types of the scope where they stand; the checker does not check this. -/
def HasProof (environment : Environment) (p : Tm) : Prop :=
  ∃ fuel proof, TypeArguments 0 proof ∧ checkProof environment fuel 0 [] [] proof p = true

theorem hasProof_of_accepts {p : Tm} (accepted : Accepts environment ⟨0, [], []⟩ p) : HasProof environment p := by
  obtain ⟨fuel, hs, q, none, computed, derived⟩ := accepted
  cases none
  obtain ⟨proof, found⟩ := (derives_iff_proposition _).mp derived
  simp only [proposition?, Option.ite_none_right_eq_some] at found
  refine ⟨fuel, proof, typeArguments_of_sideConditions found.1, ?_⟩
  simp only [checkProof, computed]
  exact decide_eq_true found.2

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
