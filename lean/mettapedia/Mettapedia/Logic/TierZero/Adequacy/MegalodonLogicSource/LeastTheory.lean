module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Acceptance
public import Mettapedia.Logic.HOL.BetaEtaSubstitution

/-!
# The kernel accepts the least simply typed logic of an environment

`Accepted` are the sequents of simply typed propositions that the kernel accepts, as `erase` writes them. They form a
simply typed logic of the environment (`accepted_theory`): the kernel compares normal forms, where this logic exchanges
convertible propositions, and it cites a known theorem and applies it to types one by one, where the theorem holds at
all types.

Every simply typed logic of the environment contains what the kernel accepts (`Theory.of_accepts`), also when it is a
closed proposition with quantifiers over its type variables in front (`Theory.of_checkProof`). So the kernel accepts
the sequents that are in all of them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic (Derives)
open Mettapedia.Logic.HOL (Ctx ClosedTerm Rename instantiate)
open Mettapedia.Logic.TierZero.Certification.Systems.MegalodonProofs (Rule typeOf_eq_some)
open Mettapedia.Languages.Megalodon.ProofJudgment (Context proves_of_infer)

variable {d : Nat} {environment : Environment}

/-! ## Normal forms of implications and quantifiers -/

section
variable {Δ : Ctx (Fin d ⊕ Nat)}

theorem normal_imp (r s : STerm environment Δ .prop) : normal (.imp r s) = .imp (normal r) (normal s) :=
  normal_unique (s := .imp r s) (HOL.BetaEtaSubstitution.imp_congr (normal_conv r) (normal_conv s))
    (HOL.BetaEtaNormalForms.imp_normal (normal_final r) (normal_final s))

theorem normal_all {a : Simple d} (s : STerm environment (a :: Δ) .prop) : normal (.all s) = .all (normal s) :=
  normal_unique (s := .all s) (HOL.BetaEtaSubstitution.all_congr (normal_conv s))
    (HOL.BetaEtaNormalForms.all_normal (normal_final s))

theorem normal_weaken {a : Simple d} (b : Simple d) (s : STerm environment Δ a) :
    normal (HOL.weaken (σ := b) s) = HOL.weaken (normal s) := by
  refine normal_unique ?_ (HOL.BetaEtaNormalForms.weaken_normal (normal_final s))
  rw [expand_weaken]
  exact HOL.BetaEtaSubstitution.rename Rename.weaken (normal_conv s)

theorem computes_erase (checked : Checked environment) {a : Simple d} {s : STerm environment Δ a} (pure : Pure s) :
    Computes environment (erase s) (final environment (erase s)) :=
  (reads_erase pure).computes_final checked

theorem pure_normal (checked : Checked environment) {a : Simple d} {s : STerm environment Δ a} (pure : Pure s) :
    Pure (normal s) := (reads_erase pure).pure_normal checked
end

/-! ## A known theorem at types -/

theorem puts_after {σ : List (Simple d)} {r : Tp} {a : Simple d} (h : TypeAt σ [] r a) :
    ∀ σ₀ : List (Simple d), Puts σ₀.length r (σ₀ ++ a :: σ) (σ₀ ++ σ)
  | [] => puts_head h
  | b :: σ₀ => (puts_after h σ₀).under b

/-- **A proposition with type quantifiers in front, applied to types one by one.** -/
theorem derives_instance {fuel : Nat} {Θ : List Tp} {H : List Tm} {Δ : Ctx (Fin d ⊕ Nat)}
    {s : STerm environment Δ .prop} : ∀ (n : Nat) {σ : List (Simple d)} {q : Tm}, σ.length = n →
      Erased environment (σ ++ generic d) q s → Derives (Rule environment fuel) ⟨⟨d, Θ, H⟩, typeAlls n q⟩ →
        Derives (Rule environment fuel) ⟨⟨d, Θ, H⟩, erase s⟩
  | 0, σ, q, size, written, derived => by
    obtain rfl := List.length_eq_zero_iff.mp size
    rwa [typeAlls, Erased.eq_erase written] at derived
  | n + 1, σ, q, size, written, derived => by
    obtain ⟨σ₀, a, rfl⟩ : ∃ (σ₀ : List (Simple d)) (a : Simple d), σ = σ₀ ++ [a] :=
      ⟨σ.dropLast, σ.getLast (List.ne_nil_of_length_eq_add_one size), (List.dropLast_append_getLast _).symm⟩
    have size : σ₀.length = n := by simpa using size
    refine derives_instance n size (q := Tm.typeInstantiateAt n (reify a) q) ?_ ?_
    · rw [List.append_assoc, List.singleton_append] at written
      exact size ▸ written.typeInstantiate (puts_after (reify_at a) σ₀)
    · have applied : Derives (Rule environment fuel) ⟨⟨d, Θ, H⟩, Tm.typeInstantiate (reify a) (typeAlls n q)⟩ :=
        .node [⟨⟨d, Θ, H⟩, .typeAll (typeAlls n q)⟩] _ (.typeApp (reify_plain a))
          (by rw [List.forall_mem_singleton]; exact derived)
      rwa [Tm.typeInstantiate, typeInstantiateAt_typeAlls, Nat.zero_add] at applied

/-! ## What the kernel accepts is such a logic -/

/-- **The sequents that the kernel accepts.** From hypotheses that use the constructors of the page only, it accepts
propositions that do so as well. -/
def Accepted (environment : Environment) (d : Nat) : Sequents environment d := fun Δ hs s =>
  (∀ r ∈ hs, Pure r) → Pure s ∧ Accepts environment ⟨d, Δ.map reify, hs.map erase⟩ (erase s)

/-- The kernel is asked about the normal forms. -/
theorem accepted_iff (checked : Checked environment) {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)}
    {s : STerm environment Δ .prop} : Accepted environment d Δ hs s ↔ ((∀ r ∈ hs, Pure r) → Pure s ∧ ∃ fuel,
      Derives (Rule environment fuel) ⟨⟨d, Δ.map reify, hs.map fun r => erase (normal r)⟩, erase (normal s)⟩) := by
  refine forall_congr' fun pures => and_congr_right fun pure => ?_
  have finals : (hs.map erase).map (final environment) = hs.map fun r => erase (normal r) :=
    List.map_map.trans (List.map_congr_left fun r mem => (reads_erase (pures r mem)).final_eq checked)
  rw [accepts_iff_final (Γ := ⟨d, Δ.map reify, hs.map erase⟩), finals, (reads_erase pure).final_eq checked]
  intro t mem
  obtain ⟨r, member, rfl⟩ := List.mem_map.mp (show t ∈ (s :: hs).map erase from mem)
  exact computes_erase checked (List.forall_mem_cons.mpr ⟨pure, pures⟩ r member)

/-- **They form a simply typed logic of the environment.** -/
theorem accepted_theory (checked : Checked environment) : Theory environment (Accepted environment d) where
  hypothesis {_ hs s} mem := (accepted_iff checked).mpr fun pures => by
    obtain ⟨i, found⟩ := List.getElem?_of_mem (List.mem_map_of_mem (f := fun r => erase (normal r)) mem)
    exact ⟨pures s mem, 0, .node [] _ (.hyp found) (by simp)⟩
  conversion pure h conv := (accepted_iff checked).mpr fun pures =>
    ⟨pure, normal_eq conv ▸ ((accepted_iff checked).mp h pures).2⟩
  proofLam {Δ hs r s} pr h := (accepted_iff checked).mpr fun pures => by
    obtain ⟨pure, fuel, derived⟩ := (accepted_iff checked).mp h (List.forall_mem_cons.mpr ⟨pr, pures⟩)
    obtain ⟨least, computed⟩ := (reads_erase pr).computes checked
    refine ⟨⟨pr, pure⟩, max fuel least, ?_⟩
    rw [normal_imp]
    refine .node [⟨Context.proofBinder ⟨d, Δ.map reify, _⟩ (erase (normal r)), erase (normal s)⟩] _
      (.proofLam (typeOf_eq_some.mpr ⟨protected_erase r pr, infer_erase r pr⟩) (computed _ (Nat.le_max_right _ _))) ?_
    rw [List.forall_mem_singleton]
    exact derived.mono fun _ _ => rule_mono (Nat.le_max_left _ _)
  proofApp {Δ hs r s} h h' := (accepted_iff checked).mpr fun pures => by
    obtain ⟨pure, m, one⟩ := (accepted_iff checked).mp h pures
    obtain ⟨-, n, two⟩ := (accepted_iff checked).mp h' pures
    rw [normal_imp] at one
    refine ⟨pure.2, max m n, .node [⟨_, .imp (erase (normal r)) _⟩, ⟨_, erase (normal r)⟩] _ .proofApp ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨one.mono fun _ _ => rule_mono (Nat.le_max_left _ _), two.mono fun _ _ => rule_mono (Nat.le_max_right _ _)⟩
  termLam {Δ hs a s} h := (accepted_iff checked).mpr fun pures => by
    obtain ⟨pure, fuel, derived⟩ := (accepted_iff checked).mp h (by
      intro r mem
      obtain ⟨p, member, rfl⟩ := List.mem_map.mp mem
      exact ((reads_erase (pures p member)).weaken a).pure)
    have shifted : (hs.map (HOL.weaken (σ := a))).map (fun r => erase (normal r)) =
        (hs.map fun r => erase (normal r)).map (Tm.shift 0 1) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun r mem => (congrArg erase (normal_weaken a r)).trans
        (erase_rename (normal r) (shifts_weaken Δ a) (pure_normal checked (pures r mem)))
    rw [shifted] at derived
    refine ⟨pure, fuel, ?_⟩
    rw [normal_all]
    refine .node [⟨Context.termBinder ⟨d, Δ.map reify, _⟩ (reify a), erase (normal s)⟩] _ (.termLam (reify_plain a)) ?_
    rw [List.forall_mem_singleton]
    exact derived
  termApp {Δ hs a s r} pr h := (accepted_iff checked).mpr fun pures => by
    obtain ⟨pure, fuel, derived⟩ := (accepted_iff checked).mp h pures
    obtain ⟨unfolded, delta⟩ := checked.unfolds (erase r)
    have inserted : Reads environment (generic d) [] (Tm.instantiate unfolded (erase (normal s)))
        (instantiate (expand r) (normal s)) := (reads_erase (pure_normal checked (s := s) pure)).instantiate
      (fills_single ((reads_erase pr).expand checked delta))
    have same : normal (instantiate (expand r) (normal s)) = normal (instantiate r s) := normal_eq (by
      rw [expand_instantiate, expand_instantiate, expand_expand checked]
      exact HOL.BetaEtaSubstitution.instantiate_congr (expand_normal checked s) (.refl _))
    obtain ⟨least, computed⟩ := inserted.computes checked
    rw [same] at computed
    rw [normal_all] at derived
    refine ⟨((reads_erase (s := s) pure).instantiate (fills_single (reads_erase pr))).pure,
      max fuel (max environment.terms.length least), .node [⟨_, .all (reify a) (erase (normal s))⟩] _
        (.termApp (typeOf_eq_some.mpr ⟨protected_erase r pr, infer_erase r pr⟩)
          (delta_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) delta)
          (computed _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) ?_⟩
    rw [List.forall_mem_singleton]
    exact derived.mono fun _ _ => rule_mono (Nat.le_max_left _ _)
  known {Δ _ _ _ σ _} found reads := (accepted_iff checked).mpr fun _ => by
    obtain ⟨bound, q, computed, written⟩ := (reads.inContext Δ).normalizes checked
    refine ⟨(reads.inContext Δ).pure, bound, derives_instance σ.length rfl (written.extend (generic d))
      (.node [] _ (.known found ?_) (by simp))⟩
    rw [normalize_typeAlls, computed bound (Nat.le_refl _)]
    rfl

/-! ## It is contained in the others -/

section
variable {E : Sequents environment d} (theory : Theory environment E) (checked : Checked environment)
include theory checked

/-- A sequent of simply typed propositions is in the set when the kernel's sequent of their normal forms is. -/
theorem Theory.of_holds {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {s : STerm environment Δ .prop}
    (pures : ∀ r ∈ s :: hs, Pure r) {n : Nat} (holds : Holds E ⟨d, Δ.map reify, (hs.map erase).map (final environment)⟩
      (final environment (erase s)) n) : E Δ hs s := by
  obtain ⟨s', states, found⟩ := holds (σ := generic d) (Δ := Δ) hs generic_length (fits_reify Δ) (by
    intro h mem
    obtain ⟨t, inner, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, member, rfl⟩ := List.mem_map.mp inner
    exact ⟨normal r, r, (reads_erase (pures r (.tail _ member))).reads_final checked, member,
      .symm _ _ (expand_normal checked r)⟩) (List.replicate n .prop) (by simp)
  have reads := (reads_erase (pures s (.head _))).reads_final checked
  obtain rfl := reads.unique_at (states.reads (states.none reads))
  exact theory.conversion (pures s (.head _)) found (expand_normal checked s)

/-- So is a closed one when the kernel has it with quantifiers over the type variables in front. -/
theorem Theory.of_holds_closed {s : ClosedTerm (Constant environment) .prop} (pure : Pure s) {n : Nat}
    (holds : Holds E ⟨0, [], []⟩ (typeAlls d (final environment (erase s))) n) : E [] [] s := by
  have reads := (reads_erase pure).reads_final checked
  have length : n = d := by
    obtain ⟨_, states, -⟩ := holds (σ := []) (Δ := []) [] rfl .nil (by simp) (List.replicate n .prop) (by simp)
    obtain ⟨us, vs, same, size, states⟩ := states.of_typeAlls
    obtain rfl := states.none reads
    simpa [size] using congrArg List.length same
  obtain ⟨s', states, found⟩ := holds (σ := []) (Δ := []) [] rfl .nil (by simp) (generic d).reverse
    (by simp [generic_length, length])
  obtain ⟨us, vs, same, -, states⟩ := states.of_typeAlls
  obtain rfl := states.none reads
  rw [List.append_nil] at same
  rw [← same, List.reverse_reverse, List.append_nil] at states
  obtain rfl := reads.unique_at (states.reads rfl)
  exact theory.conversion pure found (expand_normal checked s)

/-- **A sequent of simply typed propositions that the kernel accepts is in the set.** -/
theorem Theory.of_accepts {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)}
    {s : STerm environment Δ .prop} (pures : ∀ r ∈ s :: hs, Pure r)
    (accepted : Accepts environment ⟨d, Δ.map reify, hs.map erase⟩ (erase s)) : E Δ hs s := by
  have computes : ∀ t ∈ erase s :: hs.map erase, Computes environment t (final environment t) := by
    intro t mem
    obtain ⟨r, member, rfl⟩ := List.mem_map.mp (show t ∈ (s :: hs).map erase from mem)
    exact computes_erase checked (pures r member)
  obtain ⟨fuel, derived⟩ := (accepts_iff_final computes).mp accepted
  obtain ⟨n, holds⟩ := theory.of_derives checked derived
  exact theory.of_holds checked pures holds

/-- **So is a closed proposition for which the checker accepts a proof** with quantifiers over its type variables in
front. -/
theorem Theory.of_checkProof {q : Tm} {s : ClosedTerm (Constant environment) .prop}
    (reads : Reads environment (generic d) [] q s) {fuel : Nat} {proof : Pf} (arguments : TypeArguments 0 proof)
    (accepted : checkProof environment fuel 0 [] [] proof (typeAlls d q) = true) : E [] [] s := by
  simp only [checkProof, normalize_typeAlls] at accepted
  split at accepted
  · rename_i found
    obtain ⟨q, computed, rfl⟩ := Option.map_eq_some_iff.mp found
    have proves := proves_of_infer (context := ⟨0, [], []⟩) (of_decide_eq_true accepted)
    obtain ⟨n, holds⟩ := theory.of_proves checked proves arguments
    rw [← final_of_normalize computed, reads.final_eq checked, ← (reads_erase reads.pure).final_eq checked] at holds
    exact theory.of_holds_closed checked reads.pure holds
  · cases accepted
end

/-- **The kernel accepts a sequent when it is in every simply typed logic of the environment.** -/
theorem accepts_iff_least (checked : Checked environment) {Δ : Ctx (Fin d ⊕ Nat)}
    {hs : List (STerm environment Δ .prop)} {s : STerm environment Δ .prop} (pures : ∀ r ∈ s :: hs, Pure r) :
    Accepts environment ⟨d, Δ.map reify, hs.map erase⟩ (erase s) ↔
      ∀ E : Sequents environment d, Theory environment E → E Δ hs s :=
  ⟨fun accepted _ theory => theory.of_accepts checked pures accepted,
    fun least => (least _ (accepted_theory checked) fun r mem => pures r (.tail _ mem)).2⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
