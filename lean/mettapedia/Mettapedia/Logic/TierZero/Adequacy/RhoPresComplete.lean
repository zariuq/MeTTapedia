module

public import Mettapedia.Logic.TierZero.Adequacy.RhoPresSound
public import Mettapedia.GSLT.Contracts.PaperRhoAdequacy

/-!
# The rho calculus as a tier-0 presentation: completeness of congruence

`SCong` and `SNameEq` are the paper's congruence and name equivalence with the quote/dequote law on
quotations only, `@*@P ≡N @P`: exactly the laws of `rhoPres`, one constructor per rule, so a proof
of either is a derivation (`SCong.derivG`, `SNameEq.derivG`), and `sc_sound`'s invariant shows they
keep sealing (`SCong.sealed_eq`).

On sealed processes nothing is lost. The in-tree canonical form of the paper's calculus
(`PaperRho.Adequacy`: `canonicalize` of the encoding, read back by `decodeProcess`) is reached from a
sealed process by `SCong` (`norm_proc`, `norm_name`): the readback's quote/dequote steps are at
quotations, because a sealed quotation's code is closed. Two congruent processes have one canonical
form (`Congruence.canonicalize_eq`), so the paper's congruence between sealed processes is derivable
(`sc_complete`, `ne_complete`).

Negative example: `y ≡N @*y` for a bound name `y` is the paper's (`NameEquivalence.quote_drop`) but no
derivation gives it: its left side is sealed at depth `1`, its right side is not, and every derivable
equivalence keeps sealing.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.Contracts.PaperRho
open Mettapedia.GSLT.Contracts.PaperRho.Adequacy
open Mettapedia.GSLT.Contracts.PaperRho.PatternBoundary
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (finishNormalizeReflectiveApply)

/-! ## Derivations from cited terms -/

/-- **Derivable from cited terms**: some list of `given` facts derives `j`. -/
def DerivG (fr : Frame) (j : Tm) : Prop := ∃ gs, (∀ g ∈ gs, IsGiven g) ∧ Derivable (rhoPres fr) gs j

theorem derivable_mono {P : Presentation.{0}} {hs hs' : List P.J} (sub : ∀ h ∈ hs, h ∈ hs') {j : P.J}
    (d : Derivable P hs j) : Derivable P hs' j := by
  induction d with
  | hyp m => exact .hyp (sub _ m)
  | rule hi _ ih => exact .rule hi fun p m s => ih p m s

theorem derivG_all {fr : Frame} : ∀ {ps : List Tm}, (∀ p ∈ ps, DerivG fr p) →
    ∃ gs, (∀ g ∈ gs, IsGiven g) ∧ ∀ p ∈ ps, Derivable (rhoPres fr) gs p
  | [], _ => ⟨[], by simp, by simp⟩
  | p :: ps, h => by
      obtain ⟨g₁, i₁, d₁⟩ := h p List.mem_cons_self
      obtain ⟨g₂, i₂, d₂⟩ := derivG_all (ps := ps) fun q m => h q (List.mem_cons_of_mem _ m)
      refine ⟨g₁ ++ g₂, fun g m => ?_, fun q m => ?_⟩
      · rcases List.mem_append.mp m with m | m
        · exact i₁ g m
        · exact i₂ g m
      · rcases List.mem_cons.mp m with rfl | m
        · exact derivable_mono (fun g m => List.mem_append_left _ m) d₁
        · exact derivable_mono (fun g m => List.mem_append_right _ m) (d₂ q m)

/-- A cited term. -/
theorem derivG_given (fr : Frame) (t : Tm) : DerivG fr (givenTm t) :=
  ⟨[givenTm t], by simp [IsGiven], .hyp (by simp)⟩

/-- **A rule applied to derivable premises.** -/
theorem derivG_rule {fr : Frame} {r : String} {ru : Rule} (hr : rhoTable r = some ru) {a ps : List Tm}
    {c : Tm} (hi : ru.instance fr a = some (ps, c)) (hps : ∀ p ∈ ps, DerivG fr p) : DerivG fr c := by
  obtain ⟨gs, ig, ds⟩ := derivG_all hps
  refine ⟨gs, ig, .rule (r := r) (a := a) (ps := ps) ?_ fun p m _ => ds p m⟩
  change (match rhoTable r with
    | some ru => ru.instance fr a
    | none => none) = some (ps, c)
  rw [hr]
  exact hi

attribute [local simp] Rule.instance Rule.kinds Premise.kind instKinds instAll substOf inst_pex inst_pbnd
  inst_psym inst_pv scJ neJ subJ stepJ runJ pjd parP sendP recvP absP dropP quoteP nilP holeP givenPat

variable {fr : Frame}

theorem dsc_refl (P : Tm) : DerivG fr (scT P P) :=
  derivG_rule (r := "rho:sc.refl") (ru := scReflRule) rfl (a := [P]) (by simp [scReflRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact derivG_given fr P)

theorem dsc_symm {P Q : Tm} (h : DerivG fr (scT P Q)) : DerivG fr (scT Q P) :=
  derivG_rule (r := "rho:sc.symm") (ru := scSymmRule) rfl (a := [P, Q]) (by simp [scSymmRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact h)

theorem dsc_trans {P Q R : Tm} (h₁ : DerivG fr (scT P Q)) (h₂ : DerivG fr (scT Q R)) :
    DerivG fr (scT P R) :=
  derivG_rule (r := "rho:sc.trans") (ru := scTransRule) rfl (a := [P, Q, R]) (by simp [scTransRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact ⟨h₁, h₂⟩)

theorem dsc_unit (P : Tm) : DerivG fr (scT (parT P nilT) P) :=
  derivG_rule (r := "rho:sc.unit") (ru := scUnitRule) rfl (a := [P]) (by simp [scUnitRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact derivG_given fr P)

theorem dsc_swap (P Q : Tm) : DerivG fr (scT (parT P Q) (parT Q P)) :=
  derivG_rule (r := "rho:sc.swap") (ru := scSwapRule) rfl (a := [P, Q]) (by simp [scSwapRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact ⟨derivG_given fr P, derivG_given fr Q⟩)

theorem dsc_assoc (P Q R : Tm) : DerivG fr (scT (parT (parT P Q) R) (parT P (parT Q R))) :=
  derivG_rule (r := "rho:sc.assoc") (ru := scAssocRule) rfl (a := [P, Q, R]) (by simp [scAssocRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact ⟨derivG_given fr P, derivG_given fr Q, derivG_given fr R⟩)

theorem dsc_par {P P' Q Q' : Tm} (h₁ : DerivG fr (scT P P')) (h₂ : DerivG fr (scT Q Q')) :
    DerivG fr (scT (parT P Q) (parT P' Q')) :=
  derivG_rule (r := "rho:sc.par") (ru := scParRule) rfl (a := [P, P', Q, Q']) (by simp [scParRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact ⟨h₁, h₂⟩)

theorem dsc_send {X Y P Q : Tm} (h₁ : DerivG fr (neT X Y)) (h₂ : DerivG fr (scT P Q)) :
    DerivG fr (scT (sendT X P) (sendT Y Q)) :=
  derivG_rule (r := "rho:sc.send") (ru := scSendRule) rfl (a := [X, Y, P, Q]) (by simp [scSendRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact ⟨h₁, h₂⟩)

theorem dsc_recv {X Y P Q : Tm} (h₁ : DerivG fr (neT X Y)) (h₂ : DerivG fr (scT P Q)) :
    DerivG fr (scT (recvT X P) (recvT Y Q)) :=
  derivG_rule (r := "rho:sc.recv") (ru := scRecvRule) rfl (a := [X, Y, P, Q]) (by simp [scRecvRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact ⟨h₁, h₂⟩)

theorem dsc_drop {X Y : Tm} (h : DerivG fr (neT X Y)) : DerivG fr (scT (dropT X) (dropT Y)) :=
  derivG_rule (r := "rho:sc.drop") (ru := scDropRule) rfl (a := [X, Y]) (by simp [scDropRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact h)

theorem dne_refl (X : Tm) : DerivG fr (neT X X) :=
  derivG_rule (r := "rho:ne.refl") (ru := neReflRule) rfl (a := [X]) (by simp [neReflRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact derivG_given fr X)

theorem dne_symm {X Y : Tm} (h : DerivG fr (neT X Y)) : DerivG fr (neT Y X) :=
  derivG_rule (r := "rho:ne.symm") (ru := neSymmRule) rfl (a := [X, Y]) (by simp [neSymmRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact h)

theorem dne_trans {X Y Z : Tm} (h₁ : DerivG fr (neT X Y)) (h₂ : DerivG fr (neT Y Z)) :
    DerivG fr (neT X Z) :=
  derivG_rule (r := "rho:ne.trans") (ru := neTransRule) rfl (a := [X, Y, Z]) (by simp [neTransRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact ⟨h₁, h₂⟩)

theorem dne_quoteDrop (P : Tm) : DerivG fr (neT (quoteT (dropT (quoteT P))) (quoteT P)) :=
  derivG_rule (r := "rho:ne.quote-drop") (ru := neQuoteDropRule) rfl (a := [P])
    (by simp [neQuoteDropRule]; exact ⟨rfl, rfl⟩) (by simp; exact derivG_given fr P)

theorem dne_quote {P Q : Tm} (h : DerivG fr (scT P Q)) : DerivG fr (neT (quoteT P) (quoteT Q)) :=
  derivG_rule (r := "rho:ne.quote") (ru := neQuoteRule) rfl (a := [P, Q]) (by simp [neQuoteRule]; exact ⟨rfl, rfl⟩)
    (by simp; exact h)


/-! ## The presentation's congruence on the paper's syntax -/

mutual

/-- **The congruence of `rhoPres`** on the paper's syntax: the paper's congruence, with its
quote/dequote law on quotations. -/
inductive SCong : Process → Process → Prop
  | refl (p : Process) : SCong p p
  | symm {p q : Process} : SCong p q → SCong q p
  | trans {p q r : Process} : SCong p q → SCong q r → SCong p r
  | unit (p : Process) : SCong (.par p .zero) p
  | swap (p q : Process) : SCong (.par p q) (.par q p)
  | assoc (p q r : Process) : SCong (.par (.par p q) r) (.par p (.par q r))
  | par {p p' q q' : Process} : SCong p p' → SCong q q' → SCong (.par p q) (.par p' q')
  | send {x y : Name} {p q : Process} : SNameEq x y → SCong p q → SCong (.send x p) (.send y q)
  | receive {x y : Name} {p q : Process} : SNameEq x y → SCong p q → SCong (.receive x p) (.receive y q)
  | drop {x y : Name} : SNameEq x y → SCong (.drop x) (.drop y)

/-- **The name equivalence of `rhoPres`.** -/
inductive SNameEq : Name → Name → Prop
  | refl (x : Name) : SNameEq x x
  | symm {x y : Name} : SNameEq x y → SNameEq y x
  | trans {x y z : Name} : SNameEq x y → SNameEq y z → SNameEq x z
  | quote_drop (p : Process) : SNameEq (.quote (.drop (.quote p))) (.quote p)
  | quote {p q : Process} : SCong p q → SNameEq (.quote p) (.quote q)

end

mutual

/-- **A proof of `SCong` is a derivation.** -/
theorem SCong.derivG {fr : Frame} : ∀ {p q : Process}, SCong p q → DerivG fr (scT (procT p) (procT q))
  | _, _, .refl _ => dsc_refl _
  | _, _, .symm h => dsc_symm (SCong.derivG h)
  | _, _, .trans h₁ h₂ => dsc_trans (SCong.derivG h₁) (SCong.derivG h₂)
  | _, _, .unit p => dsc_unit (procT p)
  | _, _, .swap p q => dsc_swap (procT p) (procT q)
  | _, _, .assoc p q r => dsc_assoc (procT p) (procT q) (procT r)
  | _, _, .par h₁ h₂ => dsc_par (SCong.derivG h₁) (SCong.derivG h₂)
  | _, _, .send h₁ h₂ => dsc_send (SNameEq.derivG h₁) (SCong.derivG h₂)
  | _, _, .receive h₁ h₂ => dsc_recv (SNameEq.derivG h₁) (SCong.derivG h₂)
  | _, _, .drop h => dsc_drop (SNameEq.derivG h)

/-- **A proof of `SNameEq` is a derivation.** -/
theorem SNameEq.derivG {fr : Frame} : ∀ {x y : Name}, SNameEq x y → DerivG fr (neT (nameT x) (nameT y))
  | _, _, .refl _ => dne_refl _
  | _, _, .symm h => dne_symm (SNameEq.derivG h)
  | _, _, .trans h₁ h₂ => dne_trans (SNameEq.derivG h₁) (SNameEq.derivG h₂)
  | _, _, .quote_drop p => dne_quoteDrop (procT p)
  | _, _, .quote h => dne_quote (SCong.derivG h)

end

mutual

/-- `SCong` keeps sealing, at every depth. -/
theorem SCong.sealed_eq : ∀ {p q : Process}, SCong p q → ∀ d, sealedP d p = sealedP d q
  | _, _, .refl _ => fun _ => rfl
  | _, _, .symm h => fun d => (SCong.sealed_eq h d).symm
  | _, _, .trans h₁ h₂ => fun d => (SCong.sealed_eq h₁ d).trans (SCong.sealed_eq h₂ d)
  | _, _, .unit _ => fun d => by simp [sealedP]
  | _, _, .swap _ _ => fun d => by simp [sealedP, Bool.and_comm]
  | _, _, .assoc _ _ _ => fun d => by simp [sealedP, Bool.and_assoc]
  | _, _, .par h₁ h₂ => fun d => by simp [sealedP, SCong.sealed_eq h₁ d, SCong.sealed_eq h₂ d]
  | _, _, .send h₁ h₂ => fun d => by simp [sealedP, SNameEq.sealed_eq h₁ d, SCong.sealed_eq h₂ d]
  | _, _, .receive h₁ h₂ => fun d => by
      simp [sealedP, SNameEq.sealed_eq h₁ d, SCong.sealed_eq h₂ (d + 1)]
  | _, _, .drop h => fun d => by simp [sealedP, SNameEq.sealed_eq h d]

/-- `SNameEq` keeps sealing, at every depth. -/
theorem SNameEq.sealed_eq : ∀ {x y : Name}, SNameEq x y → ∀ d, sealedN d x = sealedN d y
  | _, _, .refl _ => fun _ => rfl
  | _, _, .symm h => fun d => (SNameEq.sealed_eq h d).symm
  | _, _, .trans h₁ h₂ => fun d => (SNameEq.sealed_eq h₁ d).trans (SNameEq.sealed_eq h₂ d)
  | _, _, .quote_drop _ => fun _ => by simp [sealedN, sealedP]
  | _, _, .quote h => fun _ => by simp [sealedN, SCong.sealed_eq h 0]

end

mutual

/-- `SCong` is the paper's congruence on its laws. -/
theorem SCong.congruence : ∀ {p q : Process}, SCong p q → Congruence p q
  | _, _, .refl _ => .refl _
  | _, _, .symm h => .symm (SCong.congruence h)
  | _, _, .trans h₁ h₂ => .trans (SCong.congruence h₁) (SCong.congruence h₂)
  | _, _, .unit p => .unit p
  | _, _, .swap p q => .swap p q
  | _, _, .assoc p q r => .assoc p q r
  | _, _, .par h₁ h₂ => .par (SCong.congruence h₁) (SCong.congruence h₂)
  | _, _, .send h₁ h₂ => .send (SNameEq.nameEquivalence h₁) (SCong.congruence h₂)
  | _, _, .receive h₁ h₂ => .receive (SNameEq.nameEquivalence h₁) (SCong.congruence h₂)
  | _, _, .drop h => .drop (SNameEq.nameEquivalence h)

theorem SNameEq.nameEquivalence : ∀ {x y : Name}, SNameEq x y → NameEquivalence x y
  | _, _, .refl _ => .refl _
  | _, _, .symm h => .symm (SNameEq.nameEquivalence h)
  | _, _, .trans h₁ h₂ => .trans (SNameEq.nameEquivalence h₁) (SNameEq.nameEquivalence h₂)
  | _, _, .quote_drop p => .quote_drop (.quote p)
  | _, _, .quote h => .quote (SCong.congruence h)

end

/-! ## Parallel composition of lists -/

theorem scong_parallelOf_append (ps qs : List Process) :
    SCong (parallelOf (ps ++ qs)) (.par (parallelOf ps) (parallelOf qs)) := by
  induction ps with
  | nil => exact .symm (.trans (.swap _ _) (.unit _))
  | cons p ps ih => exact .trans (.par (.refl p) ih) (.symm (.assoc _ _ _))

theorem scong_parallelOf_perm {ps qs : List Process} (permutation : ps.Perm qs) :
    SCong (parallelOf ps) (parallelOf qs) := by
  induction permutation with
  | nil => exact .refl _
  | cons p _ ih => exact .par (.refl p) ih
  | swap p q rest =>
      exact .trans (.symm (.assoc _ _ _)) (.trans (.par (.swap _ _) (.refl _)) (.assoc _ _ _))
  | trans _ _ first second => exact .trans first second

theorem forall₂_perm' {R : Pattern → Process → Prop} {members members' : List Pattern}
    {ps : List Process} (each : List.Forall₂ R members ps) (permutation : members.Perm members') :
    ∃ ps', List.Forall₂ R members' ps' ∧ ps.Perm ps' := by
  obtain ⟨ps', each', permuted⟩ := List.perm_comp_forall₂ permutation.symm each
  exact ⟨ps', each', permuted.symm⟩

theorem unitName' :
    rhoReflectivePresentation.toReflectivePresentationDecl.parallelUnitConstructor = "PZero" := rfl

theorem scong_filter_unit {members : List Pattern} {ps : List Process}
    (each : List.Forall₂ (fun member q => decodeProcess member = some q) members ps) :
    ∃ kept, List.Forall₂ (fun member q => decodeProcess member = some q)
        (members.filter fun pattern => decide (¬ pattern = .apply "PZero" [])) kept ∧
      SCong (parallelOf ps) (parallelOf kept) := by
  induction each with
  | nil => exact ⟨[], .nil, .refl _⟩
  | @cons member q members qs head _ ih =>
      obtain ⟨kept, keptEach, keptCongruent⟩ := ih
      by_cases unit : member = .apply "PZero" []
      · subst unit
        simp only [decodeProcess_zero, Option.some.injEq] at head
        subst head
        rw [List.filter_cons_of_neg (by simp)]
        exact ⟨kept, keptEach, .trans (.trans (.swap _ _) (.unit _)) keptCongruent⟩
      · rw [List.filter_cons_of_pos (by simp [unit])]
        exact ⟨q :: kept, .cons head keptEach, .par (.refl q) keptCongruent⟩

theorem scong_parallelContents {pattern : Pattern} {p : Process}
    (decoded : decodeProcess pattern = some p) :
    ∃ ps, List.Forall₂ (fun member q => decodeProcess member = some q)
        (parallelContents rhoReflectivePresentation [pattern]) ps ∧
      SCong p (parallelOf ps) := by
  by_cases isUnit : pattern = .apply "PZero" []
  · subst isUnit
    simp only [decodeProcess_zero, Option.some.injEq] at decoded
    subst decoded
    refine ⟨[], ?_, .refl _⟩
    simp [parallelContents, parallelSplice, rhoReflectivePresentation]
  by_cases isParallel : ∃ members, pattern = .collection .hashBag members none
  · obtain ⟨members, rfl⟩ := isParallel
    rw [decodeProcess_parallel, decodeMembers_eq_some] at decoded
    obtain ⟨ps, each, rfl⟩ := decoded
    have contents : parallelContents rhoReflectivePresentation [.collection .hashBag members none] =
        members.filter fun pattern => decide (¬ pattern = .apply "PZero" []) := by
      simp only [parallelContents, List.flatMap_singleton, parallelSplice,
        rhoReflectivePresentation]
      apply List.filter_congr
      intro pattern _
      by_cases same : pattern = .apply "PZero" [] <;> simp [same]
    rw [contents]
    obtain ⟨kept, keptEach, keptCongruent⟩ := scong_filter_unit each
    exact ⟨kept, keptEach, keptCongruent⟩
  · have splice : parallelSplice rhoReflectivePresentation pattern = [pattern] :=
      parallelSplice_eq_singleton_of_not_parallel _ pattern (by
        intro members same
        exact isParallel ⟨members, same⟩)
    refine ⟨[p], ?_, .symm (.unit p)⟩
    have contents : parallelContents rhoReflectivePresentation [pattern] = [pattern] := by
      unfold parallelContents
      rw [List.flatMap_singleton, splice, List.filter_cons, unitName']
      simp [isUnit]
    rw [contents]
    exact .cons decoded .nil

theorem scong_collapseParallel {members : List Pattern} {ps : List Process}
    (each : List.Forall₂ (fun member q => decodeProcess member = some q) members ps) :
    ∃ p, decodeProcess (collapseParallel rhoReflectivePresentation members) = some p ∧
      SCong p (parallelOf ps) := by
  match members, ps, each with
  | [], [], .nil => exact ⟨.zero, by rfl, .refl _⟩
  | [member], [q], .cons head .nil => exact ⟨q, head, .symm (.unit q)⟩
  | first :: second :: rest, ps, each =>
      refine ⟨parallelOf ps, ?_, .refl _⟩
      change decodeProcess (.collection .hashBag (first :: second :: rest) none) = _
      rw [decodeProcess_parallel, decodeMembers_eq_some]
      exact ⟨ps, each, rfl⟩

/-! ## A sealed process reaches its canonical form -/

theorem bound_not_sealed0 {i : ℕ} : sealedN 0 (.bound i) = false := by simp [sealedN]

mutual

/-- **A sealed process reaches the readback of its canonical form by `SCong`.** -/
theorem norm_proc : ∀ (d : ℕ) (p : Process), sealedP d p = true →
    ∃ p', decodeProcess (canonicalize rhoReflectivePresentation (encodeProcess p)) = some p' ∧ SCong p p'
  | _, .zero, _ => ⟨.zero, by rw [canonicalize_zero]; rfl, .refl _⟩
  | d, .send x q, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      obtain ⟨x', nameDecoded, nameSame⟩ := norm_name d x h.1
      obtain ⟨q', decoded, same⟩ := norm_proc d q h.2
      exact ⟨.send x' q', by simp [canonicalize_send, nameDecoded, decoded], .send nameSame same⟩
  | d, .receive x q, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      obtain ⟨x', nameDecoded, nameSame⟩ := norm_name d x h.1
      obtain ⟨q', decoded, same⟩ := norm_proc (d + 1) q h.2
      exact ⟨.receive x' q', by simp [canonicalize_receive, nameDecoded, decoded], .receive nameSame same⟩
  | d, .drop x, h => by
      obtain ⟨x', nameDecoded, nameSame⟩ := norm_name d x (by simpa [sealedP] using h)
      exact ⟨.drop x', by simp [canonicalize_drop, nameDecoded], .drop nameSame⟩
  | d, .par a b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      obtain ⟨a', aDecoded, aSame⟩ := norm_proc d a h.1
      obtain ⟨b', bDecoded, bSame⟩ := norm_proc d b h.2
      obtain ⟨as, aEach, aParallel⟩ := scong_parallelContents aDecoded
      obtain ⟨bs, bEach, bParallel⟩ := scong_parallelContents bDecoded
      have joined : List.Forall₂ (fun member q => decodeProcess member = some q)
          (parallelContents rhoReflectivePresentation
              [canonicalize rhoReflectivePresentation (encodeProcess a)] ++
            parallelContents rhoReflectivePresentation
              [canonicalize rhoReflectivePresentation (encodeProcess b)]) (as ++ bs) :=
        List.rel_append aEach bEach
      rw [← parallelContents_append] at joined
      obtain ⟨sorted, sortedEach, sortedPerm⟩ := forall₂_perm' joined
        (sortPatterns_perm (parallelContents rhoReflectivePresentation
          ([canonicalize rhoReflectivePresentation (encodeProcess a)] ++
            [canonicalize rhoReflectivePresentation (encodeProcess b)]))).symm
      obtain ⟨p', decoded, same⟩ := scong_collapseParallel sortedEach
      refine ⟨p', ?_, ?_⟩
      · rw [canonicalize_par]
        exact decoded
      · exact .trans (.par (aSame.trans aParallel) (bSame.trans bParallel))
          (.trans (.symm (scong_parallelOf_append as bs))
            (.trans (scong_parallelOf_perm sortedPerm) (.symm same)))

/-- **A sealed name reaches the readback of its canonical form by `SNameEq`.** The quote/dequote
step happens at a quotation: the code is closed, so the name it drops is no bound name. -/
theorem norm_name : ∀ (d : ℕ) (x : Name), sealedN d x = true →
    ∃ x', decodeName (canonicalize rhoReflectivePresentation (encodeName x)) = some x' ∧ SNameEq x x'
  | _, .bound index, _ => ⟨.bound index, by rw [canonicalize_bound]; rfl, .refl _⟩
  | _, .quote code, h => by
      have hc : sealedP 0 code = true := by simpa [sealedN] using h
      obtain ⟨code', decoded, same⟩ := norm_proc 0 code hc
      rw [canonicalize_quote]
      rcases Mettapedia.OSLF.MeTTaIL.ReflectiveCoherent.finish_cases
          (declaration := rhoReflectivePresentation) "NQuote"
          [canonicalize rhoReflectivePresentation (encodeProcess code)] with
        plain | ⟨name, _, single, finished⟩
      · rw [plain]
        exact ⟨.quote code', by simp [decoded], .quote same⟩
      · rw [finished]
        simp only [List.cons.injEq, and_true] at single
        rw [single] at decoded
        change decodeProcess (.apply "PDrop" [name]) = some code' at decoded
        rw [decodeProcess_drop, Option.map_eq_some_iff] at decoded
        obtain ⟨x', nameDecoded, rfl⟩ := decoded
        have sealedDrop : sealedP 0 (.drop x') = true := by rw [← same.sealed_eq 0]; exact hc
        have sx : sealedN 0 x' = true := by simpa [sealedP] using sealedDrop
        cases x' with
        | bound i => simp [sealedN] at sx
        | quote c =>
            exact ⟨.quote c, nameDecoded, .trans (.quote same) (.quote_drop c)⟩

end

/-! ## Completeness of congruence on sealed processes -/

/-- **The paper's congruence between sealed processes is `SCong`.** -/
theorem scong_of_congruence {p q : Process} (c : Congruence p q) {d : ℕ} (sp : sealedP d p = true)
    (sq : sealedP d q = true) : SCong p q := by
  obtain ⟨p', hp, ep⟩ := norm_proc d p sp
  obtain ⟨q', hq, eq⟩ := norm_proc d q sq
  rw [Congruence.canonicalize_eq c, hq, Option.some.injEq] at hp
  subst hp
  exact ep.trans eq.symm

/-- **The paper's name equivalence between sealed names is `SNameEq`.** -/
theorem snameEq_of_nameEquivalence {x y : Name} (c : NameEquivalence x y) {d : ℕ}
    (sx : sealedN d x = true) (sy : sealedN d y = true) : SNameEq x y := by
  obtain ⟨x', hx, ex⟩ := norm_name d x sx
  obtain ⟨y', hy, ey⟩ := norm_name d y sy
  rw [NameEquivalence.canonicalize_eq c, hy, Option.some.injEq] at hx
  subst hx
  exact ex.trans ey.symm

/-- **Structural congruence is complete on sealed processes.** -/
theorem sc_complete {fr : Frame} {p q : Process} (c : Congruence p q) {d : ℕ} (sp : sealedP d p = true)
    (sq : sealedP d q = true) : DerivG fr (scT (procT p) (procT q)) :=
  (scong_of_congruence c sp sq).derivG

/-- **Name equivalence is complete on sealed names.** -/
theorem ne_complete {fr : Frame} {x y : Name} (c : NameEquivalence x y) {d : ℕ}
    (sx : sealedN d x = true) (sy : sealedN d y = true) : DerivG fr (neT (nameT x) (nameT y)) :=
  (snameEq_of_nameEquivalence c sx sy).derivG

end Mettapedia.Logic.TierZero.Adequacy.Rho
