module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.Terms
public import Mettapedia.OSLF.Syntax.ContextualFamilySupport
public import TCalcSpec.Theory

/-!
# The specification's check writes out terms by instantiation

The reference specification decides a firing by a check that writes each term out under the
solution its solver ends with (`hoWrite`): instantiate (`hoInstance`), then perform the applications
that exposes (`hoNormFuel`, with a number of steps). The specification proves that this agrees with
writing out by structure (`hoSW`) on the terms the check reads (`TCalcSpec.Theory.hoWrite_sw`), given
side conditions:
* every value of the solution is written out;
* the term has nothing to perform and no copied text;
* the solution is η-long on the term;
* enough steps.

Erased terms meet every side condition, and so does the solution an assignment determines
(`solutionOf`):
* an erased term has nothing to perform (`erase_normal`): the symbols exclude `@apply`, and an
  unknown is applied only to its arguments;
* it has no copied text (`erase_noText`);
* no application in it has a bound variable for its head (`erase_noBVarHead`);
* each unknown applied in it is applied to as many arguments as its metavariable has parameters
  (`heads_erase`).

Hence **the check's writing out of an erased closed term is the erasure of its instance**
(`hoWrite_erase`), with enough steps. Composed with `erase_instantiate` and `solves_iff`, the
check's equations hold exactly when the assignment solves the calculus's equations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder

/-! ## Lists of raw terms -/

theorem hoIsNormalList_iff : ∀ ts : List Raw, hoIsNormalList ts = true ↔ ∀ t ∈ ts, hoIsNormal t = true
  | [] => by simp [hoIsNormalList]
  | t :: ts => by simp [hoIsNormalList, hoIsNormalList_iff ts]

theorem hoHasTextList_iff : ∀ ts : List Raw, hoHasTextList ts = false ↔ ∀ t ∈ ts, hoHasText t = false
  | [] => by simp [hoHasTextList]
  | t :: ts => by simp [hoHasTextList, hoHasTextList_iff ts]

theorem hoNoBVarHeadList_iff : ∀ ts : List Raw,
    hoNoBVarHeadList ts = true ↔ ∀ t ∈ ts, hoNoBVarHead t = true
  | [] => by simp [hoNoBVarHeadList]
  | t :: ts => by simp [hoNoBVarHeadList, hoNoBVarHeadList_iff ts]

theorem mem_hoHeadsList_iff : ∀ (ts : List Raw) (p : TCalcSpec.VarKey × List Raw),
    p ∈ hoHeadsList ts ↔ ∃ t ∈ ts, p ∈ hoHeads t
  | [], _ => by simp [hoHeadsList]
  | t :: ts, p => by simp [hoHeadsList, mem_hoHeadsList_iff ts p]

/-! ## Erased terms meet the side conditions -/

section Shapes

variable {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey)

/-- The written arguments of an applied unknown: the reversed argument list is not empty. -/
theorem reverse_split {α : Type} (a : α) (rest : List α) :
    ∃ r rr, (a :: rest).reverse = r :: rr :=
  List.exists_cons_of_ne_nil (by simp)

mutual
/-- **An erased term has nothing left to perform.** -/
theorem erase_normal : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s), hoIsNormal (erase key t) = true
  | _, _, .var _ => rfl
  | _, _, .op (.inl (.app f _)) args => by
      have inner := (hoIsNormalList_iff _).mpr (eraseArgs_normal args)
      show hoIsNormal (TCalcSpec.Term.app f.1 (eraseArgs key args)) = true
      simp [hoIsNormal, inner, f.2.1, f.2.2]
  | _, _, .op (.inl .lam) (.cons body .nil) => erase_normal body
  | _, _, .op (.inl (.code _)) _ | _, _, .op (.inl (.str _)) _ | _, _, .op (.inl (.name _)) _
  | _, _, .op (.inl (.fresh _)) _ => rfl
  | _, _, .op (.inr (.mk v)) args => by
      have inner := eraseArgs_normal args
      show hoIsNormal (metaApp (key v) (eraseArgs key args)) = true
      cases arguments : eraseArgs key args with
      | nil => cases key v <;> rfl
      | cons a rest =>
          rw [arguments] at inner
          obtain ⟨r, rr, split⟩ := reverse_split a rest
          have reversed : ∀ t ∈ r :: rr, hoIsNormal t = true := by
            intro t member
            rw [← split, List.mem_reverse] at member
            exact inner t member
          have first := reversed r (List.mem_cons_self ..)
          have later := (hoIsNormalList_iff rr).mpr fun t member =>
            reversed t (List.mem_cons_of_mem _ member)
          simp only [metaApp]
          rw [split]
          cases key v <;> simp [hoIsNormal, hoIsNormalList, first, later, hoApplyArgsNormal,
            hoTermOfKey]

theorem eraseArgs_normal : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ), ∀ t ∈ eraseArgs key args, hoIsNormal t = true
  | _, _, .nil => by simp [eraseArgs]
  | _, _, .cons head tail => by
      have first := erase_normal head
      have rest := eraseArgs_normal tail
      intro t member
      simp only [eraseArgs, List.mem_cons] at member
      rcases member with same | later
      · rw [same]; exact first
      · exact rest t later
end

mutual
/-- **An erased term copies no text.** -/
theorem erase_noText : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s), hoHasText (erase key t) = false
  | _, _, .var _ => rfl
  | _, _, .op (.inl (.app f _)) args => by
      have inner := (hoHasTextList_iff _).mpr (eraseArgs_noText args)
      show hoHasText (TCalcSpec.Term.app f.1 (eraseArgs key args)) = false
      simp [hoHasText, inner, f.2.2]
  | _, _, .op (.inl .lam) (.cons body .nil) => erase_noText body
  | _, _, .op (.inl (.code _)) _ | _, _, .op (.inl (.str _)) _ | _, _, .op (.inl (.name _)) _
  | _, _, .op (.inl (.fresh _)) _ => rfl
  | _, _, .op (.inr (.mk v)) args => by
      have inner := eraseArgs_noText args
      show hoHasText (metaApp (key v) (eraseArgs key args)) = false
      cases arguments : eraseArgs key args with
      | nil => cases key v <;> rfl
      | cons a rest =>
          rw [arguments] at inner
          obtain ⟨r, rr, split⟩ := reverse_split a rest
          have reversed : ∀ t ∈ r :: rr, hoHasText t = false := by
            intro t member
            rw [← split, List.mem_reverse] at member
            exact inner t member
          have first := reversed r (List.mem_cons_self ..)
          have later := (hoHasTextList_iff rr).mpr fun t member =>
            reversed t (List.mem_cons_of_mem _ member)
          simp only [metaApp]
          rw [split]
          cases key v <;> simp [hoHasText, hoHasTextList, first, later, hoTermOfKey]

theorem eraseArgs_noText : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ), ∀ t ∈ eraseArgs key args, hoHasText t = false
  | _, _, .nil => by simp [eraseArgs]
  | _, _, .cons head tail => by
      have first := erase_noText head
      have rest := eraseArgs_noText tail
      intro t member
      simp only [eraseArgs, List.mem_cons] at member
      rcases member with same | later
      · rw [same]; exact first
      · exact rest t later
end

mutual
/-- **No application in an erased term has a bound variable for its head.** -/
theorem erase_noBVarHead : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s), hoNoBVarHead (erase key t) = true
  | _, _, .var _ => rfl
  | _, _, .op (.inl (.app f _)) args => by
      have inner := (hoNoBVarHeadList_iff _).mpr (eraseArgs_noBVarHead args)
      show hoNoBVarHead (TCalcSpec.Term.app f.1 (eraseArgs key args)) = true
      simp [hoNoBVarHead, inner, f.2.1]
  | _, _, .op (.inl .lam) (.cons body .nil) => erase_noBVarHead body
  | _, _, .op (.inl (.code _)) _ | _, _, .op (.inl (.str _)) _ | _, _, .op (.inl (.name _)) _
  | _, _, .op (.inl (.fresh _)) _ => rfl
  | _, _, .op (.inr (.mk v)) args => by
      have inner := eraseArgs_noBVarHead args
      show hoNoBVarHead (metaApp (key v) (eraseArgs key args)) = true
      cases arguments : eraseArgs key args with
      | nil => cases key v <;> rfl
      | cons a rest =>
          rw [arguments] at inner
          obtain ⟨r, rr, split⟩ := reverse_split a rest
          have reversed : ∀ t ∈ r :: rr, hoNoBVarHead t = true := by
            intro t member
            rw [← split, List.mem_reverse] at member
            exact inner t member
          have first := reversed r (List.mem_cons_self ..)
          have later := (hoNoBVarHeadList_iff rr).mpr fun t member =>
            reversed t (List.mem_cons_of_mem _ member)
          simp only [metaApp]
          rw [split]
          cases key v <;> simp [hoNoBVarHead, hoNoBVarHeadList, first, later, hoTermOfKey]

theorem eraseArgs_noBVarHead : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ),
    ∀ t ∈ eraseArgs key args, hoNoBVarHead t = true
  | _, _, .nil => by simp [eraseArgs]
  | _, _, .cons head tail => by
      have first := erase_noBVarHead head
      have rest := eraseArgs_noBVarHead tail
      intro t member
      simp only [eraseArgs, List.mem_cons] at member
      rcases member with same | later
      · rw [same]; exact first
      · exact rest t later
end

mutual
/-- **Each unknown applied in an erased term is applied to as many arguments as its metavariable
has parameters**, and that metavariable occurs in the term. -/
theorem heads_erase : ∀ {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s),
    ∀ p ∈ hoHeads (erase key t), ∃ v ∈ support t, p.1 = key v ∧ p.2.length = (decl v).1.length
  | _, _, .var _ => by simp [erase, hoHeads]
  | _, _, .op (.inl (.app f _)) args => by
      have inner := eraseArgs_heads args
      intro p member
      change p ∈ hoHeads (TCalcSpec.Term.app f.1 (eraseArgs key args)) at member
      simp only [hoHeads, hoHeadOf, f.2.1, ↓reduceIte, List.nil_append, mem_hoHeadsList_iff]
        at member
      obtain ⟨t, inside, found⟩ := member
      obtain ⟨v, occurs, rest⟩ := inner t inside p found
      exact ⟨v, by simpa [support] using occurs, rest⟩
  | _, _, .op (.inl .lam) (.cons body .nil) => by
      intro p member
      obtain ⟨v, occurs, rest⟩ := heads_erase body p member
      exact ⟨v, by simpa [support, supportArgs] using occurs, rest⟩
  | _, _, .op (.inl (.code _)) _ | _, _, .op (.inl (.str _)) _ | _, _, .op (.inl (.name _)) _
  | _, _, .op (.inl (.fresh _)) _ => by simp [erase, hoHeads]
  | _, _, .op (.inr (.mk v)) args => by
      have inner := eraseArgs_heads args
      have counted : (eraseArgs key args).length = (decl v).1.length := by
        rw [eraseArgs_length, List.length_map]
      intro p member
      change p ∈ hoHeads (metaApp (key v) (eraseArgs key args)) at member
      cases arguments : eraseArgs key args with
      | nil =>
          rw [arguments] at member
          cases known : key v <;> simp [metaApp, hoHeads, known, hoTermOfKey] at member
      | cons a rest =>
          rw [arguments] at member inner counted
          obtain ⟨r, rr, split⟩ := reverse_split a rest
          simp only [metaApp] at member
          rw [split] at member
          simp only [hoHeads, hoHeadOf, ↓reduceIte, keyOf_termOfKey,
            List.mem_append, List.mem_singleton, mem_hoHeadsList_iff] at member
          rcases member with own | ⟨t, inside, found⟩
          · refine ⟨v, by simp [support], by rw [own], ?_⟩
            rw [own, ← split, List.length_reverse, counted]
          · rcases List.mem_cons.mp inside with first | later
            · rw [first] at found
              cases known : key v <;> simp [hoHeads, known, hoTermOfKey] at found
            · have original : t ∈ a :: rest := by
                rw [← List.mem_reverse, split]
                exact later
              obtain ⟨u, occurs, rest⟩ := inner t original p found
              exact ⟨u, List.mem_cons_of_mem _ occurs, rest⟩

theorem eraseArgs_heads : ∀ {as : List (List Unit × Unit)} {Γ : Ctx tcalcSignature}
    (args : Args (signature tcalcSignature decl) as Γ),
    ∀ t ∈ eraseArgs key args, ∀ p ∈ hoHeads t,
      ∃ v ∈ supportArgs args, p.1 = key v ∧ p.2.length = (decl v).1.length
  | _, _, .nil => by simp [eraseArgs]
  | _, _, .cons head tail => by
      have first := heads_erase head
      have rest := eraseArgs_heads tail
      intro t member p found
      simp only [eraseArgs, List.mem_cons] at member
      rcases member with same | later
      · rw [same] at found
        obtain ⟨v, occurs, facts⟩ := first p found
        exact ⟨v, List.mem_append_left _ occurs, facts⟩
      · obtain ⟨v, occurs, facts⟩ := rest t later p found
        exact ⟨v, List.mem_append_right _ occurs, facts⟩
end

end Shapes

/-! ## The solution an assignment determines -/

section Solution

variable {V W : Type} {source : V → MetaArity tcalcSignature} {target : W → MetaArity tcalcSignature}
  (keySource : V → TCalcSpec.VarKey) (keyTarget : W → TCalcSpec.VarKey)

open Classical in
/-- **The specification's solution of an assignment**: each unknown of a metavariable stands for
the η-long erasure of its assignment; every other unknown stands for itself. -/
noncomputable def solutionOf (σ : Assignment source target) : HOSolution := fun k =>
  if found : ∃ v, keySource v = k then
    some (hoLams (source found.choose).1.length (erase keyTarget (σ found.choose)))
  else none

variable {keySource keyTarget}

theorem solutionOf_represents (injective : Function.Injective keySource)
    (σ : Assignment source target) :
    Represents keySource keyTarget σ (solutionOf keySource keyTarget σ) := by
  intro v
  have found : ∃ w, keySource w = keySource v := ⟨v, rfl⟩
  have chosen : found.choose = v := injective found.choose_spec
  unfold solutionOf
  rw [dite_eq_left found, chosen]

theorem solutionOf_written (σ : Assignment source target) :
    (solutionOf keySource keyTarget σ).Written := by
  intro k value given
  unfold solutionOf at given
  split at given
  · cases given
    rw [TCalcSpec.HigherOrder.hoIsNormal_lams]
    exact erase_normal keyTarget _
  · cases given

theorem solutionOf_etaLong (injective : Function.Injective keySource) (σ : Assignment source target)
    {Γ : Ctx tcalcSignature} {s : Unit} (t : Term (signature tcalcSignature source) Γ s) :
    HOEtaLong (solutionOf keySource keyTarget σ) (erase keySource t) := by
  intro p member
  obtain ⟨v, -, isKey, counted⟩ := heads_erase keySource t p member
  refine ⟨_, erase keyTarget (σ v), by rw [isKey]; exact solutionOf_represents injective σ v,
    by rw [counted, hoPeel_hoLams], Or.inr (erase_noBVarHead keyTarget _)⟩

/-- **The check's writing out of an erased closed term is the erasure of its instance**, with
enough steps. -/
theorem hoWrite_erase (injective : Function.Injective keySource) (σ : Assignment source target)
    {s : Unit} (t : Term (signature tcalcSignature source) [] s) {n : Nat}
    (steps : hoSize (erase keySource t) ≤ n) :
    hoWrite false n (solutionOf keySource keyTarget σ) (erase keySource t) =
      erase keyTarget (instantiate σ t) := by
  rw [TCalcSpec.Theory.hoWrite_sw (solutionOf_written σ) steps (erase_normal keySource t)
    (erase_noText keySource t) (solutionOf_etaLong injective σ t)]
  exact (erase_instantiate σ _ (solutionOf_represents injective σ) t).symm

end Solution

#print axioms erase_normal
#print axioms erase_noText
#print axioms erase_noBVarHead
#print axioms heads_erase
#print axioms solutionOf_represents
#print axioms solutionOf_written
#print axioms solutionOf_etaLong
#print axioms hoWrite_erase

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
