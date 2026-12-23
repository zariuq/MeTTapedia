module

public import Mettapedia.Computability.CodedRelations

/-!
# Derivations certified line by line

A **rule system** reads a claim with a label: either the label does not apply to the claim, or it names the
finitely many claims the claim rests on (`Rules`). The **derivable** claims are the least set closed under the
rules (`Derivable`). A **certificate** is a list of lines, each a claim with a label. A line is accepted when its
label applies and every claim it rests on was accepted on an earlier line (`acceptLine`, `established`), and a
certificate **certifies** the claims it accepts (`certifies`). This is the line form of derivations in a
Hilbert-style system, as in R. M. Smullyan, *Theory of Formal Systems*, Annals of Mathematics Studies 47, Princeton
University Press, 1961 (compare `ElementaryFormalSystems`).

* A claim is derivable exactly when a certificate certifies it (`derivable_iff`).
* Checking a certificate is computable on codes when the rules are, uniformly in an index
  (`certifies_computable`); a certificate is checked in one pass, with no search and no fuel.
* So the derivable claims are enumerable on codes when certificates and the claimed data can be read back from
  their codes (`derivable_enumerable`), and so are the claims derivable at some stage of a uniformly computable
  family of rule systems (`derivable_enumerable_stages`).
* When the stages grow, apply labels only as a limit system does, and every application of the limit is made at
  some stage, the claims derivable in the limit are exactly those derivable at some stage (`derivable_stages`), and a
  certificate certifies a claim in the limit exactly when it certifies it at some stage (`certifies_stages`).

A rule system with the empty set of derivable claims certifies nothing, and one whose every claim has a label
with no premises certifies everything with one line (`certifies_examples`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability

open CodeComputable

section Rules

variable {C L : Type}

/-- **A rule system**: a claim read with a label either fails, or names the claims it rests on. -/
abbrev Rules (C L : Type) := C → L → Option (List C)

/-- **The derivable claims**: the least set of claims closed under the rules. -/
inductive Derivable (rules : Rules C L) : C → Prop
  | rule {claim : C} {label : L} {premises : List C} :
      rules claim label = some premises → (∀ premise ∈ premises, Derivable rules premise) →
        Derivable rules claim

variable [DecidableEq C] (rules : Rules C L)

/-- Accept one line when its label applies and every claim it rests on is already established. -/
def acceptLine (established : List C) (line : C × L) : List C :=
  match rules line.1 line.2 with
  | some premises => if premises.all (established.contains ·) then established ++ [line.1] else established
  | none => established

/-- **The claims a certificate establishes**, line by line. -/
def established (lines : List (C × L)) : List C := lines.foldl (acceptLine rules) []

/-- **A certificate certifies a claim** when it establishes it. -/
def certifies (lines : List (C × L)) (claim : C) : Bool := (established rules lines).contains claim

variable {rules}

theorem subset_acceptLine (before : List C) (line : C × L) : before ⊆ acceptLine rules before line := by
  unfold acceptLine
  cases rules line.1 line.2 with
  | none => exact List.Subset.refl _
  | some premises =>
      dsimp only
      split
      · exact List.subset_append_left _ _
      · exact List.Subset.refl _

theorem acceptLine_mono {before after : List C} (included : before ⊆ after) (line : C × L) :
    acceptLine rules before line ⊆ acceptLine rules after line := by
  unfold acceptLine
  cases rules line.1 line.2 with
  | none => exact included
  | some premises =>
      dsimp only
      by_cases found : premises.all (before.contains ·) = true
      · have found' : premises.all (after.contains ·) = true := by
          simp only [List.all_eq_true, List.contains_iff_mem] at found ⊢
          exact fun premise member => included (found premise member)
        simp only [found, found', ↓reduceIte]
        intro claim member
        rcases List.mem_append.mp member with old | new
        · exact List.mem_append_left _ (included old)
        · exact List.mem_append_right _ new
      · simp only [found, Bool.false_eq_true, ↓reduceIte]
        refine List.Subset.trans included ?_
        split
        · exact List.subset_append_left _ _
        · exact List.Subset.refl _

theorem subset_foldl : ∀ (lines : List (C × L)) (before : List C), before ⊆ lines.foldl (acceptLine rules) before
  | [], _ => List.Subset.refl _
  | line :: lines, before => List.Subset.trans (subset_acceptLine before line) (subset_foldl lines _)

theorem foldl_mono : ∀ (lines : List (C × L)) {before after : List C}, before ⊆ after →
    lines.foldl (acceptLine rules) before ⊆ lines.foldl (acceptLine rules) after
  | [], _, _, included => included
  | line :: lines, _, _, included => foldl_mono lines (acceptLine_mono included line)

/-- A certificate establishes what each of its parts establishes. -/
theorem established_append_left (first second : List (C × L)) :
    established rules first ⊆ established rules (first ++ second) := by
  unfold established
  rw [List.foldl_append]
  exact subset_foldl second _

theorem established_append_right (first second : List (C × L)) :
    established rules second ⊆ established rules (first ++ second) := by
  unfold established
  rw [List.foldl_append]
  exact foldl_mono second (List.nil_subset _)

/-- **Soundness**: every established claim is derivable. -/
theorem foldl_sound : ∀ (lines : List (C × L)) {before : List C}, (∀ claim ∈ before, Derivable rules claim) →
    ∀ claim ∈ lines.foldl (acceptLine rules) before, Derivable rules claim
  | [], _, sound => sound
  | line :: lines, before, sound => by
      refine foldl_sound lines fun claim member => ?_
      unfold acceptLine at member
      cases found : rules line.1 line.2 with
      | none => rw [found] at member; exact sound claim member
      | some premises =>
          rw [found] at member
          dsimp only at member
          by_cases all : premises.all (before.contains ·) = true
          · simp only [all, ↓reduceIte] at member
            rcases List.mem_append.mp member with old | new
            · exact sound claim old
            · rw [List.mem_singleton.mp new]
              simp only [List.all_eq_true, List.contains_iff_mem] at all
              exact .rule found fun premise inside => sound premise (all premise inside)
          · simp only [all, Bool.false_eq_true, ↓reduceIte] at member
            exact sound claim member

theorem established_sound {lines : List (C × L)} {claim : C} (member : claim ∈ established rules lines) :
    Derivable rules claim :=
  foldl_sound lines (fun _ impossible => absurd impossible List.not_mem_nil) claim member

/-- Finitely many certified claims are certified together. -/
theorem certified_together : ∀ (claims : List C), (∀ claim ∈ claims, ∃ lines, claim ∈ established rules lines) →
    ∃ lines, ∀ claim ∈ claims, claim ∈ established rules lines
  | [], _ => ⟨[], fun _ impossible => absurd impossible List.not_mem_nil⟩
  | claim :: claims, each => by
      obtain ⟨first, here⟩ := each claim List.mem_cons_self
      obtain ⟨second, rest⟩ := certified_together claims fun other member =>
        each other (List.mem_cons_of_mem _ member)
      refine ⟨first ++ second, fun other member => ?_⟩
      rcases List.mem_cons.mp member with same | inside
      · exact established_append_left first second (same ▸ here)
      · exact established_append_right first second (rest other inside)

/-- **Completeness**: every derivable claim is established by some certificate. -/
theorem established_complete {claim : C} (derivable : Derivable rules claim) :
    ∃ lines, claim ∈ established rules lines := by
  induction derivable with
  | @rule claim label premises found _ each =>
      obtain ⟨lines, all⟩ := certified_together premises each
      refine ⟨lines ++ [(claim, label)], ?_⟩
      have contained : premises.all ((established rules lines).contains ·) = true := by
        simp only [List.all_eq_true, List.contains_iff_mem]
        exact all
      have appended : established rules (lines ++ [(claim, label)]) =
          acceptLine rules (established rules lines) (claim, label) := by
        unfold established
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have admitted : acceptLine rules (established rules lines) (claim, label) =
          established rules lines ++ [claim] := by
        simp only [acceptLine, found, contained, ↓reduceIte]
      rw [appended, admitted]
      exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **A claim is derivable exactly when a certificate certifies it.** -/
theorem derivable_iff {claim : C} : Derivable rules claim ↔ ∃ lines, certifies rules lines claim = true := by
  simp only [certifies, List.contains_iff_mem]
  exact ⟨established_complete, fun ⟨_, member⟩ => established_sound member⟩

/-- A rule system with no applicable label certifies nothing; one whose every claim rests on nothing certifies each
claim with one line. -/
theorem certifies_examples (claim : C) (label : L) :
    certifies (fun (_ : C) (_ : L) => (none : Option (List C))) [(claim, label)] claim = false ∧
      certifies (fun (_ : C) (_ : L) => some ([] : List C)) [(claim, label)] claim = true := by
  simp [certifies, established, acceptLine]

end Rules

/-! ## Checking is computable -/

section Codes

variable {ι C L : Type} [Coded ι] [Coded C] [Coded L] [DecidableEq C]

theorem acceptLine_computable {rules : ι → Rules C L} (injective : Function.Injective (code : C → ℕ))
    (computes : CodeComputable fun x : ι × C × L => rules x.1 x.2.1 x.2.2) :
    CodeComputable fun x : ι × List C × (C × L) => acceptLine (rules x.1) x.2.1 x.2.2 := by
  have options : CodeComputable fun x : ι × List C × (C × L) => rules x.1 x.2.2.1 x.2.2.2 :=
    computes.comp (pair fst (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))
  have chosen : CodeComputable₂ fun (x : ι × List C × (C × L)) (premises : List C) =>
      if premises.all (x.2.1.contains ·) then x.2.1 ++ [x.2.2.1] else x.2.1 :=
    ite (list_all (members := fun y : (ι × List C × (C × L)) × List C => y.2)
        (test := fun y (premise : C) => y.1.2.1.contains premise) snd
      (list_contains injective (fst.comp (snd.comp (fst.comp fst))) snd))
      (list_append (fst.comp (snd.comp fst)) (list_cons (fst.comp (snd.comp (snd.comp fst))) list_nil))
      (fst.comp (snd.comp fst))
  refine (option_casesOn options (fst.comp snd) chosen).of_eq fun x => ?_
  unfold acceptLine
  cases rules x.1 x.2.2.1 x.2.2.2 <;> rfl

/-- **Checking a certificate is computable on codes**, uniformly in the index of the rule system. -/
theorem certifies_computable {rules : ι → Rules C L} (injective : Function.Injective (code : C → ℕ))
    (computes : CodeComputable fun x : ι × C × L => rules x.1 x.2.1 x.2.2) :
    CodeComputable fun x : ι × List (C × L) × C => certifies (rules x.1) x.2.1 x.2.2 := by
  have folded : CodeComputable fun x : ι × List (C × L) × C => established (rules x.1) x.2.1 :=
    list_foldl (step := fun x before line => acceptLine (rules x.1) before line) (fst.comp snd) list_nil
      ((acceptLine_computable injective computes).comp (pair (fst.comp fst) snd))
  exact list_contains injective folded (snd.comp snd)

/-- **Claims derivable at some stage of a family of rule systems are enumerable on codes** when the stages are
computable uniformly and certificates and claimed data can be read back from their codes: a claim about `a` and `b`
is listed at a bound when some certificate below the bound certifies it at some stage below the bound. -/
theorem derivable_enumerable_stages {α β : Type} [Coded α] [Coded β] {rules : α → ℕ → Rules C L}
    {claim : α → β → C} (injective : Function.Injective (code : C → ℕ))
    (injectiveData : Function.Injective (code : β → ℕ))
    (computes : CodeComputable fun x : (α × ℕ) × C × L => rules x.1.1 x.1.2 x.2.1 x.2.2)
    (claimed : CodeComputable₂ claim)
    (readLines : ℕ → List (C × L)) (linesRead : CodeComputable readLines)
    (linesBack : ∀ lines, readLines (code lines) = lines)
    (readData : ℕ → β) (dataRead : CodeComputable readData) (dataBack : ∀ b, readData (code b) = b) :
    EnumerableOnCodes fun a b => ∃ n, Derivable (rules a n) (claim a b) := by
  let listing (bound : ℕ) (a : α) : List β :=
    ((List.range bound).map readData).filter fun b =>
      (List.range bound).any fun k => (List.range bound).any fun n => certifies (rules a k) (readLines n) (claim a b)
  have checked := certifies_computable (rules := fun i : α × ℕ => rules i.1 i.2) injective computes
  have inner : CodeComputable fun y : ((ℕ × α) × β) × ℕ =>
      (List.range y.1.1.1).any fun n => certifies (rules y.1.1.2 y.2) (readLines n) (claim y.1.1.2 y.1.2) :=
    list_any (test := fun (z : ((ℕ × α) × β) × ℕ) n => certifies (rules z.1.1.2 z.2) (readLines n)
        (claim z.1.1.2 z.1.2))
      (list_range (fst.comp (fst.comp fst)))
      (checked.comp (pair (pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp fst)) (pair (linesRead.comp snd)
        (claimed.comp (pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))))))
  have test : CodeComputable₂ fun (x : ℕ × α) (b : β) =>
      (List.range x.1).any fun k => (List.range x.1).any fun n => certifies (rules x.2 k) (readLines n) (claim x.2 b) :=
    list_any (test := fun (y : (ℕ × α) × β) k =>
        (List.range y.1.1).any fun n => certifies (rules y.1.2 k) (readLines n) (claim y.1.2 y.2))
      (list_range (fst.comp fst)) inner
  have lists : CodeComputable₂ listing :=
    list_filter (list_map (list_range fst) (dataRead.comp snd)) test
  refine enumerableOnCodes_of_bounded injectiveData lists fun a b => ?_
  constructor
  · rintro ⟨stage, derivable⟩
    obtain ⟨lines, certified⟩ := (derivable_iff (rules := rules a stage)).mp derivable
    refine ⟨max (max (code b) (code lines)) stage + 1, List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨code b, List.mem_range.mpr (by omega), dataBack b⟩, List.any_eq_true.mpr ⟨stage, List.mem_range.mpr
        (by omega), List.any_eq_true.mpr ⟨code lines, List.mem_range.mpr (by omega), by
          rw [linesBack]; exact certified⟩⟩⟩⟩
  · rintro ⟨bound, member⟩
    obtain ⟨-, found⟩ := List.mem_filter.mp member
    obtain ⟨stage, -, inside⟩ := List.any_eq_true.mp found
    obtain ⟨n, -, certified⟩ := List.any_eq_true.mp inside
    exact ⟨stage, (derivable_iff (rules := rules a stage)).mpr ⟨readLines n, certified⟩⟩

/-- **The derivable claims are enumerable on codes** when certificates and claimed data can be read back from their
codes: a claim about `a` and `b` is listed at a bound when some certificate below the bound certifies it. -/
theorem derivable_enumerable {α β : Type} [Coded α] [Coded β] {rules : α → Rules C L} {claim : α → β → C}
    (injective : Function.Injective (code : C → ℕ)) (injectiveData : Function.Injective (code : β → ℕ))
    (computes : CodeComputable fun x : α × C × L => rules x.1 x.2.1 x.2.2) (claimed : CodeComputable₂ claim)
    (readLines : ℕ → List (C × L)) (linesRead : CodeComputable readLines)
    (linesBack : ∀ lines, readLines (code lines) = lines)
    (readData : ℕ → β) (dataRead : CodeComputable readData) (dataBack : ∀ b, readData (code b) = b) :
    EnumerableOnCodes fun a b => Derivable (rules a) (claim a b) := by
  obtain ⟨listed, re, agrees⟩ := derivable_enumerable_stages (rules := fun a (_ : ℕ) => rules a) injective
    injectiveData (computes.comp (pair (fst.comp fst) snd)) claimed readLines linesRead linesBack readData dataRead
    dataBack
  exact ⟨listed, re, fun a b => (agrees a b).trans ⟨fun ⟨_, derivable⟩ => derivable, fun derivable => ⟨0, derivable⟩⟩⟩

end Codes

/-! ## Growing rule systems -/

section Stages

variable {C L : Type} {rules : Rules C L} {stage : ℕ → Rules C L}

/-- A claim derivable at a stage is derivable at every later stage when the stages grow. -/
theorem derivable_mono
    (mono : ∀ {n m : ℕ}, n ≤ m → ∀ claim label premises, stage n claim label = some premises →
      stage m claim label = some premises)
    {n m : ℕ} (le : n ≤ m) {claim : C} (derivable : Derivable (stage n) claim) : Derivable (stage m) claim := by
  induction derivable with
  | rule found _ each => exact Derivable.rule (mono le _ _ _ found) each

/-- Finitely many claims, each derivable at some stage, are derivable together at one stage. -/
theorem derivable_together
    (mono : ∀ {n m : ℕ}, n ≤ m → ∀ claim label premises, stage n claim label = some premises →
      stage m claim label = some premises) :
    ∀ claims : List C, (∀ claim ∈ claims, ∃ n, Derivable (stage n) claim) →
      ∃ n, ∀ claim ∈ claims, Derivable (stage n) claim
  | [], _ => ⟨0, fun _ none => absurd none List.not_mem_nil⟩
  | claim :: claims, each => by
      obtain ⟨first, holds⟩ := each claim List.mem_cons_self
      obtain ⟨later, rest⟩ := derivable_together mono claims fun other member =>
        each other (List.mem_cons_of_mem _ member)
      refine ⟨max first later, fun other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | inside
      · exact derivable_mono mono (le_max_left _ _) holds
      · exact derivable_mono mono (le_max_right _ _) (rest other inside)

/-- **Derivations through growing rule systems**: when the stages grow, apply a label only as the limit does, and
every application of the limit is made at some stage, a claim is derivable in the limit exactly when it is derivable
at some stage. -/
theorem derivable_stages
    (sub : ∀ n claim label premises, stage n claim label = some premises → rules claim label = some premises)
    (mono : ∀ {n m : ℕ}, n ≤ m → ∀ claim label premises, stage n claim label = some premises →
      stage m claim label = some premises)
    (exhaust : ∀ claim label premises, rules claim label = some premises → ∃ n, stage n claim label = some premises)
    {claim : C} : Derivable rules claim ↔ ∃ n, Derivable (stage n) claim := by
  constructor
  · intro derivable
    induction derivable with
    | @rule claim label premises found _ each =>
        obtain ⟨first, applied⟩ := exhaust claim label premises found
        obtain ⟨later, all⟩ := derivable_together mono premises each
        exact ⟨max first later, Derivable.rule (mono (le_max_left _ _) _ _ _ applied)
          fun premise member => derivable_mono mono (le_max_right _ _) (all premise member)⟩
  · rintro ⟨n, derivable⟩
    induction derivable with
    | rule found _ each => exact Derivable.rule (sub n _ _ _ found) each

/-- A rule system that applies a label only as another does, with the same premises, accepts no line the other does
not. -/
theorem acceptLine_sub [DecidableEq C] {first second : Rules C L}
    (sub : ∀ claim label premises, first claim label = some premises → second claim label = some premises)
    (before : List C) (line : C × L) : acceptLine first before line ⊆ acceptLine second before line := by
  cases found : first line.1 line.2 with
  | none =>
      have same : acceptLine first before line = before := by unfold acceptLine; rw [found]
      rw [same]
      exact subset_acceptLine before line
  | some premises =>
      have same : acceptLine first before line = acceptLine second before line := by
        unfold acceptLine; rw [found, sub _ _ _ found]
      rw [same]

theorem foldl_sub [DecidableEq C] {first second : Rules C L}
    (sub : ∀ claim label premises, first claim label = some premises → second claim label = some premises) :
    ∀ (lines : List (C × L)) {before after : List C}, before ⊆ after →
      lines.foldl (acceptLine first) before ⊆ lines.foldl (acceptLine second) after
  | [], _, _, included => included
  | line :: lines, _, _, included =>
      foldl_sub sub lines (List.Subset.trans (acceptLine_sub sub _ line) (acceptLine_mono included line))

/-- A certificate of a rule system certifies its claims in every rule system that applies its labels alike. -/
theorem certifies_sub [DecidableEq C] {first second : Rules C L}
    (sub : ∀ claim label premises, first claim label = some premises → second claim label = some premises)
    {lines : List (C × L)} {claim : C} (certified : certifies first lines claim = true) :
    certifies second lines claim = true := by
  simp only [certifies, established, List.contains_iff_mem] at certified ⊢
  exact foldl_sub sub lines (List.Subset.refl _) certified

/-- Rule systems that agree on every line of a certificate establish the same claims with it. -/
theorem foldl_congr [DecidableEq C] {first second : Rules C L} :
    ∀ (lines : List (C × L)) (before : List C), (∀ line ∈ lines, first line.1 line.2 = second line.1 line.2) →
      lines.foldl (acceptLine first) before = lines.foldl (acceptLine second) before
  | [], _, _ => rfl
  | line :: lines, before, agree => by
      have same : acceptLine first before line = acceptLine second before line := by
        unfold acceptLine
        rw [agree line List.mem_cons_self]
      simp only [List.foldl_cons, same]
      exact foldl_congr lines _ fun other member => agree other (List.mem_cons_of_mem _ member)

/-- From some stage on, growing stages agree with their limit on a claim and a label. -/
theorem eventually_agree
    (sub : ∀ n claim label premises, stage n claim label = some premises → rules claim label = some premises)
    (mono : ∀ {n m : ℕ}, n ≤ m → ∀ claim label premises, stage n claim label = some premises →
      stage m claim label = some premises)
    (exhaust : ∀ claim label premises, rules claim label = some premises → ∃ n, stage n claim label = some premises)
    (claim : C) (label : L) : ∃ n, ∀ m, n ≤ m → stage m claim label = rules claim label := by
  cases found : rules claim label with
  | none =>
      refine ⟨0, fun m _ => ?_⟩
      cases staged : stage m claim label with
      | none => rfl
      | some premises =>
          have limit := sub m claim label premises staged
          rw [found] at limit
          cases limit
  | some premises =>
      obtain ⟨n, staged⟩ := exhaust claim label premises found
      exact ⟨n, fun m le => mono le claim label premises staged⟩

/-- From some stage on, growing stages agree with their limit on every line of a certificate. -/
theorem eventually_agree_lines
    (sub : ∀ n claim label premises, stage n claim label = some premises → rules claim label = some premises)
    (mono : ∀ {n m : ℕ}, n ≤ m → ∀ claim label premises, stage n claim label = some premises →
      stage m claim label = some premises)
    (exhaust : ∀ claim label premises, rules claim label = some premises → ∃ n, stage n claim label = some premises) :
    ∀ lines : List (C × L), ∃ n, ∀ m, n ≤ m → ∀ line ∈ lines, stage m line.1 line.2 = rules line.1 line.2
  | [] => ⟨0, fun _ _ _ member => absurd member List.not_mem_nil⟩
  | line :: lines => by
      obtain ⟨first, here⟩ := eventually_agree sub mono exhaust line.1 line.2
      obtain ⟨later, rest⟩ := eventually_agree_lines sub mono exhaust lines
      refine ⟨max first later, fun m le other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | inside
      · exact here m (le_trans (le_max_left _ _) le)
      · exact rest m (le_trans (le_max_right _ _) le) other inside

/-- **Certificates through growing rule systems**: under the hypotheses of `derivable_stages`, a certificate
certifies a claim in the limit exactly when it certifies it at some stage. -/
theorem certifies_stages [DecidableEq C]
    (sub : ∀ n claim label premises, stage n claim label = some premises → rules claim label = some premises)
    (mono : ∀ {n m : ℕ}, n ≤ m → ∀ claim label premises, stage n claim label = some premises →
      stage m claim label = some premises)
    (exhaust : ∀ claim label premises, rules claim label = some premises → ∃ n, stage n claim label = some premises)
    (lines : List (C × L)) (claim : C) :
    certifies rules lines claim = true ↔ ∃ n, certifies (stage n) lines claim = true := by
  constructor
  · intro certified
    obtain ⟨n, agree⟩ := eventually_agree_lines sub mono exhaust lines
    refine ⟨n, ?_⟩
    unfold certifies established
    rw [foldl_congr lines [] (agree n le_rfl)]
    exact certified
  · rintro ⟨n, certified⟩
    exact certifies_sub (sub n) certified

/-- With a constant family of stages, derivability at some stage is derivability; with stages that apply no label
before stage one, nothing is derivable at stage zero. -/
theorem derivable_stages_examples (claim : C) :
    ((∃ _ : ℕ, Derivable rules claim) ↔ Derivable rules claim) ∧
      ¬ Derivable (fun (_ : C) (_ : L) => (none : Option (List C))) claim := by
  refine ⟨⟨fun ⟨_, derivable⟩ => derivable, fun derivable => ⟨0, derivable⟩⟩, fun derivable => ?_⟩
  cases derivable with
  | rule found _ => cases found

end Stages

#print axioms derivable_iff
#print axioms certifies_computable
#print axioms derivable_enumerable_stages
#print axioms derivable_enumerable
#print axioms derivable_stages
#print axioms certifies_stages

end Mettapedia.Computability
