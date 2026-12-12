module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Answer counts: the step counts answers per rule occurrence

A program is a bag of rule occurrences (`Program`), and a firing names the occurrence it uses
(`Firing.occurrence`). This module counts.

## Occurrences and multiplicity

* `Program.multiplicity P r`: the cardinal number of occurrences of `r` in `P`. It is nonzero exactly
  on the support (`multiplicity_ne_zero_iff`), adds over sums (`multiplicity_add`), counts one more
  for `insert` (`multiplicity_insert_self`, `multiplicity_insert_of_ne`), is one on a singleton
  (`multiplicity_singleton`), at most one in the bag of a set (`multiplicity_ofSet_le_one`),
  exactly one on its members (`multiplicity_ofSet_of_mem`), and in the bag of a list the count of
  the rule in the list (`multiplicity_ofList`).
* `Program.siteEquivSigma`: a site is a rule with one of its occurrences.
* `Program.ofListSiteEquiv`: the sites of the bag of a list are its positions (`ofListSite`,
  `ofListIndex`), and the site of a position holds the entry there (`rule_ofListSite`).

## The answers of a state, counted

The **answers** of a program at a state are its admitted firings there (`Admitted`), each with its
result (`Admitted.answer`): a bag of states, as a family. Two firings that differ only in the
occurrence they use are two answers.

* **The sum over occurrences** (`admittedEquivSigma`, `answer_admittedEquivSigma`): an admitted
  firing of `P` is a site of `P` together with an admitted firing of the one-site program of the
  site's rule, with the same answer. So the number of answers in any set of states is the sum, over
  the sites, of the numbers of answers there of their rules (`answerCount_eq_sum`); with finitely many
  sites and answers these are natural numbers (`answerNumber_eq_sum`).
* **Grouped by rule** (`admittedEquivSupport`): an admitted firing of `P` is an admitted firing of
  the bag of its support (`Firing.toSupport`) together with an occurrence of its rule. Over each
  admitted firing of the support lie exactly the occurrences of its rule (`fibreEquivOccurrences`),
  so every answer of the set view is counted with the multiplicity of its rule
  (`answerCount_eq_sum_multiplicity`).
* **The support is the old answer set** (`range_answer_ofSet_support`, `answerCount_ne_zero_iff`):
  the states that are answers of `P` are those of the bag of its support, and a set of states holds
  an answer of `P` exactly when it holds one of the set view.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax

open Interface (Frames)

universe uO uT uH uE uOcc uSite

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}

/-! ## Occurrences and multiplicity -/

namespace Program

variable (P Q : Program.{uO, uT, uSite} Tm) (r r' : Rule Tm)

/-- **The multiplicity of a rule**: the cardinal number of its occurrences. -/
noncomputable def multiplicity : Cardinal.{uSite} :=
  Cardinal.mk (P.Occurrences r)

variable {P Q r r'}

theorem multiplicity_ne_zero_iff : P.multiplicity r ≠ 0 ↔ r ∈ P :=
  Cardinal.mk_ne_zero_iff.trans mem_iff_nonempty.symm

theorem multiplicity_eq_zero_iff : P.multiplicity r = 0 ↔ r ∉ P := by
  rw [← multiplicity_ne_zero_iff, not_not]

variable (P Q r r')

/-- **The occurrences in a sum** are those of the left summand and those of the right. -/
def occurrencesAddEquiv : (P + Q).Occurrences r ≃ P.Occurrences r ⊕ Q.Occurrences r where
  toFun
    | ⟨.inl i, same⟩ => .inl ⟨i, same⟩
    | ⟨.inr i, same⟩ => .inr ⟨i, same⟩
  invFun
    | .inl ⟨i, same⟩ => ⟨.inl i, same⟩
    | .inr ⟨i, same⟩ => ⟨.inr i, same⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl
  right_inv
    | .inl ⟨_, _⟩ => rfl
    | .inr ⟨_, _⟩ => rfl

theorem multiplicity_add : (P + Q).multiplicity r = P.multiplicity r + Q.multiplicity r := by
  unfold multiplicity
  rw [Cardinal.mk_congr (occurrencesAddEquiv P Q r), Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.lift_id]

/-- **The occurrences after `insert r`**: the new site, when the rule is `r`, and the old ones. -/
def occurrencesInsertEquiv :
    (insert r P).Occurrences r' ≃ {_new : PUnit.{uSite + 1} // r = r'} ⊕ P.Occurrences r' where
  toFun
    | ⟨none, same⟩ => .inl ⟨PUnit.unit, same⟩
    | ⟨some i, same⟩ => .inr ⟨i, same⟩
  invFun
    | .inl ⟨_, same⟩ => ⟨none, same⟩
    | .inr ⟨i, same⟩ => ⟨some i, same⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some _, _⟩ => rfl
  right_inv
    | .inl ⟨_, _⟩ => rfl
    | .inr ⟨_, _⟩ => rfl

theorem multiplicity_insert_self : (insert r P).multiplicity r = 1 + P.multiplicity r := by
  unfold multiplicity
  have : Unique {_new : PUnit.{uSite + 1} // r = r} := ⟨⟨⟨PUnit.unit, rfl⟩⟩, fun ⟨_, _⟩ => rfl⟩
  rw [Cardinal.mk_congr (occurrencesInsertEquiv P r r), Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.lift_id, Cardinal.mk_eq_one {_new : PUnit.{uSite + 1} // r = r}]

theorem multiplicity_insert_of_ne (different : r ≠ r') :
    (insert r P).multiplicity r' = P.multiplicity r' := by
  unfold multiplicity
  have : IsEmpty {_new : PUnit.{uSite + 1} // r = r'} := ⟨fun ⟨_, same⟩ => different same⟩
  rw [Cardinal.mk_congr (occurrencesInsertEquiv P r r'), Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.lift_id, Cardinal.mk_eq_zero, zero_add]

theorem multiplicity_singleton : ({r} : Program Tm).multiplicity r = 1 := by
  unfold multiplicity
  have : Unique (({r} : Program Tm).Occurrences r) :=
    ⟨⟨⟨PUnit.unit, rfl⟩⟩, fun ⟨_, _⟩ => rfl⟩
  exact Cardinal.mk_eq_one _

theorem multiplicity_ofSet_le_one (R : Set (Rule Tm)) : (ofSet R).multiplicity r ≤ 1 :=
  Cardinal.le_one_iff_subsingleton.mpr inferInstance

theorem multiplicity_ofSet_of_mem {R : Set (Rule Tm)} (inside : r ∈ R) :
    (ofSet R).multiplicity r = 1 := by
  unfold multiplicity
  have : Unique ((ofSet R).Occurrences r) :=
    ⟨⟨ofSetOccurrence inside⟩, fun _ => Subsingleton.elim _ _⟩
  exact Cardinal.mk_eq_one _

/-- **The multiplicity of a rule in the bag of a list is its count in the list.** -/
theorem multiplicity_ofList [DecidableEq (Rule Tm)] (rules : List (Rule Tm)) :
    (ofList rules).multiplicity r = (rules.count r : Cardinal) := by
  induction rules with
  | nil =>
    rw [ofList_nil, List.count_nil, Nat.cast_zero, multiplicity_eq_zero_iff]
    exact notMem_empty
  | cons r' rules ih =>
    rw [ofList_cons]
    by_cases same : r' = r
    · subst same
      rw [multiplicity_insert_self, ih, List.count_cons_self, Nat.cast_succ, add_comm]
    · rw [multiplicity_insert_of_ne _ _ _ same, ih]
      simp [same]

/-- **A site is a rule with one of its occurrences.** -/
def siteEquivSigma : P.Site ≃ Σ r : Rule Tm, P.Occurrences r :=
  (Equiv.sigmaFiberEquiv P.rule).symm

/-! ## The sites of the bag of a list are its positions -/

/-- **The site of a position** of a list, in the bag of the list. -/
def ofListSite : (rules : List (Rule Tm)) → Fin rules.length → (ofList rules).Site
  | [], k => k.elim0
  | _ :: _, ⟨0, _⟩ => none
  | _ :: rules, ⟨k + 1, small⟩ => some (ofListSite rules ⟨k, Nat.lt_of_succ_lt_succ small⟩)

/-- **The position of a site** of the bag of a list. -/
def ofListIndex : (rules : List (Rule Tm)) → (ofList rules).Site → Fin rules.length
  | [], i => nomatch i
  | _ :: _, none => ⟨0, Nat.succ_pos _⟩
  | _ :: rules, some i => (ofListIndex rules i).succ

/-- The site of a position holds the entry at that position. -/
@[simp] theorem rule_ofListSite : ∀ (rules : List (Rule Tm)) (k : Fin rules.length),
    (ofList rules).rule (ofListSite rules k) = rules[k]
  | [], k => k.elim0
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: rules, ⟨k + 1, small⟩ => rule_ofListSite rules ⟨k, Nat.lt_of_succ_lt_succ small⟩

@[simp] theorem ofListSite_ofListIndex : ∀ (rules : List (Rule Tm)) (i : (ofList rules).Site),
    ofListSite rules (ofListIndex rules i) = i
  | [], i => nomatch i
  | _ :: _, none => rfl
  | _ :: rules, some i => congrArg some (ofListSite_ofListIndex rules i)

@[simp] theorem ofListIndex_ofListSite : ∀ (rules : List (Rule Tm)) (k : Fin rules.length),
    ofListIndex rules (ofListSite rules k) = k
  | [], k => k.elim0
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: rules, ⟨k + 1, small⟩ => by
      show (ofListIndex rules (ofListSite rules ⟨k, Nat.lt_of_succ_lt_succ small⟩)).succ = ⟨k + 1, small⟩
      rw [ofListIndex_ofListSite rules ⟨k, Nat.lt_of_succ_lt_succ small⟩]
      rfl

/-- **The sites of the bag of a list are its positions.** -/
def ofListSiteEquiv (rules : List (Rule Tm)) : (ofList rules).Site ≃ Fin rules.length where
  toFun := ofListIndex rules
  invFun := ofListSite rules
  left_inv := ofListSite_ofListIndex rules
  right_inv := ofListIndex_ofListSite rules

/-- The site of a position holds the entry at that position: the rule at a site is the entry at its
position. -/
theorem rule_eq_getElem_ofListIndex (rules : List (Rule Tm)) (i : (ofList rules).Site) :
    (ofList rules).rule i = rules[ofListIndex rules i] := by
  conv_lhs => rw [← ofListSite_ofListIndex rules i]
  exact rule_ofListSite rules _

/-- **A list without repetitions has one site per rule**: in the bag of a list without repetitions, a rule
occurs at most once. -/
theorem occurrences_ofList_subsingleton {rules : List (Rule Tm)} (nodup : rules.Nodup) (r : Rule Tm) :
    Subsingleton ((ofList rules).Occurrences r) := by
  refine ⟨fun ⟨i, atI⟩ ⟨j, atJ⟩ => ?_⟩
  have samePosition : ofListIndex rules i = ofListIndex rules j := by
    apply List.nodup_iff_injective_get.mp nodup
    have same := (rule_eq_getElem_ofListIndex rules i).symm.trans
      (atI.trans (atJ.symm.trans (rule_eq_getElem_ofListIndex rules j)))
    simpa using same
  have sameSite : i = j := by
    rw [← ofListSite_ofListIndex rules i, samePosition, ofListSite_ofListIndex]
  subst sameSite
  rfl

end Program

/-! ## The answers of a state, counted -/

section Answers

variable (X : Frames Tm Hom) {O : Type uOcc} [DecidableEq O] (E : Extensions.{uO, uH, uE} Hom)

/-- **The admitted firings of a program at a state**: its answers there, counted. -/
abbrev Admitted (P : Program.{uO, uT, uSite} Tm) (s : State Tm O) : Type _ :=
  {f : Firing O E P s.frame // (step X O E P).Admits f}

variable {X E}

/-- **The answer of an admitted firing**: its result. -/
abbrev Admitted.answer {P : Program.{uO, uT, uSite} Tm} {s : State Tm O} (f : Admitted X E P s) :
    State Tm O :=
  (step X O E P).result f.1 f.2

variable (X E)

/-- **The sum over occurrences**: an admitted firing of `P` is a site of `P` and an admitted firing of
the one-site program of the site's rule. -/
def admittedEquivSigma (P : Program.{uO, uT, uSite} Tm) (s : State Tm O) :
    Admitted X E P s ≃ Σ i : P.Site, Admitted X E ({P.rule i} : Program Tm) s where
  toFun f := ⟨f.1.site, f.1.relocate ⟨PUnit.unit, f.1.rule_site⟩, f.2⟩
  invFun g := ⟨g.2.1.relocate ⟨g.1, g.2.1.rule_site⟩, g.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum over occurrences keeps every answer. -/
theorem answer_admittedEquivSigma (P : Program.{uO, uT, uSite} Tm) (s : State Tm O)
    (f : Admitted X E P s) : ((admittedEquivSigma X E P s f).2).answer = f.answer :=
  rfl

/-- **Grouped by rule**: an admitted firing of `P` is an admitted firing of the bag of its support and
an occurrence of that firing's rule. -/
def admittedEquivSupport (P : Program.{uO, uT, uSite} Tm) (s : State Tm O) :
    Admitted X E P s ≃ Σ g : Admitted X E (Program.ofSet P.support) s, P.Occurrences g.1.rule where
  toFun f := ⟨⟨f.1.toSupport, f.2⟩, f.1.occurrence⟩
  invFun g := ⟨g.1.1.relocate g.2, g.1.2⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨g, _⟩, here⟩ => Sigma.ext (Subtype.ext (Firing.toSupport_relocate g here)) HEq.rfl

/-- Grouping by rule keeps every answer. -/
theorem answer_admittedEquivSupport (P : Program.{uO, uT, uSite} Tm) (s : State Tm O)
    (f : Admitted X E P s) : (admittedEquivSupport X E P s f).1.answer = f.answer :=
  rfl

/-- **The fibre over an answer of the set view**: the admitted firings of `P` that lie over an
admitted firing `g` of the bag of the support are, one for one, the occurrences of `g`'s rule. -/
def fibreEquivOccurrences (P : Program.{uO, uT, uSite} Tm) (s : State Tm O)
    (g : Admitted X E (Program.ofSet P.support) s) :
    {f : Admitted X E P s // (admittedEquivSupport X E P s f).1 = g} ≃ P.Occurrences g.1.rule where
  toFun f := ⟨f.1.1.site, f.1.1.rule_site.trans (congrArg (fun h => h.1.rule) f.2)⟩
  invFun o := ⟨⟨g.1.relocate o, g.2⟩, Subtype.ext (Firing.toSupport_relocate g.1 o)⟩
  left_inv := by
    rintro ⟨f, lies⟩
    subst lies
    rfl
  right_inv _ := rfl

/-- The admitted firings of `P` with answers in `A`, as a site and an admitted firing of the site's
rule with its answer in `A`. -/
def answersEquivSigma (P : Program.{uO, uT, uSite} Tm) (s : State Tm O) (A : Set (State Tm O)) :
    {f : Admitted X E P s // f.answer ∈ A} ≃
      Σ i : P.Site, {g : Admitted X E ({P.rule i} : Program Tm) s // g.answer ∈ A} where
  toFun f := ⟨(admittedEquivSigma X E P s f.1).1, (admittedEquivSigma X E P s f.1).2, f.2⟩
  invFun g := ⟨(admittedEquivSigma X E P s).symm ⟨g.1, g.2.1⟩, g.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The admitted firings of `P` with answers in `A`, as an admitted firing of the bag of the support
with its answer in `A` and an occurrence of its rule. -/
def answersEquivSupport (P : Program.{uO, uT, uSite} Tm) (s : State Tm O) (A : Set (State Tm O)) :
    {f : Admitted X E P s // f.answer ∈ A} ≃
      Σ g : {g : Admitted X E (Program.ofSet P.support) s // g.answer ∈ A}, P.Occurrences g.1.1.rule :=
  (Equiv.subtypeEquiv (q := fun x : Σ g : Admitted X E (Program.ofSet P.support) s,
      P.Occurrences g.1.rule => x.1.answer ∈ A) (admittedEquivSupport X E P s) fun _ => Iff.rfl).trans
    (Equiv.subtypeSigmaEquiv (fun g : Admitted X E (Program.ofSet P.support) s => P.Occurrences g.1.rule)
      fun g => g.answer ∈ A)

variable {X E}

/-- **The number of answers in a set of states.** -/
noncomputable def answerCount (P : Program.{uO, uT, uSite} Tm) (s : State Tm O)
    (A : Set (State Tm O)) : Cardinal :=
  Cardinal.mk {f : Admitted X E P s // f.answer ∈ A}

/-- **The multiset of answers equals the sum over occurrences**: the number of answers of `P` in any
set of states is the sum, over the sites of `P`, of the numbers of answers there of the one-site
programs of their rules. -/
theorem answerCount_eq_sum (P : Program.{uO, uT, uSite} Tm) (s : State Tm O) (A : Set (State Tm O)) :
    answerCount (X := X) (E := E) P s A =
      Cardinal.sum fun i : P.Site =>
        answerCount (X := X) (E := E) ({P.rule i} : Program Tm) s A := by
  unfold answerCount
  rw [← Cardinal.mk_sigma]
  exact Cardinal.mk_congr (answersEquivSigma X E P s A)

/-- **The same, as numbers**, with finitely many sites and finitely many answers at each. -/
theorem answerNumber_eq_sum (P : Program.{uO, uT, uSite} Tm) [Fintype P.Site] (s : State Tm O)
    (A : Set (State Tm O))
    [∀ i, Finite {g : Admitted X E ({P.rule i} : Program Tm) s // g.answer ∈ A}] :
    Nat.card {f : Admitted X E P s // f.answer ∈ A} =
      ∑ i : P.Site, Nat.card {g : Admitted X E ({P.rule i} : Program Tm) s //
        g.answer ∈ A} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (answersEquivSigma X E P s A)

/-- **Every answer of the set view is counted with the multiplicity of its rule.** -/
theorem answerCount_eq_sum_multiplicity (P : Program.{uO, uT, uSite} Tm) (s : State Tm O)
    (A : Set (State Tm O)) :
    answerCount (X := X) (E := E) P s A =
      Cardinal.sum fun g : {g : Admitted X E (Program.ofSet P.support) s // g.answer ∈ A} =>
        P.multiplicity g.1.1.rule := by
  unfold answerCount Program.multiplicity
  rw [← Cardinal.mk_sigma]
  exact Cardinal.mk_congr (answersEquivSupport X E P s A)

/-- **The support is the old answer set**: the answers of a program are the answers of the bag of its
support. -/
theorem range_answer_ofSet_support (P : Program.{uO, uT, uSite} Tm) (s : State Tm O) :
    Set.range (fun f : Admitted X E P s => f.answer) =
      Set.range (fun g : Admitted X E (Program.ofSet P.support) s => g.answer) := by
  ext t
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(admittedEquivSupport X E P s f).1, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨i, holds⟩ := Program.mem_ofSet.mp g.1.member
    exact ⟨(admittedEquivSupport X E P s).symm ⟨g, ⟨i, holds⟩⟩, rfl⟩

/-- **A set of states holds an answer exactly when it holds one of the set view.** -/
theorem answerCount_ne_zero_iff (P : Program.{uO, uT, uSite} Tm) (s : State Tm O)
    (A : Set (State Tm O)) :
    answerCount (X := X) (E := E) P s A ≠ 0 ↔
      ∃ g : Admitted X E (Program.ofSet P.support) s, g.answer ∈ A := by
  unfold answerCount
  rw [Cardinal.mk_ne_zero_iff]
  constructor
  · rintro ⟨f, inside⟩
    exact ⟨(admittedEquivSupport X E P s f).1, inside⟩
  · rintro ⟨g, inside⟩
    obtain ⟨i, holds⟩ := Program.mem_ofSet.mp g.1.member
    exact ⟨⟨(admittedEquivSupport X E P s).symm ⟨g, ⟨i, holds⟩⟩, inside⟩⟩

end Answers

#print axioms Program.multiplicity_ne_zero_iff
#print axioms Program.multiplicity_add
#print axioms Program.multiplicity_insert_self
#print axioms Program.multiplicity_insert_of_ne
#print axioms Program.multiplicity_singleton
#print axioms Program.multiplicity_ofSet_le_one
#print axioms Program.multiplicity_ofSet_of_mem
#print axioms Program.multiplicity_ofList
#print axioms Program.rule_ofListSite
#print axioms Program.ofListSiteEquiv
#print axioms Program.rule_eq_getElem_ofListIndex
#print axioms admittedEquivSigma
#print axioms admittedEquivSupport
#print axioms fibreEquivOccurrences
#print axioms answerCount_eq_sum
#print axioms answerNumber_eq_sum
#print axioms answerCount_eq_sum_multiplicity
#print axioms range_answer_ofSet_support
#print axioms answerCount_ne_zero_iff

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
