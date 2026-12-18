module

public import Mettapedia.Machines.TIsa.Derivation.Semantics
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualMatcher
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualSubstitution

/-!
# Contextual patterns as a matcher of the derived machine: the checked fragment

Terms with binders enter the derived machine as contextual patterns over abstract binding trees.
A metavariable occurrence `?F[x₁, …, xₖ]` carries its arity and its argument spine; an assignment
gives a metavariable a body over its parameters, grafted at each occurrence by the trees' own
capture-free substitution (`graft`). The contextual matcher (`match?`) solves one pattern against a
value. It is exact on the patterns passing the input check, whose occurrences are applied to
distinct bound variables, as many as their arity (`checked_match_exact`); without the check it may
answer none where a solution exists.

The laws of a matcher (`Derivation.Semantics`) quantify over every term, so they are stated on the
**checked fragment**: a term is a checked pattern, or the term whose instantiation has failed.

* **Partial instantiation** (`graftTree`): the bodies of an assignment are grafted at its assigned
  occurrences, unassigned occurrences stay, and a body that does not graft leaves no pattern. The
  instances of the result under an assignment are the instances of the original under the first
  assignment followed by the second (`graftTree_inst`); the empty assignment changes nothing
  (`graftTree_empty`); two assignments in turn are their sequence (`graftTree_after`); no
  occurrence is created (`graftTree_occurrences`), so the input check is kept
  (`graftPattern_checked`).
* **The action** (`action`): two terms are equal when they have the same instance under every
  assignment.
* **The matcher** (`matcher`): a match is `match?` at a checked pattern; bindings denote the
  assignments extending them; a template instantiates to a closed tree.
* **Its laws** (`semantics`): a match extends exactly the bindings of the assignments that solve
  the pattern (`extend_iff`, from `checked_match_exact`), and closed trees are fixed by every
  assignment.

Every theorem stated for a `Semantics` therefore holds for these terms with binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.ContextualSemantics

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.ScopedApplication
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst Extends)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable {Head Name : Type}

/-! ## Partial instantiation -/

/-- An assignment followed by another on the names it leaves unassigned. -/
def after (τ σ : Subst Name (Term Head)) : Subst Name (Term Head) := fun name => (σ name).or (τ name)

theorem after_empty (σ : Subst Name (Term Head)) : after (fun _ => none) σ = σ := by
  funext name
  simp [after]

mutual
/-- **Graft the bodies of an assignment** at its assigned occurrences. Unassigned occurrences stay;
a body that does not graft leaves no pattern. -/
def graftTree (σ : Subst Name (Term Head)) :
    TreePat Head (Occurrence Head Name) → Option (TreePat Head (Occurrence Head Name))
  | .mvar occurrence =>
      match σ occurrence.name with
      | none => some (.mvar occurrence)
      | some body => (graft occurrence.arity occurrence.arguments body).map literal
  | .idx index => some (.idx index)
  | .node head fields => (graftFields σ fields).map (.node head)

def graftFields (σ : Subst Name (Term Head)) :
    TreePatFields Head (Occurrence Head Name) → Option (TreePatFields Head (Occurrence Head Name))
  | .nil => some .nil
  | .cons depth pattern rest =>
      match graftTree σ pattern, graftFields σ rest with
      | some pattern', some rest' => some (.cons depth pattern' rest')
      | _, _ => none
end

mutual
theorem graftTree_literal (σ : Subst Name (Term Head)) (t : Term Head) :
    graftTree σ (literal t) = some (literal t) := by
  cases t with
  | idx index => rfl
  | node head fields =>
      simp only [literal, graftTree, graftFields_literal σ fields, Option.map_some]

theorem graftFields_literal (σ : Subst Name (Term Head)) (fields : Fields Head) :
    graftFields σ (literalFields fields) = some (literalFields fields) := by
  cases fields with
  | nil => rfl
  | cons depth body rest =>
      simp only [literalFields, graftFields, graftTree_literal σ body, graftFields_literal σ rest]
end

mutual
/-- The empty assignment changes nothing. -/
theorem graftTree_empty (p : TreePat Head (Occurrence Head Name)) :
    graftTree (fun _ => none) p = some p := by
  cases p with
  | mvar occurrence => rfl
  | idx index => rfl
  | node head fields => simp only [graftTree, graftFields_empty fields, Option.map_some]

theorem graftFields_empty (fields : TreePatFields Head (Occurrence Head Name)) :
    graftFields (fun _ => none) fields = some fields := by
  cases fields with
  | nil => rfl
  | cons depth pattern rest => simp only [graftFields, graftTree_empty pattern, graftFields_empty rest]
end

mutual
/-- **Two assignments in turn are their sequence.** -/
theorem graftTree_after (outer inner : Subst Name (Term Head)) (p : TreePat Head (Occurrence Head Name)) :
    graftTree (after outer inner) p = (graftTree inner p).bind (graftTree outer) := by
  cases p with
  | mvar occurrence =>
      cases assigned : inner occurrence.name with
      | none => simp [graftTree, after, assigned]
      | some body =>
          simp only [graftTree, after, assigned, Option.some_or]
          cases graft occurrence.arity occurrence.arguments body with
          | none => rfl
          | some result => simp [graftTree_literal]
  | idx index => rfl
  | node head fields =>
      simp only [graftTree, graftFields_after outer inner fields]
      cases graftFields inner fields with
      | none => rfl
      | some fields' => simp [graftTree]

theorem graftFields_after (outer inner : Subst Name (Term Head))
    (fields : TreePatFields Head (Occurrence Head Name)) :
    graftFields (after outer inner) fields = (graftFields inner fields).bind (graftFields outer) := by
  cases fields with
  | nil => rfl
  | cons depth pattern rest =>
      simp only [graftFields, graftTree_after outer inner pattern, graftFields_after outer inner rest]
      cases graftTree inner pattern with
      | none => rfl
      | some pattern' =>
          cases graftFields inner rest with
          | none =>
              simp only [Option.bind_some, Option.bind_none]
              cases graftTree outer pattern' <;> rfl
          | some rest' => simp [graftFields]
end

mutual
/-- **The instances of a partial instantiation** are the instances of the original under the first
assignment followed by the second. -/
theorem graftTree_inst (σ τ : Subst Name (Term Head)) (p : TreePat Head (Occurrence Head Name)) :
    (graftTree σ p).bind (fun q => q.inst (Pattern.atOccurrence τ)) =
      p.inst (Pattern.atOccurrence (after τ σ)) := by
  cases p with
  | mvar occurrence =>
      cases assigned : σ occurrence.name with
      | none => simp [graftTree, assigned, TreePat.inst, Pattern.atOccurrence, after]
      | some body =>
          simp only [graftTree, assigned, TreePat.inst, Pattern.atOccurrence, after, Option.some_or,
            Option.bind_some]
          cases graft occurrence.arity occurrence.arguments body with
          | none => rfl
          | some result => simp [literal_inst]
  | idx index => rfl
  | node head fields =>
      simp only [graftTree, TreePat.inst, ← graftFields_inst σ τ fields]
      cases graftFields σ fields with
      | none => rfl
      | some fields' => simp [TreePat.inst]

theorem graftFields_inst (σ τ : Subst Name (Term Head)) (fields : TreePatFields Head (Occurrence Head Name)) :
    (graftFields σ fields).bind (fun q => q.inst (Pattern.atOccurrence τ)) =
      fields.inst (Pattern.atOccurrence (after τ σ)) := by
  cases fields with
  | nil => rfl
  | cons depth pattern rest =>
      simp only [graftFields, TreePatFields.inst, ← graftTree_inst σ τ pattern,
        ← graftFields_inst σ τ rest]
      cases graftTree σ pattern with
      | none => rfl
      | some pattern' =>
          cases graftFields σ rest with
          | none =>
              simp only [Option.bind_some, Option.bind_none]
              cases pattern'.inst (Pattern.atOccurrence τ) <;> rfl
          | some rest' => simp [TreePatFields.inst]
end

mutual
theorem occurrences_literal (t : Term Head) :
    occurrences (literal t : TreePat Head (Occurrence Head Name)) = [] := by
  cases t with
  | idx index => rfl
  | node head fields => exact fieldOccurrences_literal fields

theorem fieldOccurrences_literal (fields : Fields Head) :
    fieldOccurrences (literalFields fields : TreePatFields Head (Occurrence Head Name)) = [] := by
  cases fields with
  | nil => rfl
  | cons depth body rest =>
      simp only [literalFields, fieldOccurrences, occurrences_literal body, fieldOccurrences_literal rest,
        List.nil_append]
end

mutual
/-- **No occurrence is created** by a partial instantiation. -/
theorem graftTree_occurrences {σ : Subst Name (Term Head)} :
    ∀ {p q : TreePat Head (Occurrence Head Name)}, graftTree σ p = some q →
      ∀ o ∈ occurrences q, o ∈ occurrences p
  | .mvar occurrence, q, grafted, o, member => by
      cases assigned : σ occurrence.name with
      | none =>
          simp only [graftTree, assigned, Option.some.injEq] at grafted
          subst grafted
          exact member
      | some body =>
          simp only [graftTree, assigned] at grafted
          obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp grafted
          rw [occurrences_literal] at member
          cases member
  | .idx index, q, grafted, o, member => by
      simp only [graftTree, Option.some.injEq] at grafted
      subst grafted
      cases member
  | .node head fields, q, grafted, o, member => by
      simp only [graftTree] at grafted
      obtain ⟨fields', inner, rfl⟩ := Option.map_eq_some_iff.mp grafted
      exact graftFields_occurrences inner o member

theorem graftFields_occurrences {σ : Subst Name (Term Head)} :
    ∀ {fields fields' : TreePatFields Head (Occurrence Head Name)}, graftFields σ fields = some fields' →
      ∀ o ∈ fieldOccurrences fields', o ∈ fieldOccurrences fields
  | .nil, fields', grafted, o, member => by
      simp only [graftFields, Option.some.injEq] at grafted
      subst grafted
      cases member
  | .cons depth pattern rest, fields', grafted, o, member => by
      simp only [graftFields] at grafted
      cases first : graftTree σ pattern with
      | none => simp [first] at grafted
      | some pattern' =>
          cases second : graftFields σ rest with
          | none => simp [first, second] at grafted
          | some rest' =>
              simp only [first, second, Option.some.injEq] at grafted
              subst grafted
              simp only [fieldOccurrences, List.mem_append] at member ⊢
              rcases member with here | later
              · exact .inl (graftTree_occurrences first o here)
              · exact .inr (graftFields_occurrences second o later)
end

/-! ## Patterns -/

/-- The partial instantiation of a pattern, in its scope. -/
def graftPattern (σ : Subst Name (Term Head)) (p : Pattern Head Name) : Option (Pattern Head Name) :=
  (graftTree σ p.tree).map fun tree => ⟨p.scope, tree⟩

/-- The instance of a pattern, or of none, which has no instance. -/
def instOf (τ : Subst Name (Term Head)) (t : Option (Pattern Head Name)) : Option (Term Head) :=
  t.bind fun p => p.inst τ

theorem graftPattern_inst (σ τ : Subst Name (Term Head)) (p : Pattern Head Name) :
    instOf τ (graftPattern σ p) = p.inst (after τ σ) := by
  apply Option.ext
  intro result
  rw [Pattern.inst_iff, ← graftTree_inst]
  simp only [instOf, graftPattern]
  cases graftTree σ p.tree with
  | none => simp
  | some q => simp [Pattern.inst_iff]

theorem graftPattern_empty (p : Pattern Head Name) : graftPattern (fun _ => none) p = some p := by
  simp [graftPattern, graftTree_empty]

theorem graftPattern_after (outer inner : Subst Name (Term Head)) (p : Pattern Head Name) :
    graftPattern (after outer inner) p = (graftPattern inner p).bind (graftPattern outer) := by
  simp only [graftPattern, graftTree_after]
  cases graftTree inner p.tree <;> rfl

/-- The input check is kept by partial instantiation. -/
theorem graftPattern_checked {σ : Subst Name (Term Head)} {p q : Pattern Head Name}
    (checked : p.inputCheck = true) (grafted : graftPattern σ p = some q) : q.inputCheck = true := by
  obtain ⟨tree, inner, rfl⟩ := Option.map_eq_some_iff.mp grafted
  simp only [Pattern.inputCheck, List.all_eq_true] at checked ⊢
  intro o member
  exact checked o (graftTree_occurrences inner o member)

variable [DecidableEq Head] [DecidableEq Name]

/-- An assignment followed by any other agrees with it on a pattern it instantiates. -/
theorem inst_after_iff {σ : Subst Name (Term Head)} {p : Pattern Head Name} {result : Term Head} :
    (∀ τ, p.inst (after τ σ) = some result) ↔ p.inst σ = some result := by
  constructor
  · intro every
    have first := every (fun _ => none)
    rwa [after_empty] at first
  · intro applied τ
    have bound := Pattern.inst_bound σ p (by rw [applied]; rfl)
    rw [Pattern.inst_local (after τ σ) σ p (fun name member => ?_)]
    · exact applied
    · obtain ⟨body, assigned⟩ := Option.isSome_iff_exists.mp (bound name member)
      simp [after, assigned]

/-- An instance is kept by extending the assignment. -/
theorem inst_extends {θ σ : Subst Name (Term Head)} (grow : Extends θ σ) {p : Pattern Head Name}
    {result : Term Head} (applied : p.inst θ = some result) : p.inst σ = some result := by
  have bound := Pattern.inst_bound θ p (by rw [applied]; rfl)
  rw [← applied]
  apply Pattern.inst_local
  intro name member
  obtain ⟨body, assigned⟩ := Option.isSome_iff_exists.mp (bound name member)
  rw [assigned, grow name body assigned]

/-! ## The checked fragment -/

/-- **The terms of the checked fragment**: a pattern passing the input check, or none, the term whose
instantiation has failed. -/
abbrev Fragment (Head Name : Type) [DecidableEq Head] [DecidableEq Name] :=
  {t : Option (Pattern Head Name) // t.all Pattern.inputCheck = true}

instance : Inhabited (Fragment Head Name) := ⟨⟨none, rfl⟩⟩

/-- A checked pattern as a term. -/
def Fragment.of (p : Pattern Head Name) (checked : p.inputCheck = true) : Fragment Head Name :=
  ⟨some p, checked⟩

omit [DecidableEq Head] [DecidableEq Name] in
theorem bind_checked (σ : Subst Name (Term Head)) :
    ∀ t : Option (Pattern Head Name), t.all Pattern.inputCheck = true →
      (t.bind (graftPattern σ)).all Pattern.inputCheck = true
  | none, _ => rfl
  | some p, checked => by
      change (graftPattern σ p).all Pattern.inputCheck = true
      cases grafted : graftPattern σ p with
      | none => rfl
      | some q => exact graftPattern_checked checked grafted

/-- Partial instantiation of a term. -/
def applyFragment (σ : Subst Name (Term Head)) (t : Fragment Head Name) : Fragment Head Name :=
  ⟨t.val.bind (graftPattern σ), bind_checked σ t.val t.property⟩

theorem applyFragment_inst (σ τ : Subst Name (Term Head)) (t : Fragment Head Name) :
    instOf τ (applyFragment σ t).val = instOf (after τ σ) t.val := by
  obtain ⟨term, _⟩ := t
  cases term with
  | none => rfl
  | some p => exact graftPattern_inst σ τ p

/-- **The substitution action of the checked fragment**: partial instantiation, terms equal when
they have the same instance under every assignment. -/
def action : SubstitutionAction (Fragment Head Name) (Subst Name (Term Head)) where
  E s t := ∀ τ, instOf τ s.val = instOf τ t.val
  equivalence := ⟨fun _ _ => rfl, fun same τ => (same τ).symm, fun one two τ => (one τ).trans (two τ)⟩
  apply := applyFragment
  identity := fun _ => none
  compose outer inner := after outer inner
  apply_identity t := by
    apply Subtype.ext
    obtain ⟨term, _⟩ := t
    cases term with
    | none => rfl
    | some p => exact graftPattern_empty p
  apply_compose outer inner t := by
    apply Subtype.ext
    obtain ⟨term, _⟩ := t
    cases term with
    | none => rfl
    | some p => exact graftPattern_after outer inner p
  preserves σ {s t} same τ := by
    rw [applyFragment_inst, applyFragment_inst]
    exact same (after τ σ)

/-! ## The matcher and its laws -/

/-- **Closed binding trees**, the values of the store. -/
abbrev Closed (Head : Type) := {t : Term Head // Term.supportedAt 0 t = true}

/-- A closed tree as a term: a pattern at scope zero without occurrences. -/
def embed (a : Closed Head) : Fragment Head Name :=
  ⟨some ⟨0, literal a.val⟩, by simp [Pattern.inputCheck, occurrences_literal]⟩

theorem embed_inst (τ : Subst Name (Term Head)) (a : Closed Head) :
    instOf τ (embed (Name := Name) a).val = some a.val := by
  simp [instOf, embed, Pattern.inst_iff, literal_inst, a.property]

/-- **The contextual matcher on the checked fragment**: a premise is matched by `match?`, a template
instantiates to a closed tree. -/
def matcher : Derivation.Matcher (Fragment Head Name) (Closed Head) (Subst Name (Term Head)) where
  empty := fun _ => none
  extend θ t a := t.val.bind fun p => match? p θ a.val
  instantiate θ t := (instOf θ t.val).bind fun result =>
    if closed : Term.supportedAt 0 result = true then some ⟨result, closed⟩ else none

theorem matcher_instantiate {θ : Subst Name (Term Head)} {t : Fragment Head Name} {a : Closed Head}
    (instantiated : matcher.instantiate θ t = some a) : instOf θ t.val = some a.val := by
  simp only [matcher] at instantiated
  cases found : instOf θ t.val with
  | none => simp [found] at instantiated
  | some result =>
      rw [found, Option.bind_some] at instantiated
      split at instantiated
      · cases instantiated
        rfl
      · cases instantiated

/-- **The laws of the contextual matcher on the checked fragment.** -/
def semantics : Derivation.Semantics (action (Head := Head) (Name := Name)) matcher where
  embed := embed
  reflects a b := by
    constructor
    · intro same
      have values := same (fun _ => none)
      rw [embed_inst, embed_inst] at values
      exact Subtype.ext (Option.some.inj values)
    · rintro rfl τ
      rfl
  fixed σ a τ := by
    change instOf τ (applyFragment σ (embed a)).val = instOf τ (embed a).val
    rw [applyFragment_inst, embed_inst, embed_inst]
  Denotes θ σ := Extends θ σ
  denotes_empty _ _ _ unassigned := by cases unassigned
  extend_iff θ t a σ := by
    obtain ⟨term, checked⟩ := t
    change (∃ θ', (term.bind fun p => match? p θ a.val) = some θ' ∧ Extends θ' σ) ↔
      Extends θ σ ∧ ∀ τ, instOf τ (applyFragment σ ⟨term, checked⟩).val = instOf τ (embed a).val
    cases term with
    | none =>
        constructor
        · rintro ⟨_, impossible, _⟩
          cases impossible
        · rintro ⟨_, same⟩
          have values := same (fun _ => none)
          rw [embed_inst] at values
          cases values
    | some p =>
        have pChecked : p.inputCheck = true := checked
        have solvedIff : (∀ τ, instOf τ (applyFragment σ ⟨some p, checked⟩).val =
            instOf τ (embed (Name := Name) a).val) ↔ p.inst σ = some a.val := by
          rw [← inst_after_iff]
          refine forall_congr' fun τ => ?_
          rw [applyFragment_inst, embed_inst]
          rfl
        rw [solvedIff]
        constructor
        · rintro ⟨θ', matched, grow⟩
          have step := match_sound matched
          exact ⟨Extends.trans step.extends_ grow, inst_extends grow ((solves_iff _ _ _).mp step.solves)⟩
        · rintro ⟨grow, solved⟩
          let goal : Subst Name (Term Head) := fun name => if name ∈ p.vars then σ name else θ name
          have agrees : ∀ name ∈ p.vars, goal name = σ name := fun name member => ite_eq_left member
          have step : layer.Step θ p a.val goal := by
            refine ⟨?_, ?_, ?_⟩
            · intro name body assigned
              by_cases member : name ∈ p.vars
              · rw [agrees name member]
                exact grow name body assigned
              · change (if name ∈ p.vars then σ name else θ name) = some body
                rw [ite_eq_right member]
                exact assigned
            · intro name outside
              exact ite_eq_right outside
            · apply (solves_iff _ _ _).mpr
              rw [Pattern.inst_local goal σ p agrees]
              exact solved
          refine ⟨goal, (checked_match_exact pChecked θ goal a.val).mpr step, ?_⟩
          intro name body assigned
          by_cases member : name ∈ p.vars
          · rw [← agrees name member]
            exact assigned
          · change (if name ∈ p.vars then σ name else θ name) = some body at assigned
            rw [ite_eq_right member] at assigned
            exact grow name body assigned
  extend_inhabited _ _ _ θ' _ := ⟨θ', Extends.refl θ'⟩
  instantiate_sound θ t a σ instantiated grow τ := by
    have found := matcher_instantiate instantiated
    change instOf τ (applyFragment σ t).val = instOf τ (embed a).val
    rw [applyFragment_inst, embed_inst]
    obtain ⟨term, _⟩ := t
    cases term with
    | none => cases found
    | some p => exact inst_after_iff.mpr (inst_extends grow found) τ

/-! ## Controls -/

namespace Controls

/-- `λx. ?F[x]`: a metavariable of arity one applied to the bound variable. -/
def underBinder : Pattern Nat Nat := ⟨0, .node 1 (.cons 1 (.mvar ⟨0, 1, [.idx 0]⟩) .nil)⟩

/-- `λx. λy. ?F[x]`: the same metavariable beneath a second binder. -/
def weakened : Pattern Nat Nat := ⟨0, .node 1 (.cons 1 (.node 1 (.cons 1 (.mvar ⟨0, 1, [.idx 1]⟩) .nil)) .nil)⟩

/-- The closed identity `λx. x`. -/
def identity : Closed Nat := ⟨.node 1 (.cons 1 (.idx 0) .nil), by decide⟩

theorem underBinder_checked : underBinder.inputCheck = true := by decide

theorem weakened_checked : weakened.inputCheck = true := by decide

/-- **A binder is opened by the match**: `λx. ?F[x]` against `λx. x` binds `?F` to its parameter,
and `λx. λy. ?F[x]` then instantiates to `λx. λy. x`. -/
theorem opens_and_weakens :
    ((matcher (Head := Nat) (Name := Nat)).extend (fun _ => none) (.of underBinder underBinder_checked)
        identity).map (fun θ => θ 0) = some (some (.idx 0)) ∧
      ((matcher (Head := Nat) (Name := Nat)).extend (fun _ => none) (.of underBinder underBinder_checked)
        identity).bind (fun θ => (matcher.instantiate θ (.of weakened weakened_checked)).map Subtype.val) =
        some (.node 1 (.cons 1 (.node 1 (.cons 1 (.idx 1) .nil)) .nil)) := by
  decide

/-- A metavariable applied to a repeated variable. -/
def repeated : Pattern Nat Nat := ⟨2, .mvar ⟨0, 2, [.idx 0, .idx 0]⟩⟩

/-- **A pattern failing the input check is outside the fragment**: it is no term of the fragment,
and the matcher answers none at it although an assignment solves it. -/
theorem unchecked_outside :
    ¬ (some repeated).all Pattern.inputCheck = true ∧
      repeated.inst (fun name => if name = 0 then some (.idx 0) else none) = some (.idx 0) ∧
      match? repeated (fun _ => none) (.idx 0) = none := by
  decide

end Controls

end Mettapedia.Machines.TIsa.Derivation.ContextualSemantics
