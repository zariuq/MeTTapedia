module

public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

/-!
# Signature-derived binder-aware traversals on binding trees

This module specifies the calculus construct `(traverse ...)` over the common
signature-indexed abstract binding trees (`SignatureIndexedABT.Term`).

A sorted binding signature declares, for each constructor head, its result sort
and the `(binderDepth, fieldSort)` specification of every field.  Given a target
sort `target` and a finite table of non-structural override clauses, two generic
traversals are derived automatically from the signature with zero per-constructor
boilerplate for ordinary nodes:

* **Universal traversal (`:combine all`):** `TraverseAll sig target ov t` holds
  when `t` is a bound index, satisfies an explicit override clause (whose side
  condition and recursive subgoals cover unfolding rules such as definition
  acyclicity `no-reach`), or is a declared constructor of sort `target` without
  overrides whose `target`-sorted fields all satisfy `TraverseAll` (skipping
  fields of every other sort, such as `Tp` inside `TypeApp`).  Undeclared
  constructors (e.g. an excluded placeholder `Gpa`), wrong-sort heads, and wrong
  arities or binder depths are strictly **refused**, never vacuously accepted.
* **Collector traversal (`:combine emit`):** `traverseCollect sig target emit t`
  collects emitted elements across all `target`-sorted children while skipping
  all other sorts (covering citation scans such as `pf-collect`).

## Main theorems

* `conforms_of_conformsSorted`: well-sorted terms conform to
  `SignatureIndexedABT.Term.conforms`.
* `traverseAll_iff_derivableByRules`: exact equivalence between `TraverseAll`
  and the finite list of generated per-constructor clauses `expandAllRules`.
* `traverseAll_lift` & `traverseAll_instantiateAt_iff`: shift and fresh-leaf
  binder-opening invariance (traversing directly under binders agrees with
  opening each binding field at a fresh leaf).
* `traverseAllFuel_sound`: soundness of the computable fuel-bounded checker.
* `mem_traverseCollect_iff_derivable`: exact equivalence between the computable
  collector `traverseCollect` and explicit forward collection rules.
* `traverseCollect_lift` & `traverseCollect_instantiateAt`: shift and
  fresh-leaf opening invariance for `:combine emit`.
* `traverseCollect_empty_iff_traverseAll`: duality between empty emission and
  universal traversal on well-sorted terms.
* `MegalodonControls`: positive and negative controls over the exact Megalodon
  signature (`Tp`, `Tm`, `Pf`), including exact rule counts for `no-reach`
  and `pf-collect`.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.SignatureTraversal

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

set_option autoImplicit false

/-! ## 1. Sorted binding signatures -/

/-- Specification of one constructor field: how many binders it enters and its sort. -/
structure FieldSpec (Srt : Type) where
  depth : Nat
  sort : Srt
  deriving DecidableEq, Repr

/-- Specification of one constructor in a sorted binding signature. -/
structure CtorSpec (Srt Head : Type) where
  head : Head
  resultSort : Srt
  fields : List (FieldSpec Srt)
  deriving DecidableEq, Repr

/-- A finite sorted binding signature. -/
structure SortedSig (Srt Head : Type) where
  ctors : List (CtorSpec Srt Head)
  deriving DecidableEq, Repr

namespace SortedSig

/-- Look up the first declaration of a constructor head. -/
def lookupCtor {Srt Head : Type} [DecidableEq Head]
    (sig : SortedSig Srt Head) (h : Head) : Option (CtorSpec Srt Head) :=
  sig.ctors.find? (fun c => decide (c.head = h))

/-- Whether every constructor head is declared at most once. -/
def noDupHeads {Srt Head : Type} [DecidableEq Head] (sig : SortedSig Srt Head) : Bool :=
  (sig.ctors.map (·.head)).Nodup |> decide

/-- Project the declared binder depths of a head for `SignatureIndexedABT.Term.conforms`. -/
def depthSig {Srt Head : Type} [DecidableEq Head]
    (sig : SortedSig Srt Head) (h : Head) : List Nat :=
  match sig.lookupCtor h with
  | some spec => spec.fields.map (·.depth)
  | none => []

/-- Every declared constructor of sort `target` not listed in `overridden`. -/
def structuralCtors {Srt Head : Type} [DecidableEq Srt]
    (sig : SortedSig Srt Head) (target : Srt)
    (overridden : Head → Bool) : List (CtorSpec Srt Head) :=
  sig.ctors.filter (fun c => decide (c.resultSort = target) && !overridden c.head)

theorem find?_ctor_eq_some_iff {Srt Head : Type} [DecidableEq Head]
    (cs : List (CtorSpec Srt Head)) {h : Head} {spec : CtorSpec Srt Head}
    (hnd : (cs.map (·.head)).Nodup) :
    cs.find? (fun c => decide (c.head = h)) = some spec ↔ spec ∈ cs ∧ spec.head = h := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases hnd with ⟨hnot, hnd_r⟩
      by_cases hch : c.head = h
      · have hfind : (c :: rest).find? (fun x => decide (x.head = h)) = some c := by
          simp [List.find?, hch]
        rw [hfind]
        simp only [Option.some.injEq, List.mem_cons]
        constructor
        · intro heq; subst heq; exact ⟨Or.inl rfl, hch⟩
        · rintro ⟨rfl | hmem, hsh⟩
          · rfl
          · exfalso; exact hnot ⟨spec, hmem, by rw [hsh, hch]⟩
      · have hfind : (c :: rest).find? (fun x => decide (x.head = h)) =
            rest.find? (fun x => decide (x.head = h)) := by
          simp [List.find?, hch]
        rw [hfind, ih hnd_r]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hmem, hsh⟩; exact ⟨Or.inr hmem, hsh⟩
        · rintro ⟨rfl | hmem, hsh⟩
          · exact absurd hsh hch
          · exact ⟨hmem, hsh⟩

theorem lookupCtor_eq_some_iff {Srt Head : Type} [DecidableEq Head]
    {sig : SortedSig Srt Head} {h : Head} {spec : CtorSpec Srt Head}
    (hnd : (sig.ctors.map (·.head)).Nodup) :
    sig.lookupCtor h = some spec ↔ spec ∈ sig.ctors ∧ spec.head = h :=
  find?_ctor_eq_some_iff sig.ctors hnd

end SortedSig

/-! ## 2. Sort conformance and bridge to `Term.conforms` -/

section Conforms

variable {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]

mutual

/-- Check that `t` conforms to `sig` at sort `expected`.
    Bound indices are accepted at any sort; undeclared heads are rejected. -/
def conformsSorted (sig : SortedSig Srt Head) (expected : Srt) : Term Head → Bool
  | .idx _ => true
  | .node h fs =>
      match sig.lookupCtor h with
      | some spec => decide (spec.resultSort = expected) && fieldsConformSorted sig spec.fields fs
      | none => false

/-- Check that `fs` match `specs` in length, binder depth, and recursive sort. -/
def fieldsConformSorted (sig : SortedSig Srt Head) :
    List (FieldSpec Srt) → Fields Head → Bool
  | [], .nil => true
  | spec :: specs, .cons d child rest =>
      decide (d = spec.depth) && conformsSorted sig spec.sort child &&
        fieldsConformSorted sig specs rest
  | _, _ => false

end

mutual

/-- Well-sorted terms satisfy `SignatureIndexedABT.Term.conforms`. -/
theorem conforms_of_conformsSorted (sig : SortedSig Srt Head) (expected : Srt)
    (t : Term Head) (h : conformsSorted sig expected t = true) :
    Term.conforms sig.depthSig t = true := by
  cases t with
  | idx _ => rfl
  | node hd fs =>
      simp only [conformsSorted] at h
      cases hl : sig.lookupCtor hd with
      | none => simp [hl] at h
      | some spec =>
          simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [Term.conforms, SortedSig.depthSig, hl]
          exact fieldsConforms_of_fieldsConformSorted sig spec.fields fs h.2

theorem fieldsConforms_of_fieldsConformSorted (sig : SortedSig Srt Head)
    (specs : List (FieldSpec Srt)) (fs : Fields Head)
    (h : fieldsConformSorted sig specs fs = true) :
    Term.Fields.conforms sig.depthSig (specs.map (·.depth)) fs = true := by
  cases specs with
  | nil =>
      cases fs with
      | nil => rfl
      | cons _ _ _ => simp [fieldsConformSorted] at h
  | cons sp sps =>
      cases fs with
      | nil => simp [fieldsConformSorted] at h
      | cons d child rest =>
          simp only [fieldsConformSorted, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨hd, hc⟩, hr⟩
          simp only [List.map_cons, Term.Fields.conforms, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hd, conforms_of_conformsSorted sig sp.sort child hc⟩,
            fieldsConforms_of_fieldsConformSorted sig sps rest hr⟩

end

mutual

/-- Shifting preserves sort conformance. -/
theorem conformsSorted_lift (sig : SortedSig Srt Head) (expected : Srt)
    (cutoff amount : Nat) (t : Term Head) :
    conformsSorted sig expected (Term.lift cutoff amount t) =
      conformsSorted sig expected t := by
  cases t with
  | idx k =>
      by_cases hk : k < cutoff <;> simp [Term.lift, conformsSorted, hk]
  | node hd fs =>
      simp only [Term.lift, conformsSorted]
      cases hl : sig.lookupCtor hd with
      | none => rfl
      | some spec =>
          simp [fieldsConformSorted_lift sig spec.fields cutoff amount fs]

theorem fieldsConformSorted_lift (sig : SortedSig Srt Head)
    (specs : List (FieldSpec Srt)) (cutoff amount : Nat) (fs : Fields Head) :
    fieldsConformSorted sig specs (Term.Fields.lift cutoff amount fs) =
      fieldsConformSorted sig specs fs := by
  cases specs with
  | nil => cases fs <;> rfl
  | cons sp sps =>
      cases fs with
      | nil => rfl
      | cons d child rest =>
          simp only [Term.Fields.lift, fieldsConformSorted]
          rw [conformsSorted_lift, fieldsConformSorted_lift]

end

end Conforms

/-! ## 3. Shared `targetChildren?` extractor & universal traversal (`:combine all`) -/

/-- One non-structural override clause for a constructor head.
    `guard fs` states the side condition on the constructor's fields, and
    `subgoals fs` lists the additional recursive targets (e.g. `[]` for an
    opaque parameter in `no-reach`, `[body]` for a transparent definition). -/
structure OverrideClause (Head : Type) where
  guard : Fields Head → Prop
  subgoals : Fields Head → List (Term Head)

/-- Override table keyed by constructor head. An empty list means the head
    uses its signature-derived structural traversal rule. -/
abbrev OverrideTable (Head : Type) := Head → List (OverrideClause Head)

/-- Extract the direct children of fields whose declared sort equals `target`,
    returning `none` when arity or any binder depth mismatches `specs`. -/
def targetChildren? {Srt Head : Type} [DecidableEq Srt] (target : Srt) :
    List (FieldSpec Srt) → Fields Head → Option (List (Term Head))
  | [], .nil => some []
  | sp :: sps, .cons d child rest =>
      if d = sp.depth then
        (targetChildren? target sps rest).map fun cs =>
          if sp.sort = target then child :: cs else cs
      else none
  | _, _ => none

private theorem targetChildren?_sizeOf {Srt Head : Type} [DecidableEq Srt]
    {target : Srt} {specs : List (FieldSpec Srt)} {fs : Fields Head}
    {cs : List (Term Head)} {ch : Term Head}
    (htc : targetChildren? target specs fs = some cs) (hcm : ch ∈ cs) :
    sizeOf ch < sizeOf fs := by
  induction specs generalizing fs cs with
  | nil =>
      cases fs <;> simp [targetChildren?] at htc
      subst htc; simp at hcm
  | cons sp sps ih =>
      cases fs with
      | nil => simp [targetChildren?] at htc
      | cons d c0 r0 =>
          simp only [targetChildren?] at htc
          split at htc
          · cases hr : targetChildren? target sps r0 with
            | none => simp [hr] at htc
            | some rs =>
                simp only [hr, Option.map_some, Option.some.injEq] at htc
                by_cases hs : sp.sort = target
                · simp only [hs, ↓reduceIte] at htc
                  subst htc
                  rcases List.mem_cons.mp hcm with rfl | hcm'
                  · simp; omega
                  · have := ih hr hcm'; simp; omega
                · simp only [hs, ↓reduceIte] at htc
                  subst htc
                  have := ih hr hcm; simp; omega
          · simp at htc

private theorem targetChildren?_of_fieldsConformSorted {Srt Head : Type}
    [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt)
    (specs : List (FieldSpec Srt)) (fs : Fields Head)
    (hc : fieldsConformSorted sig specs fs = true) :
    ∃ cs, targetChildren? target specs fs = some cs := by
  induction specs generalizing fs with
  | nil =>
      cases fs with
      | nil => exact ⟨[], rfl⟩
      | cons _ _ _ => simp [fieldsConformSorted] at hc
  | cons sp sps ih =>
      cases fs with
      | nil => simp [fieldsConformSorted] at hc
      | cons d child rest =>
          simp only [fieldsConformSorted, Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases ih rest hc.2 with ⟨rs, hrs⟩
          exact ⟨if sp.sort = target then child :: rs else rs,
            by simp [targetChildren?, hc.1.1, hrs]⟩

private theorem targetChildren?_conforms {Srt Head : Type}
    [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt}
    {specs : List (FieldSpec Srt)} {fs : Fields Head} {cs : List (Term Head)} {ch : Term Head}
    (hfconf : fieldsConformSorted sig specs fs = true)
    (htc : targetChildren? target specs fs = some cs)
    (hcm : ch ∈ cs) :
    conformsSorted sig target ch = true := by
  induction specs generalizing fs cs with
  | nil =>
      cases fs <;> simp [targetChildren?] at htc
      subst htc; simp at hcm
  | cons sp sps ih =>
      cases fs with
      | nil => simp [targetChildren?] at htc
      | cons d c0 r0 =>
          simp only [fieldsConformSorted, Bool.and_eq_true, decide_eq_true_eq] at hfconf
          simp only [targetChildren?, hfconf.1.1, ↓reduceIte] at htc
          cases hr : targetChildren? target sps r0 with
          | none => simp [hr] at htc
          | some rs =>
              simp only [hr, Option.map_some, Option.some.injEq] at htc
              by_cases hs : sp.sort = target
              · simp only [hs, ↓reduceIte] at htc
                subst htc
                rcases List.mem_cons.mp hcm with rfl | hcm'
                · rw [← hs]; exact hfconf.1.2
                · exact ih hfconf.2 hr hcm'
              · simp only [hs, ↓reduceIte] at htc
                subst htc
                exact ih hfconf.2 hr hcm

mutual

/-- Declarative universal traversal `(traverse ... :over target :combine all)`. -/
inductive TraverseAll {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt) (ov : OverrideTable Head) :
    Term Head → Prop where
  | idx (k : Nat) : TraverseAll sig target ov (.idx k)
  | override {h : Head} {fs : Fields Head} {cl : OverrideClause Head}
      (hcl : cl ∈ ov h) (hg : cl.guard fs)
      (hsub : ∀ u ∈ cl.subgoals fs, TraverseAll sig target ov u) :
      TraverseAll sig target ov (.node h fs)
  | structural {h : Head} {fs : Fields Head} {spec : CtorSpec Srt Head}
      (hno : ov h = []) (hlook : sig.lookupCtor h = some spec)
      (hsort : spec.resultSort = target)
      (hfields : TraverseAllFields sig target ov spec.fields fs) :
      TraverseAll sig target ov (.node h fs)

/-- Field-by-field structural descent for `TraverseAll`: checks every field's
    exact binder depth, recurses on `target`-sorted fields, and skips all others. -/
inductive TraverseAllFields {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt) (ov : OverrideTable Head) :
    List (FieldSpec Srt) → Fields Head → Prop where
  | nil : TraverseAllFields sig target ov [] .nil
  | consTarget {d : Nat} {child : Term Head} {rest : Fields Head}
      {specs : List (FieldSpec Srt)}
      (hchild : TraverseAll sig target ov child)
      (hrest : TraverseAllFields sig target ov specs rest) :
      TraverseAllFields sig target ov (⟨d, target⟩ :: specs) (.cons d child rest)
  | consOther {d : Nat} {s : Srt} {child : Term Head} {rest : Fields Head}
      {specs : List (FieldSpec Srt)}
      (hne : s ≠ target)
      (hrest : TraverseAllFields sig target ov specs rest) :
      TraverseAllFields sig target ov (⟨d, s⟩ :: specs) (.cons d child rest)

end

/-- An undeclared head without an override clause is always refused by `TraverseAll`. -/
theorem not_traverseAll_of_undeclared {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head}
    {h : Head} {fs : Fields Head}
    (hno : ov h = []) (hund : sig.lookupCtor h = none) :
    ¬ TraverseAll sig target ov (.node h fs) := by
  intro ht
  cases ht with
  | override hcl _ _ => simp [hno] at hcl
  | structural _ hlook _ _ => simp [hund] at hlook

/-- A declared head of another sort without an override clause is refused by `TraverseAll`. -/
theorem not_traverseAll_of_wrong_sort {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head}
    {h : Head} {fs : Fields Head} {spec : CtorSpec Srt Head}
    (hno : ov h = []) (hlook : sig.lookupCtor h = some spec) (hne : spec.resultSort ≠ target) :
    ¬ TraverseAll sig target ov (.node h fs) := by
  intro ht
  cases ht with
  | override hcl _ _ => simp [hno] at hcl
  | structural _ hlook' hsort _ =>
      rw [hlook] at hlook'; cases hlook'; exact hne hsort

theorem traverseAllFields_iff_targetChildren? {Srt Head : Type}
    [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head}
    (specs : List (FieldSpec Srt)) (fs : Fields Head) :
    TraverseAllFields sig target ov specs fs ↔
      ∃ cs, targetChildren? target specs fs = some cs ∧
        ∀ u ∈ cs, TraverseAll sig target ov u := by
  induction specs generalizing fs with
  | nil =>
      cases fs with
      | nil => exact ⟨fun _ => ⟨[], rfl, by simp⟩, fun _ => .nil⟩
      | cons _ _ _ =>
          constructor
          · intro h; cases h
          · rintro ⟨_, h, _⟩; simp [targetChildren?] at h
  | cons sp sps ih =>
      cases fs with
      | nil =>
          constructor
          · intro h; cases h
          · rintro ⟨_, h, _⟩; simp [targetChildren?] at h
      | cons d child rest =>
          constructor
          · intro h
            cases h with
            | consTarget hchild hrest =>
                rcases (ih rest).mp hrest with ⟨cs, htc, hall⟩
                refine ⟨child :: cs, by simp [targetChildren?, htc], ?_⟩
                intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact hchild
                · exact hall u hu'
            | consOther hne hrest =>
                rcases (ih rest).mp hrest with ⟨cs, htc, hall⟩
                exact ⟨cs, by simp [targetChildren?, htc, hne], hall⟩
          · rintro ⟨cs, htc, hall⟩
            simp only [targetChildren?] at htc
            split at htc
            · next hd =>
                cases hrest : targetChildren? target sps rest with
                | none => simp [hrest] at htc
                | some rs =>
                    simp only [hrest, Option.map_some, Option.some.injEq] at htc
                    subst hd
                    by_cases hs : sp.sort = target
                    · cases sp with
                      | mk sd ss =>
                          simp only at hs; subst hs
                          simp only [↓reduceIte] at htc; subst htc
                          exact .consTarget (hall child List.mem_cons_self)
                            ((ih rest).mpr ⟨rs, hrest,
                              fun u hu => hall u (List.mem_cons_of_mem _ hu)⟩)
                    · simp only [hs, ↓reduceIte] at htc; subst htc
                      exact .consOther hs ((ih rest).mpr ⟨rs, hrest, hall⟩)
            · simp at htc

/-! ## 4. Exact equivalence to generated per-constructor rule table -/

/-- One explicit inference rule generated from `(traverse ... :combine all)`. -/
structure GeneratedRule (Head : Type) where
  head : Head
  isOverride : Bool
  matchFields : Fields Head → Option (List (Term Head))
  guard : Fields Head → Prop

/-- Derive `t` using a finite list of generated traversal rules. -/
inductive DerivableByRules {Head : Type}
    (rules : List (GeneratedRule Head)) : Term Head → Prop where
  | idx (k : Nat) : DerivableByRules rules (.idx k)
  | applyRule {h : Head} {fs : Fields Head} {r : GeneratedRule Head} {subs : List (Term Head)}
      (hr : r ∈ rules) (hh : r.head = h)
      (hmatch : r.matchFields fs = some subs) (hguard : r.guard fs)
      (hsubs : ∀ u ∈ subs, DerivableByRules rules u) :
      DerivableByRules rules (.node h fs)

/-- Expand `(traverse ... :over target :combine all)` into its explicit finite list of
    structural per-constructor rules plus explicit override rules. -/
def expandAllRules {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt)
    (ovEntries : List (Head × OverrideClause Head)) : List (GeneratedRule Head) :=
  let overridden (h : Head) : Bool := ovEntries.any (fun p => decide (p.1 = h))
  let structuralRules :=
    (sig.structuralCtors target overridden).map fun spec =>
      { head := spec.head
        isOverride := false
        matchFields := targetChildren? target spec.fields
        guard := fun _ => True }
  let overrideRules :=
    ovEntries.map fun (h, cl) =>
      { head := h
        isOverride := true
        matchFields := fun fs => some (cl.subgoals fs)
        guard := cl.guard }
  structuralRules ++ overrideRules

/-- Convert a finite list of `(head, clause)` override pairs into an `OverrideTable`. -/
def ovTableOf {Head : Type} [DecidableEq Head]
    (ovEntries : List (Head × OverrideClause Head)) (h : Head) : List (OverrideClause Head) :=
  (ovEntries.filter (fun p => decide (p.1 = h))).map Prod.snd

theorem ovTableOf_eq_nil_iff {Head : Type} [DecidableEq Head]
    (ovEntries : List (Head × OverrideClause Head)) (h : Head) :
    ovTableOf ovEntries h = [] ↔ ovEntries.any (fun p => decide (p.1 = h)) = false := by
  unfold ovTableOf
  induction ovEntries with
  | nil => simp
  | cons p ps ih =>
      by_cases hp : p.1 = h <;> simp [hp, ih]

theorem mem_ovTableOf_iff {Head : Type} [DecidableEq Head]
    (ovEntries : List (Head × OverrideClause Head)) (h : Head) (cl : OverrideClause Head) :
    cl ∈ ovTableOf ovEntries h ↔ (h, cl) ∈ ovEntries := by
  unfold ovTableOf
  induction ovEntries with
  | nil => simp
  | cons p ps ih =>
      rcases p with ⟨ph, pcl⟩
      by_cases hp : ph = h
      · subst hp; simp [eq_comm]
      · simp [hp, ih, Ne.symm hp]

private theorem traverseAll_to_rules {Srt Head : Type}
    [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} (hnd : (sig.ctors.map (·.head)).Nodup)
    (target : Srt) (ovEntries : List (Head × OverrideClause Head))
    {t : Term Head} (ht : TraverseAll sig target (ovTableOf ovEntries) t) :
    DerivableByRules (expandAllRules sig target ovEntries) t := by
  exact @TraverseAll.rec Srt Head _ _ sig target (ovTableOf ovEntries)
    (fun u _ => DerivableByRules (expandAllRules sig target ovEntries) u)
    (fun specs fs _ =>
      ∃ cs, targetChildren? target specs fs = some cs ∧
        ∀ u ∈ cs, DerivableByRules (expandAllRules sig target ovEntries) u)
    (fun k => DerivableByRules.idx k)
    (fun {h fs cl} hcl hg _ ih_sub =>
      DerivableByRules.applyRule
        (r := ⟨h, true, fun f => some (cl.subgoals f), cl.guard⟩)
        (List.mem_append_right _ (List.mem_map.mpr
          ⟨(h, cl), (mem_ovTableOf_iff ovEntries h cl).mp hcl, rfl⟩))
        rfl rfl hg ih_sub)
    (fun {h fs spec} hno hlook hsort _ ih_fields => by
      rcases ih_fields with ⟨cs, htc, hall⟩
      have ⟨hmem, hsh⟩ := (SortedSig.lookupCtor_eq_some_iff hnd).mp hlook
      have hnotov : ovEntries.any (fun p => decide (p.1 = spec.head)) = false := by
        rw [hsh]; exact (ovTableOf_eq_nil_iff ovEntries h).mp hno
      refine DerivableByRules.applyRule
        (r := ⟨spec.head, false, targetChildren? target spec.fields, fun _ => True⟩)
        ?_ hsh htc trivial hall
      unfold expandAllRules
      refine List.mem_append_left _ (List.mem_map.mpr ⟨spec, ?_, rfl⟩)
      simp [SortedSig.structuralCtors, hmem, hsort, hnotov])
    ⟨[], rfl, by simp⟩
    (fun {d child rest specs} _ _ ih_c ih_r => by
      rcases ih_r with ⟨cs, htc, hall⟩
      refine ⟨child :: cs, by simp [targetChildren?, htc], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ih_c
      · exact hall u hu')
    (fun {d s child rest specs} hne _ ih_r => by
      rcases ih_r with ⟨cs, htc, hall⟩
      exact ⟨cs, by simp [targetChildren?, htc, hne], hall⟩)
    t ht

/-- **Rule-expansion adequacy theorem (`:combine all`).**
    For any signature with distinct constructor heads, `TraverseAll` holds on `t`
    if and only if `t` is derivable from the finite explicit rule table `expandAllRules`. -/
theorem traverseAll_iff_derivableByRules {Srt Head : Type}
    [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} (hnd : (sig.ctors.map (·.head)).Nodup)
    (target : Srt) (ovEntries : List (Head × OverrideClause Head)) (t : Term Head) :
    TraverseAll sig target (ovTableOf ovEntries) t ↔
      DerivableByRules (expandAllRules sig target ovEntries) t := by
  constructor
  · exact traverseAll_to_rules hnd target ovEntries
  · intro hd
    induction hd with
    | idx k => exact .idx k
    | applyRule hr hh hmatch hguard _ ih =>
        unfold expandAllRules at hr
        rcases List.mem_append.mp hr with hst | hov
        · rcases List.mem_map.mp hst with ⟨spec, hspec, rfl⟩
          simp only [SortedSig.structuralCtors, List.mem_filter, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true'] at hspec
          rcases hspec with ⟨hmem, hsort, hnotov⟩
          simp only at hh hmatch
          subst hh
          have hno : ovTableOf ovEntries spec.head = [] :=
            (ovTableOf_eq_nil_iff ovEntries spec.head).mpr hnotov
          have hlook : sig.lookupCtor spec.head = some spec :=
            (SortedSig.lookupCtor_eq_some_iff hnd).mpr ⟨hmem, rfl⟩
          exact .structural hno hlook hsort
            ((traverseAllFields_iff_targetChildren? spec.fields _).mpr ⟨_, hmatch, ih⟩)
        · rcases List.mem_map.mp hov with ⟨⟨ph, cl⟩, hpair, rfl⟩
          simp only at hh hmatch hguard
          subst hh
          cases hmatch
          exact .override ((mem_ovTableOf_iff ovEntries ph cl).mpr hpair) hguard ih

/-- Exact count of generated rules: structural non-overridden constructors of `target`
    plus explicit override clauses. -/
theorem expandAllRules_length {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt)
    (ovEntries : List (Head × OverrideClause Head)) :
    (expandAllRules sig target ovEntries).length =
      (sig.structuralCtors target (fun h => ovEntries.any (fun p => decide (p.1 = h)))).length +
        ovEntries.length := by
  simp [expandAllRules]

/-! ## 5. Shift & binder-opening invariance (`:combine all`) -/

/-- Override clauses commute with `Term.lift`. -/
structure ShiftInvariant {Head : Type} (ov : OverrideTable Head) : Prop where
  guard_iff : ∀ h cl, cl ∈ ov h → ∀ c a fs,
    cl.guard (Term.Fields.lift c a fs) ↔ cl.guard fs
  subgoals_eq : ∀ h cl, cl ∈ ov h → ∀ c a fs,
    cl.subgoals (Term.Fields.lift c a fs) = (cl.subgoals fs).map (Term.lift c a)

/-- Override clauses are invariant under opening a binder with a fresh leaf `repl`
    that itself satisfies `TraverseAll` (such as a fresh variable `(fv x)`). -/
structure FreshOpenInvariant {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt) (ov : OverrideTable Head)
    (repl : Term Head) : Prop where
  shiftInv : ShiftInvariant ov
  repl_ok : TraverseAll sig target ov repl
  guard_iff : ∀ h cl, cl ∈ ov h → ∀ d fs,
    cl.guard (Term.Fields.instantiateAt d repl fs) ↔ cl.guard fs
  subgoals_eq : ∀ h cl, cl ∈ ov h → ∀ d fs,
    cl.subgoals (Term.Fields.instantiateAt d repl fs) =
      (cl.subgoals fs).map (Term.instantiateAt d repl)

mutual

/-- `TraverseAll` is preserved under lifting whenever overrides are shift-invariant. -/
theorem traverseAll_lift {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head}
    (hsi : ShiftInvariant ov) {t : Term Head} (ht : TraverseAll sig target ov t)
    (cutoff amount : Nat) :
    TraverseAll sig target ov (Term.lift cutoff amount t) :=
  match ht with
  | .idx k => by
      by_cases hk : k < cutoff <;> simp [Term.lift, hk] <;> exact .idx _
  | .override (h := h) (fs := fs) (cl := cl) hcl hg hsub => by
      simp only [Term.lift]
      refine .override hcl ((hsi.guard_iff h cl hcl cutoff amount fs).mpr hg) ?_
      rw [hsi.subgoals_eq h cl hcl cutoff amount fs]
      intro u hu
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      exact traverseAll_lift hsi (hsub v hv) cutoff amount
  | .structural hno hlook hsort hfields =>
      .structural hno hlook hsort (traverseAllFields_lift hsi hfields cutoff amount)

theorem traverseAllFields_lift {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head}
    (hsi : ShiftInvariant ov) {specs : List (FieldSpec Srt)} {fs : Fields Head}
    (hf : TraverseAllFields sig target ov specs fs) (cutoff amount : Nat) :
    TraverseAllFields sig target ov specs (Term.Fields.lift cutoff amount fs) :=
  match hf with
  | .nil => .nil
  | .consTarget (d := d) hchild hrest =>
      .consTarget (traverseAll_lift hsi hchild (cutoff + d) amount)
        (traverseAllFields_lift hsi hrest cutoff amount)
  | .consOther hne hrest =>
      .consOther hne (traverseAllFields_lift hsi hrest cutoff amount)

end

mutual

/-- Opening a bound variable at `depth` with a fresh leaf preserves `TraverseAll`. -/
theorem traverseAll_instantiateAt_of {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head} {repl : Term Head}
    (hinv : FreshOpenInvariant sig target ov repl) {t : Term Head}
    (ht : TraverseAll sig target ov t) (depth : Nat) :
    TraverseAll sig target ov (Term.instantiateAt depth repl t) :=
  match ht with
  | .idx k => by
      simp only [Term.instantiateAt]
      split
      · exact .idx k
      · split
        · exact traverseAll_lift hinv.shiftInv hinv.repl_ok 0 depth
        · exact .idx (k - 1)
  | .override (h := h) (fs := fs) (cl := cl) hcl hg hsub => by
      simp only [Term.instantiateAt]
      refine .override hcl ((hinv.guard_iff h cl hcl depth fs).mpr hg) ?_
      rw [hinv.subgoals_eq h cl hcl depth fs]
      intro u hu
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      exact traverseAll_instantiateAt_of hinv (hsub v hv) depth
  | .structural hno hlook hsort hfields =>
      .structural hno hlook hsort (traverseAllFields_instantiateAt_of hinv hfields depth)

theorem traverseAllFields_instantiateAt_of {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head} {repl : Term Head}
    (hinv : FreshOpenInvariant sig target ov repl) {specs : List (FieldSpec Srt)} {fs : Fields Head}
    (hf : TraverseAllFields sig target ov specs fs) (depth : Nat) :
    TraverseAllFields sig target ov specs (Term.Fields.instantiateAt depth repl fs) :=
  match hf with
  | .nil => .nil
  | .consTarget (d := fd) hchild hrest =>
      .consTarget (traverseAll_instantiateAt_of hinv hchild (depth + fd))
        (traverseAllFields_instantiateAt_of hinv hrest depth)
  | .consOther hne hrest =>
      .consOther hne (traverseAllFields_instantiateAt_of hinv hrest depth)

end

private theorem traverseAll_of_instantiateAt_aux {Srt Head : Type}
    [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head} {repl : Term Head}
    (hinv : FreshOpenInvariant sig target ov repl)
    {u : Term Head} (hu : TraverseAll sig target ov u)
    (depth : Nat) (t : Term Head) (heq : Term.instantiateAt depth repl t = u) :
    TraverseAll sig target ov t := by
  exact @TraverseAll.rec Srt Head _ _ sig target ov
    (fun u _ => ∀ d t, Term.instantiateAt d repl t = u → TraverseAll sig target ov t)
    (fun specs ufs _ =>
      ∀ d tfs, Term.Fields.instantiateAt d repl tfs = ufs →
        TraverseAllFields sig target ov specs tfs)
    (fun _ _ t h => by
      cases t with
      | idx j => exact .idx j
      | node _ _ => simp [Term.instantiateAt] at h)
    (fun {h fs cl} hcl hg _ ih_sub d t h0 => by
      cases t with
      | idx j => exact .idx j
      | node th tfs =>
          simp only [Term.instantiateAt, Term.node.injEq] at h0
          rcases h0 with ⟨rfl, rfl⟩
          refine .override hcl ((hinv.guard_iff th cl hcl d tfs).mp hg) ?_
          intro v hv
          have hv' : Term.instantiateAt d repl v ∈
              cl.subgoals (Term.Fields.instantiateAt d repl tfs) := by
            rw [hinv.subgoals_eq th cl hcl d tfs]
            exact List.mem_map.mpr ⟨v, hv, rfl⟩
          exact ih_sub _ hv' d v rfl)
    (fun {h fs spec} hno hlook hsort _ ih_f d t h0 => by
      cases t with
      | idx j => exact .idx j
      | node th tfs =>
          simp only [Term.instantiateAt, Term.node.injEq] at h0
          rcases h0 with ⟨rfl, rfl⟩
          exact .structural hno hlook hsort (ih_f d tfs rfl))
    (fun _ tfs h0 => by
      cases tfs with
      | nil => exact .nil
      | cons _ _ _ => simp [Term.Fields.instantiateAt] at h0)
    (fun {fd child rest specs} _ _ ih_c ih_r d tfs h0 => by
      cases tfs with
      | nil => simp [Term.Fields.instantiateAt] at h0
      | cons td tc tr =>
          simp only [Term.Fields.instantiateAt, Fields.cons.injEq] at h0
          rcases h0 with ⟨rfl, rfl, rfl⟩
          exact .consTarget (ih_c (d + td) tc rfl) (ih_r d tr rfl))
    (fun {fd s child rest specs} hne _ ih_r d tfs h0 => by
      cases tfs with
      | nil => simp [Term.Fields.instantiateAt] at h0
      | cons td _ tr =>
          simp only [Term.Fields.instantiateAt, Fields.cons.injEq] at h0
          rcases h0 with ⟨rfl, rfl, rfl⟩
          exact .consOther hne (ih_r d tr rfl))
    u hu depth t heq

/-- **Binder-opening equivalence (`:combine all`).**
    Traversing an unopened body directly beneath a binder agrees with opening it
    at any fresh leaf `repl` (e.g. `(fv x)`). -/
theorem traverseAll_instantiateAt_iff {Srt Head : Type}
    [DecidableEq Srt] [DecidableEq Head]
    {sig : SortedSig Srt Head} {target : Srt} {ov : OverrideTable Head} {repl : Term Head}
    (hinv : FreshOpenInvariant sig target ov repl) (depth : Nat) (t : Term Head) :
    TraverseAll sig target ov (Term.instantiateAt depth repl t) ↔
      TraverseAll sig target ov t :=
  ⟨fun h => traverseAll_of_instantiateAt_aux hinv h depth t rfl,
   fun h => traverseAll_instantiateAt_of hinv h depth⟩

/-! ## 6. Computable fuel-bounded universal checker and soundness -/

/-- Executable override clause for fuel-bounded checking. -/
structure ExecOverrideClause (Head : Type) where
  guard : Fields Head → Bool
  subgoals : Fields Head → List (Term Head)

/-- Lift an executable override clause to its declarative `OverrideClause`. -/
def ExecOverrideClause.toProp {Head : Type} (c : ExecOverrideClause Head) : OverrideClause Head where
  guard fs := c.guard fs = true
  subgoals := c.subgoals

/-- Fuel-bounded computable checker for `(traverse ... :combine all)`,
    structurally recursive on `fuel` for fast kernel reduction. -/
def traverseAllFuel {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt)
    (ov : Head → List (ExecOverrideClause Head)) : Nat → Term Head → Bool
  | 0, _ => false
  | _ + 1, .idx _ => true
  | fuel + 1, .node h fs =>
      match ov h with
      | [] =>
          match sig.lookupCtor h with
          | some spec =>
              decide (spec.resultSort = target) &&
                match targetChildren? target spec.fields fs with
                | some cs => cs.all (traverseAllFuel sig target ov fuel)
                | none => false
          | none => false
      | cls =>
          cls.any (fun cl => cl.guard fs && (cl.subgoals fs).all (traverseAllFuel sig target ov fuel))

/-- **Soundness of the computable `:combine all` checker.** -/
theorem traverseAllFuel_sound {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]
    (sig : SortedSig Srt Head) (target : Srt)
    (ov : Head → List (ExecOverrideClause Head)) (fuel : Nat) :
    ∀ (t : Term Head), traverseAllFuel sig target ov fuel t = true →
      TraverseAll sig target (fun hd => (ov hd).map ExecOverrideClause.toProp) t := by
  induction fuel with
  | zero => intro _ h; simp [traverseAllFuel] at h
  | succ f ih =>
      intro t h
      cases t with
      | idx k => exact .idx k
      | node hd fs =>
          simp only [traverseAllFuel] at h
          cases hov : ov hd with
          | nil =>
              simp only [hov] at h
              cases hl : sig.lookupCtor hd with
              | none => simp [hl] at h
              | some spec =>
                  simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨hsort, htc_ok⟩
                  cases htc : targetChildren? target spec.fields fs with
                  | none => simp [htc] at htc_ok
                  | some cs =>
                      simp only [htc, List.all_eq_true] at htc_ok
                      have hno : (ov hd).map ExecOverrideClause.toProp = [] := by simp [hov]
                      exact .structural hno hl hsort
                        ((traverseAllFields_iff_targetChildren? spec.fields fs).mpr
                          ⟨cs, htc, fun u hu => ih u (htc_ok u hu)⟩)
          | cons c cs =>
              simp only [hov, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h
              rcases h with ⟨cl, hcl_mem, hg, hsub⟩
              have hmem_prop : cl.toProp ∈ (ov hd).map ExecOverrideClause.toProp := by
                rw [hov]; exact List.mem_map.mpr ⟨cl, hcl_mem, rfl⟩
              exact .override hmem_prop hg (fun u hu => ih u (hsub u hu))

/-! ## 7. Collector signature-derived traversal (`:combine emit`) -/

section Collect

variable {Srt Head β : Type} [DecidableEq Srt] [DecidableEq Head]

mutual

/-- Computable binder-aware sort-directed collector `(traverse ... :over target :combine emit)`. -/
def traverseCollect (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β)) : Term Head → List β
  | .idx _ => []
  | .node h fs =>
      match emit h fs with
      | some xs => xs
      | none =>
          match sig.lookupCtor h with
          | some spec =>
              if spec.resultSort = target then
                traverseCollectFields sig target emit spec.fields fs
              else []
          | none => []

def traverseCollectFields (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β)) :
    List (FieldSpec Srt) → Fields Head → List β
  | [], .nil => []
  | sp :: sps, .cons d child rest =>
      if d = sp.depth then
        (if sp.sort = target then traverseCollect sig target emit child else []) ++
          traverseCollectFields sig target emit sps rest
      else []
  | _, _ => []

end

/-- Forward-chaining collection rules corresponding to `traverseCollect` (e.g. `pf-collect`). -/
inductive CollectDerivable (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β)) : Term Head → β → Prop where
  | emitOverride {h fs xs x} (he : emit h fs = some xs) (hx : x ∈ xs) :
      CollectDerivable sig target emit (.node h fs) x
  | descend {h fs spec cs child x}
      (hno : emit h fs = none) (hlook : sig.lookupCtor h = some spec)
      (hsort : spec.resultSort = target)
      (htc : targetChildren? target spec.fields fs = some cs)
      (hchild : child ∈ cs)
      (hrec : CollectDerivable sig target emit child x) :
      CollectDerivable sig target emit (.node h fs) x

theorem mem_traverseCollectFields_iff (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β))
    (specs : List (FieldSpec Srt)) (fs : Fields Head) (x : β)
    (cs : List (Term Head)) (htc : targetChildren? target specs fs = some cs) :
    x ∈ traverseCollectFields sig target emit specs fs ↔
      ∃ child ∈ cs, x ∈ traverseCollect sig target emit child := by
  induction specs generalizing fs cs with
  | nil =>
      cases fs with
      | nil =>
          simp only [targetChildren?, Option.some.injEq] at htc
          subst htc; simp [traverseCollectFields]
      | cons _ _ _ => simp [targetChildren?] at htc
  | cons sp sps ih =>
      cases fs with
      | nil => simp [targetChildren?] at htc
      | cons d child rest =>
          simp only [targetChildren?] at htc
          split at htc
          · next hd =>
              cases hrest : targetChildren? target sps rest with
              | none => simp [hrest] at htc
              | some rs =>
                  simp only [hrest, Option.map_some, Option.some.injEq] at htc
                  simp only [traverseCollectFields, hd, ↓reduceIte, List.mem_append]
                  by_cases hs : sp.sort = target
                  · simp only [hs, ↓reduceIte] at htc ⊢
                    subst htc
                    rw [ih rest rs hrest]
                    constructor
                    · rintro (hc | ⟨c, hcm, hcx⟩)
                      · exact ⟨child, List.mem_cons_self, hc⟩
                      · exact ⟨c, List.mem_cons_of_mem _ hcm, hcx⟩
                    · rintro ⟨c, hcm, hcx⟩
                      rcases List.mem_cons.mp hcm with rfl | hcm'
                      · exact Or.inl hcx
                      · exact Or.inr ⟨c, hcm', hcx⟩
                  · simp only [hs, ↓reduceIte, List.not_mem_nil, false_or] at htc ⊢
                    subst htc
                    exact ih rest rs hrest
          · simp at htc

private theorem mem_traverseCollect_to_derivable (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β)) (x : β) :
    ∀ (u : Term Head), conformsSorted sig target u = true →
      x ∈ traverseCollect sig target emit u → CollectDerivable sig target emit u x
  | .idx _, _, h => by simp [traverseCollect] at h
  | .node hd fs, hconf, h => by
      simp only [traverseCollect] at h
      cases he : emit hd fs with
      | some xs =>
          simp only [he] at h; exact .emitOverride he h
      | none =>
          simp only [he] at h
          simp only [conformsSorted] at hconf
          cases hl : sig.lookupCtor hd with
          | none => simp [hl] at h
          | some spec =>
              simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hconf
              rcases hconf with ⟨hsort, hfconf⟩
              simp only [hl, hsort, ↓reduceIte] at h
              rcases targetChildren?_of_fieldsConformSorted sig target spec.fields fs hfconf with ⟨cs, htc⟩
              rcases (mem_traverseCollectFields_iff sig target emit spec.fields fs x cs htc).mp h with
                ⟨ch, hcm, hcx⟩
              have _hlt : sizeOf ch < sizeOf fs := targetChildren?_sizeOf htc hcm
              exact .descend he hl hsort htc hcm
                (mem_traverseCollect_to_derivable sig target emit x ch
                  (targetChildren?_conforms hfconf htc hcm) hcx)
termination_by u => sizeOf u
decreasing_by simp; omega

/-- **Collector adequacy theorem (`:combine emit`).**
    On any term conforming to `sig`, `x ∈ traverseCollect sig target emit t` if and only if
    `CollectDerivable sig target emit t x`. -/
theorem mem_traverseCollect_iff_derivable (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β))
    (t : Term Head) (ht : conformsSorted sig target t = true) (x : β) :
    x ∈ traverseCollect sig target emit t ↔ CollectDerivable sig target emit t x := by
  constructor
  · exact mem_traverseCollect_to_derivable sig target emit x t ht
  · intro hd
    clear ht
    induction hd with
    | emitOverride he hx => simp [traverseCollect, he, hx]
    | descend hno hlook hsort htc hchild _ ih =>
        simp only [traverseCollect, hno, hlook, hsort, ↓reduceIte]
        exact (mem_traverseCollectFields_iff sig target emit _ _ _ _ htc).mpr ⟨_, hchild, ih⟩

mutual

/-- Shift invariance of `traverseCollect`. -/
theorem traverseCollect_lift (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β))
    (hlift : ∀ h c a fs, emit h (Term.Fields.lift c a fs) = emit h fs)
    (cutoff amount : Nat) (t : Term Head) :
    traverseCollect sig target emit (Term.lift cutoff amount t) =
      traverseCollect sig target emit t := by
  cases t with
  | idx k => by_cases hk : k < cutoff <;> simp [Term.lift, traverseCollect, hk]
  | node hd fs =>
      simp only [Term.lift, traverseCollect, hlift]
      cases he : emit hd fs with
      | some _ => rfl
      | none =>
          simp only
          cases hl : sig.lookupCtor hd with
          | none => rfl
          | some spec =>
              simp only
              by_cases hs : spec.resultSort = target
              · simp only [hs, ↓reduceIte]
                exact traverseCollectFields_lift sig target emit hlift spec.fields cutoff amount fs
              · simp [hs]

theorem traverseCollectFields_lift (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β))
    (hlift : ∀ h c a fs, emit h (Term.Fields.lift c a fs) = emit h fs)
    (specs : List (FieldSpec Srt)) (cutoff amount : Nat) (fs : Fields Head) :
    traverseCollectFields sig target emit specs (Term.Fields.lift cutoff amount fs) =
      traverseCollectFields sig target emit specs fs := by
  cases specs with
  | nil => cases fs <;> rfl
  | cons sp sps =>
      cases fs with
      | nil => rfl
      | cons d child rest =>
          simp only [Term.Fields.lift, traverseCollectFields]
          split
          · rw [traverseCollect_lift sig target emit hlift,
                traverseCollectFields_lift sig target emit hlift]
          · rfl

end

mutual

/-- **Binder-opening invariance (`:combine emit`).**
    Opening a binder with a silent leaf `repl` (`traverseCollect ... repl = []`,
    e.g. `(fv dep)`) leaves the collected output identical (including order). -/
theorem traverseCollect_instantiateAt (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β))
    (repl : Term Head)
    (hlift : ∀ h c a fs, emit h (Term.Fields.lift c a fs) = emit h fs)
    (hinst : ∀ h d fs, emit h (Term.Fields.instantiateAt d repl fs) = emit h fs)
    (hrepl : traverseCollect sig target emit repl = [])
    (depth : Nat) (t : Term Head) :
    traverseCollect sig target emit (Term.instantiateAt depth repl t) =
      traverseCollect sig target emit t := by
  cases t with
  | idx k =>
      simp only [Term.instantiateAt]
      split
      · rfl
      · split
        · rw [traverseCollect_lift sig target emit hlift, hrepl]; rfl
        · rfl
  | node hd fs =>
      simp only [Term.instantiateAt, traverseCollect, hinst]
      cases he : emit hd fs with
      | some _ => rfl
      | none =>
          simp only
          cases hl : sig.lookupCtor hd with
          | none => rfl
          | some spec =>
              simp only
              by_cases hs : spec.resultSort = target
              · simp only [hs, ↓reduceIte]
                exact traverseCollectFields_instantiateAt sig target emit repl hlift hinst hrepl
                  spec.fields depth fs
              · simp [hs]

theorem traverseCollectFields_instantiateAt (sig : SortedSig Srt Head) (target : Srt)
    (emit : Head → Fields Head → Option (List β))
    (repl : Term Head)
    (hlift : ∀ h c a fs, emit h (Term.Fields.lift c a fs) = emit h fs)
    (hinst : ∀ h d fs, emit h (Term.Fields.instantiateAt d repl fs) = emit h fs)
    (hrepl : traverseCollect sig target emit repl = [])
    (specs : List (FieldSpec Srt)) (depth : Nat) (fs : Fields Head) :
    traverseCollectFields sig target emit specs (Term.Fields.instantiateAt depth repl fs) =
      traverseCollectFields sig target emit specs fs := by
  cases specs with
  | nil => cases fs <;> rfl
  | cons sp sps =>
      cases fs with
      | nil => rfl
      | cons d child rest =>
          simp only [Term.Fields.instantiateAt, traverseCollectFields]
          split
          · rw [traverseCollect_instantiateAt sig target emit repl hlift hinst hrepl,
                traverseCollectFields_instantiateAt sig target emit repl hlift hinst hrepl]
          · rfl

end

/-- **Duality (`:combine emit` vs `:combine all`).**
    For a head-disjoint emission table `emitH`, emitting no elements on a well-sorted term
    is equivalent to satisfying `TraverseAll` with guard `f fs = []` and no extra subgoals. -/
theorem traverseCollect_empty_iff_traverseAll (sig : SortedSig Srt Head) (target : Srt)
    (emitH : Head → Option (Fields Head → List β)) :
    ∀ (t : Term Head), conformsSorted sig target t = true →
      (traverseCollect sig target (fun h fs => (emitH h).map (· fs)) t = [] ↔
        TraverseAll sig target
          (fun h => match emitH h with
            | some f => [⟨fun fs => f fs = [], fun _ => []⟩]
            | none => [])
          t)
  | .idx k, _ => ⟨fun _ => .idx k, fun _ => rfl⟩
  | .node hd fs, hu => by
      simp only [traverseCollect]
      cases heh : emitH hd with
      | some f =>
          simp only [Option.map_some]
          constructor
          · intro hf
            exact .override (cl := ⟨fun g => f g = [], fun _ => []⟩)
              (by simp [heh]) hf (by simp)
          · intro hta
            cases hta with
            | override hcl hg _ =>
                simp only [heh, List.mem_singleton] at hcl
                subst hcl; exact hg
            | structural hno _ _ _ => simp [heh] at hno
      | none =>
          simp only [Option.map_none]
          simp only [conformsSorted] at hu
          cases hl : sig.lookupCtor hd with
          | none => simp [hl] at hu
          | some spec =>
              simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hu
              rcases hu with ⟨hsort, hfconf⟩
              simp only [hsort, ↓reduceIte]
              have hno : (match emitH hd with
                | some f => [⟨fun fs => f fs = [], fun _ => []⟩]
                | none => ([] : List (OverrideClause Head))) = [] := by simp [heh]
              rcases targetChildren?_of_fieldsConformSorted sig target spec.fields fs hfconf with
                ⟨cs, htc⟩
              constructor
              · intro hempty
                refine .structural hno hl hsort
                  ((traverseAllFields_iff_targetChildren? spec.fields fs).mpr ⟨cs, htc, ?_⟩)
                intro ch hcm
                have _hlt : sizeOf ch < sizeOf fs := targetChildren?_sizeOf htc hcm
                have hch_empty :
                    traverseCollect sig target (fun h fs => (emitH h).map (· fs)) ch = [] := by
                  apply List.eq_nil_iff_forall_not_mem.mpr
                  intro x hx
                  have := (mem_traverseCollectFields_iff sig target
                    (fun h fs => (emitH h).map (· fs)) spec.fields fs x cs htc).mpr ⟨ch, hcm, hx⟩
                  rw [hempty] at this; simp at this
                exact (traverseCollect_empty_iff_traverseAll sig target emitH ch
                  (targetChildren?_conforms hfconf htc hcm)).mp hch_empty
              · intro hta
                cases hta with
                | override hcl _ _ => simp [heh] at hcl
                | structural _ hl' _ hfields =>
                    rw [hl] at hl'; cases hl'
                    rcases (traverseAllFields_iff_targetChildren? spec.fields fs).mp hfields with
                      ⟨cs', htc', hall⟩
                    rw [htc] at htc'; cases htc'
                    apply List.eq_nil_iff_forall_not_mem.mpr
                    intro x hx
                    rcases (mem_traverseCollectFields_iff sig target
                      (fun h fs => (emitH h).map (· fs)) spec.fields fs x cs htc).mp hx with
                      ⟨ch, hcm, hchx⟩
                    have _hlt : sizeOf ch < sizeOf fs := targetChildren?_sizeOf htc hcm
                    have heq := (traverseCollect_empty_iff_traverseAll sig target emitH ch
                      (targetChildren?_conforms hfconf htc hcm)).mpr (hall ch hcm)
                    rw [heq] at hchx; simp at hchx
termination_by t => sizeOf t
decreasing_by all_goals (simp; omega)

end Collect

/-! ## 8. Concrete Megalodon signature instantiation (positive & negative controls) -/

namespace MegalodonControls

/-- Sorts of the declarative Megalodon kernel signature. -/
inductive MgSort where
  | tp | tm | pf | idx | name
  deriving DecidableEq, Repr

/-- Heads of the declarative Megalodon kernel signature (plus `Fv` and undeclared `Gpa`). -/
inductive MgHead where
  | Prop | Base | Arr | Forall
  | Prim | Named | App | Lam | Imp | All | TypeApp | TypeLam | TypeAll | Fv
  | Hyp | Known | TermApp | ProofApp | ProofLam | TermLam | PfTypeApp | PfTypeLam
  | Gpa
  | IdxLit (n : Nat)
  | NameLit (s : String)
  deriving DecidableEq, Repr

/-- Exact constructor table mirroring `megalodon_paper.tcalc` (`Tp`, `Tm`, `Pf`). -/
def megalodonSig : SortedSig MgSort MgHead :=
  { ctors := [
      ⟨.Prop,      .tp, []⟩,
      ⟨.Base,      .tp, [⟨0, .idx⟩]⟩,
      ⟨.Arr,       .tp, [⟨0, .tp⟩, ⟨0, .tp⟩]⟩,
      ⟨.Forall,    .tp, [⟨1, .tp⟩]⟩,
      ⟨.Fv,        .tm, [⟨0, .name⟩]⟩,
      ⟨.Prim,      .tm, [⟨0, .idx⟩]⟩,
      ⟨.Named,     .tm, [⟨0, .name⟩]⟩,
      ⟨.App,       .tm, [⟨0, .tm⟩, ⟨0, .tm⟩]⟩,
      ⟨.Lam,       .tm, [⟨0, .tp⟩, ⟨1, .tm⟩]⟩,
      ⟨.Imp,       .tm, [⟨0, .tm⟩, ⟨0, .tm⟩]⟩,
      ⟨.All,       .tm, [⟨0, .tm⟩, ⟨1, .tm⟩]⟩,
      ⟨.TypeApp,   .tm, [⟨0, .tm⟩, ⟨0, .tp⟩]⟩,
      ⟨.TypeLam,   .tm, [⟨1, .tm⟩]⟩,
      ⟨.TypeAll,   .tm, [⟨1, .tm⟩]⟩,
      ⟨.Hyp,       .pf, [⟨0, .name⟩]⟩,
      ⟨.Known,     .pf, [⟨0, .name⟩]⟩,
      ⟨.TermApp,   .pf, [⟨0, .pf⟩, ⟨0, .tm⟩]⟩,
      ⟨.ProofApp,  .pf, [⟨0, .pf⟩, ⟨0, .pf⟩]⟩,
      ⟨.ProofLam,  .pf, [⟨0, .tm⟩, ⟨1, .pf⟩]⟩,
      ⟨.TermLam,   .pf, [⟨0, .tp⟩, ⟨1, .pf⟩]⟩,
      ⟨.PfTypeApp, .pf, [⟨0, .pf⟩, ⟨0, .tp⟩]⟩,
      ⟨.PfTypeLam, .pf, [⟨1, .pf⟩]⟩
    ] }

def nameOf : Fields MgHead → Option String
  | .cons 0 (.node (.NameLit s) .nil) .nil => some s
  | _ => none

theorem nameOf_lift (c a : Nat) (fs : Fields MgHead) :
    nameOf (Term.Fields.lift c a fs) = nameOf fs := by
  cases fs with
  | nil => rfl
  | cons d ch rst =>
      cases d with
      | succ _ => simp [Term.Fields.lift, nameOf]
      | zero =>
          cases rst with
          | cons _ _ _ => simp [Term.Fields.lift, nameOf]
          | nil =>
              cases ch with
              | idx k =>
                  by_cases hk : k < c <;> simp [Term.Fields.lift, Term.lift, nameOf, hk]
              | node h f0 =>
                  cases h <;> try (simp [Term.Fields.lift, Term.lift, nameOf])
                  cases f0 <;> simp [Term.Fields.lift]

theorem nameOf_instantiateAt (d : Nat) (repl : Term MgHead) (fs : Fields MgHead)
    (hrepl : ∀ s c, Term.lift 0 c repl ≠ .node (.NameLit s) .nil) :
    nameOf (Term.Fields.instantiateAt d repl fs) = nameOf fs := by
  cases fs with
  | nil => rfl
  | cons fd ch rst =>
      cases fd with
      | succ _ => simp [Term.Fields.instantiateAt, nameOf]
      | zero =>
          cases rst with
          | cons _ _ _ => simp [Term.Fields.instantiateAt, nameOf]
          | nil =>
              cases ch with
              | idx k =>
                  simp only [Term.Fields.instantiateAt, Term.instantiateAt, Nat.add_zero]
                  by_cases h1 : k < d
                  · simp [h1, nameOf]
                  · by_cases h2 : k = d
                    · subst h2
                      simp only [Nat.lt_irrefl, ↓reduceIte]
                      cases heq : Term.lift 0 k repl with
                      | idx _ => rfl
                      | node h0 f0 =>
                          cases h0 <;> try rfl
                          cases f0 with
                          | nil => exact absurd heq (hrepl _ _)
                          | cons _ _ _ => rfl
                    · simp [h1, h2, nameOf]
              | node h f0 =>
                  cases h <;> try (simp [Term.Fields.instantiateAt, Term.instantiateAt, nameOf])
                  cases f0 <;> simp [Term.Fields.instantiateAt]

/-- Exact rule-count witness for `no-reach`: 9 structural clauses derived automatically,
    leaving only the 2 `Named` override clauses (`nr/param`, `nr/def`) = 11 total rules. -/
theorem megalodon_noReach_structural_count :
    (megalodonSig.structuralCtors .tm (fun h => decide (h = .Named))).length = 9 := by
  decide

/-- Exact rule-count witness for `pf-collect`: 7 structural clauses (`Hyp` base + 6 recursive)
    derived automatically, leaving only the 1 `Known` override clause (`use/known`). -/
theorem megalodon_pfCollect_structural_count :
    (megalodonSig.structuralCtors .pf (fun h => decide (h = .Known))).length = 7 := by
  decide

/-- Executable override table for definition acyclicity `no-reach targetName`. -/
def noReachOv (defs : List (String × Option (Term MgHead))) (targetName : String) :
    MgHead → List (ExecOverrideClause MgHead)
  | .Named =>
      [ ⟨fun fs => match nameOf fs with
          | some m => decide (m ≠ targetName) &&
              match defs.find? (fun p => p.1 == m) with
              | some (_, none) => true
              | _ => false
          | none => false,
         fun _ => []⟩,
        ⟨fun fs => match nameOf fs with
          | some m => decide (m ≠ targetName) &&
              match defs.find? (fun p => p.1 == m) with
              | some (_, some _) => true
              | _ => false
          | none => false,
         fun fs => match nameOf fs with
          | some m =>
              match defs.find? (fun p => p.1 == m) with
              | some (_, some body) => [body]
              | _ => []
          | none => []⟩ ]
  | _ => []

/-- Emission override for `pf-collect`: records every `Known k` citation. -/
def pfCollectEmit : MgHead → Fields MgHead → Option (List String)
  | .Known, fs => (nameOf fs).map (fun k => [k])
  | _, _ => none

def mkName (s : String) : Term MgHead := .node (.NameLit s) .nil
def mkNamed (s : String) : Term MgHead := .node .Named (.cons 0 (mkName s) .nil)
def mkFv (s : String) : Term MgHead := .node .Fv (.cons 0 (mkName s) .nil)
def mkProp : Term MgHead := .node .Prop .nil
def mkApp (f u : Term MgHead) : Term MgHead := .node .App (.cons 0 f (.cons 0 u .nil))
def mkLam (a b : Term MgHead) : Term MgHead := .node .Lam (.cons 0 a (.cons 1 b .nil))
def mkKnown (s : String) : Term MgHead := .node .Known (.cons 0 (mkName s) .nil)
def mkProofApp (d e : Term MgHead) : Term MgHead := .node .ProofApp (.cons 0 d (.cons 0 e .nil))
def mkTermApp (d u : Term MgHead) : Term MgHead := .node .TermApp (.cons 0 d (.cons 0 u .nil))
def mkProofLam (p d : Term MgHead) : Term MgHead := .node .ProofLam (.cons 0 p (.cons 1 d .nil))
def mkTermLam (a d : Term MgHead) : Term MgHead := .node .TermLam (.cons 0 a (.cons 1 d .nil))
def mkPfTypeLam (d : Term MgHead) : Term MgHead := .node .PfTypeLam (.cons 1 d .nil)

def sampleDefs : List (String × Option (Term MgHead)) :=
  [ ("p", none),
    ("m_ok", some (mkLam mkProp (mkApp (mkNamed "p") (.idx 0)))),
    ("m_cyc", some (mkLam mkProp (mkApp (mkNamed "c") (.idx 0)))) ]

/-- Positive control: acyclic body `(Lam Prop (App (Named "m_ok") ^0))` passes `no-reach "c"`. -/
theorem control_noReach_acyclic :
    traverseAllFuel megalodonSig .tm (noReachOv sampleDefs "c") 8
      (mkLam mkProp (mkApp (mkNamed "m_ok") (.idx 0))) = true := by
  decide

/-- Positive control: declarative `TraverseAll` lifted from the sound fuel checker. -/
theorem control_noReach_acyclic_prop :
    TraverseAll megalodonSig .tm
      (fun hd => (noReachOv sampleDefs "c" hd).map ExecOverrideClause.toProp)
      (mkLam mkProp (mkApp (mkNamed "m_ok") (.idx 0))) :=
  traverseAllFuel_sound megalodonSig .tm (noReachOv sampleDefs "c") 8 _ control_noReach_acyclic

/-- Negative control: direct self-cycle `Named "c"` fails `no-reach "c"`. -/
theorem control_noReach_direct_cycle_refused :
    traverseAllFuel megalodonSig .tm (noReachOv sampleDefs "c") 8 (mkNamed "c") = false := by
  decide

/-- Negative control: indirect cycle through `m_cyc := λx. c x` fails `no-reach "c"`. -/
theorem control_noReach_indirect_cycle_refused :
    traverseAllFuel megalodonSig .tm (noReachOv sampleDefs "c") 8
      (mkLam mkProp (mkApp (mkNamed "m_cyc") (.idx 0))) = false := by
  decide

/-- Negative control: undeclared `Gpa` is strictly refused. -/
theorem control_noReach_gpa_refused :
    ¬ TraverseAll megalodonSig .tm
        (fun hd => (noReachOv sampleDefs "c" hd).map ExecOverrideClause.toProp)
        (.node .Gpa .nil) :=
  not_traverseAll_of_undeclared (by rfl) (by decide)

/-- Negative control: wrong sort (`Prop : Tp` where `Tm` expected) is strictly refused. -/
theorem control_noReach_wrong_sort_refused :
    ¬ TraverseAll megalodonSig .tm
        (fun hd => (noReachOv sampleDefs "c" hd).map ExecOverrideClause.toProp)
        mkProp :=
  not_traverseAll_of_wrong_sort (spec := ⟨.Prop, .tp, []⟩) (by rfl) (by decide) (by decide)

/-- Negative control: wrong binder depth on `Lam` (`0` instead of `1`) is strictly refused. -/
theorem control_noReach_wrong_depth_refused :
    traverseAllFuel megalodonSig .tm (noReachOv sampleDefs "c") 8
      (.node .Lam (.cons 0 mkProp (.cons 0 (.idx 0) .nil))) = false := by
  decide

/-- Positive control: `pf-collect` descends through `PfTypeLam`, `TermLam`, `ProofLam`,
    `ProofApp`, and `TermApp`, skips `Tm` and `Tp` slots, and emits `["ax1", "ax2"]`. -/
theorem control_pfCollect_nested :
    traverseCollect megalodonSig .pf pfCollectEmit
      (mkPfTypeLam (mkTermLam mkProp
        (mkProofLam (mkNamed "ignored_tm")
          (mkProofApp (mkTermApp (mkKnown "ax1") (mkNamed "ignored_arg")) (mkKnown "ax2"))))) =
      ["ax1", "ax2"] := by
  decide

/-- Positive control: `pf-collect` is invariant under opening a binder with `(fv "dep")`. -/
theorem control_pfCollect_open_invariant (body : Term MgHead) :
    traverseCollect megalodonSig .pf pfCollectEmit
      (Term.instantiateAt 0 (mkFv "dep") body) =
      traverseCollect megalodonSig .pf pfCollectEmit body := by
  apply traverseCollect_instantiateAt
  · intro h c a fs
    cases h <;> try rfl
    simp [pfCollectEmit, nameOf_lift]
  · intro h d fs
    cases h <;> try rfl
    simp only [pfCollectEmit]
    rw [nameOf_instantiateAt d (mkFv "dep") fs (fun _ _ => by simp [mkFv, mkName, Term.lift])]
  · decide

end MegalodonControls

end Mettapedia.GSLT.LanguageDef.SignatureTraversal
