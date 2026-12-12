module

public import Mettapedia.GSLT.LanguageDef.SignatureTraversal

/-!
# Induction cases from a constructor signature

The motive is checked at each constructor of the selected sort. Its
hypotheses are the same motive at the direct fields of that sort. This
ordinary induction principle uses closed terms at the recursive fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.SignatureInduction

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.GSLT.LanguageDef.SignatureTraversal

variable {Srt Head : Type} [DecidableEq Srt] [DecidableEq Head]

def casesFor (sig : SortedSig Srt Head) (sort : Srt) : List (CtorSpec Srt Head) :=
  sig.ctors.filter fun ctor => decide (ctor.resultSort = sort)

omit [DecidableEq Head] in
theorem mem_casesFor {sig : SortedSig Srt Head} {sort : Srt} {ctor : CtorSpec Srt Head} :
    ctor ∈ casesFor sig sort ↔ ctor ∈ sig.ctors ∧ ctor.resultSort = sort := by
  simp [casesFor]

/-- Every generated case consumes the motive at exactly its recursive fields. -/
def CasesProve (sig : SortedSig Srt Head) (sort : Srt) (motive : Term Head → Prop) : Prop :=
  ∀ ctor ∈ casesFor sig sort, ∀ fields children,
    Term.Fields.supportedAt 0 fields = true →
    fieldsConformSorted sig ctor.fields fields = true →
    targetChildren? sort ctor.fields fields = some children →
    (∀ child ∈ children, motive child) →
    motive (.node ctor.head fields)

private theorem children_ordinary (sig : SortedSig Srt Head) (sort : Srt) :
    ∀ (spec : List (FieldSpec Srt)) (fields : Fields Head),
      (∀ field ∈ spec, field.depth = 0) →
      Term.Fields.supportedAt 0 fields = true →
      fieldsConformSorted sig spec fields = true →
      ∃ children, targetChildren? sort spec fields = some children ∧
        ∀ child ∈ children, child.supportedAt 0 = true ∧
          conformsSorted sig sort child = true ∧ sizeOf child < sizeOf fields := by
  intro spec
  induction spec with
  | nil =>
      intro fields _ _ sorted
      cases fields with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons depth child rest => simp [fieldsConformSorted] at sorted
  | cons field spec ih =>
      intro fields ordinary closed sorted
      cases fields with
      | nil => simp [fieldsConformSorted] at sorted
      | cons depth child rest =>
        simp only [fieldsConformSorted, Bool.and_eq_true, decide_eq_true_eq] at sorted
        have zero := sorted.1.1.trans (ordinary field (by simp))
        subst depth
        simp only [Term.Fields.supportedAt, Nat.zero_add, Bool.and_eq_true] at closed
        obtain ⟨tail, tailFound, tailFacts⟩ :=
          ih rest (fun f mem => ordinary f (List.mem_cons_of_mem _ mem)) closed.2 sorted.2
        by_cases wanted : field.sort = sort
        · refine ⟨child :: tail, by simp [targetChildren?, tailFound, wanted, ordinary field (by simp)], ?_⟩
          intro u mem
          rcases List.mem_cons.mp mem with rfl | inRest
          · exact ⟨closed.1, wanted ▸ sorted.1.2, by simp +arith⟩
          · obtain ⟨hc, hs, smaller⟩ := tailFacts u inRest
            exact ⟨hc, hs, by simp; omega⟩
        · refine ⟨tail, by simp [targetChildren?, tailFound, wanted, ordinary field (by simp)], ?_⟩
          intro u mem
          obtain ⟨hc, hs, smaller⟩ := tailFacts u mem
          exact ⟨hc, hs, by simp; omega⟩

/-- Closing the generated constructor cases proves the motive for every
closed term of the selected sort. Each recursive use is on a strict subterm. -/
theorem from_cases {sig : SortedSig Srt Head} {sort : Srt} {motive : Term Head → Prop}
    (unique : (sig.ctors.map (·.head)).Nodup)
    (ordinary : ∀ ctor ∈ casesFor sig sort, ∀ field ∈ ctor.fields, field.depth = 0)
    (cases : CasesProve sig sort motive) :
    ∀ t, t.supportedAt 0 = true → conformsSorted sig sort t = true → motive t := by
  intro term
  refine (measure (fun t : Term Head => sizeOf t)).wf.induction
    (C := fun t => t.supportedAt 0 = true → conformsSorted sig sort t = true → motive t) term ?_
  intro t ih closed sorted
  cases t with
  | idx k => simp [Term.supportedAt] at closed
  | node head fields =>
    simp only [conformsSorted] at sorted
    cases found : sig.lookupCtor head with
    | none => simp [found] at sorted
    | some ctor =>
      simp only [found, Bool.and_eq_true, decide_eq_true_eq] at sorted
      have ⟨listed, sameHead⟩ := (SortedSig.lookupCtor_eq_some_iff unique).mp found
      have selected := mem_casesFor.mpr ⟨listed, sorted.1⟩
      obtain ⟨children, members, smaller⟩ :=
        children_ordinary sig sort ctor.fields fields (ordinary ctor selected)
          (by simpa [Term.supportedAt] using closed) sorted.2
      rw [← sameHead]
      apply cases ctor selected fields children
        (by simpa [Term.supportedAt] using closed) sorted.2 members
      intro child mem
      obtain ⟨hc, hs, sz⟩ := smaller child mem
      exact ih child (by change sizeOf child < sizeOf (.node head fields : Term Head); simp; omega) hc hs

private def boolSig : SortedSig Unit Bool := ⟨[⟨true, (), []⟩, ⟨false, (), []⟩]⟩

example : (casesFor boolSig ()).map (·.head) = [true, false] := rfl

example : ¬ CasesProve boolSig () (fun t => ∃ fields, t = .node true fields) := by
  intro closed
  have wrong := closed ⟨false, (), []⟩ (by decide) .nil [] rfl rfl rfl (by simp)
  obtain ⟨fields, different⟩ := wrong
  cases different

#print axioms from_cases

end Mettapedia.GSLT.Compilation.Hosting.Premises.SignatureInduction
