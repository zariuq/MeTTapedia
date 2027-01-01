module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Criteria
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Derivation

/-!
# First-order presentations: their signature has closed terms

`termSignature` is the signature a first-order presentation gives itself: the sorts with closed terms, found in rounds
(`found`: a round adds the categories of the constructors whose parameters stand at sorts already found), and the
constructors over them.

* **Every sort of the term signature has a closed term** (`termSignature_inhabited`), so `inhabited` holds for every
  presentation derived over it.
* Positive: prefix CCS (`ccsPrefix_termSort`). Negative: a sort whose one constructor needs a term of the sort
  itself is no sort of the term signature (`ccsStream_not_termSort`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily

/-! ## Every sort of the term signature has a closed term -/

section TermSignature

variable (L : LanguageDef.Source) (shape : Shape)

/-- A parameter at sorts of a list stands at sorts of any longer list. -/
theorem paramIn_mono {known known' : List String} (sub : ∀ t ∈ known, t ∈ known') (p : TermParam)
    (inside : paramIn known p = true) : paramIn known' p = true := by
  unfold paramIn at inside ⊢
  cases h : paramSort p with
  | none =>
      rw [h] at inside
      cases inside
  | some s =>
      cases s with
      | none => rfl
      | some t =>
          rw [h] at inside
          exact List.contains_iff_mem.mpr (sub t (List.contains_iff_mem.mp inside))

/-- A round keeps the sorts found. -/
theorem found_mono_succ (k : ℕ) : ∀ t ∈ found L k, t ∈ found L (k + 1) := fun _ inside => by
  rw [found_succ, productiveStep]
  exact List.mem_append_left _ inside

/-- **Later rounds keep the sorts found.** -/
theorem found_mono {k m : ℕ} (le : k ≤ m) : ∀ t ∈ found L k, t ∈ found L m := by
  induction le with
  | refl => exact fun _ inside => inside
  | step _ ih => exact fun t inside => found_mono_succ L _ t (ih t inside)

/-- The empty member list. -/
def termNil : ClosedTerm (termSignature L shape) ⟨none, rfl⟩ :=
  .op (.inl (show (termSignature L shape).Op ⟨none, rfl⟩ from false)) .nil

/-- A parameter at sorts found in `k` rounds has a closed term at its sort, when those sorts have closed terms. -/
theorem closed_termSortOf {k : ℕ}
    (ih : ∀ t ∈ found L k, ∀ h : IsTermSort L (some t) = true,
      Nonempty (ClosedTerm (termSignature L shape) ⟨some t, h⟩))
    (p : TermParam) (inside : paramIn (found L k) p = true) :
    Nonempty (ClosedTerm (termSignature L shape) (termSortOf L p)) := by
  unfold termSortOf
  unfold paramIn at inside
  split
  · rename_i t sorted
    rw [sorted] at inside
    split
    · exact ih t (List.contains_iff_mem.mp inside) _
    · exact ⟨termNil L shape⟩
  · exact ⟨termNil L shape⟩

/-- Arguments for parameters at sorts found in `k` rounds, when those sorts have closed terms. -/
theorem closed_args {k : ℕ}
    (ih : ∀ t ∈ found L k, ∀ h : IsTermSort L (some t) = true,
      Nonempty (ClosedTerm (termSignature L shape) ⟨some t, h⟩)) :
    ∀ ps : List TermParam, (∀ p ∈ ps, paramIn (found L k) p = true) →
      Nonempty (Args (signature (termSignature L shape) (noUnknowns _)) (ps.map fun p => ([], termSortOf L p)) [])
  | [], _ => ⟨.nil⟩
  | p :: ps, inside =>
      (closed_termSortOf L shape ih p (inside p List.mem_cons_self)).elim fun head =>
        (closed_args ih ps (fun q member => inside q (List.mem_cons_of_mem _ member))).elim fun tail =>
          ⟨Args.cons head tail⟩

/-- **Every sort found in a round has a closed term.** -/
theorem closed_of_found : ∀ k, k ≤ rounds L + 1 → ∀ t ∈ found L k, ∀ h : IsTermSort L (some t) = true,
    Nonempty (ClosedTerm (termSignature L shape) ⟨some t, h⟩)
  | 0, _, t, inside, _ => absurd inside (List.not_mem_nil (a := t))
  | k + 1, le, t, inside, h => by
      rw [found_succ, productiveStep] at inside
      rcases List.mem_append.mp inside with old | new
      · exact closed_of_found k (by omega) t old h
      · obtain ⟨g, -, made⟩ := List.mem_filterMap.mp new
        cases lookup : ctor? L g.label with
        | none =>
            rw [lookup] at made
            cases made
        | some g' =>
            rw [lookup, Option.bind_some] at made
            by_cases params : g'.params.all (paramIn (found L k)) = true
            · simp only [params, ↓reduceIte, Option.some.injEq] at made
              subst made
              have later : g'.params.all (paramIn (found L (rounds L))) = true :=
                List.all_eq_true.mpr fun p member =>
                  paramIn_mono (found_mono L (by omega)) p (List.all_eq_true.mp params p member)
              have former : IsTermFormer L g'.category g.label = true := by
                unfold IsTermFormer
                rw [lookup]
                simp only [Option.any_some, beq_self_eq_true, later, Bool.and_self]
              have arity : g'.params.map (fun p => ([], termSortOf L p)) =
                  (termSignature L shape).arity (s := ⟨some g'.category, h⟩) ⟨g.label, former⟩ := by
                show _ = (((ctor? L g.label).map (·.params)).getD []).map fun p => ([], termSortOf L p)
                rw [lookup]
                rfl
              obtain ⟨args⟩ := closed_args L shape (fun t inside h => closed_of_found k (by omega) t inside h)
                g'.params fun p member => List.all_eq_true.mp params p member
              exact ⟨.op (.inl (show (termSignature L shape).Op ⟨some g'.category, h⟩ from ⟨g.label, former⟩))
                (castArgsArity (T := signature (termSignature L shape) (noUnknowns _)) arity args)⟩
            · simp only [params, Bool.false_eq_true, ↓reduceIte] at made
              cases made

/-- **Every sort of the term signature has a closed term.** -/
theorem termSignature_inhabited : ∀ s : (termSignature L shape).Srt, Nonempty (ClosedTerm (termSignature L shape) s)
  | ⟨none, _⟩ => ⟨termNil L shape⟩
  | ⟨some t, h⟩ => closed_of_found L shape (rounds L + 1) le_rfl t (List.contains_iff_mem.mp h) h

end TermSignature

/-! ## Examples -/

/-- **Positive**: the sorts of prefix CCS are sorts of its term signature. -/
theorem ccsPrefix_termSort :
    IsTermSort ccsPrefix (some "Proc") = true ∧ IsTermSort ccsPrefix (some "Name") = true := by decide +kernel

/-- Prefix CCS with a sort of streams whose one constructor needs a stream. -/
def ccsStream : LanguageDef.Source :=
  { ccsPrefix with
    name := "CCSPrefixStream"
    types := ccsPrefix.types ++ [TypeDecl.plain "Stream"]
    terms := ccsPrefix.terms ++ [
      { label := "SCons", category := "Stream", params := [.simple "p" (.base "Proc"), .simple "s" (.base "Stream")],
        syntaxPattern := [.nonTerminal "p", .terminal "::", .nonTerminal "s"] }] }

/-- **Negative**: the sort of streams has no closed term, and it is no sort of the term signature. -/
theorem ccsStream_not_termSort :
    IsTermSort ccsStream (some "Stream") = false ∧ IsTermSort ccsStream (some "Proc") = true := by decide +kernel

#print axioms found_mono
#print axioms termSignature_inhabited
#print axioms ccsPrefix_termSort
#print axioms ccsStream_not_termSort

end Mettapedia.GSLT.Compilation.Hosting.Soup
