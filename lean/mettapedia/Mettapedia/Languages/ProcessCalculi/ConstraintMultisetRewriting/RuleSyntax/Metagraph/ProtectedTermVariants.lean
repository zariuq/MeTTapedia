module

public import Mettapedia.Logic.LP.VariantMatching
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.StartPrivacy
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment

/-! # Exact first-order variants relative to caller-visible unknowns
The existing structural matcher checks constants, function symbols and
arities and collects the corresponding variables. One finite permutation
must explain the entire batch, including aliases across different terms. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProtectedTermVariants
open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open NameAlignment (Fixes perm)
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem pairs_iff (pairs : List (σ.vars × σ.vars)) (f : σ.vars → σ.vars) :
    (pairs.map Prod.fst).map f = pairs.map Prod.snd ↔ VariantMatching.Agrees pairs f := by
  rw [List.map_map,List.map_inj_left]
  constructor
  · intro all x y hm; exact all (x,y) hm
  · intro all p hm; exact all p.1 p.2 hm

def align (F : Finset σ.vars) (xs ys : List (Term σ)) : Option (NameAlignment.Word σ.vars) := do
  let pairs ← VariantMatching.collect xs ys
  NameAlignment.align F (pairs.map Prod.fst) (pairs.map Prod.snd)

theorem sound (F : Finset σ.vars) (xs ys : List (Term σ)) {ms : NameAlignment.Word σ.vars}
    (ok : align F xs ys = some ms) :
    xs.map (rename (perm ms)) = ys ∧ Fixes (perm ms) F := by
  obtain ⟨pairs,look,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨joined,fixed⟩ := NameAlignment.sound F _ _ hit
  exact ⟨VariantMatching.collect_sound xs ys pairs look _ ((pairs_iff ..).mp joined),fixed⟩

theorem exact_alignment (F : Finset σ.vars) (xs ys : List (Term σ)) :
    (align F xs ys).isSome = true ↔ ∃ e : Equiv.Perm σ.vars, xs.map (rename e) = ys ∧ Fixes e F := by
  constructor
  · intro h; obtain ⟨ms,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨perm ms,sound F xs ys ok⟩
  · rintro ⟨e,matched,fixed⟩
    obtain ⟨pairs,collected,agree⟩ := VariantMatching.collect_complete xs ys e matched
    simpa [align,collected] using NameAlignment.complete F _ _ e ((pairs_iff ..).mpr agree) fixed

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem fixes_terms (e : Equiv.Perm σ.vars) (t : Term σ) (fix : ∀ a ∈ t.freeVars, e a = a) :
    rename e t = t := by
  calc
    rename e t = rename id t := Subst.applyTerm_congr (fun a h => congrArg Term.var (fix a h))
    _ = t := UnificationRenaming.rename_id t

/-- Public names supplied by a caller can extend, but cannot shrink, the
finite support computed from live atoms and both sides of stored equations. -/
def protectedNames {O : Type} (s : State (OneFrame.Terms (Term σ)) O) (caller : Finset σ.vars) :=
  Scope.stateUnknowns s ∪ caller

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem entry_fixed {O : Type} (s : State (OneFrame.Terms (Term σ)) O) (caller : Finset σ.vars)
    (e : Equiv.Perm σ.vars) (fix : Fixes e (protectedNames s caller)) :
    ∀ t, s.Mentions t → rename e t = t := by
  intro t mentioned
  apply fixes_terms
  intro a used
  exact fix a (Finset.mem_union_left _ ((Scope.unknowns_iff_stateUnknowns s a).mp ⟨t,mentioned,used⟩))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProtectedTermVariants
