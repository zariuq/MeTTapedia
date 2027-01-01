module

public import Mettapedia.OSLF.Framework.ObserverRawApplications
public import Mettapedia.OSLF.Framework.ObserverRawPeeling
public import Mettapedia.OSLF.Framework.ObserverMixedCoverage

/-!
# Reconstruction from single context moves on raw syntax

The induction is stable under every finite sequence of openings by
parameters. This strengthening matters: the next subject in the game is
the result of applying an abstraction, not its stored body. Each result
may be converted again before the next request.

Only the left syntax must be visible. The right term may be arbitrary.
The context game and the higher-order typed modal observations have the
same separating power on this fragment, including under open binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Raw

open CanonicalBags DerivedContexts

local infix:50 " ≃ₛ " => structural.r

namespace Openings

abbrev Chain := List (ℕ × String)

/-- The first coordinate counts the binders crossed to reach the level
eliminated by this particular opening. -/
def run : Chain → Pattern → Pattern
  | [],p => p
  | (d,x) :: rest,p => run rest (instantiateBVarAt d (.fvar x) p)

def under (n : ℕ) (δ : Chain) : Chain := δ.map fun (d,x) => (d+n,x)

theorem append (δ ε : Chain) (p : Pattern) : run (δ ++ ε) p = run ε (run δ p) := by
  induction δ generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem parameter (δ : Chain) (x : String) : run δ (.fvar x) = .fvar x := by
  induction δ with
  | nil => rfl
  | cons _ _ ih => simp only [run,instantiateBVarAt,ih]

theorem bound (δ : Chain) (n : ℕ) :
    (∃ i, run δ (.bvar n) = .bvar i) ∨ ∃ x, run δ (.bvar n) = .fvar x := by
  induction δ generalizing n with
  | nil => exact .inl ⟨_,rfl⟩
  | cons dx δ ih =>
    simp only [run,instantiateBVarAt,liftBVars]
    split
    · exact ih _
    split
    · exact .inr ⟨_,parameter _ _⟩
    · exact ih _

theorem application (δ : Chain) (c : String) (xs : List Pattern) :
    run δ (.apply c xs) = .apply c (xs.map (run δ)) := by
  induction δ generalizing xs with
  | nil => exact congrArg (Pattern.apply c) (List.map_id _).symm
  | cons _ _ ih => simp only [run,instantiateBVarAt,ih,List.map_map]; rfl

theorem collection (δ : Chain) (xs : List Pattern) :
    run δ (bag xs) = bag (xs.map (run δ)) := by
  induction δ generalizing xs with
  | nil => exact congrArg bag (List.map_id _).symm
  | cons _ _ ih =>
    unfold bag at *
    simp only [run,instantiateBVarAt,ih,List.map_map]
    rfl

theorem unary (δ : Chain) (a : Option String) (p : Pattern) :
    run δ (.lambda a p) = .lambda a (run (under 1 δ) p) := by
  induction δ generalizing p with
  | nil => rfl
  | cons _ _ ih =>
    rw [run,instantiateBVarAt,ih]
    rfl

theorem multiple (δ : Chain) (n : ℕ) (as : List String) (p : Pattern) :
    run δ (.multiLambda n as p) = .multiLambda n as (run (under n δ) p) := by
  induction δ generalizing p with
  | nil => rfl
  | cons _ _ ih =>
    rw [run,instantiateBVarAt,ih]
    rfl

theorem many (n : ℕ) (p q : Pattern) :
    ∃ δ, run δ p = Many.instantiate p 0 (Many.probes n p q) := by
  induction n generalizing p q with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    rw [Many.probes,Many.append_fresh]
    obtain ⟨δ,e⟩ := ih (instantiateBVar (.fvar (probe p q)) p)
      (instantiateBVar (.fvar (probe p q)) q)
    exact ⟨(0,probe p q) :: δ,e⟩

end Openings

open Openings

variable {R : Pattern → Pattern → Prop}

theorem IsInstrumentBisimulation.parameter {x : String} (b : IsInstrumentBisimulation base lang R)
    (h : R (.fvar x) q) : .fvar x ≃ₛ q :=
  (b.barbs h (.parameter x) rfl : q = .fvar x).symm ▸ structural.refl _

theorem IsInstrumentBisimulation.reconstruct_opened (b : IsInstrumentBisimulation base lang R)
    (visible : Visible lang .hashBag p) (δ : Chain)
    (h : R (run δ p) q) : run δ p ≃ₛ q := by
  induction visible generalizing δ q with
  | bound n =>
    rcases bound δ n with ⟨i,e⟩|⟨x,e⟩
    · rw [e] at h ⊢
      have same : q = .bvar i := b.barbs h (.bound i) rfl
      rw [same]
      exact structural.refl _
    · rw [e] at h ⊢
      exact b.parameter h
  | parameter =>
    rw [Openings.parameter] at h ⊢
    exact b.parameter h
  | constructor opened clear _ ih =>
    rw [application] at h ⊢
    refine b.constructor (by simpa only [List.length_map] using opened)
      (by simpa only [List.length_map] using clear) ?_ h
    intro x hx z related
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp hx
    exact ih _ member δ related
  | @abstraction _ a body clear _ ih =>
    rw [Openings.unary] at h ⊢
    apply b.unary clear _ h
    intro t z related
    let x := probe (run (under 1 δ) body) t
    have e : run (under 1 δ ++ [(0,x)]) body =
        instantiateBVar (.fvar x) (run (under 1 δ) body) := append _ _ _
    rw [← e] at related ⊢
    exact ih _ related
  | @multiple _ n _ body clear _ ih =>
    rw [multiple] at h ⊢
    apply b.many clear _ h
    intro t z related
    obtain ⟨ε,e⟩ := Openings.many n (run (under n δ) body) t
    rw [← e,← append] at related ⊢
    exact ih _ related
  | empty clear =>
    rw [collection,List.map_nil] at h ⊢
    exact b.empty clear h
  | cons clear _ _ head tail =>
    rw [collection,List.map_cons] at h ⊢
    refine b.cons clear (fun _ rel => head _ rel) ?_ h
    intro z related
    rw [← collection] at related ⊢
    exact tail _ related

theorem reconstruction (visible : Visible lang .hashBag p) :
    Bisimilar base lang p q ↔ Relation.EqvGen rearrange p q := by
  refine ⟨?_,fun h => bisimilar_of_same (structural_iff.mpr h)⟩
  rintro ⟨R,b,h⟩
  exact structural_iff.mp (IsInstrumentBisimulation.reconstruct_opened b visible [] h)

theorem modal_iff {source : LanguageDef.Source} {widths : List ℕ}
    {free : GSLT.LanguageDef.WellSorted.FreeTypeContext} {i : Sorted.Context}
    {x y : State (Sorted.At source free) i} (cover : Covers source lang .hashBag widths)
    (frag : Fragment widths x.val) :
    Bisimilar base lang x.val y.val ↔ GSLT.HigherOrderModal.Equivalent
      (system base lang .hashBag structural (Sorted.At source free) (Sorted.access source free)) i x y := by
  have v := cover.visible frag x.property
  exact (reconstruction v).trans (structural_iff.symm.trans
    ((v.tree (Sorted.charts source free) x.property).modal_iff structural_laws.atInterfaces).symm)

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

