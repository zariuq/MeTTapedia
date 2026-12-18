module

public import Mettapedia.GSLT.Compilation.Correctness.VisitChoices

/-!
# Composition of choices of receiving formations

The intermediate certificate is concrete data. Reading it twice
recovers the same choices, so two successful translations compose
even when an intermediate position admits several formations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)

namespace FormationImages

variable (s t : LanguageDefSymbolMap)

theorem types_id (Γ : List TypeExpr) : types .id Γ = Γ := by
  simp only [types,show mapTypeExpr .id = id from funext mapTypeExpr_id,List.map_id]

theorem types_comp (Γ : List TypeExpr) : types (s.comp t) Γ = types t (types s Γ) := by
  simp only [types,List.map_map,show mapTypeExpr (s.comp t) = mapTypeExpr t ∘ mapTypeExpr s from
    funext (mapTypeExpr_comp s t)]

theorem demand_id (d : TypedOccurrences.Demand) : demand .id d = d := by
  induction d <;> simp_all only [demand,types_id,mapTypeExpr_id]

theorem demand_comp (d : TypedOccurrences.Demand) :
    demand (s.comp t) d = demand t (demand s d) := by
  induction d <;> simp_all only [demand,types_comp,mapTypeExpr_comp]

theorem formation_id (p : TypedOccurrences.Formation) : formation .id p = p := by
  have ds : demand .id = id := funext demand_id
  have ls : locals .id p.locals = p.locals := by
    unfold locals
    apply Eq.trans _ (List.map_id p.locals)
    exact List.map_congr_left fun x _ => by simp only [types_id,mapTypeExpr_id]; rfl
  simp only [formation,ls,ds,List.map_id,mapTypeExpr_id]

theorem formation_comp (p : TypedOccurrences.Formation) :
    formation (s.comp t) p = formation t (formation s p) := by
  have ds : demand (s.comp t) = demand t ∘ demand s := funext (demand_comp s t)
  simp only [formation,locals,ds,List.map_map,mapTypeExpr_comp]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,types_comp]

end FormationImages

namespace AuthoredStages.SymbolMap

open FormationImages (formation formation_comp)
open ContextualReduction (Judgment)
open ModuleReplay (record accept_all)
open LanguageDef.WellSorted (FreeTypeContext)

variable {A B C : Stage} (f : SymbolMap A B) (g : SymbolMap B C)

theorem question_id (A : Stage) (j : Judgment) : (identity A).question j = j := by
  change Judgment.mk (j.free.map .id) (FormationImages.types .id j.ambient)
    (mapTypeExpr .id j.input) (mapTypeExpr .id j.output) = j
  rw [FreeTypeContext.map_id,FormationImages.types_id,mapTypeExpr_id,mapTypeExpr_id]

theorem question_comp (j : Judgment) :
    (f.comp g).question j = g.question (f.question j) := by
  let s := f.presentation.symbols
  let t := g.presentation.symbols
  change Judgment.mk (j.free.map (s.comp t)) (FormationImages.types (s.comp t) j.ambient)
    (mapTypeExpr (s.comp t) j.input) (mapTypeExpr (s.comp t) j.output) = _
  rw [FreeTypeContext.map_comp,FormationImages.types_comp,mapTypeExpr_comp,mapTypeExpr_comp]
  rfl

theorem matching_id (i : Choice A) : (identity A).matching i i :=
  ⟨rfl,(FormationImages.formation_id _).symm,(LanguageDef.mapRewriteRule_id _).symm⟩

theorem matching_comp {i j k} (a : f.matching i j) (b : g.matching j k) :
    (f.comp g).matching i k := by
  refine ⟨b.1.trans (congrArg g.presentation.rules.index a.1),?_,?_⟩
  · exact b.2.1.trans ((congrArg (formation g.presentation.symbols) a.2.1).trans
      (formation_comp f.presentation.symbols g.presentation.symbols _).symm)
  · exact b.2.2.trans ((congrArg (LanguageDef.mapRewriteRule g.presentation.symbols) a.2.2).trans
      (LanguageDef.mapRewriteRule_comp f.presentation.symbols g.presentation.symbols _).symm)

def allowed (A : Stage) (xs : List (Ticket A)) : Prop :=
  ∃ a : List (Choice A), a.map (record (reader A)) = xs ∧ A.entry.source.Respects (reader A) a

theorem operational (p : A.Visit) (h : p.observed) : allowed A p.sites := by
  obtain ⟨r,kept,seen⟩ := h
  exact ⟨_,seen,kept⟩

theorem received {xs ys} (h : f.sends xs ys) : allowed B ys := by
  obtain ⟨_,b,_,seen,kept,_⟩ := (f.sends_iff _ _).mp h
  exact ⟨b,seen,kept⟩

theorem sends_id {xs} (h : allowed A xs) : (identity A).sends xs xs := by
  obtain ⟨a,rfl,kept⟩ := h
  exact ((identity A).sends_iff _ _).mpr ⟨a,a,rfl,rfl,kept,List.forall₂_same.mpr
    (fun i _ => matching_id i)⟩

theorem sends_comp {xs ys zs} (h : f.sends xs ys) (k : g.sends ys zs) :
    (f.comp g).sends xs zs := by
  obtain ⟨a,b,ha,hb,keptB,first⟩ := (f.sends_iff _ _).mp h
  obtain ⟨c,d,hc,hd,kept,second⟩ := (g.sends_iff _ _).mp k
  obtain rfl := Option.some.inj (((accept_all _ _ _).mpr hb).symm.trans ((accept_all _ _ _).mpr hc))
  refine ((f.comp g).sends_iff _ _).mpr ⟨a,d,ha,hd,kept,?_⟩
  clear ha hb hc hd kept keptB
  induction first generalizing d with
  | nil => cases second; exact .nil
  | cons h _ ih =>
    cases second with
    | cons h' tl => exact .cons (f.matching_comp g h h') (ih _ tl)

#print axioms sends_id
#print axioms sends_comp

end AuthoredStages.SymbolMap

end Mettapedia.GSLT.Compilation.Correctness
