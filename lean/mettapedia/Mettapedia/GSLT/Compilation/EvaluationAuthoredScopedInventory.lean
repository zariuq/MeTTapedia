module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedCoverage

/-! # Public admission and declaration order in a generated scoped machine -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (deriveModule)
open Uniform.WellFormedCheck (ruleSorts)

private theorem projected {α β γ ε : Type} (f : α → Except ε β) (g : β → γ) (key : α → γ)
    (retained : ∀ a b, f a = .ok b → g b = key a) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys → ys.map g = xs.map key
  | [],_,h => by cases h; rfl
  | a::as,ys,h => by
    rw [List.mapM_cons] at h
    cases head : f a with
    | error err => simp [head,bind,Except.bind] at h
    | ok b =>
      cases rest : as.mapM f with
      | error err => simp [head,rest,bind,Except.bind] at h
      | ok bs =>
        obtain rfl : b::bs = ys := Except.ok.inj (by simpa only [head,rest,bind,Except.bind,pure,Except.pure] using h)
        simp only [List.map_cons,retained a b head,projected f g key retained as bs rest]

def Row.key {l : LanguageDef.Source} (r : Row l) := (r.ordinal.val,r.sort)

private theorem sort_word {l : LanguageDef.Source} (j : Fin l.rewrites.length) (rows : List (Row l))
    (ok : atSorts l j = .ok rows) :
    rows.map Row.key = (ruleSorts l (l.rewrites.get j)).map (fun t => (j.val,t)) := by
  dsimp only [atSorts,scanSorts] at ok
  split at ok
  · contradiction
  · apply projected (buildRow l j) Row.key _ _ _ _ ok
    intro t r made
    cases h : prepare l j t with
    | error e => simp [buildRow,h,Except.mapError,Except.map] at made
    | ok c => cases made.symm.trans (show buildRow l j t = .ok ⟨j,t,c⟩ by simp [buildRow,h,Except.mapError,Except.map]); rfl

theorem inventory {l : LanguageDef.Source} {rows : List (Row l)} (ok : buildRows l = .ok rows) :
    rows.map Row.key = (List.finRange l.rewrites.length).flatMap (fun j =>
      (ruleSorts l (l.rewrites.get j)).map (fun t => (j.val,t))) := by
  cases h : (List.finRange l.rewrites.length).mapM (atSorts l) with
  | error why => simp [buildRows,scanRows,h,Except.map] at ok
  | ok groups =>
    obtain rfl : groups.flatten = rows := by simpa [buildRows,scanRows,h,Except.map] using ok
    have all := projected (atSorts l) (List.map Row.key) _ (sort_word (l := l)) _ _ h
    rw [List.map_flatten,List.flatMap_def,all]

theorem public_coverage (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Module) (text : String)
    (policy : LanguageDef.ModuleSource.ApplicationPolicy) :
    (∃ p, compile lib src text policy = .ok p) ↔
      ∃ m, deriveModule lib src text policy = .ok m ∧ Covered (effective m.language) := by
  cases h : deriveModule lib src text policy with
  | error why => simp [compile,h,Except.mapError,bind,Except.bind]
  | ok m =>
    simp only [Except.ok.injEq,exists_eq_left']
    rw [←buildRows_iff]
    simp only [compile,h,Except.mapError,bind,Except.bind]
    split <;> rename_i eq
    · constructor
      · rintro ⟨_,bad⟩; cases bad
      · rintro ⟨_,ok⟩; cases eq.symm.trans ok
    · exact ⟨fun _ => ⟨_,eq⟩,fun _ => ⟨_,rfl⟩⟩

#print axioms inventory
#print axioms public_coverage
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
