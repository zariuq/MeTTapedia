module

public import Mettapedia.GSLT.Compilation.Correctness.CheckedDiagram
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader

/-!
# Effective equality of interpretations with finite support

An interpretation acts on five namespaces and assigns a destination
to each rule position. Outside the written keys and the listed
positions it is the identity. Composition takes the union of supports.
Consequently finite comparisons decide equality of the actual maps,
including choices of which proof occurrence is cited.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap)
open PresentedRoutes (ArrowEquality)

namespace SymbolMap

def labels (s : LanguageDefSymbolMap) (x : String) :=
  (s.sort x,s.constructor x,s.relation x,s.equation x,s.rewrite x)

structure Support {A B : Stage} (f : SymbolMap A B) where
  names : List String
  bound : Nat
  fixes : ∀ x ∉ names, labels f.presentation.symbols x = labels .id x
  stable : ∀ i ≥ bound, f.presentation.rules.index i = i

variable {A B C : Stage} {f g : SymbolMap A B}

def Support.identity (A : Stage) : Support (identity A) :=
  ⟨[],0,fun _ _ => rfl,fun _ _ => rfl⟩

def Support.thenDo {h : SymbolMap B C} (first : Support f) (last : Support h) :
    Support (f.comp h) where
  names := first.names ++ last.names
  bound := max first.bound last.bound
  fixes x outside := by
    have fst := first.fixes x (fun m => outside (List.mem_append_left _ m))
    have snd := last.fixes x (fun m => outside (List.mem_append_right _ m))
    simp only [labels,Prod.mk.injEq,LanguageDefSymbolMap.id,id_eq] at fst
    change labels (f.presentation.symbols.comp h.presentation.symbols) x = _
    simpa only [labels,LanguageDefSymbolMap.comp,Function.comp_apply,fst.1,fst.2.1,fst.2.2.1,
      fst.2.2.2.1,fst.2.2.2.2] using snd
  stable i le := by
    change h.presentation.rules.index (f.presentation.rules.index i) = i
    rw [first.stable _ (le_trans (le_max_left ..) le),last.stable _ (le_trans (le_max_right ..) le)]

def same (first : Support f) (second : Support g) :=
  (first.names ++ second.names).all (fun x =>
    decide (labels f.presentation.symbols x = labels g.presentation.symbols x)) &&
  (List.range (max first.bound second.bound)).all (fun i =>
    decide (f.presentation.rules.index i = g.presentation.rules.index i))

theorem same_iff (first : Support f) (second : Support g) : same first second ↔ f = g := by
  constructor
  · intro test
    simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at test
    have apart (x : String) : labels f.presentation.symbols x = labels g.presentation.symbols x := by
      by_cases named : x ∈ first.names ++ second.names
      · exact test.1 x named
      · exact (first.fixes x (fun h => named (List.mem_append_left _ h))).trans
          (second.fixes x (fun h => named (List.mem_append_right _ h))).symm
    refine ext (LanguageDef.SchematicTransport.PresentationMap.ext ?_ ?_)
    · simp only [labels,Prod.mk.injEq] at apart
      exact LanguageDefSymbolMap.ext
        (funext fun x => (apart x).1) (funext fun x => (apart x).2.1)
        (funext fun x => (apart x).2.2.1) (funext fun x => (apart x).2.2.2.1)
        (funext fun x => (apart x).2.2.2.2)
    · funext i
      rcases lt_or_ge i (max first.bound second.bound) with lt | le
      · exact test.2 i lt
      · exact (first.stable i (le_trans (le_max_left ..) le)).trans
          (second.stable i (le_trans (le_max_right ..) le)).symm
  · rintro rfl
    simp [same]

def equality : ArrowEquality Stage where
  Support := Support
  ident := Support.identity
  combine a b := a.thenDo b
  compare := same
  exact := same_iff

end SymbolMap

namespace Structural.Table

variable (d : Table)

def keys :=
  (d.sorts ++ d.constructors.codes ++ d.relations ++ d.equations ++ d.rewrites).map Prod.fst

theorem elsewhere {x : String} (out : x ∉ d.keys) :
    SymbolMap.labels d.symbols x = SymbolMap.labels .id x := by
  simp only [keys,List.map_append,List.mem_append,not_or] at out
  exact Prod.ext (Names.elsewhere out.1.1.1.1)
    (Prod.ext (Names.elsewhere out.1.1.1.2)
      (Prod.ext (Names.elsewhere out.1.1.2)
        (Prod.ext (Names.elsewhere out.1.2) (Names.elsewhere out.2))))

def finite {A B : Stage} {f : SymbolMap (unrestricted A) (unrestricted B)}
    (seen : d.interpret A B = some f) : SymbolMap.Support f where
  names := d.keys
  bound := d.positions.length
  fixes x out := by
    unfold interpret at seen
    split at seen
    · cases seen;exact d.elsewhere out
    · contradiction
  stable i le := by
    unfold interpret at seen
    split at seen
    · cases seen
      change d.position i = i
      rw [position,List.getElem?_eq_none le]
      rfl
    · contradiction

#print axioms SymbolMap.same_iff
#print axioms finite

end Structural.Table
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
