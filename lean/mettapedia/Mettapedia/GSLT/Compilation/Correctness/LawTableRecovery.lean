module

public import Mettapedia.GSLT.Compilation.Correctness.LawTableInd

/-!
# Recovering conditional proofs from the diagram of all reading tables

The finite tables form a filtered category. Joining two tables supplies
a common destination. Keeping one position per complete reading there
equalizes parallel maps. This operation never identifies two different
readings of the same declaration.

The colimit retains precisely the selected equation, the full proof
trees labelled by their readings, the caller's answers and the two
dependent formation receipts. Physical numbers can disappear.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open ScopedEquationExecution (Orientation)
open ResolvedEquations (Tables)
open scoped ResolvedEquations.Tables

namespace ResolvedEquations.Tables

variable {l notationLanguage : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  {B D : Tables notationLanguage R}

def Separated (B : Tables notationLanguage R) :=
  Function.Injective B.visit ∧ Function.Injective B.rewriteVisit

theorem separate (B : Tables notationLanguage R) :
    ∃ D : Tables notationLanguage R, Nonempty (B ⟶ D) ∧ D.Separated := by
  classical
  let D : Tables notationLanguage R := ⟨B.equations.dedup,B.rewrites.dedup⟩
  have inside : B.Included D :=
    ⟨fun _ h => List.mem_dedup.mpr h,fun _ h => List.mem_dedup.mpr h⟩
  refine ⟨D, Reindex.exists_iff.mpr inside,?_,?_⟩
  · intro i j eq
    have nd : D.equations.Nodup := List.nodup_dedup _
    have hit := List.nodup_iff_injective_get.mp nd eq
    exact Fin.ext (congrArg (fun k => k.val) hit)
  · intro i j eq
    have nd : D.rewrites.Nodup := List.nodup_dedup _
    have hit := List.nodup_iff_injective_get.mp nd eq
    exact Fin.ext (congrArg (fun k => k.val) hit)

theorem Separated.unique (sep : D.Separated) (f g : Reindex B D) : f = g := by
  have laws : f.law = g.law :=
    funext fun i => sep.1 ((f.equation i).trans (g.equation i).symm)
  have rules : f.rule = g.rule :=
    funext fun i => sep.2 ((f.rewrite i).trans (g.rewrite i).symm)
  cases f
  cases g
  cases laws
  cases rules
  rfl

scoped instance : IsFiltered (Tables notationLanguage R) where
  nonempty := ⟨⟨[],[]⟩⟩
  cocone_objs B D := by
    obtain ⟨f⟩ := Reindex.exists_iff.mpr (left B D)
    obtain ⟨g⟩ := Reindex.exists_iff.mpr (right B D)
    exact ⟨_,f,g,trivial⟩
  cocone_maps B D f g := by
    obtain ⟨F,⟨h⟩,sep⟩ := separate D
    exact ⟨F,h,sep.unique _ _⟩

variable (B) in
def duplicate (i : Fin B.language.equations.length) : Tables notationLanguage R :=
  ⟨B.visit i :: B.equations,B.rewrites⟩

/-- Keep the physical copy after prefixing one more reading. -/
def shift (i : Fin B.language.equations.length) : Reindex B (B.duplicate i) where
  law j := ⟨j.val + 1,by simpa [duplicate,language] using j.isLt⟩
  rule := id
  equation _ := rfl
  rewrite _ := rfl

/-- Select the new copy instead. -/
def front (i : Fin B.language.equations.length) : Reindex B (B.duplicate i) where
  law j := if j = i then ⟨0,by simp [duplicate,language]⟩ else (shift i).law j
  rule := id
  equation j := by
    split
    · subst j
      rfl
    · rfl
  rewrite _ := rfl

end ResolvedEquations.Tables

namespace TypedConversion.Tree

variable {I A : Type} {f : I → A}

mutual
theorem reflects (inj : Function.Injective f) (x y : TypedConversion.Tree I) (same : x.relabel f = y.relabel f) : x = y := by
  cases x <;> cases y <;> simp only [relabel,reduceCtorEq,rule.injEq,query.injEq,fresh.injEq,
    call.injEq,each.injEq] at same ⊢
  · exact ⟨inj same.1,same.2.1,reflectsList inj _ _ same.2.2⟩
  · exact same
  · exact same
  · exact ⟨same.1,reflects inj _ _ same.2.1,same.2.2⟩
  · exact reflectsList inj _ _ same
termination_by structural x

theorem reflectsList (inj : Function.Injective f) (xs ys : List (TypedConversion.Tree I))
    (same : relabelList f xs = relabelList f ys) : xs = ys := by
  cases xs <;> cases ys <;> simp only [relabelList,List.cons.injEq,reduceCtorEq] at same ⊢
  exact ⟨reflects inj _ _ same.1,reflectsList inj _ _ same.2⟩
termination_by structural xs
end

end TypedConversion.Tree

namespace SharedJudgments.Reading.ObjectProgram.Law.Evidence

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open DependentJudgments
open ResolvedEquations.Use (Receipt)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller}
  {a : Term γ.depth} (p : r.ObjectProgram) (q : r.Boundary γ a a)
  (side : Orientation) (env : RelationEnv) (domain : Objects.Domain)
  (s t : Pattern) (d : Receipt)

def allTables : IndDiagram p.LawTable where
  I := p.LawTable
  F := 𝟭 _

local notation "E" => Evidence p q side env domain s t d

variable {B D : p.LawTable}

def record (x : E B) :=
  (B.visit x.1,TypedConversion.Tree.relabelList B.rewriteVisit x.2.1,
    x.2.2.val.supply,x.2.2.val.left,x.2.2.val.right)

theorem record_move (f : B ⟶ D) (x : E B) :
    record p q side env domain s t d (move f x) = record p q side env domain s t d x := by
  have keep : D.rewriteVisit ∘ f.rule = B.rewriteVisit := funext f.rewrite
  simp only [record,move,carry,f.equation]
  erw [TypedConversion.Tree.relabelList_comp f.rule D.rewriteVisit,keep]
  rfl

theorem record_injective (sep : B.Separated) :
    Function.Injective (record p q side env domain s t d (B := B)) := by
  intro x y same
  simp only [record,Prod.mk.injEq] at same
  exact ext (sep.1 same.1) (TypedConversion.Tree.reflectsList sep.2 _ _ same.2.1)
    same.2.2.1 same.2.2.2.1 same.2.2.2.2

section Recovery

noncomputable section

local notation "put" => present p q side env domain s t d (allTables p)
local notation "traceOf" => record p q side env domain s t d

/-- Two concrete witnesses determine the same proof in the full
diagram exactly when their unnumbered records agree. In particular,
a changed proof at a fixed conclusion remains distinguishable. -/
theorem record_iff (x : E B) (y : E D) :
    put B x = put D y ↔ traceOf x = traceOf y := by
  refine (equal_iff p q side env domain s t d (allTables p) (i := B) (j := D) x y).trans ?_
  change (∃ (K : p.LawTable) (f : B ⟶ K) (g : D ⟶ K), move f x = move g y) ↔ _
  constructor
  · rintro ⟨K,f,g,same⟩
    rw [← record_move p q side env domain s t d f x,
        ← record_move p q side env domain s t d g y,same]
  · intro same
    obtain ⟨left⟩ := Tables.Reindex.exists_iff.mpr (Tables.left B D)
    obtain ⟨right⟩ := Tables.Reindex.exists_iff.mpr (Tables.right B D)
    obtain ⟨K,⟨merge⟩,sep⟩ := Tables.separate (Tables.join B D)
    refine ⟨K,left ≫ merge,right ≫ merge,record_injective p q side env domain s t d sep ?_⟩
    rw [record_move,record_move,same]

/-- A proof class is available at every sufficiently large table
generated by the source reader, with the original proof data. -/
theorem generated (h : Objects.Advice) (x : carrier p q side env domain s t d (allTables p)) :
    ∃ k, ∀ n ≥ k, let D := ResolvedEquations.level r.entry.literals p.reading n
      ∃ (e : E D), put D e = x ∧
        ∃ i j, replayPorts p q D e.1 side env domain s t d e.2.1 h i j = some e.2.2 := by
  obtain ⟨B,e,rfl⟩ := finite p q side env domain s t d (allTables p) x
  obtain ⟨k,ready⟩ := eventually_carried h p B
  refine ⟨k,fun n le => ?_⟩
  obtain ⟨f,success⟩ := ready n le
  exact ⟨move f e,(record_iff p q side env domain s t d _ _).mpr
    (record_move p q side env domain s t d f e),success e.2.2⟩

/-- Duplicate the selected occurrence at the front of a table. The
new slot and the shifted slot give different proof objects there.
Keeping one copy of each reading equalizes the two interpretations. -/
theorem parallel (x : E B) :
    ∃ (K : p.LawTable) (f g : B ⟶ K),
      f ≠ g ∧ move f x ≠ move g x ∧ put K (move f x) = put K (move g x) ∧
        ∃ (L : p.LawTable) (h : K ⟶ L), f ≫ h = g ≫ h := by
  let K := B.duplicate x.1
  let f := Tables.shift (B := B) x.1
  let g := Tables.front (B := B) x.1
  have ne : f.law x.1 ≠ g.law x.1 := by
    simp only [f,g,Tables.shift,Tables.front,↓reduceIte]
    exact fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)
  obtain ⟨L,⟨h⟩,sep⟩ := Tables.separate K
  refine ⟨K,f,g,fun e => ne (congrArg (fun u : Tables.Reindex B K => u.law x.1) e),
    fun e => ne (congrArg Sigma.fst e),?_,L,h,sep.unique _ _⟩
  exact (record_iff p q side env domain s t d (move f x) (move g x)).mpr
    ((record_move p q side env domain s t d f x).trans
      (record_move p q side env domain s t d g x).symm)

/-- Equality of endpoints never authorizes replacing an actual provider
answer or a distinct formation proof with a different one. -/
theorem different_evidence (x : E B) (y : E D)
    (changed : x.2.2.val.supply ≠ y.2.2.val.supply ∨
      x.2.2.val.left ≠ y.2.2.val.left ∨ x.2.2.val.right ≠ y.2.2.val.right) :
    put B x ≠ put D y := by
  intro equal
  have eq := (record_iff p q side env domain s t d x y).mp equal
  simp only [record,Prod.mk.injEq] at eq
  exact changed.elim (fun h => h eq.2.2.1)
    fun e => e.elim (fun h => h eq.2.2.2.1) (fun h => h eq.2.2.2.2)

#print axioms parallel
#print axioms different_evidence

#print axioms record_iff
#print axioms generated

end
end Recovery

end SharedJudgments.Reading.ObjectProgram.Law.Evidence
end Mettapedia.GSLT.Compilation.Correctness
