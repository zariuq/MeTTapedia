module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Step
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages

/-!
# A single rule with variable resource arity

The cargo is a collection of sealed values. A value may itself be a
private system. Opening the cargo does not open its elements. Moving a
value in or out, combining containers, and splitting them preserve the
multiset of sealed values. Copying is an explicitly authorized operation.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Repack

open Worlds.Packages (Term extend)
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (fire)
universe u
variable {Obj O W Q : Type u} {Tm : Obj → Type u} {Hom : Obj → Obj → Type u}

abbrev Cargo (W : Type u) := Multiset W
abbrev Data (Tm : Obj → Type u) (W : Type u) := Term Tm (Cargo W)

structure Request (O : Type*) (W : Type u) where
  take : List O
  make : List O
  extra : Cargo W
  outputs : List (Cargo W)

inductive Op (O W T : Type u) : Type u → Type u → Type (u+1)
  | fetch : Op O W T (Request O W) (Cargo W)
  | distribute : Op O W T (Request O W × Cargo W) T

/-- The extra copies must be requested, must originate in the selected
cargo, and each requires permission. -/
def Balances {O : Type*} (copy : W → Prop) (input : Cargo W) (r : Request O W) :=
  r.extra ≤ input ∧ (∀ w ∈ r.extra, copy w) ∧ r.outputs.sum = input + r.extra

theorem linear {r : Request O W} {items : Cargo W}
    (h : Balances (fun _ => False) items r) : r.outputs.sum = items := by
  have empty : r.extra = 0 := Multiset.eq_zero_of_forall_notMem h.2.1
  rw [h.2.2,empty,add_zero]

theorem merge_split (a b : Cargo W) (copy : W → Prop) :
    Balances copy (a+b) (⟨[0,1],[2],0,[a+b]⟩ : Request ℕ W) ∧
    Balances copy (a+b) (⟨[2],[3,4],0,[a,b]⟩ : Request ℕ W) := by
  simp [Balances]

theorem copy_iff (w : W) (copy : W → Prop) :
    Balances copy {w} (⟨[0],[1,2],{w},[{w},{w}]⟩ : Request ℕ W) ↔ copy w := by
  simp [Balances]

variable (X : Frames Tm Hom) (s : Snapshot (Data Tm W) O Q) (copy : W → Prop)

def load (i : O) : Cargo W := match s.label i with
  | .inl _ => 0
  | .inr bag => bag

def change (r : Request O W) : Change (Data Tm W) Hom O Q s.frame :=
  ⟨s.frame,X.id s.frame,⟨r.take,[],r.make⟩,[],r.outputs.map .inr,[]⟩

abbrev Ops (a : Obj) := Op O W (Change (Data Tm W) Hom O Q a)

def meaning : Meaning (Ops (Hom := Hom) s.frame (Tm := Tm) (O := O) (W := W) (Q := Q)) :=
  fun op => match op with
  | .fetch => fun r cargo => (∀ i ∈ r.take, s.label i = .inr (load s i)) ∧
      cargo = (r.take.map (load s)).sum
  | .distribute => fun p c => Balances copy p.2 p.1 ∧ c = change X s p.1

def program (weight : Q) :
    Language (Ops (O := O) (Tm := Tm) (W := W) (Q := Q) (Hom := Hom))
      (Data Tm W) Hom O Q (Request O W) where
  Site _ := PUnit
  lookup _ _ :=
    ⟨PUnit,PUnit.unit,
      .bind .fetch (.snd .here) <|
      .bind .distribute (.pair (.snd (.fst .here)) (.snd .here)) <|
      .ret (.snd .here), weight⟩
  meaning x := meaning X x copy

variable [DecidableEq O] (weight : Q)

theorem exact_rule (t : Snapshot (Data Tm W) O Q) :
    ((program X copy weight).execution (extend X _)).Moves s t ↔
      ∃ r : Request O W, (∀ i ∈ r.take, s.label i = .inr (load s i)) ∧
        Balances copy (r.take.map (load s)).sum r ∧
        (change X s r).Legal s ∧ publish (extend X _) s (change X s r) = t := by
  rw [moves]
  simp [program,Body.Yields,meaning,Expr.get,and_assoc]

/-- Every finite list of distinct live packages can be taken in one firing.
The destination is fresh and no copy permission is needed. -/
theorem gather (l : List O) (once : l.Nodup)
    (live : ∀ i ∈ l, i ∈ s.present)
    (sealed : ∀ i ∈ l, s.label i = .inr (load s i)) (j : O) (fresh : j ∉ s.present) :
    let A := (program (O := O) X copy weight).execution (extend X _)
    ∃ (f : Occurrence (program X copy weight) s) (h : A.allows f),
      (A.select f).taken = l ∧
      (A.result f h).present = (s.present \ l.toFinset) ∪ {j} ∧
      (A.result f h).label j = .inr (l.map (load s)).sum := by
  let r : Request O W := ⟨l,[j],0,[(l.map (load s)).sum]⟩
  let L := program (O := O) X copy weight
  have balanced : Balances copy (l.map (load s)).sum r := by simp [Balances,r]
  have ok : (change X s r).Legal s := by
    refine ⟨once,List.nodup_singleton _,rfl,?_,?_,?_,?_,?_⟩
    · simpa [Change.commit,change,r,Selection.commit,Finset.subset_iff] using live
    all_goals simp [Change.commit,change,r,Selection.commit,fresh]
  have y : (L.lookup s PUnit.unit).code.Yields (L.meaning s) (PUnit.unit,r) (change X s r) :=
    ⟨_,⟨sealed,rfl⟩,_,⟨balanced,rfl⟩,rfl⟩
  obtain ⟨proof⟩ := (derives_iff ..).mpr y
  refine ⟨⟨PUnit.unit,r,_,proof⟩,ok,rfl,?_,?_⟩
  · simp [Language.execution,publish,change,fire,Selection.commit,r]
  · simp [Language.execution,publish,change,relabel,r]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Repack
