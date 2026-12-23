module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Step
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages
public import Mettapedia.GSLT.Core.RegionQueries

/-!
# A collected bag and a computed total as operands

The same rule applies to any number of readings, including equal readings
at distinct locations. The result retains the participating identities,
the sum and an annotated equation. The threshold is part of the closure.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Collect

open Worlds.Packages (Term extend)
open Interface (Frames)
open Mettapedia.GSLT.Core.RegionQueries (sumQuery bestQuery)
open MeTTaCalculus.OccurrenceCommits (fire)
variable {Obj O V Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}

inductive Row (O V : Type) where
  | request
  | sample (value : V)
  | report (sources : Finset O) (total : V)

abbrev Data (Tm : Obj → Type) (O V : Type) := Term Tm (Row O V)

inductive Op (T O V Q : Type) : Type → Type → Type 1
  | collect : Op T O V Q O (Finset O)
  | sum : Op T O V Q (Finset O) V
  | check : Op T O V Q (V × V) PUnit
  | make : Op T O V Q (((O × O) × Q) × (Finset O × V)) T
  | call : Op T O V Q V V

/-- Neither the number of sources nor the total occurs in the text. -/
def rule {T : Type} (minimum : V) (confidence weight : Q) :
    Closure (Op T O V Q) (O × O) T Q where
  context := V × Q
  capture := (minimum, confidence)
  weight := weight
  code :=
    .bind .collect (.fst (.snd .here)) <|
    .bind .sum (.snd .here) <|
    .bind .check (.pair (.fst (.fst (.fst (.fst .here)))) (.snd .here)) <|
    .bind .make (.pair
      (.pair (.snd (.fst (.fst (.fst .here)))) (.snd (.fst (.fst (.fst (.fst .here))))))
      (.pair (.snd (.fst (.fst .here))) (.snd (.fst .here)))) <|
    .ret (.snd .here)

variable (s : Snapshot (Data Tm O V) O Q)

def isSample {a : Obj} : Data Tm O V a → Bool
  | .inr (.sample _) => true
  | _ => false

def rows := s.present.filter fun k => isSample (s.label k) = true

variable [AddCommMonoid V]

def value (i : O) : V := match s.label i with
  | .inr (.sample v) => v
  | _ => 0

def total := sumQuery (value s) (rows s).val

/-- Empty samples have no maximum. A negative maximum is still a value. -/
def maximum [LinearOrder V] := bestQuery (value s) (rows s).val

variable (X : Frames Tm Hom)

abbrev Proposal (s : Snapshot (Data Tm O V) O Q) := Change (Data Tm O V) Hom O Q s.frame

omit [AddCommMonoid V] in
def record (i j : O) (q : Q) (r : Finset O) (v : V) : Proposal (Hom := Hom) s :=
  ⟨s.frame,X.id s.frame,⟨[i],[],[j]⟩,
    [((.inr .request, s.label i),q)],[.inr (.report r v)],[⟨isSample,r⟩]⟩

variable [LinearOrder V] (external : V → V → Prop)

/-- The declarative judgment mentions no algorithm for the open call. -/
def meaning : Meaning (Op (Proposal (Hom := Hom) s) O V Q) := fun op =>
  match op with
  | .collect => fun i r => s.label i = .inr .request ∧ rows s = r
  | .sum => fun r v => sumQuery (value s) r.val = v
  | .check => fun p _ => p.1 ≤ p.2
  | .make => fun p z => record s X p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 = z
  | .call => external

abbrev Ops (a : Obj) := Op (Change (Data Tm O V) Hom O Q a) O V Q

def language (minimum : V) (confidence weight : Q) :
    Language (Ops (Tm := Tm) (Hom := Hom) (O := O) (V := V) (Q := Q))
      (Data Tm O V) Hom O Q (O × O) where
  Site _ := PUnit
  lookup _ _ := rule minimum confidence weight
  meaning x := meaning x X external

variable (minimum : V) (confidence weight : Q) (i j : O)

theorem binds (out : Proposal (Hom := Hom) s) :
    (rule minimum confidence weight).code.Yields (meaning s X external)
      ((minimum,confidence),(i,j)) out ↔
      s.label i = .inr .request ∧ minimum ≤ total s ∧
        record s X i j confidence (rows s) (total s) = out := by
  simp [rule,Body.Yields,Expr.get,meaning,total,and_assoc]

def known {T B C : Type} : Op T O V Q B C → Bool
  | .call => false
  | _ => true

def machine : Machine (Op (Proposal (Hom := Hom) s) O V Q) := fun op =>
  match op with
  | .collect => fun i => match s.label i with
    | .inr .request => some (rows s)
    | _ => none
  | .sum => fun r => some (sumQuery (value s) r.val)
  | .check => fun p => if p.1 ≤ p.2 then some PUnit.unit else none
  | .make => fun p => some (record s X p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
  | .call => fun _ => none

theorem implements {B C : Type} (op : Op (Proposal (Hom := Hom) s) O V Q B C)
    (ok : known op = true) (b : B) (c : C) :
    machine s X op b = some c ↔ meaning s X external op b c := by
  cases op with
  | collect =>
    simp only [machine,meaning]
    cases s.label b with
    | inl => simp
    | inr r => cases r <;> simp
  | check => cases c; simp [machine,meaning]
  | call => contradiction
  | _ => simp [machine,meaning]

/-- Every checked body over this vocabulary agrees, including bodies
other than the example. Excluded symbols have no operational verdict. -/
theorem region {B C : Type} (p : Body (Op (Proposal (Hom := Hom) s) O V Q) B C)
    (ok : p.accepts known = true) (b : B) (c : C) :
    ((p.run (machine s X) b).1 = some c ↔ p.Yields (meaning s X external) b c) ∧
      (p.run (machine s X) b).2 ≤ p.length :=
  ⟨Body.correct _ _ _ (implements s X external) _ ok b c, Body.cost ..⟩

variable [DecidableEq O]

def answer := record s X i j confidence (rows s) (total s)

theorem publishes (request : s.label i = .inr .request)
    (live : i ∈ s.present) (free : j ∉ s.present) (enough : minimum ≤ total s) :
    let R := language (O := O) X external minimum confidence weight
    let u := publish (extend X _) s (answer s X confidence i j)
    (R.execution (extend X _)).Moves s u ∧
      u.label j = .inr (.report (rows s) (total s)) ∧
      u.facts.map Prod.snd = s.facts.map Prod.snd ++ [confidence] ∧
      u.present = (s.present \ {i}) ∪ {j} := by
  refine ⟨(moves ..).mpr ⟨PUnit.unit,(i,j),_,(binds s X external minimum confidence weight i j _).mpr
    ⟨request,enough,rfl⟩,?_,rfl⟩,?_,grades ..,?_⟩
  · refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [Change.commit,record,Selection.commit,live,free,
        MeTTaCalculus.OccurrenceCommits.PredicateQuery.Holds, MeTTaCalculus.OccurrenceCommits.regionOf,rows]
  · simp [publish,answer,record,relabel]
  · simp [publish,answer,record,fire,Selection.commit]

/-- No sequence of these firings changes the number of available slots. -/
theorem preserved (t : Snapshot (Data Tm O V) O Q)
    (h : ((language X external minimum confidence weight).execution (extend X _)).Moves s t) :
    t.present.card = s.present.card := by
  obtain ⟨_,⟨a,b⟩,p,y,ok,rfl⟩ := (moves ..).mp h
  obtain ⟨_,_,rfl⟩ := (binds s X external minimum confidence weight a b _).mp y
  have ha : a ∈ s.present := ok.2.2.2.taken_subset (by simp [Change.commit,record,Selection.commit])
  have hb : b ∉ s.present := Finset.disjoint_left.mp ok.2.2.2.fresh (by simp [Change.commit,record,Selection.commit])
  simp only [publish,record,fire,Selection.commit,List.toFinset_cons,List.toFinset_nil,
    insert_empty_eq,Finset.sdiff_singleton_eq_erase]
  rw [Finset.card_union_of_disjoint (by simp [hb]), Finset.card_erase_of_mem ha,Finset.card_singleton]
  have := Finset.card_pos.mpr ⟨a,ha⟩
  omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Collect
