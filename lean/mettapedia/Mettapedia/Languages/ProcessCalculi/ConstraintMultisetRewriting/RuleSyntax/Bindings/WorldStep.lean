module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Step
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Receive

/-!
# Installing a private computation by an ordered binding rule

The caller supplies just the two addresses. The result of the nested body
binds a path and an output value. The final premise writes the output and
annotates the matching equation, keeping the caller's other rows in place.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.WorldStep

open Interface (Frames Execution)
open Worlds.Packages
open MeTTaCalculus.OccurrenceCommits (Enabled)

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {X : Frames Tm Hom} {W I : Type} [DecidableEq I] {F : W → Type}
  {A : Execution X I W F} {permit : Policy.{0,0,0,0,0,0,0} X A} {O Q : Type}

inductive Op (O W H Q T : Type) : Type → Type → Type 1
  | invoke : Op O W H Q T (Access × (O × O)) (H × W)
  | send : Op O W H Q T (((Access × Q) × (O × O)) × (H × W)) T

abbrev Ops (Hom : Obj → Obj → Type) (Tm : Obj → Type) (O W H Q : Type) (a : Obj) :=
  Op O W H Q (Change (Term Tm W) Hom O Q a)

variable (s : Snapshot (Term Tm W) O Q) (m : Access) (i j : O) (p : Trial A permit) (w : W)

def draft (q : Q) : Change (Term Tm W) Hom O Q s.frame :=
  ⟨s.frame,X.id s.frame,plan m i j,[((.inr p.before,s.label i),q)],
   match m with | .inspect => [] | .move => [.inr w],[]⟩

def semantics : Meaning (Ops Hom Tm O W (Trial A permit) Q s.frame) := fun op =>
  match op with
  | .invoke => fun a y => receive.Yields (Receive.readAt s.erase a.1) a.2 y
  | .send => fun a out =>
    (extend X W).Solvable s.erase.knowledge ∧
    draft s a.1.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2 a.1.1.2 = out

def rule {T H : Type} (q weight : Q) : Closure (Op O W H Q T) (O × O) T Q where
  context := Access × Q
  capture := (m,q)
  weight := weight
  code :=
    .bind .invoke (.pair (.fst (.fst .here)) (.snd .here)) <|
    .bind .send .here <| .ret (.snd .here)

def language (O : Type) (A : Execution X I W F)
    (permit : Policy X A) (q weight : Q) :
    Language (Ops Hom Tm O W (Trial A permit) Q) (Term Tm W) Hom O Q (O × O) where
  Site _ := PUnit
  lookup _ _ := rule m q weight
  meaning x := semantics x

variable [DecidableEq O] (q weight : Q)

theorem legal (present : i ∈ s.present) :
    (draft s m i j p w q).Legal s ↔ (m = .move → j ∉ s.present) := by
  cases m with
  | inspect =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    refine ⟨by simp [draft,plan],by simp [draft,plan],rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [Change.commit,draft,plan,Selection.commit,present]
  | move =>
    constructor
    · exact fun h _ => Finset.disjoint_left.mp h.2.2.2.fresh (by simp [Change.commit,draft,plan,Selection.commit])
    · intro h
      have free := h rfl
      refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,?_,?_,?_,?_,?_⟩ <;>
        simp [Change.commit,draft,plan,Selection.commit,present,free]

theorem erased :
    (publish (extend X _) s (draft s m i j p w q)).erase =
      Receive.install s.erase m i j p w := by
  have lab : (fun k => (extend X W).act (a := s.frame) (b := s.frame) (X.id s.frame) (s.label k))
      = s.label := funext fun _ => Frames.act_id _ _
  have fact : (draft s m i j p w q).facts (extend X _) s =
      s.facts ++ [((.inr p.before,s.label i),q)] := by
    change s.facts.map (fun x => (((extend X W).act ((extend X W).id s.frame) x.1.1,
      (extend X W).act ((extend X W).id s.frame) x.1.2), x.2)) ++ _ = _
    simp [Frames.act_id,draft]
  simp only [publish,Snapshot.erase,fact]
  simp only [draft,List.map_append,lab]
  cases m <;> rfl

theorem correspondence (t : State (Term Tm W) O) :
    (∃ u, ((language m O A permit q weight).execution (extend X _)).Moves s u ∧ u.erase = t) ↔
      (Receive.execution A permit O m).Moves s.erase t := by
  rw [Receive.moves_iff]
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨_,⟨a,b⟩,z,y,ok,rfl⟩ := (moves ..).mp h
    obtain ⟨⟨r,v⟩,bound,z',⟨sol,rfl⟩,rfl⟩ := y
    have read : receive.Yields (Receive.readAt s.erase m) (a,b) (r,v) := bound
    have live := ((Receive.binds ..).mp read).1
    have yes : Receive.Ready s.erase m a b r v :=
      ⟨sol,read,(legal s m a b r v q live).mp ok⟩
    obtain ⟨eq,_,allowed⟩ := (Receive.ready_iff ..).mp yes
    exact ⟨r,a,b,eq,allowed,((erased s m a b r v q).trans (Receive.install_eq _ _ _ _ _ _ yes)).symm⟩
  · rintro ⟨r,a,b,eq,ok,rfl⟩
    have yes := (Receive.ready_iff s.erase m a b r r.after).mpr ⟨eq,rfl,ok⟩
    have live := ((Receive.binds ..).mp yes.2.1).1
    refine ⟨_,(moves ..).mpr ?_, (erased s m a b r r.after q).trans
      (Receive.install_eq _ _ _ _ _ _ yes)⟩
    exact ⟨PUnit.unit,(a,b),_,⟨(r,r.after),yes.2.1,_,⟨yes.1,rfl⟩,rfl⟩,
      (legal s m a b r r.after q live).mpr yes.2.2,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.WorldStep
