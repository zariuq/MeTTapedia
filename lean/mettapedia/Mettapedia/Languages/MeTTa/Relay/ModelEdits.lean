module

public import Mettapedia.Languages.MeTTa.Relay.GradualModels
public import Mettapedia.Languages.MeTTa.Relay.ClauseRevision

/-!
# Transporting partial model evidence through a theory edit

Two equal clauses may have different histories. An edit gives a partial
matching between occurrences. Positive evidence travels backward along
the lookup of each new row in the old study. Negative evidence travels
forward from one old row. Neither rule equates duplicates or assigns a
previous verdict to a new obligation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ModelEdits

open Mettapedia.Logic.LP ClauseModels
open AllResults PartialInterpretation TableRequests GradualModels

variable {α : Type} {xs ys zs : List α}

structure Edit (xs ys : List α) where
  send : Fin xs.length → Option (Fin ys.length)
  find : Fin ys.length → Option (Fin xs.length)
  paired : ∀ i j, send i = some j ↔ find j = some i
  same : ∀ i j, send i = some j → xs.get i = ys.get j

namespace Edit

theorem distinct (e : Edit xs ys) {i j k} (a : e.send i = some k) (b : e.send j = some k) :
    i = j :=
  Option.some.inj (((e.paired i k).mp a).symm.trans ((e.paired j k).mp b))

/-- The same address map also supplies the agreement premise for
the shared refutation article. -/
def link (e : Edit xs ys) : ClauseArticle.Revision.Link :=
  fun i => if h : i < xs.length then (e.send ⟨i,h⟩).map Fin.val else none

theorem agreement (e : Edit xs ys) : ClauseArticle.Revision.Agrees xs ys e.link := by
  intro i j h
  unfold link at h
  split at h
  next inRange =>
    obtain ⟨k,sent,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,List.getElem?_eq_getElem inRange,
      (List.getElem?_eq_getElem k.isLt).trans (congrArg some (e.same _ _ sent).symm)⟩
  next => contradiction

def followedBy (e : Edit xs ys) (d : Edit ys zs) : Edit xs zs where
  send i := (e.send i).bind d.send
  find k := (d.find k).bind e.find
  paired := by
    intro i k
    simp only [Option.bind_eq_some_iff,e.paired,d.paired]
    exact exists_congr fun _ => and_comm
  same := by
    intro i k h
    obtain ⟨j,l,r⟩ := Option.bind_eq_some_iff.mp h
    exact (e.same _ _ l).trans (d.same _ _ r)

variable {F : α → Type}

def move {a b : α} (eq : a = b) (x : F a) : F b := eq ▸ x

theorem twice {a b c : α} (ab : a = b) (bc : b = c) (x : F a) :
    move bc (move ab x) = move (ab.trans bc) x := by
  subst b c
  rfl

/-- The data in a row can depend on that very clause, including
its tuple of argument types and the positions of all its literals. -/
theorem initial_move (initial : ∀ c, F c) {a b} (eq : a = b) : move eq (initial a) = initial b := by
  subst b; rfl

def transport (e : Edit xs ys) (initial : ∀ c, F c) (data : ∀ i, F (xs.get i))
    (j : Fin ys.length) : F (ys.get j) :=
  match h : e.find j with
  | none => initial _
  | some i => move (e.same i j ((e.paired i j).mpr h)) (data i)

theorem arrived (e : Edit xs ys) (initial : ∀ c, F c) (data : ∀ i, F (xs.get i))
    (i j) (h : e.send i = some j) :
    e.transport initial data j = move (e.same i j h) (data i) := by
  have has := (e.paired i j).mp h
  unfold transport
  split
  next eq => simp [has] at eq
  next k other =>
    obtain rfl := Option.some.inj (has.symm.trans other)
    rfl

theorem untouched (e : Edit xs ys) (initial : ∀ c, F c) (data : ∀ i, F (xs.get i))
    (j) (h : e.find j = none) :
    e.transport initial data j = initial _ := by
  unfold transport
  split
  · rfl
  next _ eq => simp [h] at eq

theorem through (e : Edit xs ys) (d : Edit ys zs)
    (initial : ∀ c, F c) (data : ∀ i, F (xs.get i)) :
    d.transport initial (e.transport initial data) =
      (e.followedBy d).transport initial data := by
  funext k
  cases h : d.find k with
  | none =>
    rw [d.untouched _ _ _ h, (e.followedBy d).untouched _ _ _ (by simp [followedBy,h])]
  | some j =>
    have r := (d.paired j k).mpr h
    rw [d.arrived _ _ _ _ r]
    cases g : e.find j with
    | none =>
      rw [e.untouched _ _ _ g, (e.followedBy d).untouched _ _ _ (by simp [followedBy,h,g])]
      exact initial_move initial _
    | some i =>
      have l := (e.paired i j).mpr g
      have route : (e.followedBy d).send i = some k := by simp [followedBy,l,r]
      rw [e.arrived _ _ _ _ l, (e.followedBy d).arrived _ _ _ _ route, twice]

def single (e : Edit xs ys) (item : Σ i, F (xs.get i)) : Option (Σ j, F (ys.get j)) :=
  match h : e.send item.1 with
  | none => none
  | some j => some ⟨j,move (e.same _ _ h) item.2⟩

theorem single_iff (e : Edit xs ys) (item : Σ i, F (xs.get i)) :
    (e.single item).isSome = true ↔ (e.send item.1).isSome = true := by
  unfold single
  split <;> simp_all

theorem single_sent (e : Edit xs ys) (item : Σ i, F (xs.get i))
    {j} (h : e.send item.1 = some j) :
    e.single item = some ⟨j,move (e.same _ _ h) item.2⟩ := by
  unfold single
  split
  next eq => simp [h] at eq
  next k other =>
    obtain rfl := Option.some.inj (h.symm.trans other)
    rfl

theorem single_dropped (e : Edit xs ys) (item : Σ i, F (xs.get i))
    (h : e.send item.1 = none) : e.single item = none := by
  unfold single
  split
  · rfl
  next _ eq => simp [h] at eq

theorem single_through (e : Edit xs ys) (d : Edit ys zs) (item : Σ i, F (xs.get i)) :
    (e.single item).bind (d.single (F := F)) = (e.followedBy d).single item := by
  cases h : e.send item.1 with
  | none =>
    rw [e.single_dropped _ h,(e.followedBy d).single_dropped _ (by simp [followedBy,h])]
    rfl
  | some j =>
    rw [e.single_sent _ h]
    change d.single (F := F) ⟨j,move (e.same _ _ h) item.2⟩ = _
    cases g : d.send j with
    | none =>
      rw [d.single_dropped _ g,(e.followedBy d).single_dropped _ (by simp [followedBy,h,g])]
    | some k =>
      have sent : (e.followedBy d).send item.1 = some k := by simp [followedBy,h,g]
      rw [d.single_sent _ g, (e.followedBy d).single_sent _ sent]
      simp only [twice]

end Edit


variable {σ : TableRequests.Signature} [DecidableEq σ.vars] {n : ℕ}
  {pos : 0 < n} {cs ds es : Problem σ} {w : Partial σ n}

abbrev Hints (pos : 0 < n) (w : Partial σ n) (c : GradualModels.Row σ) :=
  (a : Valuation n c) → Option (Supports pos w c a)

abbrev Positive (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) :=
  (i : Fin cs.length) → Hints pos w (cs.get i)

def Positive.transfer (e : Edit cs ds) (rows : Positive pos cs w) : Positive pos ds w :=
  e.transport (F := Hints pos w) (fun _ _ => none) rows

theorem positive_through (e : Edit cs ds) (d : Edit ds es) (rows : Positive pos cs w) :
    Positive.transfer d (Positive.transfer e rows) = Positive.transfer (e.followedBy d) rows :=
  Edit.through (F := Hints pos w) e d (fun _ _ => none) rows

def record (proof : Affirm pos cs w) : Positive pos cs w :=
  fun i a => some (proof i a)

def Ready (rows : Positive pos cs w) : Prop :=
  ∀ i a, (rows i a).isSome = true

def restore (rows : Positive pos cs w) (ok : Ready rows) : Affirm pos cs w :=
  fun i a => (rows i a).get (ok i a)

theorem retained (e : Edit cs ds) (rows : Positive pos cs w)
    (i j) (sent : e.send i = some j) :
    Positive.transfer e rows j = Edit.move (F := Hints pos w) (e.same _ _ sent) (rows i) :=
  Edit.arrived (F := Hints pos w) e (fun _ _ => none) rows i j sent

theorem ready_iff (e : Edit cs ds) (proof : Affirm pos cs w) :
    Ready (Positive.transfer e (record proof)) ↔ ∀ j, (e.find j).isSome = true := by
  constructor
  · intro ready j
    cases h : e.find j with
    | none =>
      have denied := ready j (fun _ => ⟨0,pos⟩)
      rw [Positive.transfer, e.untouched _ _ _ h] at denied
      contradiction
    | some i => rfl
  · intro all j
    obtain ⟨i,found⟩ := Option.isSome_iff_exists.mp (all j)
    rw [retained e _ i j ((e.paired i j).mpr found)]
    have transport (a b : GradualModels.Row σ) (eq : a = b)
        (old : (v : Valuation n a) → Supports pos w a v) :
        ∀ v, (Edit.move (F := Hints pos w) eq (fun v => some (old v)) v).isSome = true := by
      subst b
      intro
      rfl
    exact transport _ _ _ (proof i)

abbrev Failure (pos : 0 < n) (w : Partial σ n) (c : GradualModels.Row σ) :=
  Σ a : Valuation n c, PLift (∀ i, Returns w (request pos c a i) false)

def counter :
    Against pos cs w ≃ Σ i : Fin cs.length, Failure pos w (cs.get i) where
  toFun h := ⟨h.row,h.args,⟨h.defeat⟩⟩
  invFun x := ⟨x.1,x.2.1,x.2.2.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

def negative (e : Edit cs ds) (proof : Against pos cs w) : Option (Against pos ds w) :=
  (e.single (F := Failure pos w) (counter proof)).map counter.symm

theorem negative_iff (e : Edit cs ds) (proof : Against pos cs w) :
    (negative e proof).isSome = true ↔ (e.send proof.row).isSome = true := by
  rw [negative,Option.isSome_map]
  exact e.single_iff (F := Failure pos w) (counter proof)

theorem negative_through (e : Edit cs ds) (d : Edit ds es) (proof : Against pos cs w) :
    (negative e proof).bind (negative d) = negative (e.followedBy d) proof := by
  unfold negative
  rw [← Edit.single_through]
  cases e.single (F := Failure pos w) (counter proof) with
  | none => rfl
  | some x => simp

end Mettapedia.Languages.MeTTa.Relay.ModelEdits
