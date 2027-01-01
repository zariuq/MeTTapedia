module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Read

/-!
# Opening a record under a lexical binder

The compound branch binds the record position, computed only once.
With two nontrivial arms a test can materialize one Boolean and name
the alternative only once. The position itself may be computed before
the tag test. The first memory read remains guarded by that test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

variable {α : Type} {h : Heap} {x : Payload} {p n : Nat} {w : Word}

def fetch (h : Heap) (place : Word) (i : Nat) : Option Word :=
  let loc := (place + BitVec.ofNat 64 i).toNat
  if loc < h.used then some (h.cells loc) else none

/-- The immediate form has a single handoff branch. -/
def only (h : Heap) (w : Word) (n : Nat) (k : Word → Option α) : Option α :=
  if tag w = 3 then
    let pos := index w
    do
      let len ← fetch h pos 0
      if len = BitVec.ofNat 64 n then k pos else none
  else none

/-- A nontrivial alternative is named only at the final decision. -/
def either (h : Heap) (w : Word) (n : Nat) (yes : Word → Option α) (no : Option α) :
    Option α := do
  let pos := index w
  let pass ← if tag w = 3 then do
      let len ← fetch h pos 0
      pure (if len = BitVec.ofNat 64 n then (1 : Word) else 0)
    else some 0
  if pass = 0 then no else yes pos

theorem materializes (h : Heap) (w : Word) (n : Nat) (yes : Word → Option α)
    (no : Option α) :
    either h w n yes no =
      (test h w (.tuple n)).bind (fun ok => if ok then yes (index w) else no) := by
  change _ = (if tag w = 3 then (fetch h (index w) 0).map
    (· == BitVec.ofNat 64 n) else some false).bind _
  unfold either
  by_cases compound : tag w = 3
  · simp only [compound,↓reduceIte]
    cases fetch h (index w) 0 with
    | none => rfl
    | some size =>
      by_cases good : size = BitVec.ofNat 64 n
      · subst size; simp
      · simp [good]
  · simp only [ite_eq_right compound];rfl

theorem handoff_only (h : Heap) (w : Word) (n : Nat) (k : Word → Option α) :
    only h w n k = either h w n k none := by
  unfold only either
  by_cases compound : tag w = 3
  · simp only [compound,↓reduceIte]
    cases fetch h (index w) 0 with
    | none => rfl
    | some size =>
      by_cases good : size = BitVec.ofNat 64 n
      · subst size; simp
      · simp [good]
  · simp only [ite_eq_right compound];rfl

theorem opens (encoded : Holds h w x) (fit : n < 2^64) (yes : Word → Option α)
    (no : Option α) :
    either h w n yes no =
      if agrees x (.tuple n) then yes (index w) else no := by
  rw [materializes,encoded.test_eq (.tuple n) fit]
  rfl

theorem input_of_yes (encoded : Holds h w x) (fit : n < 2^64)
    (hit : agrees x (.tuple n) = true) :
    ∃ xs, x = .tuple xs ∧ xs.length = n ∧ Row h (index w).toNat n ∧
      ∀ i : Fin xs.length, ∃ v, fetch h (index w) (i.val+1) = some v ∧ Holds h v (xs.get i) := by
  have yes : test h w (.tuple n) = some true := by rw [encoded.test_eq (.tuple n) fit,hit]
  obtain ⟨p,xs,rfl,rfl,rfl,row,parts⟩ := encoded.seen fit yes
  exact ⟨xs,rfl,rfl,by rw [ptr_index row.base];exact row,fun i => ⟨_,row.child i,parts i⟩⟩

/-- A constructor adds a head constraint to a tuple constraint. -/
def headed (h : Heap) (w : Word) (name : BitVec 32) (arity : Nat) : Option Bool :=
  either h w (arity+1) (fun pos => do
    let first ← fetch h pos 1
    test h first (.is (.name name))) (some false)

theorem headed_iff (encoded : Holds h w x) (name : BitVec 32) (fit : n+1 < 2^64) :
    headed h w name n = some true ↔
      ∃ xs, x = .tuple (.atom (.name name) :: xs) ∧ xs.length = n := by
  rw [headed,opens encoded fit]
  split
  · rename_i hit
    obtain ⟨xs,rfl,len,_,parts⟩ := input_of_yes encoded fit hit
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨first,read,hfirst⟩ := parts ⟨0,by simp⟩
      change fetch h (index w) 1 = some first at read
      change Holds h first a at hfirst
      change (fetch h (index w) 1).bind _ = some true ↔ _
      rw [read,Option.bind_some,test]
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp [hfirst.literal,len]
  · rename_i miss
    refine iff_of_false (by decide) ?_
    rintro ⟨xs,rfl,rfl⟩
    exact miss (by simp [agrees])

theorem wrong_tag (a : Literal) (h : Heap) (n : Nat) (k : Word → Option α)
    (no : Option α) : either h a.word n k no = no := by
  rw [materializes,test,ite_eq_right (native a).1]
  rfl

end Mettapedia.Machines.TIsa.EquationCompiler.Records
