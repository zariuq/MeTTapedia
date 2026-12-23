module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentPost

/-!
# Replay a list of explicit keys without first listing other answers

A reader consumes one key per source event. It can fail. The
completeness statement is relative to the particular reader, and
makes no assumption of finiteness of the type of keys.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- A key may be a typed proof, an equation certificate, an entire
schedule, or any combination. Only the chosen key is examined. -/
abbrev Reader (f : State A → State B) (κ : Type) :=
  (e : Firing A) → κ → Option (Output f e)

namespace Reader

variable {κ : Type} (r : Reader f κ)

def permits : Policy f := fun row => ∃ k, r row.input k = some row.output

def consume {x y : State A} (ks : List κ) (e : Firing A) (ends : Edge A x y e) :
    Option (List κ × Block B (f x) (f y)) :=
  match ks with
  | [] => none
  | k :: tail => (r e k).map fun b => (tail,aligned ⟨e,b⟩ e ends rfl)

def controller : Controller A B f where
  Memory := List κ
  initial := []
  read := consume r

/-- An empty reply to a key is a refusal. A trailing key is a refusal
too, even if the whole program already ran. -/
def play (p : History A) (ks : List κ) : Option (History B) :=
  ((controller r).carry ks p.block).bind fun data =>
    match data.1 with
    | [] => some ⟨_,_,data.2⟩
    | _::_ => none

def reads (k : κ) (row : Row f) := r row.input k = some row.output

theorem consumed (ks : List κ) (rows : List (Row f)) :
    Follows (controller r) ks rows [] ↔ List.Forall₂ (reads r) ks rows := by
  induction rows generalizing ks with
  | nil => cases ks <;> simp [Follows,controller]
  | cons row rows ih =>
    cases ks with
    | nil =>
      constructor
      · rintro ⟨_,hit,_⟩;contradiction
      · intro h;cases h
    | cons k ks =>
      rw [List.forall₂_cons,← ih]
      constructor
      · rintro ⟨u,first,more⟩
        change (r row.input k).map (fun b => (ks,b)) = some (u,row.output) at first
        obtain ⟨b,ok,same⟩ := Option.map_eq_some_iff.mp first
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        exact ⟨ok,more⟩
      · rintro ⟨yes,more⟩
        exact ⟨ks,Option.map_eq_some_iff.mpr ⟨_,yes,rfl⟩,more⟩

theorem played (p : History A) (ks : List κ) (q : History B) :
    play r p ks = some q ↔
      ∃ rs, Segments p q rs ∧ List.Forall₂ (reads r) ks rs := by
  constructor
  · intro step
    obtain ⟨⟨tail,b⟩,found,yes⟩ := Option.bind_eq_some_iff.mp step
    change List κ at tail
    cases tail with
    | cons => contradiction
    | nil =>
      cases yes
      have carried := ((controller r).carry_iff ..).mp found
      have written := (Live.substitute_iff (controller r) p.block.val ks [] _).mpr
        ⟨_,carried,rfl⟩
      obtain ⟨rs,legal,left,right⟩ := (record ..).mp written
      exact ⟨rs,⟨rfl,rfl,left,right⟩,(consumed ..).mp legal⟩
  · rintro ⟨rs,⟨_,_,old,new⟩,each⟩
    have written := (record ..).mpr ⟨_,(consumed ..).mpr each,old,new⟩
    obtain ⟨trace,walk,content⟩ :=
      (Live.substitute_iff (controller r) p.block.val ks [] _).mp written
    let b : Block B (f p.start) (f p.finish) :=
      ⟨trace,lt_of_lt_of_le p.block.property ((controller r).grows walk)⟩
    have hit := ((controller r).carry_iff ks [] p.block b).mpr walk
    have eq := same_history ⟨_,_,b⟩ q content
    exact Option.bind_eq_some_iff.mpr ⟨_,hit,congrArg some eq⟩

theorem possible (rs : List (Row f)) :
    (∃ ks, List.Forall₂ (reads r) ks rs) ↔ ∀ row ∈ rs, permits r row := by
  induction rs with
  | nil => exact ⟨fun _ _ h => (List.not_mem_nil h).elim,fun _ => ⟨[],.nil⟩⟩
  | cons row rs ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨ks,hit⟩
      cases hit with
      | @cons k _ ks _ h more => exact ⟨⟨k,h⟩,ks,more⟩
    · rintro ⟨⟨k,read⟩,ks,rest⟩
      exact ⟨k::ks,.cons read rest⟩

theorem exact (p : History A) (q : History B) :
    (∃ ks, play r p ks = some q) ↔ policy (permits r) p q := by
  simp only [played,words]
  rw [exists_comm]
  exact exists_congr fun rs => by rw [exists_and_left,possible]

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
