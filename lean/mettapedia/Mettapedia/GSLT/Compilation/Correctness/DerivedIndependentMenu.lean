module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentFactorization
public import Mathlib.Data.List.Sections

/-!
# Selecting and replaying independent proofs

An index refers to a particular attempted image, including the
positions of earlier attempts which were refused. Equal blocks from
different choices retain different indices.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- A local checker may decline an individual interpretation. These
positions remain in the menu so the surviving answers retain their
original addresses. A finite program can compute this list from
the entire event, including its scope and ordered premise proofs. -/
abbrev Menu (f : State A → State B) := (e : Firing A) → List (Option (Output f e))

namespace Menu

variable (m : Menu f)

def permits : Policy f := fun r => some r.output ∈ m r.input

def atIndex (e : Firing A) (i : ℕ) := ((m e)[i]?).join

theorem atIndex_iff (e : Firing A) (i : ℕ) (b : Output f e) :
    atIndex m e i = some b ↔ (m e)[i]? = some (some b) := by
  unfold atIndex
  cases (m e)[i]? with
  | none => simp
  | some a => simp

theorem offered (e : Firing A) (b : Output f e) :
    permits m ⟨e,b⟩ ↔ ∃ i, atIndex m e i = some b := by
  simp only [permits,atIndex_iff,List.mem_iff_getElem?]

def indices (e : Firing A) : List ℕ :=
  (List.range (m e).length).filter fun i => (atIndex m e i).isSome

theorem index_iff (e : Firing A) (i : ℕ) :
    i ∈ indices m e ↔ ∃ b, atIndex m e i = some b := by
  rw [indices,List.mem_filter,List.mem_range,Option.isSome_iff_exists]
  exact ⟨And.right,fun ⟨b,h⟩ => ⟨List.getElem?_eq_some_iff.mp
    ((atIndex_iff ..).mp h) |>.choose,_,h⟩⟩

theorem distinct (e : Firing A) : (indices m e).Nodup :=
  List.nodup_range.filter _

/-- All vectors of permitted choices, with no extensional comparison of
the receiving terms or of the two derivations at distinct indices. -/
def choices (es : List (Firing A)) : List (List ℕ) :=
  (es.map (indices m)).sections

theorem unique (es : List (Firing A)) : (choices m es).Nodup := by
  induction es with
  | nil => exact List.nodup_singleton _
  | cons e es ih =>
    rw [choices,List.map_cons,List.sections]
    refine List.nodup_flatMap.mpr ⟨fun tail _ => (distinct m e).map ?_,?_⟩
    · exact fun a b eq => (List.cons.inj eq).1
    · refine ih.imp ?_
      intro a b ne xs x y
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
      obtain ⟨_,_,eq⟩ := List.mem_map.mp y
      exact ne (List.cons.inj eq).2.symm

private theorem fixed_length {α β : Type} (xs : List α) (g : α → List β)
    (n : ℕ) (h : ∀ a, (g a).length = n) :
    (xs.flatMap g).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons,List.length_append,ih,h,List.length_cons,Nat.mul_succ]
                    omega

theorem count (es : List (Firing A)) :
    (choices m es).length = (es.map fun e => (indices m e).length).prod := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [choices,List.map_cons,List.sections,fixed_length (es.map (indices m)).sections
      (fun tail => (indices m e).map (fun i => i :: tail)) (indices m e).length
      (fun _ => List.length_map _),List.map_cons,List.prod_cons]
    exact congrArg ((indices m e).length * ·) ih

def rows : List (Firing A) → List ℕ → Option (List (Row f))
  | [],[] => some []
  | e::es,i::is => do
    let b ← atIndex m e i
    return ⟨e,b⟩ :: (← rows es is)
  | _,_ => none

theorem rows_iff (es : List (Firing A)) (is : List ℕ) :
    is ∈ choices m es ↔ ∃ rs, rows m es is = some rs := by
  rw [choices,List.mem_sections]
  induction es generalizing is with
  | nil => cases is <;> simp [rows]
  | cons e es ih =>
    cases is with
    | nil => simp [rows]
    | cons i is =>
      rw [List.map_cons,List.forall₂_cons,index_iff,ih,rows]
      cases atIndex m e i <;> cases rows m es is <;> simp

theorem valid {es : List (Firing A)} {is : List ℕ} {rs : List (Row f)}
    (compiled : rows m es is = some rs) :
    source rs = es.map Subtype.val ∧ ∀ r ∈ rs, permits m r := by
  induction es generalizing is rs with
  | nil => cases is <;> cases compiled; exact ⟨rfl,by simp⟩
  | cons e es ih =>
    cases is with
    | nil => cases compiled
    | cons i is =>
      simp only [rows,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at compiled
      obtain ⟨b,hit,rs,run,rfl⟩ := compiled
      obtain ⟨src,ok⟩ := ih run
      exact ⟨congrArg (e.val :: ·) src,(List.forall_mem_cons ..).mpr
        ⟨(offered ..).mpr ⟨i,hit⟩,ok⟩⟩

theorem complete {es : List (Firing A)} {rs : List (Row f)}
    (src : source rs = es.map Subtype.val) (yes : ∀ r ∈ rs, permits m r) :
    ∃ is, rows m es is = some rs := by
  induction rs generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨[],rfl⟩
    | cons => cases src
  | cons r rs ih =>
    cases es with
    | nil => cases src
    | cons e es =>
      rcases r with ⟨i,b⟩
      obtain ⟨eq,tail⟩ := List.cons.inj src
      have same : i = e := Subtype.ext eq
      subst i
      obtain ⟨k,hit⟩ := (offered ..).mp (yes _ List.mem_cons_self)
      obtain ⟨is,done⟩ := ih tail (fun v mem => yes v (List.mem_cons_of_mem _ mem))
      exact ⟨k :: is,by rw [rows,hit,done];rfl⟩

end Menu

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
