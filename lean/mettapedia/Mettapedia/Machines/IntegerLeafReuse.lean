module

public import Mettapedia.GSLT.Dynamics.RegionReuse
public import Mettapedia.Machines.PeTTaLeafEquality
public import Std.Data.String.ToInt
public import Std.Data.String.ToNat

/-!
# Integer observations at an immutable term boundary

A normalized decimal payload can answer equality and publication queries
without constructing a binary integer. Two arithmetic results can instead
be compared without formatting. The representation invariant is sufficient
and necessary for a caller that can ask for both views.

The machine here models exact integers, conversion, and the lifetime of a
single retained value. It makes no claim about the implementation of a C
allocator, a concurrent publication protocol or the intern table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IntegerLeafReuse

open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse (observe)
open PeTTaLeafEquality (valueEq)

/-- Neither an arbitrary input lexeme nor a borrowed storage address is
evidence of a canonical spelling. -/
inductive Leaf where
  | decimal (text : String)
  | binary (number : Int)
  | cached (text : String) (number : Int)

def Represents (n : Int) : Leaf → Prop
  | .decimal text => text = n.repr
  | .binary value => value = n
  | .cached text value => text = n.repr ∧ value = n

def number : Leaf → Option Int
  | .decimal text => text.toInt?
  | .binary value | .cached _ value => some value

def spelling : Leaf → String
  | .binary value => value.repr
  | .decimal text | .cached text _ => text

theorem views {l : Leaf} {n : Int} :
    Represents n l ↔ spelling l = n.repr ∧ number l = some n := by
  cases l with
  | decimal text =>
    exact ⟨fun h => ⟨h,by rw [number, show text = n.repr from h,Int.toInt?_repr]⟩,
      fun h => h.1⟩
  | binary value => simp [Represents,spelling,number,Int.repr_inj]
  | cached text value => simp [Represents,spelling,number]

def ready : Leaf → Option Int
  | .decimal _ => none
  | .binary x | .cached _ x => some x

def equal (l r : Leaf) : Bool :=
  match ready l, ready r with
  | some x, some y => decide (x = y)
  | _, _ => spelling l == spelling r

theorem equal_iff {l r : Leaf} {x y : Int} (a : Represents x l) (b : Represents y r) :
    equal l r = true ↔ x = y := by
  have strings : (spelling l == spelling r) = true ↔ x = y := by
    rw [beq_iff_eq,(views.mp a).1,(views.mp b).1,Int.repr_inj]
  cases l <;> cases r <;> first | exact strings | simp_all [Represents,equal,ready]

theorem numeric_agreement {l r : Leaf} {x y : Int} (a : Represents x l) (b : Represents y r) :
    equal l r = valueEq (.int x) (.int y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equal_iff a b,PeTTaLeafEquality.valueEq,decide_eq_true_eq]

/-- Access to the numeric value fills a missing view. The optional result
makes malformed storage observable. -/
def force : Leaf → Option Leaf
  | .decimal text => text.toInt?.map (.cached text)
  | other => some other

/-- After an epoch ends, the copy owns just the canonical spelling. -/
def reload (l : Leaf) : Leaf := .decimal (spelling l)

theorem force_valid {l : Leaf} {n : Int} (h : Represents n l) :
    ∃ r, force l = some r ∧ Represents n r ∧ force r = some r := by
  cases l with
  | decimal text =>
    obtain rfl : text = n.repr := h
    exact ⟨.cached n.repr n,by simp [force,Int.toInt?_repr],⟨rfl,rfl⟩,rfl⟩
  | binary _ | cached _ _ => exact ⟨_,rfl,h,rfl⟩

theorem reload_valid {l : Leaf} {n : Int} (h : Represents n l) :
    Represents n (reload l) := (views.mp h).1

theorem copy_then_force {l : Leaf} {n : Int} (h : Represents n l) :
    (force (reload l)).bind number = some n ∧
    (force (reload l)).map spelling = some (spelling l) := by
  obtain ⟨r, hr, valid, _⟩ := force_valid (reload_valid h)
  simp [hr,(views.mp valid).2,(views.mp valid).1,(views.mp h).1]

inductive Question
  | render
  | arithmetic (f : Int → Int)
  | matchStored (n : Int)

def Reply : Question → Type
  | .render => String
  | .arithmetic _ => Option Int
  | .matchStored _ => Bool

def read (l : Leaf) : (q : Question) → Reply q
  | .render => spelling l
  | .arithmetic f => (number l).map f
  | .matchStored n => equal l (.decimal n.repr)

def spec (n : Int) : (q : Question) → Reply q
  | .render => n.repr
  | .arithmetic f => some (f n)
  | .matchStored y => decide (n = y)

private theorem read_eq {n : Int} {l : Leaf} (h : Represents n l) (q : Question) :
    read l q = spec n q := by
  cases q with
  | render => exact (views.mp h).1
  | arithmetic f =>
    change (number l).map f = some (f n)
    rw [(views.mp h).2]; rfl
  | matchStored y =>
    change equal l (.decimal y.repr) = decide (n = y)
    apply Bool.eq_iff_iff.mpr
    rw [equal_iff h (show Represents y (.decimal y.repr) from rfl),decide_eq_true_eq]

/-- The policy chooses a representation for each integer. A context
can restrict the integers for which that plan is admitted. -/
theorem applicable_iff (choose : Int → Leaf) (cases : Set Int) :
    choose ∈ available (fun p n => read (p n)) spec (observe Reply Set.univ) cases ↔
      ∀ n ∈ cases, Represents n (choose n) := by
  constructor
  · intro valid n hn
    have readNumber : (number (choose n)).map id = some (id n) :=
      valid hn ⟨.arithmetic id,Set.mem_univ _⟩
    exact views.mpr ⟨valid hn ⟨.render,Set.mem_univ _⟩,by simpa using readNumber⟩
  · rintro ok n hn ⟨q,_⟩
    exact read_eq (ok n hn) q

theorem deferred :
    (fun n => Leaf.decimal n.repr) ∈ available (fun p n => read (p n)) spec
      (observe Reply Set.univ) Set.univ :=
  (applicable_iff ..).mpr (fun _ _ => rfl)

/-- A sequential lifetime can include many tests and requests for the
numeric view. Only the first arithmetic request on a decimal needs a parse.
A new decoding has its own lifetime. -/
def needsNumber : Question → Bool
  | .arithmetic _ => true
  | _ => false

def serve (l : Leaf) (q : Question) : Option (Reply q × Leaf × Nat) := do
  let next ← if needsNumber q then force l else some l
  let parses := if needsNumber q && (ready l).isNone then 1 else 0
  return (read next q, next, parses)

def execute : Leaf → List Question → Option (List (Sigma Reply) × Leaf × Nat)
  | l, [] => some ([],l,0)
  | l, q :: rest => do
    let (a,next,work) ← serve l q
    let (answers,last,total) ← execute next rest
    return (⟨q,a⟩ :: answers,last,work+total)

private theorem served {n : Int} {l : Leaf} (h : Represents n l) (q : Question) :
    ∃ next cost, serve l q = some (spec n q,next,cost) ∧ Represents n next ∧
      cost + (ready next).isNone.toNat = (ready l).isNone.toNat := by
  cases wanted : needsNumber q with
  | false =>
    exact ⟨l,0,by simp [serve,wanted,read_eq h],h,by simp⟩
  | true =>
    obtain ⟨r, hr, valid, stable⟩ := force_valid h
    have has : (ready r).isNone = false := by
      cases r with
      | decimal t =>
        simp only [force] at stable
        cases t.toInt? <;> simp_all
      | binary _ | cached _ _ => rfl
    refine ⟨r,(ready l).isNone.toNat,?_,valid,by simp [has]⟩
    simp [serve,wanted,hr,read_eq valid,Bool.toNat]

/-- Every observation is preserved and the total parse count over the
retained value is bounded independently of the number of copies read. -/
theorem one_parse {n : Int} {l : Leaf} (h : Represents n l) (qs : List Question) :
    ∃ last cost,
      execute l qs = some (qs.map (fun q => ⟨q,spec n q⟩),last,cost) ∧
      Represents n last ∧ cost + (ready last).isNone.toNat = (ready l).isNone.toNat ∧
      cost ≤ 1 := by
  induction qs generalizing l with
  | nil => exact ⟨l,0,rfl,h,by simp,by decide⟩
  | cons q qs ih =>
    obtain ⟨next,first,step,valid,balance⟩ := served h q
    obtain ⟨last,rest,done,ok,more,_⟩ := ih valid
    refine ⟨last, first+rest, ?_,ok,by omega,?_⟩
    · simp [execute,step,done]
    · have bound : (ready l).isNone.toNat ≤ 1 := by cases (ready l).isNone <;> decide
      omega

/-- Raw equality of arbitrary spellings would distinguish equal integers.
A stale view can pass a print-only check while arithmetic observes the edit. -/
theorem boundaries :
    let a := Leaf.decimal ("-" ++ (0 : Nat).repr)
    let b := Leaf.decimal (0 : Nat).repr
    let stale := Leaf.cached (0 : Nat).repr 8
    number a = number b ∧ equal a b = false ∧
      spelling stale = spelling b ∧ number stale ≠ number b ∧
      force (.decimal "") = none := by
  dsimp only
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp [number,Nat.toNat?_repr]
  · simp only [equal,ready,spelling,beq_eq_false_iff_ne]
    intro bad
    have length := congrArg String.length bad
    rw [String.length_append] at length
    have step : "-".length = 1 := rfl
    omega
  · simp [number]
  · have empty : "".toInt? = none := by
      rw [String.toInt?_eq_none_iff, ← Bool.not_eq_true,String.isInt_iff]
      simp [String.isNat_iff]
    rw [force,empty]
    rfl

end Mettapedia.Machines.IntegerLeafReuse
