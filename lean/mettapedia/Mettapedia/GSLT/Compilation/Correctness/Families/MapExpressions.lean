module

public import Mettapedia.GSLT.Compilation.Correctness.Families.IndexedReadings

/-!
# Independent indices inside one family expression

An outer index can choose a map whose cone uses several different
positions of an arrow listing. A law can in turn be supplied at a
different index. Expose one field at a time in its own lexical
environment. Looking up the second arrow does not change the first
one or the choice of outer map.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Cospan

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value Closure
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FamilySyntax (Value Row)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

/-- A field either has an immediate value or is still under the
definitions of its source file. -/
inductive Field
  | data (value : Atom)
  | written (file : String) (term : Closure)

namespace Field

def value : Field → Decode Atom
  | .data a => .ok a
  | .written file c => c.constant file

def sample (i : Nat) : Field → Decode Atom
  | .data a => .ok a
  | .written file c => c.sample file i

/-- The previous accumulator is closed before the next counter is
introduced. If the two binders share a spelling, the inner one wins. -/
def unroll (index acc : String) (body : Value) (base : Closure) : Nat → Closure
  | 0 => base
  | n+1 =>
    let prior := unroll index acc body base n
    let store := Row.define acc prior.value :: prior.before
    let rows := if index = acc then store else Row.define index (.nat n) :: store
    Closure.mk rows body

/-- A bound on unfolding is a search parameter. In particular it is
independent of the index of the arrow or the law being requested. -/
def expose (file : String) : Nat → Closure → Decode Closure
  | 0,_ => .error "a higher rank is needed to expose this record"
  | k+1,t => do
    let c := t.resolved
    match c.value with
    | .node "select" [n,x,y] =>
      let i ← SourceOperands.natural (← (Closure.mk c.before n).constant file)
      expose file k ⟨c.before,if i = 0 then x else y⟩
    | .node "iter" [n,v,.abs x (.abs a body)] =>
      let i ← SourceOperands.natural (← (Closure.mk c.before n).constant file)
      expose file k (unroll x a body ⟨c.before,v⟩ i)
    | _ => return c

/-- Entering a supplier binds its index once. Its fields keep any
other suppliers as functions until their own positions are requested. -/
def view (k i : Nat) : Field → Decode (String × List Field)
  | .data (.expression (.symbol tag :: xs)) => .ok (tag,xs.map .data)
  | .data _ => .error "expected a family record"
  | .written file t => do
    let c ← expose file k t
    match c.value with
    | .node tag xs => return (tag,xs.map fun x => .written file ⟨c.before,x⟩)
    | .each name body =>
      return ("offered",[.data (number i),.written file ⟨.define name (.nat i) :: c.before,body⟩])
    | _ => throw "expected a family record or indexed supply"

def offered (i : Nat) (a : Field) : Decode Atom := do
  let .expression [.symbol "offered",k,e] ← a.sample i
    | throw "expected one entry of an indexed supply"
  unless (← SourceOperands.natural k) == i do throw "the sample does not supply the selected index"
  return e

def rows (a : Field) (i : Nat) : Decode Atom := do
  let raw ← a.sample i
  if let .expression [.symbol "offered",k,e] := raw then
    unless (← SourceOperands.natural k) == i do throw "the sample does not supply the selected index"
    return e
  Form.rowAt i raw

/-- Resolving a reference follows the defining environment, even
when some other definition is unavailable at this index. -/
theorem resolution (c : Closure) (file : String) (i : Nat) :
    c.resolved.sample file i = c.sample file i := by
  obtain ⟨rows,v⟩ := c
  induction rows generalizing v with
  | nil => cases v <;> rfl
  | cons row rest ih =>
    cases v with
    | ref x =>
      cases row with
      | ask => exact ih _
      | define y u =>
        simp only [Closure.resolved,Closure.sample,resolve,evaluate,at_definition]
        split
        · subst x
          simpa only [Closure.resolved,Closure.sample,beq_self_eq_true,↓reduceIte] using ih u
        · rename_i other
          simpa only [Closure.resolved,Closure.sample,evaluate,beq_false_of_ne other,
            Bool.false_eq_true,↓reduceIte] using ih (.ref x)
    | _ => cases row <;> rfl

variable (file : String) (i : Nat) (index acc : String) (body : Value) (base : Closure)

theorem outside_loop (n : Nat) (name : String) (one : name ≠ index) (two : name ≠ acc) :
    Values.read (definitions file i true (unroll index acc body base n).before) name =
      Values.read (definitions file i true base.before) name := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unroll]
    split <;> simp only [at_definition,beq_false_of_ne one,beq_false_of_ne two,
      Bool.false_eq_true,↓reduceIte,ih]

/-- Source iteration and lexical exposure bind the same two values.
In particular, a counter hidden by the accumulator cannot be read. -/
theorem unroll_step {n : Nat} {state : Atom}
    (seen : (unroll index acc body base n).sample file i = .ok state) :
    Values.Extension i
      (Values.push (Values.push (definitions file i true base.before) index (number n)) acc state)
      i (definitions file i true (unroll index acc body base (n+1)).before) := by
  refine ⟨fun name => ?_,fun _ => ⟨available ..,rfl⟩,rfl⟩
  suffices Values.read
      (Values.push (Values.push (definitions file i true base.before) index (number n)) acc state) name =
        Values.read (definitions file i true (unroll index acc body base (n+1)).before) name
    from fun _ h => this.symm.trans h
  rw [Values.read_push,Values.read_push]
  unfold Closure.sample at seen
  by_cases a : name = acc
  · subst name
    by_cases same : index = acc
    · subst index
      simp [unroll,at_definition,seen]
    · simp [unroll,at_definition,seen,same,Ne.symm same]
  · by_cases b : name = index
    · subst name
      simp [unroll,a,at_definition,evaluate,pure,Except.pure]
    · have before := outside_loop file i index acc body base n name b a
      by_cases same : index = acc <;> simp only [unroll,same,beq_false_of_ne a,
        beq_false_of_ne b,at_definition,Bool.false_eq_true,↓reduceIte] <;> simpa [same] using before.symm

theorem unroll_read {u v : Atom} (first : base.sample file i = .ok u)
    {n : Nat} (done : iterate (fun j a =>
      evaluate file i (Values.push (Values.push (definitions file i true base.before)
        index (number j)) acc a) body) u n = .ok v) :
    (unroll index acc body base n).sample file i = .ok v := by
  induction n generalizing v with
  | zero => cases Except.ok.inj done; exact first
  | succ n ih =>
    obtain ⟨a,prior,result⟩ := bind_ok done
    exact Values.extension file body (unroll_step file i index acc body base (ih prior)) _ result

/-- Exposing records preserves every defined sample. At a selection
only the chosen branch needs a value. -/
theorem exposes {n : Nat} {c d : Closure} {x : Atom}
    (seen : expose file n c = .ok d) (value : c.sample file i = .ok x) :
    d.sample file i = .ok x := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have valid := (resolution c file i).trans value
    rw [expose] at seen
    generalize c.resolved = e at valid seen
    obtain ⟨env,v⟩ := e
    dsimp only at seen
    split at seen
    · rename_i count first later
      obtain ⟨a,choice,seen⟩ := bind_ok seen
      obtain ⟨k,size,seen⟩ := bind_ok seen
      apply ih seen
      have read := Closure.sample_of_constant choice i
      unfold Closure.sample at valid read ⊢
      dsimp only at valid read ⊢
      rw [evaluate,read] at valid
      simp only [bind,Except.bind,size] at valid
      by_cases point : k = 0 <;> simpa only [point,↓reduceIte] using valid
    · rename_i count start idx name loopBody
      obtain ⟨a,choice,seen⟩ := bind_ok seen
      obtain ⟨k,size,seen⟩ := bind_ok seen
      apply ih seen
      have read := Closure.sample_of_constant choice i
      unfold Closure.sample at valid read
      dsimp only at valid read
      rw [evaluate,read] at valid
      simp only [bind,Except.bind,size] at valid
      obtain ⟨b,initial,result⟩ := bind_ok valid
      exact unroll_read file i idx name loopBody ⟨env,start⟩ initial result
    · cases Except.ok.inj seen
      exact valid

/-- The selected index is a local definition. An inner supplier
therefore sees the outer index at which the map was selected. -/
theorem bind_index (name : String) (rows : List Row) (x : Value) :
    (Closure.mk rows (.each name x)).sample file i = do
      let a ← (Closure.mk (.define name (.nat i) :: rows) x).sample file i
      return .expression [.symbol "offered",number i,a] := by
  have inserted :
      Values.push (definitions file i true rows) name (number i) =
        definitions file i true (.define name (.nat i) :: rows) := by
    have active : (definitions file i true rows).active = true := available ..
    rw [definitions]
    simp only [evaluate,pure,Except.pure]
    change Deferred.mk _ _ = Deferred.mk _ _
    rw [active]
  unfold Closure.sample
  dsimp only
  rw [evaluate,available,inserted]
  rfl

#print axioms exposes
#print axioms bind_index

#print axioms resolution
#print axioms unroll_read

end Field

end Mettapedia.GSLT.FamilyInterpretation.Cospan
