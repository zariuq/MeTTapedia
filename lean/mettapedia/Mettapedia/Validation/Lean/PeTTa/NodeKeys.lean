module

public import Mettapedia.Validation.Lean.PeTTa.Representation

/-!
# Typed keys in the shared node table

The two operands of each constructor can occupy the same numeric slots
as a pair encoding. The constructor and the expected sort of its fields
are needed to justify equality of stored nodes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Intern (Encodes Level Integer SequenceOf Valid Table Grows)

def plainTag (k : String) : Prop :=
  k ≠ "Bound" ∧ k ≠ "Nat" ∧ k ≠ "Sort" ∧ k ≠ "Str" ∧ k ≠ "Const"

inductive Key (m : Table) : Atom → Atom → Prop
  | plain {tag x y} : plainTag tag → Key m (form tag [x,y]) (form tag [x,y])
  | bound (i : Atom) : Key m (form "Bound" [i]) (form "Bound" [i,number 0])
  | nat (n : Atom) : Key m (form "Nat" [n]) (form "Nat" [n,number 0])
  | sort {l i} : Level l → Encodes m l i → Key m (form "Sort" [l]) (form "Sort" [i,number 0])
  | str {xs i} : SequenceOf Integer xs → Encodes m xs i →
      Key m (form "Str" [xs]) (form "Str" [i,number 0])
  | const {ls i} (c : Atom) : SequenceOf Level ls → Encodes m ls i →
      Key m (form "Const" [c,ls]) (form "Const" [c,i])

variable {m q : Table} {x y a b : Atom}

theorem Key.more (h : Key m x a) (step : Grows m q) : Key q x a := by
  cases h with
  | plain good => exact .plain good
  | bound i => exact .bound i
  | nat n => exact .nat n
  | sort level enc => exact .sort level (enc.more step)
  | str list enc => exact .str list (enc.more step)
  | const c list enc => exact .const c list (enc.more step)

theorem Key.comparison (valid : Valid m) (l : Key m x a) (r : Key m y b) :
    a = b ↔ x = y := by
  cases l <;> cases r <;> simp_all [form,plainTag]
  all_goals try grind
  · apply Level.sorted.codes valid <;> assumption
  · apply Intern.Sorted.codes (Intern.Sorted.sequences Integer.sorted) valid <;> assumption
  · intro _
    apply Intern.Sorted.codes (Intern.Sorted.sequences Level.sorted) valid <;> assumption

theorem Key.across (l : Key m x a) (step : Grows m q) (valid : Valid q) (r : Key q y b) :
    a = b ↔ x = y := Key.comparison valid (l.more step) r

theorem Key.empty_control (m : Table) :
    Encodes m (.expression []) (number 0) ∧ Encodes m (number 0) (number 0) ∧
      Atom.expression [] ≠ number 0 :=
  ⟨.empty,.leaf (by simp [number]),by simp [number]⟩

namespace Syntax

def packed (x : String) := form "kernel:number" [.var x]
def keyRows := [
  (form "Bound" [.var "i"],form "Bound" [.var "i",number 0]),
  (form "Nat" [.var "n"],form "Nat" [.var "n",number 0]),
  (form "Sort" [.var "l"],form "Sort" [packed "l",number 0]),
  (form "Str" [.var "codes"],form "Str" [packed "codes",number 0]),
  (form "Const" [.var "c",.var "ls"],form "Const" [.var "c",packed "ls"]),
  (.var "______",.var "form")]

def keyBody := casesOn (.var "form") keyRows

end Syntax

inductive Direct : String → Prop
  | branch (k : Branch) : Direct k.name
  | localAt : Direct "Local"
  | proj : Direct "Proj"

theorem Direct.plain {k : String} (ok : Direct k) : plainTag k := by
  unfold plainTag
  cases ok with
  | branch tag => cases tag <;> decide
  | localAt | proj => decide

inductive Keyable : Atom → Prop
  | plain {tag x y} : Direct tag → Keyable (form tag [x,y])
  | bound (i : Atom) : Keyable (form "Bound" [i])
  | nat (n : Atom) : Keyable (form "Nat" [n])
  | sort {l} : Level l → Keyable (form "Sort" [l])
  | str {xs} : SequenceOf Integer xs → Keyable (form "Str" [xs])
  | const {ls} (c : Atom) : SequenceOf Level ls → Keyable (form "Const" [c,ls])

structure Keys (p : Program) : Prop where
  numbering : Intern.NumberCode p
  entry : Definition p "kernel:key" [.var "form"] Syntax.keyBody
  bound : Serial.callable p "Bound" = false
  nat : Serial.callable p "Nat" = false
  sort : Serial.callable p "Sort" = false
  str : Serial.callable p "Str" = false
  const : Serial.callable p "Const" = false

variable {p : Program} {s t : State}

theorem Keys.run (code : Keys p) (memory : Intern.Holds m s) (typed : Keyable x)
    (call : Invokes p s "kernel:key" [x] t [a]) :
    ∃ q, Intern.Extension m s q t ∧ Key q x a := by
  obtain ⟨_,_,_,_,get,selected,action⟩ := Gives.casesOn (code.entry.unary_var call)
  obtain ⟨rfl,input⟩ := get.lookup (v := x) rfl
  rw [input] at selected
  cases typed with
  | @plain tag x y direct =>
    let f := form tag [x,y]
    have pick : SpaceSemantics.selectCase [("form",f)] f Syntax.keyRows =
        some ([("______",f),("form",f)], Atom.var "form") := by
      cases direct with
      | branch tag => cases tag <;> with_unfolding_all rfl
      | localAt | proj => with_unfolding_all rfl
    rw [pick] at selected
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    obtain ⟨rfl,rfl⟩ := action.lookup (v := f) rfl
    exact ⟨_,.refl memory,.plain direct.plain⟩
  | bound i =>
    with_unfolding_all change some ([("i",i),("form",form "Bound" [i])],
      form "Bound" [.var "i",number 0]) = some (_,_) at selected
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    obtain ⟨_,_,_,arg,z,rfl⟩ := Gives.binary rfl code.bound action
    obtain ⟨rfl,rfl⟩ := arg.lookup (v := i) rfl
    obtain ⟨rfl,rfl⟩ := z.grounded
    exact ⟨_,.refl memory,.bound _⟩
  | nat n =>
    with_unfolding_all change some ([("n",n),("form",form "Nat" [n])],
      form "Nat" [.var "n",number 0]) = some (_,_) at selected
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    obtain ⟨_,_,_,arg,z,rfl⟩ := Gives.binary rfl code.nat action
    obtain ⟨rfl,rfl⟩ := arg.lookup (v := n) rfl
    obtain ⟨rfl,rfl⟩ := z.grounded
    exact ⟨_,.refl memory,.nat _⟩
  | @sort l ok =>
    with_unfolding_all change some ([("l",l),("form",form "Sort" [l])],
      form "Sort" [Syntax.packed "l",number 0]) = some (_,_) at selected
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    obtain ⟨_,_,_,arg,z,rfl⟩ := Gives.binary rfl code.sort action
    obtain ⟨rfl,rfl⟩ := z.grounded
    obtain ⟨q,ext,enc⟩ := code.numbering.encode memory
      (arg.argument code.numbering.dispatch rfl (v := l) rfl)
    exact ⟨q,ext,.sort ok enc⟩
  | @str xs ok =>
    with_unfolding_all change some ([("codes",xs),("form",form "Str" [xs])],
      form "Str" [Syntax.packed "codes",number 0]) = some (_,_) at selected
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    obtain ⟨_,_,_,arg,z,rfl⟩ := Gives.binary rfl code.str action
    obtain ⟨rfl,rfl⟩ := z.grounded
    obtain ⟨q,ext,enc⟩ := code.numbering.encode memory
      (arg.argument code.numbering.dispatch rfl (v := xs) rfl)
    exact ⟨q,ext,.str ok enc⟩
  | @const ls c ok =>
    with_unfolding_all change some ([("ls",ls),("c",c),("form",form "Const" [c,ls])],
      form "Const" [.var "c",Syntax.packed "ls"]) = some (_,_) at selected
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    obtain ⟨_,_,_,arg,pack,rfl⟩ := Gives.binary rfl code.const action
    obtain ⟨rfl,rfl⟩ := arg.lookup (v := c) rfl
    obtain ⟨q,ext,enc⟩ := code.numbering.encode memory
      (pack.argument code.numbering.dispatch rfl (v := ls) rfl)
    exact ⟨q,ext,.const _ ok enc⟩

theorem Keys.same_key (code : Keys p) (memory : Intern.Holds m s)
    {u : State} (left : Keyable x) (right : Keyable y)
    (first : Invokes p s "kernel:key" [x] t [a]) (last : Invokes p t "kernel:key" [y] u [b]) :
    a = b ↔ x = y := by
  obtain ⟨_,middle,l⟩ := code.run memory left first
  obtain ⟨_,final,r⟩ := code.run middle.view right last
  exact l.across final.grows final.view.toValid r

end Terms

end Mettapedia.Validation.Lean.PeTTa
