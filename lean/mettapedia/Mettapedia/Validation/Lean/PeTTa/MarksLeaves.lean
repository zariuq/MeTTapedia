module

public import Mettapedia.Validation.Lean.PeTTa.MarksCode

/-!
# The summaries of leaves

A local variable inherits the universe and let information of its
type. A sort or a constant is checked at its actual levels, including
levels occurring after a parameter in a constant’s list.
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

open Lean4Lean (VLevel)

structure LeafCode (p : Program) : Prop where
  marks : ComputesMarks p
  params : Universe.ParameterCode p
  lists : ListCode p
  isTrue : Serial.Clause p "kernel:do" [form "Is" [.var "x"],.var "y"]
    (form "==" [.var "x",.var "y"])
  inert : Serial.callable p "Is" = false

variable {p : Program} {s t : State} {b : Subst} {a x : Atom} {l : Leaf}

private theorem leaf_intro (code : ComputesMarks p)
    (act : Returns p s [("form",l.node)] Syntax.leafMarks s [a]) :
    Applies p s "kernel:marks-of" [l.node] s [a] := by
  apply code.entry.invoke (b := [("form",l.node)]) (by with_unfolding_all rfl)
  exact Returns.cases (code.shape.parts.dispatch.unary rfl
    (Returns.lookup _ _ rfl) (code.shape.leaf s l)) (by with_unfolding_all rfl) act

theorem ComputesMarks.bound (code : ComputesMarks p) (s : State) (i : Nat) :
    Applies p s "kernel:marks-of" [(Leaf.bound i).node] s [(Marks.summary (.bvar i)).row] := by
  let env : Subst := [("i",number i),("form",(Leaf.bound i).node)]
  apply leaf_intro code
  apply Returns.cases (bound := env) (code := Syntax.marked (Syntax.markedIndex "i")
    (number 0) (Effects.boolean false) (Effects.boolean false))
    (Returns.lookup _ _ (a := (Leaf.bound i).node) rfl) (by with_unfolding_all rfl)
  exact Returns.fields (.cons (Returns.add (i := i) (j := 1) (Returns.lookup _ _ rfl)
    (Returns.grounded _ _ _ _)) (.cons (Returns.grounded _ _ _ _) (.cons (Returns.grounded _ _ _ _)
      (.cons (Returns.grounded _ _ _ _) (.nil _))))) rfl code.inert

theorem ComputesMarks.local_at (code : ComputesMarks p) (s : State) (n i : Nat) {m : Marks}
    (seen : Applies p s "kernel:marks" [number i] s [m.row]) :
    Applies p s "kernel:marks-of" [(Leaf.localAt n i).node] s
      [(Marks.mk 0 (n+1) m.levels m.lets).row] := by
  let env : Subst := [("a",number i),("n",number n),("form",(Leaf.localAt n i).node)]
  let ext : Subst := [("z",Effects.boolean m.lets), ("p",Effects.boolean m.levels),
    ("_n",number m.locals),("_k",number m.bound)] ++ env
  apply leaf_intro code
  apply Returns.cases (bound := env) (code := Syntax.markedLocal)
    (Returns.lookup _ _ (a := (Leaf.localAt n i).node) rfl) (by with_unfolding_all rfl)
  apply Returns.bind (bound := ext) (code.read.unary rfl (Returns.lookup _ _ rfl) seen)
    (by with_unfolding_all rfl)
  exact Returns.fields (.cons (Returns.grounded _ _ _ _)
    (.cons (Returns.add (i := n) (j := 1) (Returns.lookup _ _ rfl) (Returns.grounded _ _ _ _))
      (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl) (.nil _))))) rfl code.inert

inductive Plain : Leaf → Prop
  | nat (n : Nat) : Plain (.nat n)
  | str (points : List Nat) : Plain (.str points)
  | proj (parent field : Nat) : Plain (.proj parent field)

theorem ComputesMarks.plain (code : ComputesMarks p) (s : State) (h : Plain l) :
    Applies p s "kernel:marks-of" [l.node] s [Marks.closed.row] := by
  apply leaf_intro code
  apply Returns.cases (bound := [("______",l.node),("form",l.node)]) (code := Marks.closed.row)
    (Returns.lookup _ _ (a := l.node) rfl)
  · cases h <;> with_unfolding_all rfl
  · exact Returns.fields (.cons (Returns.grounded _ _ _ _) (.cons (Returns.grounded _ _ _ _)
      (.cons (Returns.grounded _ _ _ _) (.cons (Returns.grounded _ _ _ _) (.nil _))))) rfl code.inert

private theorem leaf_read (code : ComputesMarks p)
    (call : Invokes p s "kernel:marks-of" [l.node] t [a]) :
    Gives p s [("form",l.node)] Syntax.leafMarks t a := by
  obtain ⟨_,_,_,_,parts,selected,action⟩ := Gives.casesOn (code.entry.unary_var call)
  obtain ⟨rfl,eq⟩ := parts.identify (code.shape.parts.dispatch.unary rfl
    (Returns.lookup _ _ rfl) (code.shape.leaf _ l))
  rw [(List.cons.inj eq).1] at selected
  with_unfolding_all change some ([("form",l.node)],Syntax.leafMarks) = some (_,_) at selected
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
  exact action

theorem LeafCode.any (code : LeafCode p) (s : State) (ls : List VLevel) :
    Applies p s "kernel:some" [form "Is" [Effects.boolean true],
      .expression (ls.map (Effects.boolean ∘ Universe.uses))] s [Effects.boolean (ls.any Universe.uses)] := by
  apply code.lists.predicate s true _ (Effects.boolean ∘ Universe.uses) Universe.uses ls
  intro u _
  apply code.isTrue.invoke (b := [("y",Effects.boolean (Universe.uses u)),("x",Effects.boolean true)])
    (by with_unfolding_all rfl)
  have out := Returns.equal
    (Returns.lookup p s (b := [("y",Effects.boolean (Universe.uses u)),("x",Effects.boolean true)])
      (name := "x") (a := Effects.boolean true) rfl)
    (Returns.lookup _ _ (name := "y") (a := Effects.boolean (Universe.uses u)) rfl)
  cases eq : Universe.uses u <;> rw [eq] at out <;> exact out

private theorem LeafCode.bit (code : LeafCode p)
    (act : Gives p s b (Syntax.marked (number 0) (number 0) x (Effects.boolean false)) t a) :
    ∃ value, Gives p s b x t value ∧
      a = Syntax.marked (number 0) (number 0) value (Effects.boolean false) := by
  obtain ⟨_,args,rfl⟩ := Gives.construct rfl code.marks.inert act
  cases args with
  | cons first tail =>
    cases tail with
    | cons second tail =>
      cases tail with
      | cons use rest =>
        cases rest with
        | cons last done =>
          cases done
          obtain ⟨rfl,rfl⟩ := first.grounded
          obtain ⟨rfl,rfl⟩ := second.grounded
          obtain ⟨rfl,rfl⟩ := last.grounded
          exact ⟨_,use,rfl⟩

theorem LeafCode.sort (code : LeafCode p)
    (call : Invokes p s "kernel:marks-of" [(Leaf.sort x).node] t [a]) :
    ∃ l : VLevel, t = s ∧ x = Universe.term l ∧ a = (Marks.summary (.sort l)).row := by
  obtain ⟨_,_,_,_,read,selected,action⟩ := Gives.casesOn (leaf_read code.marks call)
  obtain ⟨rfl,atom⟩ := read.lookup (v := (Leaf.sort x).node) rfl
  rw [atom] at selected
  with_unfolding_all change some ([("l",x),("form",(Leaf.sort x).node)],
    Syntax.marked (number 0) (number 0) (Syntax.has "l") (Effects.boolean false)) = some (_,_) at selected
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
  obtain ⟨_,get,output⟩ := code.bit action
  have act := invoke_test code.lists.action (x := x) (by rfl) get
  obtain ⟨l,rfl,rfl,rfl⟩ := code.params.inspect x act
  exact ⟨l,rfl,rfl,output⟩

theorem LeafCode.constant (code : LeafCode p) {c : Nat} {xs : List Atom}
    (call : Invokes p s "kernel:marks-of" [(Leaf.const c xs).node] t [a]) :
    ∃ ls : List VLevel, t = s ∧ xs = ls.map Universe.term ∧
      a = (Marks.mk 0 0 (ls.any Universe.uses) false).row := by
  obtain ⟨_,_,_,_,read,selected,action⟩ := Gives.casesOn (leaf_read code.marks call)
  obtain ⟨rfl,atom⟩ := read.lookup (v := (Leaf.const c xs).node) rfl
  rw [atom] at selected
  with_unfolding_all change some ([("ls",.expression xs),("_c",number c),("form",(Leaf.const c xs).node)],
    Syntax.marked (number 0) (number 0) Syntax.hasAny (Effects.boolean false)) = some (_,_) at selected
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj selected)
  obtain ⟨_,get,output⟩ := code.bit action
  obtain ⟨_,_,_,_,fn,list,inv⟩ := code.lists.any.dispatch.binary_inv rfl get
  obtain ⟨_,one,rfl⟩ := Gives.unary rfl code.inert fn
  obtain ⟨rfl,rfl⟩ := one.grounded
  obtain ⟨_,_,_,_,test,seq,mapped⟩ := code.lists.map.dispatch.binary_inv rfl list
  obtain ⟨rfl,rfl⟩ := test.symbol
  obtain ⟨rfl,rfl⟩ := seq.lookup (v := .expression xs) rfl
  obtain ⟨ls,eq,rfl,rfl⟩ := code.lists.universes code.params mapped
  obtain ⟨rfl,rfl⟩ := (code.any _ ls).identified inv
  exact ⟨ls,rfl,Atom.expression.inj eq,output⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
