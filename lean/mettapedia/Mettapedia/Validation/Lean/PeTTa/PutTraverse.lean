module

public import Mettapedia.Validation.Lean.PeTTa.SharedImages
public import Mettapedia.Validation.Lean.PeTTa.AtPlace

/-!
# Simultaneous replacement in the shared graph

The threshold is a signed integer. In particular -1 inspects even
closed terms. A match replaces the entire node before any operation
on children. Keep lookup failure distinct from the substitution
result and let the shared walker handle the former.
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

open Intern (Encodes Operation Table)


namespace Putting

open Opening (Args Present refs)

theorem numbers (xs : Args) : Intern.SequenceOf Intern.Integer (.expression (refs xs)) := by
  apply Intern.SequenceOf.list
  intro value found
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp found
  exact .int _

def traversal (floor : Int) (xs ys : Args) : Traversal where
  command := putOp floor xs ys
  sorted := .put floor (numbers xs) (numbers ys)
  accepts ns _ := Present ns xs ∧ Present ns ys
  children ok := ⟨ok,ok⟩
  more inc valid := ⟨valid.1.more inc,valid.2.more inc⟩
  relation _ x y := x.put floor (Opening.values xs) (Opening.values ys) = y
  certify valid input eq output := .put valid.1 valid.2 input (eq.symm ▸ output)
  recover store valid input proved := by
    obtain ⟨j,rfl,output⟩ := proved.replaced store valid.1 valid.2 input
    exact ⟨j,_,rfl,rfl,output⟩

namespace Syntax

def params := [form "Put" [.var "m",.var "xs",.var "es"],.var "_k",.var "e",.var "_form",
  Terms.Syntax.markedVars "_i" "n" "_p" "_z"]
def low := form "<=" [.var "n",.var "m"]
def query := form "kernel:at-place" [.var "xs",.var "es",.var "e",.symbol "Inside"]
def body := form "if" [low,.var "e",query]
def bindings (floor : Int) (xs ys : Args) (d i : Nat) (f : Atom) (v : Marks) : Subst :=
  [("_z",Effects.boolean v.lets),("_p",Effects.boolean v.levels),("n",number v.locals),
    ("_i",number v.bound),("_form",f),("e",number i),("_k",number d),
    ("es",.expression (refs ys)),("xs",.expression (refs xs)),("m",Intern.int floor)]

end Syntax

structure Code (p : Program) : Prop where
  clause : Serial.Clause p "kernel:change" Syntax.params Syntax.body
  lookup : LookupPair.Code p
  visit : CacheCode p
  build : Builds p

variable {p : Program} {s t : State} {h : Heap} {d i : Nat}
  {x : Tree} {f value : Atom} {v : Marks} {floor : Int} {xs ys : Args}

def result (floor : Int) (xs ys : Args) (i : Nat) (v : Marks) : Atom :=
  if (v.locals : Int) ≤ floor then number i
  else (atPlace (number i) (refs xs) (refs ys)).getD (.symbol "Inside")

theorem Code.decideRoot (code : Code p) (s : State) (floor : Int) (xs ys : Args)
    (d i : Nat) (f : Atom) (v : Marks) :
    Applies p s "kernel:change" [putOp floor xs ys,number d,number i,f,v.row] s
      [result floor xs ys i v] := by
  let env := Syntax.bindings floor xs ys d i f v
  apply code.clause.invoke (b := env) (by with_unfolding_all rfl)
  have cond : Returns p s env Syntax.low s [Effects.boolean ((v.locals : Int) ≤ floor)] := by
    apply Returns.builtin₂ rfl rfl rfl rfl rfl
      (Returns.lookup _ _ (a := number v.locals) rfl)
      (Returns.lookup _ _ (a := Intern.int floor) rfl)
    rfl
  apply Returns.branch cond
  unfold result
  simp only [decide_eq_true_eq]
  split
  · exact Returns.lookup _ _ rfl
  · obtain ⟨_,entry,_⟩ := code.lookup.entry
    exact entry.dispatch.invoke rfl rfl
      (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl)
        (.cons (Returns.lookup _ _ rfl) (.cons (Returns.symbol _ _ _ _) (.nil _)))))
      (code.lookup.run _ _ _ _ _)

private theorem replaced (high : ¬ (x.localBound : Int) ≤ floor)
    {y : Tree} (found : atPlace x (Opening.values xs) (Opening.values ys) = some y) :
    x.put floor (Opening.values xs) (Opening.values ys) = y := by
  cases x <;> rw [Tree.put] <;> split
  all_goals first | contradiction | rw [found]; rfl

private theorem absent (high : ¬ (x.localBound : Int) ≤ floor)
    (missing : atPlace x (Opening.values xs) (Opening.values ys) = none) :
    (traversal floor xs ys).Rebuilds d x := by
  cases x with
  | leaf l =>
    change (Tree.leaf l).put floor (Opening.values xs) (Opening.values ys) = _
    rw [Tree.put]
    split
    · contradiction
    · rw [missing]; rfl
  | fork k a b =>
    intro y z first second
    change a.put floor (Opening.values xs) (Opening.values ys) = y at first
    change b.put floor (Opening.values xs) (Opening.values ys) = z at second
    change (Tree.fork k a b).put floor (Opening.values xs) (Opening.values ys) = _
    rw [Tree.put,ite_eq_right high,missing,Option.getD_none,first,second]

private theorem Code.change (code : Code p) (memory : Memory p substitution s h)
    (valid : Present h.nodes xs ∧ Present h.nodes ys)
    (input : Read h.nodes i x) (row : Located h.nodes i f v)
    (call : Invokes p s "kernel:change" [putOp floor xs ys,number d,number i,f,v.row] t [value]) :
    (traversal floor xs ys).Decision p s h d x t value := by
  obtain ⟨rfl,rfl⟩ := (code.decideRoot _ _ _ _ _ _ _ _).identified call
  unfold result
  rw [input.localBound memory.toCoherent row]
  split
  · rename_i low
    exact .reuse memory input (Tree.put_skip low _ _)
  · rename_i high
    have lookup := read_lookup memory.toStore valid.1 valid.2 input
    generalize seen : atPlace (number i) (refs xs) (refs ys) = index at lookup ⊢
    generalize hit : atPlace x (Opening.values xs) (Opening.values ys) = target at lookup
    cases lookup with
    | none => exact .inside (absent high hit)
    | some found => exact .direct ⟨_,_,_,.refl memory,rfl,replaced high hit,found⟩

theorem Code.correct (code : Code p) (floor : Int) (xs ys : Args) :
    (traversal floor xs ys).Correct p :=
  ⟨code.visit,code.build,fun memory valid input row call => code.change memory valid input row call⟩

theorem Code.image (code : Code p) (memory : Memory p substitution s h)
    (keys : Present h.nodes xs) (elements : Present h.nodes ys) (input : Read h.nodes i x)
    (call : Invokes p s "kernel:image" [putOp floor xs ys,number i] t [value]) :
    ∃ (j : Heap) (out : Nat), Growth p substitution s h t j ∧ value = number out ∧
      Read j.nodes out (x.put floor (Opening.values xs) (Opening.values ys)) := by
  obtain ⟨j,out,y,grow,rfl,rel,read⟩ := (code.correct floor xs ys).image memory ⟨keys,elements⟩ input call
  change x.put floor (Opening.values xs) (Opening.values ys) = y at rel
  subst y
  exact ⟨_,_,grow,rfl,read⟩

end Putting

end Terms

end Mettapedia.Validation.Lean.PeTTa
