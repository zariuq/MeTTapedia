module

public import Mettapedia.Validation.Lean.PeTTa.SharedImages

/-!
# Opening through the common image traversal

The authored change clause handles the variable and skip cases.
The shared traversal proves the rest, including any number of cache
hits and a new graph node for each changed branch.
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

variable {p : Program} {s t : State} {h : Heap} {i d : Nat} {f key value : Atom} {v : Marks}

namespace Opening

structure Code (p : Program) : Prop where
  operation : OpenCode p
  visit : CacheCode p
  build : Builds p
  entry : Definition p "kernel:open" [.var "b",.var "es"]
    (form "kernel:image" [Syntax.opening (.var "es"),.var "b"])
  inert : Serial.callable p "Open" = false

variable {xs : Args} {x : Tree}


def traversal (xs : Args) : Traversal where
  command := op xs
  sorted := op_sorted xs
  accepts ns _ := Present ns xs
  children valid := ⟨valid,valid⟩
  more inc valid := valid.more inc
  relation d x y := x.opened (values xs) d = some y
  certify valid seen computed result := .opening (.made valid seen computed result)
  recover store valid seen answer := by
    obtain ⟨id,y,rfl,rel,read⟩ := answer.opened.read store valid seen
    exact ⟨id,y,rfl,rel,read⟩

private theorem Code.choose (code : Code p) (memory : Memory p substitution s h)
    (valid : Present h.nodes xs) (input : Read h.nodes i x) (row : Located h.nodes i f v)
    (call : Invokes p s "kernel:change" [op xs,number d,number i,f,v.row] t [value]) :
    (traversal xs).Decision p s h d x t value := by
  have extent := input.extent memory.toCoherent row
  by_cases low : v.bound ≤ d
  · have act := code.operation.skip (s := s) (e := number i) (f := f) (args := refs xs) low
    obtain ⟨rfl,rfl⟩ := act.identified call
    exact .reuse memory input (Tree.opened_skip (extent ▸ low) _)
  have loose := Nat.lt_of_not_ge low
  cases input with
  | @leaf _ l _ root =>
    obtain ⟨rfl,rfl⟩ := row.unique root memory.toStore
    cases l with
    | bound j =>
      have outside : d ≤ j := Nat.le_of_lt_succ (lt_of_lt_of_eq loose extent)
      have act := code.operation.index (s := s) (e := number i) (args := refs xs) outside loose
      cases found : xs[j-d]? with
      | none =>
        simp only [refs,List.getElem?_map,found,Option.map_none,Option.toList_none] at act
        cases (call.identify act).2
      | some arg =>
        obtain ⟨a,x⟩ := arg
        simp only [refs,List.getElem?_map,found,Option.map_some,Option.toList_some] at act
        obtain ⟨rfl,rfl⟩ := act.identified call
        refine .direct ⟨_,a,x,.refl memory,rfl,?_,valid _ (List.mem_of_getElem? found)⟩
        simp only [traversal,Tree.opened,ite_eq_right (Nat.not_lt.mpr outside),values,
          List.getElem?_map,found,Option.map_some]
    | _ => exact (low (extent.symm ▸ Nat.zero_le _)).elim
  | @fork _ a b kind x y _ root left right =>
    obtain ⟨rfl,rfl⟩ := row.unique root memory.toStore
    have act := code.operation.descend (s := s) (e := number i) (args := refs xs) loose
      kind (number a) (number b)
    obtain ⟨rfl,rfl⟩ := act.identified call
    apply Traversal.Decision.inside
    intro l r hl hr
    simp only [traversal] at hl hr
    change (Tree.fork kind x y).opened (values xs) d = some (.fork kind l r)
    rw [Tree.opened,hl,hr]
    rfl

theorem Code.correct (code : Code p) (xs : Args) : (traversal xs).Correct p :=
  ⟨code.visit,code.build,fun memory valid input row call => code.choose memory valid input row call⟩

theorem Code.image (code : Code p) (mem : Memory p substitution s h) (valid : Present h.nodes xs)
    (input : Read h.nodes i x)
    (call : Invokes p s "kernel:image" [op xs,number i] t [value]) :
    ∃ j, Growth p substitution s h t j ∧ Answer j.nodes xs 0 x value := by
  obtain ⟨j,id,y,grow,eq,rel,read⟩ := (code.correct xs).image mem valid input call
  exact ⟨j,grow,id,y,eq,rel,read⟩

theorem Code.run (code : Code p) (mem : Memory p substitution s h) (valid : Present h.nodes xs)
    (input : Read h.nodes i x)
    (call : Invokes p s "kernel:open" [number i,.expression (refs xs)] t [value]) :
    ∃ j, Growth p substitution s h t j ∧ Answer j.nodes xs 0 x value := by
  apply code.image mem valid input
  have step := code.entry.binary_vars (by decide) call
  exact code.visit.entry.dispatch.with_args
    (es := [Syntax.opening (.var "es"),.var "b"])
    (b := [("es",.expression (refs xs)),("b",number i)])
    rfl rfl (vs := [op xs,number i])
    (.cons (Returns.fields (.cons (Returns.lookup _ _ rfl) (.nil _)) rfl code.inert)
      (.cons (Returns.lookup _ _ rfl) (.nil _))) step

end Opening

end Terms

end Mettapedia.Validation.Lean.PeTTa
