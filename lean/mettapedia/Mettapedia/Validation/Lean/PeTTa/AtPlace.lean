module

public import Mettapedia.Validation.Lean.PeTTa.ImageValues

/-!
# A single simultaneous lookup for levels and terms

The program walks two lists together until it sees the first key.
A key with no value at the same position is an unsuccessful lookup.
The universe and term operations choose different defaults in that
case.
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


namespace LookupPair

namespace Syntax

def params := [Atom.var "xs",.var "ys",.var "x",.var "else"]
def input := pair (.var "xs") (.var "ys")
def pattern := pair (form "cons" [.var "z",.var "others"]) (form "cons" [.var "y",.var "more"])
def test := form "==" [.var "x",.var "z"]
def tail := form "kernel:at-place" [.var "others",.var "more",.var "x",.var "else"]
def next := form "if" [test,.var "y",tail]
def body (ignored : String) := casesOn input [(pattern,next),(.var ignored,.var "else")]
def bindings (xs ys : List Atom) (x alt : Atom) : Subst :=
  [("else",alt),("x",x),("ys",.expression ys),("xs",.expression xs)]

end Syntax

structure Code (p : Program) : Prop where
  entry : ∃ w : String, Definition p "kernel:at-place" Syntax.params (Syntax.body w) ∧
    w ∉ ["else","x","ys","xs"]
  plain : Serial.callable p "Pair" = false

variable {p : Program} {s : State} {xs ys : List Atom} {w : String} {x alt : Atom}

private theorem Code.input (code : Code p) (s : State) (xs ys : List Atom) (x alt : Atom) :
    Returns p s (Syntax.bindings xs ys x alt) Syntax.input s
      [pair (.expression xs) (.expression ys)] :=
  Returns.pair rfl code.plain (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl)

private theorem Code.done (code : Code p)
    (fresh : w ∉ ["else","x","ys","xs"]) (endOfList : xs = [] ∨ ys = []) :
    Returns p s (Syntax.bindings xs ys x alt) (Syntax.body w) s [alt] := by
  let env := Syntax.bindings xs ys x alt
  let both := pair (.expression xs) (.expression ys)
  have no : env.lookup w = none := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
    obtain ⟨a,b,c,d⟩ := fresh
    simp [env,Syntax.bindings,Subst.lookup,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  have miss : matchValue env Syntax.pattern both = none := by
    rcases endOfList with rfl | rfl
    · with_unfolding_all rfl
    · cases xs <;> with_unfolding_all rfl
  apply Returns.cases (bound := (w,both) :: env) (code := .var "else") (code.input s xs ys x alt)
  · change SpaceSemantics.selectCase env both _ = _
    simp only [SpaceSemantics.selectCase,miss,Serial.match_fresh no]
  · have ne : w ≠ "else" := fun eq => fresh (List.mem_cons.mpr (.inl eq))
    apply Returns.lookup
    simp [Subst.lookup,env,Syntax.bindings,ne]

theorem Code.run (code : Code p) (s : State) (xs ys : List Atom) (x alt : Atom) :
    Applies p s "kernel:at-place" [.expression xs,.expression ys,x,alt] s
      [(atPlace x xs ys).getD alt] := by
  obtain ⟨w,entry,fresh⟩ := code.entry
  induction xs generalizing ys with
  | nil =>
    apply entry.invoke (b := Syntax.bindings [] ys x alt) (by with_unfolding_all rfl)
    exact code.done fresh (.inl rfl)
  | cons a xs ih =>
    cases ys with
    | nil =>
      apply entry.invoke (b := Syntax.bindings (a::xs) [] x alt) (by with_unfolding_all rfl)
      exact code.done fresh (.inr rfl)
    | cons b ys =>
      let base := Syntax.bindings (a::xs) (b::ys) x alt
      let inside := [("more",Atom.expression ys),("y",b),("others",.expression xs),("z",a)] ++ base
      apply entry.invoke (b := base) (by with_unfolding_all rfl)
      apply Returns.cases (bound := inside) (code := Syntax.next)
        (code.input s (a::xs) (b::ys) x alt) (by with_unfolding_all rfl)
      apply Returns.branch (Returns.equal (Returns.lookup _ _ (a := x) rfl)
        (Returns.lookup _ _ (a := a) rfl))
      by_cases same : x = a
      · rw [ite_eq_left (beq_iff_eq.mpr same),atPlace,ite_eq_left same]
        exact Returns.lookup _ _ rfl
      · rw [ite_eq_right (by simpa using same : ¬ (x == a) = true),atPlace,ite_eq_right same]
        exact entry.dispatch.invoke rfl rfl
          (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl)
            (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl) (.nil _))))) (ih ys)

end LookupPair

theorem atPlace_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (inj : Function.Injective f) (x : α) (xs ys : List α) :
    atPlace (f x) (xs.map f) (ys.map f) = (atPlace x xs ys).map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      rw [List.map_cons,List.map_cons,atPlace,atPlace]
      by_cases eq : x = a
      · rw [ite_eq_left (congrArg f eq),ite_eq_left eq]; rfl
      · rw [ite_eq_right (mt inj.eq_iff.mp eq),ite_eq_right eq]; exact ih _

/-- Argument references are looked up using the same paired walk that
selects a universe parameter, but the encoding here depends on the
current heap. -/
inductive Found (ns : List Node) : Option Atom → Option Tree → Prop
  | none : Found ns none none
  | some {i x} : Read ns i x → Found ns (.some (number i)) (.some x)

theorem read_lookup {p : Program} {s : State} {ns : List Node} {m : Table}
    {xs ys : Opening.Args} {i : Nat} {x : Tree}
    (store : Store p s m ns) (keys : Opening.Present ns xs)
    (vals : Opening.Present ns ys) (input : Read ns i x) :
    Found ns (atPlace (number i) (Opening.refs xs) (Opening.refs ys))
      (atPlace x (Opening.values xs) (Opening.values ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact .none
  | cons a xs ih =>
    cases ys with
    | nil => exact .none
    | cons b ys =>
      have key := keys a List.mem_cons_self
      have eq : number i = number a.1 ↔ x = a.2 := Intern.number_inj.trans
        ⟨fun same => (same ▸ input : Read ns a.1 x).unique key store,
         fun same => (same ▸ input : Read ns i a.2).shared key store⟩
      simp only [Opening.refs,Opening.values,List.map_cons]
      rw [atPlace,atPlace]
      by_cases same : x = a.2
      · rw [ite_eq_left (eq.mpr same),ite_eq_left same]
        exact .some (vals b List.mem_cons_self)
      · rw [ite_eq_right (mt eq.mp same),ite_eq_right same]
        exact ih (fun _ mem => keys _ (.tail _ mem)) (fun _ mem => vals _ (.tail _ mem))

end Terms

end Mettapedia.Validation.Lean.PeTTa
