module

public import Mettapedia.Validation.Lean.PeTTa.SharedImages

/-!
# Abstracting a shared local into a binder

The operation first compares the term reference with the reference
of the local being discharged. An exact match emits a bound index at
the current depth. Otherwise the local-level mark can exclude that
variable, or the common traversal follows the children.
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


namespace Closing

def traversal (n id ty : Nat) : Traversal where
  command := closeOp n id
  sorted := .close n id
  accepts ns _ := Read ns id (.leaf (.localAt n ty))
  children target := ⟨target,target⟩
  more inc target := target.more inc
  relation d x y := x.close n ty d = y
  certify target input eq output := .closing target input (eq.symm ▸ output)
  recover store target input proved := by
    obtain ⟨j,rfl,output⟩ := proved.closed store target input
    exact ⟨j,_,rfl,rfl,output⟩

namespace Syntax

def params := [form "Close" [.var "m",.var "x"],.var "k",.var "e",.var "_form",
  Terms.Syntax.markedVars "_i" "n" "_p" "_z"]
def equal := form "==" [.var "e",.var "x"]
def make := form "kernel:node" [form "Bound" [.var "k"]]
def low := form "<=" [.var "n",.var "m"]
def different := form "if" [low,.var "e",.symbol "Inside"]
def body := form "if" [equal,make,different]

def bindings (n id d i : Nat) (f : Atom) (v : Marks) : Subst :=
  [("_z",Effects.boolean v.lets),("_p",Effects.boolean v.levels),("n",number v.locals),
    ("_i",number v.bound),("_form",f),("e",number i),("k",number d),("x",number id),("m",number n)]

end Syntax

structure Code (p : Program) : Prop where
  clause : Serial.Clause p "kernel:change" Syntax.params Syntax.body
  visit : CacheCode p
  build : Builds p

variable {p : Program} {s t : State} {h : Heap} {id n ty d i : Nat}
  {x : Tree} {f value : Atom} {v : Marks}

private theorem other (memory : Memory p substitution s h)
    (target : Read h.nodes id (.leaf (.localAt n ty))) (input : Read h.nodes i x)
    (diff : i ≠ id) : (traversal n id ty).Rebuilds d x := by
  cases x with
  | leaf l =>
    cases l with
    | localAt m t =>
      have distinct : ¬ (m = n ∧ t = ty) := by
        rintro ⟨rfl,rfl⟩
        exact diff (input.shared target memory.toStore)
      change (Tree.leaf (.localAt m t)).close n ty d = _
      rw [Tree.close,ite_eq_right distinct]
    | _ => rfl
  | fork b a c =>
    intro y z first second
    change a.close n ty d = y at first
    change c.close n ty (d+b.under) = z at second
    change (Tree.fork b a c).close n ty d = _
    rw [Tree.close,first,second]

private theorem Code.change (code : Code p) (memory : Memory p substitution s h)
    (target : Read h.nodes id (.leaf (.localAt n ty))) (input : Read h.nodes i x)
    (row : Located h.nodes i f v)
    (call : Invokes p s "kernel:change" [closeOp n id,number d,number i,f,v.row] t [value]) :
    (traversal n id ty).Decision p s h d x t value := by
  let env := Syntax.bindings n id d i f v
  have act := code.clause.invoked (b := env) (by with_unfolding_all rfl) call
  obtain ⟨mid,_,test,chosen⟩ := Gives.branch act
  have compare : Returns p s env Syntax.equal s [Effects.boolean (i = id)] := by
    have r := Returns.equal (Returns.lookup p s (b := env) (name := "e") (a := number i) rfl)
      (Returns.lookup p s (b := env) (name := "x") (a := number id) rfl)
    have eq : (number i == number id) = decide (i = id) := by
      apply Bool.eq_iff_iff.mpr
      simp [Intern.number_inj]
    rw [eq] at r
    exact r
  obtain ⟨sameState,same⟩ := test.identify compare
  subst mid
  rw [(List.cons.inj same).1] at chosen
  by_cases eq : i = id
  · subst i
    cases input.unique target memory.toStore
    rw [ite_eq_left (by simp)] at chosen
    have save := code.build.node.dispatch.with_args
      (es := [form "Bound" [.var "k"]]) (b := env)
      (vs := [(Leaf.bound d).node]) rfl rfl
      (.cons (Returns.field rfl code.build.keys.bound (Returns.lookup _ _ rfl)) (.nil _)) chosen
    obtain ⟨j,a,grow,rfl,atD⟩ := code.build.locate memory (.bound d) save
    exact .direct ⟨j,a,_,grow,rfl,Tree.close_local n ty d,.leaf atD⟩
  · rw [ite_eq_right (by simp [eq,Effects.boolean])] at chosen
    have low : Returns p s env Syntax.low s [Effects.boolean (v.locals ≤ n)] :=
      Returns.le (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl)
    by_cases small : v.locals ≤ n
    · have kept : Returns p s env Syntax.different s [number i] := by
        apply Returns.branch low
        simp only [decide_eq_true small,ite_true]
        exact Returns.lookup _ _ rfl
      obtain ⟨rfl,idEq⟩ := chosen.identify kept
      cases (List.cons.inj idEq).1
      rw [input.localBound memory.toCoherent row] at small
      exact .reuse memory input (Tree.close_skip small _ _)
    · have inside : Returns p s env Syntax.different s [.symbol "Inside"] := by
        apply Returns.branch low
        simp only [decide_eq_false small,Bool.false_eq_true,ite_false]
        exact Returns.symbol _ _ _ _
      obtain ⟨rfl,idEq⟩ := chosen.identify inside
      cases (List.cons.inj idEq).1
      exact .inside (other memory target input eq)

theorem Code.correct (code : Code p) (n id ty : Nat) : (traversal n id ty).Correct p :=
  ⟨code.visit,code.build,fun memory target input row call => code.change memory target input row call⟩

theorem Code.image (code : Code p) (memory : Memory p substitution s h)
    (target : Read h.nodes id (.leaf (.localAt n ty))) (input : Read h.nodes i x)
    (call : Invokes p s "kernel:image" [closeOp n id,number i] t [value]) :
    ∃ (j : Heap) (out : Nat), Growth p substitution s h t j ∧ value = number out ∧
      Read j.nodes out (x.close n ty 0) := by
  obtain ⟨j,out,y,grow,rfl,rel,read⟩ := (code.correct n id ty).image memory target input call
  change x.close n ty 0 = y at rel
  subst y
  exact ⟨_,_,grow,rfl,read⟩

end Closing

end Terms

end Mettapedia.Validation.Lean.PeTTa
