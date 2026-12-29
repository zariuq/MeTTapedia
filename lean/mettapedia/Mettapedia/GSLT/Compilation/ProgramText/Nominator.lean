module

public import Mettapedia.GSLT.Compilation.ProgramText.HeadMatching
public import Mettapedia.GSLT.Compilation.ProgramText.Conservativity
public import Mettapedia.GSLT.Compilation.ProgramText.Reading
import all Mettapedia.GSLT.Compilation.ProgramText.Scoped
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import Mettapedia.Tools.KernelReflexivity
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic

/-!
# Naming an ordinary head does not enable a match on an atom

A transform takes `(val ($h $x))` and makes `(got $x)`. It can ask for
`(op $h)`, tell that the head is `@`, check the same condition, or leave
the head unrestricted. The impossibility of taking a non-pair persists
through opening, choice of occurrences, and solving the resulting store.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped.Nominator

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Reflection.Acting
open RuleSyntax.Contextual (Terms declarations)
open Interface.Frames (Frame)

inductive Extra
  | none | read | tell | check

def locals := frame [(.free "h",0),(.free "x",0)]
def h : ObjTerm locals := generator locals.arity ⟨0,by decide⟩
def x : ObjTerm locals := generator locals.arity ⟨1,by decide⟩

def rule (e : Extra) : ScopedRule :=
  let named := observe (symbol "@" : ObjTerm locals)
  let reads := match e with | .read => [observe (unary "op" h)] | _ => []
  let tells := match e with | .tell => [(observe h,named)] | _ => []
  let checks := match e with | .check => [Check.equal (observe h) named] | _ => []
  RuleSyntax.Rule.mk locals ⟨[observe (unary "val" (pair h x))],reads,tells,checks,[observe (unary "got" x)]⟩ []

def clausesOf (e : Extra) : List Atom :=
  let condition : List Atom := match e with
    | .none => []
    | .read => [.expression [.symbol "read",.expression [.symbol "op",.var "h"]]]
    | .tell => [.expression [.symbol "tell",.expression [.symbol "=",.var "h",.symbol "@"]]]
    | .check => [.expression [.symbol "check",.expression [.symbol "=",.var "h",.symbol "@"]]]
  [.expression [.symbol "take",.expression [.symbol "val",.expression [.var "h",.var "x"]]]] ++
    condition ++ [.expression [.symbol "make",.expression [.symbol "got",.var "x"]]]

theorem read_rule (e : Extra) : fixed ("test",clausesOf e) = some ("test",rule e) := by
  cases e <;> kernel_reflexivity

def input (v : Term sig [] ()) : Legacy.Space :=
  RuleSyntax.State.mk (frame []) [] {0,1} fun o =>
    if o = 0 then observe (unary "val" (Rigid.includeTerm (frame []).arity v))
    else observe (unary "op" (symbol "@") : ObjTerm (frame []))

theorem prior (v : Term sig [] ()) : Legacy.Witness (input v) := by
  refine ⟨point _,Interface.Frames.models_nil _,?_⟩
  intro o _
  unfold input
  dsimp only
  split <;> rfl

theorem no_step (v : Term sig [] ()) (nonpair : ∀ a b, meaning v ≠ .list [a,b])
    (e : Extra) (s' : Legacy.Space) : ¬ Step {rule e} (input v) s' := by
  rw [Legacy.conservative (prior v)]
  rintro ⟨f,ad,_⟩
  have one := f.singleton_rule
  obtain ⟨r,site,ext,opening,sel,seen⟩ := f
  change r = rule e at one
  subst r
  let f : RuleSyntax.Firing Nat (RuleSyntax.Contextual.declarations sig) {rule e} (input v).frame :=
    ⟨rule e,site,ext,opening,sel,seen⟩
  change f.Admits action (input v) at ad
  have len : sel.taken.length = 1 := ad.1.2.2.2.1.symm
  obtain ⟨o,taken⟩ := List.length_eq_one_iff.mp len
  obtain ⟨b, σ, solves⟩ := ad.2.2.1
  have eq := f.take_solved (s := input v) (X := action) solves
    (o := o) (p := action.act opening (observe (unary "val" (pair h x)))) (by
      change _ ∈ List.zip [_] sel.taken
      rw [taken]
      exact List.mem_cons_self)
  let value := fun y : ObjTerm locals =>
    meaning (project (instantiate (point b) (instantiate σ (instantiate opening y))))
  have matched : Form.list [.sym "val",.list [value h,value x]] =
      (image (instantiateObservation (point b) (instantiateObservation σ
        (instantiateObservation ((RuleSyntax.Contextual.declarations sig).weaken ext) ((input v).label o))))).2 :=
    (Prod.mk.inj (eq (point b))).2
  have row : (input v).label o = if o = 0 then
      observe (unary "val" (Rigid.includeTerm (frame []).arity v))
    else observe (unary "op" (symbol "@") : ObjTerm (frame [])) := rfl
  rw [row] at matched
  split at matched
  · have same := (List.cons.inj (List.cons.inj (Form.list.inj matched)).2).1
    have rigid := Rigid.instantiate_include ((RuleSyntax.Contextual.declarations sig).weaken ext) v
    change Form.list [value h,value x] = meaning (project (instantiate (point b)
      (instantiate σ (instantiate ((RuleSyntax.Contextual.declarations sig).weaken ext)
        (Rigid.includeTerm (frame []).arity v))))) at same
    erw [rigid,Rigid.instantiate_include,Rigid.instantiate_include,project_rigid] at same
    exact nonpair _ _ same.symm
  · have wrong : Form.sym "val" = .sym "op" := (List.cons.inj (Form.list.inj matched)).1
    exact (by decide : ("val" : String) ≠ "op") (Form.sym.inj wrong)

theorem seven (e : Extra) (s' : Legacy.Space) :
    ¬ Step {rule e} (input (.op (.literal (.int 7)) .nil)) s' := by
  apply no_step
  intro a b
  change Form.literal (.int 7) ≠ Form.list [a,b]
  exact nofun

def quotedCup : Term sig [] () :=
  .op .quote (.cons (.op (.tuple 2)
    (.cons (.op (.symbol "cup") .nil) (.cons (.op (.symbol "a") .nil) .nil))) .nil)

theorem quoted (e : Extra) (s' : Legacy.Space) :
    ¬ Step {rule e} (input quotedCup) s' := by
  apply no_step
  intro a b
  change Form.quote (.list [.sym "cup",.sym "a"]) ≠ Form.list [a,b]
  exact nofun

end Mettapedia.GSLT.Compilation.ProgramText.Scoped.Nominator
