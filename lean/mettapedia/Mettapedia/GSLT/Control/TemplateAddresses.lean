module

public import Mettapedia.GSLT.Control.TemplateAction

/-!
# Addresses under an interpretation

A child can move to a deeper address or a different argument position
inside a template. A binder port becomes ordinary selections followed
by one port. The address transformation depends on the surrounding
operations and arities, so opening the same binder at any list of
names produces the same target address.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (openBVar)
open LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address)

variable (f : Action)

def descend : Pattern → Selector → Option (Address × Nat × Pattern)
  | .apply op xs,.argument i => xs[i]?.map fun x =>
    (path Selector.argument Selector.argument (position f op xs.length i),0,x)
  | .apply op xs,.port i => do
    let (n,t) ← binderOf (← xs[i]?)
    return (path Selector.argument Selector.port (position f op xs.length i),n,t)
  | .collection _ xs _,.consume i => xs[i]?.map fun x => ([.consume i],0,x)
  | .collection _ xs _,.keep i => xs[i]?.map fun x => ([.keep i],0,x)
  | _,_ => none

def address (x : Pattern) : Address → Address
  | [] => []
  | a :: p => match descend f x a with
    | none => a :: p
    | some (before,_,u) => before ++ address u p

theorem concrete (d : Nat) (nm : String) (x : Pattern) :
    binderOf (openBVar d (.fvar nm) x) =
      (binderOf x).map fun u => (u.1,openBVar (d + u.1) (.fvar nm) u.2) := by
  cases x with
  | bvar i => rw [openBVar]; split <;> rfl
  | _ => simp only [openBVar,binderOf,Option.map_none,Option.map_some]

theorem descend_open (d : Nat) (nm : String) (x : Pattern) (a : Selector) :
    descend f (openBVar d (.fvar nm) x) a =
      (descend f x a).map fun v => (v.1,v.2.1,openBVar (d + v.2.1) (.fvar nm) v.2.2) := by
  cases x with
  | bvar i =>
    rw [openBVar]
    split <;> cases a <;> rfl
  | apply c args =>
    cases a with
    | port i =>
      simp only [openBVar,descend,List.length_map,List.getElem?_map]
      cases args[i]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,concrete]
        cases binderOf x <;> rfl
    | _ => simp [openBVar,descend,Option.map_map,Function.comp_def]
  | _ => cases a <;> simp [openBVar,descend,Option.map_map,Function.comp_def]

theorem address_open (d : Nat) (nm : String) (x : Pattern) (p : Address) :
    address f (openBVar d (.fvar nm) x) p = address f x p := by
  induction p generalizing x d with
  | nil => rfl
  | cons a p ih =>
    rw [address,address,descend_open]
    cases descend f x a with
    | none => rfl
    | some t =>
      obtain ⟨before,n,body⟩ := t
      simp only [Option.map_some,ih]

theorem address_names (d : Nat) (names : List String) (x : Pattern) (p : Address) :
    address f (openNames d names x) p = address f x p := by
  induction names generalizing d with
  | nil => rfl
  | cons y ys ih => rw [openNames,address_open,ih]

theorem bind {b : Pattern} {n : Nat} {body : Pattern} (ok : binderOf b = some (n,body)) :
    binderOf (term f b) = some (n,term f body) := by
  cases b <;> cases ok <;> rfl

theorem replace {b : Pattern} {n : Nat} {body : Pattern} (ok : binderOf b = some (n,body))
    (y : Pattern) :
    term f (withBody b y) = withBody (term f b) (term f y) := by
  cases b <;> cases ok <;> rfl

#print axioms address_names

end Mettapedia.GSLT.Control.OperatorTemplates
