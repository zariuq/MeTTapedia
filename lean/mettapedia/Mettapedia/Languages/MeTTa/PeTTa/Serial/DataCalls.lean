module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Clause
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose

/-!
# Reducing closed data supplied by a PeTTa program

This fragment evaluates only successful single-answer computations
that leave the state untouched. It reads the equations of the
program at hand. An overlapping table cannot obtain the separation
proof needed to use an equation found by a first-match search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open SpaceSemantics (Equation matchValue)
namespace StaticData

abbrev Reader := Subst → Atom → Option Atom

def Sound (p : Program) (reader : Reader) : Prop :=
  ∀ {b x v}, reader b x = some v → ∀ s, Returns p s b x s [v]

def find? (p : Program) (head : String) (values : List Atom) : Option (Subst × Atom) :=
  if !Eval.ioHead head && !StdLib.known head && p.declarations.isEmpty then
    p.equations.findSome? fun eq =>
      if eq.head == head then
        (matchValue.matchValues [] eq.arguments values).map fun env => (env,eq.body)
      else none
  else none

def arguments (reader : Reader) (b : Subst) : List Atom → Option (List Atom)
  | [] => some []
  | x :: xs => do
    let y ← reader b x
    let ys ← arguments reader b xs
    return y :: ys

def call? (p : Program) (reader : Reader) (head : String) (vs : List Atom) : Option Atom := do
  let (env,body) ← find? p head vs
  reader env body

variable {p : Program} {head : String} {es vs : List Atom}
  {reader : Reader} {b : Subst} {value body : Atom}

theorem found (distinct : separated p.equations = true)
    (read : find? p head vs = some (b,body)) :
    ∃ params, Clause p head params body ∧ matchValue.matchValues [] params vs = some b := by
  unfold find? at read
  split at read
  · rename_i ok
    obtain ⟨⟨key,args,source⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some read
    split at hit
    · rename_i named
      change (key == head) = true at named
      cases beq_iff_eq.mp named
      obtain ⟨env,matched,same⟩ := Option.map_eq_some_iff.mp hit
      cases same
      refine ⟨args,⟨distinct,?_⟩,matched⟩
      unfold containsClause
      rw [ok,Bool.true_and]
      exact List.any_eq_true.mpr ⟨_,mem,by simp⟩
    · contradiction
  · contradiction

theorem Sound.args (sound : Sound p reader)
    (read : arguments reader b es = some vs) (s : State) :
    Outputs p b s es s vs := by
  induction es generalizing vs with
  | nil => cases read; exact .nil _
  | cons x xs ih =>
    rw [arguments] at read
    obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,rest,same⟩ := Option.bind_eq_some_iff.mp more
    cases same
    exact .cons (sound first s) (ih rest)

theorem Sound.call (sound : Sound p reader) (distinct : separated p.equations = true)
    (read : call? p reader head vs = some value) (s : State) :
    FunctionAt p head vs.length ∧ Applies p s head vs s [value] := by
  obtain ⟨⟨_,_⟩,step,result⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,clause,matched⟩ := found distinct step
  exact ⟨Eval.matchValues_length matched ▸ clause.dispatch,
    clause.invoke matched (sound result s)⟩

end StaticData

end Mettapedia.Languages.MeTTa.PeTTa.Serial
