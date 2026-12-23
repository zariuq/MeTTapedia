module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.DataCalls

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.ArgumentValues

/-!
# Evaluation of data in a fixed caller environment

The fragment supports quotation, matching, sequencing, list
construction and calls of other authored equations. Ordinary data
construction requires a head that is inert in the actual program.
The depth argument bounds this computation alone. A failed
inspection says nothing about evaluation outside the fragment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

namespace StaticData


def apply? (p : Program) (reader : Reader) (b : Subst) (head : String) (es : List Atom) :
    Option Atom := do
  if DeclarativeSpec.controlForm (form head es) then none else
    let vs ← arguments reader b es
    if callable p head then call? p reader head vs else some (form head vs)

def bind? (reader : Reader) (b : Subst) (pat x body : Atom) : Option Atom := do
  let value ← reader b x
  let env ← SpaceSemantics.matchBinding b pat value
  reader env body

def cases? (reader : Reader) (b : Subst) (x : Atom) (rs : List Atom) : Option Atom := do
  let value ← reader b x
  let cases ← Eval.readCases rs
  let (env,body) ← SpaceSemantics.selectCase b value cases
  reader env body

def cons? (reader : Reader) (b : Subst) (x y : Atom) : Option Atom := do
  let head ← reader b x
  let .expression xs ← reader b y | none
  some (.expression (head :: xs))

def step (p : Program) (reader : Reader) (b : Subst) : Atom → Option Atom
  | .symbol x => some (.symbol x)
  | .grounded x => some (.grounded x)
  | .var x => b.lookup x
  | .expression [.symbol "quote",x] => some (applySubst b x)
  | .expression [.symbol "let",pat,x,body] => bind? reader b pat x body
  | .expression [.symbol "let*",.expression pairs,body] =>
    (Eval.nestedLets pairs body).bind (reader b)
  | .expression [.symbol "case",x,.expression rows] => cases? reader b x rows
  | .expression [.symbol "cons",x,y] => cons? reader b x y
  | .expression (.symbol head :: args) => apply? p reader b head args
  | _ => none

def evaluate (p : Program) : Nat → Reader
  | 0 => fun _ _ => none
  | n+1 => step p (evaluate p n)

variable {p : Program} {s : State} {head : String} {es vs : List Atom}
  {reader : Reader} {b : Subst} {value x y pat body : Atom}

private theorem same_length {t : State} (inputs : Outputs p b s es t vs) :
    es.length = vs.length := by
  induction inputs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Sound.apply (h : Sound p reader) (distinct : separated p.equations = true)
    (read : apply? p reader b head es = some value) (s : State) :
    Returns p s b (form head es) s [value] := by
  unfold apply? at read
  split at read
  · contradiction
  · rename_i ordinary
    have plain := Bool.eq_false_iff.mpr ordinary
    obtain ⟨_,args,rest⟩ := Option.bind_eq_some_iff.mp read
    have inputs := h.args args s
    split at rest
    · obtain ⟨fn,run⟩ := h.call distinct rest s
      exact fn.invoke (same_length inputs) plain inputs run
    · rename_i inert
      cases rest
      exact Returns.fields inputs plain (Bool.eq_false_iff.mpr inert)

theorem Sound.bind (h : Sound p reader) (read : bind? reader b pat x body = some value)
    (s : State) : Returns p s b (form "let" [pat,x,body]) s [value] := by
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,matchAt,last⟩ := Option.bind_eq_some_iff.mp rest
  exact Returns.bind (h first s) matchAt (h last s)

theorem Sound.cases (h : Sound p reader) (read : cases? reader b x es = some value)
    (s : State) : Returns p s b (form "case" [x,.expression es]) s [value] := by
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,parsed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_,_⟩,chosen,last⟩ := Option.bind_eq_some_iff.mp rest
  have enter : Push p s (.evaluate b (form "case" [x,.expression es]))
      (.evaluate b x) (.select b _) :=
    ⟨.case_enter rfl parsed,fun _ => .case_enter parsed⟩
  exact enter.agrees (h first s) (by simp [resume,resumeOne,chosen]) (.one (h last s))

theorem Sound.cons (h : Sound p reader) (read : cons? reader b x y = some value)
    (s : State) : Returns p s b (form "cons" [x,y]) s [value] := by
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨item,last,same⟩ := Option.bind_eq_some_iff.mp rest
  cases item <;> try contradiction
  cases same
  exact Returns.cons (h first s) (h last s)

theorem Sound.step (h : Sound p reader) (distinct : separated p.equations = true) :
    Sound p (StaticData.step p reader) := by
  intro b term v hit s
  unfold StaticData.step at hit
  split at hit
  · cases hit; exact Returns.symbol _ _ _ _
  · cases hit; exact Returns.grounded _ _ _ _
  · exact Returns.lookup _ _ hit
  · cases hit
    exact ⟨Eval.quote_returns _ _ _ _,fun _ _ => .next .quote_enter⟩
  · exact h.bind hit s
  · obtain ⟨_,compiled,next⟩ := Option.bind_eq_some_iff.mp hit
    exact Returns.lets compiled (h next s)
  · exact h.cases hit s
  · exact h.cons hit s
  · exact h.apply distinct hit s
  · contradiction

theorem sound (distinct : separated p.equations = true) (depth : Nat) :
    Sound p (evaluate p depth) := by
  induction depth with
  | zero => intro b x v hit; contradiction
  | succ _ ih => exact ih.step distinct

theorem agrees (distinct : separated p.equations = true) {depth : Nat}
    (read : call? p (evaluate p depth) head vs = some value) (s : State) :
    Applies p s head vs s [value] :=
  (Sound.call (sound distinct depth) distinct read s).2

end StaticData

end Mettapedia.Languages.MeTTa.PeTTa.Serial
