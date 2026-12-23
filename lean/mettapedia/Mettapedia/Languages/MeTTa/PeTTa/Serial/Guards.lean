module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Clause

/-!
# Required checks at entry to an equation

A successful invocation of a clause beginning with a sequence of
bindings evaluates them all, in order, before its remaining body. The
recognizer examines the expansion of let* used by the evaluator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


abbrev Bindings := List (Atom × Atom)

def chained : Bindings → Atom → Atom
  | [], body => body
  | (pat, e) :: rest, body => form "let" [pat,e,chained rest body]

def beginsWith : Bindings → Atom → Bool
  | [], _ => true
  | (pat, e) :: rest, .expression [.symbol "let", a, b, body] =>
    pat == a && e == b && beginsWith rest body
  | _ :: _, _ => false

def startsWith (checks : Bindings) : Atom → Bool
  | .expression [.symbol "let*",.expression args,body] =>
    (Eval.nestedLets args body).any (beginsWith checks)
  | _ => false

def guardedClause (p : Program) (head : String) (params : List Atom) (checks : Bindings) :=
  !Eval.ioHead head && !StdLib.known head && p.declarations.isEmpty &&
    p.equations.any fun e => e.head == head && e.arguments == params && startsWith checks e.body

structure Guards (p : Program) (head : String) (params : List Atom) (checks : Bindings) : Prop where
  distinct : separated p.equations = true
  contains : guardedClause p head params checks = true

variable {p : Program} {s t : State} {b : Subst} {head : String}
  {params values : List Atom} {checks : Bindings} {a e : Atom}

theorem Guards.equation (checked : Guards p head params checks) :
    ∃ body, Clause p head params body ∧ startsWith checks body = true := by
  have found := checked.contains
  simp only [guardedClause, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at found
  obtain ⟨env, ⟨_, _, body⟩, mem, ⟨rfl, rfl⟩, ok⟩ := found
  exact ⟨body, ⟨checked.distinct, Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.and_eq_true] using env,
    List.any_eq_true.mpr ⟨_, mem, by simp⟩⟩⟩, ok⟩

theorem Guards.dispatch (checked : Guards p head params checks) :
    FunctionAt p head params.length := by
  obtain ⟨_, eq, _⟩ := checked.equation
  exact eq.dispatch

theorem chain_present (h : beginsWith checks e = true) : ∃ tail, e = chained checks tail := by
  induction checks generalizing e with
  | nil => exact ⟨_,rfl⟩
  | cons pair checks ih =>
    cases pair
    rw [beginsWith.eq_def] at h
    split at h
    · contradiction
    · rename_i same
      cases same
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl,rfl⟩, rest⟩ := h
      obtain ⟨tail, rfl⟩ := ih rest
      exact ⟨tail, rfl⟩
    · contradiction

theorem Guards.invoked (checked : Guards p head params checks)
    (compatible : SpaceSemantics.matchValue.matchValues [] params values = some b)
    (observed : Invokes p s head values t [a]) :
    ∃ tail, Gives p s b (chained checks tail) t a := by
  obtain ⟨src, cl, verified⟩ := checked.equation
  have body := cl.invoked compatible observed
  unfold startsWith at verified
  split at verified
  · rename_i args final
    cases compiled : Eval.nestedLets args final with
    | none => simp [compiled] at verified
    | some code =>
      simp only [compiled, Option.any_some] at verified
      obtain ⟨tail, eq⟩ := chain_present verified
      exact ⟨tail, eq ▸ Gives.lets body compiled⟩
  · contradiction

end Mettapedia.Languages.MeTTa.PeTTa.Serial
