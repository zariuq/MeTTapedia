module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Conclusion
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameEntry

/-!
# Selecting equations by constructor

A function can dispatch on the constructor of its first argument.
Inspect the relevant bodies without assuming anything about the
remaining patterns. Separation makes the selected body unique.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


open SpaceSemantics (Equation matchValue)

variable {p : Program} {s t : State} {head tag : String} {a x : Atom}
  {args fields : List Atom} {test : Atom → Bool}

theorem Invokes.matched (distinct : separated p.equations = true)
    (fn : FunctionAt p head args.length)
    (run : Invokes p s head args t [a]) :
    ∃ eq ∈ p.equations, eq.head = head ∧
      ∃ env, matchValue.matchValues [] eq.arguments args = some env ∧ Gives p s env eq.body t a := by
  obtain ⟨n,m,exec⟩ := run.selection fn
  have unique := equations_unique distinct head args
  generalize eqs : equations p head args = cs at exec unique
  rcases cs with _ | ⟨c,_ | ⟨_,_⟩⟩
  · simp [sequence] at exec
  · have member : c ∈ equations p head args := eqs.symm ▸ List.mem_cons_self
    obtain ⟨branch,here,rfl⟩ := List.mem_map.mp member
    obtain ⟨item,belongs,mapped⟩ := List.mem_filterMap.mp here
    obtain ⟨eq,source,selected⟩ := List.mem_filterMap.mp belongs
    split at selected
    · rename_i named
      obtain ⟨env,matchAt,rfl⟩ := Option.map_eq_some_iff.mp selected
      cases mapped
      exact ⟨eq,source,by simpa using named,env,matchAt,n,m,exec⟩
    · contradiction
  · simp at unique

/-- Literal symbols and constructor heads are disjoint dispatch keys.
A wildcard first argument must pass every applicable body check. -/
inductive Key where
  | symbol (name : String)
  | ctor (name : String)

def Key.starts (k : Key) (x : Atom) : Prop :=
  match k with
  | .symbol name => x = .symbol name
  | .ctor name => ∃ args, x = form name args

def Key.possible (k : Key) : Atom → Bool
  | .symbol name => match k with
    | .symbol tag => name == tag
    | .ctor _ => false
  | .expression (.symbol name :: _) =>
    name == "cons" || match k with
      | .symbol _ => false
      | .ctor tag => name == tag
  | _ => true

theorem Key.possible_of_match {k : Key} {b : Subst} {pat : Atom}
    (starts : k.starts x) (h : matchValue [] pat x = some b) :
    k.possible pat = true := by
  rcases pat with name | name | ground | (_ | ⟨n | _ | _ | _,_⟩) <;> try rfl
  · have eq := match_symbol h
    cases k with
    | symbol tag => exact beq_iff_eq.mpr (Atom.symbol.inj (eq.1.symm.trans starts))
    | ctor tag =>
      obtain ⟨args,rfl⟩ := starts
      cases eq.1
  · by_cases plain : n = "cons"
    · simp [Key.possible,plain]
    obtain ⟨_,rfl,_⟩ := matched_form (head := n) plain h
    cases k with
    | symbol => cases starts
    | ctor tag =>
      obtain ⟨args,same⟩ := starts
      simp only [form, Atom.expression.injEq, List.cons.injEq,Atom.symbol.injEq] at same
      simp [Key.possible,same.1]

def checkedCases (p : Program) (head : String) (key : Key) (test : Atom → Bool) :=
  p.equations.all fun eq => eq.head != head || match eq.arguments with
    | first :: _ => !key.possible first || test eq.body
    | [] => true

theorem Invokes.body {k : Key} (distinct : separated p.equations = true)
    (fn : FunctionAt p head (args.length + 1)) (check : checkedCases p head k test = true)
    (starts : k.starts x) (run : Invokes p s head (x::args) t [a]) :
    ∃ b body, test body = true ∧ Gives p s b body t a := by
  obtain ⟨⟨name,params,body⟩,mem,rfl,b,matched,action⟩ := run.matched distinct fn
  have ok := List.all_eq_true.mp check _ mem
  cases params with
  | nil => cases SpaceSemantics.matchValues_sound matched
  | cons first tail =>
    cases SpaceSemantics.matchValues_sound matched with
    | cons h _ =>
      have possible := Key.possible_of_match starts (SpaceSemantics.matchValue_complete h)
      exact ⟨b,body,by simpa [possible] using ok,action⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial
