module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameOuter
public import Mettapedia.GSLT.Control.TemplateOrigins

/-!
# A source occurrence under binders as an ambient template leaf

The marker crosses exactly the declared binder depths. Closing an
opening can introduce new local indices in the surrounding term.
It preserves the pre-existing ambient position at the marked hole.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

open SyntaxAction.Occurrences (Address From slot live mem_live read read_iff)
open Substitution (closeFVar)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (closeNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector)

def track : Slot A → Address
  | .arg _ left _ | .element _ left _ _ => [left.length]
  | .scope p => [p.left.length,0]

def names : Slot A → List (List String)
  | .scope p => [p.names]
  | _ => []

def address (ss : Context A) : Address := ss.flatMap track
def openings (ss : Context A) := ss.flatMap names
def arity (ss : Context A) := (openings ss).flatten.length

/-- At the hole use a fresh ambient position, outside every binder of
the chosen context. Ambient occurrences elsewhere, including other
occurrences of position zero, will be separated by their addresses. -/
def shape (ss : Context A) := wrap ss (.bvar (arity ss))

theorem closing {p : Address} {x : Pattern} {n : ℕ} (hit : slot p x = some n)
    (k : ℕ) (s : String) : slot p (closeFVar k s x) = some n := by
  induction p generalizing x n k with
  | nil =>
    cases x <;> simp only [slot,reduceCtorEq] at hit
    rw [closeFVar,slot];exact hit
  | cons i p ih =>
    cases x with
    | bvar | fvar => contradiction
    | apply c xs | collection _ xs _ =>
      obtain ⟨z,atZ,h⟩ := Option.bind_eq_some_iff.mp hit
      simp only [closeFVar,slot,List.getElem?_map,atZ,Option.map_some,Option.bind_some]
      exact ih h k
    | lambda _ t | multiLambda _ _ t =>
      cases i with
      | succ => contradiction
      | zero =>
        obtain ⟨j,atJ,endAt⟩ := Option.bind_eq_some_iff.mp hit
        rw [closeFVar,slot]
        exact Option.bind_eq_some_iff.mpr ⟨j,ih atJ _,endAt⟩
    | subst b t =>
      match i with
      | 0 =>
        obtain ⟨j,atJ,endAt⟩ := Option.bind_eq_some_iff.mp hit
        rw [closeFVar,slot]
        exact Option.bind_eq_some_iff.mpr ⟨j,ih atJ _,endAt⟩
      | 1 => rw [closeFVar,slot];exact ih hit _
      | _+2 => contradiction

theorem closing_many {p : Address} {x : Pattern} {n : ℕ} (hit : slot p x = some n)
    (k : ℕ) (ss : List String) : slot p (closeNames k ss x) = some n := by
  induction ss generalizing k x with
  | nil => exact hit
  | cons s ss ih => exact ih (closing hit k s) _

theorem hole (ss : Context A) (e : Event) (ok : accepts ss e) (j : ℕ) :
    slot (address ss) (wrap ss (.bvar (j + arity ss))) = some j := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨earlier,here⟩ := Bool.and_eq_true_iff.mp ok
    cases s with
    | arg op left right =>
      change slot (left.length :: address ss)
        (args op left right (wrap ss (.bvar (j+arity ss)))) = some j
      refine Option.bind_eq_some_iff.mpr ⟨_,?_,ih earlier j⟩
      erw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
    | element k left right rest =>
      change slot (left.length :: address ss)
        (members k left right rest (wrap ss (.bvar (j+arity ss)))) = some j
      refine Option.bind_eq_some_iff.mpr ⟨_,?_,ih earlier j⟩
      erw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
    | scope p =>
      simp only [Slot.accepts,Port.accepts,Bool.and_eq_true,decide_eq_true_eq] at here
      have hd := here.1.1.1.1.1.2
      have size : j + arity (.scope p :: ss) = j + p.names.length + arity ss := by
        simp [arity,openings,names]
      rw [size]
      have opened := closing_many (ih earlier (j+p.names.length)) 0 p.names
      obtain ⟨⟨n,t⟩,atBinder,len⟩ := Option.map_eq_some_iff.mp hd
      change n = p.names.length at len
      subst n
      change slot (p.left.length :: 0 :: address ss)
        (p.wrap (wrap ss (.bvar (j+p.names.length+arity ss)))) = _
      simp [Port.wrap,args,slot]
      rcases binderOf_eq_some atBinder with ⟨label,h,u⟩|⟨labels,h⟩
      · simp only [Port.bind,h,withBody_lambda,slot,Port.body,opened]
        simp [SyntaxAction.Occurrences.outer,u]
      · simp only [Port.bind,h,withBody_multiLambda,slot,Port.body,opened]
        simp [SyntaxAction.Occurrences.outer]

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
