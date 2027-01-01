module

public import Mettapedia.GSLT.Compilation.BottomUp.ResidualRows
public import Mettapedia.GSLT.Compilation.BottomUp.DiscoveryPaths

/-!
# A recursive residual function with overlapping inferences

A visitor reports one answer per list position. The second version also
reports each head *after* visiting its tail. It therefore changes both
the number and the order of the answers. Discovery makes two functions
for all finite input lists without inspecting a single list element.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Residual.Visit

open AnswerSearch Discovery Dispatch

inductive Query where
  | visit (xs : List String)
  | each (xs : List String)

inductive Key where
  | visitor
  | positions
  deriving DecidableEq

open Key

def arguments : Split Query Key (List String) where
  key
    | .visit _ => visitor
    | .each _ => positions
  hold
    | .visit xs | .each xs => xs
  fill
    | visitor, xs => some (.visit xs)
    | positions, xs => some (.each xs)
  recover q := by cases q <;> rfl

def symbol : Key → Bool
  | visitor => true
  | positions => false

def delegate : Row Key Query String :=
  ⟨some visitor, fun
    | .visit xs => [.use (.each xs) .give]
    | .each _ => []⟩

def first : Row Key Query String :=
  ⟨some positions, fun
    | .each (x :: _) => [.give x]
    | _ => []⟩

def tail : Row Key Query String :=
  ⟨some positions, fun
    | .each (_ :: xs) => [.use (.each xs) .give]
    | _ => []⟩

def rows (twice : Bool) :=
  [delegate, first, tail] ++ if twice then [first] else []

abbrev definition (twice : Bool) := (Row.raw (rows twice)).definition

def calls (_ : Key) := [positions]

def table := [positions, visitor]

theorem discover :
    Paths.Walk Eq calls [] (Paths.initial [visitor]) (.made table) 3 := by
  apply Paths.Walk.expand (by simp) (by simp [Paths.Allows])
  apply Paths.Walk.expand (by decide) (by simp [Paths.Allows])
  exact .hit (by decide) .done

def vacant (_ : Bool × List String) : Option (Code (Bool × List String) String) := none

theorem covers (twice : Bool) (q : Query) : Row.Covers arguments.key (rows twice) q := by
  cases twice <;> cases q <;>
    simp [Row.Covers, Row.applies, rows, arguments, delegate, first, tail]

theorem ready (twice : Bool) :
    Ready arguments (rows twice) [] symbol table vacant calls := by
  refine ⟨?_, fun _ _ => rfl, fun q _ => covers twice q, ?_⟩
  · intro i _ j _ eq
    cases i <;> cases j <;> simp_all [symbol]
  intro q _
  rw [family_at _ _ _ _ (covers twice q)]
  cases q with
  | visit xs => cases twice <;> exact ⟨⟨List.mem_cons_self, fun _ => trivial⟩, trivial⟩
  | each xs =>
    cases xs with
    | nil => cases twice <;> trivial
    | cons x xs =>
      cases twice
      · exact ⟨trivial, ⟨List.mem_cons_self, fun _ => trivial⟩, trivial⟩
      · exact ⟨trivial, ⟨List.mem_cons_self, fun _ => trivial⟩, trivial, trivial⟩

def program (twice : Bool) : Equations (Bool × List String) String :=
  install arguments symbol table (family arguments (rows twice) []) vacant

theorem returns (twice : Bool) (o : Order) (xs : List String) (bag : Multiset String) :
    (program twice).Returns o (true,xs) bag ↔ (definition twice).Ends o (.visit xs) bag :=
  (ready twice).returns discover.share o (q := .visit xs) (.root List.mem_cons_self) bag

/-- Each child call below the binder carries the tail, never the head
or the old argument. -/
theorem entry (twice : Bool) (q : Query) :
    program twice (arguments.call symbol q) =
      (compile (definition twice) q).subst (fun i => .call (arguments.call symbol i)) := by
  have known : arguments.key q ∈ table := by cases q <;> simp [arguments, table]
  exact ((ready twice).installed discover.share).lookup known

end Mettapedia.GSLT.Compilation.BottomUp.Residual.Visit
