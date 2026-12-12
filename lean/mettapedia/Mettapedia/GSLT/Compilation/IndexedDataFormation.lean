module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Executable
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.TermRewriting

/-! # Static Transform formation for Peano-indexed constructor data

A state holds a list of pending judgments. Each rule consumes its first
judgment and installs the checks on the constructor's fields. Repeated
unknowns on the input require equality of the displayed and constructed
index. The matcher executes all six schemas with no external conditions.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedDataFormation
universe u

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm inst args2 RowFunction)
open RuleSyntax.ComputedConditions
open RuleSyntax.Machines (rowRule row_of_singleton)

/-- Shared notation for ground rows and their schematic counterparts. -/
class Row (X : Type) where
  tag : Nat → X
  app : X → X → X

instance : Row Expr := ⟨.sym,.app⟩
instance : Row Tm := ⟨fun n => .const (.sym n),fun f a => .app RowFunction.app (args2 f a)⟩
variable {X : Type} [Row X]

def universeRow : X := Row.tag 0
def natural : X := Row.tag 1
def zero : X := Row.tag 2
def successor (n : X) := Row.app (Row.tag 3) n
def vector (a n : X) := Row.app (Row.app (Row.tag 4) a) n
def nilVector (a : X) := Row.app (Row.tag 5) a
def consVector (a n x xs : X) := Row.app (Row.app (Row.app (Row.app (Row.tag 6) a) n) x) xs
def done : X := Row.tag 7
def pending (term type remaining : X) := Row.app (Row.app term type) remaining

/-- Canonical formation and introduction judgments. Payloads can themselves
be vectors, and every constructor explicitly carries its family parameter. -/
inductive Forms : Expr → Expr → Prop where
  | natural : Forms natural universeRow
  | zero : Forms zero natural
  | successor {n} : Forms n natural → Forms (successor n) natural
  | vector {a n} : Forms a universeRow → Forms n natural → Forms (vector a n) universeRow
  | nilVector {a} : Forms a universeRow → Forms (nilVector a) (vector a zero)
  | consVector {a n x xs} : Forms a universeRow → Forms n natural → Forms x a → Forms xs (vector a n) →
      Forms (consVector a n x xs) (vector a (successor n))

inductive Instruction where | formNat | introZero | introSucc | formVec | introNil | introCons
  deriving DecidableEq, Repr

def instructions : List Instruction := [.formNat,.introZero,.introSucc,.formVec,.introNil,.introCons]

/-- Variables 0–3 carry the family parameter, index, head and tail. The
last variable carries the remaining judgments. -/
def schema (i : Instruction) : Executable.Schema :=
  let a : Tm := .var 0
  let n : Tm := .var 1
  let x : Tm := .var 2
  let xs : Tm := .var 3
  let k : Tm := .var 4
  match i with
  | .formNat => ⟨pending natural universeRow k,[],k⟩
  | .introZero => ⟨pending zero natural k,[],k⟩
  | .introSucc => ⟨pending (successor n) natural k,[],pending n natural k⟩
  | .formVec => ⟨pending (vector a n) universeRow k,[],pending a universeRow (pending n natural k)⟩
  | .introNil => ⟨pending (nilVector a) (vector a zero) k,[],pending a universeRow k⟩
  | .introCons => ⟨pending (consVector a n x xs) (vector a (successor n)) k,[],
      pending a universeRow (pending n natural (pending x a (pending xs (vector a n) k)))⟩

def program : List Executable.Schema := instructions.map schema
def noBuiltins : Executable.Builtins := fun _ _ => []
def next (s : Expr) := Executable.successors noBuiltins program s

theorem ready (i : Instruction) : Executable.Ready (schema i).right [(schema i).left] (schema i).conditions := by
  cases i <;> decide +kernel

theorem next_rule_step (x y : Expr) : y ∈ next x ↔ ∃ r ∈ program,
    RelationStep noBuiltins.relates r.rule {x} {y} := by
  apply Executable.mem_program_successors
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact ready i

theorem next_iff (x y : Expr) :
    y ∈ next x ↔ ∃ i : Instruction, ∃ θ : Nat → Expr,
      inst θ (schema i).left = x ∧ inst θ (schema i).right = y := by
  rw [next_rule_step]
  constructor
  · rintro ⟨r,hr,θ,rest,split,_,_,_,out⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    have same : inst θ (schema i).left = x ∧ rest = 0 := by
      simpa [Executable.Schema.rule,rowRule] using row_of_singleton split
    exact ⟨i,θ,same.1,by simpa [Executable.Schema.rule,rowRule,same.2] using out.symm⟩
  · rintro ⟨i,θ,hx,hy⟩
    subst x
    subst y
    have member : i ∈ instructions := by cases i <;> simp [instructions]
    refine ⟨_,List.mem_map_of_mem member,θ,0,?_,?_,?_,?_,?_⟩
    · simp [Executable.Schema.rule,rowRule]
    · simp [Executable.Schema.rule,rowRule]
    · simp [Executable.Schema.rule,rowRule,RuleSyntax.Presentation.Schematic.equationsOf]
    · cases i <;> simp [schema,Executable.Schema.rule]
    · simp [Executable.Schema.rule,rowRule]

/-- The same unguarded schematic rules in the root-rewrite representation
used by the occurrence-aware Transform step. -/
def rootSchemas : List (Tm × Tm) := instructions.map fun i => ((schema i).left,(schema i).right)

theorem next_root_step (x y : Expr) : y ∈ next x ↔ RuleSyntax.Machines.RootStep rootSchemas x y := by
  rw [next_iff]
  constructor
  · rintro ⟨i,θ,left,right⟩
    have mem : i ∈ instructions := by cases i <;> simp [instructions]
    exact ⟨_,List.mem_map_of_mem mem,θ,left,right⟩
  · rintro ⟨p,hp,θ,left,right⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨i,θ,left,right⟩

private theorem right_vars_bound (i : Instruction) :
    RuleSyntax.Machines.unknowns (schema i).right ⊆ RuleSyntax.Machines.unknowns (schema i).left := by
  cases i <;> decide +kernel

/-- An installation hosted by the physical step has the existing two-way
operational correspondence with root rewrites of the worklist row. -/
def physicalCorrespondence (O : Type u) [DecidableEq O] [Infinite O] :=
  RuleSyntax.Machines.rootCorrespondence (O := O) (schemas := rootSchemas) (by
    intro p hp x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact right_vars_bound i hx)

private inductive ReadyStack : Expr → Prop where
  | done : ReadyStack done
  | pending {t ty k} : Forms t ty → ReadyStack k → ReadyStack (pending t ty k)

private theorem ready_pending {t ty k : Expr} :
    ReadyStack (pending t ty k) ↔ Forms t ty ∧ ReadyStack k := by
  constructor
  · intro h
    cases h with | pending ht hk => exact ⟨ht,hk⟩
  · exact fun ⟨ht,hk⟩ => .pending ht hk

private theorem previous {x y : Expr} (edge : y ∈ next x) (ok : ReadyStack y) : ReadyStack x := by
  obtain ⟨i,θ,rfl,rfl⟩ := (next_iff ..).mp edge
  cases i with
  | formNat => exact .pending .natural ok
  | introZero => exact .pending .zero ok
  | introSucc =>
    obtain ⟨h,k⟩ := ready_pending.mp ok
    exact .pending (.successor h) k
  | formVec =>
    obtain ⟨a,r⟩ := ready_pending.mp ok
    obtain ⟨n,k⟩ := ready_pending.mp r
    exact .pending (.vector a n) k
  | introNil =>
    obtain ⟨a,k⟩ := ready_pending.mp ok
    exact .pending (.nilVector a) k
  | introCons =>
    obtain ⟨a,r⟩ := ready_pending.mp ok
    obtain ⟨n,r⟩ := ready_pending.mp r
    obtain ⟨head,r⟩ := ready_pending.mp r
    obtain ⟨tail,k⟩ := ready_pending.mp r
    exact .pending (.consVector a n head tail) k

/-- A constructor tree has one instruction per head symbol. The expected
type contributes no fuel; it participates in matching. -/
def budget : Expr → Nat
  | .app f a => budget f + budget a
  | _ => 1

def runWith (rules : List Executable.Schema) : Nat → Expr → Bool
  | 0, s => decide (s = done)
  | n+1, s => (Executable.successors noBuiltins rules s).any (runWith rules n)

abbrev run := runWith program

private theorem run_sound : ∀ {n : Nat} {s : Expr}, run n s = true → ReadyStack s
  | 0, s, h => by
    have eq : s = done := by simpa [run,runWith] using h
    exact eq ▸ .done
  | n+1, s, h => by
    obtain ⟨t,member,found⟩ := List.any_eq_true.mp h
    exact previous member (run_sound found)

private def assignment (a n x xs k : Expr) : Nat → Expr
  | 0 => a | 1 => n | 2 => x | 3 => xs | _ => k

private theorem tick (i : Instruction) (θ : Nat → Expr) {fuel : Nat}
    (h : run fuel (inst θ (schema i).right) = true) :
    run (fuel+1) (inst θ (schema i).left) = true :=
  List.any_eq_true.mpr ⟨_,(next_iff ..).mpr ⟨i,θ,rfl,rfl⟩,h⟩

private theorem run_complete {term type : Expr} (formed : Forms term type) :
    ∀ (k : Expr) (f : Nat), run f k = true → run (budget term + f) (pending term type k) = true := by
  induction formed with
  | natural =>
    intro k f h
    change run (1+f) (pending natural universeRow k) = true
    rw [Nat.add_comm 1 f]
    exact tick .formNat (assignment k k k k k) h
  | zero =>
    intro k f h
    change run (1+f) (pending zero natural k) = true
    rw [Nat.add_comm 1 f]
    exact tick .introZero (assignment k k k k k) h
  | @successor n hn ih =>
    intro k f h
    have size : budget (successor n) + f = (budget n+f)+1 := by
      change 1 + budget n + f = _
      omega
    rw [size]
    exact tick .introSucc (assignment k n k k k) (ih k f h)
  | @vector a n ha hn ia inn =>
    intro k f h
    have size : budget (vector a n) + f = (budget a+(budget n+f))+1 := by
      change 1 + budget a + budget n + f = _
      omega
    rw [size]
    exact tick .formVec (assignment a n k k k) (ia _ _ (inn k f h))
  | @nilVector a ha ih =>
    intro k f h
    have size : budget (nilVector a) + f = (budget a+f)+1 := by
      change 1 + budget a + f = _
      omega
    rw [size]
    exact tick .introNil (assignment a k k k k) (ih k f h)
  | @consVector a n x xs _ _ _ _ ia inn ix ixs =>
    intro k f h
    have size : budget (consVector a n x xs) + f =
        (budget a+(budget n+(budget x+(budget xs+f))))+1 := by
      change 1 + budget a + budget n + budget x + budget xs + f = _
      omega
    rw [size]
    exact tick .introCons (assignment a n x xs k) (ia _ _ (inn _ _ (ix _ _ (ixs k f h))))

/-- Execute the fixed Transform program on a closed proposed judgment. -/
def check (term type : Expr) := run (budget term) (pending term type done)

theorem check_iff (term type : Expr) : check term type = true ↔ Forms term type := by
  constructor
  · exact fun h => (ready_pending.mp (run_sound h)).1
  · intro h
    simpa [check] using run_complete h done 0 (by rfl)

def numeral : Nat → Expr
  | 0 => zero
  | n+1 => successor (numeral n)

def vectorLiteral (a : Expr) : List Expr → Expr
  | [] => nilVector a
  | x :: xs => consVector a (numeral xs.length) x (vectorLiteral a xs)

theorem numeral_formed (n : Nat) : Forms (numeral n) natural := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .successor ih

theorem literal_formed {a : Expr} (h : Forms a universeRow) (xs : List Expr)
    (elements : ∀ x ∈ xs, Forms x a) : Forms (vectorLiteral a xs) (vector a (numeral xs.length)) := by
  induction xs with
  | nil => exact .nilVector h
  | cons x xs ih =>
    exact .consVector h (numeral_formed xs.length) (elements _ List.mem_cons_self)
      (ih fun y hy => elements y (List.mem_cons_of_mem _ hy))

theorem literal_index {a index : Expr} (xs : List Expr) (h : Forms (vectorLiteral a xs) (vector a index)) :
    index = numeral xs.length := by
  cases xs with
  | nil => cases h; rfl
  | cons x xs => cases h; rfl

theorem literal_check_iff {a index : Expr} (formed : Forms a universeRow) (xs : List Expr)
    (elements : ∀ x ∈ xs, Forms x a) :
    check (vectorLiteral a xs) (vector a index) = true ↔ index = numeral xs.length := by
  rw [check_iff]
  exact ⟨literal_index xs,fun h => h ▸ literal_formed formed xs elements⟩

end Mettapedia.GSLT.Compilation.IndexedDataFormation
