module

public import Mettapedia.Validation.Lean.PeTTa.TermTable

/-!
# Reading the metadata of a represented Lean expression

The graph relates a source expression to a reference in the actual
store. Each row has an earlier state at which its children were read.
The definition does not prescribe the computed marks. We recover
them by induction using the loaded equations.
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

open Mettapedia.Languages.Lean.Spec (Expr)
open Lean4Lean (VLevel)

structure RowAt (s : State) (id node marks : Atom) : Prop where
  found : ∃ rows, Stores s rows ∧ entries rows id = [⟨id,node,marks⟩]

inductive Created (p : Program) (u s : State) (id node : Atom) : Prop
  | issue {v : State} {actual : Atom} :
      Invokes p u "kernel:marks-of" [node] v [actual] →
      RowAt s id node actual → Created p u s id node

/-- Child references come from the store used for that creation. Sharing is
allowed. Names are read in the common prefix table of the declaration. -/
inductive Represents (p : Program) (m : Intern.Table) : State → Atom → Expr → Prop
  | bound {u s i n} :
      Created p u s i (Leaf.bound n).node → Represents p m s i (.bvar n)
  | sort {u s i l} :
      Created p u s i (Leaf.sort (Universe.term l)).node → Represents p m s i (.sort l)
  | const {u s i n c ls} :
      Intern.Path m (Intern.parts c) (number n) →
      Created p u s i (Leaf.const n (ls.map Universe.term)).node →
      Represents p m s i (.const c ls)
  | nat {u s i n} :
      Created p u s i (Leaf.nat n).node → Represents p m s i (.lit (.natVal n))
  | str {u s i} {x : String} :
      Created p u s i (Leaf.str (x.toList.map Char.toNat)).node →
      Represents p m s i (.lit (.strVal x))
  | app {u s i j k f a} :
      Represents p m u j f → Represents p m u k a →
      Created p u s i (Branch.app.node j k) → Represents p m s i (.app f a)
  | lam {u s i j k a b} :
      Represents p m u j a → Represents p m u k b →
      Created p u s i (Branch.lam.node j k) → Represents p m s i (.lam a b)
  | pi {u s i j k a b} :
      Represents p m u j a → Represents p m u k b →
      Created p u s i (Branch.pi.node j k) → Represents p m s i (.forallE a b)
  | letE {r u s i j k h l a v b} :
      Represents p m r j a → Represents p m r k v →
      Created p r u h (Branch.typed.node j k) → Represents p m u l b →
      Created p u s i (Branch.letE.node h l) → Represents p m s i (.letE a v b)
  | proj {r u s i j k n c field a} :
      Intern.Path m (Intern.parts c) (number n) →
      Created p r u j (Leaf.proj n field).node → Represents p m u k a →
      Created p u s i (Branch.app.node j k) → Represents p m s i (.proj c field a)

structure ViewCode (p : Program) : Prop where
  leaf : LeafCode p
  table : ReadsTerms p

variable {p : Program} {s t u : State} {id x a node marks : Atom}
  {m : Intern.Table} {e : Expr}

theorem ReadsTerms.lookup (code : ReadsTerms p) (h : RowAt s id node marks) :
    Applies p s "kernel:form" [id] s [node] ∧ Applies p s "kernel:marks" [id] s [marks] := by
  obtain ⟨rows,store,found⟩ := h.found
  have shape := code.node_at store id
  have value := code.marks_at store id
  rw [found] at shape value
  exact ⟨shape,value⟩

theorem Created.read (h : Created p u s id node) (code : ReadsTerms p)
    (act : Applies p u "kernel:marks-of" [node] u [marks]) :
    Applies p s "kernel:marks" [id] s [marks] := by
  cases h with
  | issue call found =>
    obtain ⟨_,rfl⟩ := act.identified call
    exact (code.lookup found).2

theorem Represents.metadata (code : ViewCode p) (rep : Represents p m s id e) :
    Applies p s "kernel:marks" [id] s [(Marks.summary e).row] := by
  have calcMarks := code.leaf.marks
  induction rep with
  | bound h => exact h.read code.table (calcMarks.bound _ _)
  | sort h =>
    cases h with
    | issue call found =>
      obtain ⟨_,_,eq,rfl⟩ := code.leaf.sort call
      cases Universe.term_injective eq
      exact (code.table.lookup found).2
  | const _ h =>
    cases h with
    | issue call found =>
      obtain ⟨_,_,eq,rfl⟩ := code.leaf.constant call
      cases List.map_injective_iff.mpr Universe.term_injective eq
      exact (code.table.lookup found).2
  | nat h => exact h.read code.table (calcMarks.plain _ (.nat _))
  | str h => exact h.read code.table (calcMarks.plain _ (.str _))
  | app _ _ h left right => exact h.read code.table (calcMarks.branch _ .app left right)
  | lam _ _ h left right => exact h.read code.table (calcMarks.branch _ .lam left right)
  | pi _ _ h left right => exact h.read code.table (calcMarks.branch _ .pi left right)
  | letE _ _ pair _ h type value body =>
    have inner := pair.read code.table (calcMarks.branch _ .typed type value)
    exact h.read code.table (calcMarks.branch _ .letE inner body)
  | proj _ f _ h arg =>
    have proj := f.read code.table (calcMarks.plain _ (.proj _ _))
    exact h.read code.table (calcMarks.branch (l := Marks.closed) _ .app proj arg)

theorem Represents.read (code : ViewCode p) (rep : Represents p m s id e)
    (run : Invokes p s "kernel:marks" [id] t [a]) :
    t = s ∧ a = (Marks.summary e).row :=
  (rep.metadata code).identified run

theorem Marks.row_injective : Function.Injective Marks.row := by
  rintro ⟨i,j,a,b⟩ ⟨k,l,c,d⟩ h
  simpa [Marks.row,form,number,Effects.boolean] using h

/-- Both shortcuts follow from the observed PeTTa result at this reference. -/
theorem Represents.guards (code : ViewCode p) (rep : Represents p m s id e) {r : Marks}
    (run : Invokes p s "kernel:marks" [id] t [r.row]) :
    t = s ∧ r.locals = 0 ∧
    (∀ i, r.bound ≤ i ↔ e.ClosedN i) ∧
    (∀ i, r.bound ≤ i → ∀ v, e.inst v i = e) ∧
    (r.levels = false ↔ e.LevelWF 0) ∧
    (r.levels = false → ∀ ls, e.instL ls = e) := by
  obtain ⟨rfl,same⟩ := rep.read code run
  obtain rfl := Marks.row_injective same
  exact ⟨rfl,Marks.no_locals e,Marks.bound_iff e,fun _ => Marks.skip_open,
    Marks.levels_iff e,Marks.skip_levels⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
