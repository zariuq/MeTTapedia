module

public import Mettapedia.GSLT.Compilation.Correctness.DependentVariadicProgram
public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicReindex

/-!
# Ordered transport across a change of clients

Compare two checked readings of the same selected source with nested
finite sets of extra queries. Every occurrence of every call made in
an old declaration travels to the corresponding new occurrence. The
additional queries may give old positions new numbers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Variadic

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic
  (Support Reading mentioned preserved Part)
open MovementTelescopes (Site)

private theorem compareRows {A B C : Type} {xs : List A} {ys : List B} {zs : List C}
    {p : A → B → Prop} {q : A → C → Prop} {r : B → C → Prop}
    (l : List.Forall₂ p xs ys) (t : List.Forall₂ q xs zs)
    (step : ∀ a b c, p a b → q a c → r b c) : List.Forall₂ r ys zs := by
  induction l generalizing zs with
  | nil => cases t; exact .nil
  | cons h _ ih =>
    cases t with
    | cons h' ht => exact .cons (step _ _ _ h h') (ih ht)

def Carried (s t : Support) (a b : Site) :=
  a.origin = b.origin ∧ a.statement.name = b.statement.name ∧
  List.Forall₂ (fun x y => Support.relocate s t x = some y ∧ y.args = x.args)
    (mentioned a.statement) (mentioned b.statement)

variable {raw : Files Atom} {pick : Option String} {xs ys zs : List Judgments.Call}
  {l : Checked raw pick xs} {r : Checked raw pick ys} {z : Checked raw pick zs}

theorem sites (more : xs ⊆ ys) :
    List.Forall₂ (Carried l.input.slots r.input.slots)
      l.theory.source.sites r.theory.source.sites := by
  have eq := congrArg Prod.snd (Except.ok.inj (l.input.original.symm.trans r.input.original))
  change l.input.syntaxParts = r.input.syntaxParts at eq
  have a := positions l
  rw [eq] at a
  apply compareRows a (positions r)
  intro x y w old new
  refine ⟨old.1.symm.trans new.1,old.2.1.symm.trans new.2.1,?_⟩
  apply compareRows old.2.2 new.2.2
  intro i j k ij ik
  exact ⟨((l.input.grow r.input more).square ij.1).mpr ik.1,ik.2.trans ij.2.symm⟩

abbrev positionOf {x : Judgments.Call} (a : RequestAt l x) :=
  (l.theory.judgments.get a.application.index).header.name

/-- A request is identified by its displayed position at this reading
and all of its original arguments, including the scope information. -/
def displayed {x : Judgments.Call} (a : RequestAt l x) : Judgments.Call :=
  ⟨positionOf a,x.args⟩

theorem readback {x : Judgments.Call} (a : RequestAt l x) :
    l.input.slots.call x = .ok (displayed a) := by
  rw [a.renamed]
  exact congrArg Except.ok (by
    obtain ⟨head,_⟩ := at_header a.read
    have args := (arguments a).1
    unfold displayed positionOf
    rw [head,← args])

theorem square {x : Judgments.Call} (a : RequestAt l x) (b : RequestAt r x)
    (more : xs ⊆ ys) :
    Support.relocate l.input.slots r.input.slots (displayed a) = some (displayed b) :=
  ((l.input.grow r.input more).square (readback a)).mpr (readback b)

theorem composition {x : Judgments.Call} (a : RequestAt l x) (more : xs ⊆ ys) (later : ys ⊆ zs) :
    (Support.relocate l.input.slots r.input.slots (displayed a)).bind
      (Support.relocate r.input.slots z.input.slots) =
      Support.relocate l.input.slots z.input.slots (displayed a) :=
  Support.composition (l.input.grow r.input more) (r.input.grow z.input later) (readback a)

theorem no_merging {x y : Judgments.Call} (a : RequestAt l x) (b : RequestAt r y) (more : xs ⊆ ys) :
    Support.relocate l.input.slots r.input.slots (displayed a) = some (displayed b) ↔ x = y := by
  rw [(l.input.grow r.input more).square (readback a)]
  exact ⟨fun h => r.input.slots.faithful x y _ h (readback b),by rintro rfl; exact readback b⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Variadic
