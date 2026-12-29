module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CopyGroup
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Restoring constructors at the end of nested expansion

The fresh declaration, its expansion and the container each have a
constructor table. Combining the actual copy, nested, repeats and
repeated judgments identifies the position of each imported constructor
in the final expansion, including after any earlier groups.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RestoredGroups
open ConstructorLookup (Row first done)
open ConstructorFormation (repeats RowReady)
open Elimination (block whereAt)
open UnseenValues (head convert)
open RepeatedRows (Item group Aligned Admissible)
open NestedExpansion (ask copy prepend)
open CopiedConstructors (copied advance nameAt)
open ContainerInstance (applyArgs underHead)
open CopyGroup (at_table)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

/-- Typed premises may be available locally. Neither an earlier
declaration nor a fresh variable can shortcut a table traversal. -/
structure Clear (a : J B Γ) : Prop where
  group : CopyGroup.Clear a
  copied : CopiedConstructors.Clear a
  expansion : NestedExpansion.Clear a
  formed : ConstructorFormation.Clear a
  tail : RepeatedTail.Clear a
  rows : RepeatedRows.Clear a

theorem issued {N : Type} {lib : List (N × Files.Says N)} : ∀ a, Files.Issued lib a → Clear a := by
  rintro _ ⟨_,_,rfl⟩
  constructor <;> nofun

theorem levels (N : Type) (n : Nat) : ∀ a ∈ Ordinary.context N n, Clear a := by
  induction n with
  | zero => exact fun _ mem => (List.not_mem_nil mem).elim
  | succ n ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl | rest
    · constructor <;> nofun
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp rest
    exact ⟨(ih a prior).group,(ih a prior).copied,(ih a prior).expansion,
      (ih a prior).formed,(ih a prior).tail,(ih a prior).rows⟩

theorem parameter {hs : Facts Judged B Γ} (clean : ∀ a ∈ hs, Clear a)
    (t : T B Γ expr) : ∀ j ∈ Elimination.inside hs t, Clear j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | rest
  · constructor <;> nofun
  obtain ⟨a,prior,rfl⟩ := List.mem_map.mp rest
  exact ⟨(clean a prior).group,(clean a prior).copied,(clean a prior).expansion,
    (clean a prior).formed,(clean a prior).tail,(clean a prior).rows⟩

theorem former {hs : Facts Judged B Γ} (clean : ∀ a ∈ hs, Clear a)
    (t : T B Γ expr) : ∀ j ∈ BlockFormation.withFormer hs t, Clear j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | rest
  · constructor <;> nofun
  exact parameter clean t j rest

theorem enter {Δ : List (Ty H V)} (p : FormationSpine.Header B Γ Δ)
    {hs : Facts Judged B Γ} (clean : ∀ a ∈ hs, Clear a) :
    ∀ a ∈ FormationSpine.enter p hs, Clear a := by
  induction p with
  | stop => exact clean
  | parameter a _ ih => exact ih (parameter clean a)
  | former a _ ih => exact ih (former clean a)

noncomputable def lastTable (rows : List (Row B Γ)) (suffix : List (List (Item B Γ))) :=
  whereAt noSorts (rows.foldr Row.write (repeats (RepeatedRows.table suffix)))

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
    (l : T B Γ level) (e : T B Γ elimination) (g : T B Γ head) (k : T B Γ ConstructorLookup.pos)
    (q : T B (head :: Γ) expr)
    (rows : List (Row B Γ)) (s : T B Γ seqTy)
    (ends : s = done ∨ ∃ h, s = repeats h)
    (left right : List (Row B Γ)) (fresh actual prior : List (List (Item B Γ)))

include clean quiet ends

/-- At the last group's boundary the pending table disappears.
The earlier groups keep their positions and every new constructor
has to match the corresponding position in this container. -/
theorem finish_iff :
    From A ⟨Γ,hs,copy l e g k q (whereAt noSorts (rows.foldr Row.write s))
      (lastTable left fresh) (lastTable right actual) (prepend prior)⟩ ↔
      (∀ a ∈ rows, a.permission.isSome → From A ⟨Γ,hs,EliminationTags.ask .bounded e⟩) ∧
      (∀ a ∈ left, RowReady (From A) hs l e a) ∧
      Aligned (Aligned (Admissible (From A) hs l e)) fresh actual
        (prior ++ copied g q first rows) := by
  rw [at_table (fun a h => (clean a h).group) (fun a h => (quiet a h).group)
      l e g k q (fun a h => (clean a h).copied) (fun a h => (quiet a h).copied) _ s ends]
  refine and_congr_right (fun _ => ?_)
  exact NestedExpansion.finish_tables
    (fun a h => (clean a h).expansion) (fun a h => (quiet a h).expansion) l e
    (fun a h => (clean a h).formed) (fun a h => (quiet a h).formed)
    (fun a h => (clean a h).tail) (fun a h => (quiet a h).tail)
    (fun a h => (clean a h).rows) (fun a h => (quiet a h).rows)
    left right fresh actual _


section
variable {args : List (T B Γ expr)}
  (step : From A ⟨Γ,hs,copy l e g k (underHead args) (whereAt noSorts (rows.foldr Row.write s))
    (lastTable left fresh) (lastTable right actual) (prepend prior)⟩)

include step

theorem at_origin {i j : Nat} {member : Row B Γ} {type : T B Γ expr}
    (family : rows[i]? = some member) (field : member.fields[j]? = some type) :
    ∃ ys zs y z,
      fresh[prior.length + i]? = some ys ∧ actual[prior.length + i]? = some zs ∧
      ys[j]? = some y ∧ zs[j]? = some z ∧
      z.1 = applyArgs (UnseenValues.const (nameAt noSorts g (advance first i) (advance first j))) args ∧
      From A ⟨Γ,hs,FieldFormation.fields y.2 l e⟩ ∧
      ∃ u, From A ⟨Γ,hs,convert type z.2 (UnseenValues.sortAt noSorts u)⟩ := by
  let stored := prior ++ copied g (underHead args) first rows
  let value := applyArgs (UnseenValues.const (nameAt noSorts g (advance first i) (advance first j))) args
  have observed : (stored[prior.length + i]?.bind fun xs => xs[j]?) = some (value,type) := by
    unfold stored
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      CopiedConstructors.original,family]
    simp [field,value]
  obtain ⟨groupHere,occurs,atIndex⟩ := Option.bind_eq_some_iff.mp observed
  have aligned : Aligned (Aligned (Admissible (From A) hs l e)) fresh actual stored :=
    ((finish_iff clean quiet l e g k (underHead args) rows s ends left right fresh actual prior).mp step).2.2
  obtain ⟨sa,sb,atGroup⟩ := aligned
  have index := (List.getElem?_eq_some_iff.mp occurs).1
  have leftFits : prior.length + i < fresh.length := by omega
  have rightFits : prior.length + i < actual.length := by omega
  have lf := List.getElem?_eq_getElem leftFits
  have rf := List.getElem?_eq_getElem rightFits
  obtain ⟨na,nb,read⟩ := atGroup lf rf occurs
  have place := (List.getElem?_eq_some_iff.mp atIndex).1
  have fi : j < fresh[prior.length+i].length := by omega
  have gi : j < actual[prior.length+i].length := by omega
  have fy := List.getElem?_eq_getElem fi
  have gz := List.getElem?_eq_getElem gi
  exact ⟨_,_,_,_,lf,rf,fy,gz,read fy gz atIndex⟩

/-- The expected constructor comes from the earlier declaration.
A substitute with the same type at a different position is insufficient. -/
theorem wrong_name {i j : Nat} {member : Row B Γ} {type : T B Γ expr}
    (family : rows[i]? = some member) (field : member.fields[j]? = some type)
    {zs : List (Item B Γ)} {z : Item B Γ}
    (atGroup : actual[prior.length + i]? = some zs) (atField : zs[j]? = some z)
    (changed : z.1 ≠ applyArgs (UnseenValues.const
      (nameAt noSorts g (advance first i) (advance first j))) args) : False := by
  obtain ⟨_,_,_,_,_,groupAt,_,fieldAt,identity,_⟩ :=
    at_origin clean quiet l e g k rows s ends left right fresh actual prior step family field
  cases Option.some.inj (groupAt.symm.trans atGroup)
  cases Option.some.inj (fieldAt.symm.trans atField)
  exact changed identity

end

end RestoredGroups
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
