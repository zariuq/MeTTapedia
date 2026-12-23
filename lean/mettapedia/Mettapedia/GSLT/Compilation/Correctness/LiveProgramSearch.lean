module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramInd
public import Mettapedia.GSLT.Compilation.Correctness.SchematicFamilies

/-!
# Uniform positive search for the public history of a live execution

A public word records every schematic root witness and target, with
an explicit entry for each change of representative. The executable
test at a finite search stage does not have to decide conversion.
The equivalence below retains the selected witnesses. It hides the
choice of internal conversion depth and the private continuation log.
The question of enumerating arbitrary contextual policies is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Selected)
open CallConversion (RequestAt)
open ScopedPremiseCorrespondence (answer Response)

universe u

variable {I : Type} (languages : I → Stage) [DecidableEq I]
  {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)
open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (witness pattern)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion (dataOf)
open Mettapedia.GSLT.Control.ResumableSearch (Walk)
open Mettapedia.GSLT.Control.FairOccurrenceEnumeration (Enumerates)
open SchematicEnumeration (ProviderEnumerable)
open SchematicFamilies (equational)

abbrev PublicWord := List (Option Witness × Pattern)

/-- Silent changes contribute no root call. -/
def roots (i : I) : Pattern → PublicWord → List (I × Event)
  | _,[] => []
  | _,(none,z)::rest => roots i z rest
  | x,(some w,z)::rest => (i,Derived.root x w z) :: roots i z rest

def boundaries (i : I) : Pattern → PublicWord → Pattern → Prop
  | x,[],y => x = y
  | x,(none,z)::rest,y =>
    ConditionalExecution.conversion (languages i).result.program x z ∧ boundaries i z rest y
  | _,(some _,z)::rest,y => boundaries i z rest y

def Submitted (start : I × Pattern) (p : Pattern × PublicWord) :=
  boundaries languages start.1 start.2 p.2 p.1 ∧
  ∃ ps, ps.map Packet.erase = roots start.1 start.2 p.2 ∧ accepted languages X a prior ps

def Edge (i : I) (x : Pattern) : Option Witness → Pattern → Prop
  | none,y => Equivalent (languages i).provider (languages i).definition x y
  | some w,y => Event.declared (languages i) x w y

omit [DecidableEq I] in
theorem root_iff (i : I) (x : Pattern) (w : Witness) (y : Pattern) :
    Event.program (languages i) (Derived.root x w y) ↔ Event.declared (languages i) x w y := by
  rw [Event.check_iff]
  exact ⟨fun h => h.2.1.actual,fun h => ⟨rfl,.root h,rfl⟩⟩

theorem submitted_iff (i : I) (x : Pattern) (log : PublicWord) (y : Pattern) :
    Submitted languages X a prior (i,x) (y,log) ↔ Walk (Edge languages i) x log y := by
  simp only [Submitted,submit]
  induction log generalizing x with
  | nil => simp [Walk,boundaries,roots]
  | cons edge tail ih =>
    rcases edge with ⟨_|w,z⟩
    · have eq : ConditionalExecution.conversion (languages i).result.program x z ↔
          Equivalent (languages i).provider (languages i).definition x z :=
        ConditionalExecution.conversion_iff _ _ _ _ _
      rw [Walk,Edge,boundaries,roots,eq,and_assoc,ih]
    · simp only [Walk,Edge,boundaries,roots,List.forall_mem_cons,root_iff]
      rw [and_left_comm,ih]

variable [Coded I]

omit [DecidableEq I] in
theorem contractions
    (provider : ProviderEnumerable fun i => (languages i).provider)
    (data : CodeComputable fun i => dataOf (languages i).definition)
    (readings : CodeComputable fun i => equational (languages i).reading) :
    EnumerableOnCodes fun (s : I × Pattern) (p : Witness × Pattern) =>
      Edge languages s.1 s.2 (some p.1) p.2 := by
  refine (EnumerableOnCodes.select (test := fun s : I × Pattern =>
      equational (languages s.1).reading) (readings.comp fst)
    (SchematicConversion.family_presentation (language := fun i => (languages i).definition) provider
      ((fst.comp data).of_eq fun _ => rfl))
    (SchematicConversion.family_declared (language := fun i => (languages i).definition)
      provider data)).of_iff ?_
  intro s p
  rw [Edge,Event.declared]
  unfold ScopedContexts.policy
  cases (languages s.1).reading <;> rfl

omit [DecidableEq I] in
theorem list_edges
    (provider : ProviderEnumerable fun i => (languages i).provider)
    (data : CodeComputable fun i => dataOf (languages i).definition)
    (readings : CodeComputable fun i => equational (languages i).reading) :
    ∃ next : ℕ → I × Pattern → List (Option Witness × Pattern), CodeComputable₂ next ∧
      ∀ i x w y, Edge languages i x w y ↔ ∃ n, (w,y) ∈ next n (i,x) := by
  obtain ⟨steps,cs,law⟩ := CodedWalks.supply (witness.pair pattern)
    (contractions languages provider data readings)
  obtain ⟨changes,ce,equations⟩ := CodedWalks.supply pattern
    (SchematicConversion.family_conversion (language := fun i => (languages i).definition)
      provider data)
  let list (n : ℕ) (z : I × Pattern) :=
    ((steps n z).map (fun p => (some p.1,p.2))) ++ ((changes n z).map fun y => (none,y))
  refine ⟨list,list_append (list_map (image := fun _ p => (some p.1,p.2)) cs
    (pair (option_some (fst.comp snd)) (snd.comp snd)))
    (list_map (image := fun _ y => (none,y)) ce (pair option_none snd)),?_⟩
  intro i x w y
  cases w with
  | none => simpa [list,Edge] using equations (i,x) y
  | some w => simpa [list] using law (i,x) (w,y)

/-- One numerical program covers a possibly infinite family, including
the internal equation policy. A positive word stays on every later page. -/
theorem uniform
    (provider : ProviderEnumerable fun i => (languages i).provider)
    (data : CodeComputable fun i => dataOf (languages i).definition)
    (readings : CodeComputable fun i => equational (languages i).reading) :
    ∃ pages : ℕ → I × Pattern → List (Pattern × PublicWord), CodeComputable₂ pages ∧
      ∀ s, Enumerates (fun n => pages n s) (Submitted languages X a prior s) := by
  obtain ⟨next,eff,law⟩ := list_edges languages provider data readings
  refine ⟨CodedWalks.logs next,CodedWalks.logs_computable eff,?_⟩
  rintro ⟨i,x⟩
  have eq : Submitted languages X a prior (i,x) =
      fun p => Walk (Edge languages i) x p.2 p.1 := by
    funext p
    exact propext (submitted_iff ..)
  rw [eq]
  exact CodedWalks.logs_exact law _

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
