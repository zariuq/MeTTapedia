module

public import Mettapedia.GSLT.Compilation.Correctness.CapturedValues
public import Mettapedia.GSLT.Compilation.Correctness.GuardedFamilies

/-!
# Receiving contextual parameters at their original binding sites

Each value is supplied in the telescope of the first matching occurrence
or the explicitly declared telescope. For an undirected law, the
common telescope is symmetric. The receiver checks the use of
intervening variables by strengthening. Every compact assignment is
obtained from exactly one accepted tuple of original values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.SourceBindings

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations ParameterTerms arity frame)
open ImplicitArguments (Telescope)

variable {H : Sorts} {U V : Type} {d : Declarations H}

def telescopeAt (E : ParametricSource.Environment d U) (x : String × Ty H U) :
    Telescope (Ty H U) :=
  match E.dependencies.lookup x.1 with
  | some n =>
    let bs := (ParametricSource.telescope n x.2).1
    Telescope.mk bs bs List.suffix_rfl
  | none => (E.captures.lookup x.1).getD ⟨[],[],List.suffix_rfl⟩

theorem parameters (E : ParametricSource.Environment d U) (x : String × Ty H U) :
    (telescopeAt E x).parameters = (arity E x).1 := by
  unfold arity telescopeAt
  cases E.dependencies.lookup x.1 <;> cases E.captures.lookup x.1 <;> rfl

variable (s : Site d) (σ : ArgumentsAt d (V := V) s.position)
  (B : Frame (objects d V)) (Ω : List (Ty H V))

abbrev env := Scope d s.position s.arguments
abbrev Slot := Fin (env s).context.length
abbrev signatureAt :=
  (SortInstantiation.change (constructors d) (relations d) σ).frame (frame (env s))

def location (i : Slot s) :=
  (telescopeAt (env s) ((env s).context.get i)).map (Ty.subst σ)

theorem location_parameters (i : Slot s) :
    (location s σ i).parameters = ((signatureAt s σ).arity i).1 :=
  congrArg (List.map (Ty.subst σ)) (parameters (env s) _)

/-- A candidate can mention any parameter available where the value
was first matched. -/
abbrev Candidate := (i : Slot s) → Term (ParameterTerms (constructors d) B)
  ((location s σ i).home ++ Ω) ((signatureAt s σ).arity i).2

abbrev Actual := AssignmentAt d B Ω s.position s.arguments σ

def expand (θ : Actual s σ B Ω) : Candidate s σ B Ω :=
  fun i => (location s σ i).expand (S := ParameterTerms (constructors d) B) (Ω := Ω)
    (castTermCtx (T := ParameterTerms (constructors d) B)
    (congrArg (· ++ Ω) (location_parameters s σ i).symm) (θ i))

def slot (v : Candidate s σ B Ω) (i : Slot s) :
    Option (Term (ParameterTerms (constructors d) B)
      (((signatureAt s σ).arity i).1 ++ Ω) ((signatureAt s σ).arity i).2) :=
  ((location s σ i).receive (S := ParameterTerms (constructors d) B) (Ω := Ω) (v i)).map
    (castTermCtx (T := ParameterTerms (constructors d) B) (congrArg (· ++ Ω) (location_parameters s σ i)))

private theorem cast_back {S : Signature} {Γ Δ : Ctx S} (e : Γ = Δ) {a : S.Srt}
    (t : Term S Γ a) :
    castTermCtx e.symm (castTermCtx e t) = t := by cases e; rfl

theorem slot_iff (v : Candidate s σ B Ω) (θ : Actual s σ B Ω) (i : Slot s) :
    slot s σ B Ω v i = some (θ i) ↔ expand s σ B Ω θ i = v i := by
  let e := congrArg (· ++ Ω) (location_parameters s σ i)
  unfold slot expand
  rw [Option.map_eq_some_iff,← Telescope.receive_iff]
  constructor
  · rintro ⟨x,ok,eq⟩
    rw [← eq,cast_back (S := ParameterTerms (constructors d) B) e]
    exact ok
  · intro h
    exact ⟨_,h,cast_back (S := ParameterTerms (constructors d) B) e.symm (θ i)⟩

def read (v : Candidate s σ B Ω) : Option (Actual s σ B Ω) :=
  if ready : ∀ i : Slot s, (slot s σ B Ω v i).isSome then
    some fun i => (slot s σ B Ω v i).get (ready i)
  else none

theorem read_iff (v : Candidate s σ B Ω) (θ : Actual s σ B Ω) :
    read s σ B Ω v = some θ ↔ expand s σ B Ω θ = v := by
  constructor
  · unfold read
    split
    · intro ok
      cases ok
      funext i
      exact (slot_iff s σ B Ω v _ i).mp (Option.some_get _).symm
    · intro bad; cases bad
  · intro h
    have slots (i : Slot s) := (slot_iff s σ B Ω v θ i).mpr (congrFun h i)
    have ready : ∀ i : Slot s, (slot s σ B Ω v i).isSome := fun i =>
      Option.isSome_iff_exists.mpr ⟨_,slots i⟩
    rw [read,dite_eq_left ready]
    congr 1
    funext i
    exact Option.some.inj ((Option.some_get (ready i)).trans (slots i))

theorem recovers (θ : Actual s σ B Ω) :
    read s σ B Ω (expand s σ B Ω θ) = some θ :=
  (read_iff s σ B Ω _ _).mpr rfl

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.SourceBindings

#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.SourceBindings.read_iff
