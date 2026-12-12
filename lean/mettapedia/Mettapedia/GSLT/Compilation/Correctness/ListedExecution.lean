module

public import Mettapedia.GSLT.Compilation.Correctness.ListedCalls
public import Mettapedia.GSLT.Compilation.Correctness.FairExecution

/-!
# Context descent and finite paths with listed presentations

A context frame remembers the request before the input choice, and
the candidate after the result choice. Its child may have a different
source and target. The original witness can be reconstructed for
every selection of context sites.

The same listings are used at each depth. Equation exploration grows
independently. The observer sees paths of the resulting interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ListedExecution

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedContexts
open ScopedPremiseCorrespondence.ToTransform
open ListedCalls (Listing interpreter root output)
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)

variable (present : Listing) {n : Nat} (image : Image n)
variable (env : Engine.RelationEnv) (lang : LanguageDef)

def executes : Computation :=
  fun s w t => CallFirings.Returns (interpreter present image) (root s) (output (w,t))

def frame : Context :=
  fun p s a b t => ∃ request, Place image p s request t ∧
    a ∈ present request ∧ p.candidate ∈ present b

theorem layer (p : Layer) (s t : Pattern) (w : Witness) :
    executes present (translate env lang) s (p.fill w) t ↔
      ∃ a b, frame present (translate env lang) p s a b t ∧
        executes present (translate env lang) a w b := by
  simp only [executes,ListedCalls.returns_iff,Layer.fill,frame,place_iff]
  constructor
  · intro valid
    cases valid with
    | @presentedRule _ _ _ _ r _ _ _ found input premises result =>
      generalize ps : r.premises = decls at premises
      cases premises with
      | presentedCons first later =>
        cases later
        cases first with
        | presentedStep ends moved before child after matched merged =>
          exact ⟨_,_,⟨_,⟨_,found,input,⟨_,_,_,ps,ends,moved,matched⟩,merged,result⟩,before,after⟩,child⟩
  · rintro ⟨a,b,⟨request,⟨r,found,input,⟨prem,left,right,ps,ends,moved,matched⟩,merged,result⟩,
      before,after⟩,child⟩
    refine .presentedRule found input ?_ result
    rw [ps]
    exact .presentedCons (.presentedStep ends moved before child after matched merged) (.presentedNil _)

variable (select : Nat → Bool)

def focus : Computation := Focused select (executes present image) (frame present image)

theorem focus_iff (s t : Pattern) (w : Witness) :
    focus present (translate env lang) select s w t ↔ StepValid env lang s w t (.presented present) :=
  (ScopedContexts.focus_iff select (layer present env lang) s t w).trans
    (ListedCalls.returns_iff present env lang s t w)

theorem lift {s t : Pattern} {w : Witness} (choose : Nat → Bool)
    (related : ∀ a b, b ∈ present a → Equivalent env lang a b)
    (h : focus present (translate env lang) select s w t) :
    Focused choose (converted (equivalentSetoid env lang) (translate env lang))
      (modulo (equivalentSetoid env lang) (translate env lang)) s w t :=
  (modulo_iff env lang choose _ s t w).mpr
    (stepValid_equational_of_presented (theory := equivalentSetoid env lang) related w
      ((focus_iff present env lang select s t w).mp h))

abbrev source := PathsModulo.sourceWith env lang (.presented present)

def edge (s t : Pattern) := ∃ w, focus present image select s w t

def Run (s t : Pattern) :=
  let lib := PathsModulo.compile env lang
  Relation.ReflTransGen (lib.moveWith (edge present lib.image select)) s t

theorem run_iff (x y : Pattern) :
    Run present env lang select x y ↔ (source present env lang).closure.Step x y :=
  PathsModulo.relative_reachability env lang (policy := .presented present)
    (fun s t => exists_congr fun w => focus_iff present env lang select s t w) x y

#print axioms focus_iff
#print axioms lift
#print axioms run_iff

/-- Forget the witnesses only at the observation boundary. -/
def endpoints (depth : Nat) (s : Pattern) : List Pattern :=
  (ListedCalls.run present image depth (root s)).filterMap fun
    | .inl (.inl (.reduced (_,t))) => some t
    | _ => none

theorem results (s : Pattern) (n : Nat) : endpoints present (translate env lang) n s =
    (presentedStepsAt env lang present n s).map Prod.snd := by
  rw [endpoints,ListedCalls.ordered]
  induction presentedStepsAt env lang present n s with
  | nil => rfl
  | cons a rest ih =>
    cases a
    simp only [List.map_cons,output,ScopedPremiseCorrespondence.answer,List.filterMap_cons,ih]

theorem endpoints_exact (s : Pattern) :
    Enumerates (fun d => endpoints present (translate env lang) d s)
      (StepWith (.presented present) env lang s) := by
  constructor
  · intro n t seen
    rw [results] at seen
    obtain ⟨⟨w,t⟩,found,rfl⟩ := List.mem_map.mp seen
    exact ⟨w,stepValid_of_mem_presentedStepsAt found⟩
  · rintro t ⟨w,good⟩
    refine ⟨w.depth,fun n le => ?_⟩
    rw [results]
    exact List.mem_map.mpr ⟨_,mem_presentedStepsAt_of_stepValid good le,rfl⟩

variable (hints : List Pattern)

def next (n : Nat) (s : Pattern) :=
  endpoints present (translate env lang) n s ++
    FairExecution.changes ⟨lang,env,.presentation⟩ hints n s

def paths := boundedEndpoints (next present env lang hints)

theorem paths_exact (x : Pattern) :
    Enumerates (fun b => paths present env lang hints b x)
      ((source present env lang).closure.Step x) := by
  let root := StepWith (.presented present) env lang
  have one (a : Pattern) : Enumerates (fun n => next present env lang hints n a)
      ((PathsModulo.compile env lang).moveWith root a) := by
    have e := FairExecution.changes_exact ⟨lang,env,.presentation⟩ hints a
    have r := endpoints_exact present env lang a
    constructor
    · intro b t hit
      exact (List.mem_append.mp hit).imp (r.sound b t) (e.sound b t)
    · rintro b (fire|eq)
      · obtain ⟨n,h⟩ := r.complete b fire
        exact ⟨n,fun k le => List.mem_append.mpr (.inl (h k le))⟩
      · obtain ⟨n,h⟩ := e.complete b eq
        exact ⟨n,fun k le => List.mem_append.mpr (.inr (h k le))⟩
  have reach := endpoints_enumerate (next := next present env lang hints)
    (step := (PathsModulo.compile env lang).moveWith root) one x
  have exactAt (y : Pattern) := PathsModulo.relative_reachability env lang
    (root := root) (policy := .presented present) (fun _ _ => Iff.rfl) x y
  exact ⟨fun b y h => (exactAt y).mp (reach.sound b y h),
    fun y h => reach.complete y ((exactAt y).mpr h)⟩

theorem eventual (x y : Pattern) :
    Run present env lang select x y ↔ ∃ n, ∀ b ≥ n, y ∈ paths present env lang hints b x :=
  (run_iff present env lang select x y).trans ((paths_exact present env lang hints x).eventually y)

#print axioms eventual

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)
open CallConversion.Examples (first second)

def small := LanguageDef.ofCore "Choices" [] [] [] [first,second]
abbrev noFacts := Engine.RelationEnv.empty

def two (x : Pattern) : List Pattern :=
  if x = atom "A" then [atom "E", atom "B", atom "B"] else [x]

def chained (x : Pattern) : List Pattern :=
  if x = atom "A" then [atom "E"] else if x = atom "E" then [atom "B"] else [x]

theorem repeated :
    endpoints two (translate noFacts small) 2 (atom "Ask") = [atom "Done",atom "Done"] := by
  rw [results]
  decide +kernel

theorem no_chain :
    ¬ StepWith (.presented chained) noFacts small (atom "Ask") (atom "Done") := by
  have enough : presentedEnough noFacts small chained 2 (atom "Ask") = true := by decide +kernel
  have none : presentedStepsAt noFacts small chained 2 (atom "Ask") = [] := by decide +kernel
  rintro ⟨w,h⟩
  have member := mem_presentedStepsAt_of_enough enough h
  simp [none] at member

#print axioms repeated
#print axioms no_chain

end Examples

end Mettapedia.GSLT.Compilation.Correctness.ListedExecution
