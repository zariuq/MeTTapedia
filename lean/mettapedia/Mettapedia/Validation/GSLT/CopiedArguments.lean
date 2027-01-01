module

public import Mettapedia.GSLT.Compilation.Correctness.RepeatedOperations

/-!
# Copying, forgetting and the observation of a step

There is one contraction, Echo(x) → x. A constructor duplicates its
argument in the receiving theory. The image of contracting below this
constructor needs exactly two steps. The same calculation works below
a binder with an open ambient context.

Erasing an argument has a different obstruction. When the enclosing
set can keep an old occurrence, a hidden contraction can create a
second copy of an inert term. On raw structures that distinguish
occurrences there need not even be a path to this result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.CopiedArguments

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredStages.HeadRule
open Mettapedia.GSLT.Control
open OperatorTemplates (Action term Vacant)
open OperatorTemplates.Repetition (Places Admitted Cuts)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Relation (TransGen ReflTransGen)

def echo (x : Pattern) := Pattern.apply "Echo" [x]
def showTwice (x : Pattern) := Pattern.apply "ShowTwice" [x]
def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
def fixed := Pattern.apply "Fixed" []

def projection : RewriteRule :=
  ⟨"Return",[("p",.base "T")],[],echo (.fvar "p"),.fvar "p",none⟩

def theory := LanguageDef.Source.ofRows "Echo" [] [] [] [projection]
def places := ContextualReduction.compatible theory

def copying : Action := [⟨"ShowTwice",1,pair (.bvar 0) (.bvar 0),rfl⟩]
def forget : Action := [⟨"ShowTwice",1,fixed,rfl⟩]

def root (x y : Pattern) := x = echo y
def edge (x y : Pattern) := ∃ p, FramedAt places root x p y

def form : Shape projection := ⟨"Echo",["p"],rfl,by simp,rfl,rfl,rfl,rfl⟩

theorem computation (x : Pattern) : run projection (echo x) = some x :=
  natural form (x := echo (.bvar 0)) (y := .bvar 0) (by decide +kernel) (fun _ => x)

theorem real (x y : Pattern) :
    root x y ↔ StepWith .presentation .empty theory x y := by
  constructor
  · intro step
    unfold root at step
    subst x
    obtain ⟨d,_,ok⟩ := replay_ok (next := .empty) (last := .presentation)
      (k := theory) (j := 0) form rfl (computation y)
    exact ⟨d,ok⟩
  · rintro ⟨w,ok⟩
    cases ok with
    | rule site captured guarded out =>
      have only := List.mem_of_getElem? site
      obtain rfl := List.mem_singleton.mp (show _ ∈ [projection] from only)
      cases guarded
      have actual := (run_iff form _ _).mpr ⟨_,captured,out⟩
      obtain ⟨args,rfl,len⟩ := form.inputs captured
      obtain ⟨arg,rfl⟩ := List.length_eq_one_iff.mp len
      obtain rfl := Option.some.inj (actual.symm.trans (computation arg))
      rfl

theorem used : Admitted copying := by unfold Admitted; decide +kernel
theorem omitted : ¬ Admitted forget := by unfold Admitted; decide +kernel
theorem no_unique : ¬ OperatorTemplates.Linear copying := by decide +kernel

theorem move {x y : Pattern} (yes : edge x y) :
    TransGen edge (term copying x) (term copying y) := by
  obtain ⟨p,h⟩ := yes
  have positions : Places places :=
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  have cuts : Cuts copying places places := by
    intro k xs r u frame
    change none = some (u,()) at frame
    contradiction
  have names : FrameEnumeration.Supported places root [] := by
    refine Or.inr ⟨⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,?_⟩
    rintro a b _ _ x y (rfl : x = echo y)
    simp [root,echo,renameFVars]
  have preserves (u v) (contracted : root u v) : root (term copying u) (term copying v) := by
    unfold root at *
    subst u
    rfl
  have trace := OperatorTemplates.Repetition.copy used positions cuts names preserves h
    (Vacant.zero x) (Vacant.zero y)
  exact TransGen.mono (fun _ _ q => q.2.2) _ _ trace

theorem child (x : Pattern) : edge (showTwice (echo x)) (showTwice x) :=
  ⟨_,.argument (i := 0) rfl rfl (.root (show root (echo x) x from rfl))⟩

theorem two (x : Pattern) :
    edge (pair (echo x) (echo x)) (pair x (echo x)) ∧
      edge (pair x (echo x)) (pair x x) :=
  ⟨⟨_,.argument (i := 0) rfl rfl (.root (show root (echo x) x from rfl))⟩,
   ⟨_,.argument (i := 1) rfl rfl (.root (show root (echo x) x from rfl))⟩⟩

theorem one_impossible {x : Pattern} (distinct : x ≠ echo x) :
    ¬ edge (pair (echo x) (echo x)) (pair x x) := by
  generalize eq : pair x x = dest
  rintro ⟨p,s⟩
  cases s with
  | root h => simp [root,pair,echo] at h
  | @argument _ _ i _ _ _ _ pick _ | @port _ _ i _ _ _ _ _ _ _ _ pick _ _ =>
    rcases i with _|_|i
    · simp [pair] at eq
      exact distinct eq.2
    · simp [pair] at eq
      exact distinct eq.1
    · simp at pick

def box (x : Pattern) := Pattern.apply "Box" [.lambda (some "z") x]

theorem under_binder (term : Pattern) :
    edge (box (showTwice (echo term))) (box (showTwice term)) := by
  refine ⟨[.port 0,.argument 0],.port (b := .lambda (some "z") (showTwice (echo term)))
    (args := [.lambda (some "z") (showTwice (echo term))]) (i := 0) (n := 1) (body := showTwice (echo term)) (body' := showTwice term)
    [] rfl rfl rfl ?_⟩
  intro xs h _ _
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
  simp only [openNames,showTwice,echo,Substitution.openBVar,List.map_cons,List.map_nil]
  exact .argument (i := 0) rfl rfl (.root (show root (echo _) _ from rfl))

/-- The selected body uses both the local slot and an ambient slot. -/
theorem ambient :
    let p := pair (.bvar 0) (.bvar 3)
    TransGen edge (box (pair (echo p) (echo p))) (box (pair p p)) := by
  intro p
  exact move (under_binder p)

def set (xs : List Pattern) := Pattern.collection .hashSet xs none

theorem stopped {x : Pattern} : ¬ edge (set [fixed]) x := by
  rintro ⟨p,step⟩
  cases step with
  | root h => simp [root,set,echo] at h
  | consume _ seen inner | keep _ seen inner =>
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? seen)
    cases inner with
    | root h => simp [root,fixed,echo] at h
    | argument _ index _ | port _ _ index _ _ => simp at index
  | group read _ _ _ => contradiction

theorem keep_breaks_erasure :
    ∃ x y, edge x y ∧
      ¬ ReflTransGen edge (term forget x) (term forget y) := by
  let a := showTwice (echo fixed)
  let b := showTwice fixed
  obtain ⟨p,h⟩ := child fixed
  refine ⟨set [a],set [b,a],⟨_,.keep (i := 0) rfl rfl h⟩,?_⟩
  change ¬ ReflTransGen edge (set [fixed]) (set [fixed,fixed])
  intro path
  rcases path.cases_head with eq | ⟨_,first,_⟩
  · cases eq
  · exact stopped first

#print axioms real
#print axioms ambient
#print axioms one_impossible
#print axioms keep_breaks_erasure

end Mettapedia.Validation.GSLT.CopiedArguments
