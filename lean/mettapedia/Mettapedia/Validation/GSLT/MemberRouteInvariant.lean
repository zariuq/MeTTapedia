module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementInvariantCheck
public import Mettapedia.Validation.GSLT.AuthoredMotion

/-!
# The refused member route

The closed request is well formed. Its declaration requires the test on
the set containing A and B. That test in turn requires a path from
Probe(B) to Done. A first step from Probe(B) exists, but it leads to
Pass(B). The region consisting of these two points and the original
test is closed under every possible movement of the selected theory.

The certificate is computed on the complete native reading, including
the other declarations. Its conclusion excludes every finite derivation
of the request. The same predicate succeeds as a local assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MemberRouteInvariant

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open DependentJudgments
open Motion (Endpoint Point Query)
open DependentMovement (literal sourceProof)
open ModuleGrammar (Files Reader)
open ConstructorNames (collLit)

def item : Term 0 := literal "B"
def carrier : Term 0 := collLit .hashSet (literal "Item") [literal "A",item]

def probe (x : Term 0) : Endpoint 0 := ⟨literal "Item",.app (literal "Probe") x⟩
def middle : Endpoint 0 := ⟨literal "Mid",.app (literal "Pass") item⟩
def tested : Endpoint 0 := ⟨literal "Verdict",.app (literal "Test") carrier⟩
def done : Endpoint 0 := ⟨literal "Verdict",literal "Done"⟩

variable (T : Motion.Theory)

def point (x : Endpoint 0) : Point T.judgments := ⟨0,.nil,[],x⟩
def step (x y : Endpoint 0) : Query T := ⟨0,.nil,[],.step x y⟩
def route (x : Term 0) : Query T := ⟨0,.nil,[],.path (probe x) done⟩

def closed (j : Call T.judgments 0) : Request T.judgments := ⟨0,.nil,[],j⟩

def region (j : Call T.judgments 0) : Motion.Invariant T.judgments :=
  ⟨[point T (probe item),point T middle,point T tested],[closed T j]⟩

def lookup := readCall T.entry T.judgments (n := 0) (fun _ => none) ⟨"bad",[]⟩

/-- Check the actual openings, so that a theory missing the declaration
or failing to resolve a slot cannot stand in for the example. -/
def opens (label : String) (args : List (Term 0)) (q : Query T) (children : List (Query T)) :=
  (Motion.named T (Motion.allowance T.entry) label .nil [] args).any fun t =>
    (AuthoredMotion.Native.issue T (q,.inl (.inl t))).any (fun row => decide (row.inputs = children))

theorem opening {label args q children} (hit : opens T label args q children) :
    ∃ i : T.Index, ∃ t row, (T.original i).statement.name = label ∧
      Motion.issue T (Motion.allowance T.entry) i .nil [] args = some t ∧
      AuthoredMotion.Native.issue T (q,.inl (.inl t)) = some row ∧ row.inputs = children := by
  obtain ⟨t,declared,used⟩ := List.any_eq_true.mp hit
  obtain ⟨i,name,issued⟩ := (Motion.named_iff ..).mp declared
  rw [Option.any_eq_true] at used
  obtain ⟨row,ready,same⟩ := used
  exact ⟨i,t,row,name,issued,ready,of_decide_eq_true same⟩

def active :=
  (Motion.named T (Motion.allowance T.entry) "Start" .nil [] [item]).any fun t =>
    Motion.check T (step T (probe item) middle) (sourceProof T t)

def requirements (j : Call T.judgments 0) :=
  T.declarations ++ (Motion.ask (closed T j)).requirements

def verify (j : Call T.judgments 0) : Bool :=
  (propose T.entry (Motion.allowance T.entry) (requirements T j)).isSome &&
  opens T "Bad" [] (Motion.ask (closed T j)) [step T tested done] &&
  opens T "Every" [carrier] (step T tested done) [route T (literal "A"),route T item] &&
  active T && (region T j).check T

structure Certificate (files : Files Atom) where
  theory : Motion.Theory
  selected : Motion.read files.library files.main none Motion.infer = .ok theory
  predicate : Call theory.judgments 0
  named : lookup theory = some predicate
  checked : verify theory predicate

def read (files : Files Atom) : Decode (Certificate files) := do
  let ⟨t,chosen⟩ ← Guards.known (Motion.read files.library files.main none Motion.infer)
  let ⟨j,named⟩ ← Guards.selected (lookup t) "missing closed bad request"
  if ok : verify t j then return ⟨t,chosen,j,named,ok⟩
  else throw "member invariant or source opening failed"

namespace Certificate

variable {files : Files Atom} (c : Certificate files)

abbrev request := closed c.theory c.predicate
abbrev invariant := region c.theory c.predicate

theorem facts :
    c.theory.Formed ∧ Motion.Typed c.theory (Motion.ask c.request) ∧
    opens c.theory "Bad" [] (Motion.ask c.request) [step c.theory tested done] ∧
    opens c.theory "Every" [carrier] (step c.theory tested done)
      [route c.theory (literal "A"),route c.theory item] ∧
    Motion.Derives c.theory (step c.theory (probe item) middle) ∧
    c.invariant.check c.theory := by
  have ok := c.checked
  simp only [verify,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨h,root,all,first,certificate⟩ := ok
  obtain ⟨receipt,found⟩ := Option.isSome_iff_exists.mp h
  have checked := proposed _ _ _ found
  rw [requirements,Valid,List.forall_mem_append] at checked
  obtain ⟨t,_,started⟩ := List.any_eq_true.mp first
  exact ⟨c.theory.declared.mp checked.1,checked.2,root,all,
    (Motion.check_iff ..).mp ⟨_,started⟩,certificate⟩

theorem verified : c.invariant.check c.theory := c.facts.2.2.2.2.2

theorem stays : c.invariant.Closed c.theory :=
  c.invariant.certified c.theory c.verified

private theorem outside : point c.theory done ∉ c.invariant.region := by
  simp only [invariant,region,List.mem_cons,List.not_mem_nil,or_false]
  have values (x : Endpoint 0) (eq : point c.theory done = point c.theory x) :
      done.value = x.value :=
    congrArg Motion.Endpoint.value (eq_of_heq (Point.mk.inj eq).2.2.2)
  rintro (eq | eq | eq) <;> cases values _ eq

theorem no_route : ¬ Motion.Derives c.theory (route c.theory item) :=
  c.invariant.no_path c.theory c.verified (x := point c.theory (probe item))
    (y := point c.theory done) rfl List.mem_cons_self c.outside

theorem no_test : ¬ Motion.Derives c.theory (step c.theory tested done) :=
  c.invariant.no_step c.theory c.verified (x := point c.theory tested)
    (y := point c.theory done) rfl (by simp [invariant,region]) c.outside

theorem no_bad : ¬ Motion.Derives c.theory (Motion.ask c.request) :=
  c.stays.rejects List.mem_cons_self

theorem no_completion :
    ¬ ∃ h log, Motion.accept c.theory (Motion.ask c.request) h log :=
  c.stays.no_receipt List.mem_cons_self

/-- Adding the predicate to the hypotheses changes the sequent and
licenses a proof of it in that scope. -/
def assumed : Query c.theory := ⟨0,.nil,[c.predicate],.judgment c.predicate⟩

theorem with_assumption : ∃ h log, Motion.accept c.theory c.assumed h log := by
  have typed := c.facts.2.1
  have localProof : Motion.Typed c.theory c.assumed := by
    simp only [Motion.Typed,assumed,Motion.Sequent.requirements,Motion.Goal.requirements,
      Motion.ask,request,closed,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.nil_append,Valid,List.forall_mem_append,and_self] at typed ⊢
    exact typed
  refine (Motion.accept_iff ..).mpr ⟨c.facts.1,localProof,(Motion.unfold_at ..).mpr ?_⟩
  exact Motion.Direct.assumption .nil [c.predicate] c.predicate List.mem_cons_self localProof

/-- The selected parse supplies the same native program to the
positive step and to the exclusion of the complete judgment proof. -/
theorem from_source (R : Reader) (p : Reader.Parse)
    (parsed : R.fileTrees ⟨[],AuthoredMotion.memberRoutes⟩ p = some files) :
    R.interpret ⟨[],AuthoredMotion.memberRoutes⟩ (Motion.load none Motion.infer) p = some c.theory ∧
    c.theory.Formed ∧ Motion.Typed c.theory (Motion.ask c.request) ∧
    Motion.Derives c.theory (step c.theory (probe item) middle) ∧
    ¬ Motion.Derives c.theory (Motion.ask c.request) := by
  refine ⟨?_,c.facts.1,c.facts.2.1,c.facts.2.2.2.2.1,c.no_bad⟩
  rw [Reader.interpret,parsed,Option.bind_some,Motion.load,c.selected]
  rfl

/-- Removing any one of the three points destroys closure. A well-typed
equation entering the region from outside would also make it possible
to leave by reverse transport. -/
def controls : Decode Nat := do
  let t := c.theory
  let i := c.invariant
  let without := fun x => {i with region := i.region.erase (point t x)}
  let hs := [c.predicate]
  let q : Request t.judgments := ⟨0,.nil,hs,c.predicate⟩
  let denied := {i with excluded := [q]}
  let some hyp := Motion.suggest t (Motion.allowance t.entry)
    (.assumption .nil hs ⟨0,by simp [hs]⟩) | throw "missing local proof"
  let cross : Motion.Scheme t.judgments :=
    ⟨0,.nil,Motion.together [],.equation (literal "Mid")
      (.app (literal "Pass") (literal "A")) middle.value⟩
  let checks := [
    ("closed invariant",i.check t),
    ("first edge",!(without middle).check t),
    ("member path",!(without (probe item)).check t),
    ("outer test",!(without tested).check t),
    ("typed reverse transport",(propose t.entry (Motion.allowance t.entry) cross.formation).isSome &&
      !i.test cross),
    ("available hypothesis",!denied.check t && DependentMovement.accepted t (Motion.ask q)
      (sourceProof t hyp))]
  let failures := checks.filter (!·.2)
  unless failures.isEmpty do throw s!"member invariant failures {failures.map Prod.fst}"
  return checks.length

end Certificate

#print axioms opening
#print axioms Certificate.facts
#print axioms Certificate.no_route
#print axioms Certificate.no_test
#print axioms Certificate.no_bad
#print axioms Certificate.no_completion
#print axioms Certificate.with_assumption
#print axioms Certificate.from_source

end Mettapedia.Validation.GSLT.MemberRouteInvariant
