module

public import Mettapedia.Logic.ProofSearch.CertificateBounds
public import Mettapedia.Languages.MM0.Translation.PublicQuestions

/-!
# Where can the proof length be bounded?

The same evidence can be bounded from a complete state and unbounded
from its public view. A total verifier plus a computable length bound
would decide on *all* view codes. Even when both polarities have MM0
proofs on every reachable view, there need be no such total extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Translation.PublicQuestions

open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)
open Mettapedia.Logic.ProofSearch.CertificateBounds
open Nat.Partrec (Code)
open FirstOrderUniversality
open Mettapedia.GSLT.Compilation Hosting.Limits

variable {State View : Type} {q : Nat}

/-- A total procedure with a correct answer on the image of the view.
It can give either answer outside that image. -/
def DecidesOnView [Primcodable View] (p : State → Prop) (view : State → View) : Prop :=
  ∃ f : View → Bool, Computable f ∧ ∀ s, f (view s) = true ↔ p s

/-- Only reachable views need the two correctness implications. The
bounded search itself terminates even on inputs outside the image. -/
theorem decides_of_view_bound [Primcodable View] {p : State → Prop} {view : State → View}
    (checker : Checker View (List (Fin q))) (effective : Computable₂ checker.check)
    (sound : ∀ s w, checker.check (view s) w = true → p s)
    (bound : View → ℕ) (total : Computable bound)
    (covers : ∀ s, p s → ∃ w, w.length ≤ bound (view s) ∧ checker.check (view s) w = true) :
    DecidesOnView p view := by
  refine ⟨fun v => (boundedSearch checker v (bound v)).isSome,
    Primrec.option_isSome.to_comp.comp
      ((boundedSearch_computable checker effective).comp (Computable.id.pair total)), ?_⟩
  intro s
  rw [boundedSearch_isSome_iff]
  exact ⟨fun ⟨w,_,ok⟩ => sound s w ok, covers s⟩

/-- A bound computable from the original question may use information
that is absent from the verified statement. -/
theorem state_bound_iff [Primcodable State] [Primcodable View] {p : State → Prop} {view : State → View}
    (checker : Checker View (List (Fin q))) (effective : Computable₂ checker.check)
    (visible : Computable view) (ok : ∀ s, p s ↔ ∃ w, checker.check (view s) w = true) :
    ComputablePred p ↔ ∃ bound : State → ℕ, Computable bound ∧
      ∀ s, p s → ∃ w, w.length ≤ bound s ∧ checker.check (view s) w = true := by
  let original : Checker State (List (Fin q)) := ⟨fun s => checker.check (view s)⟩
  have auth : original.Authority p :=
    ⟨fun s w h => (ok s).mpr ⟨w,h⟩,fun s => (ok s).mp⟩
  exact computable_iff_bound original
    (effective.comp (visible.comp Computable.fst) Computable.snd) auth

/-- A uniform answer on the image induces an upper bound if some
representative can always be computed. Even the off-image calls to
`choose` must terminate, though no round trip is required there. -/
theorem view_bound_of_representatives [Primcodable State] [Primcodable View]
    {p : State → Prop} {view : State → View}
    {checker : Checker View (List (Fin q))}
    (ok : ∀ s, p s ↔ ∃ w, checker.check (view s) w = true)
    (choose : View → State) (effective : Computable choose) (rep : ∀ s, view (choose (view s)) = view s)
    (bound : State → ℕ) (total : Computable bound)
    (covers : ∀ s, p s → ∃ w, w.length ≤ bound s ∧ checker.check (view s) w = true) :
    ∃ b : View → ℕ, Computable b ∧
      ∀ s, p s → ∃ w, w.length ≤ b (view s) ∧ checker.check (view s) w = true := by
  refine ⟨bound ∘ choose,total.comp effective,?_⟩
  intro s yes
  have inside := (ok (choose (view s))).mpr (by rw [rep]; exact (ok s).mp yes)
  simpa only [rep,Function.comp_apply] using covers _ inside

/-- An effective way to reconstruct *some* state at each reachable
view suffices, provided it terminates on every input. -/
theorem decides_of_representatives [Primcodable State] [Primcodable View]
    {p : State → Prop} {view : State → View}
    (invariant : ∀ s t, view s = view t → (p s ↔ p t)) (decidableOnState : ComputablePred p)
    (choose : View → State) (effective : Computable choose) (rep : ∀ s, view (choose (view s)) = view s) :
    DecidesOnView p view := by
  obtain ⟨f,comp,rfl⟩ := ComputablePred.computable_iff.mp decidableOnState
  exact ⟨f ∘ choose,comp.comp effective,fun s => invariant _ _ (rep s)⟩

/-- For the finite compiled example the obstruction is already present
before erasing any of the public question. Any total finite-word proof
checker for its positive moves has proofs beyond every computable bound. -/
theorem compiled_requires_longer :
    ∃ out : ModuleProgram.Output judgmentSort,
      ModuleProgram.compileAt [] judgmentModule
        judgmentSort [] = .ok out ∧
      (∀ c n, reportsHalt out c n ↔ Proves c n) ∧
      ∀ (k : ℕ) (checker : Checker Code (List (Fin k))), Computable₂ checker.check →
        checker.Authority (fun c => reportsHalt out c 0) →
        ∀ bound : Code → ℕ, Computable bound →
        ∃ c, Proves c 0 ∧ (∃ w, checker.check c w = true) ∧
          ∀ w, checker.check c w = true → bound c < w.length := by
  obtain ⟨out,compiled,agree,_⟩ := compiled_boundary
  refine ⟨out,compiled,agree,?_⟩
  intro k checker effective authority bound total
  have undecidable : ¬ ComputablePred (fun c => reportsHalt out c 0) := by
    intro decision
    exact ComputablePred.halting_problem 0 (decision.of_eq fun c =>
      (agree c 0).trans (mm0_checks_halts_iff c 0))
  obtain ⟨c,yes,h⟩ := positive_requires_longer checker effective authority undecidable bound total
  exact ⟨c,(agree c 0).mp yes,h⟩

namespace Completed

/-- Run a program for the allotted time. Publish its identity only if
the run finishes. The question asks whether the result was zero. -/
abbrev Run := Code × ℕ

def result (s : Run) := Code.evaln s.2 s.1 0
def publish (s : Run) := (result s).map fun _ => s.1
def zero (s : Run) := result s = some 0

theorem result_primrec : Primrec result :=
  Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0))

theorem publish_primrec : Primrec publish :=
  Primrec.option_map result_primrec (Primrec.fst.comp Primrec.fst).to₂

theorem zero_computable : ComputablePred zero :=
  (Primrec.eq.comp result_primrec (Primrec.const (some 0))).decide.to_comp.computablePred

/-- Program identity determines the answer on completed runs, though
the budget used to obtain that answer has been forgotten. -/
theorem read (s : Run) : (∃ c, publish s = some c ∧ 0 ∈ c.eval 0) ↔ zero s := by
  unfold publish zero
  cases h : result s with
  | none => simp
  | some n =>
    have ret : n ∈ s.1.eval 0 := Code.evaln_sound (Option.mem_def.mpr h)
    simp only [Option.map_some,Option.some.injEq]
    constructor
    · rintro ⟨_,rfl,h0⟩
      exact Part.mem_unique ret h0
    · rintro rfl
      exact ⟨_,rfl,ret⟩

theorem mm0_both :
    Certifiable (fun _ : Unit => zero) publish ∧
      Certifiable (fun (_ : Unit) s => ¬ zero s) publish := by
  refine (both_iff _ _ publish_primrec.to_comp).mpr ⟨?_,?_⟩
  · exact ⟨⟨fun _ v => ∃ c, v = some c ∧ 0 ∈ c.eval 0, fun _ s => propext (read s)⟩⟩
  · classical
    exact Computable.computablePred (zero_computable.decide.comp Computable.snd)

/-- A proposed total answer function can be defeated by a program that
returns one when the answer is yes and zero otherwise. That program
finishes, so the separating input is itself a reachable view. -/
theorem no_total_answer : ¬ DecidesOnView zero publish := by
  rintro ⟨f,computable,correct⟩
  have comp : Computable (fun c : Code => cond (f (some c)) Code.succ Code.zero) :=
    (computable.comp Computable.option_some).cond (Computable.const _) (Computable.const _)
  obtain ⟨c,fixed⟩ := Code.fixed_point comp
  have val := congrFun fixed 0
  cases h : f (some c) with
  | true =>
    have ret : 1 ∈ c.eval 0 := by rw [← val,h]; exact Part.mem_some_iff.mpr rfl
    obtain ⟨n,finished⟩ := Code.evaln_complete.mp ret
    have a := correct (c,n)
    simp [publish,zero,result,Option.mem_def.mp finished,h] at a
  | false =>
    have ret : 0 ∈ c.eval 0 := by rw [← val,h]; exact Part.mem_some_iff.mpr rfl
    obtain ⟨n,finished⟩ := Code.evaln_complete.mp ret
    have a := correct (c,n)
    simp [publish,zero,result,Option.mem_def.mp finished,h] at a

/-- Every total finite-alphabet verifier for these reachable positives
has a computable bound on the full states. No computable bound on its
public inputs suffices. In the latter statement the offending state has
an accepted proof, so incompleteness cannot be responsible. -/
theorem bounds_differ (checker : Checker (Option Code) (List (Fin q)))
    (effective : Computable₂ checker.check)
    (ok : ∀ s, zero s ↔ ∃ w, checker.check (publish s) w = true) :
    (∃ bound : Run → ℕ, Computable bound ∧
      ∀ s, zero s → ∃ w, w.length ≤ bound s ∧ checker.check (publish s) w = true) ∧
    ∀ b : Option Code → ℕ, Computable b →
      ∃ s, zero s ∧ (∃ w, checker.check (publish s) w = true) ∧
        ∀ w, checker.check (publish s) w = true → b (publish s) < w.length := by
  refine ⟨(state_bound_iff checker effective publish_primrec.to_comp ok).mp zero_computable,?_⟩
  intro b total
  by_contra misses
  apply no_total_answer
  apply decides_of_view_bound checker effective
    (fun s w h => (ok s).mpr ⟨w,h⟩) b total
  intro s yes
  by_contra none
  exact misses ⟨s,yes,(ok s).mp yes,fun w h => Nat.lt_of_not_ge (fun short => none ⟨w,short,h⟩)⟩

/-- A concrete verifier reads a unary time allowance. The public
program alone determines the question on every completed run. -/
def verifier : Checker (Option Code) (List (Fin 1)) where
  check v word := decide (v.bind (fun c => Code.evaln word.length c 0) = some 0)

theorem verifier_effective : Computable₂ verifier.check :=
  (Primrec.eq.comp (Primrec.option_bind Primrec.fst
    (Code.primrec_evaln.comp
      (((Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).pair
        (Primrec.const 0))).to₂) (Primrec.const (some 0))).decide.to_comp.to₂

theorem verifier_exact (s : Run) :
    zero s ↔ ∃ w, verifier.check (publish s) w = true := by
  constructor
  · intro yes
    refine ⟨List.replicate s.2 0,?_⟩
    change result s = some 0 at yes
    simp [verifier,publish,yes]
    exact yes
  · rintro ⟨w,h⟩
    apply (read s).mp
    cases e : publish s with
    | none => simp [verifier,e] at h
    | some c =>
      simp only [verifier,e,Option.bind_some,decide_eq_true_eq] at h
      exact ⟨c,rfl,Code.evaln_sound (Option.mem_def.mpr h)⟩

end Completed

end Mettapedia.Languages.MM0.Translation.PublicQuestions
