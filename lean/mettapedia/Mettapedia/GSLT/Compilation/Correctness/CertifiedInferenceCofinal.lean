module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceSteps

/-!
# One budget for argument tables, inference depth and primitive evidence

A successful receipt found at one bound continues to reconstruct the
same proof at every greater bound. For scoped assignments on exactly the
declared names, every semantic proof
eventually has such a receipt. A failed trial is just a bounded test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Steps

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep EngineCoded.Schematic
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.Computability

def generate (m : Paths.Mode) (n : Nat) := (valuesDecoder.upTo n,m.generate n)

theorem generate_computable (m : Paths.Mode) : CodeComputable (generate m) :=
  assignments_computable.pair m.generate_computable

variable (s : Steps)

theorem condition_test (a : Assign Pattern) (c : Condition)
    (holds : ∃ v w,
      (s.atBound 0).object.read c.input (names c.scope) a c.left = some v ∧
      (s.atBound 0).object.read c.output (names c.scope) a c.right = some w ∧
      (s.atBound 0).object.claim c.claim c.input c.output v w (names c.scope).length) :
    ∃ k, ∀ n ≥ k, (s.atBound n).permitted a c := by
  obtain ⟨x,y,seen,read,valid⟩ := holds
  obtain ⟨k,yes⟩ := s.mode.covers s.env s.language (x := (c.input,x)) (y := (c.output,y))
    (d := (names c.scope).length) (c := c.claim) valid
  refine ⟨k,fun n le => ?_⟩
  have l : (s.atBound n).object.read c.input (names c.scope) a c.left = some x := seen
  have r : (s.atBound n).object.read c.output (names c.scope) a c.right = some y := read
  rw [Family.permitted,l,r]
  exact yes n le

private theorem together {α : Type} {P : Nat → α → Prop} (xs : List α)
    (each : ∀ x ∈ xs, ∃ k, ∀ n ≥ k, P n x) :
    ∃ k, ∀ n ≥ k, ∀ x ∈ xs, P n x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,head⟩ := each x List.mem_cons_self
    obtain ⟨j,tail⟩ := ih (fun y h => each y (List.mem_cons_of_mem _ h))
    exact ⟨max k j,fun n le => List.forall_mem_cons.mpr
      ⟨head n (le_trans (le_max_left ..) le),tail n (le_trans (le_max_right ..) le)⟩⟩

theorem site {q : s.system.Judgment} (r : s.system.Rule q)
    (proper : s.Proper r) :
    ∃ k, ∀ n ≥ k, (s.atBound n).Supported (q := q) r := by
  cases r with
  | inl v => exact ⟨0,fun _ _ => proper⟩
  | inr h =>
    obtain ⟨i,inst⟩ := h
    obtain ⟨defined,scopeOK⟩ := proper
    have issued := fun c h => s.condition_test inst.assign c
      (inst.conditions c h)
    obtain ⟨k,valid⟩ := together _ issued
    exact ⟨k,fun n le =>
      ((s.atBound n).supported_iff (q := q) inst).mpr ⟨defined,scopeOK,valid n le⟩⟩

variable {q : s.system.Judgment}

theorem later {d : Derivation s.system q} (ok : s.Representable d) :
    ∃ k, ∀ n ≥ k, (s.atBound n).FiniteSupport d := by
  induction d with
  | @node q r ds ih =>
    obtain ⟨root,sub⟩ := ok
    obtain ⟨j,localOk⟩ := s.site r root
    choose bounds enough using fun i : Fin ((s.atBound 0).layout.count r) =>
      ih ((s.atBound 0).layout.port r i) (sub _)
    let top := Finset.univ.sup bounds
    refine ⟨max j top,fun n le => ⟨localOk n (by omega),?_⟩⟩
    refine (((s.atBound 0).layout.port r).surjective.forall
      (p := fun j => (s.atBound n).FiniteSupport (ds j))).mpr ?_
    intro t
    have ht : bounds t ≤ top := Finset.le_sup (f := bounds) (Finset.mem_univ _)
    exact enough t n (by omega)

theorem proper_of_supported {n : Nat} {d : Derivation s.system q}
    (ok : (s.atBound n).FiniteSupport d) : s.Representable d := by
  induction d with
  | @node q r ds ih =>
    obtain ⟨root,sub⟩ := ok
    refine ⟨?_,fun i => ih i (sub i)⟩
    cases r with
    | inl => exact root
    | inr x =>
      obtain ⟨i,inst⟩ := x
      obtain ⟨names,scopeOK,_⟩ := ((s.atBound n).supported_iff (q := q) inst).mp root
      exact ⟨names,scopeOK⟩

def trials (n : Nat) (q : s.system.Judgment) := (s.atBound n).level n q

theorem stable {n : Nat} {d : Derivation s.system q} {p : Receipt}
    (read : (s.atBound n).replay q p = some d) :
    ∀ m ≥ max n p.need, p ∈ s.trials m q ∧ (s.atBound m).replay q p = some d := by
  intro m le
  have hit := s.replay_mono (n := n) (m := m) (by omega) p read
  exact ⟨(s.atBound m).receipt hit (by omega),hit⟩

theorem recovery (d : Derivation s.system q) :
    s.Representable d ↔
      ∃ (p : Receipt) (start : Nat), ∀ n ≥ start, p ∈ s.trials n q ∧
        (s.atBound n).replay q p = some d := by
  constructor
  · intro proper
    obtain ⟨k,yes⟩ := s.later proper
    obtain ⟨p,_,checked,_⟩ := ((s.atBound k).recovery d).mp (yes k le_rfl)
    exact ⟨p,_,s.stable checked⟩
  · rintro ⟨p,k,found⟩
    obtain ⟨mem,checked⟩ := found k le_rfl
    exact s.proper_of_supported (n := k) ((s.atBound k).fits_supported _
      (((s.atBound k).search_exact _ _ _).mp ⟨p,mem,checked⟩))

def succeeds (n : Nat) (q : s.system.Judgment) := !(s.trials n q).isEmpty

theorem semidecision (q : s.system.Judgment) :
    (∃ n, s.succeeds n q) ↔ ∃ d : Derivation s.system q, s.Representable d := by
  constructor
  · rintro ⟨n,found⟩
    have present : s.trials n q ≠ [] := by simpa [succeeds] using found
    obtain ⟨p,h⟩ := List.exists_mem_of_ne_nil _ present
    obtain ⟨d,seen⟩ := Option.isSome_iff_exists.mp (((s.atBound n).search_iff ..).mp h).2
    exact ⟨d,(s.recovery d).mpr ⟨p,_,s.stable seen⟩⟩
  · rintro ⟨d,proper⟩
    obtain ⟨_,k,yes⟩ := (s.recovery d).mp proper
    exact ⟨k,by simpa [succeeds] using List.ne_nil_of_mem (yes k le_rfl).1⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Steps
