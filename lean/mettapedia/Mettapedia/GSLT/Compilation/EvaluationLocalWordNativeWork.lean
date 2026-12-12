module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordJoinCoverage
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordMeteredStore
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordDelivery

/-! # The initial facts and observable work of a native word evaluation

CeTTa loads plan and beta declarations in its initial store. The relational
presentation supplies them by unconditional firings. Preloading lies between
a source round and the following one. A terminal outcomes snapshot contains
the entire least closure, and therefore the unique source publication.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeWork
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (atomFreeVars isGroundAtom)
open Control.Sestoft (Term)
open Publication (Cmd form)
open SetExecution (rounds consequence Firing Instruction)
open FiniteRounds (snapshot stage begin_ advance stoppedAt run checked)
open Readback (observation startRow)

def preload (code : List Atom) (load : Atom) := load :: code.filter DataOrigin.reserved

private theorem no_vars_ground (a : Atom) (none : ∀ k ∈ atomFreeVars a, False) : isGroundAtom a = true := by
  cases a with
  | var k => exact False.elim (none k (List.mem_singleton_self _))
  | symbol | grounded => rfl
  | expression xs =>
    have each (x) (h : x ∈ xs) : isGroundAtom x = true := no_vars_ground x (fun k used =>
      none k (by simpa only [atomFreeVars,GroundJoin.listVars] using List.mem_flatMap.mpr ⟨x,h,used⟩))
    clear none
    change isGroundAtom.isGroundList xs = true
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [isGroundAtom.isGroundList,each x List.mem_cons_self,ih (fun a h => each a (List.mem_cons_of_mem _ h)),Bool.and_self]
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem h; simp_wf; omega

private theorem declaration {code a} (good : checked code = true)
    (member : a ∈ code.filter DataOrigin.reserved) : isGroundAtom a = true ∧ ∃ f : Firing code, f.reads = [] ∧ f.made = a := by
  obtain ⟨inside,reserved⟩ := List.mem_filter.mp member
  obtain ⟨c,parsed,covered⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp good a inside)
  obtain rfl := Publication.parsed parsed
  have declare (nil : c.reads = []) (instruction : Instruction c.syntax [] c.syntax) : isGroundAtom c.syntax = true ∧
      ∃ f : Firing code, f.reads = [] ∧ f.made = c.syntax := by
    have ground := no_vars_ground c.syntax (fun k h => by
      have allow := List.all_eq_true.mp covered k h
      simp [nil,atomFreeVars,atomFreeVars.atomFreeVarsList] at allow)
    exact ⟨ground,⟨c.syntax,⟨c.syntax,inside,Atom.var,RawHelper.id_sub c.syntax⟩,ground,[],c.syntax,instruction⟩,rfl,rfl⟩
  cases c with
  | plan => exact declare rfl (.plan _)
  | beta => exact declare rfl (.beta _)
  | transfer | apart => contradiction

private theorem monotone_round {code : List Atom} {a b : Set Atom} (more : a ⊆ b) :
    SetExecution.round (consequence (code := code)) a ⊆ SetExecution.round (consequence (code := code)) b := by
  rintro x (old | ⟨f,ready,made⟩)
  · exact .inl (more old)
  · exact .inr ⟨f,ready.trans more,made⟩

theorem preload_ground {code load} (good : checked code = true) (atom : isGroundAtom load = true) :
    ∀ x ∈ preload code load, isGroundAtom x = true := by
  intro x mem
  obtain rfl | other := List.mem_cons.mp mem
  · exact atom
  · exact (declaration good other).1

theorem preload_rounds {code} (good : checked code = true) (load : Atom) (n) :
    rounds (consequence (code := code)) {load} n ⊆ rounds (consequence (code := code)) (preload code load).toFinset n ∧
    rounds (consequence (code := code)) (preload code load).toFinset n ⊆ rounds (consequence (code := code)) {load} (n+1) := by
  induction n with
  | zero =>
    constructor
    · intro a h; obtain rfl := Finset.mem_singleton.mp h; exact List.mem_toFinset.mpr List.mem_cons_self
    · intro a h; obtain rfl | inside := List.mem_cons.mp (List.mem_toFinset.mp h)
      · exact .inl (Finset.mem_singleton_self _)
      · obtain ⟨_,f,reads,rfl⟩ := declaration good inside
        exact .inr ⟨f,by change (↑f.reads.toFinset : Set Atom) ⊆ _; simp [reads],Finset.mem_singleton_self _⟩
  | succ n ih => exact ⟨monotone_round ih.1,monotone_round ih.2⟩

variable {mode : Control.Sestoft.Reading} {text : String}

def initial (image : Frames.CheckedReading mode text) (t : Pattern) (budget : Nat) :=
  preload image.installed.rows (startRow mode.key t budget)

private theorem load_ground (mode : Control.Sestoft.Reading) (t : Pattern) (budget : Nat) :
    isGroundAtom (startRow mode.key t budget) = true := by simp [startRow,RootExecution.eval]

theorem snapshot_bounds (image : Frames.CheckedReading mode text) (t : Pattern) (budget n : Nat) :
    let code := image.installed.rows
    let seed := startRow mode.key t budget
    let store := (stage code (begin_ (initial image t budget)) n).rows
    rounds (consequence (code := code)) {seed} n ⊆ snapshot store ∧ snapshot store ⊆ rounds (consequence (code := code)) {seed} (n+1) := by
  intro code seed store
  have good := FiniteRounds.checked_export image
  change _ ⊆ snapshot (stage code (begin_ (preload code seed)) n).rows ∧ snapshot (stage code (begin_ (preload code seed)) n).rows ⊆ _
  rw [FiniteRounds.stage_exact good (preload_ground good (load_ground mode t budget))]
  exact preload_rounds good seed n

/-- Decide finite observational membership on computed, preloaded snapshots. -/
theorem native_snapshot_iff (image : Frames.CheckedReading mode text) (t : Pattern) (budget : Nat) (a : Atom) :
    (∃ n, a ∈ (stage image.installed.rows (begin_ (initial image t budget)) n).rows) ↔
      ∃ j, a ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key t budget} j := by
  constructor
  · rintro ⟨n,h⟩; exact ⟨n+1,(snapshot_bounds image t budget n).2 h⟩
  · rintro ⟨n,h⟩; exact ⟨n,(snapshot_bounds image t budget n).1 h⟩

/-- Every guest allowance eventually publishes exactly one complete receipt
in the executable semi-naive sequence of snapshots. -/
theorem exactly_one {lib doc mode name text image} (verified : Frames.verifyReading lib doc mode name text = .ok image)
    {t : Pattern} (well : Term image.functionLast t) (budget : Nat) :
    ∃! obs : Bool × Atom × Atom, ∃ n, observation obs.1 obs.2.1 obs.2.2 ∈
      (stage image.installed.rows (begin_ (initial image t budget)) n).rows := by
  obtain ⟨obs,exists_,unique⟩ := Readback.exactly_one verified well budget
  exact ⟨obs,(native_snapshot_iff image t budget _).mpr exists_,fun other h => unique other ((native_snapshot_iff image t budget _).mp h)⟩

/-- Once a no-halt outcomes run reports a store, an atom belongs to it
exactly when it is eventually reachable in the relational program. -/
theorem terminal_iff (image : Frames.CheckedReading mode text) (t : Pattern) (budget work : Nat) {rows : List Atom}
    (finished : (run image.installed.rows [] work (begin_ (initial image t budget))).outcome = some rows) (a : Atom) :
    a ∈ rows ↔ ∃ j, a ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key t budget} j := by
  let code := image.installed.rows
  let first := begin_ (initial image t budget)
  obtain ⟨n,_,settled,_,rfl⟩ := FiniteRounds.outcome_iff.mp finished
  apply Iff.trans _ (native_snapshot_iff image t budget a)
  constructor
  · intro h; exact ⟨n,h⟩
  · rintro ⟨j,found⟩
    have good := FiniteRounds.checked_export image
    have all (i) := FiniteRounds.stage_exact good (preload_ground good (load_ground mode t budget)) i
    let R := rounds (consequence (code := code)) (initial image t budget).toFinset
    have atStage (i) : snapshot (stage code first i).rows = R i := all i
    have closed : R (n+1) ⊆ R n := by
      rw [←atStage (n+1),←atStage n]
      change (stage code first (n+1)).rows.all (stage code first n).rows.contains = true at settled
      intro x h
      change x ∈ (stage code first n).rows
      exact List.contains_iff_mem.mp (List.all_eq_true.mp settled x h)
    have bounded (i) : R i ⊆ R n := by
      induction i with
      | zero => exact SetExecution.round_mono _ _ (Nat.zero_le n)
      | succ i ih => exact (monotone_round ih).trans closed
    change a ∈ snapshot (stage code first j).rows at found
    change a ∈ snapshot (stage code first n).rows
    rw [atStage] at found ⊢
    exact bounded j found

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeWork
