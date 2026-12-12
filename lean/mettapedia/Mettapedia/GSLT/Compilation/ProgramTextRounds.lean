module

public import Mettapedia.GSLT.Compilation.ProgramText
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordMeteredStore

/-! # Executable rounds for positive Transform programs

All results of one matching assignment are emitted together after every
guard succeeds. The semantic rule has an arbitrary valuation. A finite
ground join suffices when every variable of the guards and results occurs
in a read. Comparing the complete snapshot with the previous one lets the
runner reuse old joins.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ProgramText.Execution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
open EvaluationLocalWords
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.SetExecution (round rounds)
open EvaluationLocalWords.FiniteRounds (deltaSolutions delta_iff)

def holds : Atom → Bool
  | .expression [.symbol "/=",x,y] => decide (x ≠ y)
  | .expression [.symbol "<",.grounded (.int i),.grounded (.int j)] => decide (i < j)
  | _ => false

theorem holds_iff (a : Atom) : holds a = true ↔ Holds a := by
  constructor
  · intro h; unfold holds at h; split at h <;> try contradiction
    · exact .apart (of_decide_eq_true h)
    · exact .below (of_decide_eq_true h)
  · intro h; cases h with
    | apart ne => exact decide_eq_true ne
    | below lt => exact decide_eq_true lt

def covered (r : Rule) :=
  (r.checks ++ r.makes).all fun a => (atomFreeVars a).all (atomFreeVars (.expression r.reads)).contains

private theorem covers {r : Rule} (ok : covered r = true) {a} (used : a ∈ r.checks ++ r.makes) :
    ∀ k ∈ atomFreeVars a, k ∈ atomFreeVars (.expression r.reads) := by
  simpa [List.all_eq_true] using List.all_eq_true.mp ok a used

def output (r : Rule) (σ : Subst) :=
  if r.checks.all (fun c => holds (substitute (GroundJoin.env σ) c)) then r.makes.map (substitute (GroundJoin.env σ)) else []

private theorem out_iff {r : Rule} {σ a} : a ∈ output r σ ↔
    (∀ c ∈ r.checks, Holds (substitute (GroundJoin.env σ) c)) ∧ ∃ x ∈ r.makes, substitute (GroundJoin.env σ) x = a := by
  simp only [output]; split
  · rename_i all
    exact ⟨fun h => ⟨fun c hc => (holds_iff _).mp (List.all_eq_true.mp all c hc),List.mem_map.mp h⟩,
      fun h => List.mem_map.mpr h.2⟩
  · rename_i some_; simp [←holds_iff,←List.all_eq_true,some_]

def collect (rules : List Rule) (solutions : List Atom → List Subst) (rows : List Atom) :=
  (rows ++ rules.flatMap (fun r => (solutions r.reads).flatMap (output r))).eraseDups

def sweep (rules : List Rule) (rows : List Atom) := collect rules (GroundJoin.solutions rows []) rows

theorem sweep_iff {rules rows} (good : rules.all covered = true) (ground : ∀ a ∈ rows, isGroundAtom a = true) (a : Atom) :
    a ∈ sweep rules rows ↔ a ∈ round (consequence (rules := rules)) {x | x ∈ rows} := by
  simp only [sweep,collect,List.mem_eraseDups,List.mem_append,List.mem_flatMap,out_iff,SetExecution.round,Set.mem_union,Set.mem_ofPred_eq]
  apply or_congr_right
  constructor
  · rintro ⟨r,rule,σ,joined,checks,x,made,rfl⟩
    let f : Firing rules := ⟨r,rule,GroundJoin.env σ,checks⟩
    refine ⟨f,?_,?_⟩
    · intro v mem
      obtain ⟨p,read,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact GroundJoin.sound ground joined p read
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem made)
  · rintro ⟨f,ready,made⟩
    obtain ⟨x,emitted,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp made)
    have present (p) (read : p ∈ f.rule.reads) : substitute f.value p ∈ rows :=
      ready (List.mem_toFinset.mpr (List.mem_map_of_mem read))
    obtain ⟨σ,joined,agrees⟩ := GroundJoin.complete ground f.value present
    have same (q) (used : q ∈ f.rule.checks ++ f.rule.makes) : substitute (GroundJoin.env σ) q = substitute f.value q :=
      GroundJoin.sub_ext q _ _ (fun k h => agrees k (covers (List.all_eq_true.mp good _ f.inProgram) used k h))
    exact ⟨f.rule,f.inProgram,σ,joined,fun c h => (same _ (List.mem_append_left _ h)) ▸ f.checked c h,
      x,emitted,same _ (List.mem_append_right _ emitted)⟩

theorem sweep_ground {rules rows} (good : rules.all covered = true) (ground : ∀ a ∈ rows, isGroundAtom a = true) :
    ∀ a ∈ sweep rules rows, isGroundAtom a = true := by
  intro a made
  rcases List.mem_append.mp (List.mem_eraseDups.mp made) with old | more
  · exact ground a old
  obtain ⟨r,listed,found⟩ := List.mem_flatMap.mp more
  obtain ⟨σ,joined,written⟩ := List.mem_flatMap.mp found
  obtain ⟨_,x,mem,rfl⟩ := out_iff.mp written
  rw [GroundJoin.sub_env]
  apply applySubst_ground_of_bindings
  intro k slot
  have known := covers (List.all_eq_true.mp good _ listed) (List.mem_append_right _ mem) k slot
  simp only [atomFreeVars,GroundJoin.listVars] at known
  obtain ⟨p,read,var⟩ := List.mem_flatMap.mp known
  have g := ground _ (GroundJoin.sound ground joined p read)
  rw [GroundJoin.sub_env] at g
  exact applySubst_ground_var_bound _ _ g k var

def deltaSweep (rules : List Rule) (old rows : List Atom) := collect rules (deltaSolutions old rows []) rows

theorem delta_exact {rules old rows} (seen : ∀ a ∈ sweep rules old, a ∈ rows) (a : Atom) :
    a ∈ deltaSweep rules old rows ↔ a ∈ sweep rules rows := by
  simp only [deltaSweep,sweep,collect,List.mem_eraseDups,List.mem_append,List.mem_flatMap] at seen ⊢
  constructor
  · rintro (mem | ⟨r,rl,σ,joined,made⟩)
    · exact .inl mem
    obtain ⟨xs,ready,_,matched⟩ := delta_iff.mp joined
    exact .inr ⟨r,rl,σ,GroundJoin.solutions_iff.mpr ⟨xs,ready,matched⟩,made⟩
  · rintro (mem | ⟨r,rl,σ,joined,made⟩)
    · exact .inl mem
    obtain ⟨xs,ready,matched⟩ := GroundJoin.solutions_iff.mp joined
    by_cases earlier : ∀ x ∈ xs, x ∈ old
    · exact .inl (seen _ (.inr ⟨r,rl,σ,GroundJoin.solutions_iff.mpr ⟨xs,earlier,matched⟩,made⟩))
    · push Not at earlier
      exact .inr ⟨r,rl,σ,delta_iff.mpr ⟨xs,ready,earlier,matched⟩,made⟩

open EvaluationLocalWords.FiniteRounds (Scan begin_)
def advance (rules : List Rule) (s : Scan) : Scan :=
  ⟨some s.rows, match s.old with | none => sweep rules s.rows | some old => deltaSweep rules old s.rows⟩

def stage (rules : List Rule) (s : Scan) (n : Nat) := (advance rules)^[n] s

def Current (rules : List Rule) (s : Scan) := ∀ old, s.old = some old → ∀ a ∈ sweep rules old, a ∈ s.rows

theorem next_exact {rules s} (ok : Current rules s) (a : Atom) : a ∈ (advance rules s).rows ↔ a ∈ sweep rules s.rows := by
  cases h : s.old with
  | none => simp [advance,h]
  | some old => simpa [advance,h] using delta_exact (ok old h) a

private theorem live (rules rows n) : Current rules (stage rules (begin_ rows) n) := by
  induction n with
  | zero => intro old eq; cases eq
  | succ n ih =>
    rw [stage,Function.iterate_succ_apply']
    intro old eq a made
    obtain rfl := Option.some.inj eq
    exact (next_exact ih a).mpr made

theorem stage_ground {rules rows} (good : rules.all covered = true) (ground : ∀ a ∈ rows, isGroundAtom a = true) (i) :
    ∀ a ∈ (stage rules (begin_ rows) i).rows, isGroundAtom a = true := by
  induction i with
  | zero => simpa [stage,begin_] using ground
  | succ i ih =>
    rw [stage,Function.iterate_succ_apply']
    exact fun a h => sweep_ground good ih _ ((next_exact (live rules rows i) a).mp h)

theorem stage_exact {rules rows} (good : rules.all covered = true) (ground : ∀ a ∈ rows, isGroundAtom a = true) (n) :
    {a | a ∈ (stage rules (begin_ rows) n).rows} = rounds (consequence (rules := rules)) rows.toFinset n := by
  induction n with
  | zero => ext; simp [stage,begin_,rounds]
  | succ n ih =>
    rw [rounds,←ih,stage,Function.iterate_succ_apply']
    ext a
    exact (next_exact (live rules rows n) a).trans (sweep_iff good (stage_ground good ground n) a)

/-- If a complete next round has no new row, every eventual row is already
available. This excludes premature quiescence before a promised answer. -/
theorem fixed_contains {rules rows n} (good : rules.all covered = true) (ground : ∀ a ∈ rows, isGroundAtom a = true)
    (fixed : (stage rules (begin_ rows) (n+1)).rows.all (stage rules (begin_ rows) n).rows.contains = true) :
    ∀ j, ∀ a ∈ (stage rules (begin_ rows) j).rows, a ∈ (stage rules (begin_ rows) n).rows := by
  let R := rounds (consequence (rules := rules)) rows.toFinset
  have eq (k) : {a | a ∈ (stage rules (begin_ rows) k).rows} = R k := stage_exact good ground k
  have closed : R (n+1) ⊆ R n := by
    rw [←eq (n+1),←eq n]
    exact fun a h => List.contains_iff_mem.mp (List.all_eq_true.mp fixed a h)
  have each (i) : R i ⊆ R n := by
    induction i with
    | zero => exact SetExecution.round_mono _ _ (Nat.zero_le n)
    | succ i ih =>
      rintro a (old | ⟨f,ready,made⟩)
      · exact ih old
      · exact closed (.inr ⟨f,ready.trans ih,made⟩)
  intro j a h
  change a ∈ {x | x ∈ (stage rules (begin_ rows) j).rows} at h
  change a ∈ {x | x ∈ (stage rules (begin_ rows) n).rows}
  rw [eq j] at h; rw [eq n]; exact each j h

end Mettapedia.GSLT.Compilation.ProgramText.Execution
