module

public import Mettapedia.GSLT.Compilation.ProgramTextRounds

/-! # Recording ground firings of a positive program

A recording rule retains its reads, guards and original writes and may
append an observation with a reserved head. The ordinary rules can neither
read nor produce that head. Erasing records recovers each simultaneous
source round. A record exists precisely for an enabled instance in an
earlier round.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ProgramText.Recording
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationLocalWords.Frames (substitute substitute_form)
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.SetExecution (round rounds round_mono)

def head : Atom → Option String
  | .expression (.symbol h :: _) => some h
  | _ => none

def fresh (tag : String) (r : Rule) :=
  (r.reads ++ r.makes).all fun a => (head a).any (· != tag)

def attach (note : Rule → Option Atom) (r : Rule) : Rule := {r with makes := r.makes ++ (note r).toList}

theorem substitute_head {x : Atom} {h : String} (ok : head x = some h) (σ : String → Atom) :
    head (substitute σ x) = some h := by
  unfold head at ok; split at ok <;> try contradiction
  cases ok
  change head (substitute σ (form _ _)) = _
  rw [substitute_form]; rfl

variable {tag : String} {code : List Rule} {note : Rule → Option Atom}
variable (distinct : code.all (fresh tag) = true)
variable (notes : ∀ r ∈ code, ∀ a ∈ note r, head a = some tag)

include distinct in
private theorem ordinary {r q} (inside : r ∈ code) (part : q ∈ r.reads ++ r.makes) (σ) :
    head (substitute σ q) ≠ some tag := by
  have known := List.all_eq_true.mp (List.all_eq_true.mp distinct _ inside) q part
  obtain ⟨h,hh,ne⟩ := (Option.any_eq_true ..).mp known
  rw [substitute_head hh]; simpa using ne

private theorem next {code : List Rule} {s : Set Atom} {a} :
    a ∈ round (consequence (rules := code)) s ↔ a ∈ s ∨ ∃ r ∈ code, ∃ σ : String → Atom,
      (∀ x ∈ r.reads, substitute σ x ∈ s) ∧ (∀ x ∈ r.checks, Holds (substitute σ x)) ∧
      ∃ x ∈ r.makes, substitute σ x = a := by
  constructor
  · rintro (old | ⟨f,ready,made⟩)
    · exact .inl old
    exact .inr ⟨f.rule,f.inProgram,f.value,fun x h => ready (List.mem_toFinset.mpr (List.mem_map_of_mem h)),
      f.checked,List.mem_map.mp (List.mem_toFinset.mp made)⟩
  · rintro (old | ⟨r,rule,σ,ready,checked,x,part,rfl⟩)
    · exact .inl old
    refine .inr ⟨⟨r,rule,σ,checked⟩,?_,List.mem_toFinset.mpr (List.mem_map_of_mem part)⟩
    intro a h; obtain ⟨q,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact ready _ mem

/-- The extra write of an instrumented rule never prevents an ordinary
positive firing, even when the initial store already contains records. -/
theorem plain_subset (code : List Rule) (note : Rule → Option Atom) (seed : Finset Atom) (j : Nat) :
    rounds (consequence (rules := code)) seed j ⊆ rounds (consequence (rules := code.map (attach note))) seed j := by
  induction j with
  | zero => exact fun _ h => h
  | succ j ih =>
    intro x h
    rcases next.mp h with old | ⟨r,rule,σ,ready,checked,q,output,rfl⟩
    · exact .inl (ih old)
    · exact next.mpr (.inr ⟨_,List.mem_map_of_mem rule,σ,fun a member => ih (ready a member),checked,q,
        List.mem_append_left _ output,rfl⟩)

/-- An invariant on ordinary facts may use the records from the exact
finite observation being explained. Each induction step receives only
the records written by that firing under the same assignment. -/
theorem induction_with_records {code : List Rule} {note : Rule → Option Atom} {seed : Finset Atom}
    (n : Nat) (P : Atom → Prop) (initial : ∀ a ∈ seed, P a)
    (step : ∀ r ∈ code, ∀ σ : String → Atom,
      (∀ a ∈ r.reads, P (substitute σ a)) → (∀ c ∈ r.checks, ProgramText.Holds (substitute σ c)) →
      (∀ q ∈ note r, substitute σ q ∈ rounds (consequence (rules := code.map (attach note))) seed n) →
      ∀ a ∈ r.makes, P (substitute σ a)) :
    ∀ a ∈ rounds (consequence (rules := code)) seed n, P a := by
  have atRound (j : Nat) (le : j ≤ n) : ∀ a ∈ rounds (consequence (rules := code)) seed j, P a := by
    induction j with
    | zero => exact initial
    | succ j ih =>
      intro a member
      rcases next.mp member with old | ⟨r,rule,σ,ready,checked,q,output,rfl⟩
      · exact ih (Nat.le_of_succ_le le) _ old
      · apply step r rule σ (fun x mem => ih (Nat.le_of_succ_le le) _ (ready x mem)) checked _ q output
        intro x recorded
        apply round_mono _ _ le
        apply next.mpr; right
        exact ⟨_,List.mem_map_of_mem rule,σ,fun b hb => plain_subset code note seed j (ready b hb),checked,x,
          List.mem_append_right _ (Option.mem_toList.mpr recorded),rfl⟩
  exact atRound n le_rfl

include distinct notes in
theorem erase_round (seed : Finset Atom) (n) (a : Atom) (visible : head a ≠ some tag) :
    a ∈ rounds (consequence (rules := code.map (attach note))) seed n ↔
      a ∈ rounds (consequence (rules := code)) seed n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [rounds,rounds,next,next]
    constructor
    · rintro (old | ⟨d,ins,σ,ready,checks,x,part,rfl⟩)
      · exact .inl ((ih a visible).mp old)
      obtain ⟨r,rule,rfl⟩ := List.mem_map.mp ins
      rcases List.mem_append.mp part with base | recorded
      · exact .inr ⟨r,rule,σ,fun q h => (ih _ (ordinary distinct rule (List.mem_append_left _ h) σ)).mp (ready q h),
          checks,x,base,rfl⟩
      · exact False.elim (visible (substitute_head (notes _ rule _ (Option.mem_toList.mp recorded)) σ))
    · rintro (old | ⟨r,rule,σ,ready,checks,x,part,rfl⟩)
      · exact .inl ((ih a visible).mpr old)
      exact .inr ⟨_,List.mem_map_of_mem rule,σ,fun q h =>
        (ih _ (ordinary distinct rule (List.mem_append_left _ h) σ)).mpr (ready q h),checks,
        x,List.mem_append_left _ part,rfl⟩

include distinct notes in
theorem recorded_iff {seed : Finset Atom} (clean : ∀ a ∈ seed, head a ≠ some tag) (n : Nat)
    {a : Atom} (marked : head a = some tag) :
    a ∈ rounds (consequence (rules := code.map (attach note))) seed (n+1) ↔
      ∃ r ∈ code, ∃ σ : String → Atom,
        (∀ x ∈ r.reads, substitute σ x ∈ rounds (consequence (rules := code)) seed n) ∧
        (∀ x ∈ r.checks, Holds (substitute σ x)) ∧ ∃ x ∈ note r, substitute σ x = a := by
  let R := rounds (consequence (rules := code.map (attach note))) seed
  let B := rounds (consequence (rules := code)) seed
  have latest (j) (prior : a ∈ R (j+1)) :
      a ∈ R j ∨ ∃ r ∈ code, ∃ σ : String → Atom, (∀ x ∈ r.reads, substitute σ x ∈ B j) ∧
        (∀ x ∈ r.checks, Holds (substitute σ x)) ∧ ∃ x ∈ note r, substitute σ x = a := by
    rcases next.mp prior with old | ⟨d,ins,σ,ready,checks,x,part,eq⟩
    · exact .inl old
    obtain ⟨r,rule,rfl⟩ := List.mem_map.mp ins
    rcases List.mem_append.mp part with base | recorded
    · exact False.elim (ordinary distinct rule (List.mem_append_right _ base) σ (eq ▸ marked))
    · exact .inr ⟨r,rule,σ,fun q h => (erase_round distinct notes seed j _
        (ordinary distinct rule (List.mem_append_left _ h) σ)).mp (ready q h),checks,x,Option.mem_toList.mp recorded,eq⟩
  constructor
  · intro prior
    induction n with
    | zero =>
      rcases latest 0 prior with old | now
      · exact False.elim (clean a old marked)
      · exact now
    | succ j ih =>
      rcases latest (j+1) prior with old | now
      · obtain ⟨r,rule,σ,ready,check_,out⟩ := ih old
        exact ⟨r,rule,σ,fun x h => .inl (ready x h),check_,out⟩
      · exact now
  · rintro ⟨r,rule,σ,ready,checked,x,noted,rfl⟩
    apply next.mpr; apply Or.inr
    exact ⟨_,List.mem_map_of_mem rule,σ,fun q h => (erase_round distinct notes seed n _
      (ordinary distinct rule (List.mem_append_left _ h) σ)).mpr (ready q h),checked,x,
      List.mem_append_right _ (Option.mem_toList.mpr noted),rfl⟩

end Mettapedia.GSLT.Compilation.ProgramText.Recording
