module

public import Mettapedia.Languages.MeTTa.Relay.SequenceActions

/-!
# The first successful request in a partial model

Positions in a list and requests to a world are separate. A request
can occur at many positions. Search stops at its first positive
reply. Its result specifies the position, including the possibility
that none of the positions matched.

We relate a higher-order program, evidence about the list before
and after the hit, and observations in a space of total worlds.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FirstWitness

open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers

variable {Q : Type}

abbrev Replies (_ : Q) := Bool
abbrev Reading (Q : Type) := Known (@Replies Q)
abbrev World (Q : Type) := Q → Bool

def scan (k : ℕ) : List Q → Program Q Replies (Option ℕ)
  | [] => .ret none
  | q :: qs => .ask q fun b => if b then .ret (some k) else scan (k+1) qs

def answer (w : World Q) (k : ℕ) : List Q → Option ℕ
  | [] => none
  | q :: qs => if w q then some k else answer w (k+1) qs

/-- An ordered read log can contain two occurrences of the same key. -/
def log (w : World Q) : List Q → List Q
  | [] => []
  | q :: qs => q :: (if w q then [] else log w qs)

structure Hit (w : World Q) (xs : List Q) (k i : ℕ) where
  before : List Q
  key : Q
  after : List Q
  row : xs = before ++ key :: after
  position : i = k + before.length
  earlier : ∀ q ∈ before, w q = false
  found : w key = true

variable (w v : World Q) (xs : List Q) (k i : ℕ)

theorem evidence : answer w k xs = some i ↔ Nonempty (Hit w xs k i) := by
  induction xs generalizing k with
  | nil =>
    constructor
    · simp [answer]
    · rintro ⟨⟨before,q,after,eq,_⟩⟩
      cases before <;> cases eq
  | cons q qs ih =>
    constructor
    · rw [answer]
      split
      · rename_i h
        rintro eq
        exact ⟨⟨[],q,qs,rfl,Option.some.inj eq.symm,by simp,h⟩⟩
      · rename_i h
        intro eq
        obtain ⟨⟨l,x,r,eq',pos,prev,yes⟩⟩ := (ih _).mp eq
        refine ⟨⟨q::l,x,r,by simp [eq'],by simp; omega,?_,yes⟩⟩
        intro a mem
        rcases List.mem_cons.mp mem with rfl | m
        · simpa using h
        · exact prev _ m
    · rintro ⟨⟨l,x,r,eq,pos,prev,yes⟩⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        simp [answer,yes,pos]
      | cons a l =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl,rest⟩ := eq
        rw [answer,prev _ List.mem_cons_self]
        exact (ih _).mpr ⟨⟨l,x,r,rest,by simp at pos; omega,
          fun b hb => prev b (List.mem_cons_of_mem _ hb),yes⟩⟩

theorem none_iff : answer w k xs = none ↔ ∀ q ∈ xs, w q = false := by
  induction xs generalizing k with
  | nil => simp [answer]
  | cons q qs ih =>
    cases h : w q <;> simp [answer, h, ih]

theorem later : answer w (k+1) xs ≠ some k := by
  intro eq
  obtain ⟨h⟩ := (evidence _ _ _ _).mp eq
  have pos := h.position
  omega

theorem total : run (fun q => some (w q)) (scan k xs) =
    {Branch.answer (answer w k xs)} := by
  induction xs generalizing k with
  | nil => rfl
  | cons q qs ih => cases h : w q <;> simp [scan, answer, run, h, ih]

theorem exact_reads :
    answer v k xs = answer w k xs ↔ ∀ q ∈ log w xs, v q = w q := by
  induction xs generalizing k with
  | nil => simp [answer, log]
  | cons q qs ih =>
    cases h : w q <;> cases g : v q <;>
      simp [answer, log, h, g, ih, later, Ne.symm (later _ _ _)]

theorem floor (known : Reading Q) (h : Branch.answer (some i) ∈ run known (scan k xs)) :
    k ≤ i := by
  induction xs generalizing k with
  | nil => simp [run,scan] at h
  | cons q qs ih =>
    cases seen : known q with
    | none => simp [run,scan,seen] at h
    | some b =>
      cases b with
      | false =>
        exact Nat.le_of_succ_le (ih _ (by simpa [run,scan,seen] using h))
      | true =>
        have same : i = k := by simpa [run,scan,seen] using h
        exact same.symm.le

theorem pending_later (known : Reading Q) :
    Branch.answer (some k) ∉ run known (scan (k + 1) xs) :=
  fun found => Nat.not_succ_le_self _ (floor _ _ _ _ found)

/-- The machine needs exactly the replies in the successful prefix,
or all replies for a negative result. It can ignore the other keys. -/
theorem ready_iff (known : Reading Q) :
    Branch.answer (answer w k xs) ∈ run known (scan k xs) ↔
      ∀ q ∈ log w xs, known q = some (w q) := by
  induction xs generalizing k with
  | nil => simp [run,scan,answer,log]
  | cons q qs ih =>
    cases has : known q with
    | none => cases hit : w q <;> simp [scan, answer, log, run, hit, has]
    | some b =>
      cases b <;> cases hit : w q <;>
        simp [scan, answer, log, run, hit, has, ih, pending_later, later]

/-- The order-sensitive test at all total assignments is equivalent
to maintaining the dynamic read contract for the original traversal. -/
theorem preserves_iff (known : Reading Q) :
    Preserves (fun q => some (w q)) known (scan k xs) ↔
      ∀ q ∈ log w xs, known q = some (w q) := by
  induction xs generalizing k with
  | nil => simp [scan, log, Preserves]
  | cons q qs ih =>
    cases hit : w q <;> simp [scan, log, Preserves, hit, ih]

theorem complete_single {known : Reading Q} (ok : Extends known w) :
    complete w (run known (scan k xs)) = {answer w k xs} := by
  have ref : Refines known (fun q => some (w q)) :=
    fun q r h => congrArg some (ok q r h)
  rw [complete, resume _ (ref.preserves _), total]
  simp [ready]

/-- With laws, an unread key can be determined by other observations.
Every world which agrees with the current table must reproduce the
prefix. There must also be at least one such world. -/
theorem forced_iff (law : Set (World Q)) (known : Reading Q) :
    Decided law known (scan k xs) (answer w k xs) ↔
      Possible law known ∧
      ∀ v ∈ law, Extends known v → ∀ q ∈ log w xs, v q = w q := by
  constructor
  · intro same
    have mem (a : Option ℕ) :
        (∃ v ∈ law, Extends known v ∧ a ∈ complete v (run known (scan k xs))) ↔
          a = answer w k xs := Set.ext_iff.mp same a
    obtain ⟨v,hv,ext,_⟩ := (mem _).mpr rfl
    refine ⟨⟨v,hv,ext⟩, ?_⟩
    intro u hu agrees
    apply (exact_reads w u xs k).mp
    exact (mem _).mp ⟨u,hu,agrees,by rw [complete_single _ _ _ agrees]; simp⟩
  · rintro ⟨⟨base,lawful,ok⟩,expect⟩
    ext a
    constructor
    · rintro ⟨v,hv,agree,seen⟩
      rw [complete_single _ _ _ agree,Multiset.mem_singleton] at seen
      exact seen.trans ((exact_reads w v xs k).mpr (expect v hv agree))
    · rintro (rfl : a = answer w k xs)
      refine ⟨base,lawful,ok,?_⟩
      rw [complete_single _ _ _ ok,Multiset.mem_singleton]
      exact ((exact_reads w base xs k).mpr (expect base lawful ok)).symm

theorem unrestricted (known : Reading Q) :
    Decided Set.univ known (scan k xs) (answer w k xs) ↔
      Branch.answer (answer w k xs) ∈ run known (scan k xs) := by
  classical
  rw [forced_iff, ready_iff]
  constructor
  · rintro ⟨⟨base,_,ok⟩,all⟩ q mem
    cases seen : known q with
    | some b =>
      rw [← all base (Set.mem_univ _) ok q mem, ok q b seen]
    | none =>
      let changed : World Q := Function.update base q (!w q)
      have extendsOther : Extends known changed := by
        intro j r given
        by_cases eq : j = q
        · subst j
          rw [seen] at given
          cases given
        · simpa only [changed,Function.update_of_ne eq] using ok j r given
      have impossible := all changed (Set.mem_univ _) extendsOther q mem
      simp [changed] at impossible
  · intro ready
    let fill (q : Q) := (known q).getD false
    have ok : Extends known fill := fun q r h => by simp [fill,h]
    exact ⟨⟨fill, Set.mem_univ _,ok⟩,fun _ _ h q mem => h q _ (ready q mem)⟩

/-- Under free completion the set of prefix keys is the least
sufficient observation, even though the same key can be read twice. -/
theorem least (keys : Set Q) :
    (∀ u : World Q, (∀ q ∈ keys, u q = w q) → answer u k xs = answer w k xs) ↔
      ∀ q ∈ log w xs, q ∈ keys := by
  classical
  constructor
  · intro sufficient q mem
    by_contra absent
    let u : World Q := Function.update w q (!w q)
    have agrees : ∀ i ∈ keys, u i = w i := by
      intro i present
      have diff : i ≠ q := by rintro rfl; contradiction
      exact Function.update_of_ne diff _ _
    have impossible := (exact_reads w u xs k).mp (sufficient u agrees) q mem
    simp [u] at impossible
  · intro covers u agrees
    exact (exact_reads w u xs k).mpr (fun q mem => agrees q (covers q mem))

/-- The two keys are required to agree. The table gives only the
second one. A mathematical answer is forced while the literal request
for the first one is still waiting. Removing the law loses the answer. -/
theorem correlated :
    let same : Set (World Bool) := {u | u true = u false}
    let partialView : Reading Bool := fun q => if q then none else some true
    let p : Program Bool Replies (Option ℕ) := scan 0 [true,false]
    Decided same partialView p (some 0) ∧
    Branch.answer (some 0) ∉ run partialView p ∧
    ¬ Decided Set.univ partialView p (some 0) := by
  intro same partialView p
  let both : World Bool := fun _ => true
  have waiting : Branch.answer (some 0) ∉ run partialView p := by
    simp [run, p, scan, partialView]
  refine ⟨(forced_iff both [true,false] 0 same partialView).mpr ?_,waiting,?_⟩
  · refine ⟨⟨both,rfl,?_⟩,?_⟩
    · intro q b h
      cases q <;> simp [partialView] at h
      exact h.symm
    · intro u eq ext q mem
      simp [log, both] at mem
      subst q
      exact Eq.trans (show u true = u false from eq) (ext false _ rfl)
  · exact fun got => waiting ((unrestricted both [true,false] 0 partialView).mp got)

theorem lost_position :
    let a : World Bool := fun q => !q
    let b : World Bool := fun _ => true
    (answer a 0 [true,false]).isSome = (answer b 0 [true,false]).isSome ∧
    answer a 0 [true,false] ≠ answer b 0 [true,false] ∧
    log a [true,false] ≠ log b [true,false] := by
  simp [answer,log]

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FirstWitness
