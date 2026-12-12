module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedClasses
public import Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra

/-!
# Weight-sensitive schedules for checked addressed firings

A pure adaptive query may refuse a selected firing or supply finite
weight assignments. Its read word is in the observation, beside the
structural scheduler's original observation. The structural transition
is unchanged; neither projection publishes unless both succeed.

A swap must retain the weight reads in both directions. The weight
assignments are local and disjoint, and the original structural swap
certificate is still required. Equal unweighted endpoints do not
suffice.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.Machines.ReadOnlyQuery (Program Reads run checkReads checkReads_iff run_eq_of_agrees)
open RuleDomains RulePositions RuleDomains.Interchange RuleDomains.ClosedValues

abbrev Assignments (Cell K : Type) := List (Cell × K)

/-- `Finsupp.update` with executable decisions. No presence bit is
changed in the structural store. -/
def assign {Cell K : Type} [DecidableEq Cell] [Zero K] [DecidableEq K]
    (g : Space K Cell) (k : Cell) (w : K) : Space K Cell where
  support := if w = 0 then g.support.erase k else insert k g.support
  toFun i := if i = k then w else g i
  mem_support_toFun i := by
    by_cases h : i = k
    · subst i
      by_cases z : w = 0 <;> simp [z]
    · by_cases z : w = 0 <;> simp [z,h,Finset.mem_erase,Finsupp.mem_support_iff]

@[simp] theorem assign_at {Cell K : Type} [DecidableEq Cell] [Zero K] [DecidableEq K]
    (g : Space K Cell) (k i : Cell) (w : K) :
    assign g k w i = if i = k then w else g i := rfl

theorem assign_eq_update {Cell K : Type} [DecidableEq Cell] [Zero K] [DecidableEq K]
    (g : Space K Cell) (k : Cell) (w : K) : assign g k w = g.update k w := by
  ext i
  rw [assign_at,Finsupp.update_apply]

variable {Cell K : Type} [DecidableEq Cell] [Zero K] [DecidableEq K]

/-- Apply finite assignments in order; the last assignment to a cell wins. -/
def patch (g : Space K Cell) : Assignments Cell K → Space K Cell
  | [] => g
  | (key,w)::tail => patch (assign g key w) tail

def Apart (xs ys : Assignments Cell K) : Prop :=
  ∀ k ∈ xs.map Prod.fst, k ∉ ys.map Prod.fst

def apart? (xs ys : Assignments Cell K) : Bool :=
  (xs.map Prod.fst).all fun k => decide (k ∉ ys.map Prod.fst)

omit [Zero K] [DecidableEq K] in
theorem apart_exact (xs ys : Assignments Cell K) : apart? xs ys = true ↔ Apart xs ys := by
  simp [apart?,Apart]

omit [Zero K] [DecidableEq K] in
theorem apart?_comm (xs ys : Assignments Cell K) : apart? xs ys = apart? ys xs := by
  apply Bool.eq_iff_iff.mpr
  rw [apart_exact,apart_exact]
  constructor <;> intro disjoint k first second <;> exact disjoint k second first

theorem patch_off (g : Space K Cell) (xs : Assignments Cell K) (k : Cell)
    (miss : k ∉ xs.map Prod.fst) : patch g xs k = g k := by
  induction xs generalizing g with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨i,w⟩ := a
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    rw [patch,ih _ miss.2,assign_at,ite_eq_right miss.1]

theorem patch_hit (g : Space K Cell) (xs : Assignments Cell K) (a : Cell × K)
    (unique : (xs.map Prod.fst).Nodup) (written : a ∈ xs) : patch g xs a.1 = a.2 := by
  induction xs generalizing g with
  | nil => simp at written
  | cons b xs ih =>
    obtain ⟨j,w⟩ := b
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp written with rfl | later
    · rw [patch,patch_off _ _ _ unique.1]
      simp
    · exact ih _ unique.2 later

theorem patch_congr_at (xs : Assignments Cell K) (k : Cell) (g h : Space K Cell)
    (eq : g k = h k) : patch g xs k = patch h xs k := by
  induction xs generalizing g h with
  | nil => exact eq
  | cons a xs ih =>
    obtain ⟨i,w⟩ := a
    simpa only [patch] using ih (assign g i w) (assign h i w) (by simp [eq])

theorem patch_comm (g : Space K Cell) (xs ys : Assignments Cell K) (apart : Apart xs ys) :
    patch (patch g xs) ys = patch (patch g ys) xs := by
  ext k
  by_cases hit : k ∈ xs.map Prod.fst
  · have miss := apart k hit
    rw [patch_off _ _ _ miss]
    exact patch_congr_at xs k g (patch g ys) (patch_off g ys k miss).symm
  · rw [patch_off (patch g ys) xs k hit]
    exact patch_congr_at ys k (patch g xs) g (patch_off g xs k hit)

abbrev Query (Cell K : Type) :=
  Mettapedia.Machines.ReadOnlyQuery.Program Cell K (Option (Assignments Cell K))
abbrev Word (Cell K : Type) := Reads Cell K

variable {I : Type} {ds : Rules Unit} {Profile : I → Type}
variable (choices : (i : I) → Checked.Item ds (Profile i)) (ask : I → Query Cell K)

structure World (I Cell K : Type) [Zero K] where
  data : Checked.World I
  grades : Space K Cell
  log : List (I × Word Cell K)

def observation (s : World I Cell K) :=
  (Checked.observation s.data,s.grades,(↑s.log : Multiset (I × Word Cell K)))

omit [DecidableEq Cell] [DecidableEq K] in
theorem observation_iff (s t : World I Cell K) : observation s = observation t ↔
    Checked.observation s.data = Checked.observation t.data ∧
    s.grades = t.grades ∧ s.log.Perm t.log := by
  simp [observation,Multiset.coe_eq_coe]

def perform (s : World I Cell K) (i : I) : Option (World I Cell K) :=
  let query := run s.grades (ask i)
  match query.answer with
  | none => none
  | some xs => (Checked.perform choices s.data i).map
      fun t => ⟨t,patch s.grades xs,(i,query.reads)::s.log⟩

theorem perform_exact {s t : World I Cell K} {i : I} :
    perform choices ask s i = some t ↔
      ∃ xs, (run s.grades (ask i)).answer = some xs ∧
        Checked.perform choices s.data i = some t.data ∧ t.grades = patch s.grades xs ∧
        t.log = (i,(run s.grades (ask i)).reads)::s.log := by
  constructor
  · intro finished
    unfold perform at finished
    cases h : (run (⇑s.grades) (ask i)).answer <;> simp only [h] at finished
    · cases finished
    · rename_i xs
      obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp finished
      exact ⟨xs,rfl,ok,rfl,rfl⟩
  · rintro ⟨xs,h,go,updated,log⟩
    cases t
    simp_all [perform]

def certify (s : World I Cell K) (i j : I) : Bool :=
  Checked.certify choices s.data i j &&
    let qi := run s.grades (ask i)
    let qj := run s.grades (ask j)
    match qi.answer,qj.answer with
    | some xs,some ys => apart? xs ys &&
        checkReads (patch s.grades xs) qj.reads && checkReads (patch s.grades ys) qi.reads
    | _,_ => false

theorem certify_symmetric (s : World I Cell K) (i j : I) :
    certify choices ask s i j = certify choices ask s j i := by
  cases hi : (run (⇑s.grades) (ask i)).answer <;>
    cases hj : (run (⇑s.grades) (ask j)).answer <;>
    simp only [certify,hi,hj,Checked.certify_symmetric choices s.data i j]
  rw [apart?_comm]
  ac_rfl

theorem certified_square (s : World I Cell K) (i j : I)
    (ok : certify choices ask s i j = true) :
    ∃ l r, JointRound.run (perform choices ask) s [i,j] = some l ∧
      JointRound.run (perform choices ask) s [j,i] = some r ∧ observation l = observation r := by
  let qi := run s.grades (ask i)
  let qj := run s.grades (ask j)
  simp only [certify,Bool.and_eq_true] at ok
  obtain ⟨plain,weighted⟩ := ok
  obtain ⟨dl,dr,ld,rd,obs⟩ := Checked.certified_square choices s.data i j plain
  change (match qi.answer,qj.answer with
    | some xs,some ys => apart? xs ys &&
        checkReads (patch s.grades xs) qj.reads && checkReads (patch s.grades ys) qi.reads
    | _,_ => false) = true at weighted
  cases ai : qi.answer <;> cases aj : qj.answer <;> simp only [ai,aj,Bool.and_eq_true] at weighted <;> try contradiction
  rename_i xs ys
  obtain ⟨⟨disjoint,keepJ⟩,keepI⟩ := weighted
  have stableJ := run_eq_of_agrees (⇑s.grades) (⇑(patch s.grades xs)) (ask j)
    ((checkReads_iff _ _).mp keepJ)
  have stableI := run_eq_of_agrees (⇑s.grades) (⇑(patch s.grades ys)) (ask i)
    ((checkReads_iff _ _).mp keepI)
  let l : World I Cell K := ⟨dl,patch (patch s.grades xs) ys,(j,qj.reads)::(i,qi.reads)::s.log⟩
  let r : World I Cell K := ⟨dr,patch (patch s.grades ys) xs,(i,qi.reads)::(j,qj.reads)::s.log⟩
  cases fi : Checked.perform choices s.data i <;> simp only [JointRound.run,fi] at ld <;> try contradiction
  cases fj : Checked.perform choices s.data j <;> simp only [JointRound.run,fj] at rd <;> try contradiction
  rename_i li rj
  have ld' : Checked.perform choices li j = some dl := by simpa using ld
  have rd' : Checked.perform choices rj i = some dr := by simpa using rd
  have firstI : perform choices ask s i = some ⟨li,patch s.grades xs,(i,qi.reads)::s.log⟩ := by
    simp [perform,show (run (⇑s.grades) (ask i)).answer = some xs from ai,fi,qi]
  have firstJ : perform choices ask s j = some ⟨rj,patch s.grades ys,(j,qj.reads)::s.log⟩ := by
    simp [perform,show (run (⇑s.grades) (ask j)).answer = some ys from aj,fj,qj]
  have secondJ : perform choices ask ⟨li,patch s.grades xs,(i,qi.reads)::s.log⟩ j = some l := by
    simp [perform,stableJ,show (run (⇑s.grades) (ask j)).answer = some ys from aj,ld',l,qj]
  have secondI : perform choices ask ⟨rj,patch s.grades ys,(j,qj.reads)::s.log⟩ i = some r := by
    simp [perform,stableI,show (run (⇑s.grades) (ask i)).answer = some xs from ai,rd',r,qi]
  exact ⟨l,r,by simp [JointRound.run,firstI,secondJ],by simp [JointRound.run,firstJ,secondI],
    (observation_iff ..).mpr ⟨obs,patch_comm _ _ _ ((apart_exact ..).mp disjoint),.swap _ _ _⟩⟩

theorem predicts (s t : World I Cell K) (same : observation s = observation t) (i : I) :
    (perform choices ask s i).map observation = (perform choices ask t i).map observation := by
  obtain ⟨data,grades,logs⟩ := (observation_iff ..).mp same
  have base := Checked.predicts (choices i) i s.data t.data data
  change (Checked.perform choices s.data i).map Checked.observation =
    (Checked.perform choices t.data i).map Checked.observation at base
  unfold perform
  rw [← grades]
  cases answer : (run (⇑s.grades) (ask i)).answer with
  | none => simp only [answer]
  | some xs =>
    simp only [answer]
    cases first : Checked.perform choices s.data i <;> cases second : Checked.perform choices t.data i <;>
      simp only [first,second,Option.map_none,Option.map_some,Option.some.injEq] at base ⊢
    · cases base
    · cases base
    · exact (observation_iff ..).mpr ⟨base,rfl,.cons _ logs⟩

theorem licence : PrefixExchange.LocalLicence (certify choices ask) (perform choices ask) observation (fun _ => True) where
  closed := fun _ _ => True.intro
  predicts := fun _ _ eq i => predicts choices ask _ _ eq i
  swap := by intro s _ i j yes; exact certified_square choices ask s i j yes

theorem certified_run {s : World I Cell K} {xs ys : List I} {swaps : List Nat}
    (ok : PrefixExchange.liveCertificate (perform choices ask) (certify choices ask) s xs swaps = some ys) :
    (JointRound.run (perform choices ask) s xs).map observation =
      (JointRound.run (perform choices ask) s ys).map observation := by
  rw [PrefixExchange.live_certificate_eq] at ok
  exact PrefixExchange.class_preserves (licence choices ask) True.intro
    ((PrefixExchange.certificate_exact ..).mp ⟨_,ok⟩)

/-- Pick one word from the actual prefix-dependent exchange class.
This is the finite reference procedure, not a cheap explorer. -/
theorem representative_observation [LinearOrder I] (s : World I Cell K) (xs : List I) :
    let rep := PrefixExchange.representative
      (PrefixExchange.atPrefix (perform choices ask) (certify choices ask) s) xs
    (JointRound.run (perform choices ask) s rep).map observation =
      (JointRound.run (perform choices ask) s xs).map observation :=
  PrefixExchange.reference_observation (licence choices ask) (certify_symmetric choices ask) s True.intro xs

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted
