module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.TeamInformation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.GroupTheory.Perm.Basic

/-!
# What is determined by an anonymous reply bag?

The roster is fixed. Each person has exactly one value. A coalition sees
the bag of answers and knows its own entries. We make no assumption on
their values or their distribution. This is inference from exact answers,
not a protocol for obtaining consent or enforcing secrecy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.AnonymousReplies

variable {I A : Type*} [DecidableEq I] [Fintype I]

def report (s : Finset I) (x : I → A) := s.val.map x

def agree (known : Finset I) (x y : I → A) :=
  report Finset.univ x = report Finset.univ y ∧ ∀ i ∈ known, x i = y i

omit [Fintype I] in
theorem split {known roster : Finset I} (h : known ⊆ roster) (x : I → A) :
    report (roster \ known) x + report known x = report roster x := by
  have eq := (Finset.disjUnion_eq_union _ _ (Finset.sdiff_disjoint
    (s := known) (t := roster))).trans (Finset.sdiff_union_of_subset h)
  exact (Multiset.map_add x _ _).symm.trans (congrArg (fun s => report s x) eq)

theorem unseen {known : Finset I} {x y : I → A} (ok : agree known x y) :
    report (Finset.univ \ known) x = report (Finset.univ \ known) y := by
  have same : report known x = report known y := Multiset.map_congr rfl ok.2
  apply add_right_cancel (b := report known x)
  exact (split (Finset.subset_univ _) _).trans
    (ok.1.trans ((split (Finset.subset_univ _) _).symm.trans (congrArg _ same.symm)))

omit [DecidableEq I] in
theorem permute (x : I → A) (e : Equiv.Perm I) :
    report Finset.univ (x ∘ e) = report Finset.univ x := by
  have eq := congrArg (fun s => report s x) (Finset.map_univ_equiv e)
  simp only [report,Finset.map_val,Multiset.map_map] at eq
  exact eq

/-- The possible replies at an unknown slot are exactly the replies
    still present after removing the coalition's own occurrences. -/
theorem alternatives {known : Finset I} {i : I} (outside : i ∉ known)
    (x : I → A) (a : A) :
    (∃ y, agree known x y ∧ y i = a) ↔ ∃ j ∉ known, x j = a := by
  constructor
  · rintro ⟨y,ok,rfl⟩
    have mem : y i ∈ report (Finset.univ \ known) y :=
      Multiset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,rfl⟩
    rw [← unseen ok] at mem
    obtain ⟨j,h,e⟩ := Multiset.mem_map.mp mem
    exact ⟨j,(Finset.mem_sdiff.mp h).2,e⟩
  rintro ⟨j,out,e⟩
  refine ⟨x ∘ Equiv.swap i j,⟨(permute x _).symm,?_⟩,by simp [e]⟩
  intro k hk
  have ki : k ≠ i := fun h => outside (h ▸ hk)
  have kj : k ≠ j := fun h => out (h ▸ hk)
  simp [Equiv.swap_apply_of_ne_of_ne ki kj]

def determined (known : Finset I) (x : I → A) (i : I) :=
  ∀ y, agree known x y → y i = x i

theorem determined_iff (known : Finset I) (x : I → A) (i : I) :
    determined known x i ↔ i ∈ known ∨ ∀ j ∉ known, x j = x i := by
  by_cases inside : i ∈ known
  · exact ⟨fun _ => .inl inside, fun _ _ h => (h.2 i inside).symm⟩
  rw [or_iff_right inside]
  constructor
  · intro h j hj
    obtain ⟨y,ok,e⟩ := (alternatives inside x (x j)).mpr ⟨j,hj,rfl⟩
    exact e.symm.trans (h _ ok)
  intro h y ok
  obtain ⟨j,out,e⟩ := (alternatives inside x (y i)).mp ⟨y,ok,rfl⟩
  exact e.symm.trans (h _ out)

/-- A question about a sub-roster is a view in the common decision
    problem. Pooling views shares their answers with the decision maker. -/
def channel (s : Finset I) : Mettapedia.Cybernetics.Observer (I → A) (Multiset A) :=
  ⟨report s⟩

omit [Fintype I] [DecidableEq I] in
theorem reconstruct_iff (questions : Set (Finset I)) (i : I) :
    TeamInformation.possible (TeamInformation.pool (channel (A := A)) questions)
      (fun x a => a = x i) ↔
    ∀ x y : I → A, (∀ s ∈ questions, report s x = report s y) → x i = y i := by
  refine (TeamInformation.single_answer (channel (I := I) (A := A)) (S := questions)
    (fun x => x i)).trans ?_
  constructor
  · intro detect x y agree
    by_contra clash
    obtain ⟨s,m,diff⟩ := detect x y clash
    exact diff (agree _ m)
  intro certain x y clash
  by_contra! none
  exact clash (certain x y fun s h => by_contra (none s h))

/-- If the population is unchanged except for withdrawing a known
    participant, two exact bags reveal the withdrawn reply. -/
theorem withdrawal {x y : I → A} (i : I)
    (before : report Finset.univ x = report Finset.univ y)
    (after : report (Finset.univ.erase i) x = report (Finset.univ.erase i) y) :
    x i = y i := by
  have rest : report (Finset.univ \ {i}) x = report (Finset.univ \ {i}) y := by
    simpa [Finset.sdiff_singleton_eq_erase] using after
  have sub : ({i} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  rw [← split sub x, ← split sub y, rest] at before
  have one := add_left_cancel before
  simpa [report] using one

/-- A family of intersection counts detects membership at one position.
    Taking this property at every position gives a detecting family. -/
def detects (questions : Set (Finset I)) (i : I) :=
  ∀ s t : Finset I, (∀ q ∈ questions, (q ∩ s).card = (q ∩ t).card) → (i ∈ s ↔ i ∈ t)

omit [Fintype I] in
theorem binary_report (q s : Finset I) (a b : A) :
    report q (fun k => if k ∈ s then a else b) =
      Multiset.replicate (q.card - (q ∩ s).card) b + Multiset.replicate (q ∩ s).card a := by
  have sub : q ∩ s ⊆ q := Finset.inter_subset_left
  rw [← split sub, ← Finset.card_sdiff_of_subset sub]
  congr 1
  · have eq : report (q \ (q ∩ s)) (fun k => if k ∈ s then a else b) =
        report (q \ (q ∩ s)) (fun _ => b) := by
      apply Multiset.map_congr rfl
      intro k ok
      obtain ⟨m,absent⟩ := Finset.mem_sdiff.mp ok
      exact ite_eq_right (fun ks => absent (Finset.mem_inter.mpr ⟨m,ks⟩))
    rw [eq]
    exact Multiset.map_const' _ _
  have eq : report (q ∩ s) (fun k => if k ∈ s then a else b) =
      report (q ∩ s) (fun _ => a) := by
    apply Multiset.map_congr rfl
    exact fun k m => ite_eq_left (Finset.mem_inter.mp m).2
  rw [eq]
  exact Multiset.map_const' _ _

theorem count_reply [DecidableEq A] (q : Finset I) (x : I → A) (a : A) :
    Multiset.count a (report q x) =
    (q ∩ Finset.univ.filter (fun i => a = x i)).card := by
  have e : q ∩ Finset.univ.filter (fun i => a = x i) = q.filter (fun i => a = x i) := by
    ext
    simp
  rw [report,Multiset.count_map,e]
  rfl

/-- Binary countermodels suffice even when the response space is infinite.
    No prior or independence hypothesis is needed. -/
theorem detecting_iff [Nontrivial A] (questions : Set (Finset I)) (i : I) :
    TeamInformation.possible (TeamInformation.pool (channel (A := A)) questions)
      (fun x a => a = x i) ↔ detects questions i := by
  classical
  rw [reconstruct_iff]
  constructor
  · intro solve s t counts
    obtain ⟨a,b,ne⟩ := exists_pair_ne A
    have e := solve (fun k => if k ∈ s then a else b) (fun k => if k ∈ t then a else b)
      fun q h => by rw [binary_report,binary_report,counts q h]
    by_cases m : i ∈ s <;> by_cases n : i ∈ t <;> simp_all
  intro recover x y same
  have eq := recover (Finset.univ.filter fun k => x i = x k)
    (Finset.univ.filter fun k => x i = y k)
    (fun q h => by rw [← count_reply q x (x i),← count_reply q y (x i),same _ h])
  simpa using eq.mp (by simp)

theorem one_unknown (i : I) (x : I → A) :
    determined (Finset.univ.erase i) x i := by
  rw [determined_iff]
  right
  intro j hj
  simp at hj
  exact congrArg x hj

namespace Three

def pairs : Set (Finset (Fin 3)) := {q | q.card = 2}

private theorem sufficient : ∀ i : Fin 3, ∀ s t : Finset (Fin 3),
    ({0,1} ∩ s).card = ({0,1} ∩ t).card →
    ({0,2} ∩ s).card = ({0,2} ∩ t).card →
    ({1,2} ∩ s).card = ({1,2} ∩ t).card →
    (i ∈ s ↔ i ∈ t) := by decide

/-- All three pairs, no singletons and no named replies. -/
theorem every_person (i : Fin 3) : detects pairs i :=
  fun s t h => sufficient i s t (h _ (by simp only [pairs,Set.mem_ofPred_eq]; decide))
    (h _ (by simp only [pairs,Set.mem_ofPred_eq]; decide))
    (h _ (by simp only [pairs,Set.mem_ofPred_eq]; decide))

/-- The two pairs containing the first person do not suffice. The
    *other* pair is what resolves the ambiguity. -/
theorem two_pairs_fail : ¬ detects {{0,1},{0,2}} (0 : Fin 3) := by
  intro forced
  have wrong := forced {0} {1,2} (by
    intro q h
    rcases (show q = {0,1} ∨ q = {0,2} from h) with rfl|rfl <;> decide)
  exact (by decide : ¬ ((0 : Fin 3) ∈ ({0} : Finset _) ↔ 0 ∈ ({1,2} : Finset (Fin 3)))) wrong

def splitReply (i : Fin 3) := decide (i = 0)

theorem one_known :
    ¬ determined {1} splitReply 0 ∧ determined {0} splitReply 1 := by
  simp only [determined_iff]
  decide

end Three

end Mettapedia.CognitiveArchitecture.CollectiveAgency.AnonymousReplies
