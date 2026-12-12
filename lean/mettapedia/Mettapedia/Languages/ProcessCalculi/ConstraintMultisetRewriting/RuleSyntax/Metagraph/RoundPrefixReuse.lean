module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixGuards

/-! # Exactly when a prefix query can retain its entry observation
A guard can lose matches through erasure or through a new solution;
it can gain matches on old atoms or newly published ones. A count may
stay equal by cancellation while the identity of every witness changes. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReuse
open RoundPrefixView RoundPrefixGuards
variable {I A : Type} [DecidableEq I]

def was (old : A → Bool) (x : I × A) := old x.2
def now (new_ : A → Bool) (d : Delta I A) (x : I × A) := decide (x.1 ∉ d.gone) && new_ x.2

def oldCount (old : A → Bool) (base : Entries I A) := base.countP (was old)
def newCount (new_ : A → Bool) (base : Entries I A) (d : Delta I A) :=
  base.countP (now new_ d) + d.made.countP new_

def lost (old new_ : A → Bool) (base : Entries I A) (d : Delta I A) :=
  base.countP fun x => was old x && !(now new_ d x)
def gained (old new_ : A → Bool) (base : Entries I A) (d : Delta I A) :=
  base.countP (fun x => !was old x && now new_ d x) + d.made.countP new_

theorem conservation (old new_ : A → Bool) (base : Entries I A) (d : Delta I A) :
    newCount new_ base d + lost old new_ base d = oldCount old base + gained old new_ base d := by
  unfold newCount oldCount lost gained
  induction base with
  | nil => simp
  | cons x xs ih =>
    cases a : was old x <;> cases b : now new_ d x <;> simp [a,b] <;> omega

theorem same_count (old new_ : A → Bool) (base : Entries I A) (d : Delta I A) :
    oldCount old base = newCount new_ base d ↔ lost old new_ base d = gained old new_ base d := by
  have := conservation old new_ base d; omega

omit [DecidableEq I] in
private theorem pieces (q : A → Bool) (xs : Entries I A) (ys : List A) :
    ((scan q ⟨xs,ys⟩).map Prod.fst) =
      (xs.filter (was q)).map (fun x => (Sum.inl x.1 : I ⊕ Nat)) ++
      (ys.zipIdx.filter (fun x => q x.1)).map (fun x => Sum.inr x.2) := by
  simp only [scan,List.map_append,List.map_map,Function.comp_def]; rfl

theorem scan_count (q : A → Bool) (base : Entries I A) (d : Delta I A) :
    (scan q (materialize base d)).length = newCount q base d := by
  simp only [scan,materialize,newCount,keep,List.length_append,List.length_map,List.filter_filter,
    ← List.countP_eq_length_filter]
  congr 1
  · apply List.countP_congr; intro x _; simp [now,and_comm]
  · change d.made.zipIdx.countP (q ∘ Prod.fst) = _
    rw [← List.countP_map, List.zipIdx_map_fst]

def witnessed (q : A → Bool) (s : Live I A) := ((scan q s).map Prod.fst).toFinset

/-- This tests changes at original occurrences and makes, without comparing
two assembled result sets. It applies separately to certain and possible
matches when a solution changes. -/
def retain (old new_ : A → Bool) (base : Entries I A) (d : Delta I A) :=
  base.all (fun x => was old x == now new_ d x) && !(d.made.any new_)

private theorem fromEntry (q : A → Bool) (base : Entries I A) (d : Delta I A) (nd : (base.map Prod.fst).Nodup)
    {i : I} {a : A} (present : (i,a) ∈ base) :
    Sum.inl i ∈ witnessed q (materialize base d) ↔ now q d (i,a) = true := by
  unfold witnessed; rw [pieces]; simp only [materialize,keep,List.mem_toFinset,List.mem_append,List.mem_map,
    List.mem_filter,Sum.inl.injEq,reduceCtorEq,and_false,exists_false,or_false,now,Bool.and_eq_true,decide_eq_true_eq,was]
  constructor
  · rintro ⟨⟨j,b⟩,⟨⟨member,live⟩,test⟩,rfl⟩
    have same : (j,b) = (j,a) := List.inj_on_of_nodup_map nd member present rfl
    cases same; exact ⟨live,test⟩
  · rintro ⟨live,test⟩; exact ⟨(i,a),⟨⟨present,live⟩,test⟩,rfl⟩

private theorem born (q : A → Bool) (base : Entries I A) (d : Delta I A) (j : Nat) :
    Sum.inr j ∈ witnessed q (materialize base d) ↔ ∃ a, d.made[j]? = some a ∧ q a = true := by
  unfold witnessed; rw [pieces]
  simp only [materialize,List.mem_toFinset,List.mem_append,List.mem_map,List.mem_filter,reduceCtorEq,and_false,exists_false,
    false_or,Sum.inr.injEq,Prod.exists,List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨a,_,⟨h,ok⟩,rfl⟩; exact ⟨a,h,ok⟩
  · rintro ⟨a,h,ok⟩; exact ⟨a,j,⟨h,ok⟩,rfl⟩

theorem retain_exact (old new_ : A → Bool) (base : Entries I A) (nd : (base.map Prod.fst).Nodup) (d : Delta I A) :
    retain old new_ base d = true ↔ witnessed old (materialize base empty) = witnessed new_ (materialize base d) := by
  simp only [retain,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.not_eq_true',List.any_eq_false]
  constructor
  · rintro ⟨stable,noBirth⟩
    ext x; cases x with
    | inl i =>
      by_cases exists_ : ∃ a, (i,a) ∈ base
      · obtain ⟨a,hit⟩ := exists_
        rw [fromEntry _ _ _ nd hit,fromEntry _ _ _ nd hit,← stable _ hit]
        simp [now,was,empty]
      · simp only [witnessed,pieces,materialize,keep,List.mem_toFinset,List.mem_map,List.mem_append,List.mem_filter,
          Sum.inl.injEq,reduceCtorEq,and_false,exists_false,or_false]
        constructor <;> rintro ⟨⟨_,a⟩,⟨⟨hit,_⟩,_⟩,rfl⟩ <;> exact False.elim (exists_ ⟨a,hit⟩)
    | inr j =>
      rw [born,born]; simp only [empty,List.getElem?_nil,reduceCtorEq,false_and,exists_false,false_iff]
      rintro ⟨a,hit,pass⟩
      have := noBirth a (List.mem_of_getElem? hit); simp_all
  · intro eq
    constructor
    · rintro ⟨i,a⟩ hit
      have obs := Set.ext_iff.mp (congrArg (fun z : Finset (I ⊕ Nat) => (z : Set (I ⊕ Nat))) eq) (Sum.inl i)
      change (_ ∈ witnessed old _ ↔ _ ∈ witnessed new_ _) at obs
      rw [fromEntry _ _ _ nd hit,fromEntry _ _ _ nd hit] at obs
      apply Bool.eq_iff_iff.mpr; simpa [now,empty,was] using obs
    · intro a hit
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hit
      cases h : new_ a with
      | false => decide
      | true =>
        have birth := (born new_ base d j).mpr ⟨a,hj,h⟩
        rw [← eq,born] at birth; simp [empty] at birth

theorem equal_scan_lengths (old new_ : A → Bool) (base : Entries I A) (d : Delta I A) :
    (scan old (materialize base empty)).length = (scan new_ (materialize base d)).length ↔
      lost old new_ base d = gained old new_ base d := by
  have same : newCount old base empty = oldCount old base := by
    simp only [newCount,empty,List.countP_nil,Nat.add_zero,oldCount]
    apply List.countP_congr; intro x _; simp [now,was]
  rw [scan_count,scan_count,same,same_count]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReuse
