module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Perm.Basic

/-! # What an original candidate traversal certifies
A checked candidate block is either unresolved, a proved miss, or an ordered
list of successes. Every success retains its occurrence rank. Skipped
candidates need a valid exclusion, not just absence from the index's answer.
Revisiting empty blocks is harmless for a result-word observer; the visits
themselves, costs, and head effects are not quotiented. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.EquationVisits
variable {A : Type}

abbrev Blocks (A : Type) := Nat → Option (List A)
def block (f : Blocks A) (i : Nat) := ((f i).getD []).map (fun a => (i,a))
def positive (f : Blocks A) (i : Nat) := !(block f i).isEmpty
def word (f : Blocks A) (visits : List Nat) := visits.flatMap (block f)

def run (f : Blocks A) : List Nat → Option (List (Nat × A))
  | [] => some []
  | i::is_ => do
    let bs ← f i
    let tail ← run f is_
    return bs.map (fun x => (i,x)) ++ tail

theorem run_exact (f : Blocks A) (is_ : List Nat) :
    run f is_ = if is_.all (fun i => (f i).isSome) then some (word f is_) else none := by
  induction is_ with
  | nil => rfl
  | cons i is_ ih =>
    cases h : f i <;> cases yes : is_.all (fun j => (f j).isSome) <;> simp [run,word,block,h,ih,yes]

private theorem filter_word (f : Blocks A) (is_ : List Nat) :
    word f (is_.filter (positive f)) = word f is_ := by
  induction is_ with
  | nil => rfl
  | cons i tail ih =>
    cases hit : block f i with
    | nil => simpa [positive,hit,word] using ih
    | cons h t => simp [positive,hit,word] at ih ⊢; exact ih

/-- Only originally *checked* candidate ranks are in visits. An upstream
decision not to attempt a candidate must instead be covered by skip. -/
def covers (n : Nat) (f : Blocks A) (skip : Nat → Bool) (visits : List Nat) : Bool :=
  visits.all (· < n) && (visits.filter (positive f)).Nodup &&
    (List.range n).all (fun i => visits.contains i || skip i)

def SoundSkips (n : Nat) (f : Blocks A) (skip : Nat → Bool) :=
  ∀ i, i<n → skip i=true → f i=some []

private theorem hits_perm {n f skip visits} (sound : SoundSkips (A:=A) n f skip)
    (yes : covers n f skip visits = true) :
    (visits.filter (positive f)).Perm ((List.range n).filter (positive f)) := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨inside,uniq⟩,covered⟩ := yes
  apply (List.perm_ext_iff_of_nodup uniq (List.nodup_range.filter _)).mpr
  intro i
  simp only [List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨mem,h⟩; exact ⟨inside _ mem,h⟩
  · rintro ⟨lt,h⟩
    rcases Bool.or_eq_true_iff.mp (covered i (List.mem_range.mpr lt)) with found | omitted
    · exact ⟨List.contains_iff_mem.mp found,h⟩
    · simp [positive,block,sound _ lt omitted] at h

theorem complete {n f skip visits xs} (sound : SoundSkips (A:=A) n f skip)
    (yes : covers n f skip visits = true) (got : run f visits = some xs) :
    run f (List.range n) = some (word f (List.range n)) ∧ xs.Perm (word f (List.range n)) := by
  have perm := hits_perm sound yes
  have covered := (Bool.and_eq_true_iff.mp yes).2
  rw [run_exact] at got ⊢
  split at got
  · rename_i old
    have all_ : (List.range n).all (fun i => (f i).isSome)=true := by
      apply List.all_eq_true.mpr
      intro i mem
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp covered i mem) with at_ | skip_
      · exact List.all_eq_true.mp old i (List.contains_iff_mem.mp at_)
      · simp [sound _ (List.mem_range.mp mem) skip_]
    obtain rfl := Option.some.inj got
    rw [all_]
    refine ⟨rfl,?_⟩
    rw [← filter_word f visits,← filter_word f (List.range n)]
    exact perm.flatMap_right _
  · cases got

/-- On complete runs only inversions between positive ranks can affect
the original rank-labelled word. Reordering misses is not observable here. -/
theorem ordered_hits {n f skip visits} (sound : SoundSkips (A:=A) n f skip)
    (yes : covers n f skip visits = true) :
    (visits.filter (positive f)).Pairwise (· < ·) ↔
      visits.filter (positive f) = (List.range n).filter (positive f) := by
  have original := (List.pairwise_lt_range (n:=n)).filter (positive f)
  constructor
  · intro order
    exact (hits_perm sound yes).eq_of_pairwise' order original
  · intro eq; rwa [eq]

inductive Reason where | visitorStop | interrupted | declined
  deriving DecidableEq, Repr

inductive End where
  | exhausted
  | cut (why : Reason) (lastBlock : Option (Nat × Nat))
  deriving DecidableEq, Repr

inductive Verdict (E : Type) where
  | complete (word : List E)
  | prefix_ (reason : Reason) (word : List E)
  | unchecked
  deriving DecidableEq, Repr

abbrev Status (A : Type) := Verdict (Nat × A)

def validVisits (n : Nat) (f : Blocks A) (visits : List Nat) : Bool :=
  visits.all (· < n) && (visits.filter (positive f)).Nodup

/-- Count actual successes in the last candidate, not syntactic matches in
unvisited candidates. Stop requested by a visitor follows a real emission. -/
def piece (n : Nat) (f : Blocks A) (seen : List Nat) (why : Reason) :
    Option (Nat × Nat) → Option (List (Nat × A))
  | none => if why = .visitorStop then none else some []
  | some (i,k) => do
    if i ≥ n ∨ i ∈ seen ∨ k = 0 then none else
    let bs ← f i
    if k ≤ bs.length then some ((bs.take k).map (fun a => (i,a))) else none

def assess (n : Nat) (f : Blocks A) (skip : Nat → Bool) (visits : List Nat) (exit_ : End) : Status A :=
  if validVisits n f visits then
    match run f visits with
    | none => .unchecked
    | some xs => match exit_ with
      | .exhausted => if covers n f skip visits then .complete xs else .unchecked
      | .cut why last => match piece n f visits why last with
        | none => .unchecked
        | some part => .prefix_ why (xs++part)
  else .unchecked

theorem completion_sound {n f skip visits ending xs} (sound : SoundSkips (A:=A) n f skip)
    (accepted : assess n f skip visits ending = .complete xs) :
    ending = .exhausted ∧ run f visits = some xs ∧
      run f (List.range n) = some (word f (List.range n)) ∧ xs.Perm (word f (List.range n)) := by
  by_cases valid : validVisits n f visits = true
  · cases got : run f visits with
    | none => simp [assess,valid,got] at accepted
    | some w =>
      cases ending with
      | exhausted =>
        by_cases cover : covers n f skip visits = true
        · have eq : w=xs := by simpa [assess,valid,got,cover] using accepted
          subst w; exact ⟨rfl,rfl,complete sound cover got⟩
        · simp [assess,valid,got,cover] at accepted
      | cut why last =>
        cases h : piece n f visits why last <;> simp [assess,valid,got,h] at accepted
  · simp [assess,valid] at accepted

theorem stopped_exact {n} (f : Blocks A) (skip : Nat → Bool) (before : List Nat) (i count : Nat)
    (claimed : List (Nat × A)) :
    assess n f skip before (.cut .visitorStop (some (i,count))) = .prefix_ .visitorStop claimed ↔
      validVisits n f before=true ∧ i<n ∧ i ∉ before ∧ 0<count ∧
      ∃ head bs, run f before = some head ∧ f i = some bs ∧ count ≤ bs.length ∧
        claimed = head ++ (bs.take count).map (fun a => (i,a)) := by
  by_cases valid : validVisits n f before = true
  · cases r : run f before with
    | none => simp [assess,valid,r]
    | some head =>
      simp only [assess,valid,ite_true,r,true_and,Option.some.injEq]
      by_cases good : i<n ∧ i ∉ before ∧ 0<count
      · obtain ⟨inner,fresh,pos⟩ := good
        have high := Nat.not_le_of_gt inner
        have nz := Nat.ne_of_gt pos
        cases b : f i with
        | none => simp [piece,high,fresh,nz,inner,pos,b]
        | some bs =>
          by_cases enough : count ≤ bs.length
          · simp [piece,high,fresh,nz,inner,pos,b,enough,eq_comm (a:=claimed)]
          · simp [piece,high,fresh,nz,b,enough]
      · have bad : i ≥ n ∨ i ∈ before ∨ count=0 := by
          by_cases h : i<n <;> by_cases k : i ∈ before <;> simp_all
        have no := show piece n f before .visitorStop (some (i,count)) = none by simp only [piece,bad,ite_true]
        rw [no]
        simp only [reduceCtorEq,false_iff]
        rintro ⟨lt,mem,pos,_⟩; exact good ⟨lt,mem,pos⟩
  · simp [assess,valid]

theorem run_append (f : Blocks A) (a b : List Nat) :
    run f (a++b) = (run f a).bind (fun first => (run f b).map (first++·)) := by
  induction a with
  | nil => simp [run]
  | cons i a ih =>
    cases h : f i <;> cases t : run f a <;> cases u : run f b <;> simp [run,ih,h,t,u,List.append_assoc]

/-- At a visitor stop the word is a genuine prefix through the last
candidate. No completion or equality with a prefix of *declaration
order* is inferred. -/
theorem prefix_witness {n f skip before i k xs} (ok : assess (A:=A) n f skip before (.cut .visitorStop (some (i,k))) =
    .prefix_ .visitorStop xs) : ∃ rest, run f (before++[i]) = some (xs++rest) := by
  obtain ⟨_,_,_,_,head,bs,old,at_,_,rfl⟩ := (stopped_exact ..).mp ok
  refine ⟨(bs.drop k).map (fun a => (i,a)),?_⟩
  rw [run_append,old]
  simp [run,at_,List.append_assoc]

/-- In a unitary matcher an occurrence emits at most one principal offer.
For this profile, labelled answers are in declaration order exactly
when the successful occurrence ranks increase. -/
def Unitary (f : Blocks A) := ∀ i bs, f i = some bs → bs.length ≤ 1

theorem word_ranks (f : Blocks A) (one : Unitary f) (vs : List Nat) :
    (word f vs).map Prod.fst = vs.filter (positive f) := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    cases h : f i with
    | none => simpa [positive,block,word,h] using ih
    | some bs =>
      have short := one i bs h
      cases bs with
      | nil => simpa [positive,block,word,h] using ih
      | cons a tail =>
        obtain rfl : tail = [] := by simpa using short
        simpa [positive,block,word,h] using ih

theorem exact_order_iff {n f skip visits} (sound : SoundSkips (A:=A) n f skip) (one : Unitary f)
    (yes : covers n f skip visits = true) :
    word f visits = word f (List.range n) ↔ (visits.filter (positive f)).Pairwise (· < ·) := by
  rw [ordered_hits sound yes]
  constructor
  · intro eq; rw [← word_ranks f one,eq,word_ranks f one]
  · intro eq; rw [← filter_word f visits,eq,filter_word]

end Mettapedia.Languages.MeTTa.SpaceTheory.EquationVisits
