module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterMap
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FirstWitness

/-!
# When can a presence query on a filter stop at its first hit?

Each invocation of the predicate offers a finite list of alternatives,
each with its own trace. The invocations are independent. Compare
completed answer lists, answer bags, and sets of possible answers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterWitness

open FilterMap

abbrev Choice (E : Type) := Bool × List E
abbrev Results (E : Type) := List (Choice E)

variable {A E : Type} (f : Callback A Bool E)

def combine (x y : Choice E) : Choice E := (x.1 || y.1, x.2 ++ y.2)

def finish (x : Choice E) (ys : Results E) := ys.map (combine x)

def visit (x : Choice E) (ys : Results E) := if x.1 then [x] else finish x ys

def short : List A → Results E
  | [] => [(false,[])]
  | a :: xs => (f a).flatMap fun x => visit x (short xs)

def occupied (out : Output Bool E) : Choice E := (out.1.any id, out.2)

def eager (xs : List A) : Results E := (run f xs).map occupied

theorem filtered (xs : List A) : eager f xs =
    (after f id xs).map (fun out => (!out.1.isEmpty, out.2)) := by
  simp only [eager,after,List.map_map]
  apply List.map_congr_left
  rintro ⟨ys,t⟩ mem
  clear mem
  simp only [Function.comp,keep,occupied, Prod.mk.injEq, and_true]
  induction ys with
  | nil => rfl
  | cons b ys ih => cases b <;> simp [ih]

theorem eager_step (a : A) (xs : List A) :
    eager f (a :: xs) = (f a).flatMap fun x => finish x (eager f xs) := by
  simp only [eager,run,List.map_flatMap,finish,List.map_map]
  apply List.flatMap_congr
  intro x _
  apply List.map_congr_left
  intro y _
  rfl

theorem one_eager (a : A) : eager f [a] = f a := by
  simp only [eager,run_one,List.map_map]
  induction f a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,ih]
    simp [Function.comp,occupied,one]

theorem one_short (a : A) : short f [a] = f a := by
  rw [short,short]
  induction f a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih]
    rcases x with ⟨b,t⟩
    cases b <;> simp [visit,finish,combine]

def NoHit := ∀ a x, x ∈ f a → x.1 = false

def Single := ∀ a, (f a).length = 1

def Silent := ∀ a, ∃ b, f a = [(b,[])]

def Total := ∀ a, f a ≠ []

theorem no_hit (none : NoHit f) (xs : List A) : short f xs = eager f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [short,eager_step,ih]
    apply List.flatMap_congr
    intro x h
    simp [visit,none a x h]

/-- Every successful first choice contributes one result to the
short traversal, but as many as there are completions to the filter.
All changes in this comparison point in the same direction. -/
theorem counts (xs ys : Results E) :
    let s := (xs.flatMap fun x => visit x ys).length
    let l := (xs.flatMap fun x => finish x ys).length
    (ys.length ≤ 1 → l ≤ s) ∧ (1 ≤ ys.length → s ≤ l) ∧
    (s = l → ∀ x ∈ xs, x.1 = true → ys.length = 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append, List.mem_cons,
      show (finish x ys).length = ys.length by simp [finish],
      show (visit x ys).length = if x.1 then 1 else ys.length by
        cases h : x.1 <;> simp [visit,h,finish]]
    dsimp only at ih
    obtain ⟨le,ge,same⟩ := ih
    cases h : x.1 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine ⟨by omega,by omega,?_⟩
      intro eq y mem yes
      rcases mem with rfl | m
      · simp [h] at yes
      · exact same (by omega) y m yes
    · refine ⟨by omega,by omega,?_⟩
      intro eq _ _ _
      rcases le_total ys.length 1 with small | big
      · have := le small
        omega
      · have := ge big
        omega

theorem multiplicity (lengths : ∀ xs, (short f xs).length = (eager f xs).length) :
    NoHit f ∨ Single f := by
  by_cases none : NoHit f
  · exact .inl none
  unfold NoHit at none
  push Not at none
  obtain ⟨a,x,mem,hit⟩ := none
  right
  intro b
  have eq := lengths [a,b]
  rw [short,one_short,eager_step,one_eager] at eq
  exact (counts (f a) (f b)).2.2 eq x mem (by simpa using hit)

theorem unique (one : Single f) (a : A) : ∃ b t, f a = [(b,t)] := by
  obtain ⟨⟨b,t⟩,h⟩ := List.length_eq_one_iff.mp (one a)
  exact ⟨b,t,h⟩

/-- Two inputs witness every obstruction to preserving traces.
A suffix must have exactly one execution and contribute no events. -/
theorem ordered :
    (∀ xs, short f xs = eager f xs) ↔ NoHit f ∨ Silent f := by
  constructor
  · intro all
    rcases multiplicity f (fun xs => congrArg List.length (all xs)) with h | single
    · exact .inl h
    by_cases none : NoHit f
    · exact .inl none
    unfold NoHit at none
    push Not at none
    obtain ⟨a,x,mem,hit⟩ := none
    obtain ⟨u,t,ha⟩ := unique f single a
    rw [ha,List.mem_singleton] at mem
    subst x
    have hu : u = true := by simpa using hit
    subst u
    right
    intro b
    obtain ⟨v,r,hb⟩ := unique f single b
    have eq := all [a,b]
    rw [short,eager_step,ha,one_short,one_eager,hb] at eq
    simp [visit,finish,combine] at eq
    exact ⟨v, by simp [hb,eq]⟩
  · rintro (none | silent)
    · exact no_hit f none
    intro xs
    suffices ∃ b, short f xs = [(b,[])] ∧ eager f xs = [(b,[])] by
      obtain ⟨b,s,e⟩ := this
      exact s.trans e.symm
    induction xs with
    | nil => exact ⟨false,rfl,rfl⟩
    | cons a xs ih =>
      obtain ⟨u,s,e⟩ := ih
      obtain ⟨v,hv⟩ := silent a
      refine ⟨v || u,?_⟩
      rw [short,eager_step,hv,s,e]
      cases v <;> simp [visit,finish,combine]

theorem single_values (one : Single f) (xs : List A) :
    (short f xs).map Prod.fst = (eager f xs).map Prod.fst := by
  suffices ∃ b s t, short f xs = [(b,s)] ∧ eager f xs = [(b,t)] by
    obtain ⟨b,s,t,hs,ht⟩ := this
    simp [hs,ht]
  induction xs with
  | nil => exact ⟨false,[],[],rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨b,s,t,hs,ht⟩ := ih
    obtain ⟨v,r,hv⟩ := unique f one a
    refine ⟨v || b,if v then r else r ++ s,r ++ t,?_⟩
    rw [short,eager_step,hv,hs,ht]
    cases v <;> simp [visit,finish,combine]

theorem bag :
    (∀ xs, ((short f xs).map Prod.fst).Perm ((eager f xs).map Prod.fst)) ↔
      NoHit f ∨ Single f := by
  constructor
  · intro all
    exact multiplicity f (fun xs => by simpa using (all xs).length_eq)
  · rintro (none | one) xs
    · rw [no_hit f none]
    · rw [single_values f one]

def possible (ys : Results E) : Set Bool := {b | ∃ t, (b,t) ∈ ys}

theorem can_finish (total : Total f) (xs : List A) : ∃ z, z ∈ eager f xs := by
  induction xs with
  | nil => exact ⟨(false,[]),List.mem_singleton_self _⟩
  | cons a xs ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (f a) (total a)
    obtain ⟨z,hz⟩ := ih
    rw [eager_step]
    exact ⟨combine x z,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨z,hz,rfl⟩⟩⟩

theorem distribute (xs : Results E) (k : Choice E → Results E) (b : Bool) :
    b ∈ possible (xs.flatMap k) ↔ ∃ x ∈ xs, b ∈ possible (k x) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp h
    exact ⟨x,hx,t,mem⟩
  · rintro ⟨x,hx,t,h⟩
    exact ⟨t,List.mem_flatMap.mpr ⟨x,hx,h⟩⟩

theorem miss (x : Choice E) (no : x.1 = false) (ys : Results E) :
    possible (finish x ys) = possible ys := by
  ext b
  constructor
  · rintro ⟨t,mem⟩
    obtain ⟨⟨z,r⟩,hz,eq⟩ := List.mem_map.mp mem
    have e : z = b := by simpa [combine,no] using congrArg Prod.fst eq
    exact ⟨r,e ▸ hz⟩
  · rintro ⟨r,h⟩
    exact ⟨x.2 ++ r,List.mem_map.mpr ⟨(b,r),h,by simp [combine,no]⟩⟩

theorem hit (x : Choice E) (yes : x.1 = true) (ys : Results E) (nonempty : ∃ y, y ∈ ys) :
    possible (finish x ys) = possible [x] := by
  ext b
  constructor
  · rintro ⟨t,mem⟩
    obtain ⟨y,_,eq⟩ := List.mem_map.mp mem
    have e : true = b := by simpa [combine,yes] using congrArg Prod.fst eq
    exact ⟨x.2,List.mem_singleton.mpr (by rw [← e, ← yes])⟩
  · rintro ⟨t,h⟩
    obtain ⟨y,hy⟩ := nonempty
    have e : b = true := (congrArg Prod.fst (List.mem_singleton.mp h)).trans yes
    exact ⟨x.2 ++ y.2,List.mem_map.mpr ⟨y,hy,by simp [combine,yes,e]⟩⟩

theorem sets :
    (∀ xs, possible (short f xs) = possible (eager f xs)) ↔ NoHit f ∨ Total f := by
  constructor
  · intro all
    by_cases none : NoHit f
    · exact .inl none
    unfold NoHit at none
    push Not at none
    obtain ⟨a,x,mem,h⟩ := none
    have yes : x.1 = true := by simpa using h
    right
    intro b empty
    have haveOne : true ∈ possible (short f [a,b]) := by
      rw [short,distribute]
      refine ⟨x,mem,x.2,?_⟩
      rw [visit,ite_eq_left yes,List.mem_singleton,← yes]
    rw [all,eager_step,one_eager,empty] at haveOne
    simp [possible,finish] at haveOne
  · rintro (none | total) xs
    · rw [no_hit f none]
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [short,eager_step]
      ext b
      rw [distribute,distribute]
      apply exists_congr
      intro x
      apply and_congr_right
      intro _
      cases h : x.1
      · simp only [visit,h,Bool.false_eq_true,ite_false,miss x h,ih]
      · rw [visit,ite_eq_left h,hit x h _ (can_finish f total xs)]

open FirstWitness Mettapedia.Languages.MeTTa.Relay

def logged (p : World A) (events : A → List E) : Callback A Bool E :=
  fun a => [(p a,events a)]

theorem short_trace (p : World A) (events : A → List E) (k : ℕ) (xs : List A) :
    short (logged p events) xs = [((answer p k xs).isSome,(log p xs).flatMap events)] := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    rw [short,ih (k+1)]
    cases h : p a <;> simp [answer,log,logged,h,visit,finish,combine]

theorem eager_trace (p : World A) (events : A → List E) (k : ℕ) (xs : List A) :
    eager (logged p events) xs = [((answer p k xs).isSome,xs.flatMap events)] := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    rw [eager_step,ih (k+1)]
    cases h : p a <;> simp [answer,logged,h,finish,combine]

theorem witness (p : World A) (events : A → List E) (xs : List A) :
    true ∈ possible (eager (logged p events) xs) ↔ ∃ i, Nonempty (Hit p xs 0 i) := by
  rw [eager_trace p events 0 xs]
  simp only [← evidence,possible,Set.mem_ofPred_eq,List.mem_singleton,Prod.mk.injEq]
  cases answer p 0 xs <;> simp

/-- Under a law on total completions, ask when the shorter program
will return a particular position. Empty sets of worlds cannot force it. -/
theorem stable (p : World A) (events : A → List E) (xs : List A)
    (law : Set (World A)) (known : Reading A) :
    RetainedAnswers.Decided law known
        (scan 0 xs) (answer p 0 xs) →
      ∀ v ∈ law, AllResults.Extends known v →
        short (logged v events) xs = short (logged p events) xs := by
  intro determined v lawful compatible
  have keep := ((forced_iff p xs 0 law known).mp determined).2 v lawful compatible
  have path : log v xs = log p xs := by
    clear determined
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have first := keep a (by simp [log])
      cases h : p a
      · have tail : ∀ a ∈ log p xs, v a = p a := fun x hx => keep x (by simp [log,h,hx])
        simp [log,first,h,ih tail]
      · simp [log,first,h]
  rw [short_trace v events 0,short_trace p events 0,path,(exact_reads p v xs 0).mpr keep]

theorem duplicate_tail :
    let k : Callback Bool Bool Unit := fun b => [(b,[]),(b,[])]
    (∀ xs, possible (short k xs) = possible (eager k xs)) ∧
    (short k [true,false]).length = 2 ∧ (eager k [true,false]).length = 4 := by
  refine ⟨(sets _).mpr (.inr ?_),rfl,rfl⟩
  intro x
  simp

theorem lost_effect :
    let k := logged (fun b : Bool => b) (fun b => [b])
    short k [true,false] = [(true,[true])] ∧
    eager k [true,false] = [(true,[true,false])] := by decide

theorem lost_answer :
    let k : Callback Bool Bool Unit := fun b => if b then [(b,[])] else []
    short k [true,false] = [(true,[])] ∧ eager k [true,false] = [] := by decide

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterWitness
