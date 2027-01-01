module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Data.List.Nodup

/-!
# Rebuilding a group of proofs after an edit

An entry includes the full checked declaration, with both its claim
and its evidence. Each checker can ask adaptive questions. An absent
declaration is a possible reply. Erase all selected entries before
attempting any proof. Other entries are parameters of the review.

There are two distinct requirements. A successful group has a finite
construction in which each proof can use earlier declarations. It
also has to check at the final view. If every successful check has
positive dependencies inside the group, any visiting order works.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Reproof

open Mettapedia.Machines.ReadOnlyQuery

variable {N D : Type}

abbrev Table (N D : Type) := N → Option D
abbrev Check (N D : Type) := N → Program N (Option D) (Option D)

def result (q : Check N D) (s : Table N D) (n : N) := (run s (q n)).answer

/-- The order on partial installations at a fixed outside theory. -/
structure Grows (xs : List N) (s t : Table N D) : Prop where
  keeps : ∀ n d, s n = some d → t n = some d
  fixed : ∀ n, n ∉ xs → t n = s n

variable {xs : List N} {s t u : Table N D}

theorem Grows.refl (xs : List N) (s : Table N D) : Grows xs s s :=
  ⟨fun _ _ h => h,fun _ _ => rfl⟩

theorem Grows.trans (h : Grows xs s t) (g : Grows xs t u) : Grows xs s u :=
  ⟨fun n d e => g.keeps n d (h.keeps n d e),
   fun n m => (g.fixed n m).trans (h.fixed n m)⟩

/-- A failed attempt may read an absence. A successful one may rely
on absence outside the selected group, where the base is fixed. -/
def Positive (q : Check N D) (xs : List N) : Prop :=
  ∀ s n d, n ∈ xs → result q s n = some d →
    ∀ r ∈ (run s (q n)).reads, r.1 ∈ xs → ∃ v, r.2 = some v

variable {q : Check N D}

theorem Positive.stable_reads (ok : Positive q xs) (growth : Grows xs s t)
    {n : N} {d : D} (here : n ∈ xs) (done : result q s n = some d) :
    run t (q n) = run s (q n) := by
  have respected : Agrees t (run s (q n)).reads := by
    intro r used
    have read := run_agrees s (q n) r used
    by_cases inside : r.1 ∈ xs
    · obtain ⟨v,hv⟩ := ok s n d here done r used inside
      rw [hv]
      exact growth.keeps _ _ (read.trans hv)
    · exact (growth.fixed _ inside).trans read
  exact run_eq_of_agrees s t _ respected

theorem Positive.stable (ok : Positive q xs) (growth : Grows xs s t)
    {n : N} {d : D} (here : n ∈ xs) (done : result q s n = some d) :
    result q t n = some d := by
  unfold result
  rw [ok.stable_reads growth here done]
  exact done

variable [DecidableEq N]

def erase (s : Table N D) (xs : List N) : Table N D :=
  fun n => if n ∈ xs then none else s n

def put (s : Table N D) (n : N) (d : D) : Table N D :=
  fun k => if k = n then some d else s k

theorem grows_put {n : N} (here : n ∈ xs) (fresh : s n = none) (d : D) :
    Grows xs s (put s n d) := by
  constructor
  · intro k v seen
    by_cases h : k = n
    · subst k; rw [fresh] at seen; contradiction
    · simp [put,h,seen]
  · intro k out
    have away : k ≠ n := fun h => out (h.symm ▸ here)
    simp [put,away]

/-- Construction evidence records the selected order. A circular
collection of self-supporting declarations need not have this type. -/
inductive Built (q : Check N D) (xs : List N) (base : Table N D) :
    Nat → Table N D → Type where
  | start : Built q xs base 0 (erase base xs)
  | add {m s} (past : Built q xs base m s) (n : N) (d : D)
        (here : n ∈ xs) (fresh : s n = none) (checked : result q s n = some d) :
        Built q xs base (m+1) (put s n d)

variable {base : Table N D} {m : Nat}

theorem Built.shape (p : Built q xs base m s) :
    ∃ names : List N, names.Nodup ∧ names.length = m ∧ names ⊆ xs ∧
        ∀ n ∈ names, ∃ d, s n = some d := by
  induction p with
  | start => exact ⟨[],by simp⟩
  | @add m prev p n d here fresh _ ih =>
    obtain ⟨ys,unique,size,inside,present⟩ := ih
    have missing : n ∉ ys := by
      intro h
      obtain ⟨v,seen⟩ := present n h
      rw [fresh] at seen
      contradiction
    refine ⟨n::ys,List.nodup_cons.mpr ⟨missing,unique⟩,by simp [size],
      List.cons_subset.mpr ⟨here,inside⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨d,by simp [put]⟩
    obtain ⟨v,seen⟩ := present a ha
    exact ⟨v,(grows_put here fresh d).keeps a v seen⟩

theorem Built.bound (p : Built q xs base m s) : m ≤ xs.length := by
  obtain ⟨ys,nd,size,sub,_⟩ := p.shape
  exact size ▸ nd.length_le_of_subset sub

def Coherent (q : Check N D) (xs : List N) (s : Table N D) :=
  ∀ n ∈ xs, ∀ d, s n = some d → result q s n = some d

def Complete (xs : List N) (s : Table N D) := ∀ n ∈ xs, ∃ d, s n = some d

theorem Built.coherent (p : Built q xs base m s) (ok : Positive q xs) :
    Coherent q xs s := by
  induction p with
  | start =>
    intro n here d seen
    simp [erase,here] at seen
  | @add m prev p n d here fresh checked ih =>
    intro a ha v found
    apply ok.stable (grows_put here fresh d) ha
    by_cases h : a = n
    · subst a
      have eq : d = v := by simpa [put] using found
      exact eq ▸ checked
    · exact ih a ha v (by simpa [put,h] using found)


/-- A pass visits each source once. Already installed entries are skipped.
Failed attempts leave the table available for the next source. -/
def attempt (q : Check N D) (s : Table N D) (n : N) : Table N D :=
  match s n with
  | some _ => s
  | none => match result q s n with
    | none => s
    | some d => put s n d

def Reached (q : Check N D) (xs : List N) (base t : Table N D) :=
  ∃ k, Nonempty (Built q xs base k t)

theorem Reached.attempted (p : Reached q xs base s) {n : N} (here : n ∈ xs) :
    Reached q xs base (attempt q s n) ∧ Grows xs s (attempt q s n) := by
  have stay := And.intro p (Grows.refl xs s)
  unfold attempt
  cases fresh : s n with
  | some => exact stay
  | none =>
    cases ok : result q s n with
    | none => exact stay
    | some d =>
      obtain ⟨k,⟨chain⟩⟩ := p
      exact ⟨⟨k+1,⟨chain.add n d here fresh ok⟩⟩,grows_put here fresh d⟩

theorem Reached.sweep (p : Reached q xs base s) {ys : List N} (scope : ys ⊆ xs) :
    Reached q xs base (ys.foldl (attempt q) s) ∧ Grows xs s (ys.foldl (attempt q) s) := by
  induction ys generalizing s with
  | nil => exact ⟨p,Grows.refl _ _⟩
  | cons a ys ih =>
    obtain ⟨here,sub⟩ := List.cons_subset.mp scope
    obtain ⟨next,grow⟩ := p.attempted here
    obtain ⟨endp,later⟩ := ih next sub
    exact ⟨endp,grow.trans later⟩

theorem Reached.hit (p : Reached q xs base s) (ok : Positive q xs)
    {ys : List N} (scope : ys ⊆ xs)
    {n : N} {d : D} (here : n ∈ ys) (ready : result q s n = some d) :
    ys.foldl (attempt q) s n = some d := by
  induction ys generalizing s with
  | nil => contradiction
  | cons a ys ih =>
    obtain ⟨first,sub⟩ := List.cons_subset.mp scope
    obtain ⟨next,grow⟩ := p.attempted first
    rcases List.mem_cons.mp here with rfl | later
    · apply (next.sweep sub).2.keeps
      unfold attempt
      cases present : s n with
      | none => simp [ready,put]
      | some v =>
        obtain ⟨_,⟨chain⟩⟩ := p
        have h := chain.coherent ok n first v present
        exact present.trans (h.symm.trans ready)
    · exact ih next sub later (ok.stable grow (sub later) ready)

def rounds (q : Check N D) (xs : List N) (base : Table N D) : Nat → Table N D
  | 0 => erase base xs
  | k+1 => xs.foldl (attempt q) (rounds q xs base k)

theorem reached (q : Check N D) (xs : List N) (base : Table N D) (n : Nat) :
    Reached q xs base (rounds q xs base n) := by
  induction n with
  | zero => exact ⟨0,⟨.start⟩⟩
  | succ k ih => exact (ih.sweep (List.Subset.refl xs)).1

theorem later (q : Check N D) (xs : List N) (base : Table N D) {j k : Nat} (le : j ≤ k) :
    Grows xs (rounds q xs base j) (rounds q xs base k) := by
  induction le with
  | refl => exact .refl _ _
  | @step k _ ih =>
    exact ih.trans ((reached q xs base k).sweep (List.Subset.refl xs)).2

/-- On positive dependencies, the k-th pass has made at least the
progress of any successful k individual additions. -/
theorem Built.covered (p : Built q xs base m s) (ok : Positive q xs) :
    Grows xs s (rounds q xs base m) := by
  induction p with
  | start => exact .refl _ _
  | @add k prev p n d here fresh checked ih =>
    have reachedNow := reached q xs base k
    have progress := (reachedNow.sweep (List.Subset.refl xs)).2
    have keep := ih.trans progress
    constructor
    · intro a v e
      by_cases h : a = n
      · subst a
        have eq : d = v := by simpa [put] using e
        subst v
        exact reachedNow.hit ok (List.Subset.refl xs) here (ok.stable ih here checked)
      · exact keep.keeps a v (by simpa [put,h] using e)
    · intro a out
      exact (keep.fixed a out).trans ((grows_put here fresh d).fixed a out).symm

/-- For an arbitrary elaborator the final recheck is mandatory. A
positive one succeeds exactly when some complete construction exists.
The algorithm needs at most one round per requested name. -/
theorem complete_iff (ok : Positive q xs) (base : Table N D) :
    let final := rounds q xs base xs.length
    Complete xs final ∧ Coherent q xs final ↔
      ∃ s, Reached q xs base s ∧ Complete xs s := by
  dsimp only
  constructor
  · intro done
    exact ⟨_,reached q xs base _,done.1⟩
  · rintro ⟨s,⟨k,⟨p⟩⟩,full⟩
    obtain ⟨_,⟨built⟩⟩ := reached q xs base xs.length
    refine ⟨?_,built.coherent ok⟩
    intro n here
    obtain ⟨d,h⟩ := full n here
    exact ⟨d,((p.covered ok).trans (later q xs base p.bound)).keeps n d h⟩


/-- The declarations constructed so far agree with every coherent
complete extension, under the same outside parameters. -/
theorem Built.least (p : Built q xs base m s) (ok : Positive q xs)
    (initial : Grows xs (erase base xs) t) (all : Complete xs t)
    (sound : Coherent q xs t) : Grows xs s t := by
  induction p with
  | start => exact initial
  | @add k prev p n d here fresh checked ih =>
    obtain ⟨v,hv⟩ := all n here
    have same := sound n here v hv
    have eq := Option.some.inj (same.symm.trans (ok.stable ih here checked))
    constructor
    · intro a w found
      by_cases h : a = n
      · subst a
        simpa [put,hv,eq] using found
      · exact ih.keeps a w (by simpa [put,h] using found)
    · intro a out
      exact (ih.fixed a out).trans ((grows_put here fresh d).fixed a out).symm

theorem Built.grows (p : Built q xs base m s) : Grows xs (erase base xs) s := by
  induction p with
  | start => exact .refl _ _
  | add _ _ d here fresh _ ih => exact ih.trans (grows_put here fresh d)

theorem Built.unique (p : Built q xs base m s) (ok : Positive q xs)
    (all : Complete xs s) (init : Grows xs (erase base xs) t)
    (full : Complete xs t) (check : Coherent q xs t) : s = t := by
  have keep := p.least ok init full check
  funext n
  by_cases h : n ∈ xs
  · obtain ⟨d,v⟩ := all n h
    exact v.trans (keep.keeps n d v).symm
  · exact (keep.fixed n h).symm

/-- Retry a saved group against a different outside theory. Internal
references resolve to the group's own entries. Every outside read,
including an absence, has to survive if its trace is observable. -/
def overlay (xs : List N) (saved fresh : Table N D) : Table N D :=
  fun n => if n ∈ xs then saved n else fresh n

def Supports (q : Check N D) (xs : List N) (saved fresh : Table N D) :=
  ∀ n ∈ xs, ∀ r ∈ (run saved (q n)).reads, r.1 ∉ xs → fresh r.1 = r.2

theorem support_iff (q : Check N D) (xs : List N) (saved fresh : Table N D) :
    Supports q xs saved fresh ↔
      ∀ n ∈ xs, run (overlay xs saved fresh) (q n) = run saved (q n) := by
  constructor
  · intro ok n here
    apply run_eq_of_agrees
    intro r mem
    unfold overlay
    split
    · exact run_agrees saved (q n) r mem
    · exact ok n here r mem (by assumption)
  · intro same n here r mem out
    rw [← same n here] at mem
    have h := run_agrees (overlay xs saved fresh) (q n) r mem
    simpa [overlay,out] using h

/-- Positive dependency proofs can be rebuilt in the original order
under the supported edit. Changes unseen at a final proof must also
be unseen at its construction, since a positive construction cannot
read a later declaration's absence. -/
theorem Built.transport (p : Built q xs base m s) (ok : Positive q xs)
    (final : Grows xs s u) (edit : Supports q xs u t) :
    Nonempty (Built q xs t m (overlay xs s t)) := by
  induction p with
  | start =>
    have eq : overlay xs (erase base xs) t = erase t xs := by
      funext a
      by_cases h : a ∈ xs <;> simp [overlay,erase,h]
    rw [eq]
    exact ⟨.start⟩
  | @add j prev p n d here fresh checked ih =>
    have grow := grows_put here fresh d
    have advance := grow.trans final
    obtain ⟨earlier⟩ := ih advance
    have same := ok.stable_reads advance here checked
    have accepted : result q (overlay xs prev t) n = some d := by
      have valid : Agrees (overlay xs prev t) (run prev (q n)).reads := by
        intro r mem
        unfold overlay
        split
        · exact run_agrees prev (q n) r mem
        · exact edit n here r (by rwa [same]) (by assumption)
      unfold result
      rw [run_eq_of_agrees prev _ _ valid]
      exact checked
    have h : overlay xs (put prev n d) t = put (overlay xs prev t) n d := by
      funext a
      by_cases e : a = n
      · subst a; simp [overlay,put,here]
      · simp [overlay,put,e]
    rw [h]
    exact ⟨earlier.add n d here (by simp [overlay,here,fresh]) accepted⟩


theorem ordered_same (ok : Positive q xs) (p : Built q xs base m s) (done : Complete xs s)
    {ys : List N} (same : ys.Perm xs) {k : Nat} (other : Built q ys base k t)
    (full : Complete ys t) : s = t := by
  have membership : ∀ a, a ∈ ys ↔ a ∈ xs := fun _ => same.mem_iff
  have leads : Grows xs (erase base xs) t := by
    have eq : erase base ys = erase base xs := by
      funext a
      simp only [erase,membership]
    have prior := other.grows
    rw [eq] at prior
    exact ⟨prior.keeps,fun n out => prior.fixed n (mt (membership n).mp out)⟩
  have positive : Positive q ys := by
    simpa only [Positive,membership] using ok
  apply p.unique ok done leads
  · simpa only [Complete,membership] using full
  · simpa only [Coherent,membership] using other.coherent positive

theorem Built.permute (p : Built q xs base m s) {ys : List N} (same : ys.Perm xs) :
    Nonempty (Built q ys base m s) := by
  induction p with
  | start =>
    have eq : erase base xs = erase base ys := by
      funext a
      simp only [erase,same.mem_iff]
    rw [eq]
    exact ⟨.start⟩
  | add _ n d here fresh checked ih =>
    obtain ⟨before⟩ := ih
    exact ⟨before.add n d (same.mem_iff.mpr here) fresh checked⟩

/-- An authored group may be presented in any permutation. A single
complete construction determines the entire resulting table. -/
theorem any_order (ok : Positive q xs) (p : Built q xs base m s) (done : Complete xs s)
    {ys : List N} (same : ys.Perm xs) : rounds q ys base ys.length = s := by
  have positive : Positive q ys := by simpa only [Positive,same.mem_iff] using ok
  have filled : Complete ys s := by simpa only [Complete,same.mem_iff] using done
  have result := (complete_iff positive base).mpr ⟨s,⟨m,p.permute same⟩,filled⟩
  obtain ⟨_,⟨built⟩⟩ := reached q ys base ys.length
  exact (ordered_same ok p done same built result.1).symm

/-- Reusing the whole group with its per-declaration observations has
an exact test against the edited outside theory. The right-hand side
runs the ordinary checking rounds again, with all selected names gone.
The left-hand side consults only the saved external reads. -/
theorem reuse_iff (ok : Positive q xs) (p : Built q xs base m s)
    (done : Complete xs s) (fresh : Table N D) :
    Supports q xs s fresh ↔
      let renewed := rounds q xs fresh xs.length
      Complete xs renewed ∧ Coherent q xs renewed ∧
        ∀ n ∈ xs, run renewed (q n) = run s (q n) := by
  dsimp only
  constructor
  · intro retained
    obtain ⟨copy⟩ := p.transport ok (Grows.refl xs s) retained
    have finished : Complete xs (overlay xs s fresh) := by
      intro n here
      simpa only [overlay,ite_eq_left here] using done n here
    rw [any_order ok copy finished (List.Perm.refl xs)]
    exact ⟨finished,copy.coherent ok,(support_iff q xs s fresh).mp retained⟩
  · rintro ⟨_,_,same⟩ n here r mem outside
    obtain ⟨_,⟨chain⟩⟩ := reached q xs fresh xs.length
    rw [← same n here] at mem
    have read := run_agrees _ _ r mem
    rw [chain.grows.fixed _ outside] at read
    simpa [erase,outside] using read

/-- An empty round is a genuine obstruction for a positive checker.
It cannot reveal a new declaration by retrying the same table. -/
theorem stalled (ok : Positive q xs) (base : Table N D) (k : Nat)
    (fixed : rounds q xs base (k+1) = rounds q xs base k)
    (left : ¬Complete xs (rounds q xs base k)) :
    ¬∃ t, Reached q xs base t ∧ Complete xs t := by
  intro succeeds
  have full := ((complete_iff ok base).mpr succeeds).1
  rcases le_total xs.length k with early | late
  · apply left
    intro n here
    obtain ⟨d,h⟩ := full n here
    exact ⟨d,(later q xs base early).keeps n d h⟩
  · have loop : ∀ i, k ≤ i → rounds q xs base i = rounds q xs base k := by
      intro i h
      induction h with
      | refl => rfl
      | step _ ih => rw [rounds,ih]; exact fixed
    exact left (loop _ late ▸ full)

section Users

omit [DecidableEq N]

variable (mentions : N → N → Prop) [DecidableRel mentions]

/-- Every checked reference in the group points to an earlier
declaration. External references may point to a fixed import. -/
inductive Earlier (all : List N) : List N → List N → Prop where
  | nil (past) : Earlier all past []
  | cons {past name rest} (prior : ∀ x, mentions name x → x ∈ all → x ∈ past)
      (later : Earlier all (name :: past) rest) : Earlier all past (name :: rest)

inductive Affected (all roots : List N) : N → Prop where
  | root {n} : n ∈ roots → Affected all roots n
  | user {n x} : n ∈ all → mentions n x → Affected all roots x → Affected all roots n

def follow : List N → List N → List N
  | [], seen => seen
  | n :: ns, seen =>
      follow ns (if seen.any (fun x => decide (mentions n x)) then n :: seen else seen)

theorem forward (all roots past todo seen : List N)
    (ord : Earlier mentions all past todo)
    (here : ∀ n, n ∈ all ↔ n ∈ past ∨ n ∈ todo)
    (sound : ∀ n ∈ seen, Affected mentions all roots n)
    (covers : ∀ n, n ∈ roots ∨ (n ∈ past ∧ Affected mentions all roots n) → n ∈ seen) :
    ∀ n, n ∈ follow mentions todo seen ↔ Affected mentions all roots n := by
  induction ord generalizing seen with
  | nil past =>
    intro n
    refine ⟨sound n,fun a => covers n ?_⟩
    cases a with
    | root h => exact Or.inl h
    | user m edge prev =>
      exact Or.inr ⟨by simpa using (here n).mp m, .user m edge prev⟩
  | @cons past name rest prior later ih =>
    let next := if seen.any (fun x => decide (mentions name x)) then name :: seen else seen
    have keeps {n : N} (h : n ∈ seen) : n ∈ next := by
      unfold next
      split <;> simp [h]
    have inside : name ∈ all := (here name).mpr (.inr List.mem_cons_self)
    apply ih (seen := next)
    · intro n
      simp only [here,List.mem_cons]
      tauto
    · intro n h
      unfold next at h
      split at h
      · rename_i hit
        obtain ⟨x,mem,edge⟩ := List.any_eq_true.mp hit
        rcases List.mem_cons.mp h with rfl | m
        · exact .user inside (of_decide_eq_true edge) (sound x mem)
        · exact sound _ m
      · exact sound _ h
    · intro n h
      rcases h with root | ⟨vis,aff⟩
      · exact keeps (covers n (.inl root))
      rcases List.mem_cons.mp vis with rfl | old
      · cases aff with
        | root h => exact keeps (covers _ (.inl h))
        | @user _ x _ edge pred =>
          have found : x ∈ seen := by
            cases pred with
            | root h => exact covers _ (.inl h)
            | user m e a => exact covers _ (.inr ⟨prior x edge m,.user m e a⟩)
          have any : seen.any (fun z => decide (mentions n z)) = true :=
            List.any_eq_true.mpr ⟨x,found,decide_eq_true edge⟩
          simp [next,any]
      · exact keeps (covers _ (.inr ⟨old,aff⟩))

theorem users_iff (all roots : List N) (ordered : Earlier mentions all [] all) (n : N) :
    n ∈ follow mentions all roots ↔ Affected mentions all roots n :=
  forward mentions all roots [] all roots ordered (by simp)
    (fun _ m => .root m) (by simp) n

end Users

namespace Examples

def vacant : Table Bool Nat := fun _ => none

/-- Each of two declarations uses the other. The old pair checks
together, yet neither can be built first from the cleared table. -/
def circle : Check Bool Nat := fun n => .read (!n) Program.pure

theorem no_first :
    Coherent circle [false,true] (fun _ => some 1) ∧
    ∀ k, rounds circle [false,true] (fun _ => some 1) k = vacant := by
  constructor
  · intro n _ d h
    exact h
  · intro k
    induction k with
    | zero => funext n; cases n <;> rfl
    | succ k ih => rw [rounds,ih]; rfl

/-- A new name changes the interpretation of an earlier success.
This is why a private construction still needs a joint check. -/
def fallback : Check Bool Nat
  | true => .pure (some 1)
  | false => .read true fun v => .pure (some (v.getD 0))

theorem drift :
    let a := rounds fallback [false,true] vacant 1
    let b := rounds fallback [true,false] vacant 1
    Complete [false,true] a ∧ ¬ Coherent fallback [false,true] a ∧
    Coherent fallback [true,false] b ∧ a false ≠ b false := by
  refine ⟨?_,?_,?_,by decide⟩
  · intro n _
    cases n
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · intro h
    have nope := h false (by simp) 0 rfl
    contradiction
  · intro n _ d h
    cases n <;> exact h

end Examples

#print axioms complete_iff
#print axioms any_order
#print axioms support_iff
#print axioms Built.transport
#print axioms users_iff
#print axioms reuse_iff
#print axioms stalled
#print axioms Examples.no_first
#print axioms Examples.drift

end Mettapedia.Languages.MeTTa.Relay.Reproof
