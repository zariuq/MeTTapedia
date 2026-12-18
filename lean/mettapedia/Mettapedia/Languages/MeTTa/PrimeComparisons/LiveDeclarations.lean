module

public import Mettapedia.GSLT.Dynamics.ServiceFrontier
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StoredBinders

/-!
# Can a resumed investigation be explained by one declaration store?

Requests either quote the whole store or count the declarations matching
an open term modulo bound-variable renaming. For unrestricted finite bags,
pairwise realizability of the recorded replies is necessary and sufficient
for one store to explain an entire completed observation. Different requests
may constrain the same multiplicity. Per-request consistency is too weak.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveDeclarations

open scoped Classical
open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.OSLF.Binding.Nominal
open Mettapedia.GSLT.Dynamics.ServiceResumption
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers (BranchTrace)
open Atlas.StoredBinders

variable {S : Signature} [DecidableEq S.Srt] {s : S.Srt}

inductive Ask (S : Signature) (s : S.Srt) where
  | inspect
  | count (term : Raw S s)

def Reply (mode : Quotation) : Ask S s → Type
  | .inspect => Quoted S s mode
  | .count _ => ℕ

noncomputable def respond (mode : Quotation) (store : Store S s) : ∀ a : Ask S s, Reply mode a
  | .inspect => quote mode store
  | .count x => uses store x

variable {mode : Quotation}
abbrev Entry (S : Signature) [DecidableEq S.Srt] (s : S.Srt) (mode : Quotation) :=
  Sigma (Reply (S := S) (s := s) mode)

def Fits (store : Store S s) (r : Entry S s mode) := respond mode store r.1 = r.2

def Compatible (history : List (Entry S s mode)) : Prop :=
  ∀ r ∈ history, ∀ t ∈ history, ∃ store, Fits store r ∧ Fits store t

theorem quote_determines {a b : Store S s} (mode : Quotation)
    (eq : quote mode a = quote mode b) : respond mode a = respond mode b := by
  funext q
  cases q with
  | inspect => exact eq
  | count t =>
    change uses a t = uses b t
    rw [uses_eq_count, uses_eq_count]
    have same : classes a = classes b := by
      cases mode with
      | literal => exact congrArg classes eq
      | nominal => exact eq
    rw [same]

/-- Replace one class, leaving every other multiplicity alone. This is
a construction of a possible model, not an edit to a live store. -/
noncomputable def setCount (store : Store S s) (x : Raw S s) (n : ℕ) : Store S s :=
  (store.filter ((· ≠ Alpha.mk x) ∘ Alpha.mk)) + Multiset.replicate n x

theorem uses_setCount (store : Store S s) (x y : Raw S s) (n : ℕ) :
    uses (setCount store x n) y =
      if Alpha.mk y = Alpha.mk x then n else uses store y := by
  rw [uses_eq_count, uses_eq_count, setCount, classes, Multiset.map_add, Multiset.map_replicate,
    ← Multiset.filter_map, Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases same : Alpha.mk y = Alpha.mk x
  · simp [same]
  · simp [same, Ne.symm same, classes]

/-- A whole-store quote, when present, fixes all the answers. Without
one the different classes can be filled independently. -/
theorem one_store_iff (history : List (Entry S s mode)) :
    (∃ store, ∀ e ∈ history, Fits store e) ↔ Compatible history := by
  constructor
  · rintro ⟨store,all⟩ x hx y hy
    exact ⟨store, all x hx, all y hy⟩
  · intro pairs
    by_cases has : ∃ v, (⟨.inspect,v⟩ : Entry S s mode) ∈ history
    · obtain ⟨v,hv⟩ := has
      obtain ⟨a,ha,_⟩ := pairs _ hv _ hv
      refine ⟨a, fun e he => ?_⟩
      obtain ⟨b,hb,ok⟩ := pairs _ hv _ he
      have eq := quote_determines (a := a) (b := b) mode (ha.trans hb.symm)
      unfold Fits
      rw [eq]
      exact ok
    · induction history with
      | nil => exact ⟨0,fun _ h => by cases h⟩
      | cons head rest ih =>
        obtain ⟨q,v⟩ := head
        cases q with
        | inspect => exact (has ⟨v,List.mem_cons_self⟩).elim
        | count x =>
          change ℕ at v
          obtain ⟨a,all⟩ := ih
            (fun r hr t ht => pairs _ (List.mem_cons_of_mem _ hr) _ (List.mem_cons_of_mem _ ht))
            (fun ⟨w,hw⟩ => has ⟨w,List.mem_cons_of_mem _ hw⟩)
          refine ⟨setCount a x v, ?_⟩
          rintro ⟨q,w⟩ hw
          cases q with
          | inspect => exact (has ⟨w,hw⟩).elim
          | count y =>
            change ℕ at w
            obtain ⟨b,bx,by'⟩ := pairs _ List.mem_cons_self _ hw
            change uses (setCount a x v) y = w
            rw [uses_setCount]
            split
            · rename_i eq
              have same : uses b y = uses b x := by rw [uses_eq_count, uses_eq_count, eq]
              exact (same.trans bx).symm.trans by'
            · rename_i ne
              rcases List.mem_cons.mp hw with h | h
              · cases h; exact (ne rfl).elim
              · exact all _ h

/-- Quoting constrains every class. A count constrains exactly its class. -/
def Observed (history : List (Entry S s mode)) (c : Alpha S s) : Prop :=
  (∃ v, (⟨.inspect,v⟩ : Entry S s mode) ∈ history) ∨
    ∃ x v, (⟨.count x,v⟩ : Entry S s mode) ∈ history ∧ Alpha.mk x = c

noncomputable def restrict (history : List (Entry S s mode)) (a : Store S s) : Store S s :=
  a.filter (Observed history ∘ Alpha.mk)

theorem restrict_fits {history : List (Entry S s mode)} {a : Store S s}
    (given : ∀ e ∈ history, Fits a e) :
    ∀ e ∈ history, Fits (restrict history a) e := by
  rintro ⟨q,v⟩ h
  have original := given _ h
  cases q with
  | inspect =>
    have all : restrict history a = a := by
      exact Multiset.filter_eq_self.mpr fun _ _ => Or.inl ⟨_,h⟩
    rwa [all]
  | count x =>
    change uses (restrict history a) x = v
    change uses a x = v at original
    have relevant : Observed history (Alpha.mk x) := Or.inr ⟨x,_,h,rfl⟩
    rw [uses_eq_count, restrict, classes, ← Multiset.filter_map,
      Multiset.count_filter_of_pos relevant]
    exact (uses_eq_count a x).symm.trans original

/-- Least in the order of *class multiplicities*, not raw names or
physical bytes. In particular every explaining store gives the same
minimum size. -/
theorem restrict_least {history : List (Entry S s mode)} {a b : Store S s}
    (given : ∀ e ∈ history, Fits a e) (other : ∀ e ∈ history, Fits b e) :
    classes (restrict history a) ≤ classes b := by
  apply Multiset.le_iff_count.mpr
  intro c
  rw [restrict, classes, ← Multiset.filter_map, Multiset.count_filter]
  split
  · rename_i h
    rcases h with ⟨v,hv⟩ | ⟨x,v,hv,rfl⟩
    · have eq : quote mode a = quote mode b := (given _ hv).trans (other _ hv).symm
      have same : classes a = classes b := by
        cases mode with
        | literal => exact congrArg classes eq
        | nominal => exact eq
      exact le_of_eq (congrArg (Multiset.count c) same)
    · have eq : uses a x = uses b x := (given _ hv).trans (other _ hv).symm
      rw [uses_eq_count, uses_eq_count] at eq
      exact le_of_eq eq
  · exact Nat.zero_le _

theorem bounded_iff {history : List (Entry S s mode)} {a : Store S s}
    (given : ∀ e ∈ history, Fits a e) (n : ℕ) :
    (∃ b, b.card ≤ n ∧ ∀ e ∈ history, Fits b e) ↔ (restrict history a).card ≤ n := by
  constructor
  · rintro ⟨b,le,h⟩
    have size := Multiset.card_le_card (restrict_least given h)
    simp only [classes, Multiset.card_map] at size
    exact size.trans le
  · exact fun le => ⟨_,le,restrict_fits given⟩

/-- The order and duplicates in the *result* are exact. Only the test
for a common explaining store factors through the pairs of receipts. -/
theorem explained_by_store_iff {State Value Event : Type*}
    (live : ∀ a : Ask S s, Reply mode a) (state : State) (branch : BranchTrace)
    {p : Resumption (Ask S s) (Reply mode) State Value Event}
    {xs : List (Frontier.Pending (Ask S s) (Reply mode) State Value Event)}
    (path : Frontier.Reached state branch p xs) :
    (∃ store, Frontier.finish live xs = runWorldsAt (respond mode store) p state branch) ↔
      Compatible ((Frontier.finish live xs).flatMap Result.replies) := by
  rw [← one_store_iff]
  apply exists_congr
  intro store
  rw [Frontier.explains_iff live (respond mode store) _ _ path]
  constructor
  · intro agree e he
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp he
    exact agree x hx e mem
  · intro all x hx e he
    exact all e (List.mem_flatMap.mpr ⟨x,hx,he⟩)

/-- Ask how many declarations match x, pause, then inspect the store.
Neither request by itself reveals a change. -/
def audit (mode : Quotation) (x : Raw S s) :
    Resumption (Ask S s) (Reply mode) Bool (ℕ × Quoted S s mode) ℕ :=
  .request (.count x) fun n => .request .inspect fun contents =>
    .pure (n, contents)

noncomputable def cross (mode : Quotation) (x : Raw S s) (a b : Store S s) :=
  Frontier.finish (respond mode b)
    (Frontier.checkpoint (respond mode a) false [] (audit mode x) 1)

/-- The history can always be fabricated by *some* fixed answering
function: the two requests have different names. -/
theorem unrestricted (mode : Quotation) (x : Raw S s) (a b : Store S s) :
    ∃ answer, cross mode x a b = runWorldsAt answer (audit mode x) false [] := by
  refine ⟨fun q => match q with
    | .inspect => quote mode b
    | .count y => uses a y, ?_⟩
  rfl

theorem single_store (mode : Quotation) (x : Raw S s) (a b : Store S s) :
    (∃ store, cross mode x a b = runWorldsAt (respond mode store) (audit mode x) false []) ↔
      uses a x = uses b x := by
  constructor
  · rintro ⟨store,eq⟩
    have h := congrArg (List.map (fun r => r.world.answer)) eq
    change [(uses a x, quote mode b)] = [(uses store x, quote mode store)] at h
    obtain ⟨count,quoted⟩ := Prod.mk.inj (List.cons.inj h).1
    have same := congrFun (quote_determines mode quoted) (.count x)
    exact count.trans same.symm
  · intro same
    refine ⟨b,?_⟩
    exact (Frontier.finish_iff (respond mode a) (respond mode b) false [] (audit mode x) 1).mpr
      (by
        intro r hr e he
        simp only [Frontier.checkpoint, audit, Frontier.slice, runWorldsAt_request,
          runWorldsAt_pure, List.map_cons, List.map_nil, List.mem_singleton] at hr
        subst r
        obtain rfl := List.mem_singleton.mp he
        exact same.symm)

open Mettapedia.OSLF.Binding.Nominal.Controls

/-- An attempted deletion can leave the answer intact for one spelling
and destroy the possibility of a single-store explanation for the other. -/
theorem literal_cut (q : Quotation) :
    let a : Store lamSig star := {ident 0}
    let b : Store lamSig star := {ident 1}
    let revise := Atlas.StoredBinders.apply (S := lamSig) (s := star) .literal (.remove (ident 1))
    (∃ store, cross q (ident 0) a (revise a) =
      runWorldsAt (respond q store) (audit q (ident 0)) false []) ∧
    (∃ f, cross q (ident 0) b (revise b) = runWorldsAt f (audit q (ident 0)) false []) ∧
    ¬ ∃ store, cross q (ident 0) b (revise b) =
      runWorldsAt (respond q store) (audit q (ident 0)) false [] := by
  intro a b revise
  obtain ⟨eq,h0,h1⟩ := literal_revision_between_uses
  have one : uses a (ident 0) = 1 := (one_premise (ident 0) (ident 0)).mp rfl
  refine ⟨(single_store ..).mpr (one.trans h0.symm), unrestricted .., ?_⟩
  rw [single_store]
  exact fun same => Nat.one_ne_zero ((one.symm.trans eq).trans (same.trans h1))

namespace Capacity

open Mettapedia.OSLF.Binding.Nominal.Controls

def key (i : ℕ) := Alpha.mk (var i)

theorem key_injective : Function.Injective key := by
  intro i j h
  have eq : AlphaEq (var i) (var j) := Alpha.mk_eq_mk.mp h
  cases eq
  rfl

def report (i : ℕ) : Entry lamSig star .nominal := ⟨.count (var i),(1 : ℕ)⟩

def FitsIn (limit : ℕ) (queries : List ℕ) : Prop :=
  ∃ store, store.card ≤ limit ∧ ∀ i ∈ queries, Fits store (report i)

/-- A positive answer about each of n different free variables needs
exactly n slots, even though each individual answer is just one. -/
theorem capacity_iff (n : ℕ) (indices : List ℕ) (distinct : indices.Nodup) :
    FitsIn n indices ↔ indices.length ≤ n := by
  have nd : (indices.map key).Nodup := distinct.map key_injective
  let demanded : Multiset (Alpha lamSig star) := ↑(indices.map key)
  have size : demanded.card = indices.length := by simp [demanded]
  constructor
  · rintro ⟨store, bound, all⟩
    have le : demanded ≤ classes store := by
      apply Multiset.le_iff_count.mpr
      intro c
      by_cases h : c ∈ demanded
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp h)
        have eq : (classes store).count (key i) = 1 :=
          (uses_eq_count store (var i)).symm.trans (all i hi)
        rw [eq]
        exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr nd) _
      · rw [Multiset.count_eq_zero_of_notMem h]
        exact Nat.zero_le _
    have count := Multiset.card_le_card le
    rw [size, classes, Multiset.card_map] at count
    exact count.trans bound
  · intro bound
    let store : Store lamSig star := ↑(indices.map var)
    have cls : classes store = demanded := by
      simp [classes, store, demanded, List.map_map, Function.comp_def]
      exact List.Perm.refl _
    refine ⟨store,by simpa [store] using bound,fun i hi => ?_⟩
    change uses store (var i) = 1
    rw [uses_eq_count, cls, Multiset.coe_count]
    exact List.count_eq_one_of_mem nd (List.mem_map.mpr ⟨i,hi,rfl⟩)

/-- No fixed arity of local consistency tests works across capacity
bounds. At capacity n every sample of at most n distinct positive
reports fits while the complete n+1-report history does not. -/
theorem obstruction (n : ℕ) :
    (∀ sub : List ℕ, sub.Nodup → sub.length ≤ n → FitsIn n sub) ∧
      ¬ FitsIn n (List.range (n+1)) := by
  refine ⟨fun sub nd le => (capacity_iff _ _ nd).mpr le, ?_⟩
  rw [capacity_iff _ _ List.nodup_range, List.length_range]
  exact Nat.not_succ_le_self n

end Capacity

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveDeclarations
