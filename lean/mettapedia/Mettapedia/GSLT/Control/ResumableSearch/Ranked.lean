module

public import Mettapedia.GSLT.Control.ResumableSearch.Stages
public import Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrenceMenus
public import Mettapedia.GSLT.Compilation.Correctness.IndExecution
public import Mettapedia.GSLT.Compilation.Correctness.ListedExecution

/-!
# Retrying a finite proof rank with increasing work

At turn n the path and judgment readers try rank n and, if necessary,
retry one earlier rank. The earlier rank is one plus the exponent of
two in n. Every positive rank thus receives arbitrarily much work.
The availability of a witness at a fixed rank need only stabilize
eventually. The larger ranks may return very different prefixes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch.Ranked

/-- Turns and ranks start at one. -/
def retry (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else if n % 2 = 1 then 1 else 1 + retry (n / 2)
termination_by n
decreasing_by omega

theorem odd (n : ℕ) : retry (2*n+1) = 1 := by
  rw [retry]
  split <;> simp [show (2*n+1)%2 = 1 by omega]

theorem twice {n : ℕ} (h : 0 < n) : retry (2*n) = 1 + retry n := by
  rw [retry,ite_eq_right (by omega),ite_eq_right (by omega),Nat.mul_div_cancel_left _ (by decide)]

theorem visits (r : ℕ) (h : 0 < r) (after : ℕ) :
    ∃ n ≥ after, 0 < n ∧ retry n = r := by
  induction r with
  | zero => contradiction
  | succ r ih =>
    by_cases hz : r = 0
    · exact ⟨2*after+1,by omega,by omega,by rw [odd,hz]⟩
    obtain ⟨n,large,pos,hit⟩ := ih (by omega)
    exact ⟨2*n,by omega,by omega,by rw [twice pos,hit,Nat.add_comm]⟩

theorem enough (unit : ℕ) (pos : 0 < unit) {r : ℕ} (hr : 0 < r) (start work : ℕ) :
    ∃ i ≥ start, work ≤ unit * (i+1) ∧ retry (i+1) = r := by
  obtain ⟨n,large,_,hit⟩ := visits r hr (max (start+1) work)
  cases n with
  | zero => omega
  | succ i =>
    have h := Nat.mul_le_mul_right (i+1) (show 1 ≤ unit from pos)
    rw [one_mul] at h
    exact ⟨i,by omega,by omega,hit⟩

#print axioms enough

universe v

variable {W : Type v} (read : ℕ → ℕ → List W) (closed : ℕ → ℕ → Bool)
  (check : ℕ → W → Bool) (unit : ℕ)

/-- Certificate search and rechecking can cost different amounts.
The two inputs of a reader are the positive rank and the work per
step. A path reader can pool that work over all its steps. -/
def batch (i : ℕ) :=
  let n := i+1
  let work := unit * n
  let earlier := retry n
  let other := if closed n work || n == earlier then [] else read earlier work
  (read n work ++ other).filter (check work)

/-- All valid witnesses of a closed listing must actually be on its
list. No monotonicity of the lists in either argument is required. -/
structure Covers (Valid : W → Prop) : Prop where
  published : ∀ r work x, x ∈ read r work → check work x → Valid x
  replay : ∀ x, Valid x → ∃ k, ∀ work ≥ k, check work x
  offered : ∀ x, Valid x → ∃ r > 0, ∃ k, ∀ work ≥ k, x ∈ read r work
  complete : ∀ r work, closed r work → ∀ x, Valid x → x ∈ read r work

variable {read closed check unit} {Valid : W → Prop}

theorem Covers.hit (p : Covers read closed check Valid) {i : ℕ} {x : W}
    (seen : x ∈ batch read closed check unit i) : Valid x := by
  obtain ⟨appears,ok⟩ := List.mem_filter.mp seen
  rcases List.mem_append.mp appears with first|second
  · exact p.published _ _ _ first ok
  · split at second
    · contradiction
    · exact p.published _ _ _ second ok

theorem Covers.reappears (p : Covers read closed check Valid) (pos : 0 < unit)
    {x : W} (valid : Valid x) (start : ℕ) :
    ∃ i ≥ start, x ∈ batch read closed check unit i := by
  obtain ⟨r,hr,l,listing⟩ := p.offered x valid
  obtain ⟨k,ready⟩ := p.replay x valid
  obtain ⟨i,large,ok,h⟩ := enough unit pos hr start (max l k)
  have old := listing _ ((le_max_left ..).trans ok)
  refine ⟨i,large,List.mem_filter.mpr ⟨?_,ready _ ((le_max_right ..).trans ok)⟩⟩
  rw [h]
  split
  · rename_i stop
    rcases Bool.or_eq_true_iff.mp stop with settled|same
    · exact List.mem_append_left _ (p.complete _ _ settled _ valid)
    · have eq := beq_iff_eq.mp same
      rw [← eq] at old
      exact List.mem_append_left _ old
  · exact List.mem_append_right _ old

theorem Covers.published_iff [DecidableEq W] (p : Covers read closed check Valid)
    (pos : 0 < unit) (c : Cursor (batch read closed check unit)) (x : W) :
    (∃ k, x ∈ (c.resume k).published) ↔ Valid x := by
  constructor
  · rintro ⟨k,h⟩
    exact (c.resume k).sound (fun _ _ => p.hit) h
  · exact c.eventually (fun _ valid => by
      obtain ⟨i,_,h⟩ := p.reappears pos valid 0
      exact ⟨i,h⟩)

#print axioms Covers.reappears
#print axioms Covers.published_iff

/-! Trying only the newest rank can keep a single persistent answer
out of sight forever. Here its cost at rank r is r + 1. -/
namespace Delayed

def answers (r work : ℕ) := if r < work then [7] else ([] : List ℕ)

theorem stays (r n m : ℕ) (h : n ≤ m) (x : ℕ) (seen : x ∈ answers r n) :
    x ∈ answers r m := by
  simp [answers] at seen ⊢
  exact ⟨seen.1.trans_le h,seen.2⟩

theorem always_missed (i : ℕ) : 7 ∉ answers (i+1) (i+1) := by simp [answers]

theorem recovered : 7 ∈ batch answers (fun _ _ => false) (fun _ x => x == 7) 1 2 :=
  by decide +kernel

end Delayed

namespace Scoped

open Mettapedia.GSLT.Compilation.Correctness.ScopedSearch
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep

local instance : DecidableEq Witness := witnessEq

variable (E : Engine.RelationEnv) (L : LanguageDef.Source) (x : Pattern)
    (hints : List Pattern) (cost : Witness → ℕ)

def listing (rank work : ℕ) : List (Witness × Pattern) :=
  (steps E L rank x hints).take work

def complete (rank work : ℕ) :=
  completeAt E L rank x hints && decide ((steps E L rank x hints).length ≤ work)

def verify (work : ℕ) (p : Witness × Pattern) :=
  decide (cost p.1 ≤ work) && decide (checkStep E L x p.1 = some p.2)

theorem covers : Covers (listing E L x hints) (complete E L x hints) (verify E L x cost)
    (fun p => StepValid E L x p.1 p.2) where
  published _ _ p _ yes := (checkStep_eq_some_iff E L p.1).mp
    (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2)
  replay p good := ⟨cost p.1,fun work enough =>
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true enough,
      decide_eq_true ((checkStep_eq_some_iff E L p.1).mpr good)⟩⟩
  offered p good := by
    obtain ⟨r,all⟩ := (eventual_step E L hints).mp good
    refine ⟨r+1,by omega,(steps E L (r+1) x hints).length,?_⟩
    intro work enough
    rw [listing,List.take_of_length_le enough]
    exact all _ (by omega)
  complete rank work done p good := by
    obtain ⟨closed,width⟩ := Bool.and_eq_true_iff.mp done
    rw [listing,List.take_of_length_le (of_decide_eq_true width)]
    exact steps_complete E L closed good

/-- All distinct scoped witnesses, including proofs having equal
endpoints, can be published after any intervening pause. -/
theorem witnesses (pos : 0 < unit)
    (c : Cursor (batch (listing E L x hints) (complete E L x hints) (verify E L x cost) unit))
    (w : Witness) (y : Pattern) :
    (∃ k, (w,y) ∈ (c.resume k).published) ↔ StepValid E L x w y :=
  (covers E L x hints cost).published_iff pos c _

#print axioms witnesses

end Scoped

namespace Listed

variable (P : Presentation (ℕ × Unit) W Valid) (prepare : ℕ → ℕ → Bool) (cost : W → ℕ)

/-- At each listed probe, rank r+1 explores local level r. An opening
that runs out of work leaves this probe available next time. -/
def listing (d rank work : ℕ) :=
  if prepare d work then (P.offer (d,()) (rank-1)).take work else []

def serves :=
  ∀ d level x, x ∈ P.offer (d,()) level → ∃ k, ∀ work ≥ k, prepare d work = true

def atProbe (d : ℕ) :=
  batch (listing P prepare d) (fun _ _ => false) (fun work w => decide (cost w ≤ work)) unit

def visit (round : ℕ) :=
  (List.range (round+1)).flatMap fun d => atProbe (unit := unit) P prepare cost d (round-d)

theorem probe (starts : serves P prepare) (d : ℕ) :
    Covers (listing P prepare d) (fun _ _ => false) (fun work w => decide (cost w ≤ work))
      (fun x => ∃ level, x ∈ P.offer (d,()) level) where
  published r work x mem _ := by
    unfold listing at mem
    split at mem
    · exact ⟨_,List.mem_of_mem_take mem⟩
    · contradiction
  replay x _ := ⟨cost x,fun _ le => decide_eq_true le⟩
  offered x yes := by
    obtain ⟨level,seen⟩ := yes
    obtain ⟨k,ready⟩ := starts d level x seen
    refine ⟨level+1,by omega,max k (P.offer (d,()) level).length,?_⟩
    intro work enough
    simpa [listing,ready work ((le_max_left ..).trans enough),
      List.take_of_length_le ((le_max_right ..).trans enough)] using seen
  complete _ _ h := by contradiction

variable [DecidableEq W]

theorem published (starts : serves P prepare) (pos : 0 < unit)
    (c : Cursor (visit (unit := unit) P prepare cost)) (x : W) :
    (∃ k, x ∈ (c.resume k).published) ↔ Valid x := by
  constructor
  · rintro ⟨k,seen⟩
    obtain ⟨i,_,hit⟩ := (c.resume k).mem_published.mp seen
    obtain ⟨d,_,ok⟩ := List.mem_flatMap.mp hit
    obtain ⟨level,mem⟩ := (probe P prepare cost starts d).hit (unit := unit) (i := i-d) ok
    exact P.sound _ level _ mem
  · apply c.eventually
    intro x h
    obtain ⟨⟨d,_⟩,level,seen⟩ := P.complete x h
    obtain ⟨age,_,hit⟩ := (probe P prepare cost starts d).reappears pos (x := x) ⟨level,seen⟩ 0
    exact ⟨d+age,List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),by simpa only
      [Nat.add_sub_cancel_left,atProbe] using hit⟩⟩

#print axioms published

end Listed

namespace Compiled

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open IndExecution (programs runAt sourceDiagram)
open IndexedOperational IndexedOperational.OperationalColimits
open FilteredEvaluationSearch (Probe Cofinal)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

local instance : DecidableEq Witness := witnessEq

variable {J K : Type} [SmallCategory J] [IsFiltered J] [SmallCategory K] [IsFiltered K]
    (D : FilteredExecution.Diagram J) (select : J → ℕ → Bool)
    (hints : J → List Pattern) {i j : J}
    (probes : ℕ → Option (Probe i j)) (x y : Pattern)

abbrev Receipt := ℕ × List ((Pattern × Witness) × Pattern)

abbrev question := Stages.search (Stages.authored D hints) probes x y

omit [IsFiltered J] in
/-- Equality in the colimit is unnecessary for publication. A receipt
records the route index, redexes, child proofs and resulting terms.
Conversions in this observation are represented by their endpoints. -/
theorem receipts {prepare : ℕ → ℕ → Bool}
    (starts : Listed.serves (question D hints probes x y) prepare) (pos : 0 < unit)
    (cost : Receipt → ℕ)
    (c : Cursor (Listed.visit (unit := unit) (question D hints probes x y) prepare cost))
    (p : Receipt) :
    (∃ k, p ∈ (c.resume k).published) ↔
      Stages.Represents (Stages.authored D hints) probes x y p :=
  Listed.published _ _ _ starts pos c p

theorem reduces_iff (cofinal : Cofinal probes) {prepare : ℕ → ℕ → Bool}
    (starts : Listed.serves (question D hints probes x y) prepare) (pos : 0 < unit)
    (cost : Receipt → ℕ)
    (c : Cursor (Listed.visit (unit := unit) (question D hints probes x y) prepare cost)) :
    Reduction (programs D select).F (runAt D select i x) (runAt D select j y) ↔
      ∃ k p, p ∈ (c.resume k).published := by
  let P := question D hints probes x y
  let list := fun n : ℕ => some (n,())
  have covers : (Schedule.diagonal list).Covers :=
    Schedule.diagonal_covers (fun p => ⟨p.1,rfl⟩)
  let other : Cursor (batchOf P (Schedule.diagonal list)) := Cursor.start
  refine (IndExecution.at_iff D select i j x y).trans
    ((Stages.reduces_iff (Stages.authored D hints) probes x y cofinal covers other).trans ?_)
  constructor
  · rintro ⟨m,p,h⟩
    obtain ⟨k,seen⟩ := (receipts D hints probes x y starts pos cost c p).mpr
      (P.published_valid _ _ h)
    exact ⟨k,p,seen⟩
  · rintro ⟨m,p,h⟩
    obtain ⟨k,seen⟩ := P.eventually covers other
      ((receipts D hints probes x y starts pos cost c p).mp ⟨m,h⟩)
    exact ⟨k,p,seen⟩

/-- Any publication gives a finite path in the receiving program of
a path-preserving ind-morphism. It can change both indexing shape
and program decomposition. -/
theorem transport {E : FilteredExecution.Diagram K} {i' j' : K}
    {f : (sourceDiagram D).value ⟶ (sourceDiagram E).value}
    {a : PathTranslation (D.stage i).source (E.stage i').source}
    {b : PathTranslation (D.stage j).source (E.stage j').source}
    (ha : Represents f i i' a) (hb : Represents f j j' b)
    (choose : K → ℕ → Bool) (extra : K → List Pattern)
    {route : ℕ → Option (Probe i' j')} (covers : Cofinal route)
    {prepare later : ℕ → ℕ → Bool}
    (start : Listed.serves (question D hints probes x y) prepare)
    (ready : Listed.serves (question E extra route (a.mapTerm x) (b.mapTerm y)) later)
    {more : ℕ} (pos : 0 < unit) (pos' : 0 < more)
    (cost price : Receipt → ℕ)
    (c : Cursor (Listed.visit (unit := unit) (question D hints probes x y) prepare cost))
    (e : Cursor (Listed.visit (unit := more)
      (question E extra route (a.mapTerm x) (b.mapTerm y)) later price))
    {p : Receipt} (seen : p ∈ c.published) :
    Reduction (programs D select).F (runAt D select i x) (runAt D select j y) ∧
      Reduction (programs E choose).F (runAt E choose i' (a.mapTerm x)) (runAt E choose j' (b.mapTerm y)) ∧
      ∃ k q, q ∈ (e.resume k).published := by
  obtain ⟨r,_,valid⟩ := (receipts D hints probes x y start pos cost c p).mp ⟨0,seen⟩
  have source := (FilteredEvaluationSearch.between D.system x y).mpr
    ⟨r.stage,r.first,r.second,((Stages.authored D hints).adequate _ _ _).mp ⟨_,valid⟩⟩
  have orig := (IndExecution.at_iff D select i j x y).mpr source
  have sent := IndExecution.transport_run ha hb select choose orig
  exact ⟨orig,sent,(reduces_iff E choose extra route _ _ covers ready pos' price e).mp sent⟩

#print axioms receipts
#print axioms reduces_iff
#print axioms transport

open FairOccurrenceEnumeration (Enumerates)
open FilteredExecution (Stage)

/-- At each rank put a single finite listing at all internal boundaries
of all the compiled instructions. Recover the intermediate representatives
of the witness only after the finite reader has matched the result. -/
def displayed (s : Stage) (hints : List Pattern) (n : ℕ) (redex : Pattern) :=
  ListedExecution.proofs s.provider s.language (Stages.premiseSupply s hints) hints n redex

theorem displayed_exact (s : Stage) (hints : List Pattern) (a : Pattern) :
    Enumerates (fun n => displayed s hints n a) (fun p => StepValid s.provider s.language a p.1 p.2 s.policy) := by
  have hits := ListedExecution.proofs_exact s.provider s.language
    (Stages.premiseSupply_exact s hints) hints a
  have policy (w : Witness) (t : Pattern) :
      StepValid s.provider s.language a w t (.equational (Stages.premiseTheory s)) ↔
        StepValid s.provider s.language a w t s.policy := by
    rcases s with ⟨language,provider,reading⟩
    cases reading with
    | presentation =>
      exact ⟨stepValid_presentation_of_equational (theory := ⊥) (fun _ _ => Iff.rfl) w,
        stepValid_equational_of_presentation ⊥ w⟩
    | equational => exact Iff.rfl
  exact ⟨fun n pair h => (policy ..).mp (hits.sound n pair h),
    fun pair h => hits.complete pair ((policy ..).mpr h)⟩

/-- Two interpreter constructions recover the same proof at the
chosen redex. They need not visit it in the same round. -/
theorem readers (s : Stage) (hints extra : List Pattern) (a : Pattern) (p : Witness × Pattern) :
    (∃ i, ∀ n ≥ i, p ∈ displayed s hints n a) ↔
      ∃ j, ∀ n ≥ j, p ∈ Stages.fired s extra n a :=
  ((displayed_exact s hints a).eventually p).symm.trans ((Stages.fired_exact s extra a).eventually p)

def alternatives (s : Stage) (hints : List Pattern) (n : ℕ) (a : Pattern) :=
  (ConditionalSearch.representatives hints s.provider s.language n a).flatMap fun redex =>
    (displayed s hints n redex).map fun result => ((redex,result.1),result.2)

theorem alternatives_exact (s : Stage) (hints : List Pattern) (a : Pattern) :
    Enumerates (fun n => alternatives s hints n a) (fun p => Stages.Contraction s a p.1 p.2) := by
  have reps := ConditionalSearch.representatives_exact hints s.provider s.language a
  constructor
  · intro n p mem
    obtain ⟨r,inList,more⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨w,t⟩,seen,rfl⟩ := List.mem_map.mp more
    exact ⟨reps.sound n r inList,(displayed_exact s hints r).sound n (w,t) seen⟩
  · rintro ⟨⟨r,w⟩,t⟩ ⟨eqv,fire⟩
    obtain ⟨i,first⟩ := reps.complete r eqv
    obtain ⟨j,second⟩ := (displayed_exact s hints r).complete (w,t) fire
    exact ⟨max i j,fun n le => List.mem_flatMap.mpr ⟨_,first n (by omega),
      List.mem_map.mpr ⟨_,second n (by omega),rfl⟩⟩⟩

def viaLists : Stages.LocalSearch D.system Unit (List ((Pattern × Witness) × Pattern)) where
  Valid := (Stages.authored D hints).Valid
  present k a b := pathsTo (alternatives_exact (D.stage k) (hints k))
    (ConditionalSearch.representatives (hints k) (D.stage k).provider (D.stage k).language)
    (fun t => ConditionalSearch.representatives_exact (hints k) (D.stage k).provider (D.stage k).language t) a b
  adequate := (Stages.authored D hints).adequate

abbrev listed := Stages.search (viaLists D hints) probes x y

omit [IsFiltered J] in
/-- Agreement after any two pauses, with independent choices of
proposals and replay costs. The receipt includes the probe index and
all child witnesses, even with multiple proofs per destination. -/
theorem exchange (extra : J → List Pattern) {first second : ℕ → ℕ → Bool}
    (ready : Listed.serves (listed D hints probes x y) first)
    (also : Listed.serves (question D extra probes x y) second)
    {more : ℕ} (pos : 0 < unit) (pos' : 0 < more)
    (price cost : Receipt → ℕ)
    (c : Cursor (Listed.visit (unit := unit) (listed D hints probes x y) first price))
    (d : Cursor (Listed.visit (unit := more) (question D extra probes x y) second cost))
    (p : Receipt) :
    (∃ k, p ∈ (c.resume k).published) ↔ ∃ k, p ∈ (d.resume k).published := by
  have same : Stages.Represents (viaLists D hints) probes x y p ↔
      Stages.Represents (Stages.authored D extra) probes x y p := by
    unfold Stages.Represents
    refine exists_congr fun r => and_congr_right fun _ => ?_
    dsimp only [viaLists,Stages.authored]
    exact Iff.rfl
  exact (Listed.published (listed D hints probes x y) first price ready pos c p).trans
    (same.trans (receipts D extra probes x y also pos' cost d p).symm)

#print axioms readers
#print axioms exchange

end Compiled

namespace Exclusion

variable {X : Type v} [DecidableEq X] (R : X → X → Prop)
  (next : X → ℕ → List X) (settled : X → ℕ → Bool)

/-- Check every successor of a visited state, including the edges
at which the walk search stopped. The successor table must be
settled at each of these states. -/
def separates (x y : X) (visited : List X) (level : X → ℕ) :=
  decide (x ∈ visited) && decide (y ∉ visited) &&
    visited.all fun z => settled z (level z) && (next z (level z)).all (· ∈ visited)

theorem excludes (covers : ∀ z n, settled z n → ∀ t, R z t → t ∈ next z n)
    {x y : X} {seen : List X} {level : X → ℕ} (ok : separates next settled x y seen level) :
    {z | Relation.ReflTransGen R x z} ⊆ {z | z ∈ seen} ∧ ¬ Relation.ReflTransGen R x y := by
  simp only [separates,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have inside {z : X} (path : Relation.ReflTransGen R x z) : z ∈ seen := by
    induction path with
    | refl => exact ok.1.1
    | tail _ step ih =>
      have row := ok.2 _ ih
      exact row.2 _ (covers _ _ row.1 _ step)
  exact ⟨fun _ h => inside h,fun h => ok.1.2 (inside h)⟩

/-- Completeness of this particular form of negative certificate.
A finite reachable set alone is insufficient if a local question
never settles. An unreachable target outside an infinite set can
require a different invariant. -/
theorem finite_iff (exactAt : ∀ z n, settled z n → ∀ t, t ∈ next z n ↔ R z t)
    (x y : X) :
    (∃ seen level, separates next settled x y seen level) ↔
      {z | Relation.ReflTransGen R x z}.Finite ∧ ¬ Relation.ReflTransGen R x y ∧
        ∀ z, Relation.ReflTransGen R x z → ∃ n, settled z n := by
  constructor
  · rintro ⟨seen,level,h⟩
    obtain ⟨subset,miss⟩ := excludes R next settled (fun z n ok t => (exactAt z n ok t).mpr) h
    refine ⟨(List.finite_toSet seen).subset subset,miss,fun z hit => ⟨level z,?_⟩⟩
    exact (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 z (subset hit))).1
  · rintro ⟨finite,miss,done⟩
    classical
    have choices (z : X) : ∃ n, Relation.ReflTransGen R x z → settled z n := by
      by_cases h : Relation.ReflTransGen R x z
      · obtain ⟨n,ok⟩ := done z h
        exact ⟨n,fun _ => ok⟩
      · exact ⟨0,fun bad => (h bad).elim⟩
    choose level completed using choices
    refine ⟨finite.toFinset.toList,level,?_⟩
    simp only [separates,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Finset.mem_toList,
      Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨⟨.refl,miss⟩,fun z reaches => ⟨completed z reaches,fun t inRow =>
      .tail reaches ((exactAt z _ (completed z reaches) t).mp inRow)⟩⟩

open Mettapedia.GSLT.Compilation.Correctness.ScopedSearch
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep

def successors (E : Engine.RelationEnv) (L : LanguageDef.Source) (hints : List Pattern) (x : Pattern) (n : ℕ) :=
  (steps E L n x hints).map Prod.snd

theorem scoped_iff (E : Engine.RelationEnv) (L : LanguageDef.Source) (hints : List Pattern) (x y : Pattern) :
    (∃ seen level, separates (successors E L hints) (fun z n => completeAt E L n z hints) x y seen level) ↔
      {z | Relation.ReflTransGen (Step E L) x z}.Finite ∧ ¬ Relation.ReflTransGen (Step E L) x y ∧
      ∀ z, Relation.ReflTransGen (Step E L) x z → ∃ n, completeAt E L n z hints := by
  apply finite_iff
  intro z n ok t
  constructor
  · intro hit
    obtain ⟨⟨w,t⟩,mem,rfl⟩ := List.mem_map.mp hit
    exact ⟨w,steps_sound E L mem⟩
  · rintro ⟨w,h⟩
    exact List.mem_map.mpr ⟨_,steps_complete E L ok h,rfl⟩

#print axioms scoped_iff

end Exclusion

end Mettapedia.GSLT.Control.ResumableSearch.Ranked
