module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedEmissionVisit

/-! # Certifying an HE visitor's first offers without finishing the lookup
After a genuine visitor stop, an indexed traversal need not have returned
the first offers of declaration order. Check coverage only *before* the
last emission and the order of successful visits. A checked miss beyond
the cut is harmless to the offer observer. An unsupported unvisited
suffix need not be run. No body evaluation or end marker is implied. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEStoppedEquationPrefix
open EquationVisits
open Mettapedia.Languages.MeTTa.HE
open HEAddressedEquationBranch (Call)
open HEStampedEquationOrigins (Entries Offer)
variable {A : Type}

/-- The list of checked ranks excludes the candidate at which the
visitor stopped. Optional admission; skipped ranks need real exclusions. -/
def earlier (f : Blocks A) (skip : Nat → Bool) (at_ : Nat) (seen : List Nat) : Bool :=
  let prior := seen.filter (· < at_)
  seen.all (fun r => decide (r<at_) || !positive f r) &&
    covers at_ f skip prior && decide ((prior.filter (positive f)).Pairwise (· < ·))

private theorem prune (f : Blocks A) (p : Nat → Bool) {seen : List Nat} {xs}
    (ok : run f seen=some xs) (silent : ∀ i ∈ seen, p i=false → positive f i=false) :
    run f (seen.filter p)=some xs := by
  induction seen generalizing xs with
  | nil => exact ok
  | cons i is_ ih =>
    cases h : f i with
    | none => simp [run,h] at ok
    | some bs =>
      cases t : run f is_ with
      | none => simp [run,h,t] at ok
      | some tail =>
        have old := ih t (fun j m => silent j (List.mem_cons_of_mem _ m))
        cases keep : p i with
        | true => simpa [List.filter_cons,keep,run,h,old] using (show some (bs.map (fun x => (i,x))++tail)=some xs by simpa [run,h,t] using ok)
        | false =>
          have empty := silent i (List.mem_cons_self ..) keep
          cases bs with
          | nil => simpa [keep,old] using (show some tail=some xs by simpa [run,h,t] using ok)
          | cons a rest => simp [positive,block,h] at empty

theorem reached {n f skip seen i k xs} (sound : SoundSkips (A:=A) n f skip) (unit : Unitary f)
    (real : assess n f skip seen (.cut .visitorStop (some (i,k)))=.prefix_ .visitorStop xs)
    (checked : earlier f skip i seen=true) :
    k=1 ∧ i<n ∧ run f (List.range (i+1))=some xs := by
  obtain ⟨_,lt,_,pos,head,bs,orig,last,enough,rfl⟩ := (stopped_exact ..).mp real
  have one := unit i bs last
  have used : k=1 := by omega
  have allTaken : bs.take k=bs := List.take_of_length_le (by omega)
  simp only [earlier,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at checked
  obtain ⟨⟨silent,cover⟩,sorted⟩ := checked
  let prior := seen.filter (· < i)
  have short : run f prior=some head := prune f _ orig (fun j m p => (silent j m).resolve_left (by simpa using p))
  have prefixSound : SoundSkips i f skip := fun j s => sound j (Nat.lt_trans s lt)
  have known := (complete prefixSound cover short).1
  have eqWord := (exact_order_iff prefixSound unit cover).mpr sorted
  have same : head=word f prior := by
    rw [run_exact] at short; split at short <;> cases short; rfl
  rw [← eqWord,← same] at known
  refine ⟨used,lt,?_⟩
  rw [List.range_succ,run_append,known,allTaken]; simp [run,last]

/-- Admission at the actual bounded structural HE matcher. Both the
sparse historical slot and the private work packet survive the comparison. -/
theorem he_reached {n : Nat} (hash : IndexedEquationFrontier.Shape → Fin n) (es : Entries)
    (c : Call) (visible : List String) (seed fuel : Nat) {seen i k xs}
    (real : assess es.length (HEIndexedEmissionVisit.matcher es c visible seed fuel)
      (HEIndexedEmissionVisit.excludes hash es c.original.erase fuel) seen (.cut .visitorStop (some (i,k))) =
        .prefix_ .visitorStop xs)
    (checked : earlier (HEIndexedEmissionVisit.matcher es c visible seed fuel)
      (HEIndexedEmissionVisit.excludes hash es c.original.erase fuel) i seen=true) :
    k=1 ∧ i<es.length ∧ run (HEIndexedEmissionVisit.matcher es c visible seed fuel) (List.range (i+1))=some xs :=
  reached (HEIndexedEmissionVisit.excludes_sound hash es c visible seed fuel)
    (HEIndexedEmissionVisit.unitary es (HEStampedEquationOrigins.opening es c visible seed)
      c.original.erase c.activation.bindings fuel) real checked

/-- Only when the full independent HE query is covered can the result
also be called a prefix of that completed frontier. -/
theorem he_extends (es : Entries) (c : Call) (visible : List String) (seed fuel : Nat) {i xs full}
    (inside : i<es.length)
    (prefix_ : run (HEIndexedEmissionVisit.matcher es c visible seed fuel) (List.range (i+1))=some xs)
    (completed : HEStampedEquationOrigins.capture es c visible seed fuel=some full) :
    (xs.map Prod.snd).IsPrefix full := by
  let f := HEIndexedEmissionVisit.matcher es c visible seed fuel
  obtain ⟨rest,split_⟩ : (List.range (i+1)).IsPrefix (List.range es.length) := by
    refine ⟨List.range' (i+1) (es.length-(i+1)),?_⟩
    have sz : (i+1)+(es.length-(i+1))=es.length := by omega
    simpa only [List.range_eq_range',Nat.zero_add,sz] using
      (List.range'_append_1 (s:=0) (m:=i+1) (n:=es.length-(i+1)))
  rw [← HEIndexedEmissionVisit.reference,← split_,run_append,prefix_,Option.bind_some] at completed
  cases h : run f rest with
  | none => change ((run f rest).map _).map _=some full at completed; simp [h] at completed
  | some suffix_ =>
    change ((run f rest).map _).map _=some full at completed
    exact ⟨suffix_.map Prod.snd,by simpa [h] using completed⟩

/-- Once a sorted posting has been obtained, coverage walks just its
initial segment. A retained rank is not a retained answer. -/
def coverBefore (i : Nat) (seen : Nat → Bool) : List Nat → Bool
  | [] => true
  | r::rs => if r < i then seen r && coverBefore i seen rs else true

/-- Instrument only the lookups in the visitor's checked-rank set.
Constructing or traversing the posting and issuing original matches are
separate costs. The production Boolean above does not allocate a log. -/
def coverageQuery (i : Nat) : List Nat → Mettapedia.Machines.ReadOnlyQuery.Program Nat Bool Bool
  | [] => .pure true
  | r::rs => if r < i then .read r (fun ok => if ok then coverageQuery i rs else .pure false) else .pure true

theorem coverage_reads (i : Nat) (seen : Nat → Bool) (posted : List Nat) :
    let prefix_ := posted.takeWhile (· < i)
    let visited := (prefix_.takeWhile seen).map (fun r => (r,true))
    let absent := ((prefix_.dropWhile seen).head?.toList).map (fun r => (r,false))
    Mettapedia.Machines.ReadOnlyQuery.run seen (coverageQuery i posted) = ⟨coverBefore i seen posted,visited++absent⟩ := by
  induction posted with
  | nil => rfl
  | cons r rs ih =>
    by_cases low : r < i
    · cases hit : seen r <;>
        simp [coverageQuery,coverBefore,low,hit,Mettapedia.Machines.ReadOnlyQuery.run,ih]
    · simp [coverageQuery,coverBefore,low,Mettapedia.Machines.ReadOnlyQuery.run]

private theorem covers_sorted (i : Nat) (seen : Nat → Bool) (posted : List Nat) (sorted : posted.Pairwise (· < ·)) :
    coverBefore i seen posted=true ↔ ∀ r ∈ posted, r < i → seen r=true := by
  induction posted with
  | nil => simp [coverBefore]
  | cons r rs ih =>
    obtain ⟨after_,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : r < i
    · simp [coverBefore,h,ih tail]
    · constructor
      · intro _ x mem less
        rcases List.mem_cons.mp mem with rfl|old
        · exact (h less).elim
        · exact (h (Nat.lt_trans (after_ x old) less)).elim
      · intro _; simp [coverBefore,h]

private theorem ordered_posting {n : Nat} (hash : IndexedEquationFrontier.Shape → Fin n) (es : Entries)
    (q : Mettapedia.Languages.MeTTa.OSLFCore.Atom) (fuel : Nat) :
    (HEIndexedEmissionVisit.required (IndexedEquationFrontier.compile hash (HEStampedEquationOrigins.space es)) q fuel).Pairwise (· < ·) := by
  let s := HEStampedEquationOrigins.space es
  have sorted := (Mettapedia.Util.StableCandidatePostings.ordinal_order s.atoms).filter
    (fun e => (CheckedEquationFrontier.asEquation e.1).isSome)
  change (IndexedEquationFrontier.equations s).Pairwise (fun a b => a.2 < b.2) at sorted
  unfold HEIndexedEmissionVisit.required IndexedEquationFrontier.compile
  rw [Mettapedia.Util.StableCandidatePostings.probe_exact _ _ _ sorted]
  exact List.pairwise_map.mpr (sorted.filter _)

/-- Compare consecutive successful ranks, including the final stopping rank. -/
def increasingTo (stop : Nat) : List Nat → Bool
  | [] => true
  | [x] => decide (x<stop)
  | x::y::xs => decide (x<y) && increasingTo stop (y::xs)

theorem increasing_exact (stop : Nat) (hits : List Nat) :
    increasingTo stop hits=true ↔ (hits++[stop]).Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise]
  induction hits with
  | nil => simp [increasingTo]
  | cons x xs ih =>
    cases xs with
    | nil => simp [increasingTo,List.isChain_cons_cons]
    | cons y ys => simpa only [increasingTo,Bool.and_eq_true,decide_eq_true_eq,List.cons_append,List.isChain_cons_cons] using
        (and_congr_right (a:=(x<y)) (fun _ => ih))

/-- The only inputs from the original traversal are the checked ranks
and actual earlier emission ranks. All other data comes from the prepared
index. No matcher or guest body is called by this check. -/
def postedEarlier (posted : List Nat) (wasChecked : Nat → Bool) (hits : List Nat) (stop : Nat) : Bool :=
  coverBefore stop wasChecked posted && increasingTo stop hits

theorem he_posted {n : Nat} (hash : IndexedEquationFrontier.Shape → Fin n) (es : Entries)
    (c : Call) (visible : List String) (seed fuel : Nat) {seen i k xs head}
    (real : assess es.length (HEIndexedEmissionVisit.matcher es c visible seed fuel)
      (HEIndexedEmissionVisit.excludes hash es c.original.erase fuel) seen (.cut .visitorStop (some (i,k))) =
        .prefix_ .visitorStop xs)
    (original : run (HEIndexedEmissionVisit.matcher es c visible seed fuel) seen=some head)
    (wasChecked : Nat → Bool) (faithful : ∀ j, j < i → wasChecked j=true → j ∈ seen)
    (checked : postedEarlier (HEIndexedEmissionVisit.required (IndexedEquationFrontier.compile hash (HEStampedEquationOrigins.space es))
      c.original.erase fuel) wasChecked (head.map Prod.fst) i=true) :
    k=1 ∧ i<es.length ∧ run (HEIndexedEmissionVisit.matcher es c visible seed fuel) (List.range (i+1))=some xs := by
  let f := HEIndexedEmissionVisit.matcher es c visible seed fuel
  let skip := HEIndexedEmissionVisit.excludes hash es c.original.erase fuel
  have lt := ((stopped_exact ..).mp real).2.1
  have sing := HEIndexedEmissionVisit.unitary es (HEStampedEquationOrigins.opening es c visible seed)
    c.original.erase c.activation.bindings fuel
  have hword : head = word f seen := by
    change run f seen=some head at original
    rw [run_exact] at original; split at original <;> cases original; rfl
  rw [hword,word_ranks f sing] at checked
  simp only [postedEarlier,Bool.and_eq_true,increasing_exact,List.pairwise_append] at checked
  obtain ⟨posted,ordered,_,allLt⟩ := checked
  have early (j : Nat) (mem : j ∈ seen.filter (positive f)) : j < i := allLt j mem i (by simp)
  have mems := (covers_sorted _ _ _ (ordered_posting hash es c.original.erase fuel)).mp posted
  have sub : ((seen.filter (· < i)).filter (positive f)).Sublist (seen.filter (positive f)) :=
    List.filter_sublist.filter _
  apply he_reached hash es c visible seed fuel real
  change earlier f skip i seen=true
  simp only [earlier,covers,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',List.mem_range]
  refine ⟨⟨fun j mem => ?_,⟨⟨fun j mem => of_decide_eq_true (List.mem_filter.mp mem).2,?_⟩,?_⟩⟩,ordered.sublist sub⟩
  · cases h : positive f j
    · exact .inr rfl
    · exact .inl (early j (List.mem_filter.mpr ⟨mem,h⟩))
  · exact (ordered.sublist sub).imp (fun h => Nat.ne_of_lt h)
  · intro j low
    cases off : skip j with
    | true => exact .inr rfl
    | false =>
      have hit := mems j ((HEIndexedEmissionVisit.required_iff hash es c.original.erase fuel j).mpr ⟨Nat.lt_trans low lt,off⟩) low
      exact .inl (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨faithful j low hit,decide_eq_true low⟩))

end Mettapedia.Languages.MeTTa.SpaceTheory.HEStoppedEquationPrefix

