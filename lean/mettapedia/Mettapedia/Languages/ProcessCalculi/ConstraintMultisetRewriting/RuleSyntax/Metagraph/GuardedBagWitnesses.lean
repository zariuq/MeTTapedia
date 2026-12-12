module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PositiveBagOverlaps
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedMemberSelection

/-! # Exact occurrence witnesses behind the positive bag criterion
A ticket retains the ordered take and read occurrences. The residual
retains every untaken occurrence, including the ones read. The original
weighted matcher and the algebraic endpoint law are compared independently.
No finite alphabet or enumeration order is required. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedBagWitnesses
open PositiveBagOverlaps (Law Runs)
open WeightedMembers CollectionMembers
variable {I A : Type} [DecidableEq I] [DecidableEq A]

omit [DecidableEq I] in
theorem read_words (lab : I → A) (s : Multiset I) (ports : List A) (ids : List I) :
    ids ∈ readWords lab s ports ↔ ids.map lab = ports ∧ ∀ i ∈ ids, i ∈ s := by
  induction ports generalizing ids with
  | nil => cases ids <;> simp [readWords]
  | cons a ps ih =>
    cases ids with
    | nil => simp [readWords]
    | cons h t =>
      simp only [readWords,Multiset.mem_bind,Multiset.mem_filter,Multiset.mem_map,List.cons.injEq]
      constructor
      · rintro ⟨i,⟨inside,eq⟩,is_,mem,rfl,rfl⟩
        obtain ⟨typed,live⟩ := (ih _).mp mem
        exact ⟨by simp [eq,typed],by simpa using And.intro inside live⟩
      · rintro ⟨typed,live⟩
        obtain ⟨head_,tail_⟩ := List.cons.inj typed
        exact ⟨h,⟨live _ (.head _),head_⟩,t,(ih _).mpr ⟨tail_,fun i hi => live i (.tail _ hi)⟩,rfl,rfl⟩

omit [DecidableEq I] in
theorem reads_possible (lab : I → A) (s : Multiset I) (ports : List A) :
    (∃ ids, ids ∈ readWords lab s ports) ↔ ∀ a ∈ ports, a ∈ s.map lab := by
  constructor
  · rintro ⟨ids,hit⟩ a mem
    obtain ⟨same,live⟩ := (read_words ..).mp hit
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (same ▸ mem : a ∈ ids.map lab)
    exact Multiset.mem_map.mpr ⟨i,live i hi,rfl⟩
  · intro available
    induction ports with
    | nil => exact ⟨[],by simp [readWords]⟩
    | cons a ps ih =>
      obtain ⟨i,hi,eq⟩ := Multiset.mem_map.mp (available a (.head _))
      obtain ⟨is_,hit⟩ := ih (fun q h => available q (.tail _ h))
      exact ⟨i::is_,Multiset.mem_bind.mpr ⟨i,Multiset.mem_filter.mpr ⟨hi,eq⟩,
        Multiset.mem_map.mpr ⟨is_,hit,rfl⟩⟩⟩

omit [DecidableEq A] in
theorem take_lift (lab : I → A) (s : Multiset I) (ports : List A) (rest : Multiset A)
    (eq : s.map lab = (ports : Multiset A)+rest) :
    ∃ (ids : List I) (left : Multiset I), ids.map lab = ports ∧ s = (ids : Multiset I)+left ∧ left.map lab = rest := by
  induction ports generalizing s with
  | nil => exact ⟨[],s,rfl,by simp,by simpa using eq⟩
  | cons a ps ih =>
    obtain ⟨i,hi,hval⟩ := Multiset.mem_map.mp (show a ∈ s.map lab by rw [eq]; simp)
    have decomp := Multiset.cons_erase hi
    have remain : (s.erase i).map lab = (ps : Multiset A)+rest := by
      have h := congrArg (Multiset.map lab) decomp
      rw [Multiset.map_cons,hval,eq,← Multiset.cons_coe,Multiset.cons_add] at h
      exact (Multiset.cons_inj_right _).mp h
    obtain ⟨ids,left,hids,hleft,map_⟩ := ih (s.erase i) remain
    exact ⟨i::ids,left,by simp [hval,hids],by rw [← decomp,hleft,← Multiset.cons_coe,Multiset.cons_add],map_⟩

structure Ticket (I : Type) where
  takes : List I
  reads : List I
  remaining : Multiset I
  deriving DecidableEq

def tickets (lab : I → A) (s : Multiset I) (r : Law A) : Multiset (Ticket I) :=
  if (r.atLeast : Multiset A) ≤ s.map lab then
    ((selections r.take.length s).filter fun z => z.1.map lab = r.take).bind fun (tk,remaining) =>
      (readWords lab remaining r.read).map (fun rd => ⟨tk,rd,remaining⟩)
  else 0

theorem ticket_exact (lab : I → A) (s : Multiset I) (r : Law A) (tk rd : List I) (left : Multiset I) :
    ⟨tk,rd,left⟩ ∈ tickets lab s r ↔ tk.map lab = r.take ∧ s = (tk : Multiset I)+left ∧
      rd.map lab = r.read ∧ (∀ i ∈ rd, i ∈ left) ∧ (r.atLeast : Multiset A) ≤ s.map lab := by
  unfold tickets
  split
  · rename_i guard
    simp only [Multiset.mem_bind,Multiset.mem_filter,Multiset.mem_map,Prod.exists]
    constructor
    · rintro ⟨tk',left',⟨selected,correct⟩,rd',seen,eq⟩
      cases eq
      exact ⟨correct,((selections_mem ..).mp selected).2,((read_words ..).mp seen).1,((read_words ..).mp seen).2,guard⟩
    · rintro ⟨tkMaps,shape,rdMaps,correct,_⟩
      exact ⟨tk,left,⟨(selections_mem ..).mpr ⟨by simpa using (congrArg List.length tkMaps),shape⟩,tkMaps⟩,
        rd,(read_words ..).mpr ⟨rdMaps,correct⟩,rfl⟩
  · simp [*]

theorem endpoint_exact (lab : I → A) (s : Multiset I) (r : Law A) (out : Multiset A) :
    (∃ t ∈ tickets lab s r, out = (r.make : Multiset A)+t.remaining.map lab) ↔ Runs r (s.map lab) out := by
  constructor
  · rintro ⟨⟨tk,rd,rest⟩,hit,rfl⟩
    obtain ⟨tm,shape,rm,kept,guard⟩ := (ticket_exact ..).mp hit
    refine ⟨rest.map lab,?_,rfl,(reads_possible ..).mp ⟨rd,(read_words ..).mpr ⟨rm,kept⟩⟩,guard⟩
    rw [shape,Multiset.map_add,Multiset.map_coe,tm]
  · rintro ⟨res,shape,rfl,reads,guard⟩
    obtain ⟨tk,left,tkMaps,decomp,maps⟩ := take_lift lab s r.take res shape
    obtain ⟨rd,seen⟩ := (reads_possible lab left r.read).mpr (maps ▸ reads)
    exact ⟨⟨tk,rd,left⟩,(ticket_exact ..).mpr ⟨tkMaps,decomp,((read_words ..).mp seen).1,((read_words ..).mp seen).2,guard⟩,by simp [maps]⟩

/-- After forgetting only the redundant residual and splitting point,
the complete multiset of words is that of the existing weighted matcher. -/
theorem witness_bag (lab : I → A) (s : Multiset I) (r : Law A) :
    (tickets lab s r).map (fun t => t.takes ++ t.reads) =
      if (r.atLeast : Multiset A) ≤ s.map lab then witnesses lab s r.take r.read else 0 := by
  unfold tickets; split
  · unfold witnesses; rw [Multiset.map_bind]
    apply Multiset.bind_congr; rintro ⟨_,_⟩ _
    rw [Multiset.map_map]; rfl
  · simp

theorem weighted {K : Type} [CommSemiring K] (lab : I → A) (w : I → K) (s : Multiset I) (r : Law A) :
    ((tickets lab s r).map (fun t => wordWeight w (t.takes++t.reads))).sum =
      if (r.atLeast : Multiset A) ≤ s.map lab then contribution lab w s r.take r.read else 0 := by
  have eq := congrArg (fun words => (words.map (wordWeight w)).sum) (witness_bag lab s r)
  split <;> simpa [*,Multiset.map_map,Function.comp_def,contribution] using eq

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedBagWitnesses
