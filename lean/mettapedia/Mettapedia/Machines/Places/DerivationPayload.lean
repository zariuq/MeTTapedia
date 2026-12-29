module

public import Mettapedia.Machines.Places.DerivationPacking

/-!
# When the residual support fits back in a word

The last nonempty group witnesses the largest occupied range.
Only 61 bits of the compact representation are local indices.
Neither the observation bit nor the fact that a result is available
is an extra local. This distinction matters at the boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.DerivationWords

open DerivationSupport DemandSummary
open Mettapedia.Machines.Places.DerivationWords.Stream

/-- Only indices less than the payload width are allowed to survive. -/
def Within (w : Nat) (r : Row) : Prop :=
  ∀ i, r.2.getLsbD i → 32*r.1+i < w

def Fits (w : Nat) (rs : List Row) : Prop :=
  ∀ r ∈ rs.getLast?, Within w r

private theorem some_bit {x : Word} (nz : x ≠ 0) : ∃ i, x.getLsbD i := by
  by_contra absent
  refine nz (BitVec.eq_of_getLsbD_eq_iff.mpr fun i _ => Bool.eq_iff_iff.mpr ?_)
  have clear : ¬ x.getLsbD i := fun hit => absent ⟨i,hit⟩
  simp [clear]

private theorem bounded_bit {r : Row} {i : Nat} (hit : r.2.getLsbD i) : i < 32 := by
  by_contra h
  rw [BitVec.getLsbD_of_ge _ _ (by omega)] at hit
  contradiction

theorem last_iff {rs : List Row} (ok : Ordered rs) (w : Nat) :
    Fits w rs ↔ ∀ r ∈ rs, Within w r := by
  unfold Fits
  cases h : rs.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some last =>
    obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp h
    constructor
    · intro small r mem
      have tail := small last rfl
      rcases List.mem_append.mp mem with before | here
      · have lt := (List.pairwise_append.mp ok.1).2.2 r before last (by simp)
        obtain ⟨j,bit⟩ := some_bit (ok.2 last (by simp))
        have bound := tail j bit
        intro i on
        have := bounded_bit on
        omega
      · exact List.mem_singleton.mp here ▸ tail
    · intro all r read
      obtain rfl := Option.some.inj read
      exact all _ (by simp)

/-- At width 61 the test needs only the block number and the top
three bits of the high block. -/
theorem inline_test {r : Row} (nz : r.2 ≠ 0) :
    Within 61 r ↔ r.1 = 0 ∨ (r.1 = 1 ∧ r.2 >>> 29 = 0) := by
  constructor
  · intro small
    obtain ⟨j,bit⟩ := some_bit nz
    have := small j bit
    rcases (show r.1 = 0 ∨ r.1 = 1 by omega) with done | high
    · exact .inl done
    refine .inr ⟨high, BitVec.eq_of_getLsbD_eq_iff.mpr fun i _ => ?_⟩
    rw [BitVec.getLsbD_ushiftRight]
    have clear : ¬ r.2.getLsbD (29+i) := fun set => by
      have := small _ set
      omega
    exact Bool.eq_iff_iff.mpr (by simp [clear])
  · rintro (low | ⟨high,clear⟩) i hit
    · have := bounded_bit hit
      omega
    · by_contra large
      have zero := congrArg (fun x : Word => x.getLsbD (i-29)) clear
      rw [BitVec.getLsbD_ushiftRight, show 29+(i-29) = i by omega, hit] at zero
      simp at zero

/-- Shallow words are reconstructed from the two possible groups,
without enumerating individual indices. -/
def payload (rs : List Row) : BitVec 61 :=
  (wordAt rs 0).setWidth 61 ||| ((wordAt rs 1).setWidth 61 <<< 32)

theorem payload_bit (rs : List Row) (i : Nat) (small : i < 61) :
    (payload rs).getLsbD i = (wordAt rs (i/32)).getLsbD (i%32) := by
  rw [payload, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth]
  by_cases low : i < 32
  · simp [Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low, small, low]
  · have off := BitVec.getLsbD_of_ge (wordAt rs 0) i (by omega)
    rw [off, show i/32 = 1 by omega, show i%32 = i-32 by omega]
    simp only [small, low, show i-32 < 61 by omega, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or]

theorem within_iff {p : Sparse} {s : Support} (ok : Ordered p.rows)
    (correct : Represents p.decode s) (w : Nat) :
    Fits w p.rows ↔ ∀ i ∈ s.indices, i < w := by
  rw [last_iff ok]
  constructor
  · intro all i mem
    have bit := (correct.exact (.read i)).mpr mem
    obtain ⟨r, hr, pos, on⟩ := (bit_wordAt p.rows (i/32) (i%32)).mp bit
    simpa only [pos, Nat.div_add_mod] using all r hr _ on
  · intro bound r hr i hit
    have lt := bounded_bit hit
    have bit := (bit_wordAt p.rows r.1 i).mpr ⟨r,hr,rfl,hit⟩
    exact bound _ ((correct.bits r.1 i lt).mp bit)

theorem payload_iff {p : Sparse} {s : Support} (ok : Ordered p.rows)
    (correct : Represents p.decode s) : Bits (payload p.rows) s ↔ Fits 61 p.rows := by
  rw [within_iff ok correct]
  constructor
  · exact fun h => (fits s _).mp ⟨_,h⟩
  · intro all i
    by_cases small : i < 61
    · rw [payload_bit _ _ small]
      exact correct.exact (.read i)
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      exact ⟨by simp,fun mem => False.elim (small (all _ mem))⟩

/-- For every position in a shared proof, the last block test is both
necessary and sufficient to use the 61-bit code for all local reads. -/
theorem inline_iff (g : Graph Label) (small : ∀ i, Small (g.label i)) (i : Nat)
    (cache : Cache Sparse) (valid : Sound g fuse cache) :
    let p := (demand g fuse i cache).value
    (∀ n, (payload p.rows).getLsbD n ↔ Along g i (.read n)) ↔ Fits 61 p.rows := by
  have order := (cached_paths g small i cache valid).1
  have input : Represents (demand g fuse i cache).value.decode (eager g combine i) := by
    rw [demand_exact g fuse i cache valid, decode_eager g small]
    exact gathers g i
  dsimp only
  rw [← payload_iff order input]
  simp only [← exact_paths, Support.has, Bits]

namespace Controls

/-- Two occurrences use the same subproof. The first retains a read of
slot 64, the second crosses two binders. -/
def twoEdges : Label := ⟨none, fun j => if j = 0 then 0 else 2⟩

def deepRead : Sparse := ⟨[(2,1)],true⟩

theorem repeated :
    (fuse twoEdges [deepRead,deepRead]).rows = [(1, (1 : Word) <<< 30), (2,1)] := by
  simp [fuse, requests, twoEdges, deepRead, Sparse.keys, keys, single, output, contributions,
    pack, block, encode, List.zipIdx_cons]
  decide

theorem no_first_only :
    (fuse twoEdges [deepRead]).rows ≠ (fuse twoEdges [deepRead,deepRead]).rows := by
  simp [fuse, requests, twoEdges, deepRead, Sparse.keys, keys, single, output, contributions,
    pack, block, encode, List.zipIdx_cons]
  decide

theorem boundary :
    let p : Sparse := ⟨[(0,1 <<< 31),(1,1 ||| (1 <<< 28))],false⟩
    let q : Sparse := ⟨[(1,1 <<< 29)],false⟩
    (payload p.rows).getLsbD 31 ∧ (payload p.rows).getLsbD 32 ∧
    (payload p.rows).getLsbD 60 ∧ ¬ (payload q.rows).getLsbD 61 ∧
    (fuse ⟨none,fun _ => 1⟩ [q]).rows = [(1,(1 : Word) <<< 28)] := by
  simp [fuse, requests, Sparse.keys, keys, single, output, contributions,
    pack, block, encode, List.zipIdx_cons]
  decide

theorem drop_last_index :
    let p : Sparse := ⟨[(0,1)],true⟩
    let t := fuse ⟨none,fun _ => 1⟩ [p]
    t.rows = [] ∧ t.observed ∧
      ¬ Allows ([(0,some 1)] : Context Nat Nat) [(0,some 2)] t.decode false := by
  dsimp only
  refine ⟨?_, by decide, fun h => ?_⟩
  · simp [fuse, requests, Sparse.keys, keys, single, output, contributions, pack, block,
      encode, List.zipIdx_cons]
    decide
  have clash := h.2.2 (.inr rfl) 0
  simp at clash

/-- The order check matters. A shallow final word does not license a
compact representation if a deeper row can precede it. -/
theorem unsorted :
    let rows : List Row := [(3,1),(0,1)]
    Fits 61 rows ∧ Has rows 3 0 ∧ ¬ (payload rows).getLsbD 96 := by
  dsimp only
  refine ⟨?_,⟨(3,1),by simp,rfl,by decide⟩,by decide⟩
  intro r h
  have eq : r = (0,1) := by symm; simpa using h
  subst r
  exact (inline_test (by decide)).mpr (.inl rfl)

end Controls
end Mettapedia.Machines.Places.DerivationWords
