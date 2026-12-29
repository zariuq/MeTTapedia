module

public import Mettapedia.Machines.DemandSummary

/-!
# Local reads of shared derivations

A premise occurrence can cross several binders. Two occurrences can
cite the same derivation at different depths. The local indices that
remain visible at the conclusion are therefore a property of *paths*.
Observation of a reduction can force a definition even after all the
explicit local reads have been discharged.

The algebra here concerns the support of an already checked derivation.
It does not replace checking a constructor or retaining evidence for
other observations such as replay and inspection of premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.DerivationSupport

open Mettapedia.Machines.DemandSummary

inductive Event
  | read (index : Nat)
  | observe
  deriving DecidableEq

def Event.below (d : Nat) : Event → Event
  | .read i => .read (i + d)
  | .observe => .observe

structure Label where
  own : Option Event
  binders : Nat → Nat

/-- An independent specification using paths in the original derivation.
A position in the premise list identifies an edge, even with repeated
child numbers. -/
inductive Along (g : Graph Label) : Nat → Event → Prop
  | here {i : Nat} {e : Event} (atNode : (g.label i).own = some e) : Along g i e
  | step {i : Nat} {child : Fin i} {pos : Nat} {e : Event}
      (edge : (child, pos) ∈ (g.children i).zipIdx)
      (rest : Along g child.val (e.below ((g.label i).binders pos))) : Along g i e

structure Support where
  indices : Finset Nat
  observed : Bool
  deriving DecidableEq

def Support.has (s : Support) : Event → Prop
  | .read i => i ∈ s.indices
  | .observe => s.observed

def single : Option Event → Support
  | none => ⟨∅, false⟩
  | some (.read i) => ⟨{i}, false⟩
  | some .observe => ⟨∅, true⟩

def join (a b : Support) : Support :=
  ⟨a.indices ∪ b.indices, a.observed || b.observed⟩

def discharge (s : Support) (d : Nat) : Support :=
  ⟨(s.indices.filter (d ≤ ·)).image (· - d), s.observed⟩

theorem single_has (v : Option Event) (e : Event) : (single v).has e ↔ v = some e := by
  cases v with
  | none => cases e <;> simp [single, Support.has]
  | some x => cases x <;> cases e <;> simp [single, Support.has, eq_comm]

theorem join_has (a b : Support) (e : Event) :
    (join a b).has e ↔ a.has e ∨ b.has e := by
  cases e <;> simp [join, Support.has]

theorem discharge_has (s : Support) (d : Nat) (e : Event) :
    (discharge s d).has e ↔ s.has (e.below d) := by
  cases e with
  | observe => rfl
  | read i =>
    simp only [discharge, Support.has, Event.below, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨member, le⟩, eq⟩
      rwa [show i + d = j by omega]
    · exact fun h => ⟨i + d, ⟨h, by omega⟩, by omega⟩

def combine (l : Label) (premises : List Support) : Support :=
  premises.zipIdx.foldr
    (fun p tail => join (discharge p.1 (l.binders p.2)) tail) (single l.own)

private theorem folded (l : Label) (ps : List (Support × Nat)) (e : Event) :
    (ps.foldr (fun p tail => join (discharge p.1 (l.binders p.2)) tail)
      (single l.own)).has e ↔
    l.own = some e ∨ ∃ p ∈ ps, p.1.has (e.below (l.binders p.2)) := by
  induction ps with
  | nil => simp [single_has]
  | cons p ps ih =>
    simp only [List.foldr_cons, join_has, discharge_has, ih, List.mem_cons]
    grind

private theorem positions {α : Type} (f : α → Support) (cs : List α) (start : Nat) :
    (cs.map f).zipIdx start = (cs.zipIdx start).map fun p => (f p.1, p.2) := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih => simp [List.zipIdx_cons, ih]

variable (g : Graph Label)

/-- A constructor supplied with the erased information of its premises
can forget their identifiers as soon as it has combined them. -/
theorem append (i : Nat) (saved : Fin i → Support)
    (exactInputs : ∀ c ∈ g.children i, ∀ e, (saved c).has e ↔ Along g c.val e) (e : Event) :
    (combine (g.label i) ((g.children i).map saved)).has e ↔ Along g i e := by
  rw [combine, folded, positions]
  constructor
  · rintro (own | ⟨p, mem, hit⟩)
    · exact .here own
    obtain ⟨⟨c,j⟩, edge, rfl⟩ := List.mem_map.mp mem
    have occurs : c ∈ g.children i := by
      rw [← List.zipIdx_map_fst 0 (g.children i)]
      exact List.mem_map.mpr ⟨(c,j), edge, rfl⟩
    exact .step edge ((exactInputs _ occurs _).mp hit)
  · intro path
    cases path with
    | here atNode => exact .inl atNode
    | @step _ c j _ edge rest =>
      have occurs : c ∈ g.children i := by
        rw [← List.zipIdx_map_fst 0 (g.children i)]
        exact List.mem_map.mpr ⟨(c,j), edge, rfl⟩
      exact .inr ⟨(_,j), List.mem_map.mpr ⟨(c,j), edge, rfl⟩,
        (exactInputs _ occurs _).mpr rest⟩

theorem exact_paths (i : Nat) (e : Event) :
    (eager g combine i).has e ↔ Along g i e := by
  induction i using Nat.strong_induction_on generalizing e with
  | ind i ih =>
    rw [eager]
    exact append g i (fun c => eager g combine c.val)
      (fun c _ => ih c.val c.isLt) e

theorem from_cache (cache : Cache Support) (sound : Sound g combine cache)
    (i : Nat) (e : Event) :
    (demand g combine i cache).value.has e ↔ Along g i e := by
  rw [demand_exact g combine i cache sound]
  exact exact_paths g i e


/-- Forced definitions are tracked separately from the types and values
of explicit local reads. Weakening may add outer variables, never remove
the old ones. An ordinary typing transport can require fixed definitions
even in the absence of an observation. -/
abbrev Context (A B : Type) := List (A × Option B)

variable {A B : Type} (src dst : Context A B)

def SameDefinitions : Prop :=
  ∀ j : Nat, (src[j]?).bind Prod.snd = (dst[j]?).bind Prod.snd

def SourceAllows (g : Graph Label) (i : Nat) (fixed : Bool) : Prop :=
  src.length ≤ dst.length ∧
  (∀ j, Along g i (.read j) → src[j]? = dst[j]?) ∧
  (fixed ∨ Along g i .observe → SameDefinitions src dst)

def SummaryAllows (s : Support) (fixed : Bool) : Prop :=
  src.length ≤ dst.length ∧
  (∀ j ∈ s.indices, src[j]? = dst[j]?) ∧
  (fixed ∨ s.observed → SameDefinitions src dst)

theorem transport_iff (i : Nat) (fixed : Bool) (cache : Cache Support)
    (sound : Sound g combine cache) :
    SummaryAllows src dst (demand g combine i cache).value fixed ↔
      SourceAllows src dst g i fixed := by
  have explicit (j : Nat) : j ∈ (demand g combine i cache).value.indices ↔
      Along g i (.read j) := from_cache g cache sound i (.read j)
  have forced : (demand g combine i cache).value.observed ↔ Along g i .observe :=
    from_cache g cache sound i .observe
  simp only [SummaryAllows, SourceAllows, explicit, forced]

/-- Positions 0 and 1 cite the same proof at two different depths.
Discarding the second occurrence would lose an outer read. -/
theorem shared_occurrence (n : Nat) :
    let l : Label := ⟨none, fun j => if j = 0 then 0 else 2⟩
    let x := single (some (.read (n+2)))
    (combine l [x,x]).has (.read n) ∧ ¬ (combine l [x]).has (.read n) := by
  simp [combine, List.zipIdx_cons, join_has, single_has, discharge_has, Event.below]

/-- A read of the just-bound variable disappears. The independent
observation remains and can still block reuse under new definitions. -/
theorem hidden_observation :
    let s := discharge (join (single (some (.read 0))) (single (some .observe))) 1
    let a : Context Nat Nat := [(0,some 1)]
    let b : Context Nat Nat := [(0,some 2)]
    s.indices = ∅ ∧ s.observed ∧ ¬ SummaryAllows a b s false := by
  dsimp only
  refine ⟨by simp [discharge, join, single], rfl, ?_⟩
  intro allowed
  have clash := allowed.2.2 (.inr rfl) 0
  simp at clash

/-- Only indices go into the shiftable word. Observation and cache
validity are separate from that payload. -/
def Bits {width : Nat} (word : BitVec width) (support : Support) : Prop :=
  ∀ i, word.getLsbD i ↔ i ∈ support.indices

theorem shift {width : Nat} {w : BitVec width} {s : Support}
    (exactWord : Bits w s) (d : Nat) : Bits (w >>> d) (discharge s d) := by
  intro i
  rw [BitVec.getLsbD_ushiftRight, exactWord, Nat.add_comm]
  exact (discharge_has s d (.read i)).symm

theorem union {width : Nat} {u v : BitVec width} {s t : Support}
    (left : Bits u s) (right : Bits v t) : Bits (u ||| v) (join s t) := by
  intro i
  rw [BitVec.getLsbD_or, Bool.or_eq_true, left, right]
  exact (join_has s t (.read i)).symm

def encode (width : Nat) (xs : List Nat) : BitVec width :=
  xs.foldr (fun i w => ((1 : BitVec width) <<< i) ||| w) 0

theorem test_encode (xs : List Nat) (width i : Nat) :
    (encode width xs).getLsbD i ↔ i < width ∧ i ∈ xs := by
  by_cases inside : i < width
  · induction xs with
    | nil => simp [encode]
    | cons j xs ih =>
      have one : ((1 : BitVec width) <<< j).getLsbD i = decide (i = j) := by
        apply Bool.eq_iff_iff.mpr
        simp [inside]
        omega
      change ((1 : BitVec width) <<< j ||| encode width xs).getLsbD i = true ↔ _
      rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, one]
      simp [inside]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [inside]

/-- Attaching an exact word requires evidence for the entire index set.
In the other direction the word itself supplies the depth bound. -/
theorem fits (s : Support) (w : Nat) :
    (∃ word : BitVec w, Bits word s) ↔ ∀ i ∈ s.indices, i < w := by
  constructor
  · rintro ⟨word, exactWord⟩ i mem
    by_contra outside
    have := (exactWord i).mpr mem
    rw [BitVec.getLsbD_of_ge _ _ (by omega)] at this
    contradiction
  · intro small
    refine ⟨encode w (s.indices.sort (· ≤ ·)), fun i => ?_⟩
    rw [test_encode, Finset.mem_sort]
    exact ⟨And.right, fun h => ⟨small i h,h⟩⟩

/-- Reusing a derivation under an additional inner telescope moves every
local dependency, including those outside the result term. An observation
remains an observation. -/
def weaken (s : Support) (d : Nat) : Support :=
  ⟨s.indices.image (· + d), s.observed⟩

theorem weaken_read (s : Support) (d j : Nat) :
    j ∈ (weaken s d).indices ↔ d ≤ j ∧ j - d ∈ s.indices := by
  simp only [weaken, Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨by omega,by simpa using hi⟩
  · rintro ⟨le,hi⟩
    exact ⟨j-d,hi,by omega⟩

theorem weaken_has (s : Support) (d : Nat) (e : Event) :
    (weaken s d).has (e.below d) ↔ s.has e := by
  cases e with
  | read i => simp [Support.has, Event.below, weaken_read]
  | observe => rfl

theorem discharge_weaken (s : Support) (d : Nat) : discharge (weaken s d) d = s := by
  have indices : (discharge (weaken s d) d).indices = s.indices := by
    ext i
    exact (discharge_has _ d (.read i)).trans (weaken_has s d (.read i))
  exact congrArg (fun js => Support.mk js s.observed) indices

theorem weaken_compose (s : Support) (a b : Nat) :
    weaken (weaken s a) b = weaken s (a + b) := by
  simp [weaken, Finset.image_image, Function.comp_def, Nat.add_assoc]

/-- At every old read position, lookup after weakening still sees exactly
the declaration originally used. This requires the actual suffix. -/
theorem weaken_lookup (s : Support) (extra : Context A B) (j : Nat)
    (visible : j ∈ (weaken s extra.length).indices) :
    (extra ++ src)[j]? = src[j-extra.length]? ∧ j-extra.length ∈ s.indices := by
  obtain ⟨bound,mem⟩ := (weaken_read ..).mp visible
  exact ⟨List.getElem?_append_right bound,mem⟩

/-- Left shift realizes weakening exactly when no dependency overflows.
The width is the number of usable slots, excluding any flag bits. -/
theorem weaken_bits_iff {width : Nat} {w : BitVec width} {s : Support}
    (exactWord : Bits w s) (d : Nat) :
    Bits (w <<< d) (weaken s d) ↔ ∀ i ∈ s.indices, i+d < width := by
  constructor
  · intro shifted i mem
    exact (fits _ _).mp ⟨_,shifted⟩ (i+d) ((weaken_has s d (.read i)).mpr mem)
  · intro small j
    rw [weaken_read]
    by_cases inside : j < width
    · simp [inside]
      intro _
      simpa [show j - d < width by omega] using exactWord (j-d)
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      constructor
      · intro bad; contradiction
      · rintro ⟨le,mem⟩
        have := small _ mem
        omega

theorem weaken_bits {width : Nat} {w : BitVec width} {s : Support}
    (exactWord : Bits w s) (d : Nat) (fitsAll : ∀ i ∈ s.indices, i+d < width) :
    Bits (w <<< d) (weaken s d) := (weaken_bits_iff exactWord d).mpr fitsAll

example : (weaken (single (some (.read 62))) 1).indices = {63} := by decide
example : (weaken (single (some .observe)) 64).observed = true := by decide
example : ¬∃ w : BitVec 64, Bits w (weaken (single (some (.read 63))) 1) := by
  rw [fits]
  simp [weaken,single]

theorem deep (w : Nat) : ¬∃ word : BitVec w, Bits word (single (some (.read w))) := by
  rw [fits]
  simp [single]

end Mettapedia.Machines.Places.DerivationSupport
