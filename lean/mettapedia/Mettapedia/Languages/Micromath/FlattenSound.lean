module

public import Mettapedia.Languages.Micromath.Flatten

/-!
# The flattened instructions derive the flattened claim

A flattening state *agrees* with a kernel state when every fact it records
is in the slot it names, below its next free slot, and the two frontiers
coincide. From such a state, `emit` appends instructions that run in the
kernel semantics (`InstructionSemantics.step`), keep every older slot, and
leave the flattened conclusion of the derivation in the slot that `emit`
returns (`emit_sound`). `restate` then makes that claim the last result
(`restate_sound`). Every run of the back end therefore derives its flattened
claim; the check of each output is no longer what makes it trustworthy.

Flattening is a function of the term once its parts are named (`flat_stable`),
which is what lets a substitution's guard on terms become the kernel's guard
on symbols. A composite term over a symbol that is not yet allocated is never
defined: it is named `0` and the state is flagged (`ok`), and the caller
declines; soundness does not depend on the flag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.Flatten

open Terms

/-- Kernel states. -/
abbrev KState := InstructionSemantics.State

/-- Run emitted instructions in the kernel semantics. -/
def run (ops : List Op) (s : KState) : Option KState :=
  (ops.map Op.toInstruction).foldlM InstructionSemantics.step s

theorem run_append (a b : List Op) (s : KState) :
    run (a ++ b) s = (run a s).bind (run b) := by
  unfold run
  rw [List.map_append, List.foldlM_append]
  cases (a.map Op.toInstruction).foldlM InstructionSemantics.step s <;> rfl

theorem run_single (o : Op) (s : KState) :
    run [o] s = InstructionSemantics.step s o.toInstruction := by
  unfold run
  simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil]
  cases InstructionSemantics.step s o.toInstruction <;> rfl

/-! ## Agreement between a flattening state and a kernel state -/

/-- Every recorded fact is in its slot, below the next free slot, and the
frontiers coincide. -/
structure Agrees (st : State) (s : KState) : Prop where
  frontier : s.frontier = st.frontier
  facts : ∀ {k : Key} {i : Nat}, st.facts[k]? = some i → i < st.nextSlot ∧ s.slot i = k.claim

/-- A later flattening state keeps every name and never reuses a slot. -/
structure Extends (st st' : State) : Prop where
  names : ∀ {k : Symbol × Symbol × Symbol} {n : Symbol}, st.names[k]? = some n → st'.names[k]? = some n
  nextSlot : st.nextSlot ≤ st'.nextSlot

theorem Extends.refl (st : State) : Extends st st := ⟨id, le_refl _⟩

theorem Extends.trans {a b c : State} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  ⟨fun h => h2.names (h1.names h), h1.nextSlot.trans h2.nextSlot⟩

/-- The instructions appended from `st` to `st'` run from `s` to `s'` and keep
every slot below `st.nextSlot`. -/
def Runs (st st' : State) (s s' : KState) : Prop :=
  ∃ new : List Op, st'.ops.toList = st.ops.toList ++ new ∧ run new s = some s' ∧
    ∀ i, i < st.nextSlot → s'.slot i = s.slot i

theorem Runs.refl {st st' : State} (h : st'.ops = st.ops) (s : KState) : Runs st st' s s :=
  ⟨[], by simp [h], rfl, fun _ _ => rfl⟩

theorem Runs.trans {a b c : State} {s1 s2 s3 : KState} (h1 : Runs a b s1 s2) (h2 : Runs b c s2 s3)
    (hn : a.nextSlot ≤ b.nextSlot) : Runs a c s1 s3 := by
  obtain ⟨n1, o1, r1, k1⟩ := h1
  obtain ⟨n2, o2, r2, k2⟩ := h2
  refine ⟨n1 ++ n2, by rw [o2, o1, List.append_assoc], ?_, fun i hi => ?_⟩
  · rw [run_append, r1]
    exact r2
  · rw [k2 i (Nat.lt_of_lt_of_le hi hn), k1 i hi]

/-- One stretch of the back end: it extends the state, runs, and keeps agreement. -/
def Sound (st st' : State) (s : KState) : Prop :=
  Extends st st' ∧ ∃ s', Runs st st' s s' ∧ Agrees st' s'

theorem Sound.refl {st : State} {s : KState} (ag : Agrees st s) : Sound st st s :=
  ⟨Extends.refl st, s, Runs.refl rfl s, ag⟩

/-! ## Definitions and recorded facts -/

theorem define_sound {st : State} {s : KState} (ag : Agrees st s) {f x y : Symbol}
    (fresh : st.names[(f, x, y)]? = none) (hf : f ≤ st.frontier) (hx : x ≤ st.frontier)
    (hy : y ≤ st.frontier) : Sound st (st.define f x y) s := by
  refine ⟨⟨fun {k n} h => ?_, Nat.le_succ _⟩, ?_⟩
  · simp only [State.define]
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i e
      have : (f, x, y) = k := by simpa using e
      subst this
      rw [fresh] at h
      cases h
    · exact h
  · have bound : f ≤ s.frontier ∧ x ≤ s.frontier ∧ y ≤ s.frontier := by
      rw [ag.frontier]; exact ⟨hf, hx, hy⟩
    refine ⟨⟨s.frontier + 1, Function.update s.slot st.nextSlot
      (ModelExtension.definition s.frontier f x y)⟩,
      ⟨[.define (st.frontier + 1) f x y st.nextSlot], ?_, ?_, ?_⟩, ?_⟩
    · simp [State.define]
    · rw [run_single]
      simp [Op.toInstruction, InstructionSemantics.step, bound]
    · intro i hi
      exact Function.update_of_ne (Nat.ne_of_lt hi) _ _
    · refine ⟨by simp [State.define, ag.frontier], fun {k i} h => ?_⟩
      simp only [State.define] at h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i e
        have hk : (st.frontier + 1, f, x, y) = k := by simpa using e
        cases h
        subst hk
        refine ⟨by simp [State.define], ?_⟩
        simp [Key.claim, ModelExtension.definition, ag.frontier]
      · obtain ⟨lt, eq⟩ := ag.facts h
        refine ⟨by simp only [State.define]; omega, ?_⟩
        simp only
        rw [Function.update_of_ne (Nat.ne_of_lt lt)]
        exact eq

theorem record_sound {st : State} {s : KState} (ag : Agrees st s) (k : Key) (mk : Nat → Op)
    (inf : InstructionSemantics.Inference) (hmk : ∀ d, (mk d).toInstruction = .infer inf d)
    (hres : inf.result s.slot = some k.claim) :
    Extends st (record k mk st).2 ∧
      ∃ s', Runs st (record k mk st).2 s s' ∧ Agrees (record k mk st).2 s' ∧
        (record k mk st).1 < (record k mk st).2.nextSlot ∧ s'.slot (record k mk st).1 = k.claim := by
  unfold record
  split
  · rename_i i h
    exact ⟨Extends.refl st, s, Runs.refl rfl s, ag, ag.facts h⟩
  · let st' : State := { st with nextSlot := st.nextSlot + 1, ops := st.ops.push (mk st.nextSlot),
                                 facts := st.facts.insert k st.nextSlot }
    let s' : KState := { s with slot := Function.update s.slot st.nextSlot k.claim }
    have runs : Runs st st' s s' := by
      refine ⟨[mk st.nextSlot], by simp [st'], ?_,
        fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _⟩
      rw [run_single, hmk]
      simp [InstructionSemantics.step, hres, s']
    have agrees : Agrees st' s' := by
      refine ⟨ag.frontier, fun {k' i} h' => ?_⟩
      simp only [st'] at h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i e
        have hk : k = k' := by simpa using e
        cases h'
        subst hk
        exact ⟨by simp [st'], by simp [s']⟩
      · obtain ⟨lt, eq⟩ := ag.facts h'
        refine ⟨by simp only [st']; omega, ?_⟩
        simp only [s']
        rw [Function.update_of_ne (Nat.ne_of_lt lt)]
        exact eq
    exact ⟨⟨id, Nat.le_succ _⟩, s', runs, agrees, by simp, by simp [s']⟩

/-! ## Flattening terms -/

theorem node_sound (a b c : Symbol) {st : State} {s : KState} (ag : Agrees st s) :
    Sound st (node a b c st).2 s := by
  unfold node
  split
  · exact Sound.refl ag
  split
  · exact Sound.refl ag
  split
  · exact Sound.refl ag
  split
  · exact Sound.refl ag
  · rename_i fresh
    split
    · rename_i bound
      exact define_sound ag fresh bound.1 bound.2.1 bound.2.2
    · refine ⟨⟨fun {k n} h => ?_, le_refl _⟩, s, Runs.refl rfl s, ⟨ag.frontier, ag.facts⟩⟩
      simp only
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i e
        have : (a, b, c) = k := by simpa using e
        subst this
        rw [fresh] at h
        cases h
      · exact h

theorem flat_sound : ∀ (t : Term) {st : State} {s : KState}, Agrees st s → Sound st (flat t st).2 s
  | .sym _, _, _, ag => Sound.refl ag
  | .node f x y, st, s, ag => by
    obtain ⟨e1, s1, r1, a1⟩ := flat_sound f ag
    obtain ⟨e2, s2, r2, a2⟩ := flat_sound x a1
    obtain ⟨e3, s3, r3, a3⟩ := flat_sound y a2
    obtain ⟨e4, s4, r4, a4⟩ := node_sound (flat f st).1 (flat x (flat f st).2).1
      (flat y (flat x (flat f st).2).2).1 a3
    exact ⟨e1.trans (e2.trans (e3.trans e4)), s4,
      r1.trans (r2.trans (r3.trans r4 e3.nextSlot) e2.nextSlot) e1.nextSlot, a4⟩

theorem node_names (a b c : Symbol) (st : State) {k : Symbol × Symbol × Symbol} {n : Symbol}
    (h : st.names[k]? = some n) : (node a b c st).2.names[k]? = some n := by
  unfold node
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  · rename_i fresh
    have ne : ¬((a, b, c) == k) = true := by
      intro e
      have : (a, b, c) = k := by simpa using e
      subst this
      rw [fresh] at h
      cases h
    split
    · simp only [State.define]
      rw [Std.HashMap.getElem?_insert, ite_eq_right ne]
      exact h
    · simp only
      rw [Std.HashMap.getElem?_insert, ite_eq_right ne]
      exact h

theorem flat_names : ∀ (t : Term) (st : State) {k : Symbol × Symbol × Symbol} {n : Symbol},
    st.names[k]? = some n → (flat t st).2.names[k]? = some n
  | .sym _, _, _, _, h => h
  | .node f x y, st, _, _, h =>
    node_names _ _ _ _ (flat_names y _ (flat_names x _ (flat_names f st h)))

/-- A name of `st` that `st2` keeps. -/
abbrev Keeps (st st2 : State) : Prop :=
  ∀ {k : Symbol × Symbol × Symbol} {n : Symbol}, st.names[k]? = some n → st2.names[k]? = some n

theorem node_stable (a b c : Symbol) (st st2 : State) (h : Keeps (node a b c st).2 st2) :
    node a b c st2 = ((node a b c st).1, st2) := by
  by_cases h0 : a = 0
  · simp [node, h0]
  by_cases h1 : a = 1
  · simp [node, h1]
  by_cases hi : b = 0 ∧ c = 1
  · simp [node, h0, h1, hi]
  cases hn : st.names[(a, b, c)]? with
  | some n =>
    have : st2.names[(a, b, c)]? = some n := h (by simp [node, h0, h1, hi, hn])
    simp [node, h0, h1, hi, hn, this]
  | none =>
    by_cases hb : a ≤ st.frontier ∧ b ≤ st.frontier ∧ c ≤ st.frontier
    · have : st2.names[(a, b, c)]? = some (st.frontier + 1) :=
        h (by simp [node, h0, h1, hi, hn, hb, State.define])
      simp [node, h0, h1, hi, hn, hb, this]
    · have : st2.names[(a, b, c)]? = some 0 := h (by simp [node, h0, h1, hi, hn, hb])
      simp [node, h0, h1, hi, hn, hb, this]

theorem flat_stable : ∀ (t : Term) {st st2 : State}, Keeps (flat t st).2 st2 →
    flat t st2 = ((flat t st).1, st2)
  | .sym _, _, _, _ => rfl
  | .node f x y, st, st2, h => by
    have h3 : Keeps (flat y (flat x (flat f st).2).2).2 st2 := fun hk => h (node_names _ _ _ _ hk)
    have h2 : Keeps (flat x (flat f st).2).2 st2 := fun hk => h3 (flat_names _ _ hk)
    have h1 : Keeps (flat f st).2 st2 := fun hk => h2 (flat_names _ _ hk)
    simp only [flat]
    rw [flat_stable f h1, flat_stable x h2, flat_stable y h3]
    exact node_stable _ _ _ _ _ h

theorem flatClaim_sound (c : TClaim) {st : State} {s : KState} (ag : Agrees st s) :
    Sound st (flatClaim c st).2 s := by
  obtain ⟨e1, s1, r1, a1⟩ := flat_sound c.out ag
  obtain ⟨e2, s2, r2, a2⟩ := flat_sound c.f a1
  obtain ⟨e3, s3, r3, a3⟩ := flat_sound c.x a2
  obtain ⟨e4, s4, r4, a4⟩ := flat_sound c.y a3
  exact ⟨e1.trans (e2.trans (e3.trans e4)), s4,
    r1.trans (r2.trans (r3.trans r4 e3.nextSlot) e2.nextSlot) e1.nextSlot, a4⟩

theorem flatClaim_names (c : TClaim) (st : State) : Keeps st (flatClaim c st).2 :=
  fun h => flat_names _ _ (flat_names _ _ (flat_names _ _ (flat_names _ _ h)))

/-- A claim is flattened in a state: flattening it again changes nothing. -/
def Flattened (st : State) (c : TClaim) (k : Key) : Prop := flatClaim c st = (k, st)

theorem Flattened.of_parts {st : State} {c : TClaim} {a b x y : Symbol}
    (ha : flat c.out st = (a, st)) (hb : flat c.f st = (b, st)) (hx : flat c.x st = (x, st))
    (hy : flat c.y st = (y, st)) : Flattened st c (a, b, x, y) := by
  unfold Flattened flatClaim
  simp [ha, hb, hx, hy]

/-- Flattening a claim again, in any state that keeps its names, gives its key. -/
theorem flatClaim_stable (c : TClaim) {st st2 : State} (h : Keeps (flatClaim c st).2 st2) :
    Flattened st2 c (flatClaim c st).1 := by
  have h3 : Keeps (flat c.x (flat c.f (flat c.out st).2).2).2 st2 := fun hk => h (flat_names _ _ hk)
  have h2 : Keeps (flat c.f (flat c.out st).2).2 st2 := fun hk => h3 (flat_names _ _ hk)
  have h1 : Keeps (flat c.out st).2 st2 := fun hk => h2 (flat_names _ _ hk)
  unfold Flattened
  simp only [flatClaim, flat_stable c.out h1, flat_stable c.f h2, flat_stable c.x h3, flat_stable c.y h]

theorem Flattened.later {st st2 : State} {c : TClaim} {k : Key} (f : Flattened st c k)
    (h : Keeps st st2) : Flattened st2 c k := by
  have := flatClaim_stable c (st := st) (st2 := st2) (by rw [f]; exact h)
  rwa [f] at this

/-- The components of a flattened claim are its flattened terms. -/
theorem Flattened.parts {st : State} {c : TClaim} {k : Key} (h : Flattened st c k) :
    flat c.out st = (k.1, st) ∧ flat c.f st = (k.2.1, st) ∧ flat c.x st = (k.2.2.1, st) ∧
      flat c.y st = (k.2.2.2, st) := by
  have hk : flatClaim c st = (k, st) := h
  have keep : Keeps (flatClaim c st).2 st := by rw [hk]; exact id
  have i4 : Keeps (flat c.y (flat c.x (flat c.f (flat c.out st).2).2).2).2 st := keep
  have i3 : Keeps (flat c.x (flat c.f (flat c.out st).2).2).2 st := fun e => i4 (flat_names _ _ e)
  have i2 : Keeps (flat c.f (flat c.out st).2).2 st := fun e => i3 (flat_names _ _ e)
  have i1 : Keeps (flat c.out st).2 st := fun e => i2 (flat_names _ _ e)
  have e1 := flat_stable c.out i1
  rw [e1] at i2
  have e2 := flat_stable c.f i2
  rw [e1, e2] at i3
  have e3 := flat_stable c.x i3
  rw [e1, e2, e3] at i4
  have e4 := flat_stable c.y i4
  have key : k = ((flat c.out st).1, (flat c.f st).1, (flat c.x st).1, (flat c.y st).1) := by
    have := congrArg Prod.fst hk
    simp only [flatClaim] at this
    rw [e1] at this
    dsimp only at this
    rw [e2] at this
    dsimp only at this
    rw [e3] at this
    dsimp only at this
    exact this.symm
  subst key
  exact ⟨e1, e2, e3, e4⟩

/-! ## The kernel's substitutions on flattened claims -/

private theorem flat_fst_eq {st : State} {t u : Term} {a b : Symbol} (e : t = u)
    (ht : flat t st = (a, st)) (hu : flat u st = (b, st)) : a = b := by
  subst e
  rw [ht] at hu
  exact (Prod.mk.inj hu).1

private theorem key_eq {k : Key} {a b c d : Symbol} (h1 : k.1 = a) (h2 : k.2.1 = b) (h3 : k.2.2.1 = c)
    (h4 : k.2.2.2 = d) : k = (a, b, c, d) := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem sub1_result {main left right result : TClaim} (g : Guard1 main left right result) {st : State}
    {km kl kr kres k : Key} (fm : Flattened st main km) (fl : Flattened st left kl)
    (fr : Flattened st right kr) (fs : Flattened st result kres)
    (fk : Flattened st ⟨result.out, main.f, left.out, right.out⟩ k) :
    substitute1? km.claim kl.claim kr.claim kres.claim = some k.claim := by
  obtain ⟨m1, m2, m3, m4⟩ := fm.parts
  obtain ⟨l1, l2, l3, l4⟩ := fl.parts
  obtain ⟨r1, r2, r3, r4⟩ := fr.parts
  obtain ⟨s1, s2, s3, s4⟩ := fs.parts
  obtain ⟨k1, k2, k3, k4⟩ := fk.parts
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
  have hg : Substitute1Guard km.claim kl.claim kr.claim kres.claim :=
    ⟨flat_fst_eq g1 l2 m3, flat_fst_eq g2 r2 m4, flat_fst_eq g3 r3 l3, flat_fst_eq g4 r4 l4,
     flat_fst_eq g5 s2 m1, flat_fst_eq g6 s3 l3, flat_fst_eq g7 s4 l4⟩
  have ek : k = (kres.1, km.2.1, kl.1, kr.1) :=
    key_eq (flat_fst_eq rfl k1 s1) (flat_fst_eq rfl k2 m2) (flat_fst_eq rfl k3 l1) (flat_fst_eq rfl k4 r1)
  subst ek
  simp only [substitute1?, hg, ↓reduceIte]
  rfl

theorem sub2_result {main left right result : TClaim} (g : Guard2 main left right result) {st : State}
    {km kl kr kres k : Key} (fm : Flattened st main km) (fl : Flattened st left kl)
    (fr : Flattened st right kr) (fs : Flattened st result kres)
    (fk : Flattened st ⟨result.out, main.out, left.x, left.y⟩ k) :
    substitute2? km.claim kl.claim kr.claim kres.claim = some k.claim := by
  obtain ⟨m1, m2, m3, m4⟩ := fm.parts
  obtain ⟨l1, l2, l3, l4⟩ := fl.parts
  obtain ⟨r1, r2, r3, r4⟩ := fr.parts
  obtain ⟨s1, s2, s3, s4⟩ := fs.parts
  obtain ⟨k1, k2, k3, k4⟩ := fk.parts
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
  have hg : Substitute2Guard km.claim kl.claim kr.claim kres.claim :=
    ⟨flat_fst_eq g1 l2 m3, flat_fst_eq g2 r2 m4, flat_fst_eq g3 r3 l3, flat_fst_eq g4 r4 l4,
     flat_fst_eq g5 s2 m2, flat_fst_eq g6 s3 l1, flat_fst_eq g7 s4 r1⟩
  have ek : k = (kres.1, km.1, kl.2.2.1, kl.2.2.2) :=
    key_eq (flat_fst_eq rfl k1 s1) (flat_fst_eq rfl k2 m1) (flat_fst_eq rfl k3 l3) (flat_fst_eq rfl k4 l4)
  subst ek
  simp only [substitute2?, hg, ↓reduceIte]
  rfl

/-! ## Emitting a derivation -/

variable {base : Facts}

/-- The base facts are in their slots, below the next free slot. -/
def BaseIn (base : Facts) (st : State) (s : KState) : Prop :=
  ∀ {i : Nat} {cl : Claim}, base i = some cl → i < st.nextSlot ∧ s.slot i = cl

theorem BaseIn.later {st st' : State} {s s' : KState} (hb : BaseIn base st s) (e : Extends st st')
    (r : Runs st st' s s') : BaseIn base st' s' := by
  intro i cl h
  obtain ⟨lt, eq⟩ := hb h
  obtain ⟨_, _, _, keep⟩ := r
  exact ⟨Nat.lt_of_lt_of_le lt e.nextSlot, (keep i lt).trans eq⟩

theorem Runs.keeps {st st' : State} {s s' : KState} (r : Runs st st' s s') {i : Nat}
    (hi : i < st.nextSlot) : s'.slot i = s.slot i := by
  obtain ⟨_, _, _, keep⟩ := r
  exact keep i hi

/-- What `emit` establishes. -/
def Emitted (st st' : State) (s : KState) (c : TClaim) (slot : Nat) : Prop :=
  Extends st st' ∧ ∃ s', Runs st st' s s' ∧ Agrees st' s' ∧
    ∃ k, Flattened st' c k ∧ slot < st'.nextSlot ∧ s'.slot slot = k.claim

/-- A fact recorded after flattening its claim. -/
private theorem emitted_record {c : TClaim} {st stK st' : State} {s : KState} {slot : Nat}
    (sK : Sound st stK s) {k : Key} (fk : Flattened stK c k) (mk : Nat → Op)
    (inf : InstructionSemantics.Inference) (hmk : ∀ d, (mk d).toInstruction = .infer inf d)
    (hres : ∀ s1 : KState, Agrees stK s1 → inf.result s1.slot = some k.claim)
    (hr : record k mk stK = (slot, st')) : Emitted st st' s c slot := by
  obtain ⟨eK, s1, r1, a1⟩ := sK
  obtain ⟨eR, s2, r2, a2, lt, eq⟩ := record_sound a1 k mk inf hmk (hres s1 a1)
  rw [hr] at eR r2 a2 lt eq
  exact ⟨eK.trans eR, s2, r1.trans r2 eK.nextSlot, a2, k, fk.later eR.names, lt, eq⟩

theorem emit_sound {c : TClaim} (d : TDeriv base c) {st : State} {s : KState}
    (ag : Agrees st s) (hb : BaseIn base st s) {slot : Nat} {st' : State}
    (h : emit d st = .ok (slot, st')) : Emitted st st' s c slot := by
  induction d generalizing st s slot st' with
  | @fact cl i hi =>
    simp only [emit] at h
    cases h
    obtain ⟨lt, eq⟩ := hb hi
    refine ⟨Extends.refl st, s, Runs.refl rfl s, ag, (cl.out, cl.f, cl.x, cl.y), rfl, lt, ?_⟩
    rw [eq]
    rfl
  | proj1 a b =>
    simp only [emit] at h
    generalize hr : record _ _ _ = r at h
    cases h
    obtain ⟨eA, sa, rA, aA⟩ := flat_sound a ag
    obtain ⟨eB, sb, rB, aB⟩ := flat_sound b aA
    exact emitted_record ⟨eA.trans eB, sb, rA.trans rB eA.nextSlot, aB⟩
      (Flattened.of_parts (flat_stable a (fun e => flat_names _ _ e)) rfl
        (flat_stable a (fun e => flat_names _ _ e)) (flat_stable b id))
      _ (.proj1 (flat a st).1 (flat b (flat a st).2).1) (fun _ => rfl) (fun _ _ => rfl) hr
  | proj2 a b =>
    simp only [emit] at h
    generalize hr : record _ _ _ = r at h
    cases h
    obtain ⟨eA, sa, rA, aA⟩ := flat_sound a ag
    obtain ⟨eB, sb, rB, aB⟩ := flat_sound b aA
    exact emitted_record ⟨eA.trans eB, sb, rA.trans rB eA.nextSlot, aB⟩
      (Flattened.of_parts (flat_stable b id) rfl (flat_stable a (fun e => flat_names _ _ e)) (flat_stable b id))
      _ (.proj2 (flat a st).1 (flat b (flat a st).2).1) (fun _ => rfl) (fun _ _ => rfl) hr
  | refl a =>
    simp only [emit] at h
    generalize hr : record _ _ _ = r at h
    cases h
    exact emitted_record (flat_sound a ag) (Flattened.of_parts (flat_stable a id) (flat_stable a id) rfl rfl)
      _ (.refl (flat a st).1) (fun _ => rfl) (fun _ _ => rfl) hr
  | define f x y =>
    simp only [emit] at h
    have sK := flatClaim_sound ⟨.node f x y, f, x, y⟩ ag
    have fK := flatClaim_stable ⟨.node f x y, f, x, y⟩ (st := st)
      (st2 := (flatClaim ⟨.node f x y, f, x, y⟩ st).2) id
    generalize flatClaim ⟨.node f x y, f, x, y⟩ st = K at h sK fK
    obtain ⟨k, stK⟩ := K
    obtain ⟨pn, pf, px, py⟩ := fK.parts
    have hnode : node k.2.1 k.2.2.1 k.2.2.2 stK = (k.1, stK) := by
      simp only [flat, pf, px, py] at pn
      exact pn
    split at h
    · rename_i i hi
      cases h
      obtain ⟨eK, s1, r1, a1⟩ := sK
      obtain ⟨lt, eq⟩ := a1.facts hi
      exact ⟨eK, s1, r1, a1, k, fK, lt, eq⟩
    · split at h
      · rename_i h0
        dsimp only at h0
        generalize hr : record _ _ _ = r at h
        cases h
        refine emitted_record sK fK _ (.proj1 k.2.2.1 k.2.2.2) (fun _ => rfl) (fun _ _ => ?_) hr
        have e : k.2.2.1 = k.1 := by
          simp only [node, h0, ↓reduceIte] at hnode
          exact (Prod.mk.inj hnode).1
        obtain ⟨k1, k2, k3, k4⟩ := k
        simp only at h0 e
        subst h0 e
        rfl
      · split at h
        · rename_i h0 h1
          dsimp only at h0 h1
          generalize hr : record _ _ _ = r at h
          cases h
          refine emitted_record sK fK _ (.proj2 k.2.2.1 k.2.2.2) (fun _ => rfl) (fun _ _ => ?_) hr
          have e : k.2.2.2 = k.1 := by
            simp only [node, h1, ↓reduceIte] at hnode
            exact (Prod.mk.inj hnode).1
          obtain ⟨k1, k2, k3, k4⟩ := k
          simp only at h1 e
          subst h1 e
          rfl
        · split at h
          · rename_i h0 h1 h2
            dsimp only at h0 h1 h2
            generalize hr : record _ _ _ = r at h
            cases h
            refine emitted_record sK fK _ (.refl k.2.1) (fun _ => rfl) (fun _ _ => ?_) hr
            have e : k.2.1 = k.1 := by
              simp only [node, h0, h1, h2, ↓reduceIte] at hnode
              exact (Prod.mk.inj hnode).1
            obtain ⟨k1, k2, k3, k4⟩ := k
            simp only at h2 e
            obtain ⟨h3, h4⟩ := h2
            subst h3 h4 e
            rfl
          · cases h
  | @sub1 main left right result pm pl pr ps g ihm ihl ihr ihs =>
    simp only [emit] at h
    have sK := flatClaim_sound ⟨result.out, main.f, left.out, right.out⟩ ag
    have fK := flatClaim_stable ⟨result.out, main.f, left.out, right.out⟩ (st := st)
      (st2 := (flatClaim ⟨result.out, main.f, left.out, right.out⟩ st).2) id
    generalize flatClaim ⟨result.out, main.f, left.out, right.out⟩ st = K at h sK fK
    obtain ⟨k, stK⟩ := K
    obtain ⟨eK, sK1, rK, aK⟩ := sK
    split at h
    · rename_i i hi
      cases h
      obtain ⟨lt, eq⟩ := aK.facts hi
      exact ⟨eK, sK1, rK, aK, k, fK, lt, eq⟩
    · split at h
      · cases h
      · rename_i i st1 h1
        split at h
        · cases h
        · rename_i j st2 h2
          split at h
          · cases h
          · rename_i l st3 h3
            split at h
            · cases h
            · rename_i n st4 h4
              generalize hr : record _ _ _ = r at h
              cases h
              have bK : BaseIn base stK sK1 := hb.later eK rK
              obtain ⟨e1, s1, r1, a1, km, fm, lt1, eq1⟩ := ihm aK bK h1
              have b1 : BaseIn base st1 s1 := bK.later e1 r1
              obtain ⟨e2, s2, r2, a2, kl, fl, lt2, eq2⟩ := ihl a1 b1 h2
              have b2 : BaseIn base st2 s2 := b1.later e2 r2
              obtain ⟨e3, s3, r3, a3, kr, fr, lt3, eq3⟩ := ihr a2 b2 h3
              have b3 : BaseIn base st3 s3 := b2.later e3 r3
              obtain ⟨e4, s4, r4, a4, ks, fs, lt4, eq4⟩ := ihs a3 b3 h4
              have q1 : s4.slot i = km.claim := by
                rw [r4.keeps (Nat.lt_of_lt_of_le lt1 (e2.trans e3).nextSlot),
                  r3.keeps (Nat.lt_of_lt_of_le lt1 e2.nextSlot), r2.keeps lt1, eq1]
              have q2 : s4.slot j = kl.claim := by
                rw [r4.keeps (Nat.lt_of_lt_of_le lt2 e3.nextSlot), r3.keeps lt2, eq2]
              have q3 : s4.slot l = kr.claim := by rw [r4.keeps lt3, eq3]
              have res : substitute1? (s4.slot i) (s4.slot j) (s4.slot l) (s4.slot n) = some k.claim := by
                rw [q1, q2, q3, eq4]
                exact sub1_result g (fm.later (e2.trans (e3.trans e4)).names) (fl.later (e3.trans e4).names)
                  (fr.later e4.names) fs (fK.later (e1.trans (e2.trans (e3.trans e4))).names)
              obtain ⟨eR, s5, r5, a5, lt5, eq5⟩ :=
                record_sound a4 k (Op.sub1 i j l n) (.subst1 i j l n) (fun _ => rfl) res
              rw [hr] at eR r5 a5 lt5 eq5
              refine ⟨eK.trans (e1.trans (e2.trans (e3.trans (e4.trans eR)))), s5, ?_, a5, k,
                fK.later (e1.trans (e2.trans (e3.trans (e4.trans eR)))).names, lt5, eq5⟩
              exact rK.trans (r1.trans (r2.trans (r3.trans (r4.trans r5 e4.nextSlot) e3.nextSlot)
                e2.nextSlot) e1.nextSlot) eK.nextSlot
  | @sub2 main left right result pm pl pr ps g ihm ihl ihr ihs =>
    simp only [emit] at h
    have sK := flatClaim_sound ⟨result.out, main.out, left.x, left.y⟩ ag
    have fK := flatClaim_stable ⟨result.out, main.out, left.x, left.y⟩ (st := st)
      (st2 := (flatClaim ⟨result.out, main.out, left.x, left.y⟩ st).2) id
    generalize flatClaim ⟨result.out, main.out, left.x, left.y⟩ st = K at h sK fK
    obtain ⟨k, stK⟩ := K
    obtain ⟨eK, sK1, rK, aK⟩ := sK
    split at h
    · rename_i i hi
      cases h
      obtain ⟨lt, eq⟩ := aK.facts hi
      exact ⟨eK, sK1, rK, aK, k, fK, lt, eq⟩
    · split at h
      · cases h
      · rename_i i st1 h1
        split at h
        · cases h
        · rename_i j st2 h2
          split at h
          · cases h
          · rename_i l st3 h3
            split at h
            · cases h
            · rename_i n st4 h4
              generalize hr : record _ _ _ = r at h
              cases h
              have bK : BaseIn base stK sK1 := hb.later eK rK
              obtain ⟨e1, s1, r1, a1, km, fm, lt1, eq1⟩ := ihm aK bK h1
              have b1 : BaseIn base st1 s1 := bK.later e1 r1
              obtain ⟨e2, s2, r2, a2, kl, fl, lt2, eq2⟩ := ihl a1 b1 h2
              have b2 : BaseIn base st2 s2 := b1.later e2 r2
              obtain ⟨e3, s3, r3, a3, kr, fr, lt3, eq3⟩ := ihr a2 b2 h3
              have b3 : BaseIn base st3 s3 := b2.later e3 r3
              obtain ⟨e4, s4, r4, a4, ks, fs, lt4, eq4⟩ := ihs a3 b3 h4
              have q1 : s4.slot i = km.claim := by
                rw [r4.keeps (Nat.lt_of_lt_of_le lt1 (e2.trans e3).nextSlot),
                  r3.keeps (Nat.lt_of_lt_of_le lt1 e2.nextSlot), r2.keeps lt1, eq1]
              have q2 : s4.slot j = kl.claim := by
                rw [r4.keeps (Nat.lt_of_lt_of_le lt2 e3.nextSlot), r3.keeps lt2, eq2]
              have q3 : s4.slot l = kr.claim := by rw [r4.keeps lt3, eq3]
              have res : substitute2? (s4.slot i) (s4.slot j) (s4.slot l) (s4.slot n) = some k.claim := by
                rw [q1, q2, q3, eq4]
                exact sub2_result g (fm.later (e2.trans (e3.trans e4)).names) (fl.later (e3.trans e4).names)
                  (fr.later e4.names) fs (fK.later (e1.trans (e2.trans (e3.trans e4))).names)
              obtain ⟨eR, s5, r5, a5, lt5, eq5⟩ :=
                record_sound a4 k (Op.sub2 i j l n) (.subst2 i j l n) (fun _ => rfl) res
              rw [hr] at eR r5 a5 lt5 eq5
              refine ⟨eK.trans (e1.trans (e2.trans (e3.trans (e4.trans eR)))), s5, ?_, a5, k,
                fK.later (e1.trans (e2.trans (e3.trans (e4.trans eR)))).names, lt5, eq5⟩
              exact rK.trans (r1.trans (r2.trans (r3.trans (r4.trans r5 e4.nextSlot) e3.nextSlot)
                e2.nextSlot) e1.nextSlot) eK.nextSlot

/-! ## The last result -/

/-- `restate` appends four instructions after which the claim in `slot` is the
last result, in slot `st.nextSlot + 3`. -/
theorem restate_sound {st : State} {s : KState} {slot : Nat} {c : Claim} (hslot : slot < st.nextSlot)
    (hc : s.slot slot = c) :
    ∃ s', Runs st (restate slot c st) s s' ∧ s'.slot (st.nextSlot + 3) = c := by
  obtain ⟨out, f, x, y⟩ := c
  let u := st.nextSlot
  let t0 := Function.update s.slot u (reflexivity x)
  let t1 := Function.update t0 (u+1) (reflexivity y)
  let t2 := Function.update t1 (u+2) (reflexivity out)
  have m : t2 slot = ⟨out, f, x, y⟩ := by
    simp only [t2, t1, t0]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hc]
  have r : run [.refl x u, .refl y (u+1), .refl out (u+2), .sub1 slot u (u+1) (u+2) (u+3)] s =
      some { s with slot := Function.update t2 (u+3) ⟨out, f, x, y⟩ } := by
    have g : substitute1? (t2 slot) (t2 u) (t2 (u+1)) (t2 (u+2)) = some ⟨out, f, x, y⟩ := by
      rw [m]
      simp [t2, t1, t0, substitute1?, Substitute1Guard, reflexivity]
    simp [run, Op.toInstruction, InstructionSemantics.step, InstructionSemantics.Inference.result, t0, t1, t2]
    exact ⟨_, by simpa [t0, t1, t2] using g, rfl⟩
  refine ⟨_, ⟨[.refl x u, .refl y (u+1), .refl out (u+2), .sub1 slot u (u+1) (u+2) (u+3)],
    by simp [restate, u], r, fun i hi => ?_⟩, by simp [u]⟩
  simp only [t2, t1, t0]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-! ## What the emitted claim means -/

/-- From a valid kernel state, the instructions `emit` appends keep validity:
the claim in the returned slot holds in an interpretation that agrees with
the old one on every old symbol. -/
theorem emit_holds {D : Type} {c : TClaim} (d : TDeriv base c) {st : State} {s : KState}
    {interp : Assignment D} (v : InstructionSemantics.Valid s interp) (ag : Agrees st s)
    (hb : BaseIn base st s) {slot : Nat} {st' : State} (h : emit d st = .ok (slot, st')) :
    ∃ k, Flattened st' c k ∧ ∃ final : Assignment D, ModelExtension.AgreesThrough s.frontier interp final ∧
      Holds final k.claim := by
  obtain ⟨_, s', ⟨new, _, r, _⟩, _, k, fk, _, eq⟩ := emit_sound d ag hb h
  obtain ⟨final, agree, valid⟩ := InstructionSemantics.run_extends (fun _ => fun a _ => a)
    (new.map Op.toInstruction) v r
  refine ⟨k, fk, final, agree, ?_⟩
  have := valid.slots _ ⟨slot, rfl⟩ final (fun _ _ => rfl)
  rwa [eq] at this

/-! ## Totality over allocated symbols -/

/-- Every symbol of a term is at most `n`. -/
def Allocated (n : Nat) : Term → Prop
  | .sym s => s ≤ n
  | .node f x y => Allocated n f ∧ Allocated n x ∧ Allocated n y

theorem Allocated.mono {n m : Nat} (h : n ≤ m) : ∀ {t : Term}, Allocated n t → Allocated m t
  | .sym _, a => Nat.le_trans a h
  | .node _ _ _, ⟨a, b, c⟩ => ⟨a.mono h, b.mono h, c.mono h⟩

/-- Every term of a derivation is over symbols at most `n`. -/
def DAllocated (n : Nat) : {c : TClaim} → TDeriv base c → Prop
  | _, @TDeriv.fact _ c _ _ => c.out ≤ n ∧ c.f ≤ n ∧ c.x ≤ n ∧ c.y ≤ n
  | _, .proj1 a b => Allocated n a ∧ Allocated n b
  | _, .proj2 a b => Allocated n a ∧ Allocated n b
  | _, .refl a => Allocated n a
  | _, .define f x y => Allocated n f ∧ Allocated n x ∧ Allocated n y
  | _, .sub1 pm pl pr ps _ => DAllocated n pm ∧ DAllocated n pl ∧ DAllocated n pr ∧ DAllocated n ps
  | _, .sub2 pm pl pr ps _ => DAllocated n pm ∧ DAllocated n pl ∧ DAllocated n pr ∧ DAllocated n ps

/-- Every name is allocated and its definition is a recorded fact. -/
structure Named (st : State) : Prop where
  bounded : ∀ {k : Symbol × Symbol × Symbol} {n : Symbol}, st.names[k]? = some n → n ≤ st.frontier
  defined : ∀ {f x y n : Symbol}, st.names[(f, x, y)]? = some n → ∃ i, st.facts[(n, f, x, y)]? = some i

theorem define_named {st : State} (nm : Named st) (f x y : Symbol) : Named (st.define f x y) := by
  refine ⟨fun {k n} h => ?_, fun {f' x' y' n} h => ?_⟩
  · simp only [State.define] at h ⊢
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · cases h; exact le_refl _
    · exact Nat.le_succ_of_le (nm.bounded h)
  · simp only [State.define] at h ⊢
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i e
      have hk : (f, x, y) = (f', x', y') := by simpa using e
      cases h
      cases hk
      exact ⟨st.nextSlot, by simp⟩
    · obtain ⟨i, hi⟩ := nm.defined h
      rw [Std.HashMap.getElem?_insert]
      split
      · exact ⟨st.nextSlot, rfl⟩
      · exact ⟨i, hi⟩

/-- On allocated parts, `node` never takes the fallback: it keeps `Named` and
returns an allocated symbol. -/
theorem node_total {a b c : Symbol} {st : State} (nm : Named st) (ha : a ≤ st.frontier)
    (hb : b ≤ st.frontier) (hc : c ≤ st.frontier) :
    Named (node a b c st).2 ∧ (node a b c st).1 ≤ (node a b c st).2.frontier ∧
      st.frontier ≤ (node a b c st).2.frontier := by
  unfold node
  split
  · exact ⟨nm, hb, le_refl _⟩
  split
  · exact ⟨nm, hc, le_refl _⟩
  split
  · exact ⟨nm, ha, le_refl _⟩
  split
  · rename_i n hn
    exact ⟨nm, nm.bounded hn, le_refl _⟩
  · rw [ite_eq_left ⟨ha, hb, hc⟩]
    exact ⟨define_named nm a b c, le_refl _, Nat.le_succ _⟩

theorem flat_total : ∀ (t : Term) {st : State}, Named st → Allocated st.frontier t →
    Named (flat t st).2 ∧ (flat t st).1 ≤ (flat t st).2.frontier ∧ st.frontier ≤ (flat t st).2.frontier
  | .sym _, _, nm, h => ⟨nm, h, le_refl _⟩
  | .node f x y, st, nm, ⟨hf, hx, hy⟩ => by
    obtain ⟨n1, b1, m1⟩ := flat_total f nm hf
    obtain ⟨n2, b2, m2⟩ := flat_total x n1 (hx.mono m1)
    obtain ⟨n3, b3, m3⟩ := flat_total y n2 (hy.mono (m1.trans m2))
    obtain ⟨n4, b4, m4⟩ := node_total n3 (b1.trans (m2.trans m3)) (b2.trans m3) b3
    exact ⟨n4, b4, m1.trans (m2.trans (m3.trans m4))⟩

theorem record_named {st : State} (nm : Named st) (k : Key) (mk : Nat → Op) :
    Named (record k mk st).2 ∧ (record k mk st).2.frontier = st.frontier := by
  unfold record
  split
  · exact ⟨nm, rfl⟩
  · refine ⟨⟨fun h => nm.bounded h, fun {f x y n} h => ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := nm.defined h
    simp only
    rw [Std.HashMap.getElem?_insert]
    split
    · exact ⟨st.nextSlot, rfl⟩
    · exact ⟨i, hi⟩

theorem flatClaim_total (c : TClaim) {st : State} (nm : Named st)
    (h : Allocated st.frontier c.out ∧ Allocated st.frontier c.f ∧ Allocated st.frontier c.x ∧
      Allocated st.frontier c.y) :
    Named (flatClaim c st).2 ∧ st.frontier ≤ (flatClaim c st).2.frontier := by
  obtain ⟨ho, hf, hx, hy⟩ := h
  obtain ⟨n1, _, m1⟩ := flat_total c.out nm ho
  obtain ⟨n2, _, m2⟩ := flat_total c.f n1 (hf.mono m1)
  obtain ⟨n3, _, m3⟩ := flat_total c.x n2 (hx.mono (m1.trans m2))
  obtain ⟨n4, _, m4⟩ := flat_total c.y n3 (hy.mono (m1.trans (m2.trans m3)))
  exact ⟨n4, m1.trans (m2.trans (m3.trans m4))⟩

/-- The claims of an allocated derivation are allocated (the projections `X`
and `Y` are the symbols `0` and `1`). -/
theorem DAllocated.claim {n : Nat} (hn : 1 ≤ n) : ∀ {c : TClaim} (d : TDeriv base c), DAllocated n d →
    Allocated n c.out ∧ Allocated n c.f ∧ Allocated n c.x ∧ Allocated n c.y
  | _, .fact _ _, h => by
    simp only [DAllocated] at h
    exact h
  | _, .proj1 _ _, h => by
    simp only [DAllocated] at h
    exact ⟨h.1, Nat.zero_le _, h.1, h.2⟩
  | _, .proj2 _ _, h => by
    simp only [DAllocated] at h
    exact ⟨h.2, hn, h.1, h.2⟩
  | _, .refl _, h => by
    simp only [DAllocated] at h
    exact ⟨h, h, Nat.zero_le _, hn⟩
  | _, .define _ _ _, h => by
    simp only [DAllocated] at h
    exact ⟨h, h.1, h.2.1, h.2.2⟩
  | _, .sub1 pm pl pr ps _, h => by
    simp only [DAllocated] at h
    obtain ⟨hm, hl, hr, hs⟩ := h
    exact ⟨(DAllocated.claim hn ps hs).1, (DAllocated.claim hn pm hm).2.1, (DAllocated.claim hn pl hl).1,
      (DAllocated.claim hn pr hr).1⟩
  | _, .sub2 pm pl pr ps _, h => by
    simp only [DAllocated] at h
    obtain ⟨hm, hl, hr, hs⟩ := h
    exact ⟨(DAllocated.claim hn ps hs).1, (DAllocated.claim hn pm hm).1, (DAllocated.claim hn pl hl).2.2.1,
      (DAllocated.claim hn pl hl).2.2.2⟩

theorem DAllocated.mono {n m : Nat} (h : n ≤ m) : ∀ {c : TClaim} {d : TDeriv base c},
    DAllocated n d → DAllocated m d
  | _, .fact _ _, a => by
    simp only [DAllocated] at a ⊢
    exact ⟨a.1.trans h, a.2.1.trans h, a.2.2.1.trans h, a.2.2.2.trans h⟩
  | _, .proj1 _ _, a => by
    simp only [DAllocated] at a ⊢
    exact ⟨a.1.mono h, a.2.mono h⟩
  | _, .proj2 _ _, a => by
    simp only [DAllocated] at a ⊢
    exact ⟨a.1.mono h, a.2.mono h⟩
  | _, .refl _, a => by
    simp only [DAllocated] at a ⊢
    exact a.mono h
  | _, .define _ _ _, a => by
    simp only [DAllocated] at a ⊢
    exact ⟨a.1.mono h, a.2.1.mono h, a.2.2.mono h⟩
  | _, .sub1 _ _ _ _ _, a => by
    simp only [DAllocated] at a ⊢
    exact ⟨DAllocated.mono h a.1, DAllocated.mono h a.2.1, DAllocated.mono h a.2.2.1, DAllocated.mono h a.2.2.2⟩
  | _, .sub2 _ _ _ _ _, a => by
    simp only [DAllocated] at a ⊢
    exact ⟨DAllocated.mono h a.1, DAllocated.mono h a.2.1, DAllocated.mono h a.2.2.1, DAllocated.mono h a.2.2.2⟩

/-- In a named state, the flattened definition of a composite is a recorded
fact unless a kernel identity reduces it. -/
private theorem define_found {st : State} (nm : Named st) {k : Key}
    (hnode : node k.2.1 k.2.2.1 k.2.2.2 st = (k.1, st)) (h0 : ¬k.2.1 = 0) (h1 : ¬k.2.1 = 1)
    (h2 : ¬(k.2.2.1 = 0 ∧ k.2.2.2 = 1)) : ∃ i, st.facts[k]? = some i := by
  simp only [node, h0, h1, h2, ↓reduceIte] at hnode
  split at hnode
  · rename_i n hn
    obtain ⟨rfl, -⟩ := Prod.mk.inj hnode
    exact nm.defined hn
  · split at hnode
    · have := congrArg (fun t : Symbol × State => t.2.frontier) hnode
      simp [State.define] at this
    · rename_i hn _
      have := congrArg (fun t : Symbol × State => t.2.names[(k.2.1, k.2.2.1, k.2.2.2)]?) hnode
      simp [hn] at this

/-- `emit` is total on derivations over allocated symbols: from a named state
it never fails, and the state stays named. -/
theorem emit_total {c : TClaim} (d : TDeriv base c) {st : State} (nm : Named st)
    (hn : 1 ≤ st.frontier) (hd : DAllocated st.frontier d) :
    ∃ slot st', emit d st = .ok (slot, st') ∧ Named st' ∧ st.frontier ≤ st'.frontier := by
  induction d generalizing st with
  | fact i hi => exact ⟨i, st, rfl, nm, le_refl _⟩
  | proj1 a b =>
    simp only [DAllocated] at hd
    obtain ⟨n1, _, m1⟩ := flat_total a nm hd.1
    obtain ⟨n2, _, m2⟩ := flat_total b n1 (hd.2.mono m1)
    obtain ⟨n3, e3⟩ := record_named n2 ((flat a st).1, 0, (flat a st).1, (flat b (flat a st).2).1)
      (.proj1 (flat a st).1 (flat b (flat a st).2).1)
    refine ⟨(record ((flat a st).1, 0, (flat a st).1, (flat b (flat a st).2).1)
      (.proj1 (flat a st).1 (flat b (flat a st).2).1) (flat b (flat a st).2).2).1,
      (record ((flat a st).1, 0, (flat a st).1, (flat b (flat a st).2).1)
      (.proj1 (flat a st).1 (flat b (flat a st).2).1) (flat b (flat a st).2).2).2, rfl, n3, ?_⟩
    rw [e3]
    exact m1.trans m2
  | proj2 a b =>
    simp only [DAllocated] at hd
    obtain ⟨n1, _, m1⟩ := flat_total a nm hd.1
    obtain ⟨n2, _, m2⟩ := flat_total b n1 (hd.2.mono m1)
    obtain ⟨n3, e3⟩ := record_named n2 ((flat b (flat a st).2).1, 1, (flat a st).1, (flat b (flat a st).2).1)
      (.proj2 (flat a st).1 (flat b (flat a st).2).1)
    refine ⟨(record ((flat b (flat a st).2).1, 1, (flat a st).1, (flat b (flat a st).2).1)
      (.proj2 (flat a st).1 (flat b (flat a st).2).1) (flat b (flat a st).2).2).1,
      (record ((flat b (flat a st).2).1, 1, (flat a st).1, (flat b (flat a st).2).1)
      (.proj2 (flat a st).1 (flat b (flat a st).2).1) (flat b (flat a st).2).2).2, rfl, n3, ?_⟩
    rw [e3]
    exact m1.trans m2
  | refl a =>
    simp only [DAllocated] at hd
    obtain ⟨n1, _, m1⟩ := flat_total a nm hd
    obtain ⟨n3, e3⟩ := record_named n1 ((flat a st).1, (flat a st).1, 0, 1) (.refl (flat a st).1)
    refine ⟨(record ((flat a st).1, (flat a st).1, 0, 1) (.refl (flat a st).1) (flat a st).2).1,
      (record ((flat a st).1, (flat a st).1, 0, 1) (.refl (flat a st).1) (flat a st).2).2, rfl, n3, ?_⟩
    rw [e3]
    exact m1
  | define f x y =>
    simp only [DAllocated] at hd
    obtain ⟨nK, mK⟩ := flatClaim_total ⟨.node f x y, f, x, y⟩ nm ⟨hd, hd.1, hd.2.1, hd.2.2⟩
    have fK := flatClaim_stable ⟨.node f x y, f, x, y⟩ (st := st)
      (st2 := (flatClaim ⟨.node f x y, f, x, y⟩ st).2) id
    simp only [emit]
    generalize flatClaim ⟨.node f x y, f, x, y⟩ st = K at nK mK fK ⊢
    obtain ⟨k, stK⟩ := K
    obtain ⟨pn, pf, px, py⟩ := fK.parts
    have hnode : node k.2.1 k.2.2.1 k.2.2.2 stK = (k.1, stK) := by
      simp only [flat, pf, px, py] at pn
      exact pn
    dsimp only
    split
    · rename_i i _
      exact ⟨i, stK, rfl, nK, mK⟩
    · rename_i hnone
      by_cases h0 : k.2.1 = 0
      · obtain ⟨n3, e3⟩ := record_named nK k (.proj1 k.2.2.1 k.2.2.2)
        exact ⟨(record k (.proj1 k.2.2.1 k.2.2.2) stK).1, (record k (.proj1 k.2.2.1 k.2.2.2) stK).2,
          by simp [h0], n3, by rw [e3]; exact mK⟩
      by_cases h1 : k.2.1 = 1
      · obtain ⟨n3, e3⟩ := record_named nK k (.proj2 k.2.2.1 k.2.2.2)
        exact ⟨(record k (.proj2 k.2.2.1 k.2.2.2) stK).1, (record k (.proj2 k.2.2.1 k.2.2.2) stK).2,
          by simp [h1], n3, by rw [e3]; exact mK⟩
      by_cases h2 : k.2.2.1 = 0 ∧ k.2.2.2 = 1
      · obtain ⟨n3, e3⟩ := record_named nK k (.refl k.2.1)
        exact ⟨(record k (.refl k.2.1) stK).1, (record k (.refl k.2.1) stK).2,
          by simp [h0, h1, h2], n3, by rw [e3]; exact mK⟩
      obtain ⟨i, hi⟩ := define_found nK hnode h0 h1 h2
      rw [hi] at hnone
      cases hnone
  | @sub1 main left right result pm pl pr ps g ihm ihl ihr ihs =>
    simp only [DAllocated] at hd
    obtain ⟨hm, hl, hr, hs⟩ := hd
    have cm := DAllocated.claim hn pm hm
    have cl := DAllocated.claim hn pl hl
    have cr := DAllocated.claim hn pr hr
    have cs := DAllocated.claim hn ps hs
    obtain ⟨nK, mK⟩ := flatClaim_total ⟨result.out, main.f, left.out, right.out⟩ nm ⟨cs.1, cm.2.1, cl.1, cr.1⟩
    simp only [emit]
    generalize flatClaim ⟨result.out, main.f, left.out, right.out⟩ st = K at nK mK ⊢
    obtain ⟨k, stK⟩ := K
    dsimp only
    split
    · rename_i i _
      exact ⟨i, stK, rfl, nK, mK⟩
    · obtain ⟨i, st1, h1, n1, m1⟩ := ihm nK (hn.trans mK) (hm.mono mK)
      obtain ⟨j, st2, h2, n2, m2⟩ := ihl n1 (hn.trans (mK.trans m1)) (hl.mono (mK.trans m1))
      obtain ⟨l, st3, h3, n3, m3⟩ := ihr n2 (hn.trans (mK.trans (m1.trans m2))) (hr.mono (mK.trans (m1.trans m2)))
      obtain ⟨n, st4, h4, n4, m4⟩ := ihs n3 (hn.trans (mK.trans (m1.trans (m2.trans m3))))
        (hs.mono (mK.trans (m1.trans (m2.trans m3))))
      obtain ⟨n5, e5⟩ := record_named n4 k (.sub1 i j l n)
      refine ⟨_, _, by rw [h1]; simp only; rw [h2]; simp only; rw [h3]; simp only; rw [h4], n5, ?_⟩
      rw [e5]
      exact mK.trans (m1.trans (m2.trans (m3.trans m4)))
  | @sub2 main left right result pm pl pr ps g ihm ihl ihr ihs =>
    simp only [DAllocated] at hd
    obtain ⟨hm, hl, hr, hs⟩ := hd
    have cm := DAllocated.claim hn pm hm
    have cl := DAllocated.claim hn pl hl
    have cs := DAllocated.claim hn ps hs
    obtain ⟨nK, mK⟩ := flatClaim_total ⟨result.out, main.out, left.x, left.y⟩ nm ⟨cs.1, cm.1, cl.2.2.1, cl.2.2.2⟩
    simp only [emit]
    generalize flatClaim ⟨result.out, main.out, left.x, left.y⟩ st = K at nK mK ⊢
    obtain ⟨k, stK⟩ := K
    dsimp only
    split
    · rename_i i _
      exact ⟨i, stK, rfl, nK, mK⟩
    · obtain ⟨i, st1, h1, n1, m1⟩ := ihm nK (hn.trans mK) (hm.mono mK)
      obtain ⟨j, st2, h2, n2, m2⟩ := ihl n1 (hn.trans (mK.trans m1)) (hl.mono (mK.trans m1))
      obtain ⟨l, st3, h3, n3, m3⟩ := ihr n2 (hn.trans (mK.trans (m1.trans m2))) (hr.mono (mK.trans (m1.trans m2)))
      obtain ⟨n, st4, h4, n4, m4⟩ := ihs n3 (hn.trans (mK.trans (m1.trans (m2.trans m3))))
        (hs.mono (mK.trans (m1.trans (m2.trans m3))))
      obtain ⟨n5, e5⟩ := record_named n4 k (.sub2 i j l n)
      refine ⟨_, _, by rw [h1]; simp only; rw [h2]; simp only; rw [h3]; simp only; rw [h4], n5, ?_⟩
      rw [e5]
      exact mK.trans (m1.trans (m2.trans (m3.trans m4)))

/-! ## A run exists -/

/-- The flattening state with nothing named or recorded, at frontier 2. -/
def start : State := { names := {}, frontier := 2, nextSlot := 0, facts := {} }

/-- A kernel state at frontier 2: one symbol allocated after `X` and `Y`. -/
def opened : KState := ⟨2, fun _ => projectionFirst 0 0⟩

theorem start_agrees : Agrees start opened :=
  ⟨rfl, fun {k i} h => by simp [start] at h⟩

theorem start_named : Named start :=
  ⟨fun h => by simp [start] at h, fun h => by simp [start] at h⟩

/-- The hypotheses of `emit_sound` and `emit_total` are met, and a run with a
real definition exists: `define 2 2 2` emits the definition `3 = 2(2,2)`,
which runs and stays in slot 0. -/
theorem run_exists :
    ∃ st' : State, emit (base := fun _ => none) (.define (.sym 2) (.sym 2) (.sym 2)) start = .ok (0, st') ∧
      ∃ s', Runs start st' opened s' ∧ s'.slot 0 = ⟨3, 2, 2, 2⟩ := by
  have h : emit (base := fun _ => none) (.define (.sym 2) (.sym 2) (.sym 2)) start =
      .ok (0, start.define 2 2 2) := by
    simp [emit, flatClaim, flat, node, start, State.define]
  obtain ⟨_, s', r, _, k, fk, _, eq⟩ := emit_sound _ start_agrees (fun h => by simp at h) h
  refine ⟨_, h, s', r, ?_⟩
  obtain ⟨pn, pf, px, py⟩ := fk.parts
  have k2 : k.2.1 = 2 := (Prod.mk.inj pf).1.symm
  have k3 : k.2.2.1 = 2 := (Prod.mk.inj px).1.symm
  have k4 : k.2.2.2 = 2 := (Prod.mk.inj py).1.symm
  have k1 : k.1 = 3 := by
    have := (Prod.mk.inj pn).1
    simp [flat, State.define, start] at this
    exact this.symm
  rw [eq, key_eq k1 k2 k3 k4]
  rfl

end Mettapedia.Languages.Micromath.Flatten
