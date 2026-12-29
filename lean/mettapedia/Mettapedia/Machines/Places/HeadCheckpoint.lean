module

public import Mettapedia.Machines.Places.Whnf

/-!
# Reading a weak-head result at the last change of term

Looking up a bound variable changes the focus. Entering a function
position or a projection changes both the focus and its stack. All
three operations leave the term under observation unchanged and
preserve the old frames as a suffix of the new stack.

A checkpoint contains a focus and a stack length. It borrows the
older frames until the next contraction. The proof covers stopping
between steps as well as a completed run. The ordinary machine still
makes all decisions, pays for every transition and checks finality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Whnf.HeadCheckpoint

open Mettapedia.Machines.Places

variable {H T B Node : Type} {S : BindingSyntax H T} {V : Backing S B Node}
  {role : H → HeadRole}

/-- These are structural forms of transition, with no equality test on
the interpreted source terms. In the field case, the entire label
including any projection index must be retained. -/
inductive Down (svc : HeadService V role) (b : B) (d : Nat) :
    WhnfState Node H → WhnfState Node H → Prop
  | argument {p f a frames} :
      openLayer V b d p = .op svc.appHead [(0,f),(0,a)] →
      Down svc b d ⟨.ev p,frames⟩ ⟨.ev f,.arg a :: frames⟩
  | field {p h x frames} :
      openLayer V b d p = .op h [(0,x)] → svc.isCurried h = false →
      Down svc b d ⟨.ev p,frames⟩ ⟨.ev x,.strictF h [] [] :: frames⟩
  | lookup {node} {env : List (Place Node H)} {orig i q frames} :
      V.inspect b node = .bvar i → env[i]? = some q →
      Down svc b d ⟨.ev (.clos node env orig),frames⟩ ⟨.ev q,frames⟩

variable {svc : HeadService V role} {b : B} {d : Nat}
  {s t : WhnfState Node H}

theorem Down.older (step : Down svc b d s t) : s.frames <:+ t.frames := by
  cases step
  · exact ⟨[_],rfl⟩
  · exact ⟨[_],rfl⟩
  · exact ⟨[],rfl⟩

theorem layer_eq {p : Place Node H} {h : H} {fs : List (Nat × Place Node H)}
    (valid : p.Valid S d) (seen : openLayer V b d p = .op h fs) :
    Places.denoteAt V b d p =
      S.mkNode h (fs.map fun item => (item.1,Places.denoteAt V b (d+item.1) item.2)) := by
  have split := openLayer_denoteAt V b d valid.1 valid.2
  rw [seen,NodeForm.mapWithBinders] at split
  apply S.split_injective
  rw [S.split_mkNode h _ (S.split_valid _ _ _ split.symm)]
  exact split.symm

theorem Down.denote (step : Down svc b d s t) (valid : s.Valid svc b d) :
    t.denote svc b d = s.denote svc b d := by
  cases step with
  | @argument p f a frames seen =>
    have hp : p.Valid S d := valid.2
    have read := layer_eq hp seen
    simp [WhnfState.denote,WhnfState.denoteAt,wrapFrames_cons,wrapFrame,read]
  | @field p h x frames seen direct =>
    have hp : p.Valid S d := valid.2
    have read := layer_eq hp seen
    simp [WhnfState.denote,WhnfState.denoteAt,wrapFrames_cons,wrapFrame,
      rebuildStrictTerm,direct,read]
  | @lookup node env orig i q frames seen hit =>
    have split := V.inspect_sound b node
    rw [seen,NodeForm.map] at split
    have read := S.split_injective (split.symm.trans (S.split_mkVar i).symm)
    simp [WhnfState.denote,WhnfState.denoteAt,denoteAt_clos,read,S.subst_var,hit]

/-- A saved control and one offset. No second stack is retained. -/
structure Mark (Node H : Type) where
  focus : Control Node H
  depth : Nat

def save (s : WhnfState Node H) : Mark Node H := ⟨s.ctrl,s.frames.length⟩

def restore (m : Mark Node H) (s : WhnfState Node H) : WhnfState Node H :=
  ⟨m.focus,s.frames.drop (s.frames.length - m.depth)⟩

theorem recover (suffix : s.frames <:+ t.frames) : restore (save s) t = s := by
  obtain ⟨before,eq⟩ := suffix
  simp [restore,save,← eq]

/-- A chain of administrative moves can be read from its original
focus at any point, without waiting to find a normal form. -/
theorem read_suffix (path : Relation.ReflTransGen
    (fun s t => WhnfState.Valid svc b d s ∧ Down svc b d s t) s t) :
    restore (save s) t = s ∧ t.denote svc b d = s.denote svc b d := by
  suffices s.frames <:+ t.frames ∧ t.denote svc b d = s.denote svc b d from
    ⟨recover this.1,this.2⟩
  induction path with
  | refl => exact ⟨List.suffix_refl _,rfl⟩
  | tail _ step ih =>
    exact ⟨ih.1.trans step.2.older,(step.2.denote step.1).trans ih.2⟩

/-- An operation can elect to save a fresh mark even on a silent step. -/
def Admitted (svc : HeadService V role) (b : B) (d : Nat)
    (keep : WhnfState Node H → WhnfState Node H → Bool) : Prop :=
  ∀ s t, s.Valid svc b d → whnfStep svc b d s = some t → keep s t → Down svc b d s t

def readAt (svc : HeadService V role) (b : B) (d : Nat)
    (keep : WhnfState Node H → WhnfState Node H → Bool) :
    Nat → WhnfState Node H → Mark Node H → Option (WhnfState Node H)
  | 0, _, _ => none
  | fuel + 1, s, m =>
    match whnfStep svc b d s with
    | none => some (restore m s)
    | some t => readAt svc b d keep fuel t (if keep s t then m else save t)

theorem readAt_eq {keep : WhnfState Node H → WhnfState Node H → Bool}
    (ok : Admitted svc b d keep) (n : Nat) {saved : WhnfState Node H}
    (valid : s.Valid svc b d) (old : saved.frames <:+ s.frames)
    (same : s.denote svc b d = saved.denote svc b d) :
    (readAt svc b d keep n s (save saved)).map (WhnfState.denote svc b d) =
      (runWhnfLoop svc b d n s).map (Places.denoteAt V b d) := by
  induction n generalizing s saved with
  | zero => rfl
  | succ n ih =>
    rw [readAt,runWhnfLoop]
    cases e : whnfStep svc b d s with
    | none =>
      rw [Option.map_some,recover old,← same]
      obtain ⟨w,rfl,_,_⟩ := (whnfStep_none_iff svc b d valid).mp e
      rfl
    | some t =>
      have vt := whnfStep_valid svc b d valid e
      by_cases good : keep s t = true
      · have slide := ok _ _ valid e good
        simpa only [ite_eq_left good] using ih vt (old.trans slide.older)
          ((slide.denote valid).trans same)
      · simpa only [ite_eq_right good] using ih vt (List.suffix_refl _) rfl

theorem run_eq {keep : WhnfState Node H → WhnfState Node H → Bool}
    (ok : Admitted svc b d keep) (n : Nat) (p : Place Node H) (valid : p.Valid S d) :
    (readAt svc b d keep n (.init p) (save (.init p))).map (WhnfState.denote svc b d) =
      (runWhnf svc b d n p).map (Places.denoteAt V b d) :=
  readAt_eq ok n ((WhnfState.valid_init svc b d).mpr valid)
    (List.suffix_refl _) rfl

/-- The selected strict operators descend through a single direct field.
The descriptor includes their label, so no projection is mistaken for
another even when they inspect the same term. -/
def Direct (svc : HeadService V role) (b : B) (d : Nat) (chosen : H → Bool) : Prop :=
  ∀ p h fields fs q frame rest, chosen h →
    openLayer V b d p = .op h fields →
    svc.demand b d p fs = some (q,frame,rest) →
    fields = [(0,q)] ∧ svc.isCurried h = false ∧ frame = .strictF h [] [] ∧ rest = fs

/-- This classification uses the result of dispatch. Neither exposure,
a head test nor a contraction is retried to choose a checkpoint. -/
def pushing (role : H → HeadRole) (chosen : H → Bool) (h : H) (old new : Nat) : Bool :=
  match role h with
  | .app => decide (old < new)
  | .other => chosen h && decide (old < new)
  | _ => false

def retain (V : Backing S B Node) (role : H → HeadRole) (b : B) (chosen : H → Bool) :
    WhnfState Node H → WhnfState Node H → Bool
  | ⟨.ev (.app h _),fs⟩, t => pushing role chosen h fs.length t.frames.length
  | ⟨.ev (.clos node env _),fs⟩, t =>
    match V.inspect b node with
    | .bvar i => decide (i < env.length)
    | .op h _ => pushing role chosen h fs.length t.frames.length
  | _, _ => false

variable {chosen : H → Bool}

private theorem from_demand (direct : Direct svc b d chosen)
    {p : Place Node H} {h : H} {fields : List (Nat × Place Node H)}
    {frames : List (Frame Node H)} (selected : chosen h)
    (layer : openLayer V b d p = .op h fields)
    (growth : frames.length < t.frames.length)
    (next : (match svc.fireHead b d (.op h fields) with
      | some r => some (WhnfState.mk (.ev r) frames)
      | none =>
        match svc.demand b d p frames with
        | some (q,f,fs) => some ⟨.ev q, f :: fs⟩
        | none => some ⟨.ret p,frames⟩) = some t) :
    Down svc b d ⟨.ev p,frames⟩ t := by
  split at next
  · cases next; exact (Nat.lt_irrefl _ growth).elim
  · split at next
    · rename_i q f rest demand
      cases next
      obtain ⟨rfl,curried,rfl,rfl⟩ := direct p h fields frames q f rest selected layer demand
      exact .field layer curried
    · cases next; exact (Nat.lt_irrefl _ growth).elim

theorem admitted (direct : Direct svc b d chosen) :
    Admitted svc b d (retain V role b chosen) := by
  rintro ⟨ctrl,frames⟩ t _ next keep
  cases ctrl with
  | ret => contradiction
  | ev p =>
    cases p with
    | rigid => contradiction
    | app h args =>
      cases head : role h <;> simp only [retain,pushing,whnfStep,head] at next keep
      · have grow := of_decide_eq_true keep
        have app := (svc.role_app h).mp head
        split at next
        · cases next
          apply Down.argument
          rw [openLayer,app]
          rfl
        · cases next; exact (Nat.lt_irrefl _ grow).elim
      · contradiction
      · contradiction
      · rw [Bool.and_eq_true] at keep
        apply from_demand direct keep.1 _ (of_decide_eq_true keep.2) next
        rw [openLayer]
    | clos node env orig =>
      cases read : V.inspect b node with
      | bvar i =>
        simp only [retain,read,decide_eq_true_eq] at keep
        simp only [whnfStep,read,dite_eq_left keep,Option.some.injEq] at next
        subst t
        exact .lookup read (List.getElem?_eq_getElem keep)
      | op h fields =>
        cases head : role h <;> simp only [retain,pushing,whnfStep,read,head] at next keep
        · have grow := of_decide_eq_true keep
          have app := (svc.role_app h).mp head
          split at next
          · cases next
            apply Down.argument
            rw [openLayer,read,app]
            rfl
          · cases next; exact (Nat.lt_irrefl _ grow).elim
        · contradiction
        · contradiction
        · rw [Bool.and_eq_true] at keep
          apply from_demand direct keep.1 _ (of_decide_eq_true keep.2) next
          rw [openLayer,read]

theorem spine_only (svc : HeadService V role) (b : B) (d : Nat) :
    Admitted svc b d (retain V role b (fun _ => false)) :=
  admitted (by intro _ _ _ _ _ _ _ h; contradiction)

/-- The suffix condition is exact for restoring the original state,
including a saved outer context of pending arguments. -/
theorem restore_iff : restore (save s) t = s ↔ s.frames <:+ t.frames := by
  refine ⟨fun eq => ?_,recover⟩
  have h := congrArg WhnfState.frames eq
  let k := t.frames.length - s.frames.length
  have cut : t.frames.drop k = s.frames := h
  exact ⟨t.frames.take k,by rw [← cut,List.take_append_drop]⟩

/-- A fixed-length attempt may stop without observing finality. -/
def cut (svc : HeadService V role) (b : B) (d : Nat)
    (keep : WhnfState Node H → WhnfState Node H → Bool) :
    Nat → WhnfState Node H → Mark Node H → WhnfState Node H × Mark Node H
  | 0, s, m => (s,m)
  | fuel + 1, s, m =>
    match whnfStep svc b d s with
    | none => (s,m)
    | some t => cut svc b d keep fuel t (if keep s t then m else save t)

theorem at_cut {keep : WhnfState Node H → WhnfState Node H → Bool}
    (ok : Admitted svc b d keep) (n : Nat) {saved : WhnfState Node H}
    (valid : s.Valid svc b d) (old : saved.frames <:+ s.frames)
    (same : s.denote svc b d = saved.denote svc b d) :
    let (u,m) := cut svc b d keep n s (save saved)
    u.Valid svc b d ∧ WhnfSteps svc b d s u ∧
      ∃ origin, m = save origin ∧ origin.frames <:+ u.frames ∧
        u.denote svc b d = origin.denote svc b d := by
  induction n generalizing s saved with
  | zero => exact ⟨valid,.refl,saved,rfl,old,same⟩
  | succ n ih =>
    rw [cut]
    cases e : whnfStep svc b d s with
    | none => exact ⟨valid,.refl,saved,rfl,old,same⟩
    | some t =>
      have vt := whnfStep_valid svc b d valid e
      by_cases good : keep s t = true
      · have slide := ok _ _ valid e good
        have tail := ih vt (old.trans slide.older) ((slide.denote valid).trans same)
        simp only [ite_eq_left good]
        exact ⟨tail.1,.head e tail.2.1,tail.2.2⟩
      · have tail := ih vt (List.suffix_refl _) rfl
        simp only [ite_eq_right good]
        exact ⟨tail.1,.head e tail.2.1,tail.2.2⟩

theorem resume {keep : WhnfState Node H → WhnfState Node H → Bool}
    (ok : Admitted svc b d keep) (n more : Nat) (valid : s.Valid svc b d) :
    let (u,m) := cut svc b d keep n s (save s)
    (restore m u).denote svc b d = u.denote svc b d ∧
      (readAt svc b d keep more u m).map (WhnfState.denote svc b d) =
        (runWhnfLoop svc b d more u).map (Places.denoteAt V b d) := by
  have tail := at_cut ok n valid (List.suffix_refl _) rfl
  dsimp only at tail ⊢
  obtain ⟨vu,_,origin,saved,old,same⟩ := tail
  rw [saved,recover old]
  exact ⟨same.symm,readAt_eq ok more vu old same⟩

/-- Restricting the actions on which a checkpoint may live
is always safe. This includes independently selected refusal regions. -/
theorem Admitted.restrict {keep : WhnfState Node H → WhnfState Node H → Bool}
    (ok : Admitted svc b d keep) (allow : WhnfState Node H → WhnfState Node H → Bool) :
    Admitted svc b d (fun first last => keep first last && allow first last) := by
  intro first last valid step chosen
  rw [Bool.and_eq_true] at chosen
  exact ok first last valid step chosen.1

/-- An implementation can keep only application pushes. A lookup
does not extend the frame stack. -/
def applications (V : Backing S B Node) (role : H → HeadRole) (b : B)
    (s t : WhnfState Node H) : Bool :=
  retain V role b (fun _ => false) s t && decide (s.frames.length < t.frames.length)

theorem applications_ok (svc : HeadService V role) (b : B) (d : Nat) :
    Admitted svc b d (applications V role b) :=
  (spine_only svc b d).restrict (fun x y => decide (x.frames.length < y.frames.length))

/-- The state returned by a finite cut denotes a reachable source term,
even if the next attempted contraction will fail or exhaust its budget. -/
theorem cut_reduces {keep : WhnfState Node H → WhnfState Node H → Bool}
    (ok : Admitted svc b d keep) (n : Nat) (valid : s.Valid svc b d) :
    let (u,m) := cut svc b d keep n s (save s)
    SourceReduces svc b d (s.denote svc b d) ((restore m u).denote svc b d) := by
  have reached := at_cut ok n valid (List.suffix_refl _) rfl
  have same := resume ok n 0 valid
  dsimp only at reached same ⊢
  rw [same.1]
  exact (simulate svc b d valid reached.2.1).2

namespace Controls

def first : WhnfState Nat Nat := ⟨.ev (.rigid 0), [.arg (.rigid 1)]⟩
def later : WhnfState Nat Nat := ⟨.ev (.rigid 2), [.arg (.rigid 3),.arg (.rigid 1)]⟩
def replaced : WhnfState Nat Nat := ⟨.ev (.rigid 2), [.arg (.rigid 3),.arg (.rigid 4)]⟩

theorem equal_depth_is_insufficient :
    later.frames.length = replaced.frames.length ∧
    restore (save first) later = first ∧ restore (save first) replaced ≠ first := by
  exact ⟨rfl,rfl,by intro h; cases h⟩

end Controls

end Mettapedia.Machines.Places.Whnf.HeadCheckpoint
