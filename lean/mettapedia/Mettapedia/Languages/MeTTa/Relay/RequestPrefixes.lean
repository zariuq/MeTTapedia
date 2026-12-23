module

public import Mettapedia.Languages.MeTTa.Relay.RequestTrails
public import Mettapedia.Languages.MeTTa.Relay.Journal

/-!
# Checked prefixes of a dependent investigation

Every successful entry records the actual question and a reply
with evidence indexed by that question. An unfinished log may stop
at any subprogram. A completed log selects a trail; the ordinary
journal sees the same choices and replies without the extra grounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths.Prefix

open Handler
variable {Q A B : Type} {R : Q → Type} (E : Evidence R)

abbrev Provided (q : Q) := Σ r : R q, E q r
abbrev Tape := Journal.Tape (Provided E)

def recordTrail : (p : Program Q R A) → Trail E p → Tape E
  | .ret _,_ => []
  | .fail,t => (show Empty from t).elim
  | .choose p q,t =>
    match (show Trail E p ⊕ Trail E q from t) with
    | .inl a => .left :: recordTrail p a
    | .inr b => .right :: recordTrail q b
  | .ask q k,t => .saw q (.ok ⟨t.1,t.2.1⟩) :: recordTrail (k t.1) t.2.2

def erase : Journal.Event (Provided E) → Journal.Event R
  | .left => .left
  | .right => .right
  | .saw q (.ok v) => .saw q (.ok v.1)
  | .saw q .bad => .saw q .bad
  | .saw q .waiting => .saw q .waiting

variable [DecidableEq Q]

def cut : Program Q R A → Tape E → Option (Program Q R A)
  | p,[] => some p
  | .choose l _,.left :: xs => cut l xs
  | .choose _ r,.right :: xs => cut r xs
  | .ask q k,.saw a (.ok v) :: xs =>
    if h : a = q then cut (k (h ▸ v.1)) xs else none
  | _,_ :: _ => none

theorem cut_append (p : Program Q R A) (xs ys : Tape E) :
    cut E p (xs ++ ys) = (cut E p xs).bind fun r => cut E r ys := by
  induction xs generalizing p with
  | nil => simp [cut]
  | cons e xs ih =>
    cases e <;> (try cases ‹Verdict _›) <;> cases p <;> try rfl
    · exact ih _
    · exact ih _
    · rename_i u v q k
      by_cases h : u = q
      · subst u; simp [cut,ih]
      · simp [cut,h]

theorem journal_suffix {p r : Program Q R A} {xs : Tape E}
    (ok : cut E p xs = some r) (more : Journal.Tape R) :
    Journal.replay p (xs.map (erase E) ++ more) = Journal.replay r more := by
  induction xs generalizing p with
  | nil => simp [cut] at ok; subst r; rfl
  | cons e xs ih =>
    cases e <;> (try cases ‹Verdict _›) <;> cases p <;> try contradiction
    · exact ih ok
    · exact ih ok
    · rename_i u v q k
      by_cases h : u = q
      · subst u; simp [cut] at ok
        simpa [Journal.replay,erase] using ih ok
      · simp [cut,h] at ok

theorem finish (p : Program Q R A) (t : Trail E p) :
    cut E p (recordTrail E p t) = some (.ret (trace E p t).2) := by
  induction p with
  | ret a => rfl
  | fail => exact (show Empty from t).elim
  | choose p q ip iq =>
    change Trail E p ⊕ Trail E q at t
    cases t with
    | inl a => exact ip a
    | inr b => exact iq b
  | ask q k ih =>
    simpa [recordTrail,cut,trace,record] using ih t.1 t.2.2

omit [DecidableEq Q] in
theorem faithful (p : Program Q R A) : Function.Injective (recordTrail E p) := by
  induction p with
  | ret a =>
    intro x y _
    change Unit at x y
    exact Subsingleton.elim x y
  | fail =>
    intro x
    exact (show Empty from x).elim
  | choose p q ip iq =>
    intro x y eq
    change Trail E p ⊕ Trail E q at x y
    cases x <;> cases y <;> simp [recordTrail] at eq
    · exact congrArg Sum.inl (ip eq)
    · exact congrArg Sum.inr (iq eq)
  | ask q k ih =>
    intro x y eq
    change (Σ r : R q, E q r × Trail E (k r)) at x y
    obtain ⟨r,e,t⟩ := x
    obtain ⟨s,f,u⟩ := y
    have head : (⟨r,e⟩ : Provided E q) = ⟨s,f⟩ := by
      have h := (List.cons.inj eq).1
      simpa using h
    cases head
    have tail := ih r (List.cons.inj eq).2
    cases tail
    rfl

theorem complete {p : Program Q R A} {xs : Tape E} {a : A}
    (ok : cut E p xs = some (.ret a)) :
    ∃ t, recordTrail E p t = xs ∧ (trace E p t).2 = a := by
  induction xs generalizing p with
  | nil => simp [cut] at ok; subst p; exact ⟨(),rfl,rfl⟩
  | cons event xs ih =>
    cases event <;> (try cases ‹Verdict _›) <;> cases p <;> try contradiction
    · rename_i l r
      obtain ⟨t,rfl,good⟩ := ih (p := l) ok
      exact ⟨.inl t,rfl,good⟩
    · rename_i l r
      obtain ⟨t,rfl,good⟩ := ih (p := r) ok
      exact ⟨.inr t,rfl,good⟩
    · rename_i u v q k
      by_cases h : u = q
      · subst u
        simp [cut] at ok
        obtain ⟨t,rfl,good⟩ := ih ok
        exact ⟨⟨v.1,v.2,t⟩,rfl,good⟩
      · simp [cut,h] at ok

theorem suffix_iff {p r : Program Q R A} {xs : Tape E}
    (ok : cut E p xs = some r) (ys : Tape E) (a : A) :
    (∃ t, recordTrail E p t = xs ++ ys ∧ (trace E p t).2 = a) ↔
      ∃ s, recordTrail E r s = ys ∧ (trace E r s).2 = a := by
  have law (f : Program Q R A) (tape : Tape E) :
      (∃ t, recordTrail E f t = tape ∧ (trace E f t).2 = a) ↔
        cut E f tape = some (.ret a) := by
    constructor
    · rintro ⟨t,rfl,rfl⟩
      exact finish E f t
    · exact complete E
  rw [law,law,cut_append,ok]
  rfl

/-- The cut is local: no later choice can repair a failed earlier one. -/
theorem prefix_closed {p : Program Q R A} {xs ys : Tape E} {r : Program Q R A}
    (ok : cut E p (xs ++ ys) = some r) :
    ∃ t, cut E p xs = some t ∧ cut E t ys = some r := by
  rwa [cut_append,Option.bind_eq_some_iff] at ok

structure Review (E : Evidence R) (A : Type) where
  accepted : Tape E
  cursor : Program Q R A
  remaining : Tape E

def review : Program Q R A → Tape E → Review E A
  | p,[] => ⟨[],p,[]⟩
  | p,x :: xs =>
    match cut E p [x] with
    | none => ⟨[],p,x::xs⟩
    | some next =>
      let later := review next xs
      ⟨x :: later.accepted,later.cursor,later.remaining⟩

theorem reviewed (p : Program Q R A) (xs : Tape E) :
    let a := review E p xs
    xs = a.accepted ++ a.remaining ∧ cut E p a.accepted = some a.cursor ∧
      ∀ e rest, a.remaining = e :: rest → cut E a.cursor [e] = none := by
  induction xs generalizing p with
  | nil => simp [review,cut]
  | cons e xs ih =>
    rw [review]
    split
    · rename_i bad
      simp [cut,bad]
    · rename_i next go
      obtain ⟨same,ok,stop⟩ := ih next
      refine ⟨congrArg (e :: ·) same,?_,stop⟩
      change cut E p ([e] ++ (review E next xs).accepted) = _
      rw [cut_append,go]
      exact ok

theorem maximal (p : Program Q R A) (ys zs : Tape E) {r : Program Q R A}
    (ok : cut E p ys = some r) :
    ys <+: (review E p (ys ++ zs)).accepted := by
  induction ys generalizing p with
  | nil => exact List.nil_prefix
  | cons e ys ih =>
    change cut E p ([e] ++ ys) = _ at ok
    obtain ⟨t,first,tail⟩ := prefix_closed E ok
    rw [List.cons_append,review,first]
    obtain ⟨more,eq⟩ := ih t tail
    exact ⟨more,congrArg (e :: ·) eq⟩

/-- A new continuation may be attached at every return after
recording the prefix. This does not predict which side a revised
strategy would have preferred. -/
theorem continue_cut (f : A → Program Q R B) {p r : Program Q R A} {xs : Tape E}
    (ok : cut E p xs = some r) :
    cut E (continueWith f p) xs = some (continueWith f r) := by
  induction xs generalizing p with
  | nil => simp [cut] at ok; simp [cut,ok]
  | cons e xs ih =>
    cases e <;> (try cases ‹Verdict _›) <;> cases p <;> try contradiction
    · exact ih ok
    · exact ih ok
    · rename_i u v q k
      by_cases h : u = q
      · subst u; simp only [cut, ↓reduceDIte] at ok
        simpa [continueWith,cut] using ih ok
      · simp [cut,h] at ok

variable {F : Evidence R} (reviewReply : ∀ q r, E q r → Option (F q r))

/-- The receiving interpretation can replace a justification, not
the question or answer it justifies. A pending or failed service
verdict is never a successful reply. -/
def translate : Journal.Event (Provided E) → Option (Journal.Event (Provided F))
  | .left => some .left
  | .right => some .right
  | .saw q (.ok ⟨r,h⟩) => (reviewReply q r h).map fun u => .saw q (.ok ⟨r,u⟩)
  | .saw _ .bad => none
  | .saw _ .waiting => none

theorem retained {xs : Tape E} {ys : Tape F}
    (read : xs.mapM (translate E reviewReply) = some ys) (p : Program Q R A) :
    cut F p ys = cut E p xs := by
  induction xs generalizing p ys with
  | nil => simp at read; subst ys; simp [cut]
  | cons e xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at read
    obtain ⟨y,ey,rest,after,rfl⟩ := read
    cases e with
    | left | right =>
      simp [translate] at ey
      subst y
      cases p <;> first | rfl | exact ih after _
    | saw q v =>
      cases v <;> try contradiction
      simp only [translate,Option.map_eq_some_iff] at ey
      obtain ⟨f,_,rfl⟩ := ey
      cases p <;> try rfl
      rename_i a k
      by_cases h : q = a
      · subst q; simp [cut,ih after]
      · simp [cut,h]

section Reindex

variable (old fresh : Menu R) [∀ q, DecidableEq (R q)]

/-- A position belongs to the actual list. Rebuild, rather than
retype the old witness, even if the ordinal still works. -/
def byPosition (q : Q) (r : R q) (e : Listed old q r) : Option (Listed fresh q r) :=
  if h : (fresh q)[e.val]? = some r then some ⟨e.val,h⟩ else none

omit [DecidableEq Q] in
theorem position_iff (q : Q) (r : R q) (e : Listed old q r) :
    (byPosition old fresh q r e).isSome ↔ (fresh q)[e.val]? = some r := by
  unfold byPosition
  split <;> simp_all [Option.isSome]

omit [DecidableEq Q] in
theorem supports_ordinal {U : Type} (xs ys : List U) :
    (∀ (i : ℕ) x, xs[i]? = some x → ys[i]? = some x) ↔ xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      exact ⟨fun h => by have bad := h 0 x rfl; contradiction,by simp⟩
    | cons y ys =>
      constructor
      · intro keep
        have eq := Option.some.inj (show some y = some x from keep 0 x rfl)
        subst y
        obtain ⟨zs,ok⟩ := (ih ys).mp fun i u h => keep (i+1) u h
        exact ⟨zs,congrArg (x :: ·) ok⟩
      · rintro ⟨zs,eq⟩
        have pair := List.cons.inj eq
        intro i u h
        cases i with
        | zero => rw [← pair.1]; exact h
        | succ k => exact (ih ys).mpr ⟨zs,pair.2⟩ k u h

omit [DecidableEq Q] in
theorem all_positions :
    (∀ q r e, (byPosition old fresh q r e).isSome) ↔
      ∀ q, old q <+: fresh q := by
  simp only [position_iff,← supports_ordinal]
  exact ⟨fun h q i r hit => h q r ⟨i,hit⟩,fun h q r e => h q e.val r e.property⟩

end Reindex

theorem handoff (ready : ∀ q r e, (reviewReply q r e).isSome)
    {p r : Program Q R A} {xs : Tape E} (ok : cut E p xs = some r) :
    ∃ ys, xs.mapM (translate E reviewReply) = some ys ∧ cut F p ys = some r := by
  induction xs generalizing p with
  | nil => simp [cut] at ok; exact ⟨[],rfl,by simp [cut,ok]⟩
  | cons e xs ih =>
    cases e <;> (try cases ‹Verdict _›) <;> cases p <;> try contradiction
    · obtain ⟨ys,ts,k⟩ := ih ok
      exact ⟨.left :: ys,by simp [List.mapM_cons,translate,ts],k⟩
    · obtain ⟨ys,ts,k⟩ := ih ok
      exact ⟨.right :: ys,by simp [List.mapM_cons,translate,ts],k⟩
    · rename_i u v q k
      by_cases h : u = q
      · subst u; simp only [cut, ↓reduceDIte] at ok
        obtain ⟨ys,ts,stop⟩ := ih ok
        obtain ⟨f,w⟩ := Option.isSome_iff_exists.mp (ready q v.1 v.2)
        exact ⟨.saw q (.ok ⟨v.1,f⟩) :: ys,
          by simp [List.mapM_cons,translate,ts,w], by simpa [cut] using stop⟩
      · simp [cut,h] at ok

/-- A one-question client already forces a repair for each used
witness; arbitrary prefixes require no more. -/
theorem handoff_iff :
    (∀ (p r : Program Q R A) (xs : Tape E), cut E p xs = some r →
      ∃ ys, xs.mapM (translate E reviewReply) = some ys ∧ cut F p ys = some r) ↔
      ∀ q r e, (reviewReply q r e).isSome := by
  constructor
  · intro test q r e
    let p : Program Q R A := .ask q (fun _ => .fail)
    let xs : Tape E := [.saw q (.ok ⟨r,e⟩)]
    obtain ⟨ys,ts,_⟩ := test p .fail xs (by simp [p,xs,cut])
    cases h : reviewReply q r e with
    | none => simp [xs,List.mapM_cons,translate,h] at ts
    | some u => rfl
  · exact fun ready _ _ _ ok => handoff E reviewReply ready ok

theorem keep_all (old fresh : Menu R) [∀ q, DecidableEq (R q)] :
    (∀ (p r : Program Q R A) (xs : Tape (Listed old)), cut (Listed old) p xs = some r →
      ∃ ys, xs.mapM (translate (Listed old) (byPosition old fresh)) = some ys ∧
        cut (Listed fresh) p ys = some r) ↔
      ∀ q, old q <+: fresh q := by
  rw [handoff_iff,all_positions]

/-- A particular prefix needs only the cells it actually visits. -/
def transferable : Journal.Event (Provided E) → Prop
  | .left | .right => True
  | .saw _ .bad | .saw _ .waiting => False
  | .saw q (.ok v) => (reviewReply q v.1 v.2).isSome

omit [DecidableEq Q] in
theorem translate_iff (xs : Tape E) :
    (∃ ys, xs.mapM (translate E reviewReply) = some ys) ↔
      ∀ x ∈ xs, transferable E reviewReply x := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have step : (∃ y, translate E reviewReply e = some y) ↔ transferable E reviewReply e := by
      cases e <;> (try cases ‹Verdict _›) <;> simp [translate,transferable,Option.isSome_iff_exists]
    constructor
    · rintro ⟨ys,ok⟩
      simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
      obtain ⟨y,head,zs,tail,_⟩ := ok
      exact List.forall_mem_cons.mpr ⟨step.mp ⟨y,head⟩,ih.mp ⟨zs,tail⟩⟩
    · intro all
      obtain ⟨good,more⟩ := List.forall_mem_cons.mp all
      obtain ⟨y,head⟩ := step.mpr good
      obtain ⟨ys,tail⟩ := ih.mpr more
      exact ⟨y :: ys,by simp [List.mapM_cons,head,tail]⟩

theorem reuse_iff (p r : Program Q R A) (xs : Tape E) :
    (∃ ys, xs.mapM (translate E reviewReply) = some ys ∧ cut F p ys = some r) ↔
      (∀ x ∈ xs, transferable E reviewReply x) ∧ cut E p xs = some r := by
  constructor
  · rintro ⟨ys,ts,ok⟩
    exact ⟨(translate_iff _ _ _).mp ⟨ys,ts⟩,(retained _ _ ts _).symm.trans ok⟩
  · rintro ⟨each,ok⟩
    obtain ⟨ys,ts⟩ := (translate_iff _ _ _).mpr each
    exact ⟨ys,ts,(retained _ _ ts _).trans ok⟩

namespace Controls

def firstMenu : Menu (Q := Bool) (fun _ => Bool) := fun _ => [false,true,true]
def changed : Menu (Q := Bool) (fun _ => Bool) := fun _ => [true,true,false]

def second : Tape (Listed firstMenu) :=
  [.saw true (.ok ⟨true,⟨1,rfl⟩⟩)]
def third : Tape (Listed firstMenu) :=
  [.saw true (.ok ⟨true,⟨2,rfl⟩⟩)]
def poll (q : Bool) : Program Bool (fun _ => Bool) Bool := .ask q .ret

theorem same_reply :
    second.map (erase _) = third.map (erase _) ∧
    cut _ (poll true) second = some (.ret true) ∧
    cut _ (poll false) second = none ∧
    (second.mapM (translate _ (byPosition firstMenu changed))).isSome ∧
    (third.mapM (translate _ (byPosition firstMenu changed))) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.Relay.RequestPaths.Prefix
