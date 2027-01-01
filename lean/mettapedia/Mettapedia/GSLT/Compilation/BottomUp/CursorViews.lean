module

public import Mettapedia.GSLT.Compilation.BottomUp.CursorObservations
public import Mettapedia.Machines.Cursor.FilteredSnapshot

/-!
# From a retained array view to a reusable module port

One realization pulls at most one array cell per request, including
silent rejections. The other takes the visible rows directly. They
are related by stuttering of the former, not by a one-for-one count
of polls. Both read the same captured slice. Rewinding from a new
publisher and renumbering a filtered occurrence would be unsound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Cursor

open AnswerSearch AnswerSearch.Search AnswerSearch.PortUse
open Mettapedia.Machines.Cursor Mettapedia.Machines.Cursor.Polling

variable {S T A : Type} {p : Pull S A} {q : Pull T A} {s : S} {t : T}
    {r : Report A} {view : S → List A}

/-- The store against which future selections will be made is captured,
not a mutable pointer to a publisher's current rows. -/
theorem Seen.valid (h : Seen p s r) (law : Sound p view) : r.Below (.done (view s)) := by
  induction h with
  | pause => exact List.nil_prefix
  | progress step _ ih => rw [law.progress step]; exact ih
  | endOfInput step => rw [law.exhausted step]; exact .refl _
  | next step _ ih =>
    rw [law.item step]
    exact ih.prepend [_]

/-- Full prefix equivalence can be obtained even when the providers have
different private states, different silent steps and different latencies. -/
theorem refines {meaning : T → List A} {potential : T → Nat} {credit : Nat}
    (src : Sound p view) (dst : Live q meaning potential credit)
    (same : view s = meaning t) : Refines (answers p s) (answers q t) := by
  intro r h
  obtain ⟨_,u,full,_⟩ := dst.drain t
  refine ⟨.done (meaning t),done.mpr ⟨_,u,full⟩,?_⟩
  rw [← same]
  exact Seen.valid h src

/-- A necessary and sufficient condition for replacing a finite ordered
port, allowing the two physical cursors to inspect different candidates. -/
theorem stream_iff {meaning : T → List A} {φ : S → Nat} {ψ : T → Nat} {k l : Nat}
    (src : Live p view φ k) (dst : Live q meaning ψ l) :
    Preserves (answers p s) (answers q t) .stream ↔ view s = meaning t := by
  refine ⟨fun h => ?_,refines src.toSound dst⟩
  obtain ⟨_,_,a,_⟩ := src.drain s
  obtain ⟨_,_,b,_⟩ := dst.drain t
  have move : Refines (answers p s) (answers q t) := h
  obtain ⟨_,_,c⟩ := done.mp (move.done (done.mpr ⟨_,_,a⟩))
  exact (c.unique b).2.1

theorem bag_iff {meaning : T → List A} {φ : S → Nat} {ψ : T → Nat} {k l : Nat}
    (src : Live p view φ k) (dst : Live q meaning ψ l) :
    Preserves (answers p s) (answers q t) .bag ↔ (view s).Perm (meaning t) := by
  obtain ⟨_,_,a,_⟩ := src.drain s
  obtain ⟨_,_,b,_⟩ := dst.drain t
  constructor
  · intro h
    obtain ⟨ys,g,eq⟩ := h _ ⟨view s,done.mpr ⟨_,_,a⟩,rfl⟩
    obtain ⟨_,_,c⟩ := done.mp g
    rw [(c.unique b).2.1] at eq
    exact Multiset.coe_eq_coe.mp eq.symm
  · rintro perm _ ⟨_,g,rfl⟩
    obtain ⟨_,_,c⟩ := done.mp g
    rw [(c.unique a).2.1]
    exact ⟨_,done.mpr ⟨_,_,b⟩,Multiset.coe_eq_coe.mpr perm.symm⟩

theorem first_iff {meaning : T → List A} {φ : S → Nat} {ψ : T → Nat} {k l : Nat}
    (src : Live p view φ k) (dst : Live q meaning ψ l) :
    Preserves (answers p s) (answers q t) .first ↔ (view s).take 1 = (meaning t).take 1 := by
  have first_of {X : Type} {m : Pull X A} {rows : X → List A} {credit : Nat}
      {pot : X → Nat} (live : Live m rows pot credit) (i : X) (ys : List A) :
      once (answers m i) (.done ys) ↔ ys = (rows i).take 1 := by
    obtain ⟨_,_,ok,_⟩ := live.drain i
    have read : answers m i (.done (rows i)) := done.mpr ⟨_,_,ok⟩
    have out : first (.done (rows i)) = .done ((rows i).take 1) := by
      cases rows i <;> rfl
    constructor
    · rintro ⟨r,h,e⟩
      have le := (Seen.valid h live.toSound).first
      rw [out,← e] at le
      exact (Report.done.inj (show Report.done _ = Report.done _ from le)).symm
    · rintro rfl
      exact ⟨_,read,out.symm⟩
  constructor
  · intro h
    exact (first_of dst t _).mp (h _ ((first_of src s _).mpr rfl))
  · intro same ys h
    exact (first_of dst t _).mpr (((first_of src s _).mp h).trans same)

namespace ArrayPoll

def rows (x : Sequence.Slice A) : List A :=
  (x.storage.toList.drop x.offset).take x.remaining

variable (accept : A → Bool)

def poll : Pull (Sequence.Slice A) A := fun x =>
  let out := (Sequence.slices A).step (base := ()) (index := ()) x ()
  (match out.1 with
   | none => .exhausted
   | some a => if accept a then .item a else .progress, out.2)

/-- The existing array-to-tail representation map gives a local
commuting square, including when a candidate was rejected. -/
theorem next (x : Sequence.Slice A) :
    ((poll accept x).1,rows (poll accept x).2) = Snapshot.scan accept (rows x) := by
  have h := (Sequence.sliceHom A).step (base := ()) (index := ()) x ()
  change (⟨((Sequence.slices A).step (base := ()) (index := ()) x ()).1,rows ((Sequence.slices A).step (base := ()) (index := ()) x ()).2⟩ :
    Σ _ : Option A, List A) = (Sequence.tails A).step (base := ()) (index := ()) (rows x) () at h
  have e := congrArg (fun y : Σ _ : Option A, List A =>
    ((match y.1 with
      | none => Reply.exhausted
      | some a => if accept a then .item a else .progress), y.2)) h
  unfold poll
  refine e.trans ?_
  cases rows x <;> rfl

def visible (x : Sequence.Slice A) := (rows x).filter accept

theorem live : Live (poll accept) (visible accept) (Snapshot.skips accept ∘ rows) 0 where
  progress := by
    intro x y e
    have h := next accept x
    rw [e] at h
    exact (Snapshot.sound accept).progress h.symm
  item := by
    intro x y a e
    have h := next accept x
    rw [e] at h
    exact (Snapshot.sound accept).item h.symm
  exhausted := by
    intro x y e
    have h := next accept x
    rw [e] at h
    exact (Snapshot.sound accept).exhausted h.symm
  pay := by
    intro x y e
    have h := next accept x
    rw [e] at h
    exact (Snapshot.live accept).pay h.symm
  release := by
    intro x y a e
    have h := next accept x
    rw [e] at h
    exact (Snapshot.live accept).release h.symm
  reliable := by
    intro x y err e
    have h := next accept x
    rw [e] at h
    exact (Snapshot.live accept).reliable h.symm

theorem keeps_snapshot {x y : Sequence.Slice A} {answer : Reply A}
    (h : poll accept x = (answer,y)) : y.storage = x.storage := by
  have eq := congrArg Prod.snd h
  change ((Sequence.slices A).step (base := ()) (index := ()) x ()).2 = y at eq
  subst y
  rcases x with ⟨a,i,_|k⟩
  · rfl
  · cases e : a[i]? <;> simp [Sequence.slices,e]

theorem rewind {x y : Sequence.Slice A} {answer : Reply A}
    (h : poll accept x = (answer,y)) :
    visible accept (FilteredSnapshot.start y.storage) =
      x.storage.toList.filter accept := by
  rw [keeps_snapshot accept h]
  simp only [visible,rows,FilteredSnapshot.start,List.drop_zero]
  rw [Array.size_eq_length_toList, List.take_length]

/-- A specialized entry that starts from a candidate index and tests
each returned row at most once satisfies *every* pure demand when the
index has no false negatives and retains occurrence order. -/
theorem indexed (candidate : A → Bool)
    (complete : ∀ a, accept a = true → candidate a = true) (x : Sequence.Slice A) (d : Need) :
    Preserves (answers (poll accept) x)
      (answers (Snapshot.scan accept) ((rows x).filter candidate)) d ∧
    Preserves (answers (Snapshot.scan accept) ((rows x).filter candidate))
      (answers (poll accept) x) d := by
  have same := (Snapshot.select_iff accept candidate).mpr complete (rows x)
  exact ⟨of_stream (refines (live accept).toSound (Snapshot.live accept) same.symm) d,
    of_stream (refines (Snapshot.live accept).toSound (live accept) same) d⟩

end ArrayPoll

end Mettapedia.GSLT.Compilation.BottomUp.Cursor
