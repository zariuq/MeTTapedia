module

public import Mettapedia.Languages.ProcessCalculi.Replication.PersistentContacts

/-!
# A persistent read and a standing registration

One presentation stores the receiver and request together. Another parks
the receiver and keeps requests in a separate store. The continuation
can create both new receivers and new data. Every occurrence has an
identity, even if its payload is equal to another's.

The same admission relation supplies channel matching, substitutions
under binders, and the fresh occurrences to publish. The result below
concerns storage and contact scheduling. It leaves the choice of matcher
and any independent funding condition to the caller.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.Replication.RegistrationStore

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open PersistentContacts

variable {O R : Type*} [DecidableEq O]

structure Shot (O : Type*) where
  listener : O
  message : O
  made : Finset O

structure Parked (O : Type*) where
  registrations : Finset O
  data : Finset O

def park (listener : O → Bool) (s : Finset O) : Parked O :=
  ⟨s.filter (fun o => listener o = true), s.filter (fun o => listener o = false)⟩

def gather (s : Parked O) : Finset O := s.registrations ∪ s.data

theorem recover (isReg : O → Bool) (s : Finset O) : gather (park isReg s) = s := by
  ext o
  cases h : isReg o <;> simp [park, gather, h]

def read (label : O → R) (isReg : O → Bool) (matchesAt : Shot O → Prop)
    (s : Finset O) (u : Shot O) : Prop :=
  isReg u.listener = true ∧ isReg u.message = false ∧ matchesAt u ∧
  Enabled label s (contact u.listener u.message u.made)

def wake (matchesAt : Shot O → Prop) (s : Parked O) (u : Shot O) : Prop :=
  u.listener ∈ s.registrations ∧ u.message ∈ s.data ∧ matchesAt u ∧
  Disjoint u.made s.registrations ∧ Disjoint u.made s.data

def fireRead (_label : O → R) (s : Finset O) (u : Shot O) : Finset O :=
  fire s (contact (R := R) u.listener u.message u.made)

def fireWake (isReg : O → Bool) (s : Parked O) (u : Shot O) : Parked O :=
  let add := park isReg u.made
  ⟨s.registrations ∪ add.registrations, s.data.erase u.message ∪ add.data⟩

variable (label : O → R) (isReg : O → Bool) (matchesAt : Shot O → Prop)

theorem ready (s : Finset O) (u : Shot O) :
    read label isReg matchesAt s u ↔ wake matchesAt (park isReg s) u := by
  have fresh : Disjoint u.made s ↔
      Disjoint u.made (park isReg s).registrations ∧ Disjoint u.made (park isReg s).data := by
    rw [← Finset.disjoint_union_right]
    change Disjoint _ _ ↔ Disjoint _ (gather _)
    rw [recover]
  simp only [read, enabled_contact_iff, wake, fresh, park, Finset.mem_filter]
  constructor
  · rintro ⟨r,m,ok,msg,reg,_,both⟩
    exact ⟨⟨reg,r⟩,⟨msg,m⟩,ok,both⟩
  · rintro ⟨⟨reg,r⟩,⟨msg,m⟩,ok,both⟩
    exact ⟨r,m,ok,msg,reg,fun eq => by rw [eq,r] at m; contradiction,both⟩

theorem update {s : Finset O} {u : Shot O} (h : read label isReg matchesAt s u) :
    park isReg (fireRead label s u) = fireWake isReg (park isReg s) u := by
  obtain ⟨_,m,_⟩ := h
  simp only [fireWake, park, Parked.mk.injEq]
  constructor
  · ext o
    by_cases same : o = u.message
    · subst o
      simp [fireRead, m]
    · simp [fireRead, fire, contact, same, or_and_right]
  · ext o
    by_cases same : o = u.message
    · subst o
      simp [fireRead, fire, contact, m]
    · simp [fireRead, fire, contact, same, or_and_right]

/-- Relate complete schedules with named occurrences, including messages
and registrations created by earlier contacts in the schedule. -/
def Run {S : Type*} (enabled : S → Shot O → Prop) (next : S → Shot O → S) :
    S → List (Shot O) → S → Prop
  | s, [], t => s = t
  | s, a :: as, t => enabled s a ∧ Run enabled next (next s a) as t

theorem schedules (s : Finset O) (xs : List (Shot O)) (t : Parked O) :
    Run (wake matchesAt) (fireWake isReg) (park isReg s) xs t ↔
      ∃ last, Run (read label isReg matchesAt) (fireRead label) s xs last ∧
        park isReg last = t := by
  induction xs generalizing s with
  | nil => simp [Run]
  | cons a xs ih =>
    rw [Run, ← ready label isReg]
    constructor
    · rintro ⟨ok,tail⟩
      rw [← update label isReg matchesAt ok] at tail
      obtain ⟨last,path,eq⟩ := (ih _).mp tail
      exact ⟨last,⟨ok,path⟩,eq⟩
    · rintro ⟨last,run,eq⟩
      rw [Run] at run
      exact ⟨run.1, (update label isReg matchesAt run.1) ▸
        (ih _).mpr ⟨last,run.2,eq⟩⟩

/-- Two distinct messages with equal payloads are two choices. A route
may restrict candidate pairs, provided it enumerates the same ordered
occurrences. Mapping over that list also preserves repeats. -/
theorem frontier (s : Finset O) (xs : List (Shot O))
    [DecidablePred (read label isReg matchesAt s)]
    [DecidablePred (wake matchesAt (park isReg s))] :
    (xs.filter (fun u => decide (read label isReg matchesAt s u))).map
      (fun u => (u, park isReg (fireRead label s u))) =
    (xs.filter (fun u => decide (wake matchesAt (park isReg s) u))).map
      (fun u => (u, fireWake isReg (park isReg s) u)) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    by_cases h : read label isReg matchesAt s u
    · have h' := (ready label isReg matchesAt s u).mp h
      simp only [List.filter_cons, h, h', decide_true, ↓reduceIte, List.map_cons]
      rw [update label isReg matchesAt h, ih]
    · have h' := mt (ready label isReg matchesAt s u).mpr h
      simp only [List.filter_cons, h, h', decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

end Mettapedia.Languages.ProcessCalculi.Replication.RegistrationStore
