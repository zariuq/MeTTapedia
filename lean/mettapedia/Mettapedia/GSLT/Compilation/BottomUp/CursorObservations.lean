module

public import Mettapedia.GSLT.Compilation.BottomUp.PortMatching
public import Mettapedia.Machines.Cursor.PollingSnapshot

/-!
# What a module can learn by pulling a cursor

The source reading allows stopping after any finite prefix. It can
prove absence only after an exhaustion event. The machine is a client
of the indexed protocol. Its first-success and collection observations
are related to the *same* source reading, including if progress goes
on forever. Error channels must be handled before using the pure
projection here. A fault proves neither absence nor a completed bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Cursor

open AnswerSearch AnswerSearch.Search
open Mettapedia.Machines.Cursor
open Mettapedia.Machines.Cursor.Polling

variable {S A : Type} {p : Pull S A} {s : S}

/-- A finite input observation. Encountering a fault ends the possibility
of a complete pure proof. A prior prefix is still observable. -/
inductive Seen (p : Pull S A) : S → Report A → Prop
  | pause (s : S) : Seen p s (.more [])
  | progress {s t r} : p s = (.progress,t) → Seen p t r → Seen p s r
  | endOfInput {s t} : p s = (.exhausted,t) → Seen p s (.done [])
  | next {s t a r} : p s = (.item a,t) → Seen p t r →
      Seen p s (r.prepend [a])

def answers (p : Pull S A) (s : S) : Search A := Seen p s

theorem done {xs : List A} :
    Seen p s (.done xs) ↔ ∃ n t, Reads p .all s n xs .exhausted t := by
  constructor
  · intro h
    generalize er : Report.done xs = r at h
    induction h generalizing xs with
    | pause => cases er
    | progress step _ ih =>
      obtain ⟨_,_,later⟩ := ih er
      exact ⟨_,_,.progress step later⟩
    | endOfInput step =>
      cases er
      exact ⟨_,_,.empty step⟩
    | @next s t a r step _ ih =>
      cases r with
      | more => cases er
      | done ys =>
        cases er
        obtain ⟨_,_,later⟩ := ih (xs := ys) rfl
        exact ⟨_,_,.item step later⟩
  · rintro ⟨n,t,h⟩
    generalize wd : Demand.all = d at h
    generalize wr : Stop.exhausted = r at h
    induction h with
    | empty a => exact .endOfInput a
    | fault | first => cases wr
    | progress a _ ih => exact .progress a (ih wd wr)
    | item a _ ih => exact .next (r := .done _) a (ih wd wr)

theorem one {x : A} :
    once (answers p s) (.done [x]) ↔ ∃ n t, Reads p .first s n [x] .cut t := by
  rw [once_singleton]
  constructor
  · rintro ⟨r,h,e⟩
    change Seen p s r at h
    induction h with
    | pause | endOfInput => cases e
    | progress step _ ih =>
      obtain ⟨_,_,later⟩ := ih e
      exact ⟨_,_,.progress step later⟩
    | next step _ _ =>
      rw [Report.prepend_visible] at e
      cases e
      exact ⟨_,_,.first step⟩
  · rintro ⟨n,t,h⟩
    generalize wd : Demand.first = d at h
    generalize wr : Stop.cut = r at h
    generalize wx : [x] = xs at h
    induction h with
    | empty | fault => cases wr
    | item => cases wd
    | progress step _ ih =>
      obtain ⟨r,seen,hd⟩ := ih wd wr wx
      exact ⟨r,Seen.progress step seen,hd⟩
    | first step =>
      cases wx
      exact ⟨.more [x],Seen.next (r := .more []) step (.pause _),rfl⟩

theorem empty :
    once (answers p s) (.done []) ↔ ∃ n t, Reads p .first s n [] .exhausted t := by
  rw [once_empty]
  change Seen p s (.done []) ↔ _
  rw [done]
  constructor
  · rintro ⟨_,_,h⟩
    rcases h.earlier with ⟨_,early⟩ | ⟨_,_,_,_,bad,_⟩
    · exact ⟨_,_,early⟩
    · cases bad
  · rintro ⟨n,t,h⟩
    generalize wd : Demand.first = d at h
    generalize wr : Stop.exhausted = r at h
    generalize wx : ([] : List A) = xs at h
    induction h with
    | empty step => exact ⟨_,_,.empty step⟩
    | first | fault => cases wr
    | item => cases wd
    | progress step _ ih =>
      obtain ⟨_,_,g⟩ := ih wd wr wx
      exact ⟨_,_,.progress step g⟩

/-- Both directions include the actual final provider state and the
charge. Neither an allocation failure nor a scheduler timeout qualifies. -/
theorem collection (b : Multiset A) :
    ends (answers p s) b ↔ ∃ n t xs,
      Polling.start p .all (n+1) s = result p .all n xs .exhausted t ∧ (xs : Multiset A) = b := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨n,t,g⟩ := done.mp h
    exact ⟨n,t,xs,g.exact,rfl⟩
  · rintro ⟨n,t,xs,h,rfl⟩
    exact ⟨xs,done.mpr ⟨n,t,((finishes_iff _).mp h).2⟩,rfl⟩

theorem first_answer (x : A) :
    once (answers p s) (.done [x]) ↔ ∃ n t,
      Polling.start p .first (n+1) s = result p .first n [x] .cut t := by
  simp only [one,finishes_iff,Nat.lt_succ_self,true_and]

theorem absence :
    (answers p s) (.done []) ↔ ∃ n t,
      Polling.start p .first (n+1) s = result p .first n [] .exhausted t := by
  rw [← once_empty (answers p s),empty]
  simp only [finishes_iff,Nat.lt_succ_self,true_and]

theorem no_false_absence {n xs e t} (failure : Reads p .all s n xs (.failed e) t) (b : Multiset A) :
    ¬ends (answers p s) b := by
  rintro ⟨_,obs,_⟩
  obtain ⟨_,_,run⟩ := done.mp obs
  have wrong := (failure.unique run).2.2.1
  cases wrong

end Mettapedia.GSLT.Compilation.BottomUp.Cursor
