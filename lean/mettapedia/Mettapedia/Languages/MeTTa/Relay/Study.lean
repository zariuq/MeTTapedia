module

public import Mettapedia.Languages.MeTTa.Relay.Consultation

/-!
# Repeated experiments over dependent questions

A repeated sub-study has one description but schedules two
consultations. The program and the agenda are constructed separately.
The ordinal is the position among all visits, including internal nodes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Study

open Handler Channel Consultation

variable {Q A B W : Type} {R : Q → Type}

inductive Script (Q : Type) where
  | sample : Q → Script Q
  | again : Script Q → Script Q
  | followed : Script Q → Script Q → Script Q
  deriving DecidableEq

abbrev Site := ℕ × List Bool

def visits : Script Q → List Bool → List (List Bool × Option Q)
  | .sample q, p => [(p,some q)]
  | .again t, p =>
    let sub := visits t (p ++ [false])
    (p,none) :: (sub ++ sub)
  | .followed l r, p =>
    (p,none) :: (visits l (p ++ [false]) ++ visits r (p ++ [true]))

def address : List (List Bool × Option Q) → ℕ → List (Site × Q)
  | [], _ => []
  | (_,none) :: xs, n => address xs (n+1)
  | (path,some q) :: xs, n => ((n,path),q) :: address xs (n+1)

def agenda (s : Script Q) := address (visits s []) 0

def compile (R : Q → Type) : Script Q → Program Q R (Sigma R)
  | .sample q => .ask q fun v => .ret ⟨q,v⟩
  | .again t => let client := compile R t; continueWith (fun _ => client) client
  | .followed l r => continueWith (fun _ => compile R r) (compile R l)

/-- A program consumes this word regardless of the answers received.
The result, and the reply types, need not be constant. -/
inductive Calls : Program Q R A → List Q → Prop where
  | done (x : A) : Calls (.ret x) []
  | request {q : Q} {k : R q → Program Q R A} {qs : List Q}
      (rest : ∀ v, Calls (k v) qs) : Calls (.ask q k) (q :: qs)

theorem Calls.seq {p : Program Q R A} {l r : List Q}
    (first : Calls p l) {f : A → Program Q R B}
    (second : ∀ a, Calls (f a) r) : Calls (continueWith f p) (l ++ r) := by
  induction first with
  | done x => exact second x
  | request _ ih => exact .request ih

theorem addresses (rows : List (List Bool × Option Q)) (n : ℕ) :
    (address rows n).map Prod.snd = rows.filterMap Prod.snd := by
  induction rows generalizing n with
  | nil => rfl
  | cons row _ ih =>
    obtain ⟨p,_ | q⟩ := row <;> simp [address,ih]

theorem correct (R : Q → Type) (s : Script Q) :
    Calls (compile R s) ((agenda s).map Prod.snd) := by
  unfold agenda
  rw [addresses]
  suffices all : ∀ p, Calls (compile R s) ((visits s p).filterMap Prod.snd) from all []
  induction s with
  | sample q => exact fun _ => .request (fun _ => .done _)
  | again t ih =>
    intro p
    simp only [visits, List.filterMap_cons_none, List.filterMap_append]
    exact (ih _).seq (fun _ => ih _)
  | followed l r left right =>
    intro p
    simp only [visits, List.filterMap_cons_none, List.filterMap_append]
    exact (left _).seq (fun _ => right _)

section Checked

variable [DecidableEq Q] {K : Type}

theorem Calls.complete {p : Program Q R A} {word : List Q}
    (calls : Calls p word) (events : List (Entry K W R)) :
    (∃ x, resume p events = some (.ret x)) ↔ events.map Entry.question = word := by
  induction calls generalizing events with
  | done x => cases events <;> simp [resume]
  | @request q k qs _ ih =>
    cases events with
    | nil => simp [resume]
    | cons e es =>
      rcases e with ⟨i,u,d,v⟩
      by_cases eq : u = q
      · subst u; simpa [resume] using ih v es
      · simp [resume, eq]

theorem completed [∀ q, DecidableEq (R q)] (decode : Decoder W R) (s : Script Q)
    (events : List (Entry Site W R)) :
    (∃ x, review decode (compile R s) ((agenda s).map Prod.fst) events = some (.ret x, [])) ↔
      events.map Entry.site = (agenda s).map Prod.fst ∧
      events.map Entry.question = (agenda s).map Prod.snd ∧ ∀ e ∈ events, Fits decode e := by
  simp only [review_exact, List.append_nil, exists_and_left, (correct R s).complete]
  exact ⟨fun ⟨hs,hv,hq⟩ => ⟨hs.symm,hq,hv⟩, fun ⟨hs,hq,hv⟩ => ⟨hs.symm,hv,hq⟩⟩

end Checked

def word (s : Script Q) := (agenda s).map Prod.snd

theorem word_visits (s : Script Q) (p : List Bool) :
    (visits s p).filterMap Prod.snd = word s := by
  unfold word agenda
  rw [addresses]
  induction s generalizing p with
  | sample => rfl
  | again x ih =>
    simp only [visits, List.filterMap_cons_none, List.filterMap_append]
    rw [ih (p ++ [false]), ih ([] ++ [false])]
  | followed x y left right =>
    simp only [visits, List.filterMap_cons_none, List.filterMap_append]
    rw [left (p ++ [false]), left ([] ++ [false]), right (p ++ [true]), right ([] ++ [true])]

theorem word_double (s : Script Q) :
    word (.again s) = word s ++ word s := by
  rw [← word_visits _ []]
  simp only [visits, List.filterMap_cons_none, List.filterMap_append, word_visits]

theorem word_followed (a b : Script Q) :
    word (.followed a b) = word a ++ word b := by
  rw [← word_visits _ []]
  simp only [visits, List.filterMap_cons_none, List.filterMap_append, word_visits]

/-- Divide a nonempty experiment into halves. Keep one sub-study
when the two halves agree; its program still asks twice. -/
def pack [DecidableEq Q] (xs : List Q) (nonempty : xs ≠ []) : {s : Script Q // word s = xs} :=
  match xs with
  | [] => False.elim (nonempty rfl)
  | [q] => ⟨.sample q,rfl⟩
  | x :: y :: ys =>
    let all := x :: y :: ys
    let i := all.length / 2
    have size : 2 ≤ all.length := by simp [all]
    have l : all.take i ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_take,List.length_nil] at this
      unfold i at this; omega
    have r : all.drop i ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_drop,List.length_nil] at this
      unfold i at this; omega
    let a := pack (all.take i) l
    if eq : all.take i = all.drop i then
      ⟨.again a.val, by rw [word_double, a.property, eq]; exact eq ▸ all.take_append_drop i⟩
    else
      let b := pack (all.drop i) r
      ⟨.followed a.val b.val, by
        rw [word_followed, a.property, b.property]
        exact all.take_append_drop i⟩
termination_by xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem pack_program [DecidableEq Q] (R : Q → Type) (xs : List Q) (h : xs ≠ []) :
    Calls (compile R (pack xs h).val) xs := by
  have semantics : Calls (compile R (pack xs h).val) (word (pack xs h).val) := correct ..
  rwa [(pack xs h).property] at semantics

/-- Emit one request now. A continuation postpones the next
request; only the last answer is returned to the calling program. -/
def stream (R : Q → Type) : Q → List Q → Program Q R (Sigma R)
  | q, [] => .ask q fun v => .ret ⟨q,v⟩
  | q, j::js => .ask q fun _ => stream R j js

theorem stream_append (R : Q → Type) (q : Q) (qs : List Q) (r : Q) (rs : List Q) :
    continueWith (fun _ => stream R r rs) (stream R q qs) =
      stream R q (qs ++ r :: rs) := by
  induction qs generalizing q with
  | nil => rfl
  | cons j js ih =>
    simp only [stream, List.cons_append, continueWith, ih]

/-- Equality as programs, not just of their question words. This also
fixes the dependent return and all responses to a changing server. -/
theorem staged (R : Q → Type) (s : Script Q) :
    ∃ q qs, word s = q :: qs ∧ compile R s = stream R q qs := by
  induction s with
  | sample q => exact ⟨q,[],rfl,rfl⟩
  | again t ih =>
    obtain ⟨q,qs,h,eq⟩ := ih
    refine ⟨q,qs ++ q :: qs,?_,?_⟩
    · rw [word_double,h,List.cons_append]
    · rw [compile,eq]
      exact stream_append ..
  | followed l r left right =>
    obtain ⟨q,qs,h,eq⟩ := left
    obtain ⟨v,vs,hv,ev⟩ := right
    refine ⟨q,qs ++ v :: vs,?_,?_⟩
    · rw [word_followed,h,hv,List.cons_append]
    · rw [compile,eq,ev,stream_append]

theorem pack_stream [DecidableEq Q] (R : Q → Type) (q : Q) (qs : List Q) :
    compile R (pack (q :: qs) (by simp)).val = stream R q qs := by
  obtain ⟨r,rs,h,eq⟩ := staged R (pack (q :: qs) (by simp)).val
  rw [(pack _ _).property] at h
  cases h
  exact eq

namespace Controls

open Mettapedia.CognitiveArchitecture.GodelClaw.GateChain
open Mettapedia.Machines.VersionedValidation.DeferredStep

local instance (n : ℕ) : DecidableEq (Evidence n) := inferInstanceAs (DecidableEq (Fin (n+1)))

def experiment : Script ℕ := .again (.sample 1)
def first : Site := (1,[false])
def second : Site := (2,[false])
def reading (i : Site) : Entry Site ℕ Evidence := ⟨i,1,⟨7,0⟩,⟨0,by decide⟩⟩
def data := [reading first, reading second]

def verified (flip : Bool) (xs : List (Entry Site ℕ Evidence)) :=
  (review (Channel.Controls.decode flip) (compile Evidence experiment)
      ((agenda experiment).map Prod.fst) xs).isSome

theorem separate :
    agenda experiment = [(first,1),(second,1)] ∧ verified false data = true ∧
    verified false [reading first, reading first] = false ∧ verified true data = false := by
  decide

def permissions (rev : ℕ) : List (Gate (Site × ℕ)) :=
  [fun (i, _) => decide (i.1 = 1 ∨ rev ≠ 1)]

def openCell : State (Cell ℕ) := ⟨.waiting,0,∅,∅⟩

def selected : Selection (Channel.Controls.decode false) permissions second 1 :=
  ⟨⟨4,0,LivePolicy.approve (by decide)⟩,openCell,⟨7,0⟩,9,
   post ⟨7,0⟩,⟨4,9,0,⟨7,0⟩,.delivered ⟨7,0⟩⟩,rfl,by decide⟩

theorem changed_permission :
    selected.release 0 openCell = some (reading second,
      ⟨.delivered ⟨7,0⟩,1,∅,{9}⟩) ∧
    selected.release 1 openCell = none ∧
    chainAllows (permissions 2) (second,1) = true ∧
    selected.release 2 openCell = none ∧
    verified false data = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.Relay.Study
