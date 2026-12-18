module

public import Mettapedia.Languages.MeTTa.Relay.Diagnosis

/-!
# When a diagnosis explains its own history

A deterministic handler predicts a path, not a vote by a participant.
The subject of prediction is the typed footprint of a transcript; the
submitted messages, their authors and live permissions are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Forecast

open Handler Channel Journal Diagnosis

variable {Q A W : Type} {R : Q → Type}

abbrev Strategy (R : Q → Type) (A : Type) := Adaptive.Menu R A → Option Bool

/-- Only completed findings are predicted. A missing reading, failed
branch or neutral strategy supplies no evidence for a finding. -/
def predict (w : World R) (s : Strategy R A) : Program Q R A → Option (Tape R × A)
  | .ret a => some ([], a)
  | .fail => none
  | .choose p q =>
    match s (Adaptive.menu p q) with
    | none => none
    | some true => (predict w s p).map fun (t,a) => (.left :: t, a)
    | some false => (predict w s q).map fun (t,a) => (.right :: t, a)
  | .ask q k =>
    match w q with
    | none => none
    | some x => (predict w s (k x)).map fun (t,a) => (.saw q (.ok x) :: t, a)

def supportedBy (w : World R) (es : List (Adaptive.Event W R)) : Prop :=
  ∀ e ∈ es.map Adaptive.Event.erase, supported (predicted w) e

section Transcript

variable [DecidableEq Q] [∀ q, DecidableEq (R q)]
  {decode : Decoder W R} {i : ℕ} {es : List (Adaptive.Event W R)}
  {p t : Program Q R A} {xs : List (Adaptive.Choice R A)}

/-- Computing from the root with a candidate world checks precisely
the observed readings, decisions and remaining computation. The prefix
was already checked against the receiving interpretation. -/
theorem prefix_iff (w : World R) (s : Strategy R A)
    (cut : Adaptive.review decode i p es = some (t,xs)) (tail : Tape R) (a : A) :
    predict w s p = some (es.map Adaptive.Event.erase ++ tail, a) ↔
      supportedBy w es ∧ Adaptive.audit s xs ∧ predict w s t = some (tail,a) := by
  induction es generalizing p i xs with
  | nil => simp [Adaptive.review] at cut; simp [cut,supportedBy,Adaptive.audit]
  | cons e es ih =>
    cases e <;> cases p <;> try contradiction
    · rename_i j b l r
      simp only [Adaptive.review] at cut
      split at cut
      · simp only [Option.map_eq_some_iff] at cut
        obtain ⟨⟨u,ys⟩, rest, eq⟩ := cut
        cases eq
        have step := ih rest
        cases b <;> cases vote : s (Adaptive.menu l r) with
        | none =>
          simp [predict,vote,Adaptive.audit]
        | some side =>
          cases side <;> simp only [Adaptive.menu, ↓reduceIte, Bool.false_eq_true] at step <;>
            simp [predict,vote,Adaptive.Event.erase,step,Adaptive.audit,
              supportedBy,supported]
      · contradiction
    · rename_i e q k
      rcases e with ⟨j,h,d,x⟩
      simp only [Adaptive.review] at cut
      split at cut
      · rename_i eq
        subst h
        split at cut
        · have step := ih cut
          cases reply : w q with
          | none => simp [predict,reply,supportedBy,Adaptive.Event.erase,Consultation.Entry.event,
              supported,predicted]
          | some y =>
            by_cases eq : y = x
            · subst y
              simp [predict,reply,Adaptive.Event.erase,Consultation.Entry.event,
                supportedBy,supported,predicted,step]
            · simp [predict,reply,Adaptive.Event.erase,Consultation.Entry.event,
                supportedBy,supported,predicted,eq,Ne.symm eq]
        · contradiction
      · contradiction

theorem agrees_iff {a : A} (w : World R) (s : Strategy R A)
    (cut : Adaptive.review decode i p es = some (.ret a,xs)) :
    predict w s p = some (es.map Adaptive.Event.erase,a) ↔
      supportedBy w es ∧ Adaptive.audit s xs := by
  simpa [predict] using prefix_iff w s cut [] a

theorem identifies {a : A} {w : World R} {n : ℕ} (target : A)
    (cut : Adaptive.review decode i p es = some (.ret a,xs))
    (ok : Correct w target p n) (fits : supportedBy w es) :
    a = target ∧ cost (es.map Adaptive.Event.erase) ≤ n := by
  have observed : (es.map Adaptive.Event.erase, some (.ok a)) ∈ paths (predicted w) p := by
    rw [exact_replay]
    exact ⟨by simpa [replay,finish] using Adaptive.suffix decode cut [],fits⟩
  simpa using ok _ observed

end Transcript

/-- The order matters: a diagnosis returns the position of a hypothesis. -/
def Covers (p : Program Q R ℕ) (n : ℕ) : ℕ → List (World R) → Type
  | _, [] => Unit
  | i, w :: ws => Identifies w i p n × Covers p n (i+1) ws

theorem covers_iff (p : Program Q R ℕ) (n base : ℕ) (rows : List (World R)) :
    Nonempty (Covers p n base rows) ↔
      ∀ j w, rows[j]? = some w → Correct w (base + j) p n := by
  induction rows generalizing base with
  | nil => simp [Covers]; exact ⟨()⟩
  | cons w ws ih =>
    rw [Covers, nonempty_prod, identifies_iff, ih]
    constructor
    · rintro ⟨first,rest⟩ (_ | j) y h
      · simp at h; subst y; exact first
      · simpa [Nat.add_assoc,Nat.add_comm 1] using rest j y h
    · intro h
      exact ⟨h 0 w rfl, fun j y ok => by
        simpa [Nat.add_assoc,Nat.add_comm 1] using h (j+1) y ok⟩

def Predicts (rows : List (World R)) (p : Program Q R ℕ)
    (s : Strategy R ℕ) (tape : Tape R) (result : ℕ) : Prop :=
  ∃ w, rows[result]? = some w ∧ predict w s p = some (tape,result)

variable [DecidableEq Q] [∀ q, DecidableEq (R q)]
    {decode : Decoder W R} {rows : List (World R)} {p : Program Q R ℕ}
    {i result limit : ℕ} {es : List (Adaptive.Event W R)}
    {xs : List (Adaptive.Choice R ℕ)}

/-- Once the entire client is certified, to check that *some*
candidate actually predicts a completed transcript it suffices to
look up just the returned row. This also checks the selector. -/
theorem one_lookup (s : Strategy R ℕ)
    (coverage : Covers p limit 0 rows)
    (cut : Adaptive.review decode i p es = some (.ret result,xs)) :
    Predicts rows p s (es.map Adaptive.Event.erase) result ↔
      (∃ (j : ℕ) (w : World R), rows[j]? = some w ∧ supportedBy w es) ∧ Adaptive.audit s xs := by
  constructor
  · rintro ⟨w, present, forecast⟩
    obtain ⟨support,choices⟩ := (agrees_iff w s cut).mp forecast
    exact ⟨⟨result,w,present,support⟩,choices⟩
  · rintro ⟨⟨j,w,idx,support⟩,choices⟩
    have correct := (covers_iff ..).mp ⟨coverage⟩ j w idx
    have eq := (identifies _ cut correct support).1
    rw [Nat.zero_add] at eq
    exact ⟨w, eq.symm ▸ idx, (agrees_iff w s cut).mpr ⟨support,choices⟩⟩

theorem unique {s : Strategy R ℕ} (coverage : Covers p limit 0 rows)
    (cut : Adaptive.review decode i p es = some (.ret result,xs))
    (ok : Predicts rows p s (es.map Adaptive.Event.erase) result) :
    Adaptive.audit s xs ∧ cost (es.map Adaptive.Event.erase) ≤ limit ∧
    ∀ j : ℕ, (∃ w, rows[j]? = some w ∧ supportedBy w es) ↔ j = result := by
  obtain ⟨⟨j,w,idx,support⟩,choices⟩ := (one_lookup s coverage cut).mp ok
  have every := (covers_iff ..).mp ⟨coverage⟩
  have witness := identifies _ cut (every _ _ idx) support
  refine ⟨choices, witness.2, fun n => ⟨?_,?_⟩⟩
  · rintro ⟨v,at_n,fits⟩
    simpa using (identifies _ cut (every _ _ at_n) fits).1.symm
  · rintro rfl
    have eq : n = j := by simpa using witness.1
    exact ⟨w,eq.symm ▸ idx,support⟩

namespace Controls

abbrev Bits (_ : Bool) := Bool
def dark : World Bits := fun _ => some false
def bright : World Bits := fun _ => some true
def decodeBit : Decoder Bool Bits := fun _ x => .ok x
def preferLeft : Strategy Bits ℕ := fun _ => some true
def light : List (Adaptive.Event Bool Bits) := [.read ⟨0,false,⟨12,true⟩,true⟩]
def guess : Program Bool Bits ℕ := .ask false (fun _ => .ret 0)

theorem unmatched :
    Nonempty (Covers guess 1 0 [dark]) ∧
    Adaptive.review decodeBit 0 guess light = some (.ret 0,[]) ∧
    ¬ Predicts [dark] guess preferLeft (light.map Adaptive.Event.erase) 0 := by
  refine ⟨⟨⟨⟨rfl⟩,()⟩⟩,rfl,?_⟩
  rintro ⟨w,h,ok⟩
  have : w = dark := (Option.some.inj h).symm
  subst w
  simp [predict,dark,guess,light,Adaptive.Event.erase,Consultation.Entry.event] at ok

/-- If the all-world obligation is dropped, an observed return need
not even name the model supporting the experiment. -/
theorem wrong_index :
    Adaptive.review decodeBit 0 guess light = some (.ret 0,[]) ∧
    supportedBy bright light ∧
    ¬ Predicts [dark,bright] guess preferLeft (light.map Adaptive.Event.erase) 0 ∧
    ¬ Nonempty (Covers guess 1 0 [dark,bright]) := by
  refine ⟨rfl,?_,?_,?_⟩
  · simp [supportedBy, light, predicted, bright, supported, Adaptive.Event.erase,
      Consultation.Entry.event]
  · rintro ⟨w,h,ok⟩
    exact unmatched.2.2 ⟨w,h,ok⟩
  · rintro ⟨h⟩
    exact Nat.zero_ne_one h.2.1.down

theorem matching :
    Nonempty (Covers guess 1 0 [bright]) ∧
    Predicts [bright] guess preferLeft (light.map Adaptive.Event.erase) 0 :=
  ⟨⟨⟨⟨rfl⟩,()⟩⟩,bright,rfl,rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.Relay.Forecast
