module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.InquiryRoles
public import Mettapedia.Ethics.ReciprocalVisitChoice

/-!
# An authorized visit as a coalition problem

Two independent providers can identify who needs the visit. Each person
controls their own reply channel. An invitation can be declined; a silent
recipient is not classified as declining. The choice of provider and
participation by the recipient play different roles.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.VisitCoalition

open Mettapedia.Ethics.ContingentChoice
open Mettapedia.Ethics.ReciprocalVisitChoice
open InquiryRoles

inductive Member where
  | localGuide | coordinator | ari | bea
  deriving DecidableEq, Repr

def owner : Person → Member
  | .ari => .ari
  | .bea => .bea

def offers : Member → Inquiry → Bool
  | .localGuide, .inspect | .coordinator, .inspect => true
  | m, .ask p => decide (m = owner p)
  | _, _ => false

def team (xs : List Member) := restrict visitProblem (enables offers xs)

def staffed (xs : List Member) :=
  (.localGuide ∈ xs ∨ .coordinator ∈ xs) ∧ .ari ∈ xs ∧ .bea ∈ xs

variable {xs : List Member} {n : ℕ}

theorem canInspect :
    enables offers xs .inspect = true ↔ .localGuide ∈ xs ∨ .coordinator ∈ xs := by
  rw [enables,List.any_eq_true]
  constructor
  · rintro ⟨i,mem,ok⟩
    cases i <;> simp_all [offers]
  exact fun h => h.elim (fun m => ⟨_,m,rfl⟩) (fun m => ⟨_,m,rfl⟩)

theorem canAsk (p : Person) :
    enables offers xs (.ask p) = true ↔ owner p ∈ xs := by
  rw [enables,List.any_eq_true]
  cases p <;> constructor
  all_goals first
    | rintro ⟨i,mem,ok⟩; cases i <;> simp_all [offers,owner]
    | exact fun m => ⟨_,m,rfl⟩

theorem sufficient (ok : staffed xs) : team xs = visitProblem := by
  have full : enables offers xs = fun _ => true := by
    funext q
    cases q with
    | inspect => exact canInspect.mpr ok.1
    | ask p =>
      apply (canAsk p).mpr
      cases p
      · exact ok.2.1
      exact ok.2.2
  rw [team,full]
  rfl

private theorem need_guide (p : Plan Action Inquiry Seen n)
    (safe : ∀ w ∈ initial, (team xs).works p w) :
    .localGuide ∈ xs ∨ .coordinator ∈ xs := by
  by_contra absent
  have sub : ∀ q, enables offers xs q = true → (q != Inquiry.inspect) = true := by
    rintro (_|q) can
    · exact (absent (canInspect.mp can)).elim
    rfl
  have weakened (w) (m : w ∈ initial) : withoutInspection.works p w :=
    relax visitProblem sub (safe w m)
  exact conversation_cannot_replace_inspection p []
    ⟨weakened ⟨.ari,.no,[]⟩ (by decide),weakened ⟨.bea,.no,[]⟩ (by decide)⟩

/-- No number of consultations with the guide and the other person
    supplies this person's receipt. -/
theorem need_reply (who : Person) (absent : owner who ∉ xs)
    (plan : Plan Action Inquiry Seen n) (w : World) (intended : w.needs = who)
    (missing : ∀ r, (who,r) ∉ w.received) : ¬ (team xs).works plan w := by
  let region : Set World := {v | v.needs = who ∧ ∀ r, (who,r) ∉ v.received}
  apply (team xs).no_plan_in_trap region _ _ plan ⟨intended,missing⟩
  · intro v hv a _ accepted
    have facts : recipient a = v.needs ∧ (recipient a,required a) ∈ v.received :=
      of_decide_eq_true accepted
    exact hv.2 _ ((facts.1.trans hv.1) ▸ facts.2)
  · intro v hv q _ usable
    cases q with
    | inspect => exact ⟨(.need v.needs,v),List.mem_cons_self,hv⟩
    | ask other =>
      have accessible : (visitProblem.mayAsk v (.ask other) &&
          enables offers xs (.ask other)) = true := (Bool.and_eq_true_iff.mp usable).1
      have avail := (canAsk other).mp (Bool.and_eq_true_iff.mp accessible).2
      have ne : other ≠ who := fun e => absent (e ▸ avail)
      have irrelevant : other ≠ v.needs := fun e => ne (e.trans hv.1)
      let next := {v with received := (other,.no) :: v.received}
      exact ⟨(.answer other .no,next),by simp [team,restrict,visitProblem,responds,irrelevant,next],
        hv.1,fun r => by simp [next, Ne.symm ne, hv.2]⟩

private theorem live : ∃ w, w ∈ initial := ⟨_,List.mem_cons_self⟩

/-- Capability and time are separate, sharp requirements. This covers
    all rosters, including repeated occurrences of a provider. -/
theorem characterization (xs : List Member) (n : ℕ) :
    (team xs).solvable n initial = true ↔ 2 ≤ n ∧ staffed xs := by
  constructor
  · intro can
    obtain ⟨plan,safe⟩ := ((team xs).solvable_iff n initial live).mp can
    have minTime : 2 ≤ n := by
      by_contra insufficient
      have ok : visitProblem.solvable n initial = true :=
        (visitProblem.solvable_iff _ _ live).mpr
          ⟨plan,fun w h => ((works_iff ..).mp (safe w h)).1⟩
      have one := more_time visitProblem (m := 1) (by omega) ok
      rw [two_inquiries_are_necessary_and_sufficient.1] at one
      cases one
    have turns (who : Person) : owner who ∈ xs := by
      by_contra absent
      exact need_reply who absent plan ⟨who,.no,[]⟩ rfl (by simp)
        (safe _ (by cases who <;> decide))
    exact ⟨minTime,need_guide plan safe,turns .ari,turns .bea⟩
  rintro ⟨budget,ok⟩
  rw [sufficient ok]
  exact more_time visitProblem budget two_inquiries_are_necessary_and_sufficient.2

open Mettapedia.GSLT.Dynamics.IndexedPolynomialProtocol

theorem progress_iff (xs : List Member) (n : ℕ) :
    (∃ next, (lts (ChoiceInteraction.protocol (team xs))).Step
      (.deliberating n initial) next) ↔ 2 ≤ n ∧ staffed xs :=
  (ChoiceInteraction.progress_iff ..).trans (characterization xs n)

theorem two_teams :
    (team [.ari,.bea,.localGuide]).solvable 2 initial = true ∧
    (team [.ari,.bea,.coordinator]).solvable 2 initial = true :=
  ⟨(characterization ..).mpr ⟨le_rfl,by simp [staffed]⟩,
   (characterization ..).mpr ⟨le_rfl,by simp [staffed]⟩⟩

theorem guides_do_not_replace_bea (n : ℕ) :
    (team [.ari,.localGuide,.coordinator]).solvable n initial = false := by
  apply Bool.eq_false_iff.mpr
  intro can
  have staffedTeam := ((characterization ..).mp can).2
  simp [staffed] at staffedTeam

theorem silent (xs : List Member) (plan : Plan Action Inquiry Seen n) (p : Person) :
    ¬ (team xs).works plan ⟨p,.silent,[]⟩ := fun ok =>
  silence_blocks_every_plan plan _ rfl (by simp) ((works_iff ..).mp ok).1

end Mettapedia.CognitiveArchitecture.CollectiveAgency.VisitCoalition
