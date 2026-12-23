module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultCompetition

/-!
# One stored rule, several competing matches

The expert can be direct or consulted through a referral. All priorities
below arise from the matching recommendations. The same stored code and
same prior apply to every occurrence on either route.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Decisions

open Interface (Frames)
open Worlds.Packages (Term extend)
open Bindings.Search (Trace Valid Last)
open LocalProgram (execute consistent evaluate Event best)
open MeTTaCalculus.OccurrenceCommits

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type} (X : Frames Tm Hom)

variable (a : Obj) (xs ys : List Offer)

def direct (o : Offer) :
    Transcript (start (Tm := Tm) a (.expert xs) ys) Hom :=
  Markets.reply X a xs ys .first o

def referral (o : Offer) :
    Transcript (start (Tm := Tm) a (.refer 2) ys) Hom :=
  let v : Opinion := (o,some 2)
  let d := report X a arg v
  ⟨some (.inr .task),⟨some (.inr (.refer 2)),
    ⟨Sum.inr 2,Sum.inr (2,⟨some (.inr (.expert ys)),⟨v,⟨d,d⟩⟩⟩)⟩⟩⟩

theorem lengths (o : Offer) :
    (log (start (Tm := Tm) a (.expert xs) ys) arg (direct X a xs ys o)).length = 4 ∧
    (log (start (Tm := Tm) a (.refer 2) ys) arg (referral X a ys o)).length = 6 := by
  exact ⟨rfl,rfl⟩

theorem probes (o : Offer) :
    Access.reads (log (start (Tm := Tm) a (.expert xs) ys) arg (direct X a xs ys o)) =
      [.slot 0,.slot 1] ∧
    Access.reads (log (start (Tm := Tm) a (.refer 2) ys) arg (referral X a ys o)) =
      [.slot 0,.slot 1,.slot 2] := by
  exact ⟨rfl,rfl⟩

theorem direct_iff (t : Transcript (start (Tm := Tm) a (.expert xs) ys) Hom) :
    t ∈ results X (start a (.expert xs) ys) arg ↔
      ∃ o ∈ xs, o.eligible = true ∧ direct X a xs ys o = t := by

  exact Markets.issued_iff X a xs ys .first t

theorem referral_iff (t : Transcript (start (Tm := Tm) a (.refer 2) ys) Hom) :
    t ∈ results X (start a (.refer 2) ys) arg ↔
      ∃ o ∈ ys, o.eligible = true ∧ referral X a ys o = t := by
  rw [checked]
  rcases t with ⟨u,v,w,t⟩
  change some (.inr Row.task) = u ∧ some (.inr (.refer 2)) = v ∧
    w ∈ menu X a .primary (u,v) ∧ _ ↔ _
  constructor
  · rintro ⟨rfl,rfl,h,ok⟩
    obtain rfl := List.mem_singleton.mp h
    rcases t with ⟨b,t⟩|⟨j,r,v,d,e⟩
    · cases ok.1
    obtain ⟨tag,hslot,hread,hpost,ret⟩ := ok
    cases tag
    change some (.inr (.expert ys)) = r at hslot
    subst r
    change v ∈ menu X a .consult (2,some (.inr (.expert ys))) at hread
    obtain ⟨o,m,rfl⟩ := List.mem_map.mp hread
    obtain ⟨fo,yes⟩ := List.mem_filter.mp m
    change d ∈ [report X a arg (o,some 2)] at hpost
    change d = e at ret
    obtain rfl := List.mem_singleton.mp hpost
    cases ret
    exact ⟨o,fo,yes,rfl⟩
  · rintro ⟨o,fo,yes,h⟩
    cases h
    exact ⟨rfl,rfl,List.mem_singleton.mpr rfl,rfl,rfl,
      List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨fo,yes⟩,rfl⟩,List.mem_singleton.mpr rfl,rfl⟩

def offer (o : Offer) (m : o ∈ xs) (h : o.eligible = true) :
    Event (D X) (WorldAt a xs ys) :=
  Markets.issue X a xs ys .first o m h

theorem admissible (o : Offer) (m : o ∈ xs) (h : o.eligible = true) :
    (A X).allows (offer X a xs ys o m h) := by

  exact Markets.allowed X a xs ys .first o m h

theorem strength (o : Offer) (m : o ∈ xs) (h : o.eligible = true) :
    evaluate (D X) (WorldAt a xs ys) (pricing X 1) (offer X a xs ys o m h) = o.priority := by

  exact Markets.priority X a xs ys .first o m h

/-- All eligible alternatives for the same caller and the same stored
site come from the original list. -/
theorem classified (e : Event (D X) (WorldAt a xs ys)) (h : e.input = arg) :
    ∃ (o : Offer) (m : o ∈ xs) (ok : o.eligible = true), e = offer X a xs ys o m ok := by

  exact Markets.exact_replies X a xs ys .first e h

def sameRequest (s : World Tm) (f g : Event (D X) s) := f.input = g.input

theorem winner_iff (o : Offer) (m : o ∈ xs) (h : o.eligible = true) :
    (best (extend X Row) (consistent (extend X Row)) (D X) (pricing X 1)
      (sameRequest X)).allows (offer X a xs ys o m h) ↔
      ∀ p ∈ xs, p.eligible = true → p.priority ≤ o.priority := by
  constructor
  · intro win p hp ok
    have le := win.2 (offer X a xs ys p hp ok) (admissible X a xs ys p hp ok) rfl
    change ¬ evaluate (D X) _ (pricing X 1) (offer X a xs ys o m h) <
        evaluate (D X) _ (pricing X 1) (offer X a xs ys p hp ok) at le
    rw [strength,strength] at le
    exact Nat.le_of_not_gt le
  · intro top
    refine ⟨admissible X a xs ys o m h,?_⟩
    intro g _ rival
    obtain ⟨p,hp,ok,rfl⟩ := classified X a xs ys g (Eq.symm rival)
    change ¬ evaluate (D X) _ (pricing X 1) (offer X a xs ys o m h) <
        evaluate (D X) _ (pricing X 1) (offer X a xs ys p hp ok)
    rw [strength,strength]
    exact Nat.not_lt_of_ge (top p hp ok)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Decisions
