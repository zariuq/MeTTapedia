module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SchematicRows.SharedAdmission

/-!
# Every firing on the shared image is an original firing

The correspondence is onto firing data, not only onto successful examples.
The added row-use witnesses have a unique constructor on shared labels. Hence
the two constructions agree on all admissions and actual successor states.
A shared firing names a rule, not a site: the original firings over it are
counted by the occurrences of its rule (`lift_eq_iff`), and for a set of rules
the correspondence is a bijection (`firing_bijection`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SchematicRows.Shared

open Interface (Frames)

universe uO uT uH uE uOcc
variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom} {P : RuleSyntax.Program Tm}

/-- **The original firing of a shared firing, at an occurrence of its rule.** The shared firing does
not name the site: it is the same for every occurrence of the rule. -/
def forgetAt (s : RuleSyntax.State Tm O) (f : Firing O E (program P) (State.ofShared s))
    (occurrence : P.Occurrences f.rule.basic) : RuleSyntax.Firing O E P s.frame :=
  ⟨f.rule.basic, occurrence, f.ext, f.opening, f.selection, f.seen⟩

theorem state_injective : Function.Injective (State.ofShared (Tm := Tm) (O := O)) := by
  intro first second same
  cases first with
  | mk a knowledge present label =>
    cases second with
    | mk b otherKnowledge otherPresent otherLabel =>
      have frame : a = b := congrArg State.frame same
      cases frame
      simp only [State.ofShared, State.mk.injEq, heq_eq_eq, true_and] at same
      obtain ⟨known, rows, values⟩ := same
      have labels : label = otherLabel := funext fun o => Row.shared.inj (congrFun values o)
      cases known
      cases rows
      cases labels
      rfl

theorem forgetAt_lift (s : RuleSyntax.State Tm O) (f : RuleSyntax.Firing O E P s.frame) :
    forgetAt s (lift s f) f.occurrence = f := rfl

theorem lift_forgetAt (s : RuleSyntax.State Tm O) (f : Firing O E (program P) (State.ofShared s))
    (occurrence : P.Occurrences f.rule.basic) : lift s (forgetAt s f occurrence) = f := by
  revert occurrence
  cases f with
  | mk rowRule member extension opening selection taken read seen =>
    cases rowRule with
    | mk basic schemas =>
      intro occurrence
      have empty : schemas = [] := member.2
      subst schemas
      have takeWitnesses : taken = (fun i => RowUse.shared (s.label (selection.taken.get i))) := by
        funext i
        cases taken i
        rfl
      have readWitnesses : read = (fun i => RowUse.shared (s.label (selection.read.get i))) := by
        funext i
        cases read i
        rfl
      subst taken
      subst read
      rfl

/-- **The original firings over one shared firing are counted by the occurrences of its rule**: a
firing of the program lifts to a shared firing exactly when it is that firing at one of the
occurrences. -/
theorem lift_eq_iff (s : RuleSyntax.State Tm O) (g : RuleSyntax.Firing O E P s.frame)
    (f : Firing O E (program P) (State.ofShared s)) :
    lift s g = f ↔ ∃ occurrence, forgetAt s f occurrence = g := by
  constructor
  · rintro rfl
    exact ⟨g.occurrence, forgetAt_lift s g⟩
  · rintro ⟨occurrence, rfl⟩
    exact lift_forgetAt s f occurrence

section SetView

variable {R : Set (RuleSyntax.Rule Tm)}

/-- **The original firing of a shared firing of a set of rules**: there a rule has one site. -/
def forget (s : RuleSyntax.State Tm O)
    (f : Firing O E (program (RuleSyntax.Program.ofSet R)) (State.ofShared s)) :
    RuleSyntax.Firing O E (RuleSyntax.Program.ofSet R) s.frame :=
  forgetAt s f (RuleSyntax.Program.ofSetOccurrence (RuleSyntax.Program.mem_ofSet.mp f.member.1))

theorem forget_lift (s : RuleSyntax.State Tm O)
    (f : RuleSyntax.Firing O E (RuleSyntax.Program.ofSet R) s.frame) : forget s (lift s f) = f := by
  obtain ⟨rule, ⟨⟨r, inside⟩, atSite⟩, ext, opening, selection, seen⟩ := f
  subst atSite
  rfl

theorem lift_forget (s : RuleSyntax.State Tm O)
    (f : Firing O E (program (RuleSyntax.Program.ofSet R)) (State.ofShared s)) : lift s (forget s f) = f :=
  lift_forgetAt s f _

/-- **For a set of rules the shared firings are the original firings.** -/
theorem firing_bijection (s : RuleSyntax.State Tm O) :
    Function.Bijective (lift (E := E) (P := RuleSyntax.Program.ofSet R) s) := by
  constructor
  · intro first second same
    have projected := congrArg (forget s) same
    simpa only [forget_lift] using projected
  · intro f
    exact ⟨forget s f, lift_forget s f⟩

end SetView

variable [DecidableEq O]

theorem forgetAt_admits_iff (X : Frames Tm Hom) (s : RuleSyntax.State Tm O)
    (f : Firing O E (program P) (State.ofShared s)) (occurrence : P.Occurrences f.rule.basic) :
    (forgetAt s f occurrence).Admits X s ↔ f.Admits X := by
  have comparison := admits_iff X s (forgetAt s f occurrence)
  rw [lift_forgetAt] at comparison
  exact comparison.symm

theorem forgetAt_result (X : Frames Tm Hom) (s : RuleSyntax.State Tm O)
    (f : Firing O E (program P) (State.ofShared s)) (occurrence : P.Occurrences f.rule.basic) :
    State.ofShared ((forgetAt s f occurrence).result X s) = f.result X := by
  have comparison := result_eq X s (forgetAt s f occurrence)
  rw [lift_forgetAt] at comparison
  exact comparison.symm

/-- There are no additional transitions escaping the shared-row image. -/
theorem shared_successor (X : Frames Tm Hom) (s : RuleSyntax.State Tm O)
    (f : Firing O E (program P) (State.ofShared s)) (admitted : f.Admits X) :
    ∃ original : RuleSyntax.Firing O E P s.frame,
      original.Admits X s ∧ lift s original = f ∧
        State.ofShared (original.result X s) = f.result X := by
  obtain ⟨i, atSite⟩ := f.member.1
  exact ⟨forgetAt s f ⟨i, atSite⟩, (forgetAt_admits_iff X s f ⟨i, atSite⟩).mpr admitted,
    lift_forgetAt s f _, forgetAt_result X s f _⟩

#print axioms lift_forgetAt
#print axioms lift_eq_iff
#print axioms state_injective
#print axioms firing_bijection
#print axioms forgetAt_admits_iff
#print axioms forgetAt_result
#print axioms shared_successor

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SchematicRows.Shared
