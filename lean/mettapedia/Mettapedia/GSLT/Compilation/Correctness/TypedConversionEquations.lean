module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionExecution
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseJoint

/-! # Converted guard trees at a selected equation

The equation's own receipt determines the substitutions at either end
of the guard list. The child trees fill precisely those ports, using the
orientation's local scopes. Erasing the changes of representative at
identity equality recovers the ordinary typed presentation judgment.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Formation Sites Typing)
open TypedFirings (compile)
open ScopedPremiseCorrespondence
open EquationClosure (Theory)
open ScopedEquationExecution (Orientation orientedRule)
open ResolvedEquations (Visit)
open ResolvedEquations.Use (Receipt)
open ConversionReads (Ports Firing)

namespace Law

variable {notationLanguage l lang : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (v : Visit notationLanguage R) (side : Orientation) (policy : Columns)
  (judge : Typing) (Γ : List TypeExpr) (s t : Pattern) (d : Receipt)
  (env : RelationEnv) (S : Sites lang) (T : Theory) (gs : List (Tree S.Site))

def Guards (f : Formation) : ResolvedEquations.Use.Conditions :=
  fun site ps initial final =>
    Sequence (source env S) policy judge T Γ f.locals initial (premises env lang site ps) f.premises gs ∧
      Tree.finish initial gs = final

def Tests (f : Formation) : ResolvedEquations.Use.Tests :=
  fun ts initial final =>
    Sequence (machine (compile env S)) policy judge T Γ f.locals initial
      (ts.map (test (compile env S).query)) f.premises gs ∧
      Tree.finish initial gs = final

abbrev Source := ResolvedEquations.Use.Source v side judge Γ s t d (Guards policy judge Γ env S T gs)
abbrev Selected := ResolvedEquations.Use.Selected v side judge Γ s t d (Tests policy judge Γ env S T gs)

theorem selected_iff :
    Selected v side policy judge Γ s t d env S T gs ↔
      Source v side policy judge Γ s t d env S T gs := by
  apply ResolvedEquations.Use.selected_iff
  intro f site ps initial final
  exact and_congr (sequence_iff ..).symm Iff.rfl

theorem identity_iff (ws : List Witness) (ids : List S.Site) :
    (∃ trees, Source v side .instantiated judge Γ s t d env S ⊥ trees ∧
      Tree.witnesses (index (compile env S)) trees = ws ∧ Tree.sites trees = ids) ↔
    ResolvedEquations.Use.Direct v side judge Γ s t d env S ws ids := by
  constructor
  · rintro ⟨trees,⟨f,computed,typed,used⟩,witnesses,sites⟩
    obtain ⟨⟨checked,last⟩,replace⟩ := used.guards
    refine ⟨f,computed,typed,replace _ ?_⟩
    exact (identity_sequence ..).mp ⟨trees,checked,witnesses,last,sites⟩
  · rintro ⟨f,computed,typed,used⟩
    obtain ⟨ports,replace⟩ := used.guards
    obtain ⟨trees,checked,witnesses,last,sites⟩ := (identity_sequence ..).mpr ports
    exact ⟨trees,⟨f,computed,typed,replace _ ⟨checked,last⟩⟩,witnesses,sites⟩

private def recorded (lang : LanguageDef.Source) (p : Ports) : ResolvedEquations.Use.Tests :=
  fun ts initial final =>
    Nonempty (ConversionReads.BodyTrace lang ts initial final p) ∧ (ts.isEmpty → p = .nil)

private theorem recover {reading : EquationFirings.Reading} {p : Ports} {depth s t d}
    (ok : ResolvedEquations.Use.FiredWith (recorded lang p) depth s t reading d) :
    ∃ fire : Firing lang depth s t reading p, ResolvedEquations.Use.receipt fire = d := by
  cases reading <;> cases d <;> try contradiction
  · obtain ⟨a,b,m,⟨⟨run⟩,_⟩,out⟩ := ok
    exact ⟨.plain a b m run out,rfl⟩
  · obtain ⟨a,b,m,⟨⟨run⟩,nil⟩,merged,out⟩ := ok
    split at merged
    · rename_i empty
      obtain rfl := nil empty
      obtain ⟨rfl,rfl⟩ := merged
      exact ⟨.direct a b m empty out,rfl⟩
    · exact ⟨.scoped a b m (Bool.eq_false_iff.mpr (by assumption)) run merged out,rfl⟩

theorem tests_at {ts} (used : EquationFormation.tests (v.compiled.atSide side) = some ts) :
    ts = RequestInputs.tests .schematic (ResolvedEquations.Use.frame v.law side) v.law.premises := by
  rw [v.atSide] at used
  unfold ResolvedEquations.Use.frame
  simp only [EquationFirings.orient,EquationClosure.usable,ite_true] at used ⊢
  split
  · rename_i raw
    simp [raw,EquationFirings.ordinary,EquationFormation.tests] at used
    exact used.symm
  · rename_i raw
    rw [ite_eq_right raw] at used
    split
    · rename_i supplied
      simp [supplied,EquationFormation.tests,RequestInputs.encode] at used
      exact used.symm
    · rename_i supplied
      rw [ite_eq_right supplied] at used
      split
      · rename_i none
        rw [none] at used
        contradiction
      · rename_i b bound
        rw [bound] at used
        split
        · rename_i admitted
          simp [admitted,EquationFormation.tests,EquationFirings.declared] at used
          exact used.symm
        · rename_i bad
          simp [bad,EquationFormation.tests] at used

/-- All the changes and relation replies are the actual ports of one
conditional firing. The ordered child trees use these same tests. -/
def Checked : Prop :=
  ∃ f ts, ResolvedEquations.Use.formation v side = .ok f ∧
    ResolvedEquations.Use.Typed judge Γ f s t d ∧
    EquationFormation.tests (v.compiled.atSide side) = some ts ∧
    Tests policy judge Γ env S T gs f ts d.initial d.final

def Certified : Prop :=
  let p := Tree.obligations gs
  ∃ fire : Firing lang Γ.length s t (v.compiled.atSide side) p,
    ResolvedEquations.Use.receipt fire = d ∧ p.available env lang T ∧
      Checked v side policy judge Γ s t d env S T gs

theorem firing_iff (direct : S.direct) :
    Source v side policy judge Γ s t d env S T gs ↔
      Certified v side policy judge Γ s t d env S T gs := by
  constructor
  · rintro ⟨f,computed,typed,used⟩
    obtain ⟨⟨checked,last⟩,replace⟩ := used.guards
    obtain ⟨run,ready⟩ := bodyTrace direct gs checked
    rw [last] at run
    have strong := replace (fun site ps =>
      recorded lang (Tree.obligations gs) (RequestInputs.tests .schematic site ps)) (by
        refine ⟨run,?_⟩
        intro empty
        have none := List.isEmpty_iff.mp empty
        have size := RequestInputs.tests_length .schematic
          (ResolvedEquations.Use.frame v.law side) v.law.premises
        rw [none] at size
        have nil := List.length_eq_zero_iff.mp size.symm
        rw [nil,premises] at checked
        cases gs <;> first | rfl | contradiction)
    have fired := (ResolvedEquations.Use.matching_iff
      (dst := recorded lang (Tree.obligations gs)) (fun _ _ _ _ => Iff.rfl)
      v.law side Γ.length s t d).mp strong
    rw [← v.atSide] at fired
    obtain ⟨fire,receipt⟩ := recover fired
    obtain ⟨ts,seen,_⟩ := v.guards_of_firing fire
    refine ⟨fire,receipt,ready,f,ts,computed,typed,seen,?_,last⟩
    rw [tests_at _ _ seen]
    exact (sequence_iff ..).mpr checked
  · rintro ⟨fire,receipt,ready,f,computedTests,issued,typed,enabled,checked,last⟩
    have used := (ResolvedEquations.Use.at_iff v side s t d env lang T Γ.length).mpr
      ⟨_,fire,receipt,ready⟩
    refine ⟨f,issued,typed,used.guards.2 _ ⟨?_,last⟩⟩
    rw [tests_at _ _ enabled] at checked
    exact (sequence_iff ..).mp checked

theorem projects (direct : S.direct) (ok : Source v side policy judge Γ s t d env S T gs) :
    ResolvedEquations.Use.Instance v side judge Γ s t d env lang T := by
  obtain ⟨fire,receipt,ready,f,_,computed,typed,_⟩ :=
    (firing_iff v side policy judge Γ s t d env S T gs direct).mp ok
  have actual := (ResolvedEquations.Use.at_iff v side s t d env lang T Γ.length).mpr
    ⟨_,fire,receipt,ready⟩
  exact ⟨f,computed,typed,actual⟩

/-- The concrete guard witnesses are precisely the erasure of the
submitted trees. Each prefix returns a typed substitution. -/
theorem history (direct : S.direct) (ok : Source v side policy judge Γ s t d env S T gs) :
    let ws := Tree.witnesses (index (compile env S)) gs
    ∃ f, ResolvedEquations.Use.formation v side = .ok f ∧
      Inputs.PremisesValid .schematic env lang (ResolvedEquations.Use.frame v.law side)
        d.initial v.law.premises ws d.final (.equational T) ∧
      (Tree.sites gs).map (index (compile env S)) = AuthoredStages.RuleObservations.sequence ws ∧
      ∀ k, ResolvedEquations.Use.Assigned judge Γ f.locals (ModuleReplay.finish d.initial (ws.take k)) := by
  obtain ⟨f,computed,⟨_,_,typed,_⟩,used⟩ := ok
  have final : ResolvedEquations.Use.Assigned judge Γ f.locals d.final := by
    cases d with
    | rule => exact typed.2
    | declared => exact typed.2.1
  obtain ⟨checked,last⟩ := used.guards.1
  have ran := projection direct gs checked
  rw [last] at ran
  exact ⟨_,computed,ran,Tree.site_order _ _,(ResolvedEquations.Use.guard_history final ran).2.2⟩

variable {judge T} (inspect : ResolvedEquations.Use.Check judge) (convert : Conversion T)

def replay : OpenTypingSearch.Test (Source v side policy judge Γ s t d env S T gs) :=
  (ResolvedEquations.Use.replayWith v side inspect Γ s t d (holds := Tests policy judge Γ env S T gs)
    (fun f ts initial final =>
      (Replay.sequence (machine (compile env S)) policy inspect convert Γ f.locals initial
        (ts.map (test (compile env S).query)) f.premises gs).both
        (OpenTypingSearch.Test.exactTest (Tree.finish initial gs = final)))).via (selected_iff ..)

theorem replay_iff (direct : S.direct) :
    (∃ n, (replay v side policy Γ s t d env S gs inspect convert).run n = true) ↔
      Certified v side policy judge Γ s t d env S T gs :=
  (ResolvedEquations.Use.succeeds _).trans (firing_iff v side policy judge Γ s t d env S T gs direct)

#print axioms history
#print axioms identity_iff
#print axioms firing_iff
#print axioms replay_iff

end Law
end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
