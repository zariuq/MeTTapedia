module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.GuardedReplay

/-!
# One observation of the authored declarations

A successful reading and its complete guarded derivation are available at
a common finite stage. All larger stages contain that same reading and
trace. The existence theorem and the executable replay theorem have the
same source meaning. They apply equally to a selected judgment theory and
a polymorphic assembly with imports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Declarations

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode (Context)
open FamilyFormation (Request Derives atStage program trace_iff execution_iff)
open FamilyFormation.Replay (Event check check_iff)
open Hosting.Premises.CallReturn (Evaluation)

variable (kind : Declarations) (R : Reader) (input : Files String) (c : Context)

theorem persists {p : Reader.Parse} (seen : R.interpret input kind.read p = some c) :
    ∃ n, ∀ m ≥ n, (p,c) ∈ R.enumerate input kind.read m := by
  obtain ⟨_,trees,_⟩ := Option.bind_eq_some_iff.mp seen
  simp only [Reader.fileTrees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at trees
  obtain ⟨_,files,_,main,_⟩ := trees
  obtain ⟨i,u⟩ := R.trees_eventually files
  obtain ⟨j,v⟩ := R.syntax_eventually main
  exact ⟨max i j,fun m le =>
    List.mem_flatMap.mpr ⟨p.imports,u m (le_trans (le_max_left _ _) le),
      List.mem_filterMap.mpr ⟨p.main,v m (le_trans (le_max_right _ _) le),
        Option.map_eq_some_iff.mpr ⟨c,seen,rfl⟩⟩⟩⟩

variable {V : Type} [DecidableEq V] (B : Frame (ParametricSource.objects c.signature V))
  (C : GuardedPremises.Interpretation B) (s : Request c.signature B)

/-- Keep both indices. A parser alternative and a proof alternative
are independent choices. -/
theorem stages_iff (p : Reader.Parse) (log : List (Event c.signature B)) :
    (∃ n, ∀ m ≥ n, (p,c) ∈ R.enumerate input kind.read m ∧
      Evaluation (atStage c.families c.signature B C m) (.call s) () log) ↔
      R.interpret input kind.read p = some c ∧
        Evaluation (program c.signature B C) (.call s) () log := by
  rw [trace_iff c.families c.signature B C]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨(R.enumerate_at input kind.read p c).mp ⟨n,(h n le_rfl).1⟩,
      n,fun m le => (h m le).2⟩
  · rintro ⟨read,level,run⟩
    obtain ⟨n,source⟩ := kind.persists R input c read
    exact ⟨max n level,fun m le =>
      ⟨source m (le_trans (le_max_left _ _) le),run m (le_trans (le_max_right _ _) le)⟩⟩

theorem execution :
    (∃ p log n, ∀ m ≥ n, (p,c) ∈ R.enumerate input kind.read m ∧
      Evaluation (atStage c.families c.signature B C m) (.call s) () log) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c ∧ Derives c.signature B C s := by
  simp only [stages_iff,exists_and_left,exists_and_right,execution_iff,R.interpret_iff,read_iff]
  rw [← exists_and_right]
  exact exists_congr fun _ => and_assoc

theorem replay [DecidableEq B.Names] :
    (∃ n p moves, (p,c) ∈ R.enumerate input kind.read n ∧ check c.signature B C s moves) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c ∧ Derives c.signature B C s := by
  simp only [exists_and_left,exists_and_right,check_iff,kind.from_source]
  rw [← exists_and_right]
  exact exists_congr fun _ => and_assoc

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Declarations

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Declarations.execution
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Declarations.replay
