module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramTransport

/-!
# Comparison of the two filtered executions

For each diagram the encoding gives a bijection on supported sets of
alternatives. Applying an ind-morphism before or after this bijection
gives the same set class. Both transition and interpretation legs may
drop or split histories. The same arrows also agree on transport
between individual connected components. Their composition as a
relation on components has the separate conditions below.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Selected)
open CallConversion (RequestAt)
open ScopedPremiseCorrespondence (answer Response)

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Components)
open Derived (History histories)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

abbrev Results (D : IndDiagram Derived.Language) := (strict X a prior).Outcomes D
abbrev ScriptClass (D : IndDiagram Derived.Language) := Components (executions X a prior) D

open Derived.Growth (ProofClass move)

noncomputable def compile (D : IndDiagram Derived.Language) : Derived.Growth.Options D ≃
    Results X a prior D :=
  (correspondence X a prior).equivalence Derived.Growth.strict D

noncomputable def classes (D : IndDiagram Derived.Language) : ProofClass D ≃ ScriptClass X a prior D :=
  (correspondence X a prior).components D

variable {D E F : IndDiagram Derived.Language}

theorem square (f : D.value ⟶ E.value) (p : Derived.Growth.Options D) :
    compile X a prior E (move f p) = (strict X a prior).send f (compile X a prior D p) :=
  (correspondence X a prior).natural _ f p

theorem on_leg {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {g : D.F.obj i ⟶ E.F.obj j} (leg : Represents f i j g)
    (ps : Set (History (D.F.obj i).stage)) :
    (strict X a prior).send f (compile X a prior D (Derived.Growth.strict.pack D i ps)) =
      (strict X a prior).pack E j
        (encode X a prior (E.F.obj j) '' histories.direct g ps) := by
  rw [← square]
  have carried := Derived.Growth.strict.send_pack leg ps
  unfold move
  rw [carried]
  exact (correspondence X a prior).transfer_pack _ E j _

/-- A proof check over a whole finite collection may use a single
live book, without any condition that the stages have equal arity. -/
theorem one_book (D : IndDiagram Derived.Language) [DecidableEq D.I]
    (jobs : List (Σ i : D.I, Script X a prior (D.F.obj i))) :
    ∃ ps, ps.map Packet.erase = jobs.flatMap (fun x => x.2.commands.map (Prod.mk x.1)) ∧
      accepted (fun i => (D.F.obj i).stage) X a prior ps :=
  compile_together X a prior D.F.obj jobs

theorem comparison (f : D.value ⟶ E.value) (p : ProofClass D) (q : ProofClass E) :
    (executions X a prior).Tracks f (classes X a prior D p) (classes X a prior E q) ↔
      histories.Tracks f p q :=
  (correspondence X a prior).tracks_iff f p q

theorem class_composition (middle : histories.Absorbs E) (target : histories.Serial F)
    (f : D.value ⟶ E.value) (g : E.value ⟶ F.value)
    (s : ScriptClass X a prior D) (t : ScriptClass X a prior F) :
    let T := executions X a prior
    T.Tracks (f ≫ g) s t ↔ ∃ u, T.Tracks f s u ∧ T.Tracks g u t :=
  (strict X a prior).tracks_comp ((correspondence X a prior).absorbs middle)
    ((correspondence X a prior).serial target) f g s t

theorem using_any_leg (available : histories.Absorbs D) (receiving : histories.Serial E)
    {f : D.value ⟶ E.value} {i : D.I} {j : E.I} {g : D.F.obj i ⟶ E.F.obj j}
    (leg : Represents f i j g) (p : Script X a prior (D.F.obj i)) (t : ScriptClass X a prior E) :
    let T := executions X a prior
    T.Tracks f (T.component D i p) t ↔
      ∃ q, translates X a prior g p q ∧ T.component E j q = t :=
  (strict X a prior).tracks_at ((correspondence X a prior).absorbs available)
    ((correspondence X a prior).serial receiving) leg p t

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
