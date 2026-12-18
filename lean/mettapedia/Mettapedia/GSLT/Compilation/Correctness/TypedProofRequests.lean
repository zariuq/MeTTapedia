module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofComparison

/-!
# Asking whether two proofs coincide or meet in a growing language

The finite checker reads the position of each proof from its actual
source and follows every selected arrow in the common cone. In a
filtered presentation, a family of positive comparisons holds exactly
when some finite trial answers all of them at once. Failure of an
individual trial does not determine inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open Control.OperatorTemplates (Action term compose applied unit)
open ReplacementInterpretations

open PresentedRoutes (ArrowEquality DiagramReader assemble assemble_iff)
open ListedRepresentatives (ranks ranks_onto)

namespace Table

open IndexedOperational (EventSpan)
open IndexedOperational.EventSpan (Side Test)
open PresentedRoutes (NamedGraph Words)
open PresentedRoutes.NamedGraph.Selection (Response vertex)

universe v

variable {V D T : Type} [DecidableEq V] {G : NamedGraph V D}
  {reading : DiagramReader T D equality}
  (s : G.Selection reading)
  (sites : List G.Index) (nonempty : sites ≠ []) (links : List Nat)
  {P : Type v} {m : Nat} (origin : P → G.Index) (inside : ∀ i, origin i ∈ sites.toFinset)
  (slots : P → Nat) (src dst : Fin m → P) (query : Fin m → Test)

def arrived (out : Response s sites) (i : P) : Option (Fin (show Object from out.atTarget s sites).size) :=
  let loc : sites.toFinset := ⟨origin i,inside i⟩
  let leg := out.arrival.map loc
  if h : slots i < (vertex out.ready loc).size then some (value leg.1 ⟨slots i,h⟩) else none

def confirms (out : Response s sites) :=
  let atReceiver := arrived s sites origin inside slots out
  (List.finRange m).all fun i =>
    (atReceiver (src i)).any fun p => (atReceiver (dst i)).any fun q =>
      coincides (show Object from out.atTarget s sites) p q (query i)

def answer :=
  s.answer sites nonempty links (confirms s sites origin inside slots src dst query)

def submit :=
  s.submit sites nonempty links (confirms s sites origin inside slots src dst query)

theorem readAt {rank : Nat} {out : Response s sites}
    (ok : answer s sites nonempty links origin inside slots src dst query rank = some out) :
    G.presentation.Inside sites.toFinset links ∧
    (∃ words, G.presentation.Certified sites.toFinset links out.receiver words out.paths) ∧
    ∀ i, ∃ p q,
      arrived s sites origin inside slots out (src i) = some p ∧
      arrived s sites origin inside slots out (dst i) = some q ∧
      (query i).here events (named (show Object from out.atTarget s sites) p) (named (show Object from out.atTarget s sites) q) := by
  obtain ⟨valid,used,read⟩ := s.inspected sites nonempty links _ ok
  refine ⟨valid,used,fun i => ?_⟩
  simp only [confirms] at read
  have one := List.all_eq_true.mp read i (List.mem_finRange i)
  cases hp : arrived s sites origin inside slots out (src i) with
  | none => rw [hp] at one;contradiction
  | some p =>
    cases hq : arrived s sites origin inside slots out (dst i) with
    | none => rw [hp,Option.any_some,hq] at one;contradiction
    | some q =>
      rw [hp,Option.any_some,hq,Option.any_some] at one
      exact ⟨p,q,rfl,rfl,(coincides_iff _ _ _ _).mp one⟩

variable (h : s.Accepted) (p : ∀ i, Fin (h.system.obj (origin i)).size)

theorem there (k : G.Index) (legs : ∀ i ∈ sites.toFinset, i ⟶ k) (n : Nat) (i : P) :
    arrived s sites origin inside (fun i => (p i).val) (s.issued sites h k legs n) i =
      some (value (h.system.map (legs _ (inside i))) (p i)) := by
  unfold arrived
  dsimp only
  exact dite_eq_left (p i).isLt

theorem confirmed (k : G.Index) (legs : ∀ i ∈ sites.toFinset, i ⟶ k) (n : Nat) :
    confirms s sites origin inside (fun i => (p i).val) src dst query (s.issued sites h k legs n) ↔
      ∀ i, (query i).here events
        (events.events.map (h.system.map (legs _ (inside (src i)))) (named _ (p (src i))))
        (events.events.map (h.system.map (legs _ (inside (dst i)))) (named _ (p (dst i)))) := by
  simp only [confirms,there,List.all_eq_true,List.mem_finRange,true_implies,moved]
  exact forall_congr' (fun _ => coincides_iff _ _ _ _)

variable [Finite P] (good : G.presentation.Inside sites.toFinset links)

include good in
theorem complete :
    (∃ n, (answer s sites nonempty links origin inside (fun i => (p i).val) src dst query n).isSome) ↔
      ∀ i, (query i).holds events
        (events.atStage h.diagram (G.presentation.project.obj (origin (src i))) (named _ (p (src i))))
        (events.atStage h.diagram (G.presentation.project.obj (origin (dst i))) (named _ (p (dst i)))) := by
  unfold answer
  rw [s.eventually _ _ _ _ h,and_iff_right good]
  refine Iff.trans ?_ (G.presentation.events events G.free h.cones h.system
    (h.stage.respects h.agrees) good origin inside (fun i => named _ (p i)) src dst query).symm
  refine exists_congr fun k => exists_congr fun w => exists_congr fun legs => and_congr_right (fun _ => ?_)
  exact ⟨fun ⟨n,ok⟩ => (confirmed ..).mp ok,fun yes => ⟨0,(confirmed ..).mpr yes⟩⟩

include good in
theorem presented :
    (∃ words, (submit s sites nonempty links origin inside (fun i => (p i).val) src dst query words 0).isSome) ↔
      ∀ i, (query i).holds events
        (events.atStage h.diagram (G.presentation.project.obj (origin (src i))) (named _ (p (src i))))
        (events.atStage h.diagram (G.presentation.project.obj (origin (dst i))) (named _ (p (dst i)))) := by
  rw [← complete s sites nonempty links origin inside src dst query h p good]
  unfold answer submit
  rw [← s.submits_iff]
  constructor
  · rintro ⟨w,ok⟩
    exact ⟨w,0,ok⟩
  · rintro ⟨w,n,ok⟩
    refine ⟨w,?_⟩
    unfold PresentedRoutes.NamedGraph.Selection.submit PresentedRoutes.NamedGraph.Selection.marked at *
    split at ok
    · rename_i valid
      simp only [dite_eq_left valid] at *
      obtain ⟨u,found⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨used,every⟩ := Option.filter_eq_some_iff.mp found
      obtain ⟨a,asked,more⟩ := Option.bind_eq_some_iff.mp used
      obtain ⟨b,seen,legs⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨c,ready,done⟩ := Option.bind_eq_some_iff.mp legs
      cases done
      exact Option.isSome_iff_exists.mpr ⟨_,Option.filter_eq_some_iff.mpr ⟨
        Option.bind_eq_some_iff.mpr ⟨a,asked,Option.bind_eq_some_iff.mpr
          ⟨b,seen,Option.bind_eq_some_iff.mpr ⟨c,ready,rfl⟩⟩⟩,every⟩⟩
    · contradiction

#print axioms readAt
#print axioms complete
#print axioms presented

end Table
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
