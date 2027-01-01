module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameIssue
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSubmittedConversions

/-!
# From selected typed programs to proof histories

The original typed submission provides both the phase calls and
the boundary derivations. The installed stages must agree on their
compiled languages and providers. The sites of both type systems
must use direct declaration positions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Route

open Ordered (Call)
open Ordered.Native.Receipts (index)
open Ordered.Native.Copying.Converting (changes Submission Request Path submit submit_sound)
open TypedOccurrences (Sites)
open ContextualReduction (Judgment)
open Engine (RelationEnv)

theorem boundaries (cs : List Call) (x y : Pattern) :
    gaps x y (cs.map Call.event) = changes x y cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => exact congrArg ((x,c.start) :: ·) (ih c.finish)

theorem equational (A : Stage) (reading : A.reading = .equational) (c : Call)
    (step : StepValid A.provider A.definition c.start c.proof c.finish
      (declaredBoundaryPolicy A.provider A.definition)) :
    Event.program A c.event := by
  apply (Event.check_iff ..).mpr
  refine ⟨rfl,.root ?_,rfl⟩
  rw [Event.declared,reading]
  exact step

variable {L K : LanguageDef.Source} {S : Sites L} {T : Sites K} {E F : RelationEnv}
  {a : Request S.Site} {q : Judgment} {p : Path S.Site T.Site} {d : Submission} {n : ℕ}

abbrev images (S : Sites L) (T : Sites K) (a : Request S.Site) (p : Path S.Site T.Site) :=
  (p.erase.steps (a.call (index S))).map Call.event

structure Installed (A : Stage) (E : RelationEnv) (L : LanguageDef.Source) : Prop where
  provider : A.provider = E
  language : A.definition = L
  reading : A.reading = .equational

theorem Installed.root (fit : Installed A E L) (c : Call)
    (step : StepValid E L c.start c.proof c.finish (declaredBoundaryPolicy E L)) :
    Event.program A c.event := by
  apply equational _ fit.reading
  rw [fit.provider,fit.language]
  exact step

theorem incoming (ok : submit E S F T a q p d n) (direct : S.direct) (target : T.direct)
    (fit : Installed A E L) : Event.program A (a.call (index S)).event :=
  fit.root _ (((submit_sound ok).runs direct target).1.step)

theorem outgoing (ok : submit E S F T a q p d n) (direct : S.direct) (target : T.direct)
    (fit : Installed B F K) : ∀ e ∈ images S T a p, Event.program B (core e) := by
  intro event member
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp member
  change Event.program B c.event
  apply fit.root
  obtain ⟨phase,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
  exact (((submit_sound ok).runs direct target).2 r mem).step

theorem nonempty (ok : submit E S F T a q p d n) : images S T a p ≠ [] :=
  fun eq => (submit_sound ok).2.2.2.2.1.1 (List.map_eq_nil_iff.mp eq)

theorem connects (ok : submit E S F T a q p d n) (fit : Installed B F K) :
    Ordered.Native.Copying.Converting.check B.provider B.definition 0
      (gaps (p.term a.start) (p.term a.finish) (images S T a p)) d.joins := by
  rw [submit,Bool.and_eq_true] at ok
  have yes := ok.2
  simp only [Ordered.Native.Copying.Converting.certify,Bool.and_eq_true] at yes
  rw [fit.provider,fit.language,images,boundaries]
  exact yes.1.1.2

theorem exists_block (ok : submit E S F T a q p d n) (direct : S.direct) (target : T.direct)
    (fit : Installed B F K) :
    (issue B (p.term a.start) (p.term a.finish) (images S T a p) d.joins
      (outgoing ok direct target fit)).isSome :=
  (exact ..).mpr ⟨nonempty ok,connects ok fit⟩

def block (ok : submit E S F T a q p d n) (direct : S.direct) (target : T.direct)
    (fit : Installed B F K) : Block B (p.term a.start) (p.term a.finish) :=
  Option.get _ (exists_block ok direct target fit)

theorem emitted (ok : submit E S F T a q p d n) (direct : S.direct) (target : T.direct)
    (fit : Installed B F K) :
    word (block ok direct target fit).val =
      install 0 d.joins (p.term a.start) (p.term a.finish) (images S T a p) :=
  ((issued_iff ..).mp (Option.some_get (exists_block ok direct target fit)).symm).2

end Route

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
