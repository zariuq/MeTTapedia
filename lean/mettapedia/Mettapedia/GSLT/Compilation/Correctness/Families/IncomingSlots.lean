module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CallerSlots
public import Mettapedia.GSLT.Compilation.Correctness.Families.JointReadings

/-!
# Deciding stability from the caller slots of a written request

Inspect each part at the stage it names, before selecting any
representatives. The test only reads the labels of its context.
It applies to open sequents, closed terms and batches of both.

If rigid names are present the general criterion is that distinct
slots of one name keep distinct types. No action on labels changes a
caller's slot number.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Label
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open QuestionContexts (Label Statement Combined)

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K}
    {t : Family Q}

namespace Entrance

variable (E : t.Entrance)

theorem stable_of_slots {ps : List (Σ i, Statement (E.stage i).program)}
    (slots : ∀ x ∈ ps, x.2.tags.all Label.isSlot) : E.Stable (.parts ps) := by
  rintro _ eq i j u v q formed
  cases eq
  apply formed.caller_image
  intro x mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  exact slots _ h

theorem stable_of_apart {ps : List (Σ i, Statement (E.stage i).program)}
    (kept : ∀ {i j : K} (u : ∀ n, E.landing n ⟶ i) (v : i ⟶ j) f,
      QuestionContexts.gathered (E.received u ps) = .ok f → f.1.KeepsApart (t.action v)) :
    E.Stable (.parts ps) := by
  rintro _ eq i j u v q formed
  cases eq
  exact formed.image_of_keepsApart (kept u v)

theorem checked {raw : Atom} (ok : Origins.slots E.name E.stage raw)
    {ws : List E.Written} (read : E.batch raw = .ok ws) : ∀ w ∈ ws, E.Stable w := by
  intro w mem
  cases w with
  | whole i q => exact E.stable_whole i q
  | parts ps => exact E.stable_of_slots (E.checked_parts ok read _ mem ps rfl)

end Entrance

theorem Support.stable_of_slots {b : t.Support} {names : Fin b.size → Vertex} {raw : Atom}
    (ok : Origins.slots names b.stage raw) : b.Stable names raw :=
  fun a _ _ read => (b.entrance names a).checked ok read

#print axioms Entrance.stable_of_apart
#print axioms Support.stable_of_slots

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family

namespace Mettapedia.GSLT.FamilyInterpretation.Receiver

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open Positive.Family

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  (R : Receiver r lookup)

/-- The test depends only on the source sites and the question. It
does not inspect the offers of representatives or a receiver. -/
def callerSlots (q : Request) : Bool :=
  ((R.stages q.sites).toOption).any fun stages =>
    Origins.slots q.sites.get (fun i => (stages i).input) q.question

theorem slots_of_sources {q : Request} {k : Nat} {s : R.Sources}
    (ok : R.callerSlots q) (read : R.sources k q = .ok s) :
    Origins.slots s.address s.support.stage q.question := by
  unfold sources at read
  split at read <;> try contradiction
  rename_i v vs vertices
  split at read <;> try contradiction
  obtain ⟨stage,here,read⟩ := SortReadback.bind_ok read
  obtain ⟨arrows,_,read⟩ := SortReadback.bind_ok read
  obtain ⟨extra,_,read⟩ := SortReadback.bind_ok read
  obtain ⟨edges,_,read⟩ := SortReadback.bind_ok read
  split at read <;> try contradiction
  cases Except.ok.inj read
  rw [callerSlots,vertices,here] at ok
  exact ok

/-- A caller may use the same local name in the goal and in a hypothesis
written at another stage. No additional transport law on such a batch
needs to be supplied by the author. -/
theorem compile_caller (q : Request) (cones : R.shape.Supported) (ok : R.callerSlots q) :
    (∃ n, (R.program q).search .start n) ↔
      ∃ k s, R.sources k q = .ok s ∧
        ∃ a : s.support.Choice, (∀ i, ∃ n, a i ∈ s.support.offered i n) ∧
          (∀ l ∈ s.support.links, ∃ j u, R.family.Commutes a l j u) ∧
          let E := s.support.entrance s.address a
          ∃ ws, E.batch q.question = .ok ws ∧
            ∀ w ∈ ws, E.Satisfies (R.family.Holds R.free cones) w :=
  R.compile_iff q cones fun _ _ read => Support.stable_of_slots (R.slots_of_sources ok read)

#print axioms compile_caller

end Mettapedia.GSLT.FamilyInterpretation.Receiver
