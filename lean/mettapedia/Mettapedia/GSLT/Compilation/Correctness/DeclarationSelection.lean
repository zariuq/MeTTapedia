module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationSupport
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CheckedProposals

/-!
# Strategies on authored derivations

The application graph fixes a source reference for every entered
rule and a local index for each hypothesis. A strategy may constrain
the ordered list of these references as well as the available rules.
The reader checks the actual submitted operands and the entire body
before the strategy can withhold an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.Citations

open Mettapedia.GSLT.LanguageDef
open ModuleSource hiding Origin Scope
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open ParametricDecode (Context)
open ParametricJoins (Scope Origin)
open FamilyFormation (Site Request DerivesWithin Derives)
open FamilyFormation.Replay (Ticket Instruction reader follow verify check)
open Hosting.Premises

variable {V Reason : Type} (c : Context) (B : Frame (ParametricSource.objects c.signature V))
  [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)

theorem measured (q : Request c.signature B) (moves : List (Instruction c.signature B)) (paid : Nat) :
    follow c.signature B C (fun _ _ => True) moves ⟨.call q,[]⟩ =
      some (⟨.returned (),[]⟩,paid) ↔
      check c.signature B C q moves ∧ paid = moves.length := by
  let _ : DecidableEq (Request c.signature B) := PremiseValues.sourceRequestEq c.signature B
  constructor
  · intro ran
    exact ⟨by simp [check,verify,ran],ReturnReplay.unit_charge _ _ ran⟩
  · rintro ⟨valid,rfl⟩
    unfold check verify at valid
    split at valid
    · rename_i cost ran
      exact ReturnReplay.unit_charge _ _ ran ▸ ran
    · contradiction

variable (s : Scope) (keep : Origin → Bool) (order : List Reference → Bool)
  (q : Request c.signature B)

def publishAt (offer : Except Reason (List (Instruction c.signature B))) :=
  let _ : DecidableEq (Request c.signature B) := PremiseValues.sourceRequestEq c.signature B
  ReturnReplay.publish (reader c.signature B C (fun _ _ => True)) #[] (fun _ _ => 1) q
    (fun ms => (collect s ms).any fun refs => refs.all (keeps keep) && order refs) offer

variable {offer : Except Reason (List (Instruction c.signature B))}
  {ms : List (Instruction c.signature B)} {paid : Nat}

theorem published_iff :
    publishAt c B C s keep order q offer = .checked () ms paid ↔
      offer = .ok ms ∧ paid = ms.length ∧ replayAt c B C s keep q ms ∧
        ∃ refs, collect s ms = some refs ∧ order refs := by
  let _ : DecidableEq (Request c.signature B) := PremiseValues.sourceRequestEq c.signature B
  unfold publishAt
  rw [ReturnReplay.checked_iff]
  change _ ∧ _ ∧ follow _ _ _ _ _ _ = _ ↔ _
  rw [measured]
  cases written : collect s ms with
  | none => simp
  | some refs =>
    rw [replay_support c B C keep q written]
    simp only [Option.any_some,Bool.and_eq_true,Option.some.injEq,exists_eq_left']
    tauto

theorem published_derives (yes : publishAt c B C s keep order q offer = .checked () ms paid) :
    DerivesWithin c.signature B C (fun site _ => active s keep site = true) q ∧
    Derives c.signature B C q := by
  obtain ⟨_,_,accepted,refs,written,_⟩ := (published_iff ..).mp yes
  refine ⟨(selected_iff ..).mp ⟨ms,accepted⟩,?_⟩
  rw [replay_support c B C keep q written,Bool.and_eq_true] at accepted
  exact FamilyFormation.Replay.checked _ _ _ q ms accepted.2

/-- All proposals use the layout of the very same selected module
application. This characterization retains repeated references and
their instantiations in the ordered tickets. -/
theorem authored {typed : String → Bool} {docs : Files Atom}
    (read : (ModuleGrammar.Declarations.polymorphic typed).Provides docs c) :
    ∃ deps e scope, layout typed docs = some (deps,e,scope) ∧
      ∀ keep order q (proposal : Except Reason (List (Instruction c.signature B))) moves cost,
        publishAt c B C scope keep order q proposal = .checked () moves cost ↔
          proposal = .ok moves ∧ cost = moves.length ∧ check c.signature B C q moves ∧
          ∃ refs, List.Forall₂ (Names
              (ParametricAssembly.provide (fun f => (deps.lookup f).map Except.ok)
                ParametricAssembly.syntaxBlocks) e c B) (entries moves) refs ∧
            (∀ o ∈ support refs, keep o) ∧ order refs := by
  obtain ⟨deps,e,scope,selected,all⟩ := source typed docs c B read
  refine ⟨deps,e,scope,selected,?_⟩
  intro allowed permit request offered moves cost
  rw [published_iff]
  constructor
  · rintro ⟨made,charge,accepted,refs,written,approved⟩
    rw [replay_support c B C allowed request written,Bool.and_eq_true,keeps_iff] at accepted
    exact ⟨made,charge,accepted.2,refs,((all moves).2 refs).mp written,accepted.1,approved⟩
  · rintro ⟨made,charge,accepted,refs,named,kept,approved⟩
    have written := ((all moves).2 refs).mpr named
    exact ⟨made,charge,(least c B C request written accepted allowed).mpr kept,
      refs,written,approved⟩

#print axioms published_iff
#print axioms published_derives
#print axioms authored

end Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.Citations
