module

public import Mettapedia.Logic.TierZero.LogicalFramework.Rules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseLists

/-!
# A LogicalFramework rule uses the same scoped premise continuation

A request names a child occurrence and the judgment read there. A finite
ordered supply of those witnesses feeds the very same rule instance as
the source kernel walk. Dependent side conditions, binding operations,
and list premises are the rule's original instance, not a second language.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.LogicalFramework.ScopedTransformRule

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open Mettapedia.Logic.TierZero

variable {Name : Type} {env : Env Name} {hyps done : List Tm}

abbrev judgments (env : Env Name) (hyps done : List Tm) : Judgments where
  Context := Frame
  Claim _ := Kid × Tm
  Witness {Γ} child := PLift
    (lookup (P := presOf env Γ) hyps done child.1 = some child.2 ∧ Derivable (presOf env Γ) hyps child.2)

def calls (env : Env Name) (hyps done : List Tm) (opening : Scope Frame) :
    List (Kid × Tm) → List (Request (judgments env hyps done)) :=
  List.map (fun child => ⟨opening, child⟩)

def supplied {opening : Scope Frame} :
    (children : List (Kid × Tm)) →
      (∀ child ∈ children, lookup (P := presOf env opening.telescope) hyps done child.1 = some child.2 ∧
        Derivable (presOf env opening.telescope) hyps child.2) →
      Supplied (judgments env hyps done) (calls env hyps done opening children)
  | [], _ => .nil
  | child :: others, valid => .cons ⟨valid child List.mem_cons_self⟩
      (supplied others (fun x mem => valid x (List.mem_cons_of_mem _ mem)))

theorem evidence_at {opening : Scope Frame} :
    ∀ {children : List (Kid × Tm)},
      Supplied (judgments env hyps done) (calls env hyps done opening children) →
      ∀ child ∈ children, lookup (P := presOf env opening.telescope) hyps done child.1 = some child.2 ∧
        Derivable (presOf env opening.telescope) hyps child.2
  | [], .nil, _, member => False.elim (List.not_mem_nil member)
  | _ :: _, .cons one rest, child, member => by
    rcases List.mem_cons.mp member with rfl | later
    · exact one.down
    · exact evidence_at rest child later

structure Selected (env : Env Name) (hyps done : List Tm) (opening : Scope Frame)
    (name : Name) (children : List Kid) (out : Tm) where
  arguments : List Tm
  citations : List (Kid × Tm)
  ordered : citations.map Prod.fst = children
  instance_ : (presOf env opening.telescope).inst name arguments =
    some (citations.map Prod.snd, out)
  witnesses : Supplied (judgments env hyps done) (calls env hyps done opening citations)

variable {opening : Scope Frame} {name : Name} {children : List Kid} {out : Tm}

def Selected.agenda (chosen : Selected env hyps done opening name children out) :
    Agenda (judgments env hyps done) (PLift (Derivable (presOf env opening.telescope) hyps out)) :=
  .useAll chosen.witnesses fun actual =>
    .finish ⟨.rule chosen.instance_ fun p member _ => by
      obtain ⟨child, cited, rfl⟩ := List.mem_map.mp member
      exact (evidence_at actual child cited).2⟩

theorem Selected.requests (chosen : Selected env hyps done opening name children out) :
    chosen.agenda.requests = chosen.citations.map (fun child => ⟨opening.telescope, child⟩) := by
  unfold agenda
  rw [Agenda.useAll_requests]
  simp [calls, Request.indexed, Agenda.requests, List.map_map, Function.comp_def]

theorem Selected.child_word (chosen : Selected env hyps done opening name children out) :
    chosen.agenda.requests.map (fun request => request.2.1) = children := by
  rw [chosen.requests, List.map_map]
  exact chosen.ordered

private theorem lookupWord {look : Kid → Option Tm} :
    ∀ pairs : List (Kid × Tm), (∀ child ∈ pairs, look child.1 = some child.2) →
      (pairs.map Prod.fst).mapM look = some (pairs.map Prod.snd)
  | [], _ => rfl
  | one :: rest, hits => by
    simp [List.mapM_cons, hits one List.mem_cons_self,
      lookupWord rest (fun child mem => hits child (List.mem_cons_of_mem _ mem))]

private theorem witnesses_of_lookup {look : Kid → Option Tm} :
    ∀ (children : List Kid) (premises : List Tm), children.mapM look = some premises →
      ∃ pairs : List (Kid × Tm), pairs.map Prod.fst = children ∧ pairs.map Prod.snd = premises ∧
        ∀ child ∈ pairs, look child.1 = some child.2
  | [], premises, found => by
    have empty : [] = premises := Option.some.inj found
    subst premises
    exact ⟨[], rfl, rfl, fun _ mem => False.elim (List.not_mem_nil mem)⟩
  | one :: rest, premises, found => by
    cases head : look one with
    | none => simp [List.mapM_cons, head] at found
    | some value =>
      cases tail : rest.mapM look with
      | none => simp [List.mapM_cons, head, tail] at found
      | some observed =>
        have eq : value :: observed = premises := by simpa [List.mapM_cons, head, tail] using found
        obtain ⟨pairs, childWord, terms, read⟩ := witnesses_of_lookup rest observed tail
        refine ⟨(one, value) :: pairs, by simp [childWord], by simp [terms, ← eq], ?_⟩
        intro child member
        rcases List.mem_cons.mp member with rfl | mem
        · exact head
        · exact read child mem

private theorem discharge_exact (env : Env Name) (fr : Frame) (look : Kid → Option Tm) :
    ∀ (children : List Kid) (premises : List Tm),
      discharge (P := presOf env fr) look premises children = true ↔
        children.mapM look = some premises
  | [], [] => by simp [discharge]
  | [], _ :: _ => by simp [discharge]
  | one :: rest, [] => by
    cases head : look one <;> cases tail : rest.mapM look <;> simp [discharge, List.mapM_cons, head, tail]
  | one :: rest, value :: more => by
    cases observed : look one with
    | none => simp [discharge, presOf, List.mapM_cons, observed]
    | some actual =>
      cases tail : rest.mapM look with
      | none => simp [discharge, presOf, List.mapM_cons, observed, discharge_exact env fr look rest more, tail]
      | some values => simp [discharge, presOf, List.mapM_cons, observed,
          discharge_exact env fr look rest more, tail]

private theorem run_one {fr : Frame} (m : ProofReconstruction.Matcher (presOf env fr))
    {asked : List Tm} {arguments : List Tm}
    (reads : children.mapM (lookup (P := presOf env fr) hyps done) = some asked)
    (picked : m.solve name asked = some arguments)
    (instance_ : (presOf env fr).inst name arguments = some (asked, out))
    (ok : discharge (P := presOf env fr) (lookup hyps done) asked children = true) :
    ProofReconstruction.replayImplicit m hyps done [(name, children)] = some (done ++ [out]) := by
  rw [ProofReconstruction.replayImplicit.eq_def (P := presOf env fr)]
  simp only [reads, picked]
  cases table : env name with
  | none => simp [presOf, table] at instance_
  | some rule =>
    have actual := instance_
    simp only [presOf, table] at actual
    dsimp only
    rw [actual]
    dsimp only
    rw [ite_eq_left ok]
    rw [ProofReconstruction.replayImplicit.eq_def (P := presOf env fr)]

/-- Exact one-firing admission for the existing determined source walk.
This covers every installed rule and any number of list premises, and
neither quotients equal children nor forgets their read order. -/
theorem source_step_iff (wf : EnvDetermined env)
    (validShelf : ∀ j ∈ done, Derivable (presOf env opening.telescope) hyps j) :
    ProofReconstruction.replayImplicit (matcherOf env opening.telescope wf) hyps done [(name, children)] =
        some (done ++ [out]) ↔
      Nonempty (Selected env hyps done opening name children out) := by
  let m := matcherOf env opening.telescope wf
  let look := lookup (P := presOf env opening.telescope) hyps done
  constructor
  · intro step
    change ProofReconstruction.replayImplicit m hyps done [(name, children)] = _ at step
    cases prems : children.mapM look with
    | none => simp [ProofReconstruction.replayImplicit, look, prems] at step
    | some js =>
      cases solved : m.solve name js with
      | none => simp [ProofReconstruction.replayImplicit, look, prems, solved] at step
      | some args =>
        obtain ⟨ps, result, inst, needed⟩ := m.sound name js args solved
        rw [judgmentPremises_presOf] at needed
        subst js
        have enabled := (discharge_exact env opening.telescope look children ps).mpr prems
        have computed := run_one m prems solved inst enabled
        have same : result = out := by
          simpa using computed.symm.trans step
        subst out
        obtain ⟨pairs, order, terms, located⟩ := witnesses_of_lookup children ps prems
        refine ⟨⟨args, pairs, order, terms.symm ▸ inst, supplied pairs ?_⟩⟩
        intro child member
        exact ⟨located child member, lookup_derivable validShelf (located child member)⟩
  · rintro ⟨chosen⟩
    have read := lookupWord (look := look) chosen.citations (fun child mem => (evidence_at chosen.witnesses child mem).1)
    rw [chosen.ordered] at read
    have matched : m.solve name (chosen.citations.map Prod.snd) = some chosen.arguments := by
      cases known : env name with
      | none => have impossible := chosen.instance_; simp [presOf, known] at impossible
      | some rule =>
        have declared := chosen.instance_
        simp only [presOf, known] at declared
        exact (show solveEnv env opening.telescope name (chosen.citations.map Prod.snd) = _ by
          simp only [solveEnv, known, solve_instance _ (wf _ _ known) declared])
    have checked := (discharge_exact env opening.telescope look children _).mpr read
    exact run_one m read matched chosen.instance_ checked

end Mettapedia.Logic.TierZero.LogicalFramework.ScopedTransformRule
