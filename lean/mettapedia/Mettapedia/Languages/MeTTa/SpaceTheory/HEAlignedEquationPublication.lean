module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFreshEquationLookup
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationBranch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEContinuationSupport

/-! # HE scheduling from an alpha-checked native word

The original HE frontier is computed on the captured space. The native
word is checked with a single correspondence, then re-enters the existing
addressed-branch theorem. A declined lookup never certifies an empty word. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedEquationPublication
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps Spec.Eval.Completed
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation (encodeModelAtom_vars_eq_typeVars)
open Spec.Bindings.ScopeObservation (renameBindings)
open HEAddressedEquationBranch (Call ready)
open HEEquationWordAlignment
open HEWorldStepRenaming.TraceExtension (bindingNames frameNames atom_fixed value_agrees frame_agrees)
open HEWorldStepRenaming.ContinuationSupport (stackNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Address Store)

/-- In a common-caller comparison all names currently reachable by that
caller are fixed. Earlier differently named private observations, if any,
are supplied as a finite correspondence rather than fixed as public names. -/
def retain (c : Call) (extra : List String) : List String :=
  extra ++ c.scope ++ frameNames c.activation ++ stackNames c.stack
def publicNames (c : Call) (extra : List String) : Finset String :=
  (EquationBatchAllocation.protectedNames (retain c extra) (c.expected::c.live)
    c.original.erase c.activation.bindings).toFinset

private theorem fixes_inputs {p : Equiv.Perm String} {c : Call} {extra : List String}
    (fix : NameAlignment.Fixes p (publicNames c extra)) :
    (c.expected::c.live).map (renameTypeVars p) = c.expected::c.live ∧
    c.original.rename p = c.original ∧ c.activation.rename p = c.activation := by
  have onAtom (a : Atom) (inLive : a ∈ c.expected::c.live) : renameTypeVars p a = a := by
    apply atom_fixed
    intro x hx
    apply fix
    have mem : x ∈ (c.expected::c.live).flatMap (fun t => (Spec.Match.SolutionTheory.encodeModelAtom t).vars) :=
      List.mem_flatMap.mpr ⟨a,inLive,by simpa [encodeModelAtom_vars_eq_typeVars] using hx⟩
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ mem)))
  constructor
  · exact List.map_eq_self_iff.mpr onAtom
  constructor
  · have eq := value_agrees p (Equiv.refl String) c.original (fun x hx =>
      fix x (by simp [publicNames,EquationBatchAllocation.protectedNames,EquationScope.visibleNames,
        encodeModelAtom_vars_eq_typeVars,hx]))
    simpa using eq
  · have eq := frame_agrees p (Equiv.refl String) c.activation (fun x hx =>
      fix x (by simp [publicNames,EquationBatchAllocation.protectedNames,retain,hx]))
    simpa using eq

private theorem fixed_frontier (p : Equiv.Perm String) {space : Space} {live : List Atom} {q : Atom}
    {env : Bindings} {ws : List EquationWork}
    (hl : live.map (renameTypeVars p) = live) (hq : renameTypeVars p q = q) (he : renameBindings p env = env)
    (observed : EquationFrontierRel space live q env ws) :
    EquationFrontierRel space live q env (ws.map (opened p)) := by
  have row {i a block} (step : EquationRowResultsRel live q env i a block) :
      EquationRowResultsRel live q env i a (block.map (opened p)) := by
    cases step with
    | irrelevant a h => exact .irrelevant _ a h
    | miss l r pat body variant absent => exact .miss _ l r pat body variant absent
    | hit l r pat body m e variant match_ merge =>
      exact .hit _ l r _ _ (renameBindings p m) _
        (by simpa only [hl,hq,he] using Renaming.alpha_variant_schematic p variant)
        (by simpa only [hq] using Renaming.match_rename p match_)
        (by simpa only [he] using HEMergeRel.rename p merge)
  cases observed with
  | @completed bs r =>
    rw [List.map_flatten]
    apply EquationFrontierRel.completed
    exact List.forall₂_map_right_iff.mpr (r.imp (fun _ _ h => row h))

variable {O : Type} [DecidableEq O]

/-- Outer none is an uncompleted source lookup; inner none is a real
mismatch. A successful result contains the finite name correspondence. -/
def compare (s : Space) (c : Call) (extra : List String) (old : History)
    (seed fuel : Nat) (id : Nat → O) (dst : Address O) (claim : List (Item O)) : Option (Option Moves) :=
  (CheckedEquationFrontier.query s (retain c extra) (c.expected::c.live) c.original.erase c.activation.bindings
    seed fuel).map (fun ws => align (publicNames c extra) old (enter id dst ws) claim)

/-- Transport any completed source frontier. The producer's opening
convention is not part of this theorem; one correspondence must explain
the full submitted word and all earlier observed names. -/
theorem aligned_frontier {s : Space} {c : Call} {extra old} {id : Nat → O} {dst}
    {original : List EquationWork} {claim : List (Item O)} {ms}
    (sourceFrontier : EquationFrontierRel s (c.expected::c.live) c.original.erase c.activation.bindings original)
    (accepted : align (publicNames c extra) old (enter id dst original) claim = some ms) :
    let ws := claim.map (fun x => x.2.2)
    EquationFrontierRel s (c.expected::c.live) c.original.erase c.activation.bindings ws ∧
    claim = enter id dst ws ∧ extendsOn (NameAlignment.perm ms) old := by
  obtain ⟨fix,hist,word⟩ := sound accepted
  subst claim
  obtain ⟨hl,ho,hf⟩ := fixes_inputs fix
  have hq := (Entry.Value.rename_erase _ _).symm.trans (congrArg Entry.Value.erase ho)
  have he := congrArg Frame.bindings hf
  have source := fixed_frontier (NameAlignment.perm ms) hl (by simpa using hq) (by simpa using he)
    sourceFrontier
  have acted : (enter id dst original).map (act (NameAlignment.perm ms)) =
      enter id dst (original.map (opened (NameAlignment.perm ms))) := by
    simp [enter,act,opened,List.map_map,Function.comp_def]
  rw [acted]
  have project (l : List EquationWork) : (enter id dst l).map (fun x => x.2.2) = l := by simp [enter,List.map_map,Function.comp_def]
  dsimp only
  rw [project]
  exact ⟨source,rfl,hist⟩

/-- Accepted candidate work is itself a complete HE frontier in the same
source space, and actually names the right declaration and destination for
every alternative. No equality of the two fresh allocators is assumed. -/
theorem frontier_of_comparison {s : Space} {c : Call} {extra old seed fuel} {id : Nat → O} {dst}
    {claim : List (Item O)} {ms}
    (accepted : compare s c extra old seed fuel id dst claim = some (some ms)) :
    let ws := claim.map (fun x => x.2.2)
    EquationFrontierRel s (c.expected::c.live) c.original.erase c.activation.bindings ws ∧
    claim = enter id dst ws ∧ extendsOn (NameAlignment.perm ms) old := by
  obtain ⟨original,computed,agree⟩ := Option.map_eq_some_iff.mp accepted
  exact aligned_frontier (CheckedEquationFrontier.query_sound computed) agree

/-- In a common caller, rename the *full* scheduled output frame including
its contextual environment. Keeping its binding record alone cannot
establish HE's pre-body scheduling premise. -/
theorem ready_transports (p : Equiv.Perm String) (policy : Completed.Policy) (c : Call) (w : EquationWork)
    (out : Frame) (extra : List String) (fix : NameAlignment.Fixes p (publicNames c extra))
    (source : ready policy c w out) : ready policy c (opened p w) (out.rename p) := by
  obtain ⟨_,original,activation⟩ := fixes_inputs fix
  obtain ⟨binds,unify⟩ := source
  refine ⟨congrArg (renameBindings p) binds,?_⟩
  have env : Entry.Value.renameEnvironment p c.activation.environment = c.activation.environment :=
    congrArg Frame.environment activation
  simpa only [Frame.rename_environment,original,Entry.Value.rename_ofAtom,opened,env] using
    Entry.Value.UnifyRel.rename p unify

/-- A word proposed with independent fresh names can enter the ordinary
addressed publication law, not just a comparison of printed values. -/
theorem root_replay (svc : ArgumentService) (now snap : Space) (d : Spec.Eval.GroundedDispatch)
    (lookup : CastLookup) (policy : Completed.Policy) (c : Call) (w : EquationWork)
    (rest : List EquationWork) (out : Frame) (after : Store Nat) (extra : List String)
    (old : History) (seed fuel : Nat) (ms : Moves)
    (yes : compare snap c extra old seed fuel id (snap.atoms.length,[])
      (enter id (snap.atoms.length,[]) (w::rest)) = some (some ms)) :
    let st := HEAddressedEquationBranch.roots snap (HEAddressedEquationBranch.packet
      (HEAddressedEquationBranch.pending c (w::rest)) c.stack)
    let next := HEAddressedEquationBranch.packet (HEAddressedEquationBranch.producer policy c w out)
      (HEAddressedEquationBranch.later c rest)
    HEAddressedEquationBranch.checked snap st after id (snap.atoms.length,[]) RulePositions.top
      policy c w rest out [] ↔
      RecursiveMachine.Contextual.LocalStepWith svc now d lookup policy
        (.work (HEAddressedEquationBranch.pending c (w::rest)),c.stack)
        (.work (HEAddressedEquationBranch.producer policy c w out),HEAddressedEquationBranch.later c rest) ∧
      after = {st with label := Function.update st.label snap.atoms.length next} := by
  intro st next
  have front := (frontier_of_comparison yes).1
  have proj (xs : List EquationWork) : (enter (O := Nat) id (snap.atoms.length,[]) xs).map (fun x => x.2.2) = xs := by
    simp [enter,List.map_map,Function.comp_def]
  rw [proj] at front
  obtain ⟨_,occ⟩ := front.occurrence (List.mem_cons_self (a := w) (l := rest))
  apply HEAddressedEquationBranch.replay_iff svc now snap d lookup policy c w rest out st after id
    (snap.atoms.length,[]) RulePositions.top [] next (HEAddressedEquationBranch.roots_hold ..) front
  · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
  · exact Nat.ne_of_lt (List.getElem?_eq_some_iff.mp occ.stored).1
  · simp [st,HEAddressedEquationBranch.roots,RulePositions.probe]
  · exact .root _ _
  · exact fun _ h => nomatch h

end Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedEquationPublication
