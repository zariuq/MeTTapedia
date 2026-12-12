module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport

/-! # Compiling a HOL proof graph to executable Tier-0 frames

The compiler resolves every parent occurrence in an earlier block, including
duplicates. It checks every source row, then emits calls for the selected root.
A shared parent is expanded for each use on the uncached frame machine.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic
open ProofExecution (Origin Receipt)
open Scoped
abbrev Tape := List (Frames.Command (RuleRequest × Theorem))
abbrev Block := Theorem × Tape

variable (policy : AxiomPolicy) [DecidablePred policy]

private theorem fetch_map {X Y : Type} (f : X → Y) (store : Array X) (ids : List Nat) :
    DerivationGraph.lookupPremises (store.map f) ids =
      (DerivationGraph.lookupPremises store ids).map (List.map f) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases h : store[i]? <;> cases t : DerivationGraph.lookupPremises store ids <;>
      simp [DerivationGraph.lookupPremises,ih,h,t,Option.bind]

def call (r : Receipt) (children : List Block) : Tape :=
  .enter (.inference (.applyRule (r.witness,r.conclusion))) ::
    (children.flatMap Prod.snd ++ [.ret])

def compileBlocks : Array Block → List Receipt → Option (Array Block)
  | cache,[] => some cache
  | cache,r :: rs => do
    let children ← DerivationGraph.lookupPremises cache r.parents
    if r.witness.isInstance policy (children.map Prod.fst) r.conclusion then
      compileBlocks (cache.push (r.conclusion,call r children)) rs
    else none

theorem compileBlocks_cache (cache : Array Block) (rs : List Receipt) :
    (compileBlocks policy cache rs).map (Array.map Prod.fst) =
      DerivationGraph.replayFrom (ruleWitness policy) (cache.map Prod.fst) rs := by
  induction rs generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    change _ = (r.replay (ruleWitness policy) (cache.map Prod.fst)).bind
      (fun mid => DerivationGraph.replayFrom (ruleWitness policy) mid rs)
    unfold DerivationGraph.Node.replay
    rw [fetch_map]
    cases found : DerivationGraph.lookupPremises cache r.parents with
    | none => simp [compileBlocks,found,Option.bind]
    | some children =>
      cases ok : r.witness.isInstance policy (children.map Prod.fst) r.conclusion with
      | false => simp [compileBlocks,found,Option.bind,ruleWitness,ok]
      | true =>
        simpa [compileBlocks,found,Option.bind,ruleWitness,ok] using
          ih (cache.push (r.conclusion,call r children))

private def Solves (b : Block) := ∀ siblings rest,
  Frames.exec (T := theory policy) [] ((closed policy b.1 :: siblings) :: rest) b.2 = some (siblings :: rest)

private theorem serve (bs : List Block) (valid : ∀ b ∈ bs, Solves policy b) (rest : Frames.Stack (theory policy)) :
    Frames.exec [] ((bs.map (fun b => closed policy b.1)) :: rest) (bs.flatMap Prod.snd) = some ([] :: rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.map_cons]
    rw [Frames.exec_append (T := theory policy)]
    rw [valid b List.mem_cons_self _ rest]
    exact ih (fun x m => valid x (List.mem_cons_of_mem _ m))

private theorem call_solves (r : Receipt) (bs : List Block) (valid : ∀ b ∈ bs, Solves policy b)
    (ok : r.witness.isInstance policy (bs.map Prod.fst) r.conclusion = true) :
    Solves policy (r.conclusion,call r bs) := by
  obtain ⟨parentEq,legal⟩ := (RuleRequest.isInstance_eq_true_iff ..).mp ok
  have yes := (RuleRequest.outputSameB_eq_true_iff policy r.witness r.conclusion).mpr legal
  intro siblings rest
  have hp : Frames.premises (T := theory policy) [] (closed policy r.conclusion)
        (.inference (.applyRule (r.witness,r.conclusion))) = some (bs.map (fun b => closed policy b.1)) := by
    simp [Frames.premises,theory,presentation,under,closed,yes,parentEq,List.map_map,Function.comp_def]
  change Frames.exec (T := theory policy) [] _ (.enter _ :: (bs.flatMap Prod.snd ++ [.ret])) = _
  change ((Frames.premises (T := theory policy) [] (closed policy r.conclusion)
      (.inference (.applyRule (r.witness,r.conclusion)))).map
      (fun qs => qs :: siblings :: rest)).bind
      (fun st => Frames.exec (T := theory policy) [] st (bs.flatMap Prod.snd ++ [.ret])) = _
  rw [hp]
  simp only [Option.map_some,Option.bind_some]
  rw [Frames.exec_append (T := theory policy),serve policy bs valid]; rfl

private theorem all_solve {cache out : Array Block} {rs : List Receipt}
    (valid : ∀ b ∈ cache, Solves policy b) (done : compileBlocks policy cache rs = some out) :
    ∀ b ∈ out, Solves policy b := by
  induction rs generalizing cache with
  | nil => cases done; exact valid
  | cons r rs ih =>
    cases found : DerivationGraph.lookupPremises cache r.parents with
    | none => simp [compileBlocks,found] at done
    | some bs =>
      cases ok : r.witness.isInstance policy (bs.map Prod.fst) r.conclusion with
      | false => simp [compileBlocks,found,ok] at done
      | true =>
        apply ih (cache := cache.push (r.conclusion,call r bs)) _ (by simpa [compileBlocks,found,ok] using done)
        intro b m
        rcases Array.mem_push.mp m with old | rfl
        · exact valid _ old
        · exact call_solves policy r bs
            (fun b m => valid _ (DerivationGraph.lookupPremises_mem cache found b m)) ok

def toFrames? (cert : ProofSystem.Certificate) (claim : Theorem) : Option Tape := do
  let cache ← compileBlocks policy #[] cert.1
  let b ← cache[cert.2]?
  if b.1 = claim then some (b.2 ++ [.ret]) else none

/-- All input rows are checked before selecting the root; failure in an unused
suffix still refuses the batch. The produced tape runs on the existing frame machine. -/
theorem frames_of_certificate (cert : ProofSystem.Certificate) (claim : Theorem) :
    (ProofSystem.checker policy).check claim cert = true ↔
      ∃ cs, toFrames? policy cert claim = some cs ∧
        Frames.exec (T := theory policy) [] [[closed policy claim]] cs = some [] := by
  rw [ProofSystem.checker_check_iff]
  have transported := compileBlocks_cache policy #[] cert.1
  simp only [Array.map_empty] at transported
  change _ = DerivationGraph.replay (ruleWitness policy) cert.1 at transported
  cases h : compileBlocks policy #[] cert.1 with
  | none => simp [h] at transported; simp [toFrames?,h,← transported]
  | some out =>
    simp [h] at transported
    have lookupEq : (out.map Prod.fst)[cert.2]? = out[cert.2]?.map Prod.fst := Array.getElem?_map ..
    cases atRoot : out[cert.2]? with
    | none => simp [toFrames?,h,atRoot,← transported,lookupEq]
    | some b =>
      obtain ⟨a,tape⟩ := b
      by_cases same : a = claim
      · subst a
        have good := all_solve policy (cache := #[]) (by simp) h _ (Array.mem_of_getElem? atRoot) [] []
        refine ⟨fun _ => ⟨tape ++ [.ret],by simp [toFrames?,h,atRoot],?_⟩,fun _ => ?_⟩
        · rw [Frames.exec_append (T := theory policy),good]; rfl
        · exact ⟨_,transported.symm,by simp [lookupEq,atRoot]⟩
      · simp [toFrames?,h,atRoot,same,← transported,lookupEq]

end Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport
