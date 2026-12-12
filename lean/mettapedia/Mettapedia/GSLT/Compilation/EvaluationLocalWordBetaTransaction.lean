module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReplyInvariant
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeControl

/-! # Exact raw replies and debits for native beta

Once a canonical request is present, the possible wire answers are precisely
the source's beta reducts. They are unique across all finite physical rounds.
An enabled debit consumes that very answer, saves the original redex and
passes the exact reduct to the next evaluation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.BetaTransaction
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open SetExecution (rounds consequence Firing)
open Payload (publicObject)
open Publication (form Supported Cmd)
open RootExecution (answer ask request eval)
open PortRules (str cons)

theorem requested_iff {mode text} (image : Frames.CheckedReading mode text) (seed : Finset Atom)
    (licensed : ∀ a ∈ seed, Supported (seed : Set Atom) a)
    (requests : RawHelper.RequestSeeds (SestoftAgreement.names image.functionLast) seed)
    (t : Pattern) {j} (asked : ask (publicObject t) ∈ rounds (consequence (code := image.installed.rows)) seed j)
    (value : Atom) :
    (∃ k, answer (publicObject t) value ∈ rounds (consequence (code := image.installed.rows)) seed k) ↔
      ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ value = publicObject v := by
  constructor
  · rintro ⟨k,seen⟩; exact WireTypes.reply_from_requests image seed licensed requests t value k seen
  · rintro ⟨w,v,atRoot,rfl⟩; exact DemandReplay.requested_root image seed atRoot asked

/-- Two answers for one request agree even when they first appeared in
different rounds with unrelated work interleaved. -/
theorem unique {mode text} (image : Frames.CheckedReading mode text) (seed : Finset Atom)
    (licensed : ∀ a ∈ seed, Supported (seed : Set Atom) a)
    (requests : RawHelper.RequestSeeds (SestoftAgreement.names image.functionLast) seed)
    (t : Pattern) {a b k j}
    (first : answer (publicObject t) a ∈ rounds (consequence (code := image.installed.rows)) seed k)
    (other : answer (publicObject t) b ∈ rounds (consequence (code := image.installed.rows)) seed j) : a = b := by
  obtain ⟨w,v,atRoot,rfl⟩ := WireTypes.reply_from_requests image seed licensed requests t a k first
  obtain ⟨e,u,also,rfl⟩ := WireTypes.reply_from_requests image seed licensed requests t b j other
  rw [image.source.laws.scan,Beta.contractum] at atRoot also
  split at atRoot
  · rename_i d body arg eq
    simp [eq] at atRoot also
    exact congrArg publicObject (atRoot.2.trans also.2.symm)
  · contradiction

theorem commit_sound {mode text} (image : Frames.CheckedReading mode text) (loaded t : Pattern)
    (budget round : Nat) (m stack remaining hist subject value out : Atom) :
    let start := eval (str mode.key) (publicObject loaded) (.symbol "halt") (Payload.nat budget) (.symbol "nil")
    let reads := [request m (publicObject t) stack (form "s" [remaining]) hist,answer subject value]
    (∃ f : Firing image.installed.rows, f.command = (Cmd.transfer "words.contract" reads out).syntax ∧
      f.reads = reads ∧ f.made = out ∧ (↑(consequence f).read : Set Atom) ⊆ rounds (consequence (code := image.installed.rows)) {start} round) →
      ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ subject = publicObject t ∧ value = publicObject v ∧
        out = eval m (publicObject v) stack remaining (cons (publicObject t) hist) := by
  intro start reads
  rintro ⟨f,command,ins,made,ready⟩
  obtain ⟨rfl,next,_⟩ := (RootExecution.commit_iff image.installed m (publicObject t) stack remaining hist subject value out).mp
    ⟨f,command,ins,made⟩
  have observed : answer (publicObject t) value ∈ rounds (consequence (code := image.installed.rows)) {start} round := by
    apply ready; change _ ∈ f.reads.toFinset; simp [ins,reads]
  obtain ⟨w,v,root,rfl⟩ := WireTypes.reachable_reply image loaded t budget round value observed
  exact ⟨w,v,root,rfl,rfl,next⟩

/-- Exact visible outputs of the installed debit instruction once its
canonical positive-budget controller request is reachable. The two
physical reads coexist in one round. -/
theorem debits_iff {mode text} (image : Frames.CheckedReading mode text) (loaded t : Pattern)
    (budget : Nat) (m : String) (stack : Atom) (closed : isGroundAtom stack = true) (fuel : Nat) (hist : List Pattern)
    (out : Atom) :
    let start := eval (str mode.key) (publicObject loaded) (.symbol "halt") (Payload.nat budget) (.symbol "nil")
    let waiting := request (str m) (publicObject t) stack (Payload.nat (fuel+1)) (Sites.log hist)
    (∃ j, waiting ∈ rounds (consequence (code := image.installed.rows)) {start} j) →
    ((∃ (value : Atom) (j : Nat) (f : Firing image.installed.rows),
        f.command = (Cmd.transfer "words.contract" [waiting,answer (publicObject t) value] out).syntax ∧
        f.reads = [waiting,answer (publicObject t) value] ∧ f.made = out ∧
        (↑(consequence f).read : Set Atom) ⊆ rounds (consequence (code := image.installed.rows)) {start} j) ↔
      ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧
        out = eval (str m) (publicObject v) stack (Payload.nat fuel) (Sites.log (t :: hist))) := by
  intro start waiting requestSeen
  constructor
  · rintro ⟨value,j,f,cmd,reads,made,ready⟩
    obtain ⟨w,v,atRoot,_,_,next⟩ := commit_sound image loaded t budget j (str m) stack (Payload.nat fuel) (Sites.log hist)
      (publicObject t) value out ⟨f,cmd,reads,made,ready⟩
    exact ⟨w,v,atRoot,next⟩
  · rintro ⟨w,v,atRoot,rfl⟩
    obtain ⟨j,req⟩ := requestSeen
    have issued := NativeControl.issue image.installed {start} m t stack closed fuel hist
      ((SetExecution.finite_round_iff ..).mp ⟨j,req⟩)
    obtain ⟨u,positive⟩ := (SetExecution.finite_round_iff ..).mpr (DemandReplay.root_responds image atRoot {start} issued)
    let next := eval (str m) (publicObject v) stack (Payload.nat fuel) (Sites.log (t :: hist))
    obtain ⟨f,name,reads,made⟩ := (RootExecution.commit_iff image.installed (str m) (publicObject t) stack (Payload.nat fuel)
      (Sites.log hist) (publicObject t) (publicObject v) next).mpr
      ⟨rfl,rfl,by simp [Cmd.syntax,request,answer,eval,next,closed]⟩
    refine ⟨publicObject v,max j u,f,name,reads,made,?_⟩
    intro a needed
    have member := List.mem_toFinset.mp (show a ∈ f.reads.toFinset from needed)
    rw [reads] at member
    rcases (by simpa using member : a = _ ∨ a = _) with rfl | rfl
    · exact SetExecution.round_mono _ _ (Nat.le_max_left j u) req
    · exact SetExecution.round_mono _ _ (Nat.le_max_right j u) positive

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.BetaTransaction
