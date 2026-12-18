module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment

/-! # The selected participants of compiled ρ communication
A physical choice is its two taken occurrences, not the fresh identifier
of its result, its grounding proof, or its target bag. The direct reader
addresses both participants in the original (unerased) source. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ScopedPattern
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
set_option autoImplicit false

/-- An observation of an actual admitted firing of the compiled program. -/
def Selected (s : State) (i j : ℕ) (t : State) : Prop :=
  ∃ f : Firing s, f.rule = commRule ∧ f.Admits knowledge s ∧
    f.selection.taken = [i,j] ∧ f.result knowledge s = t

variable {s : State} {P : RhoProcess} {v : ReadValue}
abbrev Direct (P : RhoProcess) := CanonicalReactionOccurrences.Firing (fromProcess P)
abbrev Participants (s : State) :=
  {ij : {o // o ∈ s.present} × {o // o ∈ s.present} // ∃ t, Selected s ij.1.1 ij.2.1 t}

def participants (a : Alignment P s v) (f : Direct P) :
    {o // o ∈ s.present} × {o // o ∈ s.present} :=
  (a.number f.fullAddress.inputIndex, a.number f.fullAddress.outputIndex)

theorem participants_injective (a : Alignment P s v) : Function.Injective (participants a) := by
  intro f g same
  apply CanonicalReactionOccurrences.Firing.fullAddress_injective
  apply CanonicalReactionOccurrences.FullSource.Address.ext
  · exact a.number.injective (congrArg Prod.fst same)
  · exact a.number.injective (congrArg Prod.snd same)

structure Event where
  receiver : ℕ
  sender : ℕ
  rule : GroundComm

structure Ready (s : State) (v : ReadValue) (e : Event) : Prop where
  receiver_mem : e.receiver ∈ s.present
  sender_mem : e.sender ∈ s.present
  distinct : e.receiver ≠ e.sender
  receiver_hot : spine (v e.receiver) = 0
  sender_hot : spine (v e.sender) = 0
  receiver_read : canonicalize (read (v e.receiver)) = input e.rule.inputChannel e.rule.body
  sender_read : canonicalize (read (v e.sender)) = output e.rule.outputChannel e.rule.payload

def event (a : Alignment P s v) (f : Direct P) : Event :=
  ⟨(participants a f).1.1,(participants a f).2.1,f.rule⟩

theorem ready_of_direct (a : Alignment P s v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (f : Direct P) : Ready s v (event a f) :=
  ⟨(participants a f).1.2,(participants a f).2.2,
    fun eq => f.fullAddress.distinct (congrArg Fin.val (a.number.injective (Subtype.ext eq))),
    hot _ (participants a f).1.2,hot _ (participants a f).2.2,
    (a.reads _).trans f.inputAt_fullAddress,(a.reads _).trans f.outputAt_fullAddress⟩

theorem Ready.matches (rep : RepresentsBy s P v) {e : Event} (ready : Ready s v e) :
    ∃ c b d q, v e.receiver = inputT c b ∧ v e.sender = outputT d q ∧
      Closed c ∧ Closed d ∧ canonicalize (read c) = canonicalize (read d) := by
  obtain ⟨c,b,li,ci,_⟩ := input_value ready.receiver_hot ready.receiver_read
  obtain ⟨d,q,lj,cj,_⟩ := output_value ready.sender_hot ready.sender_read
  have hc := rep.closed e.receiver ready.receiver_mem
  have hd := rep.closed e.sender ready.sender_mem
  rw [li] at hc
  rw [lj] at hd
  have closedI : Closed c := by
    change binderSafeAt "NQuote" 0 (.apply "PInput" [read c, .lambda none (read b)]) = true at hc
    exact (show Closed c ∧ binderSafeAt "NQuote" 1 (read b) = true by
      simpa only [binderSafeAt,binderSafeListAt,Bool.and_eq_true,and_true] using hc).1
  have closedJ : Closed d := by
    change binderSafeAt "NQuote" 0 (.apply "POutput" [read d,read q]) = true at hd
    exact (show Closed d ∧ Closed q by
      simpa only [binderSafeAt,binderSafeListAt,Bool.and_eq_true,and_true] using hd).1
  have same := e.rule.channels
  rw [Canonical.canonicalize_eq_of_isCanonical e.rule.inputPrime.2.1.1,
      Canonical.canonicalize_eq_of_isCanonical e.rule.outputPrime.2.1.1] at same
  have channels := ci.trans (same.trans cj.symm)
  exact ⟨c,b,d,q,li,lj,closedI,closedJ,channels⟩

theorem ready_fires (rep : RepresentsBy s P v) {e : Event} (ready : Ready s v e) :
    ∃ t, Selected s e.receiver e.sender t := by
  obtain ⟨c,b,d,q,li,lj,closedI,closedJ,channels⟩ := ready.matches rep
  obtain ⟨g,code,ok,chosen⟩ := comm_exists rep ready.receiver_mem ready.sender_mem ready.distinct li lj
    (.name closedI closedJ (StructuralCongruence.trans _ _ _ (Canonical.canonicalize_sound _)
      (channels ▸ StructuralCongruence.symm _ _ (Canonical.canonicalize_sound _))))
  exact ⟨_,g,code,ok,chosen,rfl⟩

theorem enabled (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (a : Alignment P s v) (f : Direct P) :
    ∃ t, Selected s (participants a f).1.1 (participants a f).2.1 t :=
  ready_fires rep (ready_of_direct a hot f)

theorem effect {i j : ℕ} {t : State} (rep : RepresentsBy s P v) (step : Selected s i j t) :
    ∃ r : GroundComm,
      canonicalize (read (v i)) = input r.inputChannel r.body ∧
      canonicalize (read (v j)) = output r.outputChannel r.payload ∧
      (fromProcess P).1 = r.redex.1 + inventoryOf (s.present \ {i,j}) v ∧
      ∀ Q : RhoProcess, (fromProcess Q).1 = r.reactum.1 + inventoryOf (s.present \ {i,j}) v →
        Represents t Q := by
  obtain ⟨g,code,ok,ports,rfl⟩ := step
  obtain ⟨u,w,r,v',names,left,right,src,dst⟩ := comm_effect rep g code ok
  obtain ⟨rfl,rfl⟩ : u = i ∧ w = j := by simpa using names.symm.trans ports
  exact ⟨r,left,right,src,fun Q eq => ⟨v',dst Q eq⟩⟩

/-- Every realization of this pair has the same source residue and semantic
contractum, even if its fresh result identifier differs. -/
theorem residual (a : Alignment P s v) (rep : RepresentsBy s P v) (f : Direct P)
    {t : State} (step : Selected s (participants a f).1.1 (participants a f).2.1 t) :
    inventoryOf (s.present \ {(participants a f).1.1,(participants a f).2.1}) v = f.residue.1 ∧
      Represents t (toProcess f.target) := by
  obtain ⟨r,left,right,src,dst⟩ := effect rep step
  have rule := CanonicalReactionOccurrences.groundComm_ext (first := r) (second := f.rule)
    (left.symm.trans ((a.reads _).trans f.inputAt_fullAddress))
    (right.symm.trans ((a.reads _).trans f.outputAt_fullAddress))
  subst r
  have raw := congrArg Subtype.val f.source_readout
  have residue := add_left_cancel (src.symm.trans raw)
  refine ⟨residue,dst _ ?_⟩
  rw [fromProcess_toProcess,residue]
  rfl

theorem exhaustive (rep : RepresentsBy s P v) (a : Alignment P s v) (ij : Participants s) :
    ∃ f : Direct P, participants a f = ij.val := by
  rcases ij with ⟨⟨i,j⟩,t,sel⟩
  obtain ⟨r,left,right,_,_⟩ := effect rep sel
  let u := a.number.symm i
  let w := a.number.symm j
  have li : (ordered (fromProcess P).1)[u.val] = input r.inputChannel r.body := by
    simpa [u] using (a.reads u).symm.trans (by simpa [u] using left)
  have lj : (ordered (fromProcess P).1)[w.val] = output r.outputChannel r.payload := by
    simpa [w] using (a.reads w).symm.trans (by simpa [w] using right)
  have diff : u.val ≠ w.val := by
    intro eq
    have same : u = w := Fin.ext eq
    have clash := li.symm.trans ((congrArg (ordered (fromProcess P).1).get same).trans lj)
    simp [input,output] at clash
  let addr : CanonicalReactionOccurrences.FullSource.Address (fromProcess P) := ⟨u,w,diff⟩
  refine ⟨CanonicalReactionOccurrences.Firing.ofFullSource addr r li lj, ?_⟩
  simp [participants,addr,u,w]

/-- A bijection of participant choices, not a bijection of raw derivations
or of distinct states. It is relative to the chosen numbering of duplicates. -/
noncomputable def choices (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (a : Alignment P s v) : Direct P ≃ Participants s :=
  Equiv.ofBijective (fun f => ⟨participants a f,enabled rep hot a f⟩)
    ⟨fun _ _ h => participants_injective a (congrArg Subtype.val h),
     fun ij => (exhaustive rep a ij).imp fun _ h => Subtype.ext h⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
