module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferPermissions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveSwapCertificate

/-! # Finite prefix-certified schedules of scoped firings
Keep the actual assignment, both ordered permission read words, and the
event label. Only their interleaving across events is forgotten. Request
selection is not inferred from equal destination terms. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Schedules
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope)
open Live (Rule Entry)
variable {S : Signature} {O V I : Type} {d : V → MetaArity S} {outer : O → Scope (ScopedRuleUse.Ext S d)}
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]

structure World (S : Signature) {V O : Type} (d : V → MetaArity S) (outer : O → Scope (ScopedRuleUse.Ext S d)) (I : Type) where
  roots : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer
  history : List (I × Entry S d O)

def observation (s : World S d outer I) := (s.roots,(s.history : Multiset (I × Entry S d O)))

variable (rules : I → Rule S d O)
def step (s : World S d outer I) (i : I) := (Live.attempt s.roots (rules i)).map
  (fun (e,next) => (⟨next,(i,e)::s.history⟩ : World S d outer I))

def certify (s : World S d outer I) (i j : I) :=
  match Live.attempt s.roots (rules i),Live.attempt s.roots (rules j) with
  | some (a,_),some (b,_) => Live.compatible (rules i) (rules j) a b
  | _,_ => false

theorem predicts (s t : World S d outer I) (eq : observation s=observation t) (i : I) :
    (step rules s i).map observation = (step rules t i).map observation := by
  obtain ⟨roots,old⟩ := Prod.mk.inj eq
  change s.roots=t.roots at roots
  change (s.history : Multiset (I × Entry S d O)) = (t.history : Multiset (I × Entry S d O)) at old
  unfold step; rw [roots]
  cases h : Live.attempt t.roots (rules i) with
  | none => rfl
  | some piece =>
    rcases piece with ⟨e,next⟩
    simpa [observation] using Multiset.coe_eq_coe.mp old

theorem square (s : World S d outer I) (i j : I) (ok : certify rules s i j = true) :
    ∃ a b, JointRound.run (step rules) s [i,j] = some a ∧ JointRound.run (step rules) s [j,i] = some b ∧
      observation a=observation b := by
  cases h : Live.attempt s.roots (rules i) with
  | none => simp [certify,h] at ok
  | some left =>
    rcases left with ⟨x,l⟩
    cases t : Live.attempt s.roots (rules j) with
    | none => simp [certify,h,t] at ok
    | some right =>
      rcases right with ⟨y,r⟩
      obtain ⟨last,afterI,afterJ⟩ := Live.guarded_square ((Live.attempt_exact ..).mp h)
        ((Live.attempt_exact ..).mp t) (by simpa [certify,h,t] using ok)
      have ell := (Live.attempt_exact ..).mpr afterI
      have arr := (Live.attempt_exact ..).mpr afterJ
      refine ⟨⟨last,(j,y)::(i,x)::s.history⟩,⟨last,(i,x)::(j,y)::s.history⟩,?_,?_,?_⟩
      · simp [JointRound.run,step,h,ell]
      · simp [JointRound.run,step,t,arr]
      · exact Prod.ext rfl (Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _))

theorem licence : PrefixExchange.LocalLicence (certify (outer:=outer) rules) (step rules) observation (fun _ => True) where
  closed := fun _ _ => True.intro
  predicts := fun _ _ eq i => predicts rules _ _ eq i
  swap := by intro s _ i j ok; exact square rules s i j ok

theorem carries {s a : World S d outer I} {source target : List I} {swaps : List Nat}
    (issued : JointRound.run (step rules) s source = some a)
    (accepted : PrefixExchange.liveCertificate (step rules) (certify rules) s source swaps = some target) :
    ∃ b, JointRound.run (step rules) s target = some b ∧ a.roots=b.roots ∧ a.history.Perm b.history := by
  rw [PrefixExchange.live_certificate_eq] at accepted
  have path := (PrefixExchange.certificate_exact ..).mp ⟨_,accepted⟩
  have result := PrefixExchange.class_preserves (licence rules) True.intro path
  rw [issued] at result
  cases final : JointRound.run (step rules) s target with
  | none => simp [final] at result
  | some b =>
    have same : observation a = observation b := by simpa [final] using result
    exact ⟨b,rfl,(Prod.mk.inj same).1,Multiset.coe_eq_coe.mp (Prod.mk.inj same).2⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Schedules
