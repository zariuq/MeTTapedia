module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedAddressedCommit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveSwapCertificate

/-! # Prefix-dependent swap certificates for live addressed firings
Candidate identities retain the selected rule and its physical addresses.
Only successful pairs can certify an edge. The endpoint comparison keeps
all labelled strategy/authority read words (with multiplicities), not
their interleaving or guest effects outside the described step. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Publication RulePositions RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues StrategyReads
variable {I : Type} {ds : Rules Unit} {Profile : I → Type}
variable (choices : (i : I) → Item ds (Profile i))

def perform (s : World I) (i : I) := fire (choices i) i s

def audits (s l r : World I) (i j : I) : Bool :=
  let u := choices i; let v := choices j
  (u.plan.edits.all (fun e => v.plan.edits.all (fun g => separated e.address g.address))) &&
    validate l.storage (reads s.storage v) u.plan.edits &&
    validate r.storage (reads s.storage u) v.plan.edits &&
    Ground.audit (policyAt s.storage v) s.storage l.storage v.plan &&
    Ground.audit (policyAt s.storage u) s.storage r.storage u.plan &&
    Ground.consistent ((s.knowledge ++ delta s.storage u) ++ delta s.storage v)

def certify (s : World I) (i j : I) :=
  match perform choices s i,perform choices s j with
  | some l,some r => audits choices s l r i j
  | _,_ => false

theorem certified_square (s : World I) (i j : I) (ok : certify choices s i j = true) :
    ∃ l r, JointRound.run (perform choices) s [i,j] = some l ∧
      JointRound.run (perform choices) s [j,i] = some r ∧ observation l = observation r := by
  cases h : perform choices s i <;> cases g : perform choices s j <;> simp only [certify,h,g] at ok <;> try cases ok
  rename_i l r
  let u := choices i; let v := choices j
  have lu : Transition u i s l := (fire_exact ..).mp h
  have rv : Transition v j s r := (fire_exact ..).mp g
  simp only [audits,Bool.and_eq_true_iff,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨apart,keepV⟩,keepU⟩,auditV⟩,auditU⟩,consistent⟩ := ok
  have uv := Ground.audit_sound _ _ _ _ s.knowledge (delta s.storage u) auditV
  have vu := Ground.audit_sound _ _ _ _ s.knowledge (delta s.storage v) auditU
  obtain ⟨target,afterV,afterU,dv,du,perm⟩ := diamond u v lu.commit rv.commit apart keepV keepU uv vu
    ((Ground.consistent_exact _).mp consistent)
  let finalV : World I := ⟨l.knowledge++delta l.storage v,target,(j,reads l.storage v)::l.log⟩
  let finalU : World I := ⟨r.knowledge++delta r.storage u,target,(i,reads r.storage u)::r.log⟩
  have secondV : perform choices l j = some finalV := (fire_exact ..).mpr ⟨lu.knowledge.symm ▸ afterV,rfl,rfl⟩
  have secondU : perform choices r i = some finalU := (fire_exact ..).mpr ⟨rv.knowledge.symm ▸ afterU,rfl,rfl⟩
  refine ⟨finalV,finalU,by simp [JointRound.run,h,secondV],by simp [JointRound.run,g,secondU],
    (observation_iff ..).mpr ⟨rfl,?_,?_⟩⟩
  · change (l.knowledge++delta l.storage v).Perm (r.knowledge++delta r.storage u)
    rwa [lu.knowledge,rv.knowledge]
  · change ((j,reads l.storage v)::l.log).Perm ((i,reads r.storage u)::r.log)
    rw [lu.observations,rv.observations,reads_stable lu.commit.writes v keepV,reads_stable rv.commit.writes u keepU]
    exact .swap _ _ _

inductive Issued : World I → List I → World I → Prop where
  | nil (s) : Issued s [] s
  | cons {s t u i is_} : Transition (choices i) i s t → Issued t is_ u → Issued s (i::is_) u

theorem run_exact (s t : World I) (is_ : List I) :
    JointRound.run (perform choices) s is_ = some t ↔ Issued choices s is_ t := by
  induction is_ generalizing s with
  | nil => constructor <;> intro h <;> cases h <;> constructor
  | cons i is_ ih =>
    constructor
    · intro ok
      cases h : perform choices s i with
      | none => simp [JointRound.run,h] at ok
      | some mid => exact .cons ((fire_exact ..).mp h) ((ih _).mp (by simpa [JointRound.run,h] using ok))
    · intro issued
      cases issued with
      | cons first later =>
        have h : perform choices s i = some _ := (fire_exact ..).mpr first
        simpa [JointRound.run,h] using (ih _).mpr later

theorem licence : PrefixExchange.LocalLicence (certify choices) (perform choices) observation (fun _ => True) where
  closed := fun _ _ => True.intro
  predicts := fun _ _ eq i => predicts (choices i) i _ _ eq
  swap := by intro s _ i j yes; exact certified_square choices s i j yes

theorem replay {s l : World I} {source target : List I} (issued : Issued choices s source l) {swaps : List Nat}
    (checked : PrefixExchange.liveCertificate (perform choices) (certify choices) s source swaps = some target) :
    ∃ r, Issued choices s target r ∧ l.storage=r.storage ∧ l.knowledge.Perm r.knowledge ∧ l.log.Perm r.log := by
  rw [PrefixExchange.live_certificate_eq] at checked
  have path := (PrefixExchange.certificate_exact ..).mp ⟨_,checked⟩
  have same := PrefixExchange.class_preserves (licence choices) True.intro path
  rw [(run_exact ..).mpr issued] at same
  cases h : JointRound.run (perform choices) s target with
  | none => simp [h] at same
  | some r => exact ⟨r,(run_exact ..).mp h,(observation_iff ..).mp
      (Option.some.inj (by simpa [h] using same : some (observation l) = some (observation r)))⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked

