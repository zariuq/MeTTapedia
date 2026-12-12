module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedSchedules

/-!
# Canonical reference classes for checked addressed executions

Swapping is symmetric because it validates both residuals at the
actual prefix. Its knowledge test also has to be symmetric: the
two append orders have the same models, not the same list order.
These facts let the existing finite orbit reference group successful
or refused schedules without substituting a comparison of endpoints.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Publication RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues StrategyReads
variable {I : Type} {ds : Rules Unit} {Profile : I → Type}
variable (choices : (i : I) → Item ds (Profile i))

private theorem consistent_flip (entry first second : EquationStore Tree)
    (yes : Ground.consistent ((entry++first)++second) = true) :
    Ground.consistent ((entry++second)++first) = true := by
  have perm : ((entry++first)++second).Perm ((entry++second)++first) := by
    simpa only [List.append_assoc] using List.Perm.append_left entry
      (List.perm_append_comm : (first++second).Perm (second++first))
  obtain ⟨obj,sub,model⟩ := (Ground.consistent_exact _).mp yes
  exact (Ground.consistent_exact _).mpr ⟨obj,sub,fun eq mem => model eq (perm.mem_iff.mpr mem)⟩

private theorem audits_flip (s l r : World I) (i j : I)
    (yes : audits choices s l r i j = true) : audits choices s r l j i = true := by
  simp only [audits,Bool.and_eq_true_iff,List.all_eq_true] at yes ⊢
  obtain ⟨⟨⟨⟨⟨apart,keepV⟩,keepU⟩,auditV⟩,auditU⟩,consistent⟩ := yes
  refine ⟨⟨⟨⟨⟨?_,keepU⟩,keepV⟩,auditU⟩,auditV⟩,consistent_flip _ _ _ consistent⟩
  intro u hu v hv
  simpa only [separated,bne_comm,Bool.and_comm] using apart v hv u hu

theorem certify_symmetric (s : World I) (i j : I) : certify choices s i j = certify choices s j i := by
  cases h : perform choices s i <;> cases g : perform choices s j <;> simp only [certify,h,g]
  apply Bool.eq_iff_iff.mpr
  exact ⟨audits_flip choices s _ _ i j,audits_flip choices s _ _ j i⟩

def prefixOracle (entry : World I) :=
  PrefixExchange.atPrefix (perform choices) (certify choices) entry

variable [LinearOrder I]

/-- A finite reference for the dynamic certified class, not a bound
on the work of finding a representative. -/
def representative (entry : World I) (word : List I) : List I :=
  PrefixExchange.representative (prefixOracle choices entry) word

theorem representative_exact (entry : World I) (a b : List I) :
    representative choices entry a = representative choices entry b ↔
      PrefixExchange.Reach (prefixOracle choices entry) a b :=
  PrefixExchange.representative_exact (PrefixExchange.atPrefix_symm (certify_symmetric choices) entry) a b

theorem representative_observation (entry : World I) (word : List I) :
    (JointRound.run (perform choices) entry (representative choices entry word)).map observation =
      (JointRound.run (perform choices) entry word).map observation :=
  PrefixExchange.reference_observation (licence choices) (certify_symmetric choices) entry True.intro word

/-- A successful representative is issued using the real selected
firings; each has its own live authorization and ordinary Fires witness. -/
theorem representative_issued {entry last : World I} {word : List I}
    (issued : Issued choices entry word last) :
    ∃ target,
      Issued choices entry (representative choices entry word) target ∧
        last.storage = target.storage ∧ last.knowledge.Perm target.knowledge ∧ last.log.Perm target.log := by
  have compared := representative_observation choices entry word
  rw [(run_exact ..).mpr issued] at compared
  cases h : JointRound.run (perform choices) entry (representative choices entry word) with
  | none => simp [h] at compared
  | some target =>
    exact ⟨target,(run_exact ..).mp h,(observation_iff ..).mp
      ((Option.some.inj (by simpa only [h,Option.map_some] using compared)).symm)⟩

/-- Group a finite reference frontier by certified class, not by
answer equality. This preserves even the refusal observation. -/
def classFrontier (entry : World I) (words : Finset (List I)) : Finset (List I) :=
  words.image (representative choices entry)

theorem classFrontier_exact (entry : World I) (words : Finset (List I))
    (seen : Option (Store Nat × Multiset (Tree × Tree) × Multiset (I × Word))) :
    (∃ word ∈ words, (JointRound.run (perform choices) entry word).map observation = seen) ↔
      ∃ rep ∈ classFrontier choices entry words,
        (JointRound.run (perform choices) entry rep).map observation = seen := by
  constructor
  · rintro ⟨word,member,h⟩
    exact ⟨_,Finset.mem_image_of_mem _ member,(representative_observation choices entry word).trans h⟩
  · rintro ⟨_,inside,h⟩
    obtain ⟨word,member,rfl⟩ := Finset.mem_image.mp inside
    exact ⟨word,member,(representative_observation choices entry word).symm.trans h⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked
