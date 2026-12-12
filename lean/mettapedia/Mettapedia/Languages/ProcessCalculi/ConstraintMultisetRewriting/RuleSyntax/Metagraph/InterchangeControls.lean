module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckInterchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomainControls

/-! # Two independently matched guarded firings on one shared parent

Both read the marker and see it once. Each replaces its own port and adds
its own tell. The resulting data coincide, but the two equation histories
are visibly not the same list. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange.Examples
open Publication RulePositions Interface RuleDomains.Controls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def color (b : Bool) : Tree := if b then blue else red
def ix (b : Bool) : Nat := if b then 0 else 1
def channel (b : Bool) : Slot Nat := .site (0,[ix b])
def rule (b : Bool) : Rule T :=
  ⟨(),⟨[seed],[marker],[(color b,color b)],[.count marker 1],[color b]⟩,[marker]⟩
def entry (b : Bool) : Clause Unit := ⟨rule b,[.atTake 0],[],[]⟩
def rs : Rules Unit := {clauses := Set.range entry}
def event (b : Bool) : Event ground rs Nat () :=
  ⟨rule b,⟨⟨(entry b,[]),⟨b,rfl⟩⟩,rfl⟩,PUnit.unit,(),⟨[channel b],[mark],[.output (0,[ix b])]⟩,[{mark}]⟩
def spec (b : Bool) : Prepared ground rs Nat () where
  event := event b
  clause := entry b
  captures := []
  edits := [.put (0,[ix b]) (color b)]
  member := ⟨b,rfl⟩
  specialized := rfl
  literals := by simp
  placement := by cases b <;> decide +kernel
  plan := by cases b <;> rfl

def source : Store Nat := ⟨start.present,start.label⟩
def middle (b : Bool) : Store Nat :=
  ⟨source.live,Function.update source.label 0 (if b then pair blue seed else pair seed red)⟩
abbrev before := entered anywhere () [] source
private theorem domain : before.present = {Slot.site (0,[]),left,right,mark} := by decide +kernel

theorem marker_hits : matchesAt (b := ()) ground () before.label before.present marker = {mark} := by
  ext i; rw [mem_matchesAt,domain]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl|rfl|rfl|rfl),h⟩ <;> first | rfl | cases h
  · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)),rfl⟩

private theorem delta (b : Bool) : contribution ground anywhere source (event b) =
    [(seed,seed),(marker,marker),(color b,color b)] := by cases b <;> rfl

theorem both_ready (b : Bool) : Ready ground anywhere [] source (spec b) := by
  refine ⟨⟨by simp [spec,entry],.nil⟩,?_⟩
  apply (admits_iff (X := ground) (s := before) (event b)).mpr
  refine ⟨Ground.fresh before (event b),?_,?_,?_,?_,?_⟩
  · cases b <;> decide +kernel
  · rw [← RootCommit.validate_iff]; cases b <;> decide +kernel
  · rw [information_eq,delta]
    exact ⟨(),(),fun e h => by simp at h; rcases h with rfl|rfl|rfl <;> rfl⟩
  · intro test mem c σ _; change test ∈ [Check.count marker 1] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases c; cases σ
    change (matchesAt (b := ()) ground () before.label before.present marker).card = 1
    rw [marker_hits]; simp
  · intro pair_ mem c σ _
    change pair_ ∈ [(marker,({mark} : Finset _))] at mem
    obtain rfl := List.mem_singleton.mp mem; cases c; cases σ; exact marker_hits

private theorem write_one (b : Bool) : Batch (fun _ => true) source (spec b).edits (middle b) := by
  apply (batch_exact ..).mp; cases b <;> rfl

theorem tested_both_orders :
    let U := contribution ground anywhere source (event true)
    let V := contribution ground anywhere source (event false)
    let go := fun s t => Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere rs) ground s t (fun _ => true)
    ∃ out : Store Nat, out.label 0 = pair blue red ∧ out.label 1 = marker ∧
      go start (state () U (middle true)) ∧ go (state () U (middle true)) (state () (U++V) out) ∧
      go start (state () V (middle false)) ∧ go (state () V (middle false)) (state () (V++U) out) ∧
      U++V ≠ V++U ∧ ground.Equivalent (a := ()) (U++V) (V++U) := by
  intro U V go
  have uv := Ground.audit_sound anywhere source (middle true) (spec false) [] U (by decide +kernel)
  have vu := Ground.audit_sound anywhere source (middle false) (spec true) [] V (by decide +kernel)
  have joint : ground.Solvable (a := ()) (([]++U)++V) :=
    (Ground.consistent_exact _).mp (by
      change Ground.consistent (([]++contribution ground anywhere source (event true)) ++ contribution ground anywhere source (event false)) = true
      rw [delta,delta]; decide +kernel)
  have apart : ∀ e ∈ (spec true).edits, ∀ g ∈ (spec false).edits, separated e.address g.address = true := by
    intro e he g hg; cases List.mem_singleton.mp he; cases List.mem_singleton.mp hg; rfl
  obtain ⟨t,⟨_,after⟩,_,first,second,third,fourth,_,equiv⟩ :=
    diamond ground (spec true) (spec false) _ (both_ready true) (both_ready false)
      (write_one true) (write_one false) apart uv vu joint
  let final : Store Nat := ⟨source.live,Function.update (middle true).label 0 (pair blue red)⟩
  have computed : stage (fun _ => true) (middle true) (spec false).edits = some final := rfl
  have targetEq := Option.some.inj (((batch_exact ..).mpr after).symm.trans computed)
  subst t
  refine ⟨final,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simpa only [go,U,V,spec,state,source,start,List.nil_append] using first
  · simpa only [go,U,V,spec,state,source,start,List.nil_append] using second
  · simpa only [go,U,V,spec,state,source,start,List.nil_append] using third
  · simpa only [go,U,V,spec,state,source,start,List.nil_append] using fourth
  · intro eq; have h := congrArg (·[2]?) eq; cases h
  · simpa only [go,U,V,spec,state,source,start,List.nil_append] using equiv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange.Examples
