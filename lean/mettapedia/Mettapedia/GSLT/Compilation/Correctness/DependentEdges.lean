module

public import Mettapedia.GSLT.Compilation.Correctness.DependentVertices
public import Mettapedia.GSLT.Compilation.Correctness.CheckedDiagram

/-!
# Edges of diagrams of dependent languages

The table specifies a contextual expression for each judgment, a
rule instance for each source inference, and the receiving position
of every equation or reduction channel. Successful reading establishes
the typing of the complete images and the open inference action.
Local hypotheses are transported with their context. The search covers
the direct rule interpretations specified by these tables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open _root_.CategoryTheory
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open PresentedRoutes (ArrowEquality DiagramReader)

namespace Direct

variable {L K : Language} (d : Direct L K)

def enumeration : Enumeration d.Certificate :=
  let labels := Listing.receipts (Templates.checks L K d.templates)
  let proofs := Listing.receipts d.checks
  (labels.product proofs).image (fun x => ⟨x.1,x.2⟩) (fun w => ⟨(w.templates,w.instances),rfl⟩)

def candidate (index : Nat) : Option d.Certificate :=
  let (method,k) := index.unpair
  if method = 0 then do
    let body ← propose K.entry k (Templates.checks L K d.templates)
    let steps ← propose K.entry k d.checks
    return ⟨body,steps⟩
  else d.enumeration.atRank k

theorem available (p : d.Certificate) : ∃ n, d.candidate n = some p := by
  obtain ⟨k,seen⟩ := d.enumeration.reaches p
  exact ⟨Nat.pair 1 k,by simp [candidate,seen]⟩

def ready :=
  Typed (L := L) (K := K) d.templates ∧ d.compares ∧ Valid K.entry d.checks

theorem ready_iff (h : Formed L) : d.ready ↔ ∃ p, d.verify p := by
  rw [ready,← Templates.verify_iff L K d.templates h,← replay_iff K.entry d.checks]
  simp only [verify,Bool.and_eq_true]
  exact ⟨fun ⟨⟨a,yes⟩,ok,⟨b,legal⟩⟩ => ⟨⟨a,b⟩,⟨yes,ok⟩,legal⟩,
    fun ⟨p,⟨yes,ok⟩,legal⟩ => ⟨⟨p.templates,yes⟩,ok,⟨p.instances,legal⟩⟩⟩

end Direct

namespace Public.ChannelMap

variable {n : Nat}

def equality (n : Nat) : ArrowEquality (View n) where
  Support := Support
  ident := Support.identity
  combine a b := a.comp b
  compare := same
  exact := same_iff

structure Plan (A B : View n) (d : Data) where
  locate : Positions A B
  mapping : Direct A.L B.L
  given : Direct.read A.L B.L d.templates (rename d.constants) = some mapping

variable (A B : View n) (d : Data)

def prepare : Option (Plan A B d) := do
  guard (d.constants.map Prod.fst).Nodup
  let laws ← positions A B .equation d.equations
  let moves ← positions A B .reduction d.moves
  match found : Direct.read A.L B.L d.templates (rename d.constants) with
  | none => none
  | some r => return ⟨(fun k => match k with | .equation => laws | .reduction => moves),r,found⟩

namespace Plan

variable {A B d} (p : Plan A B d)

def preserves :=
  A.profile.context.mapConst p.mapping.templates.names = B.profile.context ∧
  A.profile.sort.mapConst p.mapping.templates.names = B.profile.sort ∧
  A.profile.assumptions.map p.mapping.templates.call = B.profile.assumptions ∧
  ∀ k i, p.mapping.templates.call (A.template k i) = B.template k (p.locate k i)

theorem profile_iff (valid : Realizes (L := A.L) (K := B.L) p.mapping.templates) :
    profile A B ⟨p.mapping.templates,valid⟩ p.locate ↔ p.preserves := by
  simp only [profile,preserves,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,forall_const]
  constructor
  · rintro ⟨⟨⟨ctx,t⟩,hs⟩,channels⟩
    exact ⟨ctx,t,hs,fun k => channels k (by cases k <;> simp)⟩
  · rintro ⟨ctx,t,hs,channels⟩
    exact ⟨⟨⟨ctx,t⟩,hs⟩,fun k _ => channels k⟩

def submit (w : p.mapping.Certificate) : Option ((equality n).Arrow A B) :=
  if verified : p.mapping.verify w then
    let h : A.base ⟶ B.base := ⟨p.mapping.templates,p.mapping.verified A.base.checked verified⟩
    if ok : profile A B h p.locate then
      some ⟨ofProfile A B h p.locate ok,d.constants.map Prod.fst,by
        intro a outside
        change p.mapping.templates.names a = a
        rw [read_names A B d p.given]
        exact fixes_outside d.constants a outside⟩
    else none
  else none

theorem submits_iff (w : p.mapping.Certificate) :
    (p.submit w).isSome ↔ p.mapping.verify w ∧ p.preserves := by
  unfold submit
  split
  · rename_i h
    let rule := p.mapping.verified A.base.checked h
    have eq := p.profile_iff rule
    dsimp only
    split <;> rename_i result
    · exact ⟨fun _ => ⟨h,eq.mp result⟩,fun _ => rfl⟩
    · exact ⟨fun h => by contradiction,fun yes => (result (eq.mpr yes.2)).elim⟩
  · rename_i blocked
    exact ⟨fun h => by contradiction,fun yes => (blocked yes.1).elim⟩

def choose (rank : Nat) := (p.mapping.candidate rank).bind p.submit

theorem choose_iff : (∃ i, (p.choose i).isSome) ↔ p.mapping.ready ∧ p.preserves := by
  rw [p.mapping.ready_iff A.base.checked]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨f,seen⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨w,_,actual⟩ := Option.bind_eq_some_iff.mp seen
    have yes := (p.submits_iff w).mp (Option.isSome_iff_exists.mpr ⟨f,actual⟩)
    exact ⟨⟨w,yes.1⟩,yes.2⟩
  · rintro ⟨⟨w,verified⟩,good⟩
    obtain ⟨n,read⟩ := p.mapping.available w
    exact ⟨n,by rw [choose,read,Option.bind_some]; exact (p.submits_iff _).mpr ⟨verified,good⟩⟩

end Plan

def interpret (rank : Nat) := (prepare A B d).bind (fun p => p.choose rank)

theorem interpret_iff : (∃ i, (interpret A B d i).isSome) ↔
    ∃ p, prepare A B d = some p ∧ p.mapping.ready ∧ p.preserves := by
  unfold interpret
  cases h : prepare A B d with
  | none => simp
  | some p =>
    simp only [Option.bind_some,Option.some.injEq,p.choose_iff]
    exact ⟨fun h => ⟨p,rfl,h⟩,fun ⟨_,eq,h⟩ => eq.symm ▸ h⟩

def reader (n : Nat) : DiagramReader Vertex Data (equality n) :=
  ⟨fun f => f.vertex n,interpret⟩

#print axioms Plan.choose_iff
#print axioms interpret_iff
#print axioms reader

end Public.ChannelMap
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
