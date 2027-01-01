module

public import Mettapedia.GSLT.Compilation.Correctness.RelationReads
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution

/-!
# Conversion obligations of a scoped call

A run can be replayed against a different equality when the new
equality justifies the pairs used by this run. A change of provider
only needs the tuples that were read. Both lists are finite and
ordered. This applies to the body of an equation as well as a root
contraction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConversionReads

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Hosting.Premises.CallReturn
open ScopedPremiseCorrespondence
open CallConversion (Read Evidence RequestAt entries calls)
open RelationReads (Use Available EventAt image reads uses extend)

abbrev Pairing := Pattern × Pattern

variable {l : LanguageDef.Source} {env dst : Engine.RelationEnv} {T U : Setoid Pattern}

def pairs : Evidence T (image env l) → List Pairing
  | .change p => [(p.input,p.redex),(p.contractum,p.output)]
  | .read (.capture _ raw shown ..) => [(raw,shown)]
  | .read (.relation _ _ _ raw shown ..) => raw.zip shown
  | _ => []

def changes : List (EventAt T env l) → List Pairing
  | [] => []
  | .enter label :: events => pairs label ++ changes events
  | _ :: events => changes events

def Accepts (T : Setoid Pattern) (p : Pairing) : Prop := T.r p.1 p.2

theorem changes_append (left right : List (EventAt T env l)) :
    changes (left ++ right) = changes left ++ changes right := by
  induction left with
  | nil => rfl
  | cons head _ ih => cases head <;> simp only [List.cons_append,changes,ih,List.append_assoc]

private theorem tuple {xs ys} (h : List.Forall₂ T.r xs ys) :
    (∀ p ∈ xs.zip ys, Accepts T p) ∧
    ∀ U, (∀ p ∈ xs.zip ys, Accepts U p) → List.Forall₂ U.r xs ys := by
  induction h with
  | nil => exact ⟨by simp,fun _ _ => .nil⟩
  | cons h _ ih =>
    simp only [List.zip_cons_cons,List.forall_mem_cons]
    exact ⟨⟨h,ih.1⟩,fun U k => .cons k.1 (ih.2 U k.2)⟩

private theorem read (op : Read T (image env l))
    (ok : ∀ p ∈ pairs (.read op), Accepts U p)
    (given : ∀ u ∈ uses (.read op), Available l dst u) :
    (∀ p ∈ pairs (.read op), Accepts T p) ∧
    ∃ d : Read U (image dst l), d.question = op.question ∧ d.response = op.response ∧
        uses (.read d) = uses (.read op) ∧ pairs (.read d) = pairs (.read op) := by
  cases op with
  | fresh bs x term result test =>
    exact ⟨by simp [pairs],.fresh bs x term result test,rfl,rfl,rfl,rfl⟩
  | supply bs names known entered =>
    exact ⟨by simp [pairs],.supply bs names known entered,rfl,rfl,rfl,rfl⟩
  | capture out raw shown same matched found =>
    simp only [pairs,List.forall_mem_singleton] at ok ⊢
    exact ⟨same,.capture out raw shown ok matched found,rfl,rfl,rfl,rfl⟩
  | relation name bs args raw shown found same extra final matched merged =>
    have accepted : raw ∈ args.read ((image dst l).query name) bs := by
      have use := given _ (List.mem_singleton_self _)
      rw [ScopedPatterns.Columns.read] at found ⊢
      cases h : args.offer bs with
      | none => rw [h] at found; contradiction
      | some request =>
        rw [h] at use
        exact use
    have agreement := tuple same
    exact ⟨agreement.1,.relation name bs args raw shown accepted (agreement.2 U ok)
      extra final matched merged,rfl,rfl,rfl,rfl⟩

private theorem entry {q label b} (step : (calls T (image env l)).entry q label b)
    (ok : ∀ p ∈ pairs label, Accepts U p)
    (given : ∀ u ∈ uses label, Available l dst u) :
    (∀ p ∈ pairs label, Accepts T p) ∧
    ∃ label', (calls U (image dst l)).entry q label' b ∧
      uses label' = uses label ∧ pairs label' = pairs label := by
  obtain ⟨site,a,rfl,rfl,rfl⟩ := step
  cases site with
  | root i =>
    exact ⟨by simp [CallConversion.entries,pairs],_,⟨.root i,a,rfl,rfl,rfl⟩,rfl,rfl⟩
  | child =>
    rcases a with ⟨s,x,y,t,h₁,h₂⟩
    simp only [CallConversion.entries,pairs,List.forall_mem_cons] at ok ⊢
    exact ⟨⟨h₁,h₂,by simp⟩,_,⟨.child,⟨s,x,y,t,ok.1,ok.2.1⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  | read =>
    obtain ⟨available,d,hq,hr,hu,hp⟩ := read a ok given
    exact ⟨available,_,⟨.read,d,congrArg Sum.inr hq,rfl,congrArg Body.yield hr⟩,hu,hp⟩

/-- Replacing equality never changes which requests the provider sees. -/
theorem reuse {focus v trace} (run : Evaluation (calls T (image env l)) focus v trace)
    (ok : ∀ p ∈ changes trace, Accepts U p)
    (given : ∀ u ∈ reads trace, Available l dst u) :
    (∀ p ∈ changes trace, Accepts T p) ∧
    ∃ trace', Evaluation (calls U (image dst l)) focus v trace' ∧
      reads trace' = reads trace ∧ changes trace' = changes trace := by
  induction run with
  | @enter q label b v trace rule _ ih =>
    simp only [changes,List.forall_mem_append] at ok
    simp only [reads,List.forall_mem_append] at given
    obtain ⟨one,index,issue,same,pair⟩ := entry rule ok.1 given.1
    obtain ⟨good,tail,rest,eq,changed⟩ := ih ok.2 given.2
    exact ⟨by simpa only [changes,List.forall_mem_append] using And.intro one good,
      _,.enter issue rest,by rw [reads,reads,same,eq],by rw [changes,changes,pair,changed]⟩
  | check _ _ _ => contradiction
  | @invoke q k r v one rest _ _ left right =>
    simp only [changes,changes_append,List.forall_mem_append] at ok
    simp only [reads,RelationReads.reads_append,List.forall_mem_append] at given
    obtain ⟨first,x,hx,ex,mx⟩ := left ok.1 given.1
    obtain ⟨last,y,hy,ey,my⟩ := right ok.2 given.2
    exact ⟨by simpa only [changes,changes_append,List.forall_mem_append] using And.intro first last,
      _,.invoke hx hy,by simp only [reads,RelationReads.reads_append,ex,ey],
      by simp only [changes,changes_append,mx,my]⟩
  | fresh openNames => cases openNames
  | yield v => exact ⟨by simp [changes],_,.yield v,rfl,rfl⟩
  | returned v => exact ⟨by simp [changes],_,.returned v,rfl,rfl⟩

/-- Exactly the pairs visited in the trace generate a finite
presentation of sufficient equality for replay. -/
def generated (ps : List Pairing) : Setoid Pattern :=
  ⟨Relation.EqvGen (fun x y => (x,y) ∈ ps), .mk
    (fun _ => .refl _) (fun h => .symm _ _ h) (fun h k => .trans _ _ _ h k)⟩

theorem used {focus v trace} (run : Evaluation (calls T (image env l)) focus v trace) :
    (∀ p ∈ changes trace, Accepts T p) ∧ (∀ u ∈ reads trace, Available l env u) := by
  have localRead : ∀ u ∈ reads trace, Available l (extend .empty (reads trace)) u :=
    fun _ m => (RelationReads.extend_iff _ _).mpr (.inr m)
  refine ⟨(reuse (U := generated (changes trace)) run ?_ localRead).1,?_⟩
  · intro p m
    exact Relation.EqvGen.rel _ _ m
  · exact (RelationReads.reuse run localRead).1

theorem replay {focus v trace} (run : Evaluation (calls T (image env l)) focus v trace)
    (conversions : ∀ p ∈ changes trace, Accepts U p)
    (queries : ∀ u ∈ reads trace, Available l dst u) :
    ∃ other, Evaluation (calls U (image dst l)) focus v other ∧
      reads other = reads trace ∧ changes other = changes trace :=
  (reuse run conversions queries).2

theorem body_iff (b : CallConversion.Block) (v : Response) :
    CallConversion.Runs (CallFirings.Returns (CallConversion.compile T (image env l))) b v ↔
      ∃ trace, Evaluation (calls T (image env l)) (.run b) v trace := by
  constructor
  · intro h
    exact evaluation_of_withoutFresh _ _
      (fun q v a => (CallFirings.Entry.returns_iff q v).mp a) h
  · rintro ⟨trace,h⟩
    induction b generalizing trace with
    | refuse => cases h
    | check e => cases e
    | yield => cases h; rfl
    | fresh => cases h with | fresh opened => cases opened
    | invoke q k ih =>
      cases h with
      | invoke ask rest =>
        exact ⟨_,(CallFirings.Entry.returns_iff q _).mpr ⟨_,ask⟩,ih _ _ rest⟩

end Mettapedia.GSLT.Compilation.Correctness.ConversionReads
