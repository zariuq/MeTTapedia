module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.EqualEnds
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AnsweredRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OrdinaryServices
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# A judgment that tells equal constants apart

The language has two constants with the equation `A = B`, and a judgment `marked`
whose only rule is `marked(A)`. A path from `A` to `A` and a path from `A` to `B` are
alike and have the same answer. The statements `marked(A)` and `marked(B)` have
different answers, although their arguments are provably equal. An
interpretation that sends a constant to `A` and one that sends it to `B` can
therefore be exchanged in questions about equations, steps and paths only.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.EqualConstants

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section Header)
open DependentJudgments IndCompiler.Contextual
open Motion (Query AtPoint observe)
open Motion.Display (Related)
open Program (Alike Moving Reads closed_by_instance)
open Observations.CollectionRetypes

section Reading
set_option maxRecDepth 100000

def objects : Section := .objects (.inductives [
  ⟨"T",[],[],.name "Type",[⟨"A",[],.name "T"⟩,⟨"B",[],.name "T"⟩]⟩])

def marked : Header := ⟨"marked",[⟨"x",[],.name "T"⟩],[],.ordinary,none,false⟩

/-- `Same . |- A = B`. -/
def sameSite : MovementTelescopes.Site :=
  ⟨⟨[],0,"EqualConstants",0,0,0⟩,
    .movement ⟨"Same",[],[],true,.apply "A" [],.apply "B" [],[]⟩,1⟩

/-- `Mark . |- marked(A)`. -/
def markSite : MovementTelescopes.Site :=
  ⟨⟨[],0,"EqualConstants",1,0,0⟩,
    .inference ⟨"Mark",[],[],⟨"marked",[.apply "A" []]⟩,none,[]⟩,1⟩

def selection : MovementTelescopes.Selection where
  target := ["EqualConstants"]
  parts := [objects,.judgments [marked]]
  sites := [sameSite,markSite]
  distinct := by simp [sameSite,markSite]

theorem decoded : (assemble selection.parts (Motion.collections selection)).toOption.isSome := by
  kernel_reflexivity

def entry : Entry :=
  (assemble selection.parts (Motion.collections selection)).toOption.get decoded

def sort {n : Nat} : Term n := .const `T
def first {n : Nat} : Term n := .const `A
def second {n : Nat} : Term n := .const `B

def sig : Signature := [⟨marked,1,.snoc .nil sort⟩]

def mark {n : Nat} (x : Term n) : Call sig n :=
  ⟨⟨0,by decide⟩,(vector 1 [x]).get (by simp [vector])⟩

def sameScheme : Motion.Scheme sig :=
  ⟨0,.nil,Motion.together [],.equation sort first second⟩

def markScheme : Motion.Scheme sig :=
  ⟨0,.nil,Motion.together [],.judgment (mark first)⟩

def advice : Motion.Advice := fun _ _ {_} _ _ => some sort

theorem same_read : Motion.lower entry sig (advice entry sameSite) sameSite = some sameScheme := by
  kernel_reflexivity

theorem mark_read : Motion.lower entry sig (advice entry markSite) markSite = some markScheme := by
  kernel_reflexivity

def theory : Motion.Theory where
  source := selection
  entry := entry
  judgments := sig
  sites := [sameScheme,markScheme]
  advice := advice
  objects := by kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by
    change List.mapM _ [sameSite,markSite] = _
    simp [same_read,mark_read]

def program : Program where
  source := selection
  root := theory
  selected := by kernel_reflexivity
  services := []

theorem valid {qs : List Check} (fuel : Nat) (h : (propose entry fuel qs).isSome) :
    Valid entry qs := by
  obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp h
  exact proposed _ _ _ proof

/-- A question without context and without assumptions. -/
def ask (g : Motion.Goal sig 0) : Query theory := ⟨0,.nil,[],g⟩

theorem at_first : AtPoint theory ⟨0,.nil,[],⟨sort,first⟩⟩ := valid 20 (by kernel_reflexivity)
theorem at_second : AtPoint theory ⟨0,.nil,[],⟨sort,second⟩⟩ := valid 20 (by kernel_reflexivity)

theorem typed_law : Motion.Typed theory (ask (.equation sort first second)) :=
  valid 20 (by kernel_reflexivity)

theorem typed_first : Motion.Typed theory (ask (.judgment (mark first))) :=
  valid 20 (by kernel_reflexivity)

theorem typed_second : Motion.Typed theory (ask (.judgment (mark second))) :=
  valid 20 (by kernel_reflexivity)

theorem same_checks : Valid entry (Motion.applyAt sameScheme .nil [] Fin.elim0).obligations.checks :=
  valid 20 (by kernel_reflexivity)

theorem mark_checks : Valid entry (Motion.applyAt markScheme .nil [] Fin.elim0).obligations.checks :=
  valid 20 (by kernel_reflexivity)

theorem quiet : FamilyReading.Receiving.isolated program := by kernel_reflexivity

theorem plain : Motion.Display.plainTerms theory := by kernel_reflexivity

end Reading

def a : program.State := ⟨_,at_first⟩
def b : program.State := ⟨_,at_second⟩

/-- `marked(A)`. -/
def markA : program.Claim := ⟨_,typed_first⟩

/-- `marked(B)`. -/
def markB : program.Claim := ⟨_,typed_second⟩

abbrev ruleSame : theory.Index := ⟨0,by simp [theory,selection]⟩
abbrev ruleMark : theory.Index := ⟨1,by simp [theory,selection]⟩

theorem site_cases (i : theory.Index) : i = ruleSame ∨ i = ruleMark := by
  obtain ⟨i,h⟩ := i
  have : i < 2 := by simpa [theory,selection] using h
  simp only [Fin.mk.injEq]
  omega

variable {n : Nat}

theorem mark_at (σ : Assignment 0 n) : (mark first : Call sig 0).atSub σ = mark first := by
  refine congrArg (Call.mk (⟨0,by decide⟩ : Fin sig.length)) (funext fun i => ?_)
  obtain ⟨i,h⟩ := i
  have h : i < 1 := h
  interval_cases i
  rfl

/-- There is one judgment, and it has one argument. -/
theorem mark_eta (c : Call sig n) : ∃ x, c = mark x := by
  obtain ⟨⟨i,h⟩,vs⟩ := c
  have h' : i < 1 := h
  obtain rfl : i = 0 := by omega
  refine ⟨vs (⟨0,by decide⟩ : Fin 1),?_⟩
  refine congrArg (Call.mk (⟨0,by decide⟩ : Fin sig.length)) (funext fun i => ?_)
  obtain ⟨i,h⟩ := i
  have h : i < 1 := h
  interval_cases i
  rfl

theorem mark_fields (x y : Term n) :
    Motion.fields (.judgment (mark x) : Motion.Goal sig n) (.judgment (mark y)) = some [(x,y)] := rfl

private def field (c : Call sig n) : Option (Term n) :=
  if h : 0 < (sig.get c.index).count then some (c.values ⟨0,h⟩) else none

theorem mark_value {x y : Term n} (same : mark x = mark y) : x = y :=
  Option.some.inj (congrArg field same)

theorem law : program.closed ⟨_,typed_law⟩ :=
  closed_by_instance ⟨ruleSame,0,.nil,[],Fin.elim0,rfl,rfl,same_checks,nofun⟩

/-- The language proves `A = B`. -/
theorem equal : program.sourceGraph.Equiv a b :=
  (program.law_iff ⟨_,typed_law⟩ (x := a) (y := b) rfl).mpr law

theorem marked_first : program.closed markA := by
  refine closed_by_instance ⟨ruleMark,0,.nil,[],Fin.elim0,?_,rfl,mark_checks,nofun⟩
  exact congrArg (fun c => (⟨0,.nil,[],.judgment c⟩ : Query theory)) (mark_at Fin.elim0).symm

/-- The two constants are different normal forms. -/
theorem different : ¬ Related theory (first : Term n) second := by
  intro h
  have conv := (related_to_conv_of_bagSetFreeNormalizable_right plain h
    (bagSetFreeNormalizable_of_free (bagSetLitFree_const (by decide)))).1
  have same := normalForm_conv_eq (normalForm_const _) (normalForm_const _) conv
  simp at same

theorem not_marked_second : ¬ program.closed markB := by
  intro proof
  suffices all : ∀ x : Term 0, markB.val = ask (.judgment (mark x)) →
      Related theory x second → False from all _ rfl (.same _)
  refine Program.closed_induction (M := fun q => ∀ x : Term 0,
    q.val = ask (.judgment (mark x)) → Related theory x second → False) ?_ ?_ proof
  · rintro ⟨q,ok⟩ go x here related
    dsimp only at here go
    subst here
    change Motion.Direct theory _ ⟨0,.nil,[],.judgment (mark x)⟩ at go
    cases go with
    | source inst =>
      obtain ⟨i,n,Γ,hs,σ,eq,_⟩ := inst
      rcases site_cases i with rfl | rfl
      · have kind := congrArg (fun q : Query theory => match q.goal with
          | .judgment _ => true
          | _ => false) eq
        exact Bool.noConfusion (show true = false from kind)
      · change Assignment 0 n at σ
        have eq : (⟨0,.nil,[],.judgment (mark x)⟩ : Query theory) =
            ⟨n,Γ,hs,.judgment (mark first)⟩ :=
          eq.trans (congrArg (fun c => (⟨n,Γ,hs,.judgment c⟩ : Query theory)) (mark_at σ))
        injection eq with d c h g
        subst d
        obtain rfl := mark_value (Motion.Goal.judgment.inj (eq_of_heq g))
        exact different related
    | assumption _ _ _ mem => cases mem
    | structural _ apart _ => cases apart
  · rintro ⟨q,ok⟩ use granted available x here related
    dsimp only at here
    subst here
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · exact (FamilyReading.Receiving.no_child quiet k (program.central granted)).elim
    · obtain ⟨_,_,_,path,_⟩ := (program.conversion_iff .modulo _ law).mp granted
      cases path
    · obtain ⟨_,found,_⟩ := (program.provider_iff .modulo _ i j ps).mp granted
      simp [program] at found
    · obtain ⟨g,hs,ps,eq,facts,fields,all⟩ :=
        Motion.Display.agrees_sound theory (Program.display_iff.mp granted)
      have ready := (available r List.mem_cons_self).2
      obtain ⟨⟨n,Γ,ks,g₀⟩,formed⟩ := r
      dsimp only [ask] at eq facts fields
      cases eq
      have none : ks = [] := List.eq_nil_iff_forall_not_mem.mpr fun p mem =>
        List.not_mem_nil ((facts p).mp mem)
      subst none
      cases g₀ with
      | judgment c =>
        obtain ⟨y,rfl⟩ := mark_eta c
        cases (mark_fields y x).symm.trans fields
        simp only [List.forall_mem_cons] at all
        exact ready y rfl (all.1.trans related)
      | _ => simp [Motion.fields] at fields
    · obtain ⟨_,_,inside⟩ := (program.congruence_iff .modulo _ r i).mp granted
      simp [ask,equationContext] at inside

/-- Equal arguments do not make two judgments alike. -/
theorem not_alike : ¬ Alike markA markB := by
  intro h
  exact not_marked_second (by
    have read := (h.reads (.any program)).mp (.proved marked_first)
    exact (Reads.other_iff (fun _ _ seen => by cases seen) (fun _ _ seen => by cases seen)).mp read)

/-- The path from `A` to `A`. -/
def rest : program.Claim :=
  ⟨ask (.path ⟨sort,first⟩ ⟨sort,first⟩),(Motion.path_points rfl).mpr ⟨at_first,at_first⟩⟩

/-- The path from `A` to `B`. -/
def across : program.Claim :=
  ⟨ask (.path ⟨sort,first⟩ ⟨sort,second⟩),(Motion.path_points rfl).mpr ⟨at_first,at_second⟩⟩

theorem paths_alike : Alike rest across :=
  .ends .path (x := a) (y := a) (z := a) (w := b) rfl rfl (.refl _) equal

theorem both_answered : Reads (.any program) rest ∧ Reads (.any program) across := by
  have start : Reads (.any program) rest := .path (x := a) (y := a) rfl .refl
  exact ⟨start,(paths_alike.reads _).mp start⟩

#print axioms not_alike
#print axioms both_answered

end Mettapedia.GSLT.Compilation.Correctness.EqualConstants
