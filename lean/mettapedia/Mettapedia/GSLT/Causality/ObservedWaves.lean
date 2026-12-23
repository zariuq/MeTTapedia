module

public import Mettapedia.GSLT.Causality.ObservedDemands

/-!
# When observations of single firings determine observations of whole waves

A label names what the firing publishes, not how it was selected.
A wave observer sees the labels and the final bag; the list indexes
the requested participants, not an execution order.

If the label fixes production, inclusion on single firings from
arbitrary bags forces a matching choice for each instruction, with
identical consumption and at most its read requirements. This choice
also works in the presence of arbitrary other participants, even
when several readers share one copy. Without the hypothesis a
consuming rule can hide a returned resource behind the same label.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ResourceInteraction.System

universe u v w z

variable {X : Type u} {S : System.{u,v} X} {T : System.{u,w} X} {A : Type z}
variable (report : S.Entry → A) (other : T.Entry → A)

def Matches :=
  ∀ i, ∃ j, other j = report i ∧ T.consume j.2 = S.consume i.2 ∧
    T.produce j.2 = S.produce i.2 ∧ T.read j.2 ≤ S.read i.2

variable [DecidableEq X]

def Single (M : Multiset X) (label : A) (N : Multiset X) :=
  ∃ i, report i = label ∧ S.Enables M i.2 ∧ N = S.fire M i.2

def Together (M : Multiset X) (labels : List A) (N : Multiset X) :=
  ∃ is : List S.Entry, is.map report = labels ∧ S.StepEnables M is ∧
    N = S.waveTarget M is

theorem together_one (M : Multiset X) (a : A) (N : Multiset X) :
    Together report M [a] N ↔ Single report M a N := by
  constructor
  · rintro ⟨_|⟨i,_|⟨j,rest⟩⟩,eq,en,post⟩
    · simp at eq
    · exact ⟨i,(List.cons.inj eq).1,by simpa using en,
        by simpa [waveTarget,stepConsume,stepProduce,fire] using post⟩
    · simp at eq
  · rintro ⟨i,rfl,en,post⟩
    exact ⟨[i],rfl,by simpa using en,by simpa [waveTarget,stepConsume,stepProduce,fire] using post⟩

/-- If the label can hide production, test a firing alongside an
observer who needs to read a specified bag at the same instant.
These reads are shared with each other, not with consumption. -/
def Beside (read M : Multiset X) (labels : List A) (N : Multiset X) :=
  ∃ is : List S.Entry, is.map report = labels ∧
    S.stepConsume is + (S.stepRead is ∪ read) ≤ M ∧ N = S.waveTarget M is

@[simp] theorem beside_zero (M : Multiset X) (labels : List A) (N : Multiset X) :
    Beside report 0 M labels N ↔ Together report M labels N := by
  simp [Beside,Together,StepEnables]

/-- A replacement may stop taking and returning some copies. It may
use the copies so released to meet extra read requirements. -/
def Shadows :=
  ∀ i, ∃ j d, other j = report i ∧ S.consume i.2 = T.consume j.2 + d ∧
    S.produce i.2 = T.produce j.2 + d ∧ T.read j.2 ≤ S.read i.2 + d

omit [DecidableEq X] in
theorem Matches.shadows (h : Matches report other) : Shadows report other := by
  intro i
  obtain ⟨j,l,c,o,r⟩ := h i
  exact ⟨j,0,l,by simp [c],by simp [o],by simpa using r⟩

theorem Shadows.batch (h : Shadows report other) (is : List S.Entry) :
    ∃ (js : List T.Entry) (d : Multiset X), js.map other = is.map report ∧
      S.stepConsume is = T.stepConsume js + d ∧ S.stepProduce is = T.stepProduce js + d ∧
      T.stepRead js ≤ S.stepRead is + d := by
  induction is with
  | nil => exact ⟨[],0,by simp [stepConsume,stepProduce,stepRead]⟩
  | cons i is ih =>
    obtain ⟨js,d,labels,take,send,read⟩ := ih
    obtain ⟨j,b,l,m,p,r⟩ := h i
    refine ⟨j::js,b+d,by simp [l,labels],?_,?_,?_⟩
    · simp [stepConsume] at take ⊢
      rw [take,m]; ac_rfl
    · simp [stepProduce] at send ⊢
      rw [send,p]; ac_rfl
    · rw [Multiset.le_iff_count] at r read ⊢
      intro x
      have ha := r x
      have hb := read x
      simp [stepRead] at ha hb ⊢
      omega

theorem Shadows.beside (h : Shadows report other) (b M : Multiset X)
    (as : List A) (N : Multiset X) :
    Beside report b M as N → Beside other b M as N := by
  rintro ⟨is,rfl,en,rfl⟩
  obtain ⟨js,d,l,c,p,r⟩ := h.batch _ _ is
  refine ⟨js,l,?_,?_⟩
  · rw [Multiset.le_iff_count] at en r ⊢
    intro x
    have old := en x
    have less := r x
    simp only [c,Multiset.count_union,Multiset.count_add] at old less ⊢
    omega
  · ext x
    have old := Multiset.le_iff_count.mp en x
    simp only [waveTarget,c,p,Multiset.count_add,Multiset.count_sub] at old ⊢
    omega

/-- One diagnostic per instruction: start it with its least bag
and keep every read occurrence available for a second reader. -/
def Probes :=
  ∀ i, Beside other (S.read i.2) (S.endpoints i).need [report i] (S.endpoints i).leave

theorem self_probe : Probes report report := by
  intro i
  refine ⟨[i],rfl,?_,?_⟩
  · simp [endpoints,stepConsume,stepRead]
  · simpa [waveTarget,stepConsume,stepProduce,fire] using
      ((S.endpoints_iff i _ _).mp (S.endpoints i).self).2

theorem shadows_of_probes (h : Probes report other) : Shadows report other := by
  intro i
  obtain ⟨_|⟨j,_|⟨k,rest⟩⟩,l,en,post⟩ := h i
  · simp at l
  · simp [endpoints,stepConsume,stepRead] at en
    simp [endpoints,waveTarget,stepConsume,stepProduce] at post
    have le : T.consume j.2 ≤ S.consume i.2 :=
      le_of_add_le_add_right ((add_le_add le_rfl Multiset.le_union_right).trans en)
    obtain ⟨d,hd⟩ := exists_add_of_le le
    refine ⟨j,d,(List.cons.inj l).1,hd,?_,?_⟩
    · ext x
      have out := congrArg (Multiset.count x) post
      simp only [hd,Multiset.count_add,Multiset.count_sub] at out ⊢
      omega
    · rw [hd,add_assoc] at en
      rw [add_comm]
      exact Multiset.le_union_left.trans (le_of_add_le_add_left en)
  · simp at l

theorem beside_iff_probes :
    (∀ b M as N, Beside report b M as N → Beside other b M as N) ↔
      Probes report other := by
  constructor
  · exact fun h i => h _ _ _ _ (self_probe report i)
  · exact fun h => Shadows.beside _ _ (shadows_of_probes _ _ h)

/-- The companion may itself take resources or publish new ones.
Only its reads can overlap the tested batch. -/
def Context (d : WaveDemand X) (out M : Multiset X) (labels : List A) (N : Multiset X) :=
  ∃ is : List S.Entry, is.map report = labels ∧
    d.consume + S.stepConsume is + (S.stepRead is ∪ d.read) ≤ M ∧
    N = M - (d.consume + S.stepConsume is) + S.stepProduce is + out

theorem context_iff (d : WaveDemand X) (out M : Multiset X) (labels : List A) (N : Multiset X) :
    Context report d out M labels N ↔
      ∃ U V, M = d.consume + U ∧ Beside report d.read U labels V ∧ N = V + out := by
  constructor
  · rintro ⟨is,rfl,en,rfl⟩
    rw [add_assoc] at en
    obtain ⟨U,h⟩ := exists_add_of_le ((Multiset.le_add_right _ _).trans en)
    rw [h] at en ⊢
    exact ⟨U,_,rfl,⟨is,rfl,le_of_add_le_add_left en,rfl⟩,
      by simp [← tsub_tsub,waveTarget]⟩
  · rintro ⟨U,V,rfl,⟨is,rfl,en,rfl⟩,rfl⟩
    exact ⟨is,rfl,by rw [add_assoc]; exact add_le_add le_rfl en,
      by simp [← tsub_tsub,waveTarget]⟩

theorem context_iff_probes :
    (∀ d out M as N, Context report d out M as N → Context other d out M as N) ↔
      Probes report other := by
  constructor
  · intro test
    apply (beside_iff_probes report other).mp
    intro b M as N
    simpa [Context,Beside,waveTarget] using test ⟨0,b⟩ 0 M as N
  · intro probes d out M as N
    rw [context_iff,context_iff]
    rintro ⟨U,V,e,old,h⟩
    exact ⟨U,V,e,(beside_iff_probes _ _).mpr probes _ _ _ _ old,h⟩

theorem Matches.context (h : Matches report other) (d : WaveDemand X) (out M : Multiset X)
    (as : List A) (N : Multiset X) :
    Context report d out M as N → Context other d out M as N :=
  (context_iff_probes _ _).mpr
    (fun i => Shadows.beside _ _ (h.shadows _ _) _ _ _ _ (self_probe _ i)) d out M as N

theorem Matches.parallel (h : Matches report other) (M : Multiset X)
    (as : List A) (N : Multiset X) :
    Together report M as N → Together other M as N := by
  simpa only [beside_zero] using Shadows.beside _ _ (h.shadows _ _) 0 M as N

/-- It suffices that matching labels in the two systems determine
the same output, without choosing a decoding function. -/
theorem match_of_single
    (fixed : ∀ i j, other j = report i → T.produce j.2 = S.produce i.2)
    (h : ∀ M a N, Single report M a N → Single other M a N) : Matches report other := by
  intro i
  obtain ⟨j,l,en,post⟩ := h _ _ _ ⟨i,rfl,(S.endpoints_iff i _ _).mp (S.endpoints i).self⟩
  obtain ⟨f,input,output⟩ := (T.endpoints_iff j _ _).mpr ⟨en,post⟩
  have prod := fixed i j l
  simp only [endpoints,prod,add_assoc] at input output
  have r := add_left_cancel output
  rw [← r] at input
  exact ⟨j,l,(add_right_cancel input).symm,prod,by rw [r]; exact Multiset.le_add_right _ _⟩

theorem parallel_iff_single
    (fixed : ∀ i j, other j = report i → T.produce j.2 = S.produce i.2) :
    (∀ M as N, Together report M as N → Together other M as N) ↔
      (∀ M a N, Single report M a N → Single other M a N) := by
  constructor
  · intro step M a N
    simpa only [together_one] using step M [a] N
  · exact fun h => Matches.parallel _ _ (match_of_single _ _ fixed h)

theorem single_republish (M : Multiset X) (a : A) (N : Multiset X) :
    Single report M a N ↔ Single (S := S.takeRepublish) report M a N := by
  constructor
  · rintro ⟨i,rfl,en,rfl⟩
    exact ⟨i,rfl,(S.takeRepublish_enables_iff M i.2).mpr en,
      (S.takeRepublish_fire M i.2 en).symm⟩
  · rintro ⟨i,rfl,en,rfl⟩
    have old := (S.takeRepublish_enables_iff M i.2).mp en
    exact ⟨i,rfl,old,S.takeRepublish_fire M i.2 old⟩

open Controls (oneEquation twoCalls)
open ReadWaveControls (first second read_rendering_changes_wave_authority)

theorem hidden_republication :
    let N := oneEquation.waveTarget twoCalls [first,second]
    Together (S := oneEquation) id twoCalls [first,second] N ∧
    ¬ Together (S := oneEquation.takeRepublish) id twoCalls [first,second] N := by
  refine ⟨⟨[first,second],rfl,read_rendering_changes_wave_authority.1,rfl⟩,?_⟩
  rintro ⟨js,eq,h,_⟩
  rw [List.map_id] at eq
  subst js
  exact read_rendering_changes_wave_authority.2 h

end Mettapedia.GSLT.Causality.ResourceInteraction.System
