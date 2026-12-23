module

public import Mettapedia.Languages.MeTTa.Relay.RequestOutcomes

/-!
# Certifying coverage of a compiled request program

A retained trail proves that a row came from the client. A different
check establishes that no possible return is lost. Each local cut
compares one answer and resource demand with the advertised table.
It can use only previously justified subprograms. A proof may share
a continuation, even when the requests leading to it are different.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome.Coverage

open Handler Mettapedia.GSLT.Causality.ResourceInteraction
open WaveDemand (Offer Covers)

variable {Q A X : Type} {R : Q → Type} (menu : Menu R) (use : Use R X)

abbrev Claims (R : Q → Type) (A X : Type) := List (Program Q R A × List (Offer X A))

def Includes (ys xs : List (Offer X A)) :=
  ∀ x ∈ xs, ∃ y ∈ ys, Covers y x

theorem includes_iff (ys xs : List (Offer X A)) :
    Includes ys xs ↔ ∀ M a N, visible xs M a N → visible ys M a N :=
  (WaveDemand.included (S := {x | x ∈ xs}) (T := {y | y ∈ ys})).symm

variable [DecidableEq X]

/-- Each antecedent names a subprogram, not just its answer type.
All occurrences of the same proof may point to a single earlier row. -/
inductive Local (prior : Claims R A X) : Program Q R A → List (Offer X A) → Prop
  | answer {a ys} (covered : Includes ys [(WaveDemand.empty,a)]) : Local prior (.ret a) ys
  | failure {ys} : Local prior .fail ys
  | fork {p q ys left right}
      (l : (p,left) ∈ prior) (r : (q,right) ∈ prior)
      (covered : Includes ys (left ++ right)) : Local prior (.choose p q) ys
  | question {q : Q} {k : R q → Program Q R A} {ys}
      (each : ∀ r ∈ menu q, ∃ xs, (k r,xs) ∈ prior ∧
        Includes ys (xs.map (prepend (use q r)))) : Local prior (.ask q k) ys

inductive Valid : Claims R A X → Prop
  | nil : Valid []
  | next {prior p ys} (old : Valid prior) (last : Local menu use prior p ys) :
      Valid ((p,ys)::prior)

def Sufficient (p : Program Q R A) (ys : List (Offer X A)) :=
  ∀ M a N, (∃ ts, Journey menu use p M (ts,a) N) → visible ys M a N

theorem sufficient_iff (p : Program Q R A) (ys : List (Offer X A)) :
    Sufficient menu use p ys ↔ Includes ys ((table menu p).map (fromRow use)) := by
  simp only [includes_iff,explicit,Sufficient]

theorem local_sound {prior : Claims R A X} {p : Program Q R A} {ys : List (Offer X A)}
    (cert : Local menu use prior p ys)
    (ih : ∀ t ws, (t,ws) ∈ prior → Sufficient menu use t ws) :
    Sufficient menu use p ys := by
  cases cert with
  | answer cover => exact (sufficient_iff ..).mpr cover
  | failure => exact (sufficient_iff ..).mpr (by simp [Includes,table])
  | fork l r cover =>
    intro M a N outcome
    apply (includes_iff _ _).mp cover M a N
    rw [append_iff]
    obtain ⟨ts,j⟩ := outcome
    cases j with
    | left d => exact .inl (ih _ _ l M a N ⟨_,d⟩)
    | right d => exact .inr (ih _ _ r M a N ⟨_,d⟩)
  | question each =>
    rintro M a N ⟨ts,j⟩
    cases j with
    | ask r hit step run =>
      obtain ⟨xs,ref,ok⟩ := each r hit
      exact (includes_iff _ _).mp ok M _ N ((prepend_iff _ _ _ _ _).mpr
        ⟨_,step,ih _ _ ref _ _ N ⟨_,run⟩⟩)

theorem sound {book : Claims R A X} (valid : Valid menu use book) :
    ∀ p ys, (p,ys) ∈ book → Sufficient menu use p ys := by
  induction valid with
  | nil => simp
  | next _ step ih =>
    intro p ys member
    rcases List.mem_cons.mp member with h|h
    · cases h; exact local_sound menu use step ih
    · exact ih p ys h

theorem weaken {Γ Δ : Claims R A X} (sub : Γ ⊆ Δ) {p : Program Q R A}
    {ys : List (Offer X A)} (h : Local menu use Γ p ys) : Local menu use Δ p ys := by
  cases h with
  | answer c => exact .answer c
  | failure => exact .failure
  | fork i j c => exact .fork (sub i) (sub j) c
  | question each =>
    refine .question fun r hit => ?_
    obtain ⟨xs,ref,c⟩ := each r hit
    exact ⟨xs,sub ref,c⟩

theorem combine {Γ Δ : Claims R A X} (g : Valid menu use Γ) (d : Valid menu use Δ) :
    Valid menu use (Γ ++ Δ) := by
  induction g with
  | nil => exact d
  | next _ step ih =>
    exact .next ih (weaken _ _ (List.subset_append_left _ _) step)

theorem gather {B : Type} (bs : List B) (k : B → Program Q R A)
    (out : B → List (Offer X A))
    (h : ∀ b, ∃ Γ, Valid menu use Γ ∧ (k b,out b) ∈ Γ) :
    ∃ Γ, Valid menu use Γ ∧ ∀ b ∈ bs, (k b,out b) ∈ Γ := by
  induction bs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons b bs ih =>
    obtain ⟨xs,x,w⟩ := h b
    obtain ⟨ys,y,more⟩ := ih
    refine ⟨xs ++ ys, combine _ _ x y, ?_⟩
    intro m both
    rcases List.mem_cons.mp both with rfl|u
    · exact List.mem_append_left _ w
    · exact List.mem_append_right _ (more m u)

variable [DecidableEq A]

omit [DecidableEq A] in
theorem enter {Γ : Claims R A X} {p : Program Q R A} {ys : List (Offer X A)}
    (v : Valid menu use Γ) (h : Local menu use Γ p ys) :
    ∃ Δ, Valid menu use Δ ∧ (p,ys) ∈ Δ :=
  ⟨_,.next v h,List.mem_cons_self⟩

theorem standard (p : Program Q R A) :
    ∃ Γ, Valid menu use Γ ∧ (p,compile menu use p) ∈ Γ := by
  induction p with
  | ret a =>
    exact enter _ _ .nil (.answer ((includes_iff ..).mpr fun _ _ _ => id))
  | fail => exact enter _ _ .nil .failure
  | choose p q ip iq =>
    obtain ⟨xs,x,u⟩ := ip
    obtain ⟨ys,y,v⟩ := iq
    refine enter menu use (combine _ _ x y) (.fork (List.mem_append_left _ u)
        (List.mem_append_right _ v) ?_)
    rw [compile]
    exact (WaveDemand.compressed _).2.2
  | ask q k ih =>
    obtain ⟨Γ,g,each⟩ := gather menu use (menu q) k (fun r => compile menu use (k r)) ih
    refine enter menu use g (.question fun r hr => ⟨_,each _ hr,?_⟩)
    rw [compile]
    exact fun x hit => (WaveDemand.compressed _).2.2 _ (List.mem_flatMap.mpr ⟨_,hr,hit⟩)

omit [DecidableEq X] [DecidableEq A] in
theorem trans {xs ys zs : List (Offer X A)}
    (ab : Includes xs ys) (bc : Includes ys zs) : Includes xs zs := by
  intro z mem
  obtain ⟨y,h,c⟩ := bc z mem
  obtain ⟨x,g,d⟩ := ab y h
  exact ⟨x,g,d.trans c⟩

omit [DecidableEq A] in
theorem larger {Γ : Claims R A X} {p : Program Q R A} {ys zs : List (Offer X A)}
    (h : Local menu use Γ p ys) (covers : Includes zs ys) :
    Local menu use Γ p zs := by
  cases h with
  | answer c => exact .answer (trans covers c)
  | failure => exact .failure
  | fork i j c => exact .fork i j (trans covers c)
  | question each =>
    refine .question fun r hit => ?_
    obtain ⟨xs,ref,c⟩ := each r hit
    exact ⟨xs,ref,trans covers c⟩

omit [DecidableEq A] in
theorem antecedents {Γ : Claims R A X} (valid : Valid menu use Γ)
    {p : Program Q R A} {ys : List (Offer X A)} (mem : (p,ys) ∈ Γ) :
    ∃ Δ, Valid menu use Δ ∧ Local menu use Δ p ys := by
  induction valid with
  | nil => contradiction
  | next old last ih =>
    rcases List.mem_cons.mp mem with eq|prior
    · cases eq; exact ⟨_,old,last⟩
    · exact ih prior

theorem certificate_iff (p : Program Q R A) (ys : List (Offer X A)) :
    (∃ Γ, Valid menu use Γ ∧ (p,ys) ∈ Γ) ↔ Sufficient menu use p ys := by
  constructor
  · rintro ⟨Γ,h,j⟩
    exact sound menu use h _ _ j
  · intro covers
    obtain ⟨Γ,h,j⟩ := standard menu use p
    obtain ⟨Δ,d,step⟩ := antecedents _ _ h j
    refine enter _ _ d (larger _ _ step ((includes_iff ..).mpr ?_))
    intro M a N run
    exact covers M a N ((correct _ _ _ _ _ _).mp run)

def advertised (p : Program Q R A) (ts : List (Trail (Listed menu) p)) :=
  ts.map fun t => fromRow use (trace (Listed menu) p t)

omit [DecidableEq A] in
theorem genuine (p : Program Q R A) (ts : List (Trail (Listed menu) p)) :
    advertised menu use p ts ⊆ (table menu p).map (fromRow use) := by
  intro x mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,rfl⟩ := (index menu p).surjective t
  exact List.mem_map.mpr ⟨_,List.get_mem _ i,congrArg (fromRow use) (at_index menu p i).symm⟩

theorem retained_iff (p : Program Q R A) (ts : List (Trail (Listed menu) p)) :
    (∃ Γ, Valid menu use Γ ∧ (p,advertised menu use p ts) ∈ Γ) ↔
      visible (advertised menu use p ts) = visible ((table menu p).map (fromRow use)) := by
  rw [certificate_iff,sufficient_iff,includes_iff]
  constructor
  · intro cover
    funext M a N
    exact propext ⟨fun ⟨x,h,ok⟩ => ⟨x,genuine _ _ _ _ h,ok⟩,cover M a N⟩
  · intro same
    rw [same]
    exact fun _ _ _ => id

end Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome.Coverage
