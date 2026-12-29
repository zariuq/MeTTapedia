module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ObservedPrograms

/-!
# Induction with the original premises available

For an observation about a derived judgment we can retain the
original meaning of each of its premises along with the induction
hypothesis. This matters when an operation exposes a typed argument
but its result alone does not determine the argument's type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.RelativeInduction

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading Site readings)
open GuardedPremises (Query Facts)
open ParametricDecode (Declarations)
open ParametricSource (objects)

variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation}
    {N : Numbers H cs own (nothing H)} {V : Type} {X : Places V}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
    {D : Query (table own (nothing H)) B → Prop} {K : Page cs own (nothing H)}
    {P : SequentCode → Prop}

/-- An actual typed sequent with the given code is required. -/
def Witness (N : Numbers H cs own (nothing H)) (X : Places V) (M : Places B.Names)
    (D : Query (table own (nothing H)) B → Prop) (s : SequentCode) :=
  ∃ q, codeSequent X M N q = s ∧ D q

theorem witness_iff (q : Query (table own (nothing H)) B) :
    Witness N X M D (codeSequent X M N q) ↔ D q := by
  constructor
  · rintro ⟨p,h,yes⟩
    exact codeSequent_injective h ▸ yes
  · exact fun h => ⟨q,rfl,h⟩

def Keeps (R P : SequentCode → Prop) (c : InferenceCode) :=
  ∀ (sorts : List SortCode) (vs : List Tree) (Γ : List SortCode) (hs : List Tree),
    (∀ a ∈ c.premises, R (a.sequent sorts vs Γ hs) ∧ P (a.sequent sorts vs Γ hs)) →
    P ⟨Γ,hs,instanceOf sorts vs 0 c.conclusion⟩

theorem without {c : InferenceCode} (ok : c.Keeps P) (R : SequentCode → Prop) :
    Keeps R P c :=
  fun sorts vs Γ hs premises => ok sorts vs Γ hs (fun a h => (premises a h).2)

/-- A combination of the base interpretation and the observation is
closed under all the actual higher-order substitutions of the page. -/
theorem strengthen {c : K.Site → InferenceCode} (codes : ∀ s, CodeOf N K s (c s))
    (base : K.Closed B D) (localFacts : ∀ Γ hs, ∀ t ∈ hs, P ⟨Γ,hs,t⟩)
    (kept : ∀ s, Keeps (Witness N X M D) P (c s)) :
    K.Closed B (fun q => D q ∧ P (codeSequent X M N q)) where
  hypothesis mem := ⟨base.hypothesis mem,localFacts _ _ _ (List.mem_map_of_mem mem)⟩
  rule s Ω σ θ hs premises side := by
    refine ⟨base.rule s σ θ hs (fun a h => (premises a h).1) (fun _ m => (checks_nothing m).elim),?_⟩
    obtain ⟨Y,L,same⟩ := codes s
    obtain ⟨sorts,values,known,reps⟩ := exists_codes N X M Y L σ θ
    have made := kept s sorts values (Ω.map (codeTy N.formers X.number)) (hs.map (codeJudgment N X M))
    rw [← same] at made
    refine cast (congrArg (fun t => P ⟨_,_,t⟩) (code_answer known reps _).symm) (made fun p mem => ?_)
    obtain ⟨a,there,rfl⟩ := List.mem_map.mp mem
    have shape := codeSequent_premise known reps a hs
    exact ⟨⟨_,shape,(premises a there).1⟩,shape ▸ (premises a there).2⟩


section Selection
variable {d : Declarations H} {U : Type} {L : Frame (objects d U)}
    (F : FormerPlaces H) (Y : Places U) (Z : Places L.Names)
    {R : Query (table (table (declared d.judgments) (claims H)) (nothing H)) L → Prop}
    {ps : List Nat} {cs : List InferenceCode}

set_option smartUnfolding false in
/-- A semantic model of the full text suffices. The new property need
only be checked on the actual selection. -/
theorem selected (read : (readings d).isOk = true) (inside : ∀ i ∈ ps, i < d.rules.length)
    (codes : (found d).map (clauseOf F) = cs) (base : (pageOf d).proving.Closed L R)
    (localFacts : ∀ Γ hs, ∀ t ∈ hs, P ⟨Γ,hs,t⟩)
    (kept : ∀ c ∈ part cs ps, Keeps
      (Witness (provedNumbers F d.constructors d.judgments) Y Z R) P c) :
    (pageOf (withRules d (part d.rules ps))).proving.Closed L
      (fun q => R q ∧ P (codeSequent Y Z (provedNumbers F d.constructors d.judgments) q)) := by
  let small := withRules d (part d.rules ps)
  have subset (s : Site small) :
      codeProved (d := small) (js := small.judgments) (is := small.rules) F s.reading ∈ part cs ps := by
    rw [← codes_part read inside F codes]
    exact List.mem_map_of_mem ((reading_mem (readings_found (accepted_part read inside)) _).mpr ⟨s,rfl⟩)
  refine strengthen (K := (pageOf small).proving) (codeOfSite F) ?_ localFacts
    (fun s => kept _ (subset s))
  obtain ⟨assume,all⟩ := (closed_iff_kept (X := Y) (M := Z) (codeOfSite (d := d) F)).mp base
  refine (closed_iff_kept (X := Y) (M := Z) (codeOfSite (d := small) F)).mpr ⟨assume,?_⟩
  intro s
  have big := mem_of_part (subset s)
  rw [← codes] at big
  obtain ⟨r,there,same⟩ := List.mem_map.mp big
  obtain ⟨b,rfl⟩ := (reading_mem (readings_found read) _).mp there
  rw [← same]
  exact @all b

end Selection

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.RelativeInduction
