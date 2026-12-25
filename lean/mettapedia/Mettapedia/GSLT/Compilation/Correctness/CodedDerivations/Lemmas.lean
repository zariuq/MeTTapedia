module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Texts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LibraryDefinitions
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ToldSequents

/-!
# Lemmas in numbers

A text of lemmas says further inferences in the vocabulary of a text. Let each of them have a derivation in numbers from
its premises, by the inferences of the text. Then whatever is closed under the inferences of the text, and admits cuts,
is closed under the lemmas (`lemmas_closed`). So a lemma can be used at all sorts and terms and below all hypotheses, in
every frame and beside any further inferences that can be used everywhere (`lemma_holds`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open ParametricDecode (Declarations)
open FamilyFormation
open JudgmentsWithProofs

variable {K : Sorts} {k : Declarations K} (F : FormerPlaces K) {ks : List (Reading k)}

/-- **The inferences of a text in numbers**, as a table without definitions. -/
def textTable (ks : List (Reading k)) : DefinitionCode :=
  tableOf (provedNumbers F k.constructors k.judgments) (ks.map (codeProved F)) []

/-- The table has inferences of the page of the text. -/
theorem coded_text (read : readings k = .ok ks) :
    Coded (provedNumbers F k.constructors k.judgments) (pageOf k).proving (fun _ => False) (textTable F ks) where
  formers := rfl
  operations i o there := by
    obtain ⟨s, place, same⟩ := Option.map_eq_some_iff.mp (List.getElem?_map.symm.trans there)
    exact ⟨s, (provedNumbers F k.constructors k.judgments).operations.once i s place, same⟩
  inferences i c there := by
    have there : (ks.map (codeProved F))[i]? = some c := (congrArg (·[i]?) (List.append_nil _)).symm.trans there
    obtain ⟨s, Y, L, same, none⟩ := inPage_text F read c (List.mem_of_getElem? there)
    exact ⟨s, Y, L, same, none, (Nat.not_le_of_lt (List.getElem?_eq_some_iff.mp there).1)⟩

variable {F} (read : readings k = .ok ks) {is : List (Scheme K ParametricDecode.Rule)}
  {ls : List (Reading (withRules k is))} (lemmas : readings (withRules k is) = .ok ls)
  (derived : ∀ r ∈ ls, ∃ p, derivesClause (textTable F ks) (codeProved F r) p = true)

include read in
set_option smartUnfolding false in
/-- An inference with a derivation in numbers is derivable on the page of the text. -/
theorem lemma_derivable (r : Reading (withRules k is)) (distinct : r.names.Nodup)
    (p : Derivation) (derived : derivesClause (textTable F ks) (codeProved F r) p = true) :
    (pageOf k).proving.DerivesInference (fun _ => False) (unknowns r) ((single r).proving.asks ())
      ((single r).proving.conclusion ()) := by
  have passes : derivesClause (textTable F ks) (codeInference (provedNumbers F k.constructors k.judgments)
      (Places.parameters r.names distinct).toListed (Places.fin r.scope.context.length).toListed
        ((single r).proving.asks ()) ((single r).proving.conclusion ())) p = true := derived
  exact derivesClause_sound (N := provedNumbers F k.constructors k.judgments) (A := unknowns r)
    (coded_text F read) (.parameters r.names distinct) (Places.fin r.scope.context.length) _ _ p passes

omit read lemmas derived in
/-- A list of derivations proves the lemmas of a text, if each proves the lemma at its place. -/
theorem lemmas_derived {T : DefinitionCode} {cs : List InferenceCode} {ps : List Derivation}
    (table_eq : textTable F ks = T) (clauses_eq : ls.map (codeProved F) = cs) (passed : allDerived T cs ps = true) :
    ∀ r ∈ ls, ∃ p, derivesClause (textTable F ks) (codeProved F r) p = true := by
  intro r mem
  obtain ⟨p, passes⟩ := derived_of_allDerived passed _ (clauses_eq ▸ List.mem_map_of_mem mem)
  exact ⟨p, (congrArg (fun T => derivesClause T (codeProved F r) p) table_eq).trans passes⟩

variable {V : Type} {B : Frame (ParametricSource.objects k V)}
include read lemmas derived

set_option smartUnfolding false in
/-- **What is closed under the inferences of a text is closed under its lemmas.** -/
theorem lemmas_closed {D : Query (table (declared k.judgments) (claims K)) B → Prop} (closed : (pageOf k).Closed B D)
    (cut : Cut D) : (pageOf (withRules k is)).Closed B D := by
  refine (pageOf (withRules k is)).closed_recorded.mp (Page.closed_of_derivable cut closed.hypothesis
    (P := (pageOf k).proving) (defs := fun _ => False) (fun _ => rfl) ((pageOf k).closed_recorded.mpr closed)
    (fun _ => False.elim) fun s => ?_)
  have mem := (reading_mem lemmas s.reading).mpr ⟨s, rfl⟩
  obtain ⟨p, passes⟩ := derived s.reading mem
  exact lemma_derivable read s.reading (names_distinct lemmas mem) p passes

set_option smartUnfolding false in
/-- **A lemma holds in everything that the text derives**, with equality and with any further inferences that can be
used at all terms and below all hypotheses. The lines of a library are such (`lines_stable`). -/
theorem lemma_holds [DecidableEq V] (fit : fits k = true) (fit' : fits (withRules k is) = true)
    (C : GuardedPremises.Interpretation B) {I : Instances (table (declared k.judgments) (claims K)) B}
    (stable : I.Stable) {r} (mem : r ∈ ls) :
    r.Holds B C fun q => DerivesWith (reconstructed k) B C (EqualityLaw ⊔ I) q := by
  let I' : Instances (table (declared k.judgments) (claims K)) B :=
    (equality (B := B)).instances (declared k.judgments) ⊔ I
  have same : (fun q => DerivesWith (reconstructed k) B C (EqualityLaw ⊔ I) q) =
      fun q => DerivesWith (pageOf k).logic B C I' q := funext fun q =>
    (congrArg (fun E => DerivesWith (reconstructed k) B C (E ⊔ I) q) equality_instances).trans
      (propext (derivesWith_split (inferences k) C I' (ofClaims_of_fits fit) q).symm)
  have closed := ((pageOf k).closed_logic B C _).mp (derivesWith_closed (pageOf k).logic B C I').1
  have page : (pageOf k).DerivesBy I' = _ := funext fun q => propext ((pageOf k).derivesBy_iff (I := I') C q)
  have made := lemmas_closed read lemmas derived closed
    (page ▸ (pageOf k).derivesBy_cut ((Laws.Stable.instances equality_stable).sup stable))
  have own := (closedOf_split (inferences (withRules k is)) C (ofClaims_of_fits fit') _).mp
    (((pageOf (withRules k is)).closed_logic B C _).mpr made)
  exact same ▸ ((closed_iff_readings lemmas B C _).mp own).2 r mem

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
