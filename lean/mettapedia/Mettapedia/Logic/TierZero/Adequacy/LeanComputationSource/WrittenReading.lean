module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SequenceReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeSubstitution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading byte and text literals with their dependent proofs

The second field is checked at the predicate applied to the first field. The first field of a string in the newer representation is itself a byte literal.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace WrittenReading

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Introductions (Predicate)
open UnseenValues (head convert convertAt headSays saysAt)
open Articles (scheme)
open QuotientAgreement (edition tag)
open SequenceReading (sequenceTy listedAt)
open ContainerInstance (beneath substitute)
open Arithmetic (digits numeral)
open AppliedFamily (appAt)
open NumericReading (numeralAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)
def literalAt (k : T B Ω head) (s : T B Ω sequenceTy) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:lit"),τ⟩,rfl⟩)
    (.cons (.op (.inl ⟨.declared ⟨.inl (operation% "Written"),τ⟩,rfl⟩) (.cons k (.cons s .nil))) .nil)

def textsAt (ed : T B Ω edition) (h : T B Ω head) (K f e c : T B Ω expr)
    (P : T B (expr :: Ω) expr) (o : T B Ω expr) : T B Ω scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Texts"),τ⟩,rfl⟩)
    (.cons ed (.cons h (.cons K (.cons f (.cons e (.cons c (.cons P (.cons o .nil))))))))

def encodedAt (b : T B Ω head) (K : T B Ω expr)
    (P : T B (expr :: Ω) expr) (o : T B Ω expr) : T B Ω scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Encoded"),τ⟩,rfl⟩)
    (.cons b (.cons K (.cons P (.cons o .nil))))

def representationAt (t w K : T B Ω expr) (ed : T B Ω edition) : J B Ω :=
  ⟨⟨.inl (judgment% "representation"),τ⟩,.cons t (.cons w (.cons K (.cons ed .nil)))⟩

def revisedAt : T B Ω edition :=
  .op (.inl ⟨.declared ⟨.inl (operation% "FromFeatures"),τ⟩,rfl⟩) .nil

def package (o v q : T B Ω expr) : T B Ω expr := appAt τ (appAt τ o v) q
end

def forms : List Nat := evaluated% (["Sequence","Encoding"].map names.idxOf)
def sites : List Nat := evaluated% (["SequenceRepresentation","EncodingRepresentation"].map names.idxOf)

def text : ProjectionInputs.Rule forms :=
  let E := beneath (selection := ProjectionInputs.rulesAt forms) [("P",[expr])] <|
    scope (names := [])
    [("ed",edition),("k",head),("s",sequenceTy),("h",head),("K",expr),("f",expr),("e",expr),("c",expr),("P",.arrow expr expr),("o",expr)]
    [("P",1),("ed",0),("k",0),("s",0),("h",0),("K",0),("f",0),("e",0),("c",0),("P",0),("o",0)]
  let ed : T (unknowns E) [] edition := .op (.inr (.mk (0 : Fin 10))) .nil
  let k : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 10))) .nil
  let s : T (unknowns E) [] sequenceTy := .op (.inr (.mk (2 : Fin 10))) .nil
  let h : T (unknowns E) [] head := .op (.inr (.mk (3 : Fin 10))) .nil
  let K : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 10))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 10))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 10))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 10))) .nil
  let P {Δ} (x : T (unknowns E) Δ expr) : T (unknowns E) Δ expr := .op (.inr (.mk (8 : Fin 10))) (.cons x .nil)
  let o : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 10))) .nil
  .mk [] E ([premise [] (headSays k (textsAt noSorts ed h K f e c (P (.var .zero)) o))],
    convert (literalAt noSorts k s) (literalAt noSorts k s) K)

def repText : ProjectionInputs.Rule sites :=
  let E := scope (names := [])
    [("ed",edition),("k",head),("s",sequenceTy),("h",head),("K",expr),("f",expr),("e",expr),("c",expr),("P",.arrow expr expr),("o",expr),("l",expr),("q",expr)]
    [("P",1),("P",1),("ed",0),("k",0),("s",0),("h",0),("K",0),("f",0),("e",0),("c",0),("P",0),("o",0),("l",0),("q",0)]
  let ed : T (unknowns E) [] edition := .op (.inr (.mk (0 : Fin 12))) .nil
  let k : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 12))) .nil
  let s : T (unknowns E) [] sequenceTy := .op (.inr (.mk (2 : Fin 12))) .nil
  let h : T (unknowns E) [] head := .op (.inr (.mk (3 : Fin 12))) .nil
  let K : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 12))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 12))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 12))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 12))) .nil
  let P {Δ} (x : T (unknowns E) Δ expr) : T (unknowns E) Δ expr := .op (.inr (.mk (8 : Fin 12))) (.cons x .nil)
  let o : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 12))) .nil
  let l : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 12))) .nil
  let q : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 12))) .nil
  .mk [] E ([premise [] (headSays k (textsAt noSorts ed h K f e c (P (.var .zero)) o)),
    premise [] (listedAt noSorts h f e c s l),
    premise [] (convert q q (P l))],
    representationAt noSorts (literalAt noSorts k s) (package noSorts o l q) K ed)

def encoding : ProjectionInputs.Rule forms :=
  let E := beneath (selection := ProjectionInputs.rulesAt forms) [("P",[expr])] <|
    scope (names := [])
    [("k",head),("s",sequenceTy),("b",head),("K",expr),("P",.arrow expr expr),("o",expr)]
    [("P",1),("k",0),("s",0),("b",0),("K",0),("P",0),("o",0)]
  let k : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 6))) .nil
  let s : T (unknowns E) [] sequenceTy := .op (.inr (.mk (1 : Fin 6))) .nil
  let b : T (unknowns E) [] head := .op (.inr (.mk (2 : Fin 6))) .nil
  let K : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let P {Δ} (x : T (unknowns E) Δ expr) : T (unknowns E) Δ expr := .op (.inr (.mk (4 : Fin 6))) (.cons x .nil)
  let o : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([premise [] (headSays k (encodedAt noSorts b K (P (.var .zero)) o))],
    convert (literalAt noSorts k s) (literalAt noSorts k s) K)

def repEncoding : ProjectionInputs.Rule sites :=
  let E := scope (names := [])
    [("k",head),("s",sequenceTy),("b",head),("K",expr),("P",.arrow expr expr),("o",expr),("q",expr)]
    [("P",1),("P",1),("k",0),("s",0),("b",0),("K",0),("P",0),("o",0),("q",0)]
  let k : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let s : T (unknowns E) [] sequenceTy := .op (.inr (.mk (1 : Fin 7))) .nil
  let b : T (unknowns E) [] head := .op (.inr (.mk (2 : Fin 7))) .nil
  let K : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 7))) .nil
  let P {Δ} (x : T (unknowns E) Δ expr) : T (unknowns E) Δ expr := .op (.inr (.mk (4 : Fin 7))) (.cons x .nil)
  let o : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let q : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (headSays k (encodedAt noSorts b K (P (.var .zero)) o)),
    premise [] (convert q q (P (literalAt noSorts b s)))],
    representationAt noSorts (literalAt noSorts k s) (package noSorts o (literalAt noSorts b s) q) K (revisedAt noSorts))

theorem read_forms :
    readings (withRules logicText (part logicText.rules forms)) = .ok [text,encoding] := by
  kernel_reflexivity

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [repText,repEncoding] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem text_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given text σ B Ω) :
    let ed : T B Ω edition := kernel! θ (0 : Fin 10)
    let k : T B Ω head := kernel! θ (1 : Fin 10)
    let s : T B Ω sequenceTy := kernel! θ (2 : Fin 10)
    let h : T B Ω head := kernel! θ (3 : Fin 10)
    let K : T B Ω expr := kernel! θ (4 : Fin 10)
    let f : T B Ω expr := kernel! θ (5 : Fin 10)
    let e : T B Ω expr := kernel! θ (6 : Fin 10)
    let c : T B Ω expr := kernel! θ (7 : Fin 10)
    let P : T B (expr :: Ω) expr := kernel! θ (8 : Fin 10)
    let o : T B Ω expr := kernel! θ (9 : Fin 10)
    Goes C D hs text σ θ ↔
      (D ⟨Ω,hs,headSays k (textsAt noSorts ed h K f e c P o)⟩ →
       D ⟨Ω,hs,convert (literalAt noSorts k s) (literalAt noSorts k s) K⟩) := by
  intro ed k s h K f e c P o
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,saysAt (image σ) (written k)
      (textsAt (image σ) (written ed) (written h) (written K) (written f) (written e) (written c) (writtenAtVar P) (written o))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenAtVar_eq])
  · exact .trans (b := convertAt (image σ) (literalAt (image σ) (written k) (written s)) (literalAt (image σ) (written k) (written s)) (written K))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem repText_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given repText σ B Ω) :
    let ed : T B Ω edition := kernel! θ (0 : Fin 12)
    let k : T B Ω head := kernel! θ (1 : Fin 12)
    let s : T B Ω sequenceTy := kernel! θ (2 : Fin 12)
    let h : T B Ω head := kernel! θ (3 : Fin 12)
    let K : T B Ω expr := kernel! θ (4 : Fin 12)
    let f : T B Ω expr := kernel! θ (5 : Fin 12)
    let e : T B Ω expr := kernel! θ (6 : Fin 12)
    let c : T B Ω expr := kernel! θ (7 : Fin 12)
    let P : T B (expr :: Ω) expr := kernel! θ (8 : Fin 12)
    let o : T B Ω expr := kernel! θ (9 : Fin 12)
    let l : T B Ω expr := kernel! θ (10 : Fin 12)
    let q : T B Ω expr := kernel! θ (11 : Fin 12)
    Goes C D hs repText σ θ ↔
      (D ⟨Ω,hs,headSays k (textsAt noSorts ed h K f e c P o)⟩ ∧
       D ⟨Ω,hs,listedAt noSorts h f e c s l⟩ ∧
       D ⟨Ω,hs,convert q q (substitute P l)⟩ →
       D ⟨Ω,hs,representationAt noSorts (literalAt noSorts k s)
          (package noSorts o l q) K ed⟩) := by
  intro ed k s h K f e c P o l q
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,saysAt (image σ) (written k)
      (textsAt (image σ) (written ed) (written h) (written K) (written f) (written e) (written c) (writtenAtVar P) (written o))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenAtVar_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,listedAt (image σ) (written h) (written f) (written e) (written c) (written s) (written l)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written q) (written q)
      (writtenAt (written l) P)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenAt_eq])
  · exact .trans (b := representationAt (image σ) (literalAt (image σ) (written k) (written s))
          (package (image σ) (written o) (written l) (written q)) (written K) (written ed))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem encoding_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given encoding σ B Ω) :
    let k : T B Ω head := kernel! θ (0 : Fin 6)
    let s : T B Ω sequenceTy := kernel! θ (1 : Fin 6)
    let b : T B Ω head := kernel! θ (2 : Fin 6)
    let K : T B Ω expr := kernel! θ (3 : Fin 6)
    let P : T B (expr :: Ω) expr := kernel! θ (4 : Fin 6)
    let o : T B Ω expr := kernel! θ (5 : Fin 6)
    Goes C D hs encoding σ θ ↔
      (D ⟨Ω,hs,headSays k (encodedAt noSorts b K P o)⟩ →
       D ⟨Ω,hs,convert (literalAt noSorts k s) (literalAt noSorts k s) K⟩) := by
  intro k s b K P o
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,saysAt (image σ) (written k)
      (encodedAt (image σ) (written b) (written K) (writtenAtVar P) (written o))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenAtVar_eq])
  · exact .trans (b := convertAt (image σ) (literalAt (image σ) (written k) (written s)) (literalAt (image σ) (written k) (written s)) (written K))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem repEncoding_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given repEncoding σ B Ω) :
    let k : T B Ω head := kernel! θ (0 : Fin 7)
    let s : T B Ω sequenceTy := kernel! θ (1 : Fin 7)
    let b : T B Ω head := kernel! θ (2 : Fin 7)
    let K : T B Ω expr := kernel! θ (3 : Fin 7)
    let P : T B (expr :: Ω) expr := kernel! θ (4 : Fin 7)
    let o : T B Ω expr := kernel! θ (5 : Fin 7)
    let q : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes C D hs repEncoding σ θ ↔
      (D ⟨Ω,hs,headSays k (encodedAt noSorts b K P o)⟩ ∧
       D ⟨Ω,hs,convert q q (substitute P (literalAt noSorts b s))⟩ →
       D ⟨Ω,hs,representationAt noSorts (literalAt noSorts k s)
          (package noSorts o (literalAt noSorts b s) q) K (revisedAt noSorts)⟩) := by
  intro k s b K P o q
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,saysAt (image σ) (written k)
      (encodedAt (image σ) (written b) (written K) (writtenAtVar P) (written o))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenAtVar_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written q) (written q)
      (writtenAt (literalAt (image σ) (written b) (written s)) P)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenAt_eq])
  · exact .trans (b := representationAt (image σ) (literalAt (image σ) (written k) (written s))
          (package (image σ) (written o) (literalAt (image σ) (written b) (written s)) (written q)) (written K) (revisedAt (image σ)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω} {k b h : T B Ω head}
    {s : T B Ω sequenceTy} {K f e c o : T B Ω expr} {ed : T B Ω edition} {P : T B (expr :: Ω) expr}

theorem typed (s : T B Ω sequenceTy)
    (seen : From A ⟨Ω,hs,headSays k (textsAt noSorts ed h K f e c P o)⟩) :
    From A ⟨Ω,hs,convert (literalAt noSorts k s) (literalAt noSorts k s) K⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read_forms (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I text List.mem_cons_self
  exact (text_use hs noSorts
    (Fin.cons (kernel! ed) (Fin.cons (kernel! k)
          (Fin.cons (kernel! s) (Fin.cons (kernel! h)
            (Fin.cons (kernel! K) (Fin.cons (kernel! f)
            (four (kernel! e) (kernel! c) (kernel! P) (kernel! o))))))))).mp (hold _ _ _ hs) seen

theorem wrapped (s : T B Ω sequenceTy)
    (seen : From A ⟨Ω,hs,headSays k (encodedAt noSorts b K P o)⟩) :
    From A ⟨Ω,hs,convert (literalAt noSorts k s) (literalAt noSorts k s) K⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read_forms (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I encoding (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (encoding_use hs noSorts
    (Fin.cons (kernel! k) (Fin.cons (kernel! s)
          (four (kernel! b) (kernel! K) (kernel! P) (kernel! o))))).mp (hold _ _ _ hs) seen

/-- The proof field has the predicate of this list or this byte
literal as its type. In particular it cannot be reused at another
payload on the strength of the outer type alone. -/
inductive Represents (D : Predicate B) : Predicate B
  | sequence {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (ed : T B Ω edition) (k : T B Ω head) (s : T B Ω sequenceTy) (h : T B Ω head)
      (K f e c : T B Ω expr) (P : T B (expr :: Ω) expr) (o l q : T B Ω expr) :
      D ⟨Ω,hs,headSays k (textsAt noSorts ed h K f e c P o)⟩ →
      D ⟨Ω,hs,listedAt noSorts h f e c s l⟩ →
      D ⟨Ω,hs,convert q q (substitute P l)⟩ →
      Represents D ⟨Ω,hs,representationAt noSorts (literalAt noSorts k s) (package noSorts o l q) K ed⟩
  | encoding {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (k : T B Ω head) (s : T B Ω sequenceTy) (b : T B Ω head) (K : T B Ω expr)
      (P : T B (expr :: Ω) expr) (o q : T B Ω expr) :
      D ⟨Ω,hs,headSays k (encodedAt noSorts b K P o)⟩ →
      D ⟨Ω,hs,convert q q (substitute P (literalAt noSorts b s))⟩ →
      Represents D ⟨Ω,hs,representationAt noSorts (literalAt noSorts k s)
        (package noSorts o (literalAt noSorts b s) q) K (revisedAt noSorts)⟩

theorem exact_steps : Introductions.ReadingOf (B := B) (judgment% "representation") sites Represents where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ s
    cases s with
    | sequence ed k s h K f e c P o l q a b d =>
      exact .sequence ed k s h K f e c P o l q (lift _ a) (lift _ b) (lift _ d)
    | encoding k s b K P o q a d => exact .encoding k s b K P o q (lift _ a) (lift _ d)
  exactRead := by
    intro I D
    rw [Introductions.selected read (by kernel_reflexivity) I D]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨first,second⟩ _ step
      cases step with
      | @sequence Ω hs ed k s h K f e c P o l q seen values checked =>
        exact (repText_use hs noSorts
          (Fin.cons (kernel! ed) (Fin.cons (kernel! k)
          (Fin.cons (kernel! s) (Fin.cons (kernel! h)
            (Fin.cons (kernel! K) (Fin.cons (kernel! f)
            (Fin.cons (kernel! e) (Fin.cons (kernel! c)
            (four (kernel! P) (kernel! o) (kernel! l) (kernel! q))))))))))).mp
          (first _ _ _ hs) ⟨seen,values,checked⟩
      | @encoding Ω hs k s b K P o q seen checked =>
        exact (repEncoding_use hs noSorts
          (Fin.cons (kernel! k) (Fin.cons (kernel! s)
          (Fin.cons (kernel! b) (four (kernel! K) (kernel! P) (kernel! o) (kernel! q)))))).mp
          (second _ _ _ hs) ⟨seen,checked⟩
    · intro use
      exact ⟨fun _ σ θ hs => (repText_use hs σ θ).mpr
          (fun p => use (.sequence _ _ _ _ _ _ _ _ _ _ _ _ p.1 p.2.1 p.2.2)),
        fun _ σ θ hs => (repEncoding_use hs σ θ).mpr
          (fun p => use (.encoding _ _ _ _ _ _ _ p.1 p.2))⟩

end

end WrittenReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
