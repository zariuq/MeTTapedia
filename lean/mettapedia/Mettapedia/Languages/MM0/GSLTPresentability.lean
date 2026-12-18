module

public import Mettapedia.GSLT.Core.ConservativeTranslation
public import Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps
public import Mettapedia.Languages.MM0.GSLTCompilation
public import Mettapedia.Languages.MM0.GSLTQuotient

/-!
# MM0 presentations of deductive GSLTs

Fix a public MM0 context. Instantiated source rules can be implemented
by open derivations. Reflection has a different test: each closed set
of source judgments must extend to a model of the MM0 rules, including
dummy elimination. The extension interprets auxiliary target judgments
without requiring them to be in the image.

Hypotheses in MM0 are available under temporary variables. Accordingly,
the model must validate each source hypothesis in every context where
the proof can use it. Reflection is needed only at the public context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.GSLTPresentability

open Mettapedia.GSLT (InferenceTheory)
open Mettapedia.OSLF.Binding (Signature MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps (DerivFrom DerivableTheoryMap)
open Kernel GSLTPresentation GSLTQuotient GSLTCompilation

section Presentations

variable {S₀ S₁ : Signature} {H K : Type} {ar : H → List (MetaArity S₀)}
  {ar' : K → List (MetaArity S₁)}
  (G : Presentation ar) (B : Frame S₀)

/-- All rule instances at a fixed frame. A judgment still contains its
object context. Premise order and multiplicity survive instantiation. -/
abbrev instances : InferenceTheory where
  Judgment := Judgment ar B
  rule x ps := ∃ (i : G.Site) (σ : Assignment (G.rule i).frame.arity B.arity),
    (G.rule i).conclusion.instantiate σ = x ∧
    (G.rule i).premises.map (fun p => p.instantiate σ) = ps

theorem instances_iff (j : Judgment ar B) : (instances G B).Holds j ↔ G.Holds j := by
  constructor
  · intro d
    refine InferenceTheory.Closed.contains (S := instances G B)
      (M := fun x => G.Holds x) ?_ (fun _ h => h.elim) d
    rintro _ _ ⟨i,σ,rfl,rfl⟩ ih
    exact .rule i σ fun p hp => ih _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro d
    induction d with
    | rule i σ _ ih =>
      refine .infer (ps := (G.rule i).premises.map (fun p => p.instantiate σ)) ⟨i,σ,rfl,rfl⟩ ?_
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact ih p hp

theorem open_iff {Γ : Judgment ar B → Prop} (j : Judgment ar B) :
    (instances G B).Derives Γ j ↔ Nonempty (DerivFrom G B (fun p => PLift (Γ p)) j) := by
  constructor
  · intro d
    refine InferenceTheory.Closed.contains (S := instances G B)
      (M := fun x => Nonempty (DerivFrom G B (fun p => PLift (Γ p)) x))
      ?_ (fun _ h => ⟨.prem ⟨h⟩⟩) d
    rintro _ _ ⟨i,σ,rfl,rfl⟩ ih
    exact ⟨.rule i σ fun p => Classical.choice
      (ih _ (List.mem_map.mpr ⟨_,List.get_mem _ p,rfl⟩))⟩
  · rintro ⟨d⟩
    induction d with
    | prem h => exact .hyp h.down
    | rule i σ _ ih =>
      refine .infer (ps := (G.rule i).premises.map (fun p => p.instantiate σ)) ⟨i,σ,rfl,rfl⟩ ?_
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hp
      exact ih k

/-- Derivable maps instantiate to ordinary translations by derived rules. -/
def translate {G : Presentation ar} {L : Presentation ar'}
    (f : DerivableTheoryMap G L) (B : Frame S₀) :
    InferenceTheory.Translation (instances G B) (instances L (f.frame B)) :=
  InferenceTheory.Translation.ofRules f.judgment (by
    rintro _ _ ⟨i,σ,rfl,rfl⟩
    apply (open_iff L _ _).mpr
    exact ⟨(f.mapDerivFrom (DerivFrom.singleRule (H := G) i σ)).mapPrem
      (fun ⟨j,⟨he⟩,⟨p,⟨hp⟩⟩⟩ => ⟨List.mem_map.mpr
        ⟨j,List.mem_map.mpr ⟨_,List.get_mem _ p,hp⟩,he⟩⟩)⟩)

end Presentations

variable {S R : InferenceTheory.{0}} {T : Theory} {c : Context}

/-- The public vocabulary and a derivation of each source inference
from its translated premises. The fixed context is explicit. -/
structure Encoding (S : InferenceTheory.{0}) (T : Theory) (c : Context) where
  statement : S.Judgment → Preterm
  faithful : Function.Injective statement
  typed : ∀ x, Preterm.IsStatement T.sortSignature T.termSignature c (statement x)
  realize : InferenceTheory.Translation S (named T)
  conclusion : ∀ x, realize.map x = (c, statement x)

namespace Encoding

variable (E : Encoding S T c)

def assumptions (Γ : S.Judgment → Prop) (j : Context × Preterm) : Prop :=
  ∃ x, Γ x ∧ E.statement x = j.2

theorem preserve {Γ : S.Judgment → Prop} {x} (d : S.Derives Γ x) :
    (named T).Derives (E.assumptions Γ) (c,E.statement x) := by
  rw [← E.conclusion]
  refine E.realize.derives ?_ d
  intro y h
  rw [E.conclusion]
  exact .hyp ⟨y,h,rfl⟩

/-- A model extension interprets the entire target language, including
the intermediate judgments of a derived rule. -/
def ExtendsModels : Prop :=
  ∀ M, S.Closed M → ∃ N, (named T).Closed N ∧
    (∀ x, M x → ∀ ctx, N (ctx,E.statement x)) ∧ (∀ x, N (c,E.statement x) → M x)

/-- A necessary and sufficient condition, also for infinite sets of
hypotheses. Necessity uses the least target model generated by the image. -/
theorem extendsModels_iff :
    E.ExtendsModels ↔ ∀ Γ x,
      (named T).Derives (E.assumptions Γ) (c,E.statement x) ↔ S.Derives Γ x := by
  refine ⟨fun lift Γ x => ⟨?_, E.preserve⟩, ?_⟩
  · intro d
    obtain ⟨N,closed,base,reflect⟩ := lift _ (S.closed_derives Γ)
    apply reflect x
    refine closed.contains ?_ d
    rintro ⟨ctx,y⟩ ⟨p,hp,eq⟩
    change E.statement p = y at eq
    subst y
    exact base p (.hyp hp) ctx
  · intro reflect M closed
    refine ⟨(named T).Derives (E.assumptions M), (named T).closed_derives _,
      fun x h _ => .hyp ⟨x,h,rfl⟩, ?_⟩
    exact fun x d => closed.contains (fun _ h => h) ((reflect M x).mp d)

theorem literal_iff_derives (lift : E.ExtendsModels) (Γ : List S.Judgment) (x : S.Judgment) :
    Literal T c (Γ.map E.statement) (E.statement x) ↔ S.Derives (· ∈ Γ) x := by
  have equ : hypotheses (Γ.map E.statement) = E.assumptions (· ∈ Γ) := by
    funext j
    exact propext List.mem_map
  unfold Literal
  rw [equ]
  exact E.extendsModels_iff.mp lift _ x

theorem below (x : S.Judgment) : Preterm.VarsBelow c.length (E.statement x) := by
  obtain ⟨_,_,typed,_⟩ := E.typed x
  exact typed.varsBelow

/-- A literal MM0 proof for the independently encoded public statement,
including only legal extra bound variables. -/
def Checkable (Γ : List S.Judgment) (x : S.Judgment) : Prop :=
  ∃ (ds : List Nat) (pf : ProofWitness),
    (∀ s ∈ ds, GSLTCompleteness.DummyAllowedVal T s) ∧
    pf.check T.termSignature T.definitionSignature T.theoremSignature
      (c ++ ds.map Binder.bound) (Γ.map E.statement) (E.statement x) = true

theorem checkable_iff (wf : tableWF T = true) (hc : Context.WellFormed T.sortSignature c)
    (lift : E.ExtendsModels) (Γ : List S.Judgment) (x : S.Judgment) :
    E.Checkable Γ x ↔ S.Derives (· ∈ Γ) x := by
  have below : ∀ a ∈ Γ.map E.statement, Preterm.VarsBelow c.length a := by
    intro a ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact E.below y
  rw [← E.literal_iff_derives lift, literal_iff wf hc below (E.below x)]
  constructor
  · rintro ⟨ds,pf,ok,h⟩
    exact ⟨ds,ok,(derives_iff_checked ..).mpr ⟨pf,h⟩⟩
  · rintro ⟨ds,ok,d⟩
    obtain ⟨pf,h⟩ := (derives_iff_checked ..).mp d
    exact ⟨ds,pf,ok,h⟩

/-- Precomposition with a faithful derived-rule translation. -/
def precompose (f : InferenceTheory.Translation R S) (inj : Function.Injective f.map) :
    Encoding R T c where
  statement := E.statement ∘ f.map
  faithful := E.faithful.comp inj
  typed x := E.typed (f.map x)
  realize := f.comp E.realize
  conclusion x := E.conclusion (f.map x)

theorem precompose_extends (lift : E.ExtendsModels) {f : InferenceTheory.Translation R S}
    (inj : Function.Injective f.map) (conservative : f.Conservative) :
    (E.precompose f inj).ExtendsModels := by
  intro M closed
  obtain ⟨P,hP,h⟩ := f.conservative_iff_extend.mp conservative M closed
  obtain ⟨N,hN,base,reflect⟩ := lift P hP
  exact ⟨N,hN,fun x hx => base _ ((h x).mpr hx), fun x hx => (h x).mp (reflect _ hx)⟩

end Encoding


section Transform

variable {S : Signature} {H : Type} {ar : H → List (MetaArity S)}
  {G : Presentation ar} {B : Frame S}

/-- Relative open derivability, preserving premise occurrences in the
proof object. This is an existence theorem, independent of proof search. -/
theorem open_checkable_iff (E : Encoding (instances G B) T c)
    (wf : tableWF T = true) (hc : Context.WellFormed T.sortSignature c)
    (models : E.ExtendsModels) (Γ : List (Judgment ar B)) (j : Judgment ar B) :
    E.Checkable Γ j ↔ Nonempty (DerivFrom G B (fun p => PLift (p ∈ Γ)) j) :=
  (E.checkable_iff wf hc models Γ j).trans (open_iff G B j)

/-- Compare the least model of the compiled Transform calls with
literal MM0 proof checking at the same encoded public conclusion. -/
theorem transform_iff_checked (E : Encoding (instances G B) T c)
    (wf : tableWF T = true) (hc : Context.WellFormed T.sortSignature c)
    (models : E.ExtendsModels) {Q V : Type} [DecidableEq V] (label : Q → V → Judgment ar B)
    (covers : ∀ j, ∃ q v, label q v = j) (q : Q) (v : V) :
    (G.firings label).calls.leastModel q v ↔ E.Checkable [] (label q v) := by
  rw [G.transform_iff_holds label covers, E.checkable_iff wf hc models,
    ← instances_iff G B]
  simp [InferenceTheory.Holds]

end Transform

end Mettapedia.Languages.MM0.GSLTPresentability
