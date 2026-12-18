module

public import Mettapedia.GSLT.Compilation.Correctness.IndCompilation
public import Mettapedia.CategoryTheory.CoconeInDiagram
public import Mettapedia.OSLF.Syntax.DerivedSignatureExtensionality
public import Mettapedia.GSLT.Compilation.Correctness.TheoryMaps

/-!
# Typed stage maps for filtered compilation

A map of binding signatures may identify sorts, replace operations by templates
and reinterpret the arguments of judgment heads. To use it between theories
of rules, give a derivation of each image rule under its own premises.
For the weaker observation of closed answers alone, admissibility suffices.

The examples include an identification of constants and a derived operation
realized by two target inferences. Neither requires a bijection of signatures,
a map preserving each individual firing, or a common indexing order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompilation

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Signature MetaArity Term)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment signature generator instantiate)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Hosting.Premises (ContextualInference)
open TheoryMaps (TheoryMap JudgmentMap Admissible)

variable {S T : Signature} {Head Head' : Type} {arity : Head → List (MetaArity S)}
  {arity' : Head' → List (MetaArity T)} {G : Presentation arity} {H : Presentation arity'}

theorem DerivedRule.admissible {r : ContextualInference arity} (h : DerivedRule G r) :
    Admissible G r := by
  intro B σ proof
  apply ((Stage.ofPresentation G B).source_iff (r.conclusion.instantiate σ, ())).mp
  exact h B σ (fun _ => False) fun p m =>
    ((Stage.ofPresentation G B).source_iff (p.instantiate σ, ())).mpr (proof p m)

/-- The hypothesis on rules implies ordinary admissibility. -/
def asTheoryMap (φ : JudgmentMap arity arity')
    (rules : ∀ i, DerivedRule H (φ.inference (G.rule i))) : TheoryMap G H :=
  ⟨φ, fun i => (rules i).admissible⟩

/-- An ordinary theory map acts on the closed answers of the compiled systems. -/
def onFacts (φ : TheoryMap G H) (B : Frame S) :
    (Stage.ofPresentation G B).program.facts ⟶
      (Stage.ofPresentation H (φ.frame B)).program.facts :=
  InferenceTheory.ofFacts (fun x => (φ.judgment x.1, ())) fun x h =>
    ((Stage.ofPresentation H (φ.frame B)).program_iff _).mpr
      (φ.holds (((Stage.ofPresentation G B).program_iff x).mp h))

/-- Mapping an instance through the typed templates also maps its citations.
The same assignment is used for all of them. -/
def onRules (φ : JudgmentMap arity arity') (B : Frame S)
    (rules : ∀ i, DerivedRule H (φ.inference (G.rule i))) :
    Stage.ofPresentation G B ⟶ Stage.ofPresentation H (φ.frame B) :=
  byInstances φ.judgment (by
    intro i σ Γ proof
    rw [φ.judgment_instantiate]
    refine rules i (φ.frame B) (φ.assignment σ) Γ ?_
    intro p m
    obtain ⟨q, member, rfl⟩ := List.mem_map.mp m
    have h := proof q member
    rw [φ.judgment_instantiate] at h
    exact h)

/-- When every image rule occurs at a target site, its open proof
uses the primitive rule at that site. -/
def onSites (φ : JudgmentMap arity arity') (B : Frame S)
    (sites : Presentation.Hom (φ.presentation G) H) :
    Stage.ofPresentation G B ⟶ Stage.ofPresentation H (φ.frame B) :=
  onRules φ B (fun i => (show H.rule (sites.map i) = φ.inference (G.rule i)
    from sites.rule_map i) ▸ primitive H (sites.map i))

/-- Closed and relative transport compute the same image of every address. -/
theorem onFacts_onRules (φ : JudgmentMap arity arity') (B : Frame S)
    (rules : ∀ i, DerivedRule H (φ.inference (G.rule i)))
    (j : Judgment arity B) :
    (onFacts (asTheoryMap φ rules) B).map (j, ()) =
      (compile.map (onRules φ B rules)).map (j, ()) := rfl

theorem presentation_iff {B : Frame S} (j : Judgment arity B) :
    Runs (Stage.ofPresentation G B) (j, ()) ↔ G.Holds j :=
  G.transform_iff_holds _ (Stage.ofPresentation G B).covers j ()

open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.Binding.DerivedSigMor (probe probeArgs ext_probes probeArgs_injective)

/-- Test each declared operator and judgment at fresh contextual
generators of precisely its own binding arities. -/
structure Samples (φ ψ : JudgmentMap arity arity') : Prop where
  sorts : φ.morphism.sortMap = ψ.morphism.sortMap
  operators : ∀ a (o : S.Op a),
    HEq (probe (φ.morphism.template o)) (probe (ψ.morphism.template o))
  heads : φ.head = ψ.head
  ports : ∀ h, HEq (probeArgs (φ.arguments h)) (probeArgs (ψ.arguments h))

theorem samples_iff (φ ψ : JudgmentMap arity arity') : Samples φ ψ ↔ φ = ψ := by
  constructor
  · intro test
    obtain ⟨fm,fh,fp⟩ := φ
    obtain ⟨gm,gh,gp⟩ := ψ
    obtain ⟨sorts,operators,heads,ports⟩ := test
    have mapped : fm = gm := ext_probes sorts operators
    subst gm
    change fh = gh at heads
    subst gh
    have arguments : fp = gp := funext fun h => probeArgs_injective (eq_of_heq (ports h))
    cases arguments
    rfl
  · rintro rfl
    exact ⟨rfl,fun _ _ => HEq.rfl,rfl,fun _ => HEq.rfl⟩

/-- Two local maps can be justified by different derivations. The
binding signature and the filled port templates determine their
action, including after composition. -/
inductive Compared : {A B C : Stage} → (A ⟶ B) → (A ⟶ C) → Prop where
  | derived {S T : Signature} {Head Head' : Type} {arity : Head → List (MetaArity S)}
      {arity' : Head' → List (MetaArity T)} {G : Presentation arity} {H : Presentation arity'}
      (φ ψ : JudgmentMap arity arity') (B : Frame S)
      (left : ∀ i, DerivedRule H (φ.inference (G.rule i)))
      (right : ∀ i, DerivedRule H (ψ.inference (G.rule i)))
      (samples : Samples φ ψ) : Compared (onRules φ B left) (onRules ψ B right)
  | comp {A B C : Stage} {f g : A ⟶ B} {u v : B ⟶ C} :
      Compared f g → Compared u v → Compared (f ≫ u) (g ≫ v)

theorem Compared.action {A B C : Stage} {f : A ⟶ B} {g : A ⟶ C}
    (checked : Compared f g) : HEq f g := by
  induction checked with
  | derived φ ψ B left right samples =>
    obtain rfl := (samples_iff φ ψ).mp samples
    rfl
  | comp _ _ first second => rw [eq_of_heq first,eq_of_heq second]

/-- Pointwise tests suffice for equality in the full Ind category.
Different source stages may use different receiving stages, and a
later transition can identify previously different actions. -/
theorem equal_by_samples {X Y : IndDiagram Stage} {f g : X.value ⟶ Y.value}
    (checked : ∀ i, ∃ (j k : Y.I) (a : X.F.obj i ⟶ Y.F.obj j) (b : X.F.obj i ⟶ Y.F.obj k),
      Represents f i j a ∧ Represents g i k b ∧
        ∃ (l : Y.I) (u : j ⟶ l) (v : k ⟶ l), Compared (a ≫ Y.F.map u) (b ≫ Y.F.map v)) :
    f = g := by
  apply IndDiagram.hom_ext
  intro i
  obtain ⟨j,k,a,b,left,right,l,u,v,passed⟩ := checked i
  have arrived := left.post u
  rw [eq_of_heq passed.action] at arrived
  exact Eq.trans (Eq.symm arrived) (right.post v)


namespace Collapse

open TheoryMaps.Controls.Collapse

def identify : Stage.ofPresentation TheoryMaps.Controls.Collapse.source closed ⟶
    Stage.ofPresentation image (collapse.frame closed) :=
  onSites collapse closed (Presentation.Hom.id _)

/-- A compiled source refusal may become a theorem when the map identifies
a term with an already proven one. -/
theorem nonreflection :
    ¬ Runs (Stage.ofPresentation TheoryMaps.Controls.Collapse.source closed) (okJ dT, ()) ∧
      Runs (Stage.ofPresentation image (collapse.frame closed))
        ((compile.map identify).map (okJ dT, ())) := by
  constructor
  · intro h
    exact ok_d_underived ((presentation_iff _).mp h)
  · exact (presentation_iff _).mpr not_reflected.2

end Collapse

namespace Doubling

open TheoryMaps.Controls.Doubling

theorem under_step {B : Frame tgt} {t : Term (signature tgt B.arity) [] ()}
    {Γ : Judgment judgeArity B × Unit → Prop} (h : Under target Γ (natQ t)) :
    Under target Γ (natQ (stepQ t)) := by
  have concluded := primitive target TargetSite.step B (fun _ => t) Γ (by
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    change Under target Γ (natQ (instantiate (fun _ => t : Assignment singleQ.arity B.arity)
      (generator singleQ.arity ())))
    rw [target_generator]
    exact h)
  change Under target Γ (natQ (stepQ (instantiate
    (fun _ => t : Assignment singleQ.arity B.arity) (generator singleQ.arity ())))) at concluded
  rw [target_generator] at concluded
  exact concluded

theorem twice_is_derived : DerivedRule target twoSteps :=
  fun _ _ _ children => under_step (under_step (children _ (List.mem_singleton_self _)))

theorem realized : ∀ i, DerivedRule target (doubleJ.inference
    (TheoryMaps.Controls.Doubling.source.rule i))
  | .zero => fun B _ Γ _ => primitive target TargetSite.nil B (fun n => Empty.elim n) Γ
      (fun _ m => nomatch m)
  | .twice => image_twice ▸ twice_is_derived

/-- A composable stage translation even though there is no map of sites. -/
def expand : Stage.ofPresentation TheoryMaps.Controls.Doubling.source closed ⟶
    Stage.ofPresentation target (doubleJ.frame closed) :=
  onRules doubleJ closed realized

theorem derived_but_not_primitive :
    Nonempty (Stage.ofPresentation TheoryMaps.Controls.Doubling.source closed ⟶
      Stage.ofPresentation target (doubleJ.frame closed)) ∧
    ¬ Nonempty (Presentation.Hom (doubleJ.presentation TheoryMaps.Controls.Doubling.source) target) :=
  ⟨⟨expand⟩, fun ⟨h⟩ => no_hom h⟩

open Mettapedia.OSLF.Binding (Args)

abbrev fields : List (MetaArity tgt) := [([], ())]
abbrev rigid : Frame tgt := ⟨Fin fields.length,fields.get⟩
def slot : Term (signature tgt rigid.arity) [] () :=
  generator rigid.arity ⟨0,Nat.zero_lt_succ 0⟩

def nilResult : Term (signature tgt ([].get)) [] () := .op (.inl TargetOp.nil) .nil

def pass : Args (signature tgt rigid.arity) [([],())] [] :=
  .cons (bs := []) slot .nil

/-- All the data a comparison sees on this source. The sort and head
actions are forced because each of their domains is a singleton. -/
structure Doubles (φ : JudgmentMap (S := src) (T := tgt) judgeArity judgeArity) : Prop where
  base : HEq (probe (φ.morphism.template SourceOp.zero)) nilResult
  step : HEq (probe (φ.morphism.template SourceOp.twice))
    (stepQ (F := rigid) (stepQ (F := rigid) slot))
  ports : HEq (probeArgs (φ.arguments Judge.nat)) pass

theorem doubles_iff (φ : JudgmentMap (S := src) (T := tgt) judgeArity judgeArity) :
    Doubles φ ↔ φ = doubleJ := by
  constructor
  · intro h
    apply (samples_iff _ _).mp
    constructor
    · funext x
      exact Subsingleton.elim _ _
    · intro s o
      cases o with
      | zero => exact h.base
      | twice => exact h.step
    · funext j
      cases φ.head j
      cases j
      rfl
    · intro j
      cases j
      exact h.ports
  · rintro rfl
    exact ⟨HEq.rfl,HEq.rfl,HEq.rfl⟩

/-- A nontrivial obligation at a generic argument. Two real target
inferences discharge it from one open assumption. -/
theorem generic_obligation :
    Under target (B := rigid) (· = (natQ slot,()))
      (natQ (probe (double.template SourceOp.twice))) := by
  change Under target (B := rigid) _ (natQ (stepQ (stepQ slot)))
  exact under_step (under_step (.hyp rfl))

/-- The tested interpretation transports the two nested calls to four
steps. A renaming of rule sites cannot realize this action. -/
theorem issued {φ : JudgmentMap (S := src) (T := tgt) judgeArity judgeArity}
    (checked : Doubles φ) :
    ∃ srcProof : ∀ i, DerivedRule target (φ.inference (TheoryMaps.Controls.Doubling.source.rule i)),
      Compared (onRules φ closed srcProof) expand ∧
      Runs (Stage.ofPresentation target (φ.frame closed))
        ((compile.map (onRules φ closed srcProof)).map (natP (twiceP (twiceP zeroP)), ())) ∧
      ¬ Nonempty (Presentation.Hom (φ.presentation TheoryMaps.Controls.Doubling.source) target) := by
  obtain rfl := (doubles_iff φ).mp checked
  refine ⟨realized, .derived _ _ _ _ _ ((samples_iff _ _).mpr rfl),?_,derived_but_not_primitive.2⟩
  apply (presentation_iff _).mpr
  change target.Holds (doubleJ.judgment (natP (F := closed) (twiceP (twiceP zeroP))))
  rw [image_twice_twice]
  exact carried

theorem rejects_one_step {φ : JudgmentMap (S := src) (T := tgt) judgeArity judgeArity}
    (one : HEq (probe (φ.morphism.template SourceOp.twice)) (stepQ (F := rigid) slot)) :
    ¬ Doubles φ := by
  intro h
  have eq := eq_of_heq (HEq.trans (HEq.symm one) h.step)
  unfold stepQ slot generator at eq
  cases eq

end Doubling

end Mettapedia.GSLT.Compilation.Correctness.IndCompilation
