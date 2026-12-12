module

public import Mettapedia.GSLT.Compilation.Correctness.IntrinsicSorts
public import Mettapedia.OSLF.Syntax.DerivedSignatureMorphismStrict

/-!
# Theory maps: the compilation is carried along maps of GSLTs

**Maps of judgment forms.** A map of judgment forms (`JudgmentMap`) is a derived signature morphism of
the object syntax, under which each operation goes to a template over the target operations
(`DerivedSigMor`), and for each judgment head a head of the target with templates for its arguments,
whose metavariables are the source head's argument slots. It maps frames, assignments, judgments and
rules (`JudgmentMap.frame`, `JudgmentMap.assignment`, `JudgmentMap.judgment`, `JudgmentMap.inference`),
and so a presentation to its **image** (`JudgmentMap.presentation`): the same rule occurrences, each
holding the mapped rule. Mapping commutes with instantiation (`JudgmentMap.judgment_instantiate`).
Binders are carried on the nose; sorts and operations may be identified, and an operation may go to a
derived operation.

**Head-to-head and strict maps.** A head may go to a head whose arities are its own, mapped, with the
generic arguments as its templates (`JudgmentMap.headToHead`): then a judgment goes to the image of its
head applied to the images of its arguments (`JudgmentMap.headToHead_judgment`). With a strict signature
morphism of the object syntax as well (`JudgmentMap.strict`), the arguments go by the strict action
(`JudgmentMap.strict_judgment`). These are the special cases of maps of judgment forms.

**Formation.** A template is an intrinsically sorted term over the target operations at its
operation's declared arity, with the operation's argument slots, binders included, as its metavariables;
so the image of a well-formed judgment is well-formed by construction.

**Theory maps.** An inference is **admissible** in a presentation (`Admissible`) when every instance of
it whose premises the presentation derives has its conclusion derived. A **theory map** (`TheoryMap`)
from `G` to `H` is a map of judgment forms under which the image of every rule of `G` is admissible in
`H`: image rules need not be rules of `H`. When they are, through a map of presentations from the image
into `H`, the map is a theory map (`JudgmentMap.toTheoryMap`).

**The theorems**, with nothing assumed of the presentations:
* `JudgmentMap.holds`, `TheoryMap.holds`: what `G` derives, mapped, its image and `H` derive;
* `TheoryMap.transform`: when requests and values are mapped along with the judgments they label, the
  transform step of the compiled `H` answers the mapped request and value whenever the transform step of
  the compiled `G` answers;
* `JudgmentMap.push_holds`, `JudgmentMap.conversion_holds`: the judgment signature of `G` pushed along the
  map, which is that signature with conversion along the fibres of the map, derives only what the image
  derives; everything it derives is the image of a judgment (`JudgmentMap.push_range`).

**Controls** (`Controls`):
* `Collapse`: a map sending two constants `c` and `d` to the template `e`, into a target with a constant
  `f` outside the image; it is head-to-head. The derivation of `ok(c)` is carried; derivations are not reflected (the image
  derives the image of `ok(d)`, which the source does not derive); the image derives more than the
  pushed source.
* `Doubling`: `twice(x)` goes to the derived operation `step(step(x))`. The image of the rule
  `nat(X) ⊢ nat(twice(X))` is `nat(X) ⊢ nat(step(step(X)))`, admissible in the target `{⊢ nat(nil);
  nat(X) ⊢ nat(step(X))}` but not one of its rules, so no map of presentations exists while the theory
  map does; the derivation of `nat(twice(twice(zero)))` is carried to `nat(step(step(step(step(nil)))))`.
  Into the target `{⊢ nat(nil)}` the same image rule is not admissible: no theory map has this map of
  judgment forms, and the image derives `nat(step(step(nil)))`, which that target does not derive.
  The map is head-to-head, and not strict: under every strict signature morphism `twice(X)` goes to one
  operation applied to the image of `X`. The map sending `nat(x)` to `nat(step(x))` is not head-to-head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TheoryMaps

open Mettapedia.OSLF.Binding (Signature Ctx Term Args MetaArity DerivedSigMor SigMor mapArities mapVar
  withMetas MetaOp castArgsArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator instantiateArgs Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open IntrinsicSorts (judgments)

variable {S T : Signature} {Head Head' : Type} {arity : Head → List (MetaArity S)}
  {arity' : Head' → List (MetaArity T)}

/-! ## Maps of judgment forms -/

/-- **A map of judgment forms**: a derived signature morphism of the object syntax, and for each head a
head of the target with templates for its arguments, whose metavariables are the source head's
argument slots. -/
structure JudgmentMap (arity : Head → List (MetaArity S)) (arity' : Head' → List (MetaArity T)) where
  morphism : DerivedSigMor S T
  head : Head → Head'
  arguments : (name : Head) →
    Args (withMetas T (mapArities morphism.sortMap (arity name))) (arity' (head name)) []

namespace JudgmentMap

variable (φ : JudgmentMap arity arity')

/-- A frame mapped: the same unknowns, with mapped declarations. -/
abbrev frame (B : Frame S) : Frame T :=
  ⟨B.Names, φ.morphism.mapDeclaration B.arity⟩

/-- **A judgment mapped**: the mapped head, the mapped object context, and the head's argument
templates filled with the mapped arguments. -/
def judgment {B : Frame S} (j : Judgment arity B) : Judgment arity' (φ.frame B) :=
  ⟨φ.head j.head, j.context.map φ.morphism.sortMap,
    φ.morphism.applyArgs B.arity (mapVar φ.morphism.sortMap) j.arguments (φ.arguments j.head)⟩

/-- An assignment mapped, between the mapped frames. -/
abbrev assignment {A B : Frame S} (σ : Assignment A.arity B.arity) :
    Assignment (φ.frame A).arity (φ.frame B).arity :=
  φ.morphism.mapAssignment σ

/-- A rule mapped: its frame, its premises and its conclusion. -/
def inference (rule : ContextualInference arity) : ContextualInference arity' :=
  ⟨φ.frame rule.frame, rule.premises.map φ.judgment, φ.judgment rule.conclusion⟩

/-- **The image of a presentation**: the same rule occurrences, each holding the mapped rule. -/
def presentation (G : Presentation arity) : Presentation arity' :=
  ⟨G.Site, fun site => φ.inference (G.rule site)⟩

/-- **Mapping commutes with instantiation.** -/
theorem judgment_instantiate {A B : Frame S} (σ : Assignment A.arity B.arity) (j : Judgment arity A) :
    φ.judgment (j.instantiate σ) = (φ.judgment j).instantiate (φ.assignment σ) := by
  obtain ⟨head, context, arguments⟩ := j
  exact congrArg (Judgment.mk (arity := arity') (F := φ.frame B) (φ.head head)
      (context.map φ.morphism.sortMap))
    (φ.morphism.instantiateArgs_applyArgs σ (mapVar φ.morphism.sortMap) arguments (φ.arguments head)).symm

/-- **The image derives the image of every derived judgment.** -/
theorem holds {G : Presentation arity} {B : Frame S} {j : Judgment arity B} (holds : G.Holds j) :
    (φ.presentation G).Holds (φ.judgment j) := by
  induction holds with
  | rule site σ _ ih =>
      rw [φ.judgment_instantiate]
      refine Presentation.Holds.rule (G := φ.presentation G) (B := φ.frame B) site
        (φ.assignment σ) fun premise member => ?_
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
      have carried : (φ.presentation G).Holds (φ.judgment (original.instantiate σ)) := ih original inside
      rw [φ.judgment_instantiate] at carried
      exact carried

/-! ## Head-to-head and strict maps -/

/-- **A head-to-head map of judgment forms**: each head goes to a head whose arities are its own,
mapped, with the generic arguments as its templates. -/
def headToHead (morphism : DerivedSigMor S T) (head : Head → Head')
    (carries : ∀ name, mapArities morphism.sortMap (arity name) = arity' (head name)) :
    JudgmentMap arity arity' where
  morphism := morphism
  head := head
  arguments name := castArgsArity (T := withMetas T (mapArities morphism.sortMap (arity name)))
    (carries name) (DerivedSigMor.genericArgs (mapArities morphism.sortMap (arity name)))

/-- **Under a head-to-head map** a judgment goes to the image of its head, applied to the images of its
arguments. -/
theorem headToHead_judgment (morphism : DerivedSigMor S T) (head : Head → Head')
    (carries : ∀ name, mapArities morphism.sortMap (arity name) = arity' (head name)) {B : Frame S}
    (j : Judgment arity B) :
    (headToHead morphism head carries).judgment j =
      ⟨head j.head, j.context.map morphism.sortMap,
        castArgsArity (T := signature T (morphism.mapDeclaration B.arity)) (carries j.head)
          (morphism.mapArgs B.arity (mapVar morphism.sortMap) j.arguments)⟩ :=
  congrArg (Judgment.mk (arity := arity') (F := (headToHead morphism head carries).frame B) (head j.head)
      (j.context.map morphism.sortMap))
    (morphism.applyArgs_genericArgs B.arity (mapVar morphism.sortMap) j.arguments (carries j.head))

/-- **A strict map of judgment forms**: operations go to operations by a strict signature morphism, and
heads to heads. -/
abbrev strict (F : SigMor S T) (head : Head → Head')
    (carries : ∀ name, mapArities F.sortMap (arity name) = arity' (head name)) :
    JudgmentMap arity arity' :=
  headToHead F.toDerived head carries

/-- **Under a strict map** a judgment goes to the image of its head, applied to the images of its
arguments under the strict morphism, each declared metavariable going to itself. -/
theorem strict_judgment (F : SigMor S T) (head : Head → Head')
    (carries : ∀ name, mapArities F.sortMap (arity name) = arity' (head name)) {B : Frame S}
    (j : Judgment arity B) :
    (strict F head carries).judgment j =
      ⟨head j.head, j.context.map F.sortMap,
        castArgsArity (T := signature T (F.toDerived.mapDeclaration B.arity)) (carries j.head)
          (Mettapedia.OSLF.Binding.mapArgs (F.withFamily B.arity) (mapVar F.sortMap) j.arguments)⟩ :=
  (headToHead_judgment F.toDerived head carries j).trans
    (congrArg (Judgment.mk (arity := arity') (F := (strict F head carries).frame B) (head j.head)
        (j.context.map F.sortMap))
      (congrArg (castArgsArity (T := signature T (F.toDerived.mapDeclaration B.arity)) (carries j.head))
        (F.mapArgs_toDerived_eq B.arity (mapVar F.sortMap) j.arguments)))

/-! ## The SOGAT bridge: pushing the judgment signature along the map -/

/-- **The pushed judgment signature derives only images**: everything the judgment signature of `G`,
pushed along the map, derives is the image of a judgment. -/
theorem push_range {G : Presentation arity} {B : Frame S} {k : Judgment arity' (φ.frame B)}
    (provable : ((judgments G B).push φ.judgment).Provable k) : ∃ j, φ.judgment j = k := by
  refine TypeTheory.JudgmentDerivation.Signature.Provable.induction ((judgments G B).push φ.judgment)
    (motive := fun k => ∃ j, φ.judgment j = k) ?_ provable
  intro k rule _
  exact ⟨rule.1.1, rule.2⟩

/-- **The pushed judgment signature derives only what the image derives.** -/
theorem push_holds {G : Presentation arity} {B : Frame S} {k : Judgment arity' (φ.frame B)}
    (provable : ((judgments G B).push φ.judgment).Provable k) : (φ.presentation G).Holds k := by
  refine TypeTheory.JudgmentDerivation.Signature.Provable.induction ((judgments G B).push φ.judgment)
    (motive := fun k => (φ.presentation G).Holds k) ?_ provable
  intro k rule ih
  obtain ⟨⟨j, site, σ, concludes⟩, fibre⟩ := rule
  subst concludes
  subst fibre
  show (φ.presentation G).Holds (φ.judgment ((G.rule site).conclusion.instantiate σ))
  rw [φ.judgment_instantiate]
  refine Presentation.Holds.rule (G := φ.presentation G) (B := φ.frame B) site
    (φ.assignment σ) fun premise member => ?_
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp inside
  have carried : (φ.presentation G).Holds (φ.judgment (((G.rule site).premises.get p).instantiate σ)) := ih p
  rw [φ.judgment_instantiate] at carried
  exact carried

/-- **Conversion along the map derives only what the image derives**: a judgment derived by the judgment
signature of `G` with conversion along the fibres of the map has its image derived by the image. -/
theorem conversion_holds {G : Presentation arity} {B : Frame S} {j : Judgment arity B}
    (provable : ((judgments G B).withConversion φ.judgment).signature.Provable j) :
    (φ.presentation G).Holds (φ.judgment j) :=
  φ.push_holds (((judgments G B).withConversion_provable_iff φ.judgment j).mp provable)

end JudgmentMap

/-! ## Admissible inferences -/

/-- **An inference is admissible** in a presentation when every instance of it whose premises the
presentation derives has its conclusion derived. -/
def Admissible (H : Presentation arity') (rule : ContextualInference arity') : Prop :=
  ∀ (B : Frame T) (assignment : Assignment rule.frame.arity B.arity),
    (∀ premise ∈ rule.premises, H.Holds (premise.instantiate assignment)) →
      H.Holds (rule.conclusion.instantiate assignment)

/-- The rules of a presentation are admissible in it. -/
theorem admissible_rule (H : Presentation arity') (site : H.Site) : Admissible H (H.rule site) :=
  fun B assignment premises => Presentation.Holds.rule (G := H) (B := B) site assignment premises

/-- An inference equal to a rule of a presentation is admissible in it. -/
theorem admissible_of_rule_eq {H : Presentation arity'} {rule : ContextualInference arity'}
    (site : H.Site) (same : H.rule site = rule) : Admissible H rule :=
  same ▸ admissible_rule H site

/-! ## Theory maps -/

/-- **A theory map** from `G` to `H`: a map of judgment forms under which the image of every rule of
`G` is admissible in `H`. -/
structure TheoryMap (G : Presentation arity) (H : Presentation arity') extends JudgmentMap arity arity' where
  admissible : ∀ site, Admissible H (toJudgmentMap.inference (G.rule site))

/-- **Rules to rules**: a map of presentations from the image of `G` into `H` makes a map of judgment
forms a theory map. -/
def JudgmentMap.toTheoryMap (φ : JudgmentMap arity arity') {G : Presentation arity}
    {H : Presentation arity'} (sites : Presentation.Hom (φ.presentation G) H) : TheoryMap G H :=
  ⟨φ, fun site => admissible_of_rule_eq (sites.map site) (sites.rule_map site)⟩

/-- A map of judgment forms is a theory map onto the image. -/
def JudgmentMap.toImage (φ : JudgmentMap arity arity') (G : Presentation arity) :
    TheoryMap G (φ.presentation G) :=
  φ.toTheoryMap (Presentation.Hom.id _)

namespace TheoryMap

variable {G : Presentation arity} {H : Presentation arity'} (φ : TheoryMap G H)

/-- **`H` derives everything the image derives**: each image rule is admissible in `H`. -/
theorem image_holds {B : Frame T} {k : Judgment arity' B} (holds : (φ.presentation G).Holds k) :
    H.Holds k := by
  induction holds with
  | rule site σ _ ih => exact φ.admissible site _ σ ih

/-- **A theory map carries derivations**: `H` derives the image of every judgment `G` derives. -/
theorem holds {B : Frame S} {j : Judgment arity B} (holds : G.Holds j) : H.Holds (φ.judgment j) :=
  φ.image_holds (φ.toJudgmentMap.holds holds)

/-- **The compilation commutes with theory maps**: when requests and values are mapped along with the
judgments they label, the transform step of the compiled `H` answers the mapped request and value
whenever the transform step of the compiled `G` answers, when every judgment is a label on both sides. -/
theorem transform {B : Frame S} {Request Value Request' Value' : Type} [DecidableEq Value]
    [DecidableEq Value'] (label : Request → Value → Judgment arity B)
    (label' : Request' → Value' → Judgment arity' (φ.frame B))
    (surjective : ∀ judgment : Judgment arity B, ∃ q v, label q v = judgment)
    (surjective' : ∀ judgment : Judgment arity' (φ.frame B), ∃ q v, label' q v = judgment)
    (request : Request → Request') (value : Value → Value')
    (labels : ∀ q v, label' (request q) (value v) = φ.judgment (label q v))
    {q : Request} {v : Value} (answered : (G.firings label).calls.leastModel q v) :
    (H.firings label').calls.leastModel (request q) (value v) := by
  rw [Presentation.transform_iff_holds H label' surjective', labels]
  exact φ.holds ((Presentation.transform_iff_holds G label surjective q v).mp answered)

end TheoryMap

/-! ## Controls -/

namespace Controls

/-- The argument template passing one slot through. -/
def passSlot {U : Signature} (sort : U.Srt) : Args (withMetas U [([], sort)]) [([], sort)] [] :=
  .cons (.op (.inr (MetaOp.mk (M := [([], sort)]) ⟨0, Nat.zero_lt_one⟩)) .nil) .nil

/-- The template made of one slot. -/
def slotT {U : Signature} (sort : U.Srt) : Term (withMetas U [([], sort)]) [] sort :=
  .op (.inr (MetaOp.mk (M := [([], sort)]) ⟨0, Nat.zero_lt_one⟩)) .nil

/-! ### Collapsing two constants -/

namespace Collapse

/-- The source constants `c` and `d`. -/
inductive SourceOp : Unit → Type where
  | c : SourceOp ()
  | d : SourceOp ()

/-- The target constants `e` and `f`. -/
inductive TargetOp : Unit → Type where
  | e : TargetOp ()
  | f : TargetOp ()

/-- One sort, two constants. -/
abbrev src : Signature := ⟨Unit, SourceOp, fun _ => []⟩

/-- One sort, two constants. -/
abbrev tgt : Signature := ⟨Unit, TargetOp, fun _ => []⟩

/-- `c` and `d` both go to the template `e`; nothing goes to `f`. -/
def collapseSig : DerivedSigMor src tgt where
  sortMap := fun sort => sort
  template := fun operation => match operation with
    | .c => .op (.inl TargetOp.e) .nil
    | .d => .op (.inl TargetOp.e) .nil

/-- Two judgments of one argument: `ok(x)` and `any(x)`. -/
inductive Judge where
  | ok
  | any

/-- Each judgment has one argument. -/
def judgeArity : Judge → List (List Unit × Unit)
  | _ => [([], ())]

/-- The map of judgment forms along the collapsing morphism, keeping each judgment and its argument. -/
def collapse : JudgmentMap (S := src) (T := tgt) judgeArity judgeArity where
  morphism := collapseSig
  head := id
  arguments := fun _ => passSlot (U := tgt) ()

/-- The collapsing map is head-to-head: each judgment keeps its head, with the generic argument. -/
theorem collapse_headToHead :
    collapse = JudgmentMap.headToHead (arity := judgeArity) (arity' := judgeArity) collapseSig id
      (fun _ => rfl) := rfl

/-- No unknowns. -/
abbrev closed : Frame src := ⟨Empty, Empty.elim⟩

/-- One unknown `X`, a term. -/
abbrev single : Frame src := ⟨Unit, fun _ => ([], ())⟩

section Source

variable {F : Frame src}

/-- `ok(x)`. -/
def okJ (x : Term (signature src F.arity) [] ()) : Judgment judgeArity F := ⟨.ok, [], .cons x .nil⟩

/-- `any(x)`. -/
def anyJ (x : Term (signature src F.arity) [] ()) : Judgment judgeArity F := ⟨.any, [], .cons x .nil⟩

/-- The constant `c`. -/
def cT : Term (signature src F.arity) [] () := .op (.inl SourceOp.c) .nil

/-- The constant `d`. -/
def dT : Term (signature src F.arity) [] () := .op (.inl SourceOp.d) .nil

end Source

/-- The source rule occurrences. -/
inductive Site where
  | okC
  | anyX

/-- `ok(c)`, and `any(X)` for every `X`. -/
def sourceRule : Site → ContextualInference (S := src) judgeArity
  | .okC => ⟨closed, [], okJ cT⟩
  | .anyX => ⟨single, [], anyJ (generator single.arity ())⟩

/-- The source presentation. -/
def source : Presentation (S := src) judgeArity := ⟨Site, sourceRule⟩

/-- The image of the source along the collapsing map. -/
abbrev image : Presentation (S := tgt) judgeArity := collapse.presentation source

/-- `ok(e)`, in the image of the closed frame. -/
def okE : Judgment (S := tgt) judgeArity (collapse.frame closed) :=
  ⟨.ok, [], .cons (.op (.inl TargetOp.e) .nil) .nil⟩

/-- `any(f)`, in the image of the closed frame. -/
def anyF : Judgment (S := tgt) judgeArity (collapse.frame closed) :=
  ⟨.any, [], .cons (.op (.inl TargetOp.f) .nil) .nil⟩

/-- The image of `ok(c)` is `ok(e)`. -/
theorem image_okC : collapse.judgment (okJ (F := closed) cT) = okE := rfl

/-- The image of `ok(d)` is `ok(e)`. -/
theorem image_okD : collapse.judgment (okJ (F := closed) dT) = okE := rfl

/-- `ok(c)` is derived. -/
theorem ok_c_derived : source.Holds (B := closed) (okJ cT) :=
  Presentation.Holds.rule (G := source) (B := closed) Site.okC (fun name => Empty.elim name)
    fun _ member => nomatch member

/-- Every judgment the source derives in the closed frame is `ok(c)` or an `any` judgment. -/
theorem source_inv {j : Judgment judgeArity closed} (holds : source.Holds j) :
    j = okJ cT ∨ j.head = .any := by
  cases holds with
  | rule site σ _ =>
      cases site with
      | okC => exact Or.inl rfl
      | anyX => exact Or.inr rfl

/-- **`ok(d)` is not derived.** -/
theorem ok_d_underived : ¬ source.Holds (B := closed) (okJ dT) := by
  intro holds
  rcases source_inv holds with same | head
  · cases same
  · cases head

/-- **Positive: the derivation of `ok(c)` is carried** to the image of `ok(c)`, which is `ok(e)`. -/
theorem ok_c_carried : image.Holds okE := by
  rw [← image_okC]
  exact collapse.holds ok_c_derived

/-- **Negative: derivations are not reflected**: the image derives the image of `ok(d)`, which the source
does not derive. -/
theorem not_reflected :
    ¬ source.Holds (B := closed) (okJ dT) ∧ image.Holds (collapse.judgment (okJ (F := closed) dT)) := by
  refine ⟨ok_d_underived, ?_⟩
  rw [image_okD]
  exact ok_c_carried

/-- **The image derives `any(f)`**: its rule `any(X)` has the instance `X := f`. -/
theorem anyF_derived : image.Holds anyF :=
  Presentation.Holds.rule (G := image) (B := collapse.frame closed) Site.anyX
    (fun _ => .op (.inl TargetOp.f) .nil) fun _ member => nomatch member

/-- The image of `any(x)` is `any(e)`, for every closed term `x`. -/
theorem image_anyJ (x : Term (signature src closed.arity) [] ()) :
    collapse.judgment (anyJ x) = ⟨.any, [], .cons (.op (.inl TargetOp.e) .nil) .nil⟩ := by
  cases x with
  | var position => nomatch position
  | op operator arguments =>
      cases operator with
      | inl constant => cases constant <;> cases arguments <;> rfl
      | inr metavariable => exact metavariable.key.elim

/-- `any(f)` is not the image of a judgment: `f` is not in the image of a template. -/
theorem anyF_not_image (j : Judgment judgeArity closed) : collapse.judgment j ≠ anyF := by
  intro same
  obtain ⟨head, context, arguments⟩ := j
  cases head with
  | ok => cases same
  | any =>
      cases context with
      | cons sort rest => cases same
      | nil =>
          revert same
          match arguments with
          | .cons term .nil =>
              intro same
              exact absurd ((image_anyJ term).symm.trans same) fun clash => by cases clash

/-- **The image derives more than the pushed source**: `any(f)` is derived by the image and not by the
judgment signature of the source pushed along the map. -/
theorem image_exceeds_push :
    image.Holds anyF ∧ ¬ ((judgments source closed).push collapse.judgment).Provable anyF :=
  ⟨anyF_derived, fun provable =>
    let ⟨j, same⟩ := collapse.push_range provable
    anyF_not_image j same⟩

end Collapse

/-! ### Doubling: an operation goes to a derived operation -/

namespace Doubling

open Mettapedia.OSLF.Binding.ContextualFamily (instantiate instantiate_generator)

/-- The source operations `zero` and `twice(x)`. -/
inductive SourceOp : Unit → Type where
  | zero : SourceOp ()
  | twice : SourceOp ()

/-- `zero` is a constant; `twice` has one argument. -/
def sourceArity : {sort : Unit} → SourceOp sort → List (List Unit × Unit)
  | _, .zero => []
  | _, .twice => [([], ())]

/-- One sort, `zero` and `twice`. -/
abbrev src : Signature := ⟨Unit, SourceOp, sourceArity⟩

/-- The target operations `nil` and `step(x)`. -/
inductive TargetOp : Unit → Type where
  | nil : TargetOp ()
  | step : TargetOp ()

/-- `nil` is a constant; `step` has one argument. -/
def targetArity : {sort : Unit} → TargetOp sort → List (List Unit × Unit)
  | _, .nil => []
  | _, .step => [([], ())]

/-- One sort, `nil` and `step`. -/
abbrev tgt : Signature := ⟨Unit, TargetOp, targetArity⟩

/-- `zero` goes to `nil`, and `twice(x)` to the derived operation `step(step(x))`. -/
def double : DerivedSigMor src tgt where
  sortMap := fun sort => sort
  template := fun operation => match operation with
    | .zero => .op (.inl TargetOp.nil) .nil
    | .twice => .op (.inl TargetOp.step) (.cons (.op (.inl TargetOp.step) (.cons (slotT (U := tgt) ()) .nil)) .nil)

/-- The judgment `nat(x)`. -/
inductive Judge where
  | nat

/-- `nat` has one argument. -/
def judgeArity : Judge → List (List Unit × Unit)
  | _ => [([], ())]

/-- The map of judgment forms along the doubling morphism, keeping `nat` and its argument. -/
def doubleJ : JudgmentMap (S := src) (T := tgt) judgeArity judgeArity where
  morphism := double
  head := id
  arguments := fun _ => passSlot (U := tgt) ()

/-- The doubling map is head-to-head: `nat` keeps its head, with the generic argument. -/
theorem doubleJ_headToHead :
    doubleJ = JudgmentMap.headToHead (arity := judgeArity) (arity' := judgeArity) double id
      (fun _ => rfl) := rfl

/-- No unknowns, in the source. -/
abbrev closed : Frame src := ⟨Empty, Empty.elim⟩

/-- One unknown `X`, in the source. -/
abbrev single : Frame src := ⟨Unit, fun _ => ([], ())⟩

/-- No unknowns, in the target. -/
abbrev closedQ : Frame tgt := ⟨Empty, Empty.elim⟩

/-- One unknown `X`, in the target. -/
abbrev singleQ : Frame tgt := ⟨Unit, fun _ => ([], ())⟩

/-- `nat(x)` in the source. -/
def natP {F : Frame src} (x : Term (signature src F.arity) [] ()) : Judgment judgeArity F :=
  ⟨.nat, [], .cons x .nil⟩

/-- `zero`. -/
def zeroP {F : Frame src} : Term (signature src F.arity) [] () := .op (.inl SourceOp.zero) .nil

/-- `twice(x)`. -/
def twiceP {F : Frame src} (x : Term (signature src F.arity) [] ()) : Term (signature src F.arity) [] () :=
  .op (.inl SourceOp.twice) (.cons x .nil)

/-- `nat(x)` in the target. -/
def natQ {F : Frame tgt} (x : Term (signature tgt F.arity) [] ()) : Judgment judgeArity F :=
  ⟨.nat, [], .cons x .nil⟩

/-- `nil`. -/
def nilQ {F : Frame tgt} : Term (signature tgt F.arity) [] () := .op (.inl TargetOp.nil) .nil

/-- `step(x)`. -/
def stepQ {F : Frame tgt} (x : Term (signature tgt F.arity) [] ()) : Term (signature tgt F.arity) [] () :=
  .op (.inl TargetOp.step) (.cons x .nil)

/-- The source rule occurrences. -/
inductive SourceSite where
  | zero
  | twice

/-- `⊢ nat(zero)` and `nat(X) ⊢ nat(twice(X))`. -/
def sourceRule : SourceSite → ContextualInference (S := src) judgeArity
  | .zero => ⟨closed, [], natP zeroP⟩
  | .twice => ⟨single, [natP (generator single.arity ())], natP (twiceP (generator single.arity ()))⟩

/-- The source presentation. -/
def source : Presentation (S := src) judgeArity := ⟨SourceSite, sourceRule⟩

/-- The target rule occurrences. -/
inductive TargetSite where
  | nil
  | step

/-- `⊢ nat(nil)` and `nat(X) ⊢ nat(step(X))`. -/
def targetRule : TargetSite → ContextualInference (S := tgt) judgeArity
  | .nil => ⟨closedQ, [], natQ nilQ⟩
  | .step => ⟨singleQ, [natQ (generator singleQ.arity ())], natQ (stepQ (generator singleQ.arity ()))⟩

/-- The target presentation. -/
def target : Presentation (S := tgt) judgeArity := ⟨TargetSite, targetRule⟩

/-- The rule `nat(X) ⊢ nat(step(step(X)))`. -/
def twoSteps : ContextualInference (S := tgt) judgeArity :=
  ⟨singleQ, [natQ (generator singleQ.arity ())], natQ (stepQ (stepQ (generator singleQ.arity ())))⟩

/-- **The image of `nat(X) ⊢ nat(twice(X))` is `nat(X) ⊢ nat(step(step(X)))`.** -/
theorem image_twice : doubleJ.inference (source.rule .twice) = twoSteps := rfl

/-- The image of `nat(twice(twice(zero)))` is `nat(step(step(step(step(nil)))))`. -/
theorem image_twice_twice :
    doubleJ.judgment (natP (F := closed) (twiceP (twiceP zeroP))) =
      natQ (stepQ (stepQ (stepQ (stepQ nilQ)))) := rfl

/-- The image of `nat(twice(zero))` is `nat(step(step(nil)))`. -/
theorem image_twice_zero :
    doubleJ.judgment (natP (F := closed) (twiceP zeroP)) = natQ (stepQ (stepQ nilQ)) := rfl

/-- A rule instance at one unknown, in the source: `X` instantiated is the value given to it. -/
theorem source_generator {B : Frame src} (t : Term (signature src B.arity) [] ()) :
    instantiate (fun _ => t : Assignment single.arity B.arity) (generator single.arity ()) = t :=
  instantiate_generator _ ()

/-- A rule instance at one unknown, in the target: `X` instantiated is the value given to it. -/
theorem target_generator {B : Frame tgt} (t : Term (signature tgt B.arity) [] ()) :
    instantiate (fun _ => t : Assignment singleQ.arity B.arity) (generator singleQ.arity ()) =
      t :=
  instantiate_generator _ ()

/-- The source derives `nat(zero)`. -/
theorem zero_holds {B : Frame src} : source.Holds (B := B) (natP zeroP) :=
  Presentation.Holds.rule (G := source) (B := B) SourceSite.zero (fun name => Empty.elim name)
    fun _ member => nomatch member

/-- The source derives `nat(twice(t))` from `nat(t)`. -/
theorem twice_holds {B : Frame src} {t : Term (signature src B.arity) [] ()}
    (holds : source.Holds (natP t)) : source.Holds (natP (twiceP t)) := by
  have concluded := Presentation.Holds.rule (G := source) (B := B) SourceSite.twice
    (fun _ => t) fun premise member => by
      obtain rfl := List.mem_singleton.mp member
      show source.Holds (natP (instantiate (fun _ => t : Assignment single.arity B.arity)
        (generator single.arity ())))
      rw [source_generator]
      exact holds
  have conclusion : (source.rule SourceSite.twice).conclusion.instantiate
      (fun _ => t : Assignment single.arity B.arity) = natP (twiceP t) := by
    show natP (twiceP (instantiate (fun _ => t : Assignment single.arity B.arity)
      (generator single.arity ()))) = natP (twiceP t)
    rw [source_generator]
  rw [← conclusion]
  exact concluded

/-- The target derives `nat(nil)`. -/
theorem nil_holds {B : Frame tgt} : target.Holds (B := B) (natQ nilQ) :=
  Presentation.Holds.rule (G := target) (B := B) TargetSite.nil (fun name => Empty.elim name)
    fun _ member => nomatch member

/-- The target derives `nat(step(t))` from `nat(t)`. -/
theorem step_holds {B : Frame tgt} {t : Term (signature tgt B.arity) [] ()}
    (holds : target.Holds (natQ t)) : target.Holds (natQ (stepQ t)) := by
  have concluded := Presentation.Holds.rule (G := target) (B := B) TargetSite.step
    (fun _ => t) fun premise member => by
      obtain rfl := List.mem_singleton.mp member
      show target.Holds (natQ (instantiate (fun _ => t : Assignment singleQ.arity B.arity)
        (generator singleQ.arity ())))
      rw [target_generator]
      exact holds
  have conclusion : (target.rule TargetSite.step).conclusion.instantiate
      (fun _ => t : Assignment singleQ.arity B.arity) = natQ (stepQ t) := by
    show natQ (stepQ (instantiate (fun _ => t : Assignment singleQ.arity B.arity)
      (generator singleQ.arity ()))) = natQ (stepQ t)
    rw [target_generator]
  rw [← conclusion]
  exact concluded

/-- **`nat(X) ⊢ nat(step(step(X)))` is admissible in the target**: two steps. -/
theorem twoSteps_admissible : Admissible target twoSteps :=
  fun _ _ premises => step_holds (step_holds (premises _ (List.mem_singleton_self _)))

/-- **Every image rule is admissible in the target.** -/
theorem doubleJ_admissible : ∀ site, Admissible target (doubleJ.inference (source.rule site))
  | .zero => fun _ _ _ => nil_holds
  | .twice => image_twice ▸ twoSteps_admissible

/-- **The doubling theory map.** -/
def doubling : TheoryMap source target := ⟨doubleJ, doubleJ_admissible⟩

/-- **The image rule is not a rule of the target**: there is no map of presentations from the image into
the target, so the theory map is not one of rules to rules. -/
theorem no_hom : Presentation.Hom (doubleJ.presentation source) target → False := by
  intro sites
  have same : target.rule (sites.map SourceSite.twice) = twoSteps :=
    (sites.rule_map SourceSite.twice).trans image_twice
  generalize sites.map SourceSite.twice = site at same
  cases site with
  | nil =>
      have lengths := congrArg (fun rule : ContextualInference (S := tgt) judgeArity => rule.premises.length) same
      exact absurd lengths (by decide)
  | step =>
      have conclusions := eq_of_heq (ContextualInference.mk.inj same).2.2
      cases conclusions

/-- **Positive: the derivation of `nat(twice(twice(zero)))` is carried** to
`nat(step(step(step(step(nil)))))`. -/
theorem carried : target.Holds (B := doubleJ.frame closed) (natQ (stepQ (stepQ (stepQ (stepQ nilQ))))) := by
  rw [← image_twice_twice]
  exact doubling.holds (twice_holds (twice_holds zero_holds))

/-! ### A template whose image rule is not admissible -/

/-- The target with the one rule `⊢ nat(nil)`. -/
def bare : Presentation (S := tgt) judgeArity := ⟨Unit, fun _ => targetRule .nil⟩

/-- `bare` derives `nat(nil)`. -/
theorem bare_nil {B : Frame tgt} : bare.Holds (B := B) (natQ nilQ) :=
  Presentation.Holds.rule (G := bare) (B := B) () (fun name => Empty.elim name)
    fun _ member => nomatch member

/-- `bare` derives only `nat(nil)`. -/
theorem bare_inv {B : Frame tgt} {j : Judgment judgeArity B} (holds : bare.Holds j) : j = natQ nilQ := by
  cases holds with
  | rule site σ _ => rfl

/-- `bare` does not derive `nat(step(step(nil)))`. -/
theorem bare_not_two_steps {B : Frame tgt} : ¬ bare.Holds (B := B) (natQ (stepQ (stepQ nilQ))) := by
  intro holds
  have same := bare_inv holds
  cases same

/-- **Negative: the image rule is not admissible in `bare`**: at `X := nil` its premise `nat(nil)` is
derived and its conclusion `nat(step(step(nil)))` is not. -/
theorem not_admissible : ¬ Admissible bare (doubleJ.inference (source.rule .twice)) := by
  intro admissible
  refine bare_not_two_steps (B := closedQ)
    (admissible closedQ (fun _ => nilQ) fun premise member => ?_)
  obtain rfl := List.mem_singleton.mp member
  exact bare_nil

/-- **No theory map into `bare` has the doubling map of judgment forms.** -/
theorem no_theory_map : ¬ ∃ φ : TheoryMap source bare, φ.toJudgmentMap = doubleJ := by
  rintro ⟨φ, same⟩
  have admissible := φ.admissible SourceSite.twice
  rw [same] at admissible
  exact not_admissible admissible

/-- **Why admissibility is required**: the image derives `nat(step(step(nil)))`, the image of the derived
`nat(twice(zero))`, and `bare` does not derive it. -/
theorem image_not_carried :
    (doubleJ.presentation source).Holds (B := doubleJ.frame closed) (natQ (stepQ (stepQ nilQ))) ∧
      ¬ bare.Holds (B := doubleJ.frame closed) (natQ (stepQ (stepQ nilQ))) := by
  refine ⟨?_, bare_not_two_steps⟩
  rw [← image_twice_zero]
  exact doubleJ.holds (twice_holds zero_holds)

/-! ### Not strict, and not head-to-head -/

/-- Whether a target term is `step(step(x))`. -/
def isStepStep {V : Type} {declaration : V → MetaArity tgt} {Γ : Ctx tgt} :
    Term (signature tgt declaration) Γ () → Bool
  | .op (.inl .step) (.cons (.op (.inl .step) _) .nil) => true
  | _ => false

/-- **Negative: the doubling morphism is not strict.** Under every strict signature morphism, read as a
derived one, `twice(X)` goes to one operation applied to the image of `X`; the doubling morphism sends it
to `step(step(X))`. -/
theorem double_not_strict (F : SigMor src tgt) :
    F.toDerived.mapTerm single.arity (mapVar F.sortMap) (twiceP (generator single.arity ())) ≠
      double.mapTerm single.arity (mapVar double.sortMap) (twiceP (generator single.arity ())) := by
  intro same
  have image := (F.mapTerm_toDerived single.arity (mapVar F.sortMap) SourceOp.twice
    (.cons (generator single.arity ()) .nil)).symm.trans same
  revert image
  generalize F.carriesArity SourceOp.twice = carries
  revert carries
  generalize F.opMap SourceOp.twice = operation
  cases operation with
  | nil => intro carries; nomatch carries
  | step =>
      intro _ image
      exact Bool.false_ne_true (congrArg isStepStep image)

/-- `nat(x)` goes to `nat(step(x))`: the template of `nat` is not its generic argument. -/
def succJ : JudgmentMap (S := src) (T := tgt) judgeArity judgeArity where
  morphism := double
  head := id
  arguments := fun _ => .cons (.op (.inl TargetOp.step) (.cons (slotT (U := tgt) ()) .nil)) .nil

/-- **Negative: `succJ` is not head-to-head.** It sends `nat(zero)` to `nat(step(nil))`, while the
head-to-head map along the same morphism sends it to `nat(nil)`. -/
theorem succJ_not_headToHead
    (carries : ∀ name, mapArities double.sortMap (judgeArity name) = judgeArity (id name)) :
    succJ ≠ JudgmentMap.headToHead double id carries := by
  intro same
  have image : succJ.judgment (natP (F := closed) zeroP) = natQ (stepQ nilQ) := rfl
  rw [same, JudgmentMap.headToHead_judgment] at image
  cases image

end Doubling

end Controls

end Mettapedia.GSLT.Compilation.Correctness.TheoryMaps

/-! ## Axiom audit -/

#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap.judgment_instantiate
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap.holds
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap.push_holds
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap.conversion_holds
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap.headToHead_judgment
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.JudgmentMap.strict_judgment
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.TheoryMap.holds
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.TheoryMap.transform
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Collapse.not_reflected
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Collapse.image_exceeds_push
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Doubling.carried
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Doubling.no_hom
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Doubling.no_theory_map
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Doubling.image_not_carried
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Collapse.collapse_headToHead
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Doubling.doubleJ_headToHead
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Doubling.double_not_strict
#print axioms Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Doubling.succJ_not_headToHead
