module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ToldSequents
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WaysBack
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Conservativity
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers

/-!
# What a kernel is told, and what it answers

`Kernel` says that every inference of a computing text is derivable from its premises, once the further judgments are
defined. This file says what follows for a use of the kernel with a file.

* `Answers`: what a text derives, with the laws of equality, from the sequents that it is told.
* `Embedding.DefinitionsHold`: a set of sequents has the logic, the laws of equality and some lines, and the definitions
  hold in it in both directions. `definition_holds` and `definition_unfolds` say this for a definition as it is read.
  `Embedding.Follows`: a sequent follows from the lines if it belongs to all such sets.
* `Introducing.follows_iff_derived`: a sequent of the logic follows from the lines exactly if the logic derives it from
  them. So definitions add nothing to the logic. The new sorts of the longer text go to an old sort, and every new
  operation goes to a closed term of that sort.
* `Kernel.member`: what the kernel answers belongs to every set in which the definitions hold and which is closed under
  the further inferences of the table, if everything that the kernel is told belongs to it.
* `Kernel.holds`, `Kernel.follows`, `Kernel.answered`: a kernel without further inferences. Every set in which the
  definitions hold is closed under its inferences, so an inference that fails in one of these sets has no derivation.
  What the kernel answers follows from the lines, and it answers no sequent of the logic that the logic does not
  derive.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Definitions as they are read -/

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations frame)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext)

variable {H : Sorts} {V : Type} {d : Declarations H}

/-- **A definition can be unfolded in the set `D`**: where its conclusion holds, its premises hold. -/
def Reading.Unfolds [DecidableEq V] (r : Reading d) (B : Frame (objects d V)) (C : GuardedPremises.Interpretation B)
    (D : Query (relations d) B → Prop) : Prop :=
  ∀ (Ω : List (Ty H V)) (σ : Parameter r.names → Ty H V)
    (θ : OpenAssignment ((SortInstantiation.change (constructors d) (relations d) σ).frame
      (frame r.scope)).arity B.arity Ω) (hs : Facts (relations d) B Ω),
    D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩ →
      ∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Facts Query Requires unit empty)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith)

section
variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- What the premises of an inference require, divided into judgments and tests. -/
theorem Page.requires_logic [DecidableEq V] (L : Page cs decl tests) (C : GuardedPremises.Interpretation B)
    {D : Query (table decl tests) B → Prop} (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V)
    (θ : L.Values B Ω s σ) (hs : Facts (table decl tests) B Ω) :
    (∀ p ∈ L.logic.premises s, Requires C σ θ D p (unit B) (empty B) hs) ↔
      (∀ a ∈ L.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs)) ∧
        ∀ c ∈ L.checks s, D (premise σ c.hypotheses (tested c.judgment) θ hs) := by
  refine List.forall_mem_append.trans (and_congr ?_ ?_)
  · exact List.forall_mem_map.trans (forall₂_congr fun a _ => requires_claim C σ θ D hs _)
  · exact List.forall_mem_map.trans (forall₂_congr fun c _ => requires_claim C σ θ D hs _)

/-- What a table of inferences derives, its page derives, whatever the conclusions of the table are. -/
theorem derivesWith_split_of [DecidableEq V] (F : FamilyFormation.ElaboratedFamily cs (table decl tests))
    (C : GuardedPremises.Interpretation B) {I : Instances (table decl tests) B} {q : Query (table decl tests) B}
    (derived : DerivesWith F B C I q) : DerivesWith (split F).logic B C I q :=
  fun D closed further => derived D ⟨closed.hypothesis, fun s Ω all σ θ hs premises =>
    closed.rule s Ω all σ θ hs fun p mem => premises p (premises_sub mem)⟩ further
end

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.CommonABT (Translation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading readings DerivesWith EqualityLaw Instances closed_iff_readings derivesWith_closed
  names_distinct reconstructed)
open FamilyImports (Embedding)
open GuardedPremises (Query Facts unit)
open ParametricDecode (Declarations)
open ParametricSource (objects)
open RecordedProofs (tree)
open SuppliedJudgments (moved_unit)

variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K}

/-! ## What a text answers -/

set_option smartUnfolding false in
/-- **What the text `k` answers**: the sequents that it derives, with the laws of equality, from those that it is
told. -/
abbrev Answers (k : Declarations K) {V : Type} [DecidableEq V] {B : Frame (objects k V)}
    (C : GuardedPremises.Interpretation B) (told : Query (table (declared k.judgments) (claims K)) B → Prop)
    (q : Query (table (declared k.judgments) (claims K)) B) : Prop :=
  DerivesWith (reconstructed k) B C (EqualityLaw ⊔ Told told) q

section Answers
variable {V : Type} [DecidableEq V] {B : Frame (objects k V)} {C : GuardedPremises.Interpretation B}
  {told : Query (table (declared k.judgments) (claims K)) B → Prop}

set_option smartUnfolding false in
/-- The laws of equality in the form in which a page has them. -/
theorem answers_iff (q : Query (table (declared k.judgments) (claims K)) B) : Answers k C told q ↔
    DerivesWith (inferences k) B C (equality.instances (declared k.judgments) ⊔ Told told) q :=
  iff_of_eq (congrArg (fun I => DerivesWith (inferences k) B C (I ⊔ Told told) q) equality_instances)

set_option smartUnfolding false in
/-- **The answers admit cuts**: their hypotheses can be replaced by others that give them. -/
theorem answers_cuts (fit : fits k = true) (C : GuardedPremises.Interpretation B)
    (told : Query (table (declared k.judgments) (claims K)) B → Prop) : Cut (Answers k C told) := by
  intro Γ Δ δ hs hs' j derived given
  have page (q) : Answers k C told q ↔ _ := (answers_iff q).trans
    ((derivesWith_split (inferences k) C (equality.instances (declared k.judgments) ⊔ Told told)
      (ofClaims_of_fits fit) q).symm.trans ((pageOf k).derivesBy_iff C q).symm)
  exact (page _).mpr ((pageOf k).derivesBy_cut ((Laws.Stable.instances equality_stable).sup (told_stable told)) δ
    ((page _).mp derived) fun h mem => (page _).mp (given h mem))

variable (accepted : (readings k).isOk = true)
include accepted

set_option smartUnfolding false in
/-- **The answers are closed under the inferences of the text**, as they are read. -/
theorem answers_closed {r : Reading k} (mem : r ∈ found k) : r.Holds B C (Answers k C told) :=
  ((closed_iff_readings (readings_found accepted) B C _).mp
    (derivesWith_closed (reconstructed k) B C (EqualityLaw ⊔ Told told)).1).2 r mem

set_option smartUnfolding false in
/-- A text answers what is assumed. -/
theorem answers_assumed {Γ : List (Ty K V)} {hs : Facts (table (declared k.judgments) (claims K)) B Γ} {j}
    (mem : j ∈ hs) : Answers k C told ⟨Γ, hs, j⟩ :=
  ((closed_iff_readings (readings_found accepted) B C _).mp
    (derivesWith_closed (reconstructed k) B C (EqualityLaw ⊔ Told told)).1).1 mem

set_option smartUnfolding false in
/-- **What a text is told, it answers**, under all hypotheses among which are those of the sequent. -/
theorem answers_told {q : Query (table (declared k.judgments) (claims K)) B} (it : told q)
    (hs : Facts (table (declared k.judgments) (claims K)) B q.context) (given : ∀ h ∈ q.hypotheses, h ∈ hs) :
    Answers k C told ⟨q.context, hs, q.conclusion⟩ := by
  have uses := ((Instances.holds_sup _ _ _).mp
    (derivesWith_closed (reconstructed k) B C (EqualityLaw ⊔ Told told)).2).2
  refine cast (congrArg (fun j => Answers k C told ⟨q.context, hs, j⟩) (moved_unit q.conclusion))
    (uses _ _ (.use it (unit B) hs) fun p mem => ?_)
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
  exact cast (congrArg (fun j => Answers k C told ⟨q.context, hs, j⟩) (moved_unit h).symm)
    (answers_assumed accepted (given h there))

omit accepted in
set_option smartUnfolding false in
/-- A text that is told more answers no less. -/
theorem answers_mono {more : Query (table (declared k.judgments) (claims K)) B → Prop} (all : ∀ q, told q → more q)
    {q : Query (table (declared k.judgments) (claims K)) B} (answered : Answers k C told q) : Answers k C more q := by
  have less : Told told ≤ Told more := fun _ _ use => by
    obtain ⟨it, δ, hs⟩ := use
    exact .use (all _ it) δ hs
  exact DerivesWith.mono _ _ _ (sup_le_sup le_rfl less) answered

omit accepted in
set_option smartUnfolding false in
/-- **What a text derives from lines, it answers when it is told them.** -/
theorem answers_of_lines {A : ClosedJudgment (table (declared k.judgments) (claims K)) B → Prop}
    {q : Query (table (declared k.judgments) (claims K)) B}
    (derived : DerivesWith (reconstructed k) B C (EqualityLaw ⊔ Lines A) q) : Answers k C (closedSequents A) q :=
  fun D closed further =>
    have ⟨laws, told⟩ := (Instances.holds_sup _ _ _).mp further
    derived D closed ((Instances.holds_sup _ _ _).mpr ⟨laws, lines_told told⟩)
end Answers

/-! ## What follows from the lines of a logic -/

section Definitions
variable (E : Embedding h d k) (defs : List (Scheme K ParametricDecode.Rule)) {V : Type} {B : Frame (objects k V)}

/-- **The definitions `defs` hold in the set `D` in both directions**, besides the logic, the laws of equality and the
lines `A` of the logic. -/
abbrev _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyImports.Embedding.DefinitionsHold
    (A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop)
    (D : Query (table (declared k.judgments) (claims K)) B → Prop) : Prop :=
  E.logic.DefinitionsHold E.declared (pageOf (withRules k defs)) (equality.instances (declared k.judgments) ⊔
    Lines fun j => ∃ i, A i ∧ (E.declared.withTests (claims K)).judgment i = j) D

/-- **The sequent `q` follows from the lines `A` of the logic**: it belongs to every set in which the definitions
hold. -/
abbrev _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyImports.Embedding.Follows
    (A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop)
    (q : Query (table (declared k.judgments) (claims K)) B) : Prop :=
  E.logic.Follows E.declared (pageOf (withRules k defs)) (equality.instances (declared k.judgments) ⊔
    Lines fun j => ∃ i, A i ∧ (E.declared.withTests (claims K)).judgment i = j) q

/-- The definitions hold in the set of what follows. -/
theorem _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyImports.Embedding.definitionsHold_follows
    (A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop) :
    E.DefinitionsHold defs A (E.Follows defs A) :=
  E.logic.definitionsHold_follows _ _ _

variable {E defs} {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
  {D : Query (table (declared k.judgments) (claims K)) B → Prop} (hold : E.DefinitionsHold defs A D)
include hold

set_option smartUnfolding false in
/-- A set in which the definitions hold has the laws of equality. -/
theorem definitions_equality : FamilyFormation.Equality (js := k.judgments) D :=
  (FamilyFormation.equality_iff _).mp (cast (congrArg (fun I : Instances (table (declared k.judgments) (claims K)) B =>
    I.Holds D) equality_instances.symm) ((Instances.holds_sup _ _ _).mp hold.further).1)

variable (fit : fits (withRules k defs) = true) (accepted : (readings (withRules k defs)).isOk = true)
  [DecidableEq V] (C : GuardedPremises.Interpretation B)
include fit accepted

set_option smartUnfolding false in
/-- A definition as it is read, from its premises to its conclusion. -/
theorem definition_holds {r : Reading (withRules k defs)} (mem : r ∈ found (withRules k defs)) : r.Holds B C D := by
  have closed := (closedOf_split (inferences (withRules k defs)) C (ofClaims_of_fits fit) _).mp
    (((pageOf (withRules k defs)).closed_logic B C D).mpr hold.defined)
  exact ((closed_iff_readings (readings_found accepted) B C D).mp closed).2 r mem

set_option smartUnfolding false in
/-- **A definition as it is read, from its conclusion to its premises.** -/
theorem definition_unfolds {r : Reading (withRules k defs)} (mem : r ∈ found (withRules k defs)) : r.Unfolds B C D := by
  obtain ⟨s, rfl⟩ := (reading_mem (readings_found accepted) r).mp mem
  intro Ω σ θ hs concluded p asked
  have premises := ((pageOf (withRules k defs)).requires_logic C (D := D) s σ θ hs).mpr
    (hold.unfolded s σ θ hs concluded)
  exact premises p ((split_perm (ofClaims_of_fits fit) s).mem_iff.mpr asked)
end Definitions

/-! ## Definitions add nothing -/

section Definitional
variable {F : FormerPlaces K} {E : Embedding h d k} {levels : List Nat} {defs : List (Scheme K ParametricDecode.Rule)}
  {V : Type} {B : Frame (objects k V)}

set_option smartUnfolding false in
/-- A page without inferences: everything is closed under it that contains its hypotheses. -/
theorem closed_without {D : Query (table (declared k.judgments) (claims K)) B → Prop}
    (assumed : ∀ {Γ : List (Ty K V)} {hs : Facts (table (declared k.judgments) (claims K)) B Γ} {j},
      j ∈ hs → D ⟨Γ, hs, j⟩) : (pageOf (withRules k [])).Closed B D :=
  ⟨fun mem => assumed mem, fun s => s.position.elim0⟩

set_option smartUnfolding false in
/-- **The definitions add nothing to the logic**: a sequent of the logic that follows from the lines is derived by the
logic from them. -/
theorem Introducing.derived_of_follows [DecidableEq V] {ds : List (Reading (withRules k defs))}
    (definitions : Introducing F E levels ds)
    {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
    (C₀ : GuardedPremises.Interpretation B) {q : Query (table (weakened h (declared d.judgments)) (claims K)) B}
    (follows : E.Follows defs A ((E.declared.withTests (claims K)).sequent q)) :
    DerivesWith E.logic.logic B C₀ (equality.instances _ ⊔ Lines A) q := by
  obtain ⟨closed, further⟩ := derivesWith_closed E.logic.logic B C₀ (equality.instances _ ⊔ Lines A)
  obtain ⟨instances, lines⟩ := (Instances.holds_sup _ _ _).mp further
  refine Page.told_adds_nothing (X := equationsOf k) (silent := fun _ => False) (N := pageOf (withRules k defs))
    (T := fun p => p = (E.declared.withTests (claims K)).sequent q)
    (definitions.introduces B) (E.logic.derivesWith_cuts C₀ equality_stable A)
    ((E.logic.closed_logic B C₀ _).mp closed) equality_stable instances equality_of_operations
    ⟨fun _ => id, fun _ _ _ => id, fun _ _ _ => id⟩ (fun _ _ _ => id) (fun _ => False.elim) (pageOf (withRules k []))
    (fun s => s.position.elim0) lines C₀ (fun _ same => same ▸ follows) (I := fun _ _ => False) (fun no => no.elim)
    id ?_
  intro D closed further
  exact told_itself closed.hypothesis
    ((Instances.holds_sup _ _ _).mp ((Instances.holds_sup _ _ _).mp further).2).2 rfl
end Definitional

/-! ## A kernel with a file -/

section Kernel
variable {F : FormerPlaces K} {E : Embedding h d k} {levels : List Nat} {defs : List (Scheme K ParametricDecode.Rule)}
  {T : DefinitionCode} {V : Type} [DecidableEq V] {B : Frame (objects k V)}
  {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
  {D : Query (table (declared k.judgments) (claims K)) B → Prop}

section Extra
variable {extra rules : List (Scheme K ParametricDecode.Rule)} {forms : List (EqualityForm (.ofList k.constructors))}
  (kernel : Kernel F E levels defs T extra rules forms)
include kernel

omit [DecidableEq V] in
set_option smartUnfolding false in
/-- The inferences of a kernel are derivable from those of its logic, the laws of equality, the further inferences and
the definitions. -/
theorem Kernel.derivable (s : (pageOf (withRules k rules)).Site) :
    (E.logic.definitionsWith (equationsOf k) E.declared (pageOf (withRules k extra)).proving
      (pageOf (withRules k defs)).proving).DerivesInference newOnes ((pageOf (withRules k rules)).frame s)
        ((pageOf (withRules k rules)).proving.asks s) ((pageOf (withRules k rules)).proving.conclusion s) := by
  have coded : ∀ c ∈ equationLaws F E forms, ∃ x Y L, codeLaw F E (equationsOf k) x Y L = c := by
    intro c mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨x, _, _, rfl⟩
  have mem := (reading_mem (readings_found kernel.accepted) s.reading).mpr ⟨s, rfl⟩
  obtain ⟨p, passes⟩ := kernel.derived s.reading mem
  exact kernel.defines.derivable (readings_found kernel.logic_accepted) (readings_found kernel.extra_accepted)
    (equationsOf k) coded (is := rules) s.reading (names_distinct (readings_found kernel.accepted) mem) p
    ((congrArg (fun T => derivesClause T (codeProved (d := k) (js := k.judgments) (is := rules) F s.reading) p)
      kernel.table_eq).trans passes)

omit [DecidableEq V] in
set_option smartUnfolding false in
/-- **Every set in which the definitions hold, and which is closed under the further inferences of the table, is closed
under the inferences of the kernel.** -/
theorem Kernel.closed_with (hold : E.DefinitionsHold defs A D) (also : (pageOf (withRules k extra)).Closed B D) :
    (pageOf (withRules k rules)).Closed B D := by
  refine JudgmentsWithProofs.Page.DefinitionsHold.closed (X := equationsOf k) hold ?_ also (pageOf (withRules k rules))
    kernel.derivable
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ given
  exact ((Instances.holds_sup _ _ _).mp hold.further).1 _ _ (.mk hs (equality_of_operations law)) given

set_option smartUnfolding false in
/-- **What a kernel answers belongs to every such set**, if everything that it is told belongs to it. -/
theorem Kernel.member (hold : E.DefinitionsHold defs A D) (also : (pageOf (withRules k extra)).Closed B D)
    {told : Query (table (declared k.judgments) (claims K)) B → Prop} (known : ∀ q, told q → D q)
    {C : GuardedPremises.Interpretation B} {q : Query (table (declared k.judgments) (claims K)) B}
    (answered : Answers (withRules k rules) C told q) : D q :=
  derivesWith_split_of (inferences (withRules k rules)) C ((answers_iff (k := withRules k rules) q).mp answered) D
    (((pageOf (withRules k rules)).closed_logic B C D).mpr (kernel.closed_with hold also))
    ((Instances.holds_sup _ _ _).mpr ⟨((Instances.holds_sup _ _ _).mp hold.further).1, told_holds hold.cuts known⟩)
end Extra

variable {rules : List (Scheme K ParametricDecode.Rule)} {forms : List (EqualityForm (.ofList k.constructors))}
  (kernel : Kernel F E levels defs T [] rules forms)
include kernel

omit [DecidableEq V] in
/-- **Every set in which the definitions hold is closed under a kernel without further inferences.** -/
theorem Kernel.closed (hold : E.DefinitionsHold defs A D) : (pageOf (withRules k rules)).Closed B D :=
  kernel.closed_with hold (closed_without hold.defined.hypothesis)

set_option smartUnfolding false in
/-- **An inference of the kernel, as it is read, holds in every set in which the definitions hold.** So an inference
that fails in one of these sets has no derivation. -/
theorem Kernel.holds (hold : E.DefinitionsHold defs A D) (fit : fits (withRules k rules) = true)
    (C : GuardedPremises.Interpretation B) {r : Reading (withRules k rules)} (mem : r ∈ found (withRules k rules)) :
    r.Holds B C D :=
  ((closed_iff_readings (readings_found kernel.accepted) B C D).mp ((closedOf_split (inferences (withRules k rules)) C
    (ofClaims_of_fits fit) _).mp (((pageOf (withRules k rules)).closed_logic B C D).mpr (kernel.closed hold)))).2 r mem

/-- **What a kernel answers follows from the lines of its logic**, if everything that it is told does. So another order
of computation, or a further inference, needs new derivations and nothing else. -/
theorem Kernel.follows {told : Query (table (declared k.judgments) (claims K)) B → Prop}
    (known : ∀ q, told q → E.Follows defs A q) {C : GuardedPremises.Interpretation B}
    {q : Query (table (declared k.judgments) (claims K)) B} (answered : Answers (withRules k rules) C told q) :
    E.Follows defs A q := fun _ hold =>
  kernel.member hold (closed_without hold.defined.hypothesis) (fun q it => known q it _ hold) answered

/-- **A kernel adds nothing to its logic, whatever it is told that follows from the logic.** `A` are lines of the logic,
and `told` are the sequents that the kernel is told. -/
theorem Kernel.adds_nothing {told : Query (table (declared k.judgments) (claims K)) B → Prop}
    (known : ∀ q, told q → E.Follows defs A q) {C : GuardedPremises.Interpretation B}
    (C₀ : GuardedPremises.Interpretation B) {q : Query (table (weakened h (declared d.judgments)) (claims K)) B}
    (answered : Answers (withRules k rules) C told ((E.declared.withTests (claims K)).sequent q)) :
    DerivesWith E.logic.logic B C₀ (equality.instances _ ⊔ Lines A) q :=
  kernel.defines.derived_of_follows C₀ (kernel.follows known answered)
end Kernel

/-! ## In the vocabulary of the logic -/

section Vocabulary
variable (E : Embedding h d k) {V : Type} {B₀ : Frame (objects d V)}

/-- A judgment of the logic with the sorts and operations of the kernel. -/
abbrev inKernel {Γ : List (Ty H V)} (j : HypotheticalJudgments.JudgmentAt (SortInstantiation.arities
      (CollectionSplices.extend (.ofList d.constructors)) (table (declared d.judgments) (claims H)) V) B₀ Γ) :
    HypotheticalJudgments.JudgmentAt (SortInstantiation.arities (CollectionSplices.extend (.ofList k.constructors))
      (table (weakened h (declared d.judgments)) (claims K)) V) (movedFrame E.withSplices B₀) (Γ.map (Ty.weaken h)) :=
  enlarged E.withSplices (both h (declared d.judgments) (claims H)) j

/-- **A sequent of the logic on the kernel's page.** -/
def kernelSequent (q : Query (table (declared d.judgments) (claims H)) B₀) :
    Query (table (declared k.judgments) (claims K)) (movedFrame E.withSplices B₀) :=
  (E.declared.withTests (claims K)).sequent
    ⟨q.context.map (Ty.weaken h), q.hypotheses.map (inKernel E), inKernel E q.conclusion⟩

/-- Lines of the logic with the sorts and operations of the kernel. -/
abbrev kernelLines (A₀ : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop) :
    ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) (movedFrame E.withSplices B₀) → Prop :=
  fun j => ∃ i, A₀ i ∧ inKernel E i = j

variable {E} {A₀ : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop} [DecidableEq V]
  (fit : fits d = true)
include fit

set_option smartUnfolding false in
/-- The page of a text derives what the text derives. -/
theorem derived_iff (C₀ : GuardedPremises.Interpretation B₀) (q : Query (table (declared d.judgments) (claims H)) B₀) :
    DerivesWith (pageOf d).logic B₀ C₀ (equality.instances _ ⊔ Lines A₀) q ↔
      DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) q :=
  (derivesWith_split (inferences d) C₀ _ (ofClaims_of_fits fit) q).trans
    (iff_of_eq (congrArg (fun I => DerivesWith (inferences d) B₀ C₀ (I ⊔ Lines A₀) q) equality_instances.symm))

set_option smartUnfolding false in
/-- **What the logic derives from the lines, follows from them.** -/
theorem follows_of_derived {defs : List (Scheme K ParametricDecode.Rule)} (C₀ : GuardedPremises.Interpretation B₀)
    {q : Query (table (declared d.judgments) (claims H)) B₀}
    (derived : DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) q) :
    E.Follows defs (kernelLines E A₀) (kernelSequent E q) := by
  intro D hold
  obtain ⟨C⟩ := exists_interpretation (movedFrame E.withSplices B₀)
  obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ _).mp hold.further
  have image := image_enlarged E.withSplices (decl := declared d.judgments) (tests := claims H) q.hypotheses
    q.conclusion
  refine Along.derivesWith_along (carries_into E.withSplices B₀ (pageOf d)) (C' := C)
    (I' := equality.instances _ ⊔ Lines (kernelLines E A₀)) (fun D' holds => ?_) image
    ((derived_iff fit C₀ q).mpr derived) (fun q => D ((E.declared.withTests (claims K)).sequent q))
    ((E.logic.closed_logic _ C _).mpr (E.logic.closed_within E.declared hold.logic))
    ((Instances.holds_sup _ _ _).mpr
      ⟨E.declared.laws_sequent laws, E.declared.lines_sequent (fun j line => ⟨j, line, rfl⟩) lines⟩)
  obtain ⟨first, second⟩ := (Instances.holds_sup _ _ _).mp holds
  refine (Instances.holds_sup _ _ _).mpr ⟨Along.holds_pulled (Along.equality_along (fun _ _ => rfl)
    (Translation.strict_uniform _)) D' first, Along.lines_pulled (fun j line => ?_) D' second⟩
  exact ⟨_, ⟨j, line, rfl⟩, tree_enlarged E.withSplices j⟩

variable {F : FormerPlaces K} {levels : List Nat} {defs : List (Scheme K ParametricDecode.Rule)}
  (r : Retraction h V) (given : Replacements E.withSplices r B₀)
include given

set_option smartUnfolding false in
/-- **A sequent of the logic follows from the lines exactly if the logic derives it from them.** -/
theorem Introducing.follows_iff_derived {ds : List (Reading (withRules k defs))}
    (definitions : Introducing F E levels ds) (C₀ : GuardedPremises.Interpretation B₀)
    (q : Query (table (declared d.judgments) (claims H)) B₀) : E.Follows defs (kernelLines E A₀) (kernelSequent E q) ↔
      DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) q := by
  refine ⟨fun follows => ?_, follows_of_derived fit C₀⟩
  obtain ⟨C⟩ := exists_interpretation (movedFrame E.withSplices B₀)
  have image := image_restored E.withSplices r given
    (image_enlarged E.withSplices (decl := declared d.judgments) (tests := claims H) q.hypotheses q.conclusion)
  refine (derived_iff fit C₀ q).mp (Along.derivesWith_along (carries_back E.withSplices r given (pageOf d))
    (fun D holds => ?_) image (definitions.derived_of_follows C follows))
  obtain ⟨first, second⟩ := (Instances.holds_sup _ _ _).mp holds
  refine (Instances.holds_sup _ _ _).mpr ⟨Along.holds_pulled (Along.equality_along (fun _ _ => rfl)
    (Translation.partial_uniform _ _)) D first, Along.lines_pulled (fun j line => ?_) D second⟩
  obtain ⟨i, there, rfl⟩ := line
  exact ⟨i, there, ((congrArg _ (tree_enlarged E.withSplices i)).trans
    (judgment_restored E.withSplices r given (tree i))).symm⟩

set_option smartUnfolding false in
/-- **What a kernel answers holds in its logic.** `A₀` are the lines of the logic, and everything that the kernel is
told follows from them. If the kernel's text answers a sequent of the logic, then the logic derives it from `A₀`. -/
theorem Kernel.answered {T : DefinitionCode} {rules : List (Scheme K ParametricDecode.Rule)}
    {forms : List (EqualityForm (.ofList k.constructors))} (kernel : Kernel F E levels defs T [] rules forms)
    {told : Query (table (declared k.judgments) (claims K)) (movedFrame E.withSplices B₀) → Prop}
    (known : ∀ q, told q → E.Follows defs (kernelLines E A₀) q)
    {C : GuardedPremises.Interpretation (movedFrame E.withSplices B₀)} (C₀ : GuardedPremises.Interpretation B₀)
    {q : Query (table (declared d.judgments) (claims H)) B₀}
    (answered : Answers (withRules k rules) C told (kernelSequent E q)) :
    DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) q :=
  (kernel.defines.follows_iff_derived fit r given C₀ q).mp (kernel.follows known answered)
end Vocabulary

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
