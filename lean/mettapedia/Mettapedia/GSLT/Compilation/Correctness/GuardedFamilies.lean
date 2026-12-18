module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
public import Mettapedia.GSLT.Compilation.Correctness.GuardedPremises

/-!
# Scoped firings of typed declaration families

A formation belongs to its source position. A firing supplies its sort
and contextual assignments and takes the caller's hypotheses. The
resulting program uses a checked test for a freshness premise and
scoped calls for the premises of an iteration. A carrier whose members
are unavailable supplies no firing. No negative judgment follows.

Elaboration happens once: `ElaboratedFamily` captures an explicit family
of already-elaborated guarded rules, and `selectedOf` / `programOf` /
`DerivesOf` run all guarded-premise semantics on that single engine.
The `Declarations`-based entry (`selected`, `program`, `Derives`) is
literally the specialization at `reconstructed d`.

The source semantics is closure under the inferences at *all* formed
sites. The target semantics is the least model of the calls, equivalently
the finite executions of the machine. The trace names each visited
site and both substitutions. A hypothesis citation records its position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations arities frame)
open HypotheticalJudgments (Sequent JudgmentAt)
open GuardedPremises (Query Facts Test Code Requires Holds supply unit empty)
open SortInstantiation (atContext under)
open Hosting.Premises

variable {H : Sorts} {V : Type}

/-! ### Explicit already-elaborated rule families (`ElaboratedFamily`, `programOf`, `DerivesOf`) -/

/-- An explicit family of already-elaborated guarded inference rules over constructor schemes `cs`
(extended with collection splices) and relation schemes `rs`. -/
structure ElaboratedFamily {H : Sorts} (cs : Schemes H Constructor) (rs : Schemes H Relation) where
  Site : Type
  Parameters : Site → Type
  frame : (s : Site) → Frame (Constructor.signature (CollectionSplices.extend cs) (Parameters s))
  premises : (s : Site) →
    List (ParametricSource.Condition (CollectionSplices.extend cs) rs (frame s) [])
  conclusion : (s : Site) →
    JudgmentAt (SortInstantiation.arities (CollectionSplices.extend cs) rs (Parameters s)) (frame s) []

section Elaborated

variable {cs : Schemes H Constructor} {rs : Schemes H Relation}
  (F : ElaboratedFamily cs rs)
  (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))

abbrev ArgumentsOf (s : F.Site) := F.Parameters s → Ty H V

abbrev AssignmentOf (Ω : List (Ty H V)) (s : F.Site) (σ : ArgumentsOf F (V := V) s) :=
  OpenAssignment ((SortInstantiation.change (CollectionSplices.extend cs) rs σ).frame
    (F.frame s)).arity B.arity Ω

inductive CitationOf where
  | hypothesis (index : Nat)
  | rule (s : F.Site) (Ω : List (Ty H V)) (σ : ArgumentsOf F (V := V) s)
      (θ : AssignmentOf F B Ω s σ)

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

inductive EntryOf (allow : F.Site → List (Ty H V) → Prop) :
    Query rs B → CitationOf F B → Code rs B → Prop where
  | hypothesis (Γ : List (Ty H V)) (hs : Facts rs B Γ) (index : Fin hs.length) :
      EntryOf allow ⟨Γ,hs,hs.get index⟩ (.hypothesis index.val) (.yield ())
  | rule (s : F.Site) (Ω : List (Ty H V)) (selected : allow s Ω)
      (σ : ArgumentsOf F (V := V) s) (θ : AssignmentOf F B Ω s σ)
      (hs : Facts rs B Ω) (b : Code rs B)
      (ready : GuardedPremises.compile C σ θ (F.premises s) hs = some b) :
      EntryOf allow ⟨Ω,hs,supply θ (unit B) (empty B) (atContext σ (F.conclusion s))⟩ (.rule s Ω σ θ) b

abbrev selectedOf (allow : F.Site → List (Ty H V) → Prop) :
    CallReturn.Program (Query rs B) Unit (Test B) (CitationOf F B) where
  entry := EntryOf F B C allow
  holds := Test.holds

abbrev programOf := selectedOf F B C (fun _ _ => True)

section SelectionOf

variable (allow : F.Site → List (Ty H V) → Prop)

structure ClosedOf (D : Query rs B → Prop) : Prop where
  hypothesis : ∀ {Γ} {hs : Facts rs B Γ} {j}, j ∈ hs → D ⟨Γ,hs,j⟩
  rule : ∀ (s : F.Site) (Ω : List (Ty H V)), allow s Ω →
    ∀ (σ : ArgumentsOf F (V := V) s) (θ : AssignmentOf F B Ω s σ) (hs : Facts rs B Ω),
      (∀ p ∈ F.premises s, Requires C σ θ D p (unit B) (empty B) hs) →
        D ⟨Ω,hs,supply θ (unit B) (empty B) (atContext σ (F.conclusion s))⟩

def DerivesWithinOf (q : Query rs B) : Prop := ∀ D, ClosedOf F B C allow D → D q

theorem closedOf_iff (D : Query rs B → Prop) :
    ClosedOf F B C allow D ↔
      (selectedOf F B C allow).consequence (fun q _ => D q) ≤ (fun q _ => D q) := by
  constructor
  · rintro src s ⟨⟩ ⟨r,b,entry,enabled⟩
    cases entry with
    | hypothesis Γ hs index => exact src.hypothesis (List.get_mem hs index)
    | rule site Ω issued σ θ hs b ready =>
      exact src.rule site Ω issued σ θ hs
        ((GuardedPremises.compile_iff C σ θ D (F.premises site) hs).mp ⟨b,ready,enabled⟩)
  · intro step
    constructor
    · intro Γ hs j mem
      obtain ⟨index,rfl⟩ := List.mem_iff_get.mp mem
      exact step _ () ⟨_,_,.hypothesis Γ hs index,rfl⟩
    · intro site Ω issued σ θ hs all
      obtain ⟨b,hb,enabled⟩ := (GuardedPremises.compile_iff C σ θ D (F.premises site) hs).mpr all
      exact step _ () ⟨_,_,.rule site Ω issued σ θ hs b hb,enabled⟩

theorem selectedOf_iff (q : Query rs B) :
    (selectedOf F B C allow).leastModel q () ↔ DerivesWithinOf F B C allow q := by
  constructor
  · intro h D closed
    exact (selectedOf F B C allow).leastModel_le ((closedOf_iff F B C allow D).mp closed) q () h
  · intro h
    apply h (fun q => (selectedOf F B C allow).leastModel q ())
    rw [closedOf_iff]
    change (selectedOf F B C allow).consequence (selectedOf F B C allow).leastModel ≤
      (selectedOf F B C allow).leastModel
    exact (selectedOf F B C allow).consequence_leastModel.le

theorem selectedOf_execution_iff (q : Query rs B) :
    (∃ tr, CallReturn.Evaluation (selectedOf F B C allow) (.call q) () tr) ↔
      DerivesWithinOf F B C allow q :=
  ((selectedOf F B C allow).leastModel_iff_derivable q ()).symm.trans (selectedOf_iff F B C allow q)

theorem closedOf_derives : ClosedOf F B C allow (DerivesWithinOf F B C allow) := by
  have e : DerivesWithinOf F B C allow = fun q => (selectedOf F B C allow).leastModel q () :=
    funext fun q => propext (selectedOf_iff F B C allow q).symm
  rw [e,closedOf_iff]
  change (selectedOf F B C allow).consequence (selectedOf F B C allow).leastModel ≤
    (selectedOf F B C allow).leastModel
  exact (selectedOf F B C allow).consequence_leastModel.le

end SelectionOf

def DerivesOf := DerivesWithinOf F B C (fun _ _ => True)

theorem transformOf_iff (q : Query rs B) :
    (programOf F B C).leastModel q () ↔ DerivesOf F B C q :=
  selectedOf_iff F B C (fun _ _ => True) q

theorem executionOf_iff (q : Query rs B) :
    (∃ tr, CallReturn.Evaluation (programOf F B C) (.call q) () tr) ↔ DerivesOf F B C q :=
  selectedOf_execution_iff F B C (fun _ _ => True) q

end Elaborated

/-! ### Specialization to `Declarations` via `reconstructed d` -/

/-- The elaborated rule family obtained from `ParametricDecode.Declarations` by validating every
`Site d`. `FamilyFormation.program d` is definitionally `programOf (reconstructed d)`. -/
abbrev reconstructed (d : Declarations H) :
    ElaboratedFamily (.ofList d.constructors) (relations d) where
  Site := Site d
  Parameters s := Variables d s.position
  frame s := frame (Scope d s.position s.arguments)
  premises s := s.body.1
  conclusion s := s.body.2

variable (d : Declarations H) (B : Frame (objects d V))

abbrev ArgumentsAt (i : Position d) := Variables d i → Ty H V
abbrev AssignmentAt (Ω : List (Ty H V)) (i : Position d) (ts : Arguments d i)
    (σ : ArgumentsAt d (V := V) i) :=
  OpenAssignment ((SortInstantiation.change (constructors d) (relations d) σ).frame
    (frame (Scope d i ts))).arity B.arity Ω

abbrev Citation := CitationOf (reconstructed d) B

abbrev Request := Query (relations d) B
abbrev Context := Facts (relations d) B
abbrev Command := Code (relations d) B

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

abbrev Entry (allow : Site d → List (Ty H V) → Prop) :=
  EntryOf (reconstructed d) B C allow

abbrev selected (allow : Site d → List (Ty H V) → Prop) :=
  selectedOf (reconstructed d) B C allow

abbrev program := programOf (reconstructed d) B C

section Selection

variable (allow : Site d → List (Ty H V) → Prop)

/-- A predicate closed under the source inferences, with the sort and
term formation witnesses explicit. There is one common assignment
across the conclusion and all the premises. -/
structure Closed (D : Request d B → Prop) : Prop where
  hypothesis : ∀ {Γ} {hs : Context d B Γ} {j}, j ∈ hs → D ⟨Γ,hs,j⟩
  rule : ∀ (i : Position d) (ts : Arguments d i) (body : Body d i ts)
    (formed : Formed d i ts body) (Ω : List (Ty H V)),
    allow ⟨i,ts,body,(validate_iff d i ts body).mpr formed⟩ Ω →
    ∀ (σ : ArgumentsAt d (V := V) i) (θ : AssignmentAt d B Ω i ts σ)
      (hs : Context d B Ω),
      (∀ p ∈ body.1, Requires C σ θ D p (unit B) (empty B) hs) →
        D ⟨Ω,hs,supply θ (unit B) (empty B) (atContext σ body.2)⟩

theorem closed_iff_closedOf (D : Request d B → Prop) :
    Closed d B C allow D ↔ ClosedOf (reconstructed d) B C allow D := by
  constructor
  · intro h
    exact ⟨h.hypothesis, fun site Ω issued σ θ hs all =>
      h.rule site.position site.arguments site.body ((validate_iff d _ _ _).mp site.checked)
        Ω issued σ θ hs all⟩
  · intro h
    exact ⟨h.hypothesis, fun i ts body formed Ω issued σ θ hs all =>
      h.rule ⟨i,ts,body,(validate_iff d i ts body).mpr formed⟩ Ω issued σ θ hs all⟩

abbrev DerivesWithin := DerivesWithinOf (reconstructed d) B C allow

theorem closed_iff (D : Request d B → Prop) :
    Closed d B C allow D ↔ (selected d B C allow).consequence (fun q _ => D q) ≤ (fun q _ => D q) :=
  (closed_iff_closedOf d B C allow D).trans (closedOf_iff (reconstructed d) B C allow D)

theorem selected_iff (s : Request d B) :
    (selected d B C allow).leastModel s () ↔ DerivesWithin d B C allow s :=
  selectedOf_iff (reconstructed d) B C allow s

theorem selected_execution_iff (s : Request d B) :
    (∃ tr, CallReturn.Evaluation (selected d B C allow) (.call s) () tr) ↔ DerivesWithin d B C allow s :=
  selectedOf_execution_iff (reconstructed d) B C allow s

theorem closed_derives : Closed d B C allow (DerivesWithin d B C allow) :=
  (closed_iff_closedOf d B C allow _).mpr (closedOf_derives (reconstructed d) B C allow)

end Selection

/-- In the absence of a restriction the source ranges over every
well-formed specialization in every ambient context. -/
abbrev Derives := DerivesOf (reconstructed d) B C

theorem transform_iff (s : Request d B) :
    (program d B C).leastModel s () ↔ Derives d B C s :=
  transformOf_iff (reconstructed d) B C s

theorem execution_iff (s : Request d B) :
    (∃ tr, CallReturn.Evaluation (program d B C) (.call s) () tr) ↔ Derives d B C s :=
  executionOf_iff (reconstructed d) B C s

theorem compile_correct :
    (Admissible d ↔ Function.Surjective (Site.position (d := d))) ∧
    ∀ s, (∃ tr, CallReturn.Evaluation (program d B C) (.call s) () tr) ↔ Derives d B C s :=
  ⟨admissible_iff d,execution_iff d B C⟩

/-- An ordinary proof still works if rules are available at the empty
telescope. No other restrictions on the available contexts are needed. -/
theorem of_sequents {allow : Site d → List (Ty H V) → Prop}
    (admit : ∀ site, allow site []) {s : Request d B} (h : Sequents.Derives d B s) :
    (selected d B C allow).leastModel s () := by
  induction h with
  | hypothesis member =>
    rw [← CallReturn.Program.consequence_leastModel]
    obtain ⟨index,rfl⟩ := List.mem_iff_get.mp member
    exact ⟨_,_,.hypothesis _ _ index,rfl⟩
  | rule i ts body formed σ θ hs _ ih =>
    let site : Site d := ⟨i,ts,_,(validate_iff d i ts _).mpr formed⟩
    let D := fun q => (selected d B C allow).leastModel q ()
    obtain ⟨b,hb,ok⟩ := (GuardedPremises.ordinary C σ D θ body.1 hs).mpr ih
    rw [← CallReturn.Program.consequence_leastModel]
    have entry := EntryOf.rule (F := reconstructed d) (B := B) (C := C) (allow := allow) site []
      (admit site) σ (OpenAssignment.ofClosed θ []) hs b hb
    dsimp only [reconstructed,site,ParametricSource.claims] at entry
    rw [GuardedPremises.empty_id, GuardedPremises.supply_id] at entry
    exact ⟨_,_,entry,ok⟩

/-- Agreement on the earlier domain. Restrict rule conclusions to the
empty telescope and suppose every checked premise is a sequent. The
unrestricted program also admits declarations applied under binders. -/
theorem ordinary_iff (plain : Function.Surjective (Sequents.Site.origin (d := d)))
    (s : Request d B) :
    (selected d B C (fun _ Ω => Ω = [])).leastModel s () ↔
      (((Sequents.program d).instances V).sequents.firings (fun q (_ : Unit) => Sequent.encode q)).calls.leastModel
        s () := by
  rw [Sequents.transform_iff]
  let P := selected d B C (fun _ Ω => Ω = [])
  refine ⟨fun h => P.leastModel_le (answers := fun q _ => Sequents.Derives d B q) ?_ s () h,
    of_sequents d B C (allow := fun _ Ω => Ω = []) (fun _ => rfl)⟩
  rintro q ⟨⟩ ⟨id,b,entry,ok⟩
  cases entry with
  | hypothesis Γ hs index => exact .hypothesis (List.get_mem hs index)
  | rule site Ω root σ θ hs b ready =>
    change Ω = [] at root
    subst Ω
    obtain ⟨⟨i,ts,body,ok'⟩,rfl⟩ := plain site
    have old := OpenAssignment.ofClosed_close θ
    rw [← old] at ready ⊢
    rw [GuardedPremises.empty_id, GuardedPremises.supply_id]
    refine .rule i ts body ((validate_iff d _ _ _).mp ok') σ (OpenAssignment.close θ) hs ?_
    exact (GuardedPremises.ordinary C σ (Sequents.Derives d B) _ _ _).mp ⟨_,ready,ok⟩

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.transformOf_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.compile_correct
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.ordinary_iff
