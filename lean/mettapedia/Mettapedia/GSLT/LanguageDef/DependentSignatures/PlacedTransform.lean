module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransformTemplates

/-! # Installing a finite dependent place traversal on Transform

Entry decodes the saved caller, checks its display and local formation, and
projects the hole subject. The return guard verifies the actual result family
and supplies transported subfields. The return schema constructs the outer
answer. Every nested instruction leaves its caller attached to the active row.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransform
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Binding.WireCodec (Data Codec)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep (Encoding)
open FramedTransform
open CheckedPlaceFormation
open CheckedPlacedSearch (Authority Packet rootCodec)
open StructuralConvertedPrograms (wire)
open StructuralPhaseRules (frame)

def canonical {X : Type} (e : Encoding X) (x : Expr) :=
  (e.read x).filter fun t => decide (e.store t = x)

private theorem canonical_iff {X : Type} (e : Encoding X) (x : Expr) (t : X) :
    canonical e x = some t ↔ e.store t = x := by
  constructor
  · intro h; exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2
  · rintro rfl
    exact Option.filter_eq_some_iff.mpr ⟨e.read_store t,decide_eq_true rfl⟩

private theorem canonical_store {X : Type} (e : Encoding X) (t : X) : canonical e (e.store t) = some t :=
  (canonical_iff e _ t).mpr rfl

variable {H : Type} {n : Nat} {R : Rules H} (codec : KernelAuthority.Checker.PartialCodec H Pattern)
variable (scalars : PatternCodec.ScalarCodecs) (D : StructuralConversionCode.RootDecoder R.computation)
variable (atoms : ReceiptCodecs.Symbols H D.Code) [DecidableEq H]
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (Γ : Ctx H n) (p : TypedPlace R Γ)

def project (formed : Data) (saved : Expr) : Option Expr := do
  let (A,s) ← canonical (wire codec scalars (n := n)) saved
  let l ← p.extract? s
  if p.display l = A ∧ formedAt D atoms Γ p.locals (inst0 l p.family) formed = true then
    some ((wire codec scalars).store (p.domain,l)) else none

theorem project_iff (formed : Data) (A s : Tm H n) (u : Expr) :
    project codec scalars D atoms Γ p formed ((wire codec scalars).store (A,s)) = some u ↔
      ∃ l, p.filled l = s ∧ p.display l = A ∧ formedAt D atoms Γ p.locals (inst0 l p.family) formed = true ∧
        (wire codec scalars).store (p.domain,l) = u := by
  simp only [project,canonical_store,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨l,inside,ok⟩
    split at ok
    next h => exact ⟨l,(p.extract_iff ..).mp inside,h.1,h.2,Option.some.inj ok⟩
    next => contradiction
  · rintro ⟨l,rfl,rfl,formation,rfl⟩
    exact ⟨l,p.extract_filled _,if_pos ⟨rfl,formation⟩⟩

/-- The field supplier returns only the transported values of the argument
substitution. It never reconstructs an outer result and never runs a rewrite. -/
def fieldValues (cv : Data) (saved reply : Expr) : Option (Nat → Expr) := do
  let (A,s) ← canonical (wire codec scalars (n := n)) saved
  let l ← p.extract? s
  let (d,r) ← canonical (wire codec scalars (n := p.scope)) reply
  if d = p.domain ∧ p.display l = A ∧ stableAt D atoms Γ p l r cv = true then
    some (StructuralOpenPrograms.transport codec scalars (subst0 r)) else none

omit [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] in
private theorem fields_iff (cv : Data) (A s : Tm H n) (reply : Expr) (θ : Nat → Expr) :
    fieldValues codec scalars D atoms Γ p cv ((wire codec scalars).store (A,s)) reply = some θ ↔
      ∃ l r, p.filled l = s ∧ p.display l = A ∧ (wire codec scalars).store (p.domain,r) = reply ∧
        stableAt D atoms Γ p l r cv = true ∧ StructuralOpenPrograms.transport codec scalars (subst0 r) = θ := by
  simp only [fieldValues,canonical_store,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨l,found,⟨d,r⟩,inner,ok⟩
    dsimp only at ok
    split at ok
    next valid =>
      obtain ⟨rfl,display,stable⟩ := valid
      exact ⟨l,r,(p.extract_iff ..).mp found,display,(canonical_iff ..).mp inner,stable,Option.some.inj ok⟩
    next => contradiction
  · rintro ⟨l,r,rfl,rfl,rfl,good,rfl⟩
    exact ⟨l,p.extract_filled _,(p.domain,r),canonical_store _ _,if_pos ⟨rfl,rfl,good⟩⟩

omit [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] in
private theorem returned_iff (cv : Data) (A s : Tm H n) (reply out : Expr) :
    PlacedTransformTemplates.Returned (PlacedTransformTemplates.template codec scalars p)
      (fieldValues codec scalars D atoms Γ p cv) ((wire codec scalars).store (A,s)) reply out ↔
      ∃ l r, p.filled l = s ∧ p.display l = A ∧ (wire codec scalars).store (p.domain,r) = reply ∧
        stableAt D atoms Γ p l r cv = true ∧ (wire codec scalars).store (A,p.filled r) = out := by
  constructor
  · rintro ⟨sort,subject,θ,saved,good,made⟩
    obtain ⟨l,r,matchInput,matchSort,inner,stable,rfl⟩ := (fields_iff codec scalars D atoms Γ p cv A s reply θ).mp good
    obtain ⟨sortEq,_⟩ := Expr.app.inj saved
    rw [PlacedTransformTemplates.build] at made
    rw [sortEq] at made
    exact ⟨l,r,matchInput,matchSort,inner,stable,made⟩
  · rintro ⟨l,r,ls,la,inner,stable,rfl⟩
    refine ⟨(Hosting.termEncoding codec n scalars).store A,(Hosting.termEncoding codec n scalars).store s,
      StructuralOpenPrograms.transport codec scalars (subst0 r),rfl,?_,?_⟩
    · exact (fields_iff codec scalars D atoms Γ p cv A s reply _).mpr ⟨l,r,ls,la,inner,stable,rfl⟩
    · rw [PlacedTransformTemplates.build]; rfl

def around (formation cv : Data) (child : Machine) : Machine := wrapped
  (entry (project codec scalars D atoms Γ p formation))
  (PlacedTransformTemplates.leave (PlacedTransformTemplates.template codec scalars p) (fieldValues codec scalars D atoms Γ p cv))
  child

/-- Any child machine that realizes the supplied inner semantics can be
wrapped once with two real boundary schemas. The saved caller fixes its
exact outgoing display; the checked return builds its structural target. -/
theorem around_iff (formation cv : Data) (child : Machine) (inner : Tm H p.scope → Finset (Tm H p.scope))
    (realizes : ∀ l r, Cross child ((wire codec scalars).store (p.domain,l)) ((wire codec scalars).store (p.domain,r)) ↔ r ∈ inner l)
    (A s t : Tm H n) :
    Cross (around codec scalars D atoms Γ p formation cv child) ((wire codec scalars).store (A,s)) ((wire codec scalars).store (A,t)) ↔
      t ∈ CheckedPlacedSearch.liftAt D atoms Γ p formation cv inner A s := by
  let openCall := project codec scalars D atoms Γ p formation
  let getFields := fieldValues codec scalars D atoms Γ p cv
  let template := PlacedTransformTemplates.template codec scalars p
  refine (crossing (entry openCall) (PlacedTransformTemplates.leave template getFields) child
    (fun s u => openCall s = some u) (PlacedTransformTemplates.Returned template getFields)
    (enter_iff openCall) (PlacedTransformTemplates.leave_iff template getFields) _ _).trans ?_
  rw [CheckedPlacedSearch.lift_iff]
  constructor
  · rintro ⟨u,v,openOk,path,done⟩
    obtain ⟨l,ls,la,formed,rfl⟩ := (project_iff codec scalars D atoms Γ p formation A s u).mp openOk
    obtain ⟨other,r,matchInput,_,rfl,stable,target⟩ := (returned_iff codec scalars D atoms Γ p cv A s v _).mp done
    have eq : other = l := p.filled_injective (matchInput.trans ls.symm)
    subst other
    exact ⟨l,r,ls,la,formed,(realizes l r).mp path,stable,congrArg Prod.snd ((wire codec scalars).injective target)⟩
  · rintro ⟨l,r,ls,la,formed,mem,stable,target⟩
    exact ⟨_,_,(project_iff codec scalars D atoms Γ p formation A s _).mpr ⟨l,ls,la,formed,rfl⟩,
      (realizes l r).mpr mem,(returned_iff codec scalars D atoms Γ p cv A s _ _).mpr
        ⟨l,r,ls,la,rfl,stable,congrArg (fun v => (wire codec scalars).store (A,v)) target⟩⟩


def emptyMachine : Machine := ⟨[],fun _ _ => []⟩

theorem empty_cross (x y : Expr) : ¬ Cross emptyMachine x y := by
  intro trace
  have stuck (z : Expr) : ¬ Fires emptyMachine (frame false x) z := by rintro ⟨r,absent,_⟩; cases absent
  have same := (Relation.reflTransGen_iff_eq stuck).mp trace
  simp at same

variable (E P : List (Schema H))

def rootMachine (ep : StructuralModuloPrograms.Pool D Γ (StructuralModuloPrograms.equations E))
    (rp : StructuralModuloPrograms.Pool D Γ P) : Machine :=
  ⟨StructuralPhaseModulo.program codec scalars E P,StructuralPhaseModulo.provider codec scalars D E P Γ ep rp⟩

theorem root_machine_iff (ep : StructuralModuloPrograms.Pool D Γ (StructuralModuloPrograms.equations E))
    (rp : StructuralModuloPrograms.Pool D Γ P) (A s t : Tm H n) :
    Cross (rootMachine codec scalars D Γ E P ep rp) ((wire codec scalars).store (A,s)) ((wire codec scalars).store (A,t)) ↔
      t ∈ StructuralPhaseSearch.stepSet D E P Γ A ep rp s := by
  refine (StructuralPhaseModulo.firing_path codec scalars D E P Γ ep rp _ _).symm.trans ?_
  refine (StructuralPhaseSearch.crossing codec scalars D E P Γ A ep rp s _).trans ?_
  constructor
  · rintro ⟨u,mem,same⟩
    obtain rfl : u = t := congrArg Prod.snd ((wire codec scalars).injective same)
    exact mem
  · intro mem; exact ⟨_,mem,rfl⟩

variable (names : Authority R)

/-- Installation resolves the packet's finite place names and sets up the
two boundary rules at each site. It does not inspect an input or proposed
output term. Unreadable root evidence or a denied name has no crossing. -/
def install : Packet → {k : Nat} → (Δ : Ctx H k) → Tm H k → Machine
  | .root raw,_,Δ,A => match (rootCodec D atoms E P Δ).get raw with
    | none => emptyMachine
    | some (ctx,sort,ep,rp) =>
      if FormationSensitiveChecking.ContextCode.check D (Γ := Δ) ctx && sortCheck D Δ A sort then
        rootMachine codec scalars D Δ E P ep rp else emptyMachine
  | .place i form cv child,k,Δ,_ => match names k Δ i with
    | none => emptyMachine
    | some place => around codec scalars D atoms Δ place form cv (install child (place.locals.context Δ) place.domain)

/-- Completeness and reflection for this fixed finite named nesting.
All intermediate steps are genuine singleton Transform rule firings. -/
theorem installed_iff (packet : Packet) {k : Nat} (Δ : Ctx H k) (A s t : Tm H k) :
    Cross (install codec scalars D atoms E P names packet Δ A) ((wire codec scalars).store (A,s)) ((wire codec scalars).store (A,t)) ↔
      t ∈ CheckedPlacedSearch.run D atoms E P names packet Δ A s := by
  induction packet generalizing k with
  | root raw =>
    cases read : (rootCodec D atoms E P Δ).get raw with
    | none => simp [install,CheckedPlacedSearch.run,CheckedPlacedSearch.rootAt,read,empty_cross]
    | some payload =>
      obtain ⟨ctx,sort,ep,rp⟩ := payload
      simp only [install,CheckedPlacedSearch.run,CheckedPlacedSearch.rootAt,read]
      split
      · exact root_machine_iff codec scalars D Δ E P ep rp A s t
      · simp [empty_cross]
  | place i f cv child ih =>
    cases named : names k Δ i with
    | none => simp [install,CheckedPlacedSearch.run,named,empty_cross]
    | some place =>
      simp only [install,CheckedPlacedSearch.run,named]
      exact around_iff codec scalars D atoms Δ place f cv _ _ (ih _ _) A s t

theorem placed_iff (qualified : ∀ e ∈ E, e.Qualified R) (A s t : Tm H n) :
    Placed R {e | e ∈ E} {r | r ∈ P} (CheckedPlacedSearch.Permits names) Γ A s t ↔
      ∃ packet, Cross (install codec scalars D atoms E P names packet Γ A)
        ((wire codec scalars).store (A,s)) ((wire codec scalars).store (A,t)) := by
  constructor
  · intro step
    obtain ⟨code,hit⟩ := CheckedPlacedSearch.complete D atoms E P names qualified step
    exact ⟨code,(installed_iff codec scalars D atoms E P names code Γ A s t).mpr hit⟩
  · rintro ⟨packet,fire⟩
    exact CheckedPlacedSearch.sound D atoms E P names qualified packet Γ A s t
      ((installed_iff codec scalars D atoms E P names packet Γ A s t).mp fire)


private theorem phase_rule (b start finish : Bool) (i : Nat) (l r : RuleSyntax.Presentation.Schematic.Tm) :
    StructuralPhaseRules.wrap b start finish (StructuralOpenGuards.schema i l r) =
      StructuralOpenGuards.schema (Nat.pair b.toNat i) (phase start l) (phase finish r) := by
  have fields : StructuralOpenGuards.needed (phase start l) (phase finish r) = StructuralOpenGuards.needed l r := by
    have marks (b : Bool) (s : RuleSyntax.Presentation.Schematic.Tm) :
        RuleSyntax.Machines.unknowns (phase b s) = RuleSyntax.Machines.unknowns s := by
      rw [phase,Compilation.RootRewritesOnTheStep.unknowns_appTerm,Compilation.RootRewritesOnTheStep.unknowns_symTerm,List.nil_append]
    unfold StructuralOpenGuards.needed
    rw [marks,marks]
  let build (ks : List Nat) : RuleSyntax.ComputedConditions.Executable.Schema :=
    ⟨phase start l,[{ name := Nat.pair b.toNat i, arguments := [phase start l], value := StructuralOpenGuards.table ks }],phase finish r⟩
  exact congrArg build fields.symm

omit [DecidableEq H] in
private theorem part_ready (b start finish : Bool) (L : List (Schema H)) :
    ∀ r ∈ (StructuralConvertedPrograms.emitted codec scalars L).map (StructuralPhaseRules.wrap b start finish),
      RuleSyntax.ComputedConditions.Executable.Ready r.right [r.left] r.conditions := by
  rintro _ member
  obtain ⟨base,h,rfl⟩ := List.mem_map.mp member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rw [phase_rule]
  exact StructuralOpenGuards.ready _ _ _

theorem root_ready (ep : StructuralModuloPrograms.Pool D Γ (StructuralModuloPrograms.equations E))
    (rp : StructuralModuloPrograms.Pool D Γ P) : Ready (rootMachine codec scalars D Γ E P ep rp) := by
  intro r member
  rcases List.mem_append.mp member with first | last
  · rcases List.mem_append.mp first with pre | active
    · exact part_ready codec scalars false false false _ _ pre
    · exact part_ready codec scalars true false true _ _ active
  · exact part_ready codec scalars false true true _ _ last

theorem install_ready (packet : Packet) {k : Nat} (Δ : Ctx H k) (A : Tm H k) :
    Ready (install codec scalars D atoms E P names packet Δ A) := by
  have emptyReady : Ready emptyMachine := by intro _ h; cases h
  induction packet generalizing k with
  | root raw =>
    cases read : (rootCodec D atoms E P Δ).get raw with
    | none => simpa only [install,read] using emptyReady
    | some result =>
      obtain ⟨ctx,sort,ep,rp⟩ := result
      simp only [install,read]
      split
      · exact root_ready codec scalars D Δ E P ep rp 
      · exact emptyReady
  | place i f cv child ih =>
    cases found : names k Δ i with
    | none => simpa only [install,found] using emptyReady
    | some place =>
      simp only [install,found,around]
      exact wrapped_ready _ _ _ (ih _ _)

theorem executable_path (packet : Packet) {k : Nat} (Δ : Ctx H k) (A s t : Tm H k) :
    let m := install codec scalars D atoms E P names packet Δ A
    Relation.ReflTransGen (fun x y => y ∈ RuleSyntax.ComputedConditions.Executable.successors m.hooks m.rows x)
        (frame false ((wire codec scalars).store (A,s))) (frame true ((wire codec scalars).store (A,t))) ↔
      t ∈ CheckedPlacedSearch.run D atoms E P names packet Δ A s := by
  let m := install codec scalars D atoms E P names packet Δ A
  have ready : Ready m := install_ready codec scalars D atoms E P names packet Δ A
  have equivalent (x y : Expr) := executable_iff m ready x y
  refine Iff.trans ?_ (installed_iff codec scalars D atoms E P names packet Δ A s t)
  exact ⟨Relation.ReflTransGen.mono (fun x y => (equivalent x y).mp) _ _,
    Relation.ReflTransGen.mono (fun x y => (equivalent x y).mpr) _ _⟩


/-- Even a child with arbitrary behavior cannot start this wrapper from a
different displayed type. This refusal holds already at the first firing. -/
theorem wrong_at_entry (formation cv : Data) (child : Machine) (l : Tm H p.scope) (A : Tm H n)
    (wrong : p.display l ≠ A) (z : Expr) :
    ¬ Fires (around codec scalars D atoms Γ p formation cv child) (frame false ((wire codec scalars).store (A,p.filled l))) z := by
  intro moved
  rcases (branches ..).mp moved with call | finish | ⟨_,_,_,notBox,_,_⟩
  · obtain ⟨s,u,input,accept,_⟩ := (enter_iff ..).mp call
    obtain rfl := (StructuralPhaseRules.frame_inj.mp input).2
    obtain ⟨r,inside,sort,_,_⟩ := (project_iff codec scalars D atoms Γ p formation A (p.filled l) u).mp accept
    have same := p.filled_injective inside
    exact wrong (same ▸ sort)
  · obtain ⟨_,_,_,notBox,_,_⟩ := (PlacedTransformTemplates.leave_iff ..).mp finish
    exact box_ne_frame _ _ _ _ notBox
  · exact box_ne_frame _ _ _ _ notBox

/-- A finite source run may choose an explicitly named packet for each
reaction. A change of packet denotes a new installation; no unscheduled
union of alternative programs is needed for this statement. -/
theorem source_paths (qualified : ∀ e ∈ E, e.Qualified R) (A s t : Tm H n) :
    Relation.ReflTransGen (Placed R {e | e ∈ E} {r | r ∈ P} (CheckedPlacedSearch.Permits names) Γ A) s t ↔
      Relation.ReflTransGen (fun x y : Tm H n => ∃ packet,
        Cross (install codec scalars D atoms E P names packet Γ A)
          ((wire codec scalars).store (A,x)) ((wire codec scalars).store (A,y))) s t := by
  have each := placed_iff codec scalars D atoms Γ E P names qualified A
  exact ⟨Relation.ReflTransGen.mono (fun x y => (each x y).mp) _ _, Relation.ReflTransGen.mono (fun x y => (each x y).mpr) _ _⟩

end Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransform
