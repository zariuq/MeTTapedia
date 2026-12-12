module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlaceFormation
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.PlaceMatching
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseSearch
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.FairReceiptSearch

/-!
# Finite execution of authorized dependent placements

A presentation supplies a context-indexed table of typed places. A packet names
a place and describes a finite inner computation. The source determines the
hole term by extraction. Candidates produced at the hole are checked at their
actual result family before the enclosing term is rebuilt. At the root this
interpreter uses the fixed equation/rewrite phase program's finite successor set.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedSearch
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.Binding.WireCodec
open StructuralModuloPrograms (equations Pool)
open CheckedPlaceFormation
variable {H : Type} {R : Rules H}

abbrev Authority (R : Rules H) := (k : Nat) → (Γ : Ctx H k) → Nat → Option (TypedPlace R Γ)

def Permits (a : Authority R) (k : Nat) (Γ : Ctx H k) (p : TypedPlace R Γ) :=
  ∃ label, a k Γ label = some p

def fromLists (tables : (k : Nat) → (Γ : Ctx H k) → List (TypedPlace R Γ)) : Authority R :=
  fun k Γ label => (tables k Γ)[label]?

theorem permits_fromLists (tables : (k : Nat) → (Γ : Ctx H k) → List (TypedPlace R Γ))
    (k : Nat) (Γ : Ctx H k) (p : TypedPlace R Γ) :
    Permits (fromLists tables) k Γ p ↔ p ∈ tables k Γ := by
  simp [Permits,fromLists,List.mem_iff_getElem?]

inductive Packet where
  | root (evidence : Data)
  | place (label : Nat) (formation stability : Data) (inner : Packet)
  deriving DecidableEq

def put : Packet → Data
  | .root evidence => .pair (.atom 0) evidence
  | .place i f s inner => .pair (.atom (i+1)) (.pair f (.pair s (put inner)))

def read : Data → Option Packet
  | .pair (.atom 0) evidence => some (.root evidence)
  | .pair (.atom (i+1)) (.pair f (.pair s inner)) => (read inner).map (.place i f s)
  | _ => none

def packetCodec : Codec Packet := ⟨put,read,by intro p; induction p <;> simp_all [put,read]⟩

variable (D : StructuralConversionCode.RootDecoder R.computation) (atoms : ReceiptCodecs.Symbols H D.Code)
variable (E P : List (Schema H))

abbrev RootCode {n : Nat} (Γ : Ctx H n) := ReceiptCodecs.ContextData H D.Code n ×
  SortCode D n × Pool D Γ (equations E) × Pool D Γ P

def rootCodec {n : Nat} (Γ : Ctx H n) : Codec (RootCode D E P Γ) :=
  Codec.prod (ReceiptCodecs.context atoms n) (Codec.prod (sortCodec D atoms n)
    (Codec.prod (Codec.list (ReceiptCodecs.instanceCodec D atoms (equations E) Γ))
      (Codec.list (ReceiptCodecs.instanceCodec D atoms P Γ))))

variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

def rootAt {n : Nat} (Γ : Ctx H n) (A s : Tm H n) (data : Data) : Finset (Tm H n) :=
  match (rootCodec D atoms E P Γ).get data with
  | none => ∅
  | some (ambient,sort,eqs,rules) =>
    if FormationSensitiveChecking.ContextCode.check D (Γ := Γ) ambient && sortCheck D Γ A sort then
      StructuralPhaseSearch.stepSet D E P Γ A eqs rules s else ∅

theorem root_iff (good : ∀ r ∈ E, r.Qualified R) {n : Nat} (Γ : Ctx H n) (A s t : Tm H n) :
    (∃ raw, t ∈ rootAt D atoms E P Γ A s raw) ↔ Formed R Γ A ∧
      (modulo R {r | r ∈ E} {r | r ∈ P} Γ A).Step s t := by
  constructor
  · rintro ⟨raw,hit⟩
    cases decoded : (rootCodec D atoms E P Γ).get raw with
    | none => simp [rootAt,decoded] at hit
    | some c =>
      obtain ⟨ambient,sort,ep,rp⟩ := c
      simp only [rootAt,decoded] at hit
      split at hit
      next accepts =>
        obtain ⟨ctx,ty⟩ := Bool.and_eq_true_iff.mp accepts
        have formed := FormationSensitiveChecking.ContextCode.check_sound D ambient ctx
        obtain ⟨typing,univ⟩ := sort_sound D Γ A sort ty
        exact ⟨⟨_,univ,formed,typing⟩,(StructuralPhaseSearch.source_step_iff D E P Γ A formed good s t).mpr ⟨ep,rp,hit⟩⟩
      next => simp at hit
  · rintro ⟨⟨u,hu,typed⟩,step⟩
    obtain ⟨ctx,validCtx⟩ := FormationSensitiveChecking.ContextCode.complete D typed.context
    obtain ⟨sort,validSort⟩ := sort_complete D Γ A u typed.typing hu
    obtain ⟨ep,rp,move⟩ := (StructuralPhaseSearch.source_step_iff D E P Γ A typed.context good s t).mp step
    refine ⟨(rootCodec D atoms E P Γ).put (ctx,sort,ep,rp),?_⟩
    simpa [rootAt,Codec.get_put,validCtx,validSort] using move


/-- Given validated root formation, the exits are precisely the raw exits
of the existing installed phase program running these same two finite pools. -/
theorem root_crossing (codec : KernelAuthority.Checker.PartialCodec H Mettapedia.OSLF.MeTTaIL.Syntax.Pattern)
    (scalars : PatternCodec.ScalarCodecs) {n : Nat} (Γ : Ctx H n) (A s : Tm H n)
    (ctx : ReceiptCodecs.ContextData H D.Code n) (sort : SortCode D n)
    (okCtx : FormationSensitiveChecking.ContextCode.check D (Γ := Γ) ctx = true)
    (okSort : sortCheck D Γ A sort = true) (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P)
    (out : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr) :
    let packet := (rootCodec D atoms E P Γ).put (ctx,sort,eqPool,rulePool)
    StructuralPhaseModulo.Crosses codec scalars D E P Γ eqPool rulePool
        ((StructuralConvertedPrograms.wire codec scalars).store (A,s)) out ↔
      ∃ t ∈ rootAt D atoms E P Γ A s packet, (StructuralConvertedPrograms.wire codec scalars).store (A,t) = out := by
  dsimp only
  simpa only [rootAt,Codec.get_put,okCtx,okSort,Bool.and_self,if_true] using
    StructuralPhaseSearch.crossing codec scalars D E P Γ A eqPool rulePool s out

/-- The local formation certificate is checked at the extracted input. The
conversion certificate is replayed for each result of the inner packet. -/
def liftAt {n : Nat} (Γ : Ctx H n) (p : TypedPlace R Γ) (f cv : Data) (inner : Tm H p.scope → Finset (Tm H p.scope))
    (A s : Tm H n) : Finset (Tm H n) :=
  match p.extract? s with
  | none => ∅
  | some l =>
    if p.display l = A ∧ formedAt D atoms Γ p.locals (inst0 l p.family) f = true then
      ((inner l).filter (fun r => stableAt D atoms Γ p l r cv = true)).image p.filled
    else ∅

theorem lift_iff {n : Nat} (Γ : Ctx H n) (p : TypedPlace R Γ) (f cv : Data)
    (inner : Tm H p.scope → Finset (Tm H p.scope)) (A s t : Tm H n) :
    t ∈ liftAt D atoms Γ p f cv inner A s ↔ ∃ l r, p.filled l = s ∧ p.display l = A ∧
      formedAt D atoms Γ p.locals (inst0 l p.family) f = true ∧ r ∈ inner l ∧
      stableAt D atoms Γ p l r cv = true ∧ p.filled r = t := by
  constructor
  · intro hit
    cases ex : p.extract? s with
    | none => simp [liftAt,ex] at hit
    | some l =>
      simp only [liftAt,ex] at hit
      split at hit
      next allowed =>
        obtain ⟨r,inside,same⟩ := Finset.mem_image.mp hit
        obtain ⟨member,stable⟩ := Finset.mem_filter.mp inside
        exact ⟨l,r,(p.extract_iff s l).mp ex,allowed.1,allowed.2,member,stable,same⟩
      next => simp at hit
  · rintro ⟨l,r,rfl,rfl,formed,mem,stable,rfl⟩
    have hit : p.filled r ∈ ((inner l).filter (fun j => stableAt D atoms Γ p l j cv = true)).image p.filled :=
      Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨mem,stable⟩,rfl⟩
    simpa [liftAt,p.extract_filled,formed] using hit

variable (a : Authority R)

def run : Packet → {n : Nat} → (Γ : Ctx H n) → Tm H n → Tm H n → Finset (Tm H n)
  | .root proof,_,Γ,A,s => rootAt D atoms E P Γ A s proof
  | .place i f cv child,n,Γ,A,s => match a n Γ i with
    | none => ∅
    | some p => liftAt D atoms Γ p f cv (run child (p.locals.context Γ) p.domain) A s

theorem sound (good : ∀ e ∈ E, e.Qualified R) (code : Packet) {n : Nat} (Γ : Ctx H n) (A s t : Tm H n)
    (hit : t ∈ run D atoms E P a code Γ A s) : Placed R {e | e ∈ E} {r | r ∈ P} (Permits a) Γ A s t := by
  induction code generalizing n with
  | root raw =>
    obtain ⟨formed,move⟩ := (root_iff D atoms E P good Γ A s t).mp ⟨raw,hit⟩
    exact .root formed move
  | place i f cv child ih =>
    cases found : a n Γ i with
    | none => simp [run,found] at hit
    | some p =>
      rw [run,found] at hit
      obtain ⟨l,r,src,type,formed,inner,stable,target⟩ := (lift_iff D atoms Γ p f cv _ A s t).mp hit
      rw [← src,← type,← target]
      exact .atPlace p ⟨i,found⟩ (ih _ _ _ _ inner) ((stable_iff D atoms Γ p l r).mpr ⟨cv,stable⟩)
        ((formed_iff D atoms Γ p.locals _).mpr ⟨f,formed⟩)

theorem complete (good : ∀ e ∈ E, e.Qualified R) {n : Nat} {Γ : Ctx H n} {A s t : Tm H n}
    (step : Placed R {e | e ∈ E} {r | r ∈ P} (Permits a) Γ A s t) :
    ∃ c, t ∈ run D atoms E P a c Γ A s := by
  induction step with
  | @root k Δ B x y formed move =>
    obtain ⟨raw,hit⟩ := (root_iff D atoms E P good Δ B x y).mpr ⟨formed,move⟩
    exact ⟨.root raw,hit⟩
  | @atPlace k Δ p l r grant _ stable formed ih =>
    obtain ⟨i,identified⟩ := grant
    obtain ⟨child,inside⟩ := ih
    obtain ⟨fr,ok⟩ := (formed_iff D atoms Δ p.locals _).mp formed
    obtain ⟨cv,st⟩ := (stable_iff D atoms Δ p l r).mp stable
    refine ⟨.place i fr cv child,?_⟩
    rw [run,identified]
    exact (lift_iff D atoms Δ p fr cv _ _ _ _).mpr ⟨l,r,rfl,rfl,ok,inside,st,rfl⟩


/-- Each packet accounts for one placed reaction. Its nested wrappers
and the equation passes inside its root are not counted as extra reactions. -/
def runPath {n : Nat} (Γ : Ctx H n) (A : Tm H n) : List Packet → Tm H n → Finset (Tm H n)
  | [],s => {s}
  | c::cs,s => (run D atoms E P a c Γ A s).biUnion (runPath Γ A cs)

theorem path_iff (good : ∀ e ∈ E, e.Qualified R) {n : Nat} (Γ : Ctx H n) (A s t : Tm H n) :
    (∃ code, t ∈ runPath D atoms E P a Γ A code s) ↔
      Relation.ReflTransGen (Placed R {e | e ∈ E} {r | r ∈ P} (Permits a) Γ A) s t := by
  constructor
  · rintro ⟨code,hit⟩
    induction code generalizing s with
    | nil => obtain rfl := Finset.mem_singleton.mp hit; exact .refl
    | cons c cs ih =>
      obtain ⟨u,first,last⟩ := Finset.mem_biUnion.mp hit
      exact (ih _ last).head (sound D atoms E P a good c Γ A s u first)
  · intro reaches
    induction reaches using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[],Finset.mem_singleton_self _⟩
    | head edge _ ih =>
      obtain ⟨c,first⟩ := complete D atoms E P a good edge
      obtain ⟨cs,last⟩ := ih
      exact ⟨c::cs,Finset.mem_biUnion.mpr ⟨_,first,last⟩⟩

/-- One fair ticket per tick, with optional finite hints. A path is replayed
against the original input and every intermediate is generated by its packet. -/
def stage {n : Nat} (Γ : Ctx H n) (A : Tm H n) (hints : Nat → List (List Packet)) (budget : Nat) (s : Tm H n) :=
  (FairReceiptSearch.stages (Codec.list packetCodec) hints budget).toFinset.biUnion
    (fun plan => runPath D atoms E P a Γ A plan s)

theorem stage_sound (good : ∀ e ∈ E, e.Qualified R) {n : Nat} (Γ : Ctx H n) (A : Tm H n)
    (hints : Nat → List (List Packet)) (budget : Nat) (s t : Tm H n)
    (hit : t ∈ stage D atoms E P a Γ A hints budget s) :
    Relation.ReflTransGen (Placed R {e | e ∈ E} {r | r ∈ P} (Permits a) Γ A) s t := by
  obtain ⟨plan,_,ok⟩ := Finset.mem_biUnion.mp hit
  exact (path_iff D atoms E P a good Γ A s t).mp ⟨plan,ok⟩

theorem eventual_paths (good : ∀ e ∈ E, e.Qualified R) {n : Nat} (Γ : Ctx H n) (A : Tm H n)
    (hints : Nat → List (List Packet)) (s t : Tm H n) :
    Relation.ReflTransGen (Placed R {e | e ∈ E} {r | r ∈ P} (Permits a) Γ A) s t ↔
      ∃ k, ∀ j, k ≤ j → t ∈ stage D atoms E P a Γ A hints j s := by
  constructor
  · intro path
    obtain ⟨plan,ok⟩ := (path_iff D atoms E P a good Γ A s t).mpr path
    let codec := Codec.list packetCodec
    refine ⟨FairReceiptSearch.ticket (Binary.encodeWith codec plan),fun j le => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨plan,List.mem_toFinset.mpr
      (FairReceiptSearch.grows codec hints _ j le (FairReceiptSearch.published codec hints plan)),ok⟩
  · rintro ⟨k,after⟩
    exact stage_sound D atoms E P a good Γ A hints k s t (after k le_rfl)

end Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedSearch
