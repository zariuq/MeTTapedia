import Mettapedia.GSLT.LanguageDef.DependentSignatures.Operational
import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeNaturalVectorPrograms
import Mettapedia.TypeTheory.SimpleDependentInstitutionBridge
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConversionConservativeExtension
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveSignaturePreservation
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralHeads

/-!
# Operational conservativity on the retained terms of a dependent presentation

An opaque operation declaration can add typed inhabitants. The root rules and
both orientations of equations determine whether its installation changes
old computations. The comparison below checks guards at retained rule
telescopes and separation at individual schemas before deriving a result
about complete reactions and finite paths.
-/

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.OperationalExtension
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation FormationSensitive

variable {X H : Type} {n : Nat}

/-- A relation comparison records both preservation and confinement. Readback
of one move supplies the invariant needed to read the next move. -/
structure ClosedAgreement (old : X → Prop) (prior later : X → X → Prop) : Prop where
  includeStep {x y} : old x → prior x y → later x y
  reflectStep {x y} : old x → later x y → old y ∧ prior x y

theorem ClosedAgreement.paths {K : X → Prop} {p q : X → X → Prop} (a : ClosedAgreement K p q) :
    ClosedAgreement K (Relation.ReflTransGen p) (Relation.ReflTransGen q) where
  includeStep {x y} inside path := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head edge _ ih =>
      have first := a.includeStep inside edge
      exact (ih (a.reflectStep inside first).1).head first
  reflectStep {x y} inside path := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨inside,.refl⟩
    | head edge _ ih =>
      obtain ⟨next,first⟩ := a.reflectStep inside edge
      obtain ⟨last,rest⟩ := ih next
      exact ⟨last,rest.head first⟩

/-- No equation path or transition is postulated. These tests concern
substituted row expressions and the admissibility of their arguments. -/
structure Discipline (B T : Rules H) (Γ : Ctx H n) (K : Tm H n → Prop)
    (E P moreE moreP : List (Schema H)) : Prop where
  conversions : ConversionConservativeExtension B T
  slots : ∀ r ∈ E ++ P, ∀ σ : Sub H r.arity n, K (subst σ r.left) ∨ K (subst σ r.right) →
    (FormationSensitive.CtxMor B r.telescope Γ σ ↔ FormationSensitive.CtxMor T r.telescope Γ σ)
  oldEquations : ∀ r ∈ E, ∀ σ : Sub H r.arity n, K (subst σ r.left) ↔ K (subst σ r.right)
  oldRewrites : ∀ r ∈ P, ∀ σ : Sub H r.arity n, K (subst σ r.left) → K (subst σ r.right)
  freshEquations : ∀ r ∈ moreE, ∀ σ : Sub H r.arity n, ¬K (subst σ r.left) ∧ ¬K (subst σ r.right)
  freshRewrites : ∀ r ∈ moreP, ∀ σ : Sub H r.arity n, ¬K (subst σ r.left)

section Proofs
variable {B T : Rules H} {Γ : Ctx H n} {K : Tm H n → Prop} {E P moreE moreP : List (Schema H)}
variable (d : Discipline B T Γ K E P moreE moreP) (A : Tm H n)
private abbrev atRows (R : Rules H) (Γ : Ctx H n) (A : Tm H n) (rows : List (Schema H)) :=
  InstanceAt R (fun s => s ∈ rows) Γ A

private theorem split_rows (R : Rules H) (Γ : Ctx H n) (rows extra : List (Schema H)) (x y : Tm H n) :
    atRows R Γ A (rows ++ extra) x y ↔ atRows R Γ A rows x y ∨ atRows R Γ A extra x y := by
  constructor
  · rintro ⟨r,mem,σ,typed,l,h,c⟩
    rcases List.mem_append.mp mem with first | second
    · exact .inl ⟨r,first,σ,typed,l,h,c⟩
    · exact .inr ⟨r,second,σ,typed,l,h,c⟩
  · rintro (⟨r,mem,σ,t,l,h,c⟩ | ⟨r,mem,σ,t,l,h,c⟩)
    · exact ⟨r,List.mem_append_left _ mem,σ,t,l,h,c⟩
    · exact ⟨r,List.mem_append_right _ mem,σ,t,l,h,c⟩

include d

private theorem retained {rows : List (Schema H)} (inOld : rows ⊆ E ++ P)
    {x y : Tm H n} (near : K x ∨ K y) : atRows B Γ A rows x y ↔ atRows T Γ A rows x y := by
  constructor
  · rintro ⟨r,mem,σ,types,rfl,rfl,display⟩
    exact ⟨r,mem,σ,(d.slots r (inOld mem) σ near).mp types,rfl,rfl,d.conversions.conversion_forward display⟩
  · rintro ⟨r,mem,σ,types,rfl,rfl,display⟩
    exact ⟨r,mem,σ,(d.slots r (inOld mem) σ near).mpr types,rfl,rfl,d.conversions.conversion_backward display⟩

private theorem equation_generator :
    ClosedAgreement K (Relation.SymmGen (atRows B Γ A E)) (Relation.SymmGen (atRows T Γ A (E ++ moreE))) := by
  have lift {x y : Tm H n} (h : K x ∨ K y) : atRows B Γ A E x y ↔ atRows T Γ A (E ++ moreE) x y := by
    rw [split_rows]
    constructor
    · intro edge; exact Or.inl ((retained d A (List.subset_append_left ..) h).mp edge)
    · rintro (old | ⟨r,mem,σ,_,rfl,rfl,_⟩)
      · exact (retained d A (List.subset_append_left ..) h).mpr old
      · exact False.elim (h.elim (d.freshEquations r mem σ).1 (d.freshEquations r mem σ).2)
  have preserves {x y : Tm H n} (h : atRows B Γ A E x y) : K x ↔ K y := by
    obtain ⟨r,mem,σ,_,rfl,rfl,_⟩ := h
    exact d.oldEquations r mem σ
  constructor
  · intro x y inside
    rintro (forward|back)
    · exact .inl ((lift (Or.inl inside)).mp forward)
    · exact .inr ((lift (Or.inr inside)).mp back)
  · intro x y inside
    rintro (forward|back)
    · have keep := (lift (Or.inl inside)).mpr forward
      exact ⟨(preserves keep).mp inside,Or.inl keep⟩
    · have keep := (lift (Or.inr inside)).mpr back
      exact ⟨(preserves keep).mpr inside,Or.inr keep⟩

theorem equation_agreement :
    ClosedAgreement K (Equated B (fun e => e ∈ E) Γ A) (Equated T (fun e => e ∈ E ++ moreE) Γ A) := by
  have full := (equation_generator d A).paths
  simpa only [Relation.EqvGen.reflTransGen_symmGen,Equated,atRows] using full

private theorem rule_agreement : ClosedAgreement K (atRows B Γ A P) (atRows T Γ A (P ++ moreP)) where
  includeStep inside edge := (split_rows A T Γ _ _ _ _).mpr
    (Or.inl ((retained d A (List.subset_append_right ..) (Or.inl inside)).mp edge))
  reflectStep inside edge := by
    rcases (split_rows A T Γ P moreP _ _).mp edge with kept | new
    · have base := (retained d A (List.subset_append_right ..) (Or.inl inside)).mpr kept
      refine ⟨?_,base⟩
      obtain ⟨r,mem,σ,_,rfl,rfl,_⟩ := kept
      exact d.oldRewrites r mem σ inside
    · obtain ⟨r,mem,σ,_,rfl,rfl,_⟩ := new
      exact (d.freshRewrites r mem σ inside).elim

theorem reaction_agreement : ClosedAgreement K
    (modulo B (fun s => s ∈ E) (fun s => s ∈ P) Γ A).Step
    (modulo T (fun s => s ∈ E ++ moreE) (fun s => s ∈ P ++ moreP) Γ A).Step where
  includeStep inside p := by
    obtain ⟨a,b,pre,fire,post⟩ := p
    have a1 := (equation_agreement d A).includeStep inside pre
    have ha := ((equation_agreement d A).reflectStep inside a1).1
    have a2 := (rule_agreement d A).includeStep ha fire
    have hb := ((rule_agreement d A).reflectStep ha a2).1
    exact ⟨a,b,a1,a2,(equation_agreement d A).includeStep hb post⟩
  reflectStep inside p := by
    obtain ⟨a,b,pre,fire,post⟩ := p
    obtain ⟨ha,first⟩ := (equation_agreement d A).reflectStep inside pre
    obtain ⟨hb,middle⟩ := (rule_agreement d A).reflectStep ha fire
    obtain ⟨last,final⟩ := (equation_agreement d A).reflectStep hb post
    exact ⟨last,⟨a,b,first,middle,final⟩⟩

/-- Every finite extended execution from old data stays in the old region.
All of its endpoints were already reachable in the prior presentation. -/
theorem reach_agreement : ClosedAgreement K
    (modulo B (fun s => s ∈ E) (fun s => s ∈ P) Γ A).MultiStep
    (modulo T (fun s => s ∈ E ++ moreE) (fun s => s ∈ P ++ moreP) Γ A).MultiStep where
  includeStep inside path := by
    let S := modulo B (fun s => s ∈ E) (fun s => s ∈ P) Γ A
    let U := modulo T (fun s => s ∈ E ++ moreE) (fun s => s ∈ P ++ moreP) Γ A
    refine @GSLT.MultiStep.rec S (fun a b _ => K a → U.MultiStep a b) (fun a _ => .refl _) ?_ _ _ path inside
    intro a b z edge _ tail old
    have first := (reaction_agreement d A).includeStep old edge
    exact .step first (tail ((reaction_agreement d A).reflectStep old first).1)
  reflectStep inside path := by
    let S := modulo B (fun s => s ∈ E) (fun s => s ∈ P) Γ A
    let U := modulo T (fun s => s ∈ E ++ moreE) (fun s => s ∈ P ++ moreP) Γ A
    refine @GSLT.MultiStep.rec U (fun a b _ => K a → K b ∧ S.MultiStep a b) (fun a h => ⟨h,.refl _⟩) ?_ _ _ path inside
    intro a b z edge _ tail old
    obtain ⟨next,first⟩ := (reaction_agreement d A).reflectStep old edge
    obtain ⟨last,rest⟩ := tail next
    exact ⟨last,.step first rest⟩

/-- The same old terms, when admitted in both presentations, have exactly the
same reachability in their typed fibres. The qualifiers keep every intermediate
inside its displayed sort in each ambient type theory. -/
theorem fiber_iff (bformed : Formed B Γ A) (tformed : Formed T Γ A)
    (be : ∀ r ∈ E, r.Qualified B) (bp : ∀ r ∈ P, r.Qualified B)
    (te : ∀ r ∈ E ++ moreE, r.Qualified T) (tp : ∀ r ∈ P ++ moreP, r.Qualified T)
    {x y : Tm H n} (old : K x)
    (bx : Judgment B Γ x A) (by' : Judgment B Γ y A) (tx : Judgment T Γ x A) (ty : Judgment T Γ y A) :
    (fiber B (fun s => s ∈ E) (fun s => s ∈ P) Γ A).MultiStep ⟨x,bx⟩ ⟨y,by'⟩ ↔
      (fiber T (fun s => s ∈ E ++ moreE) (fun s => s ∈ P ++ moreP) Γ A).MultiStep ⟨x,tx⟩ ⟨y,ty⟩ :=
  (fiber_reach_iff B (fun s => s ∈ E) (fun s => s ∈ P) Γ A be bp bformed ⟨x,bx⟩ ⟨y,by'⟩).trans <| Iff.trans
    ⟨(reach_agreement d A).includeStep old,fun path => ((reach_agreement d A).reflectStep old path).2⟩
    (fiber_reach_iff T (fun s => s ∈ E ++ moreE) (fun s => s ∈ P ++ moreP) Γ A te tp tformed ⟨x,tx⟩ ⟨y,ty⟩).symm

end Proofs

/-- A fresh constant at the head of a pattern remains the head under every
instantiation, including instantiation with terms mentioning that constant. -/
theorem excludes_fresh_head {m : Nat} {r : Tm H m} {c : DeclName} (fresh : TypedEquality.Normalization.spineConst r = some c)
    (σ : Sub H m n) : TypedEquality.Normalization.spineConst (subst σ r) = some c :=
  TypedEquality.Normalization.spineConst_subst σ fresh

/-- Adding opaque declarations and no computation changes which constants
have types but preserves the entire base conversion relation. -/
theorem opaque_conversions (base : Rules H) (sig : Declaration.Signature H)
    (opaqueValues : ∀ name, sig.valueOf? name = none)
    (noComputation : ∀ {n} {l r : Tm H n}, ¬sig.computation.step l r) :
    ConversionConservativeExtension base (Declaration.extendRules base sig) where
  headEq_eq := rfl
  root_inclusion := fun h => .inherited h
  root_sound := by
    intro n l r step
    change Declaration.RootStep base sig n l r at step
    cases step with
    | inherited old => exact .rel _ _ (.root old)
    | delta unfold => rw [opaqueValues] at unfold; cases unfold
    | declared primitive => exact (noComputation primitive).elim

namespace Example
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open TypedEquality.Normalization (spineConst)
open Declaration

abbrev base := Programs.rules
local instance : DecidableRel base.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred base.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (base.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel base.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel base.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

private theorem checked {n : Nat} {Γ : Tower.Ctx n} {t a : Tower.Tm n}
    (ok : (FormationSensitiveElaboration.elaborate base Programs.decoder Programs.choices 96 Γ t a).isSome = true) :
    Judgment base Γ t a := by
  obtain ⟨c,read⟩ := Option.isSome_iff_exists.mp ok
  exact FormationSensitiveElaboration.elaborate_sound _ _ _ _ _ _ _ c read

def operation : DeclName := `Examples.vectorCode
def opType : Tower.Tm 0 := .pi natTm (.pi (vecApp natTm (.var 0)) natTm)
def added := Signature.ofList [(operation,⟨opType,none⟩)]
abbrev extended := extendRules base added

def old (t : Tower.Tm 0) := spineConst t ≠ some operation
def one {n : Nat} : Tower.Tm n := succApp zeroTm
def two {n : Nat} : Tower.Tm n := succApp one

def fields : Tower.Ctx 2 := .snoc (.snoc .nil natTm) (vecApp natTm (.var 0))
def code {n : Nat} (length items : Tower.Tm n) : Tower.Tm n := .app (.app (.const operation) length) items
def audit : Schema Tower.Head := ⟨2,fields,code (.var 1) (.var 0),two,natTm,natTm⟩
def hide : Schema Tower.Head := { audit with right := zeroTm }

theorem fresh_declaration : base.constantType operation = none ∧ extended.constantType operation = some opType := by
  decide +kernel

theorem conversions : ConversionConservativeExtension base extended := by
  apply opaque_conversions
  · intro name
    by_cases same : name = operation <;>
      simp [added,Signature.valueOf?,Signature.ofList,Signature.insert,Signature.empty,same]
  · intro n l r root
    change False at root
    exact root

abbrev withoutEqs : Set (Schema Tower.Head) := fun r => r ∈ ([] : List (Schema Tower.Head))

private theorem code_typed : Judgment extended fields (code (.var 1) (.var 0)) natTm := by
  have sigType : Judgment base .nil opType (sortTm elementLevel) := checked (by decide +kernel)
  have formedFields := (checked (Γ := fields) (t := two) (a := natTm) (by decide +kernel)).context
  have f : Typing extended fields (.const operation) (liftClosed opType) :=
    .const fresh_declaration.2 (sigType.typing.includeSignature added) (.sort _)
  have atLength : Typing extended fields (.app (.const operation) (.var 1)) (.pi (vecApp natTm (.var 1)) natTm) :=
    Typing.appElim (A := natTm) (B := .pi (vecApp natTm (.var 0)) natTm) f (.var 1)
  exact ⟨formedFields.includeSignature added,Typing.appElim (A := vecApp natTm (.var 1)) (B := natTm) atLength (.var 0)⟩

theorem audit_qualified : audit.Qualified extended :=
  ⟨code_typed,(checked (Γ := fields) (t := two) (a := natTm) (by decide +kernel)).includeSignature added,.refl _⟩

theorem hide_qualified : hide.Qualified extended :=
  ⟨code_typed,(checked (Γ := fields) (t := zeroTm) (a := natTm) (by decide +kernel)).includeSignature added,.refl _⟩

def values : Sub Tower.Head 2 0 := fun i => if i.val = 1 then zeroTm else vnilApp natTm

private theorem fields_checked : FormationSensitive.CtxMor extended fields .nil values := by
  intro i
  fin_cases i
  · exact (checked (Γ := .nil) (t := vnilApp natTm) (a := vecApp natTm zeroTm) (by decide +kernel)).typing.includeSignature added
  · exact (checked (Γ := .nil) (t := zeroTm) (a := natTm) (by decide +kernel)).typing.includeSignature added

def call : Tower.Tm 0 := code zeroTm (vnilApp natTm)

private theorem empty_eq {s t : Tower.Tm 0} (path : Equated base withoutEqs .nil natTm s t) : s = t := by
  induction path with
  | rel _ _ g => obtain ⟨r,member,_⟩ := g; cases member
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

/-! ## An ordinary countdown language inside the extended presentation -/

def numeral : Nat → Tower.Tm 0
  | 0 => zeroTm
  | k+1 => succApp (numeral k)

def Numeric (t : Tower.Tm 0) := ∃ k, t = numeral k

def predRow : Schema Tower.Head :=
  ⟨1,.snoc .nil natTm,succApp (.var 0),.var 0,natTm,natTm⟩

private theorem numeral_injective : Function.Injective numeral := by
  intro i
  induction i with
  | zero => rintro (_ | j) eq <;> cases eq; rfl
  | succ i ih =>
    rintro (_ | j) eq
    · cases eq
    · exact congrArg Nat.succ (ih (Tm.app.inj eq).2)

private theorem numeral_old (i : Nat) : old (numeral i) := by
  cases i with
  | zero => change some zeroName ≠ some operation; decide +kernel
  | succ _ => change some succName ≠ some operation; decide +kernel

private theorem numeral_typed (i : Nat) : Typing base .nil (numeral i) natTm := by
  have f := (checked (Γ := .nil) (t := .const succName) (a := .pi natTm natTm) (by decide +kernel)).typing
  induction i with
  | zero => exact (checked (by decide +kernel)).typing
  | succ i ih => exact Typing.appElim (A := natTm) (B := natTm) f ih

private theorem numeric_arg {t : Tower.Tm 0} (inside : Numeric (succApp t)) : Numeric t := by
  obtain ⟨n,eq⟩ := inside
  cases n with
  | zero => cases eq
  | succ n => exact ⟨n,(Tm.app.inj eq).2⟩

theorem numeral_discipline : Discipline base extended .nil Numeric [] [predRow] [] [audit] where
  conversions := conversions
  slots := by
    intro r mem σ near
    obtain rfl : r = predRow := List.mem_singleton.mp mem
    let i : Fin predRow.arity := (0 : Fin 1)
    have num : Numeric (σ i) := near.elim numeric_arg id
    obtain ⟨k,eq⟩ := num
    have inBase : FormationSensitive.CtxMor base predRow.telescope .nil σ := by
      intro j
      have pos : j = i := Fin.ext (by have bound := j.isLt; change j.val < 1 at bound; change j.val = 0; omega)
      subst j
      change Typing base .nil (σ i) natTm
      rw [eq]
      exact numeral_typed k
    exact ⟨fun _ j => (inBase j).includeSignature added,fun _ => inBase⟩
  oldEquations := by intro _ h; cases h
  oldRewrites := by
    intro r mem σ
    obtain rfl := List.mem_singleton.mp mem
    exact numeric_arg
  freshEquations := by intro _ h; cases h
  freshRewrites := by
    rintro r mem σ ⟨k,eq⟩
    obtain rfl := List.mem_singleton.mp mem
    exact numeral_old k (eq ▸ excludes_fresh_head (c := operation) (r := audit.left) rfl σ)

abbrev countdown := modulo base withoutEqs (fun r => r ∈ [predRow]) .nil natTm
abbrev countdownExtended := modulo extended withoutEqs (fun r => r ∈ [predRow,audit]) .nil natTm

theorem pred_qualified : predRow.Qualified base :=
  ⟨checked (by decide +kernel),checked (by decide +kernel),.refl _⟩

private theorem pred_inversion {s t : Tower.Tm 0} (edge : countdown.Step s t) : s = succApp t := by
  obtain ⟨u,v,pre,⟨r,mem,σ,_,left,right,_⟩,post⟩ := edge
  obtain rfl := List.mem_singleton.mp mem
  exact ((empty_eq pre).trans left).trans (congrArg succApp (right.symm.trans (empty_eq post)))

theorem numeral_succ (k : Nat) : countdown.Step (numeral (k+1)) (numeral k) := by
  let σ : Sub Tower.Head 1 0 := fun _ => numeral k
  have typed : FormationSensitive.CtxMor base predRow.telescope .nil σ := by
    intro i
    have pos : i = (0 : Fin 1) := Fin.ext (by
      have bound := i.isLt; change i.val < 1 at bound; change i.val = 0; omega)
    subst i
    exact numeral_typed k
  exact ⟨numeral (k+1),numeral k,.refl _,
    ⟨predRow,.head _,σ,typed,rfl,rfl,.refl _⟩,.refl _⟩

private theorem countdown_reach (n : Nat) (y : Tower.Tm 0) :
    countdown.MultiStep (numeral n) y ↔ ∃ k ≤ n, y = numeral k := by
  constructor
  · intro path
    refine @GSLT.MultiStep.rec countdown (fun a b _ => ∀ j, a = numeral j → ∃ k ≤ j, b = numeral k)
      (fun a j same => ⟨j,le_rfl,same⟩) ?_ _ _ path n rfl
    intro a b z edge _ rest j eq
    have shape := eq.symm.trans (pred_inversion edge)
    cases j with
    | zero => cases shape
    | succ j =>
      have next : b = numeral j := (Tm.app.inj shape).2.symm
      obtain ⟨k,le,e⟩ := rest j next
      exact ⟨k,Nat.le_trans le (Nat.le_succ _),e⟩
  · rintro ⟨k,le,rfl⟩
    induction n with
    | zero => obtain rfl := Nat.le_zero.mp le; exact .refl _
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le le with same | lt
      · subst k; exact .refl _
      · exact .step (numeral_succ n) (ih (Nat.lt_succ_iff.mp lt))

/-- In the extension by a vector-indexed operation, the image of the
ordinary countdown is closed. From n its full set of endpoints is 0..n. -/
theorem countdown_exact (n : Nat) (y : Tower.Tm 0) :
    countdownExtended.MultiStep (numeral n) y ↔ ∃ k ≤ n, y = numeral k := by
  have a := reach_agreement numeral_discipline natTm
  have oldSource : Numeric (numeral n) := ⟨n,rfl⟩
  exact (Iff.intro (fun h => (a.reflectStep oldSource h).2) (a.includeStep oldSource)).trans (countdown_reach n y)

theorem countdown_on_ordinary_terms (n m : Nat) :
    countdownExtended.MultiStep (numeral n) (numeral m) ↔ m ≤ n := by
  rw [countdown_exact]
  exact ⟨fun ⟨k,le,eq⟩ => numeral_injective eq ▸ le, fun le => ⟨m,le,rfl⟩⟩


/-- The finite path calculation specializes to the old objects in the
extended typed fibre, with the same native Nat as displayed sort. -/
def numericObject (k : Nat) : (fiber extended withoutEqs (fun r => r ∈ [predRow,audit]) .nil natTm).Term :=
  ⟨numeral k,(Judgment.mk ContextFormation.nil (numeral_typed k)).includeSignature added⟩

theorem countdown_fiber (n m : Nat) : (fiber extended withoutEqs (fun r => r ∈ [predRow,audit]) .nil natTm).MultiStep
    (numericObject n) (numericObject m) ↔ m ≤ n := by
  have formed : Formed extended .nil natTm :=
    ⟨_,.sort _,(checked (Γ := .nil) (t := natTm) (a := sortTm elementLevel) (by decide +kernel)).includeSignature added⟩
  refine (fiber_reach_iff extended withoutEqs (fun r => r ∈ [predRow,audit]) .nil natTm ?_ ?_ formed _ _).trans
    (countdown_on_ordinary_terms n m)
  · intro r member; cases member
  · intro r member
    rcases List.mem_cons.mp member with rfl | last
    · exact ⟨pred_qualified.left.includeSignature added,pred_qualified.right.includeSignature added,.refl _⟩
    · obtain rfl := List.mem_singleton.mp last; exact audit_qualified

open Mettapedia.TypeTheory.SimpleDependentInstitutionBridge in
/-- At a starting numeral the ordinary query model accepts precisely the numbers
at most that numeral. Transporting this independently specified predicate to
the constant-family institution agrees with the extended operational fibre. -/
theorem constant_family_query (n m : Nat) :
    let model : Set (Sigma fun _ : Nat => Nat) := {p | p.2 ≤ p.1}
    (dependentInstitution Nat).satisfies ((simpleToDependent Nat).mapSignature.obj Nat)
        (CategoryTheory.Discrete.mk model) ((simpleToDependent Nat).mapSentence.app Nat ⟨n,m⟩) ↔
      (fiber extended withoutEqs (fun r => r ∈ [predRow,audit]) .nil natTm).MultiStep
        (numericObject n) (numericObject m) := by
  dsimp only
  refine (satisfaction_iff Nat Nat _ _).trans ?_
  exact (countdown_fiber n m).symm

private theorem modern_firing : InstanceAt extended (fun r => r ∈ [predRow,audit]) .nil natTm call two :=
  ⟨audit,.tail _ (.head _),values,fields_checked,rfl,rfl,.refl _⟩

theorem new_move : countdownExtended.Step call two := ⟨_,_,.refl _,modern_firing,.refl _⟩

abbrev unsafeEquations := modulo extended (fun r => r ∈ [hide]) (fun r => r ∈ [predRow,audit]) .nil natTm

/-- Keeping the declarations and rewrite schemas fixed, add an equation
with a fresh left head and old right endpoint. Its converse now connects
two old numerals that had no finite path in the safe extension. -/
theorem converse_changes_old_reach :
    unsafeEquations.Step zeroTm two ∧ ¬ countdownExtended.MultiStep zeroTm two := by
  have hidden : InstanceAt extended (fun r => r ∈ [hide]) .nil natTm call zeroTm :=
    ⟨hide,.head _,values,fields_checked,rfl,rfl,.refl _⟩
  exact ⟨⟨call,two,.symm _ _ (.rel _ _ hidden),modern_firing,.refl _⟩,
    fun path => (by decide : ¬ (2 ≤ 0)) ((countdown_on_ordinary_terms 0 2).mp path)⟩

end Example

end Mettapedia.GSLT.LanguageDef.DependentSignatures.OperationalExtension
