module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.ReceiptCodecs
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.TypedPlaces

/-! # Finite evidence for result-family formation at a dependent place

Each local binder requires both formation of the dependent product in the
preceding context and formation of its body in the extended context. The
certificate supplies a universe and a structural typing replay at each level.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlaceFormation

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open RelativeBindingTelescope (Locals)
open Mettapedia.OSLF.Binding.WireCodec
variable {H : Type} {R : Rules H} {n : Nat} (D : StructuralConversionCode.RootDecoder R.computation)

abbrev SortCode (k : Nat) := H × ReceiptCodecs.TypeData H D.Code k

def LocalCode : {k : Nat} → Locals H n k → Type
  | _, .empty => SortCode D n
  | _, .snoc (k := k) previous _ => LocalCode previous × SortCode D (k+1)

variable (atoms : ReceiptCodecs.Symbols H D.Code)

def sortCodec (k : Nat) : Codec (SortCode D k) := Codec.prod atoms.head (ReceiptCodecs.typing atoms k)

def localCodec : {k : Nat} → (place : Locals H n k) → Codec (LocalCode D place)
  | _,.empty => sortCodec D atoms n
  | _,.snoc earlier _ => Codec.prod (localCodec earlier) (sortCodec D atoms _)

variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

def sortCheck (Γ : Ctx H n) (a : Tm H n) (c : SortCode D n) :=
  decide (R.isUniverse c.1) && StructuralTypingReplay.check R (FormationSensitiveChecking.conversionCheck D)
    Γ a (.head c.1) c.2

theorem sort_sound (Γ : Ctx H n) (a : Tm H n) (c : SortCode D n) (ok : sortCheck D Γ a c = true) :
    FormationSensitive.Typing R Γ a (.head c.1) ∧ R.isUniverse c.1 := by
  obtain ⟨hu,typed⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨StructuralTypingReplay.check_sound R (FormationSensitiveChecking.conversionCheck D)
    (fun checked => StructuralConversionCode.Code.check_sound D checked) c.2 typed,of_decide_eq_true hu⟩

theorem sort_complete (Γ : Ctx H n) (a : Tm H n) (u : H)
    (typed : FormationSensitive.Typing R Γ a (.head u)) (univ : R.isUniverse u) :
    ∃ c, sortCheck D Γ a c = true := by
  obtain ⟨proof,ok⟩ := StructuralTypingReplay.check_complete R (FormationSensitiveChecking.conversionCheck D)
    (fun cv => (StructuralConversionCode.Code.conversion_iff_checked D).mp cv) typed
  exact ⟨(u,proof),Bool.and_eq_true_iff.mpr ⟨decide_eq_true univ,ok⟩⟩

def localCheck (Γ : Ctx H n) : {k : Nat} → (loc : Locals H n k) → Tm H k → LocalCode D loc → Bool
  | _,.empty,a,c => sortCheck D Γ a c
  | _,.snoc earlier dom,a,c =>
    localCheck Γ earlier (.pi dom a) c.1 && sortCheck D (.snoc (earlier.context Γ) dom) a c.2

theorem local_sound (Γ : Ctx H n) {k : Nat} (loc : Locals H n k) (a : Tm H k) (c : LocalCode D loc)
    (ok : localCheck D Γ loc a c = true) : loc.Formed R Γ a := by
  induction loc with
  | empty =>
    obtain ⟨typing,isU⟩ := sort_sound D Γ a c ok
    exact .empty typing isU
  | snoc t dom ih =>
    obtain ⟨earlier,later⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨typing,isU⟩ := sort_sound D _ a c.2 later
    exact .snoc (ih (.pi dom a) c.1 earlier) typing isU

theorem local_complete (Γ : Ctx H n) {k : Nat} {loc : Locals H n k} {a : Tm H k} (typed : loc.Formed R Γ a) :
    ∃ c, localCheck D Γ loc a c = true := by
  induction typed with
  | empty typing isU => exact sort_complete D Γ _ _ typing isU
  | snoc _ typing isU ih =>
    obtain ⟨before,checkBefore⟩ := ih
    obtain ⟨after,checkAfter⟩ := sort_complete D _ _ _ typing isU
    exact ⟨(before,after),Bool.and_eq_true_iff.mpr ⟨checkBefore,checkAfter⟩⟩

def formedAt (Γ : Ctx H n) {k : Nat} (loc : Locals H n k) (a : Tm H k) (packet : Data) :=
  ((localCodec D atoms loc).get packet).any (localCheck D Γ loc a)

theorem formed_iff (Γ : Ctx H n) {k : Nat} (loc : Locals H n k) (a : Tm H k) :
    loc.Formed R Γ a ↔ ∃ raw, formedAt D atoms Γ loc a raw = true := by
  constructor
  · intro formed
    obtain ⟨c,checked⟩ := local_complete D Γ formed
    exact ⟨(localCodec D atoms loc).put c,by simp [formedAt,Codec.get_put,checked]⟩
  · rintro ⟨raw,h⟩
    obtain ⟨c,_,checked⟩ := (Option.any_eq_true ..).mp h
    exact local_sound D Γ loc a c checked

def stableAt (Γ : Ctx H n) (p : TypedPlace R Γ) (l r : Tm H p.scope) (raw : Data) :=
  ((ReceiptCodecs.conversion atoms p.scope).get raw).any (fun c =>
    c.check R.headEq D.decode (inst0 r p.family) (inst0 l p.family))

omit [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] in
theorem stable_iff (Γ : Ctx H n) (p : TypedPlace R Γ) (l r : Tm H p.scope) :
    p.Stable l r ↔ ∃ raw, stableAt D atoms Γ p l r raw = true := by
  constructor
  · intro ok
    obtain ⟨c,validated⟩ := (StructuralConversionCode.Code.conversion_iff_checked D).mp ok
    exact ⟨(ReceiptCodecs.conversion atoms _).put c,by simp [stableAt,Codec.get_put,validated]⟩
  · rintro ⟨raw,h⟩
    obtain ⟨c,_,checked⟩ := (Option.any_eq_true ..).mp h
    exact StructuralConversionCode.Code.check_sound D checked

end Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlaceFormation
