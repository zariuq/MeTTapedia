module

public import Mathlib.CategoryTheory.Join.Basic

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewedFamilies
public import Mettapedia.GraphTheory.Representation.SourceAmalgamation

/-!
# When a dependent value can keep the same ordinary representation

Forget the context using the substitution into the empty context.
The resulting source amalgam tests a specific implementation promise:
one carrier, no change of code during transport, exact recovery at
each index. Changing the code, adding a run-time check and erasing
the path of an operation are three different questions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.SharedTransport

open _root_.CategoryTheory
open Mettapedia.TypeTheory.CategoryIndexedFamilyCwf
open Mettapedia.GraphTheory.Representation.SourceAmalgamation
open ReviewedFamilies

universe u v
variable {Γ : Context.{u}} (F : IndexedFamily Γ)

/-- A site may admit only some of the codes. -/
structure Encoding where
  Code : Type u
  pack : ∀ a, F.obj a → Code
  recoverable : ∀ a, Function.Injective (pack a)
  stable : ∀ {a b : Γ} (p : a ⟶ b) (x : F.obj a), pack b (F.map p x) = pack a x

abbrev eraseContext (Γ : Context.{u}) (_ : PUnit.{u+1}) := toEmpty Γ
abbrev input (_ : PUnit.{u+1}) := F
abbrev laws : Links (eraseContext Γ) (input F) := ⊥

/-- The extra equation list is empty: it is erasure of the *schema*
alone that can force a collision. -/
theorem encoding_iff : Nonempty (Encoding F) ↔ Separated (laws F) := by
  constructor
  · rintro ⟨E⟩
    let T := (Functor.const (emptyContext.{u} : Type u)).obj E.Code
    let r : ∀ i, input F i ⟶ eraseContext Γ i ⋙ T := fun _ =>
      { app := fun a => TypeCat.ofHom (E.pack a)
        naturality := by
          intro a b p
          apply ConcreteCategory.hom_ext
          exact E.stable p }
    exact (separated_iff_model (laws F)).mpr
      ⟨T, r, fun _ _ _ e => e.elim, fun _ a => E.recoverable a⟩
  · intro sep
    let inc := includeSource (laws F) PUnit.unit
    let point : emptyContext.{u} := Discrete.mk PUnit.unit
    refine ⟨{ Code := (amalgam (laws F)).obj point
              pack := fun a x => inc.app a x
              recoverable := (faithful_iff _).mpr sep PUnit.unit
              stable := ?_ }⟩
    intro a b p x
    have e : inc.app b (F.map p x) =
        (amalgam (laws F)).map (𝟙 point) (inc.app a x) :=
      ConcreteCategory.congr_hom (inc.naturality p) x
    exact e.trans ((amalgam (laws F)).map_id_apply point _)

namespace Encoding

variable {F} (E : Encoding F) {a b : Γ}

include E in
theorem injective (p : a ⟶ b) : Function.Injective (F.map p) := by
  intro x y h
  exact E.recoverable a ((E.stable p x).symm.trans
    ((congrArg (E.pack b) h).trans (E.stable p y)))

include E in
theorem parallel : ParallelInvariant F := fun p q x =>
  E.recoverable _ ((E.stable p x).trans (E.stable q x).symm)

theorem onto (full : Function.Surjective (E.pack a)) (p : a ⟶ b) :
    Function.Surjective (F.map p) := by
  intro y
  obtain ⟨x,hit⟩ := full (E.pack b y)
  exact ⟨x,E.recoverable b ((E.stable p x).trans hit)⟩

open Classical in
noncomputable def decode (a : Γ) (c : E.Code) : Option (F.obj a) :=
  if h : c ∈ Set.range (E.pack a) then some (Classical.choose h) else none

theorem decoded (a : Γ) (c : E.Code) (x : F.obj a) :
    E.decode a c = some x ↔ E.pack a x = c := by
  unfold decode
  split
  · rename_i h
    rw [Option.some.injEq, ← (E.recoverable a).eq_iff, Classical.choose_spec h, eq_comm]
  · rename_i no
    exact iff_of_false (by simp) (fun eq => no ⟨x,eq⟩)

variable {P : Type v} (R : Review F P)

open Classical in
/-- The code field itself is returned unchanged. Reconstituting the
input is an exact partial operation, not a claim of decidability. -/
noncomputable def forward (w : Set P) (p : a ⟶ b) (c : E.Code) : Option E.Code :=
  (E.decode a c).bind fun x => if R.allowed p x w then some c else none

/-- No fabricated reply, including for codes invalid at the input site. -/
theorem forward_iff (w : Set P) (p : a ⟶ b) (c d : E.Code) :
    E.forward R w p c = some d ↔
      ∃ x y, E.pack a x = c ∧ R.act w p x = some y ∧ E.pack b y = d := by
  rw [forward, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x,parsed,ok⟩
    have eq := (E.decoded ..).mp parsed
    split at ok
    · rename_i grant
      exact ⟨x,F.map p x,eq,(R.issued ..).mpr ⟨grant,rfl⟩,
        (E.stable p x).trans (eq.trans (Option.some.inj ok))⟩
    · contradiction
  · rintro ⟨x,y,h,success,eq⟩
    obtain ⟨yes,rfl⟩ := (R.issued ..).mp success
    exact ⟨x,(E.decoded ..).mpr h,by rw [ite_eq_left yes,← h,← eq,E.stable]⟩

end Encoding

namespace Nonzero

open TwoReaders _root_.CategoryTheory.Limits WalkingParallelPair

/-- Boolean inputs use codes 1 and 2. At the output, 0 is also legal. -/
def storage : Encoding codes where
  Code := Fin 3
  pack a := match a with
    | .zero => TwoReaders.encode
    | .one => id
  recoverable a := by
    cases a with
    | zero =>
      change Function.Injective TwoReaders.encode
      intro x y
      cases x <;> cases y <;> decide
    | one => exact Function.injective_id
  stable := by rintro _ _ ⟨⟩ x <;> rfl

theorem impossible_total (E : Encoding codes) : ¬ Function.Surjective (E.pack zero) := by
  intro full
  have maps : Function.Surjective TwoReaders.encode :=
    E.onto full (show zero ⟶ one from WalkingParallelPairHom.left)
  obtain ⟨v,bad⟩ := maps 0
  cases v <;> contradiction

theorem refuses_code_zero :
    storage.decode zero (0 : Fin 3) = none ∧ storage.decode one (0 : Fin 3) = some (0 : Fin 3) := by
  refine ⟨?_,(storage.decoded ..).mpr rfl⟩
  cases h : storage.decode zero (0 : Fin 3) with
  | none => rfl
  | some x =>
    have e : TwoReaders.encode x = 0 := (storage.decoded ..).mp h
    cases x <;> contradiction

theorem current_grant (w : Set (Bool × Bool)) :
    storage.forward policy w WalkingParallelPairHom.left (2 : Fin 3) = some (2 : Fin 3) ↔
      (true,false) ∈ w ∨ (true,true) ∈ w := by
  unfold Encoding.forward
  have decoded := (storage.decoded zero (2 : Fin 3) true).mpr rfl
  erw [decoded,Option.bind_some]
  split
  · rename_i ok; exact iff_of_true rfl ((approvals false true w).mp ok)
  · rename_i bad
    exact iff_of_false (by simp) (mt (approvals false true w).mpr bad)

end Nonzero

namespace CalibrationSquare

/-- Two source channels, two receiving devices. Each channel has one
directed calibration into each device. There are no return arrows. -/
abbrev D := Discrete Bool
abbrev sites : Context.{0} := Cat.of (Join D D)
abbrev domain : D ⥤ Type := (Functor.const D).obj Bool
abbrev target : D ⥤ Type := (Functor.const D).obj (Fin 3)

def translate (s t x : Bool) := TwoReaders.encode (xor (s && t) x)

def square : _root_.CategoryTheory.Prod.fst D D ⋙ domain ⟶
    _root_.CategoryTheory.Prod.snd D D ⋙ target where
  app pair := TypeCat.ofHom (translate pair.1.as pair.2.as)
  naturality {ij uv} f := by
    obtain ⟨i,j⟩ := ij
    obtain ⟨u,v⟩ := uv
    obtain rfl : i = u := obj_ext_of_isDiscrete f.1
    obtain rfl : j = v := obj_ext_of_isDiscrete f.2
    rfl

def observed : IndexedFamily sites := Join.mkFunctor domain target square

theorem local_injection {i j : sites} (f : i ⟶ j) : Function.Injective (observed.map f) := by
  cases i with
  | left i =>
    cases j with
    | left j => exact Function.injective_id
    | right j =>
      change Function.Injective (translate i.as j.as)
      have good : ∀ a b x y : Bool, translate a b x = translate a b y → x = y := by decide
      exact fun _ _ h => good _ _ _ _ h
  | right i =>
    cases j with
    | left j => exact (Join.false_of_right_to_left f).elim
    | right j => exact Function.injective_id

theorem parallel : ParallelInvariant observed := by
  rintro (_|_) (_|_) p q x
  · rfl
  · rfl
  · exact (Join.false_of_right_to_left p).elim
  · rfl

/-- Every single leg is injective and parallel maps agree. Nonetheless
one path of identifications through each device forces the two readings
of a single channel to share a code. -/
theorem incompatible : ¬ Nonempty (Encoding observed) := by
  rintro ⟨E⟩
  let leg (i j : Bool) : Join.left (Discrete.mk i) ⟶ Join.right (Discrete.mk j) :=
    Join.edge _ _
  have viaA : E.pack (.left ⟨false⟩) false = E.pack (.left ⟨true⟩) false :=
    (E.stable (leg false false) false).symm.trans (E.stable (leg true false) false)
  have viaB : E.pack (.left ⟨true⟩) false = E.pack (.left ⟨false⟩) true :=
    (E.stable (leg true true) false).symm.trans (E.stable (leg false true) true)
  exact Bool.false_ne_true (E.recoverable _ (viaA.trans viaB))

end CalibrationSquare
end Mettapedia.Languages.MeTTa.PrimeComparisons.SharedTransport
