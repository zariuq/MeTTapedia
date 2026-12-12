module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.AuthoredConstructorPlaces
public import Mettapedia.Logic.Relation.FibredConversion

/-!
# The fibred declaration read off a dependent presentation

A dependent presentation has rules, equations, rewrites and a policy of typed evaluation places.
It determines a fibred declaration (`declaration`):

* **Formation is its typing.** The carrier over a context and a type holds the terms of that type
  (`Carrier`).
* **Its frames are its declared congruences.** An allowed place whose result family ignores its
  hole is a typed frame (`PlaceFrame`), and filling the frame is filling the place.
* **Its dependent congruences and its steps are laws.** A place whose family reads its hole relates
  its fillings at the sort the original filler displays, reading the relation at the hole's sort
  (`Law.dependent`). A step of the presentation's operational theory at a formed sort is a law
  (`Law.root`).

Every placed step of the presentation is a fibred conversion (`placed_conversion`). Conversely,
when every granted place has a family that ignores its hole, every fibred conversion is generated
by placed steps at its sort (`conversion_placed`), so the two readings agree (`adequacy`).

For an authored module, the policy offers a place exactly at a constructor's independent fields.
Each such place has a result family that ignores its hole (`built_constant`, `permitted_constant`),
so it is a typed frame. For length-indexed vectors, the element and tail fields of `Cons` are frames
and its length field is refused (`natVec_frames`); the authored placed steps and the fibred
conversion agree there (`natVec_adequacy`).

**The refusal of dependent fields is principled.** A field whose sort the result or a sibling reads
(`AuthoredConstructorPlaces.refuses_dependent`) is exactly a dependent place. Replacing it moves the
sort of the whole, so its congruence is no frame. It is a law that reads the relation at the
field's sort and needs the conversion of the moved sort (`Law.dependent`). Granting such a place is
a separate decision; refusing it loses no frame.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.FibredDeclaration

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open FormationSensitive
open Mettapedia.Logic.Relation.Fibred

variable {H : Type}

/-- A sort of a dependent presentation: a context, and a type in it. -/
abbrev Index (H : Type) : Type := (n : Nat) × (Ctx H n × Tm H n)

section Declaration

variable (R : Rules H)

/-- **Formation is typing**: the terms of a type in a context. -/
abbrev Carrier (i : Index H) : Type := {t : Tm H i.1 // Judgment R i.2.1 t i.2.2}

variable (allowed : (k : Nat) → (Δ : Ctx H k) → TypedPlace R Δ → Prop)

/-- **A typed frame**: an allowed place whose result family ignores its hole, with that family
formed. -/
inductive PlaceFrame : Index H → Index H → Type
  | mk {n : Nat} {Γ : Ctx H n} (p : TypedPlace R Γ) (chosen : allowed n Γ p) (B : Tm H p.scope)
      (constant : p.family = rename wk B) (formed : p.locals.Formed R Γ B) :
      PlaceFrame ⟨p.scope, (p.locals.context Γ, p.domain)⟩ ⟨n, (Γ, p.locals.closeSort B)⟩

variable {R allowed} in
/-- Filling a typed frame is filling its place. -/
def PlaceFrame.plug : {i j : Index H} → PlaceFrame R allowed i j → Carrier R i → Carrier R j
  | _, _, .mk (Γ := Γ) p _ B constant formed, x =>
      ⟨p.filled x.1, by
        have formedAt : p.locals.Formed R Γ (inst0 x.1 p.family) := by
          rw [constant, inst0_rename_wk]
          exact formed
        have typed :=
          (p.preserves x.2 x.2 (TypedPlace.stable_of_constant p constant x.1 x.1) formedAt).1
        have shown : p.display x.1 = p.locals.closeSort B := by
          simp only [TypedPlace.display, constant, inst0_rename_wk]
        exact shown ▸ typed⟩

variable (equations rewrites : Set (Schema H))

/-- **The laws**: a step of the operational theory at a formed sort, and the congruence of a place
whose family reads its hole. -/
inductive Law (rel : SortedRel (Carrier R)) : (i : Index H) → Carrier R i → Carrier R i → Prop
  | root {n : Nat} {Γ : Ctx H n} {A : Tm H n} (x y : Carrier R ⟨n, (Γ, A)⟩) :
      DependentSignatures.Formed R Γ A → (modulo R equations rewrites Γ A).Step x.1 y.1 →
        Law rel ⟨n, (Γ, A)⟩ x y
  | dependent {n : Nat} {Γ : Ctx H n} (p : TypedPlace R Γ) (chosen : allowed n Γ p)
      {l r : Tm H p.scope} (u v : Carrier R ⟨p.scope, (p.locals.context Γ, p.domain)⟩)
      (x y : Carrier R ⟨n, (Γ, p.display l)⟩) :
      (¬ ∃ B, p.family = rename wk B) → rel _ u v → u.1 = l → v.1 = r → p.Stable l r →
        x.1 = p.filled l → y.1 = p.filled r → Law rel ⟨n, (Γ, p.display l)⟩ x y

theorem Law.mono {rel rel' : SortedRel (Carrier R)} (le : rel ≤ rel') {i : Index H}
    {x y : Carrier R i} (holds : Law R allowed equations rewrites rel i x y) :
    Law R allowed equations rewrites rel' i x y := by
  cases holds with
  | root x y formed step => exact .root x y formed step
  | dependent p chosen u v x y reads related hu hv stable hx hy =>
      exact .dependent p chosen u v x y reads (le _ _ _ related) hu hv stable hx hy

/-- **The fibred declaration of a dependent presentation**: formation is typing, typed frames are
the allowed places whose family ignores the hole, and laws are steps and dependent congruences. -/
def declaration : Mettapedia.Logic.Relation.Fibred.Declaration.{0, 0, 0} (Carrier R) where
  frames := ⟨PlaceFrame R allowed, PlaceFrame.plug⟩
  laws := ⟨Law R allowed equations rewrites,
    fun _ _ le _ _ _ holds => Law.mono R allowed equations rewrites le holds⟩

variable {R allowed equations rewrites}

/-- **Every placed step is a fibred conversion**, between formed terms of the step's sort. -/
theorem placed_conversion (eqs : ∀ s ∈ equations, s.Qualified R)
    (rules : ∀ s ∈ rewrites, s.Qualified R) {n : Nat} {Γ : Ctx H n} {A x y : Tm H n}
    (step : Placed R equations rewrites allowed Γ A x y) :
    ∃ (hx : Judgment R Γ x A) (hy : Judgment R Γ y A),
      Conversion (declaration R allowed equations rewrites) ⟨n, (Γ, A)⟩ ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction step with
  | root formed step =>
      obtain ⟨hx, hy⟩ := step_preserves R equations rewrites _ _ eqs rules formed step
      exact ⟨hx, hy, contains (D := declaration R allowed equations rewrites)
        (Law.root _ _ formed step)⟩
  | @atPlace k Δ p l r chosen _ stable formed ih =>
      obtain ⟨hl, hr, inner⟩ := ih
      by_cases constant : ∃ B, p.family = rename wk B
      · obtain ⟨B, hB⟩ := constant
        have formedB : p.locals.Formed R Δ B := by
          rw [hB, inst0_rename_wk] at formed
          exact formed
        have shown : p.display l = p.locals.closeSort B := by
          simp only [TypedPlace.display, hB, inst0_rename_wk]
        rw [shown]
        let f : PlaceFrame R allowed ⟨p.scope, (p.locals.context Δ, p.domain)⟩
            ⟨k, (Δ, p.locals.closeSort B)⟩ := .mk p chosen B hB formedB
        exact ⟨(f.plug ⟨l, hl⟩).2, (f.plug ⟨r, hr⟩).2,
          frame (D := declaration R allowed equations rewrites) f inner⟩
      · obtain ⟨hx, hy⟩ := p.preserves hl hr stable formed
        exact ⟨hx, hy, contains (D := declaration R allowed equations rewrites)
          (Law.dependent p chosen ⟨l, hl⟩ ⟨r, hr⟩ ⟨_, hx⟩ ⟨_, hy⟩ constant inner rfl rfl stable rfl rfl)⟩

/-- A relation whose every step relates formed terms relates, in its equivalence closure, terms
that are equal or both formed. -/
theorem eqvGen_endpoints {α : Type} {r : α → α → Prop} {formed : α → Prop}
    (steps : ∀ {a b}, r a b → formed a ∧ formed b) {a b : α} (related : Relation.EqvGen r a b) :
    a = b ∨ (formed a ∧ formed b) := by
  induction related with
  | rel _ _ step => exact .inr (steps step)
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.elim (fun h => .inl h.symm) (fun h => .inr ⟨h.2, h.1⟩)
  | trans _ _ _ _ _ first second =>
      rcases first with rfl | ⟨fa, fb⟩
      · exact second
      · rcases second with rfl | ⟨_, fc⟩
        · exact .inr ⟨fa, fb⟩
        · exact .inr ⟨fa, fc⟩

/-- **Conversely, the fibred conversion is generated by placed steps**, when every granted place
has a family that ignores its hole. -/
theorem conversion_placed
    (allConstant : ∀ k (Δ : Ctx H k) (p : TypedPlace R Δ), allowed k Δ p → ∃ B, p.family = rename wk B)
    {i : Index H} {x y : Carrier R i}
    (related : Conversion (declaration R allowed equations rewrites) i x y) :
    Relation.EqvGen (Placed R equations rewrites allowed i.2.1 i.2.2) x.1 y.1 := by
  refine least (D := declaration R allowed equations rewrites)
    (R := fun i x y => Relation.EqvGen (Placed R equations rewrites allowed i.2.1 i.2.2) x.1 y.1)
    (fun x => .refl x.1) (fun r => .symm _ _ r) (fun r r' => .trans _ _ _ r r') ?_ ?_ related
  · intro i x y holds
    cases holds with
    | root x y formed step => exact .rel _ _ (.root formed step)
    | dependent p chosen _ _ _ _ reads => exact (reads (allConstant _ _ p chosen)).elim
  · intro i j f x y inner
    cases f with
    | @mk n Γ p chosen B constant formedB =>
        have mapped : ∀ {a b : Tm H p.scope},
            Relation.EqvGen (Placed R equations rewrites allowed (p.locals.context Γ) p.domain) a b →
              Relation.EqvGen (Placed R equations rewrites allowed Γ (p.locals.closeSort B))
                (p.filled a) (p.filled b) := by
          intro a b chain
          induction chain with
          | rel a b step =>
              have formedAt : p.locals.Formed R Γ (inst0 a p.family) := by
                rw [constant, inst0_rename_wk]
                exact formedB
              have placed := Placed.atPlace p chosen step
                (TypedPlace.stable_of_constant p constant a b) formedAt
              have shown : p.display a = p.locals.closeSort B := by
                simp only [TypedPlace.display, constant, inst0_rename_wk]
              rw [shown] at placed
              exact .rel _ _ placed
          | refl => exact .refl _
          | symm _ _ _ ih => exact .symm _ _ ih
          | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
        exact mapped inner

/-- **Adequacy of the dependent reading.** When every granted place has a family that ignores its
hole, two formed terms of one sort are converted by the fibred declaration exactly when the
presentation's placed steps at that sort relate them. -/
theorem adequacy (eqs : ∀ s ∈ equations, s.Qualified R) (rules : ∀ s ∈ rewrites, s.Qualified R)
    (allConstant : ∀ k (Δ : Ctx H k) (p : TypedPlace R Δ), allowed k Δ p → ∃ B, p.family = rename wk B)
    {n : Nat} {Γ : Ctx H n} {A : Tm H n} {x y : Carrier R ⟨n, (Γ, A)⟩} :
    Conversion (declaration R allowed equations rewrites) ⟨n, (Γ, A)⟩ x y ↔
      Relation.EqvGen (Placed R equations rewrites allowed Γ A) x.1 y.1 := by
  constructor
  · exact conversion_placed allConstant
  · intro chain
    have endpoints : ∀ {a b : Tm H n}, Placed R equations rewrites allowed Γ A a b →
        Judgment R Γ a A ∧ Judgment R Γ b A := fun step => step.preserves eqs rules
    have lifted : ∀ {a b : Tm H n}, Relation.EqvGen (Placed R equations rewrites allowed Γ A) a b →
        ∀ (ha : Judgment R Γ a A) (hb : Judgment R Γ b A),
          Conversion (declaration R allowed equations rewrites) ⟨n, (Γ, A)⟩ ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b chain
      induction chain with
      | rel a b step =>
          intro ha hb
          obtain ⟨_, _, converted⟩ := placed_conversion eqs rules step
          exact converted
      | refl => intro ha hb; exact refl _
      | symm a b _ ih => intro ha hb; exact symm (ih hb ha)
      | trans a b c first _ ih ih' =>
          intro ha hc
          have hb : Judgment R Γ b A := by
            rcases eqvGen_endpoints (r := Placed R equations rewrites allowed Γ A)
                (formed := fun t => Judgment R Γ t A) endpoints first with same | ⟨_, hb⟩
            · exact same ▸ ha
            · exact hb
          exact trans (ih ha hb) (ih' hb hc)
    exact lifted chain x.2 y.2

end Declaration

/-! ## Authored modules: declared congruences are typed frames -/

section Authored

open AuthoredConstructorPlaces

variable {R : Rules H} (D : StructuralConversionCode.RootDecoder R.computation) [DecidableEq H]
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

/-- **A place built for an authored constructor field has a family that ignores its hole.** -/
theorem built_constant {choices : FormationSensitiveElaboration.Choices H D.Code} {fuel : Nat}
    {n : Nat} {Γ : Ctx H n} {h : Header H} {σ : Sub H h.profile.arity n} {i : Fin h.profile.arity}
    {p : TypedPlace R Γ} (ok : build D choices fuel Γ h σ i = some p) :
    ∃ B, p.family = rename wk B := by
  unfold build at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain rfl := Option.some.inj ok
  exact ⟨_, rfl⟩

omit [DecidableEq H] in
theorem withField_some {n : Nat} {α : Type} {q : Request H n}
    {declared : String → Option (Header H)}
    {use : (h : Header H) → Sub H h.profile.arity n → Fin h.profile.arity → Option α} {a : α}
    (ok : q.withField declared use = some a) :
    ∃ (h : Header H) (σ : Sub H h.profile.arity n) (i : Fin h.profile.arity), use h σ i = some a := by
  unfold Request.withField at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨h, _, rest⟩ := ok
  simp only [guard] at rest
  split at rest
  · obtain ⟨_, _, rest⟩ := rest
    split at rest
    · split at rest
      · exact ⟨h, _, _, rest⟩
      · contradiction
    · contradiction
  · simp at rest

/-- **Every place an authored module's policy permits has a family that ignores its hole**: it is a
place at an independent constructor field. -/
theorem permitted_constant (atoms : ReceiptCodecs.Symbols H D.Code)
    (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (source : ModuleSource.Module) (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) (quick : (k : Nat) → List (Request H k)) {n : Nat}
    {Γ : Ctx H n} {p : TypedPlace R Γ}
    (permitted : CheckedPlacedSearch.Permits
      (authority D atoms choices fuel source globals projections qualify quick) n Γ p) :
    ∃ B, p.family = rename wk B := by
  obtain ⟨q, resolved⟩ :=
    (permits_iff D atoms choices fuel source globals projections qualify quick Γ p).mp permitted
  obtain ⟨_, _, _, built⟩ := withField_some resolved
  exact built_constant D built

end Authored

/-! ## Length-indexed vectors -/

section NatVec

open AuthoredConstructorPlaces AuthoredConstructorPlaces.NatVec
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

/-- **For `Cons`, the element and tail fields are frames, and the length field is not.** The
catalogue permits a place for the element field (request 0) and the tail field (request 2), each
with a family that ignores its hole. It refuses every request for the length field, whose sort the
result reads. -/
theorem natVec_frames :
    (∃ p, catalogue 0 ctx 0 = some p ∧ ∃ B, p.family = rename wk B) ∧
      (∃ p, catalogue 0 ctx 2 = some p ∧ ∃ B, p.family = rename wk B) ∧
      (∀ {k : Nat} (Γ : Tower.Ctx k) (fuel : Nat) (siblings : List (Tower.Tm k)),
        resolve Programs.decoder Programs.choices fuel Corpus.NatVec.source Corpus.NatVec.globals
          (fun _ _ => none) Corpus.NatVec.qualify Γ ⟨"Cons", "n", siblings⟩ = none) := by
  obtain ⟨elementSome, -, tailSome, -⟩ := accepts_fields
  refine ⟨?_, ?_, fun Γ fuel siblings => no_length_request Γ fuel siblings⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp elementSome
    exact ⟨p, hp, permitted_constant Programs.decoder atoms Programs.choices 96 Corpus.NatVec.source
      Corpus.NatVec.globals (fun _ _ => none) Corpus.NatVec.qualify requests ⟨0, hp⟩⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp tailSome
    exact ⟨p, hp, permitted_constant Programs.decoder atoms Programs.choices 96 Corpus.NatVec.source
      Corpus.NatVec.globals (fun _ _ => none) Corpus.NatVec.qualify requests ⟨2, hp⟩⟩

/-- **Adequacy on length-indexed vectors.** Under the vector module's authored policy, for any
qualified equations and rewrites, the fibred conversion of two formed terms of one sort is exactly
the equivalence generated by the authored placed steps at that sort. -/
theorem natVec_adequacy {E P : Set (Schema Tower.Head)}
    (eqs : ∀ s ∈ E, s.Qualified Programs.rules) (rules : ∀ s ∈ P, s.Qualified Programs.rules)
    {n : Nat} {Γ : Ctx Tower.Head n} {A : Tm Tower.Head n}
    {x y : Carrier Programs.rules ⟨n, (Γ, A)⟩} :
    Conversion (declaration Programs.rules (CheckedPlacedSearch.Permits catalogue) E P)
        ⟨n, (Γ, A)⟩ x y ↔
      Relation.EqvGen (Placed Programs.rules E P (CheckedPlacedSearch.Permits catalogue) Γ A)
        x.1 y.1 :=
  adequacy eqs rules fun _ _ _ chosen =>
    permitted_constant Programs.decoder atoms Programs.choices 96 Corpus.NatVec.source
      Corpus.NatVec.globals (fun _ _ => none) Corpus.NatVec.qualify requests chosen

end NatVec

/-! ## Axiom audit -/

#print axioms placed_conversion
#print axioms conversion_placed
#print axioms adequacy
#print axioms natVec_adequacy
#print axioms built_constant
#print axioms permitted_constant
#print axioms natVec_frames

end Mettapedia.GSLT.LanguageDef.DependentSignatures.FibredDeclaration
