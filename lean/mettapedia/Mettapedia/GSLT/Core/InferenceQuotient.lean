module

public import Mettapedia.GSLT.Core.InferenceColimits

/-!
# Quotienting the judgments of a finitary deductive system

Take the image of each whole rule instance, retaining the order and repetition
of its premises. This keeps any side conditions on the simultaneous instance.
Closing the image rules under deduction permits a change of representative
at every use of a premise. The corresponding closure on the original judgments
adds just unary conversions. This works relative to arbitrary hypotheses.

For a surjective reading the projection coequalizes its kernel pair in the
category of inference theories and translations by open derivations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InferenceTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

variable (S : InferenceTheory.{u}) {Y : Type u} (q : S.Judgment → Y)

/-- Image of instantiated rules, before taking deductive closure. -/
abbrev pushforward : InferenceTheory.{u} where
  Judgment := Y
  rule y ys := ∃ x ps, S.rule x ps ∧ q x = y ∧ ps.map q = ys

/-- Add conversion between representatives of the same judgment. -/
abbrev saturate : InferenceTheory.{u} where
  Judgment := S.Judgment
  rule x ps := S.rule x ps ∨ ∃ a, ps = [a] ∧ q a = q x

/-- A map of rule instances is, in particular, a translation by derived rules. -/
def Translation.ofInstances {S T : InferenceTheory.{u}} (f : S.Judgment → T.Judgment)
    (hf : ∀ x ps, S.rule x ps → T.rule (f x) (ps.map f)) : S ⟶ T where
  map := f
  realize := by
    intro x ps r Γ h
    refine .infer (hf x ps r) ?_
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact h p hp

def project : S ⟶ S.pushforward q :=
  Translation.ofInstances q (fun x ps r => ⟨x, ps, r, rfl, rfl⟩)

def toSaturation : S ⟶ S.saturate q where
  map := id
  realize {_ _} r {_} h := .infer (.inl r) h

theorem convert {Γ : S.Judgment → Prop} {x y : S.Judgment} (e : q x = q y)
    (h : (S.saturate q).Derives Γ x) : (S.saturate q).Derives Γ y := by
  refine .infer (ps := [x]) (.inr ⟨x, rfl, e⟩) ?_
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact h

/-- A translation identifying the fibers interprets every conversion. -/
def fromSaturation {T : InferenceTheory.{u}} (f : S ⟶ T)
    (hf : ∀ x y, q x = q y → f.map x = f.map y) : S.saturate q ⟶ T where
  map := f.map
  realize := by
    rintro x ps (r | ⟨a, rfl, e⟩) Γ h
    · exact f.realize r h
    · rw [← hf a x e]
      exact h a (List.mem_singleton_self _)

/-- The hypothesis condition only concerns judgments in the image. -/
theorem pushforward_iff {Γ : S.Judgment → Prop} {Δ : Y → Prop}
    (hyps : ∀ x, Δ (q x) ↔ ∃ a, Γ a ∧ q a = q x) (x : S.Judgment) :
    (S.pushforward q).Derives Δ (q x) ↔ (S.saturate q).Derives Γ x := by
  constructor
  · intro h
    suffices lift : ∀ y : (S.pushforward q).Judgment, (S.pushforward q).Derives Δ y →
        ∀ a, q a = y → (S.saturate q).Derives Γ a from lift _ h x rfl
    clear h x
    intro y h
    induction h with
    | hyp h =>
        rintro x rfl
        obtain ⟨a, ha, e⟩ := (hyps x).mp h
        exact S.convert q e (.hyp ha)
    | infer r _ ih =>
        intro x he
        obtain ⟨a, ps, ha, rfl, rfl⟩ := r
        refine S.convert q he.symm (.infer (.inl ha) ?_)
        exact fun p hp => ih (q p) (List.mem_map_of_mem hp) p rfl
  · exact (S.fromSaturation q (S.project q) (fun _ _ h => h)).derives
      (fun a ha => .hyp ((hyps a).mpr ⟨a, ha, rfl⟩))

theorem pushforward_holds (x : S.Judgment) :
    (S.pushforward q).Holds (q x) ↔ (S.saturate q).Holds x :=
  S.pushforward_iff q (Γ := fun _ => False) (Δ := fun _ => False) (by simp) x

/-- Eliminate intermediate conversions if every derivable judgment can
already change representative in this context. -/
theorem saturation_iff {Γ : S.Judgment → Prop}
    (stable : ∀ x y, q x = q y → S.Derives Γ x → S.Derives Γ y)
    (x : S.Judgment) : (S.saturate q).Derives Γ x ↔ S.Derives Γ x := by
  refine ⟨?_, (S.toSaturation q).derives (fun _ p => .hyp p)⟩
  suffices lift : ∀ a : (S.saturate q).Judgment, (S.saturate q).Derives Γ a →
      S.Derives Γ a from lift x
  intro a h
  induction h with
  | hyp h => exact .hyp h
  | infer r _ ih =>
      rcases r with r | ⟨a, rfl, e⟩
      · exact .infer r ih
      · exact stable _ _ e (ih a List.mem_cons_self)

/-- Reflection at a fixed context is exactly stability of its consequences
under a local change of representative. This includes hypothesis uses. -/
theorem reflects_iff {Γ : S.Judgment → Prop} {Δ : Y → Prop}
    (hyps : ∀ x, Δ (q x) ↔ ∃ a, Γ a ∧ q a = q x) :
    (∀ x, (S.pushforward q).Derives Δ (q x) → S.Derives Γ x) ↔
    (∀ x y, q x = q y → S.Derives Γ x → S.Derives Γ y) := by
  constructor
  · intro reflect x y e hx
    apply reflect y
    rw [← e]
    exact (S.project q).derives (fun a ha => .hyp ((hyps a).mpr ⟨a, ha, rfl⟩)) hx
  · exact fun stable x =>
      ((S.pushforward_iff q hyps x).trans (S.saturation_iff q stable x)).mp

/-- Reflection with arbitrary new hypotheses is stronger than reflection of
closed theorems. Exactly one open derivation is needed for each pair of
representatives, from one spelling as sole hypothesis to the other. -/
theorem reflects_open_iff :
    (∀ (Γ : S.Judgment → Prop) x,
      (S.pushforward q).Derives (fun y => ∃ a, Γ a ∧ q a = y) (q x) → S.Derives Γ x) ↔
    (∀ x y, q x = q y → S.Derives (· = x) y) := by
  constructor
  · intro reflect x y e
    exact reflect (· = x) y (.hyp ⟨x, rfl, e⟩)
  · intro single Γ
    apply (S.reflects_iff q (Γ := Γ) (Δ := fun y => ∃ a, Γ a ∧ q a = y)
      (fun _ => Iff.rfl)).mpr
    intro x y he hx
    exact (Translation.id S).derives (Γ := (· = x)) (Δ := Γ)
      (fun _ e => e.symm ▸ hx) (single x y he)

/-- Renaming every judgment of a proof simultaneously, including assumptions,
requires only equivariance of instances. No local conversion is assumed. -/
theorem equivariant {Γ Δ : S.Judgment → Prop} (π : S.Judgment ≃ S.Judgment)
    (rules : ∀ a ps, S.rule (π a) (ps.map π) ↔ S.rule a ps)
    (hyps : ∀ a, Δ (π a) ↔ Γ a) (a : S.Judgment) :
    S.Derives Δ (π a) ↔ S.Derives Γ a := by
  let f : S ⟶ S := Translation.ofInstances π (fun x ps => (rules x ps).mpr)
  let g : S ⟶ S := Translation.ofInstances π.symm (fun x ps h =>
    (rules _ _).mp (by simpa [List.map_map] using h))
  constructor
  · intro h
    have d := g.derives (Γ := Δ) (Δ := Γ) (fun x hx =>
      .hyp ((hyps (π.symm x)).mp (by simpa using hx))) h
    change S.Derives Γ (π.symm (π a)) at d
    rwa [π.symm_apply_apply] at d
  · exact f.derives (Γ := Γ) (Δ := Δ) (fun x hx => .hyp ((hyps x).mpr hx))

/-- The factor on judgments is all that is needed to descend a translation.
In particular a constructive readback can supply this factor. -/
def descendProjection {T : InferenceTheory.{u}} (f : S ⟶ T) (g : Y → T.Judgment)
    (fac : ∀ a, g (q a) = f.map a) : S.pushforward q ⟶ T where
  map := g
  realize := by
    rintro _ _ ⟨x, ps, h, rfl, rfl⟩ Γ children
    rw [fac]
    refine f.realize h ?_
    intro a ha
    rw [← fac]
    exact children _ (List.mem_map_of_mem ha)

/-- Transport through a commuting square. The horizontal maps may realize
a primitive inference by a derived rule. -/
def mapPushforward {T : InferenceTheory.{u}} {Z : Type u} (r : T.Judgment → Z)
    (f : S ⟶ T) (g : Y → Z) (square : ∀ x, r (f.map x) = g (q x)) :
    S.pushforward q ⟶ T.pushforward r :=
  S.descendProjection q (f ≫ T.project r) g (fun x => (square x).symm)

/-- Forgetting scope annotations and then quotienting by alpha gives the
same ordered instances as applying the composite reading in one pass. -/
theorem pushforward_comp {Z : Type u} (r : Y → Z) (z : Z) (ps : List Z) :
    ((S.pushforward q).pushforward r).rule z ps ↔
      (S.pushforward (r ∘ q)).rule z ps := by
  constructor
  · rintro ⟨_, _, ⟨x, xs, h, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨x, xs, h, rfl, (List.map_map ..).symm⟩
  · rintro ⟨x, xs, h, rfl, rfl⟩
    exact ⟨q x, xs.map q, ⟨x, xs, h, rfl, rfl⟩, rfl, List.map_map ..⟩

/-- An injective first stage changes no literal consequences, even when
the final reading identifies some of them. -/
theorem pushforward_iff_of_injective (inj : Function.Injective q) (Γ : S.Judgment → Prop)
    (x : S.Judgment) :
    (S.pushforward q).Derives (fun y => ∃ a, Γ a ∧ q a = y) (q x) ↔ S.Derives Γ x :=
  (S.pushforward_iff q (Γ := Γ) (Δ := fun y => ∃ a, Γ a ∧ q a = y)
    (fun _ => Iff.rfl) x).trans
    (S.saturation_iff q (fun _ _ he d => inj he ▸ d) x)

/-- Pairs of representatives. An inference here is an open derivation in
each coordinate from the corresponding list of hypotheses. -/
abbrev kernelPair : InferenceTheory.{u} where
  Judgment := {p : S.Judgment × S.Judgment // q p.1 = q p.2}
  rule x ps :=
    S.Derives (· ∈ ps.map (fun p => p.val.1)) x.val.1 ∧
    S.Derives (· ∈ ps.map (fun p => p.val.2)) x.val.2

def first : S.kernelPair q ⟶ S :=
  Translation.ofRules (fun p => p.val.1) (fun h => h.1)

def second : S.kernelPair q ⟶ S :=
  Translation.ofRules (fun p => p.val.2) (fun h => h.2)

theorem project_condition :
    S.first q ≫ S.project q = S.second q ≫ S.project q :=
  Translation.ext (funext fun p => p.property)

def pairLift (s : PullbackCone (S.project q) (S.project q)) :
    s.pt ⟶ S.kernelPair q where
  map x := ⟨(s.fst.map x, s.snd.map x), congrArg (fun t => Translation.map t x) s.condition⟩
  realize := by
    intro x ps r Γ h
    let pair : s.pt.Judgment → (S.kernelPair q).Judgment := fun a =>
      ⟨(s.fst.map a, s.snd.map a), congrArg (fun t => Translation.map t a) s.condition⟩
    refine .infer (ps := ps.map pair) ⟨?_, ?_⟩ ?_
    · rw [List.map_map]
      exact s.fst.realize r (fun _ ha => .hyp (List.mem_map_of_mem ha))
    · rw [List.map_map]
      exact s.snd.realize r (fun _ ha => .hyp (List.mem_map_of_mem ha))
    · intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact h a ha

def kernelPairLimit :
    IsLimit (PullbackCone.mk (S.first q) (S.second q) (S.project_condition q)) := by
  refine PullbackCone.IsLimit.mk _ (S.pairLift q) (fun _ => Translation.ext rfl)
    (fun _ => Translation.ext rfl) ?_
  intro s m l r
  exact Translation.ext (funext fun x => Subtype.ext (Prod.ext
    (congrArg (fun t => Translation.map t x) l)
    (congrArg (fun t => Translation.map t x) r)))

/-- For an onto reading the image theory is the coequalizer of the two
projections. Choice is used only to select representatives in this result. -/
noncomputable def quotientColimit (onto : Function.Surjective q) :
    IsColimit (Cofork.ofπ (S.project q) (S.project_condition q)) := by
  apply Cofork.IsColimit.mk'
  intro s
  let g := s.π.map ∘ Function.surjInv onto
  have fac (a : S.Judgment) : g (q a) = s.π.map a :=
    congrArg (fun f : S.kernelPair q ⟶ s.pt => f.map
      (⟨(Function.surjInv onto (q a), a), Function.surjInv_eq onto _⟩ :
        (S.kernelPair q).Judgment)) s.condition
  refine ⟨S.descendProjection q s.π g fac, Translation.ext (funext fac), ?_⟩
  intro m hm
  refine Translation.ext (funext fun y => ?_)
  obtain ⟨a, rfl⟩ := onto y
  exact (congrArg (fun f => Translation.map f a) hm).trans (fac a).symm

/-! ## Uniform permutations and local conversion

For any family of distinct spellings `I a` of a single expression,
write `(a, some t)` for P(a,t) and `(a, none)` for Q(a).
The axioms are P(a,I a). The only other instances infer Q(a) from
P(a,I b) when a and b are different. The distinction between these
two uses of names matters even if every permutation acts uniformly.
-/

namespace BinderExample

variable {A X Y : Type u} (I : A ↪ X)

inductive Rule : A × Option X → List (A × Option X) → Prop
  | start (a : A) : Rule (a, some (I a)) []
  | finish (a b : A) : a ≠ b → Rule (a, none) [(a, some (I b))]

abbrev theory : InferenceTheory.{u} where
  Judgment := A × Option X
  rule := Rule I

def rename (π : Equiv.Perm A) (ρ : Equiv.Perm X) : Equiv.Perm (A × Option X) :=
  Equiv.prodCongr π (Equiv.optionCongr ρ)

theorem rename_rule (π : Equiv.Perm A) (ρ : Equiv.Perm X) (comm : ∀ a, ρ (I a) = I (π a))
    {x ps} (r : Rule I x ps) : Rule I (rename π ρ x) (ps.map (rename π ρ)) := by
  cases r with
  | start a =>
      change Rule I (π a, some (ρ (I a))) []
      rw [comm]
      exact .start _
  | finish a b ne =>
      change Rule I (π a, none) [(π a, some (ρ (I b)))]
      rw [comm]
      exact .finish _ _ (π.injective.ne ne)

theorem uniform (π : Equiv.Perm A) (ρ : Equiv.Perm X) (comm : ∀ a, ρ (I a) = I (π a))
    (x : A × Option X) : (theory I).Holds (rename π ρ x) ↔ (theory I).Holds x := by
  refine (theory I).equivariant (rename π ρ) ?_ (fun _ => Iff.rfl) x
  intro a ps
  refine ⟨fun h => ?_, rename_rule I π ρ comm⟩
  have inv (a : A) : ρ.symm (I a) = I (π.symm a) := by
    apply ρ.injective
    simp [comm]
  have r := rename_rule I π.symm ρ.symm inv h
  change Rule I ((rename π ρ).symm (rename π ρ a))
    ((ps.map (rename π ρ)).map (rename π ρ).symm) at r
  simpa [List.map_map] using r

theorem literal_iff (x : (theory I).Judgment) : (theory I).Holds x ↔ x.2 = some (I x.1) := by
  constructor
  · intro h
    induction h with
    | hyp h => cases h
    | infer r _ ih =>
        cases r with
        | start => rfl
        | finish a b ne =>
            exact (ne (I.injective (Option.some.inj (ih _ List.mem_cons_self)).symm)).elim
  · rcases x with ⟨a, t⟩
    change t = some (I a) → _
    rintro rfl
    exact .infer (.start _) (by simp)

theorem separation (q : X → Y) {a b : A} (ne : a ≠ b) (same : q (I a) = q (I b)) :
    let read : A × Option X → A × Option Y := Prod.map id (Option.map q)
    ((theory I).pushforward read).Holds (a, none) ∧
      ¬ ∃ x, (theory I).Holds x ∧ read x = (a, none) := by
  intro read
  constructor
  · refine ((theory I).pushforward_holds read (a, none)).mpr ?_
    refine .infer (.inl (.finish a b ne)) ?_
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact (theory I).convert read (x := (a, some (I a)))
      (congrArg (fun y => (a, some y)) same) (.infer (.inl (.start a)) (by simp))
  · rintro ⟨⟨c, t⟩, h, e⟩
    have ht : t = some (I c) := (literal_iff I _).mp h
    subst t
    cases e

end BinderExample

end Mettapedia.GSLT.InferenceTheory
