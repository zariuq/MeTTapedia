module

public import Mettapedia.CategoryTheory.IndExtensionColimits

/-!
# Filtered colimits of finitary inference theories

An inference may have any finite list of premises. A translation realizes
each inference from its mapped premises, which may themselves be hypotheses.
Consequently these translations compose even when a later theory proves new
premises. Merely preserving the closed theorems of a theory is weaker.

Take the colimit of the judgments, transport every rule to it, and close
under inference. For filtered diagrams this closure is exact at finite
stages. Even with an arbitrary set of ambient hypotheses a proof has support
at one stage, along one arrow from the stage of its conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)

universe u

/-- An inference theory at a fixed object context. The judgments may
themselves carry sorts, binders and local contexts. -/
structure InferenceTheory where
  Judgment : Type u
  rule : Judgment → List Judgment → Prop

namespace InferenceTheory

/-- Relative derivability, allowing hypotheses in addition to the declared rules. -/
inductive Derives (S : InferenceTheory.{u}) (Γ : S.Judgment → Prop) : S.Judgment → Prop
  | hyp {x} : Γ x → Derives S Γ x
  | infer {x ps} : S.rule x ps → (∀ p ∈ ps, Derives S Γ p) → Derives S Γ x

abbrev Holds (S : InferenceTheory.{u}) := S.Derives (fun _ => False)

structure Translation (S T : InferenceTheory.{u}) where
  map : S.Judgment → T.Judgment
  realize : ∀ {x ps}, S.rule x ps → ∀ {Γ : T.Judgment → Prop},
    (∀ p ∈ ps, T.Derives Γ (map p)) → T.Derives Γ (map x)

namespace Translation

variable {S T U : InferenceTheory.{u}}

@[ext]
theorem ext {f g : Translation S T} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem derives (f : Translation S T) {Γ : S.Judgment → Prop} {Δ : T.Judgment → Prop}
    (hyps : ∀ y, Γ y → T.Derives Δ (f.map y)) {x : S.Judgment} (h : S.Derives Γ x) :
    T.Derives Δ (f.map x) := by
  induction h with
  | hyp p => exact hyps _ p
  | infer r _ ih => exact f.realize r ih

theorem holds (f : Translation S T) {x : S.Judgment} (h : S.Holds x) : T.Holds (f.map x) :=
  f.derives (fun _ p => p.elim) h

/-- A relative translation can be specified by one open proof per rule. -/
def ofRules (f : S.Judgment → T.Judgment)
    (proof : ∀ {x ps}, S.rule x ps → T.Derives (· ∈ ps.map f) (f x)) :
    Translation S T where
  map := f
  realize := by
    intro x ps r Γ children
    have cut : ∀ y, T.Derives (· ∈ ps.map f) y → T.Derives Γ y := by
      intro y h
      induction h with
      | hyp p =>
          obtain ⟨q, mem, rfl⟩ := List.mem_map.mp p
          exact children q mem
      | infer t _ ih => exact .infer t ih
    exact cut _ (proof r)

def id (S : InferenceTheory.{u}) : Translation S S where
  map := _root_.id
  realize {_ _} r {_} children := .infer r children

def comp (f : Translation S T) (g : Translation T U) : Translation S U where
  map := g.map ∘ f.map
  realize {_ _} r {Γ} children :=
    g.derives (Γ := fun y => U.Derives Γ (g.map y)) (fun _ h => h)
      (f.realize r fun p m => .hyp (children p m))

end Translation

instance : Category InferenceTheory.{u} where
  Hom := Translation
  id := Translation.id
  comp := Translation.comp
  id_comp _ := Translation.ext rfl
  comp_id _ := Translation.ext rfl
  assoc _ _ _ := Translation.ext rfl

def judgments : InferenceTheory.{u} ⥤ Type u where
  obj := Judgment
  map f := TypeCat.ofHom f.map
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Keep only closed theorems as facts, with no inference from new hypotheses. -/
def facts (S : InferenceTheory.{u}) : InferenceTheory.{u} where
  Judgment := S.Judgment
  rule x ps := ps = [] ∧ S.Holds x

theorem facts_iff (S : InferenceTheory.{u}) (x : S.facts.Judgment) :
    S.facts.Holds x ↔ S.Holds x := by
  constructor
  · intro h
    cases h with
    | hyp h => exact False.elim h
    | infer r _ => exact r.2
  · intro h
    exact .infer (ps := []) ⟨rfl, h⟩ (by simp)

/-- A map preserving closed consequences acts on the fact theories. -/
def ofFacts {S T : InferenceTheory.{u}} (f : S.Judgment → T.Judgment)
    (h : ∀ x, S.Holds x → T.Holds (f x)) : S.facts ⟶ T.facts where
  map := f
  realize {_ _} r {_} _ := .infer (ps := []) ⟨rfl, h _ r.2⟩ (by simp)

noncomputable section

variable {J : Type u} [SmallCategory J] (D : J ⥤ InferenceTheory.{u})

def inject (i : J) : (D.obj i).Judgment → colimit (D ⋙ judgments) :=
  colimit.ι (D ⋙ judgments) i

theorem along {i j : J} (u : i ⟶ j) (x : (D.obj i).Judgment) :
    inject D j ((D.map u).map x) = inject D i x :=
  ConcreteCategory.congr_hom (colimit.w (D ⋙ judgments) u) x

/-- All the stage inferences are present after identification of judgments.
Closing these rules permits premises from different stages. -/
def ambient : InferenceTheory.{u} where
  Judgment := colimit (D ⋙ judgments)
  rule x ps := ∃ i a qs, (D.obj i).rule a qs ∧ inject D i a = x ∧ qs.map (inject D i) = ps

def inclusion (i : J) : D.obj i ⟶ ambient D where
  map := inject D i
  realize {x ps} r {_} children := by
    refine .infer (ps := ps.map (inject D i)) ⟨i, x, ps, r, rfl, rfl⟩ ?_
    intro y mem
    obtain ⟨p, m, rfl⟩ := List.mem_map.mp mem
    exact children p m

def cocone : Cocone D where
  pt := ambient D
  ι :=
    { app := inclusion D
      naturality := by
        intro i j u
        exact Translation.ext (funext (along D u)) }

variable {D}

def descend (t : Cocone D) : ambient D ⟶ t.pt where
  map := colimit.desc (D ⋙ judgments) (judgments.mapCocone t)
  realize := by
    intro x ps r Γ children
    obtain ⟨i, x, ps, rule, rfl, rfl⟩ := r
    have along' (y : (D.obj i).Judgment) :
        colimit.desc (D ⋙ judgments) (judgments.mapCocone t) (inject D i y) =
          (t.ι.app i).map y :=
      ConcreteCategory.congr_hom (colimit.ι_desc (judgments.mapCocone t) i) y
    rw [along']
    apply (t.ι.app i).realize rule
    intro p m
    rw [← along']
    exact children _ (List.mem_map.mpr ⟨p, m, rfl⟩)

variable (D)

def isColimit : IsColimit (cocone D) where
  desc := descend
  fac t i := Translation.ext (funext fun x =>
    ConcreteCategory.congr_hom (colimit.ι_desc (judgments.mapCocone t) i) x)
  uniq := by
    intro t f hf
    apply Translation.ext
    funext x
    obtain ⟨i, a, rfl⟩ := Types.jointly_surjective _ (colimit.isColimit (D ⋙ judgments)) x
    have h := colimit.ι_desc (judgments.mapCocone t) i
    exact (congrArg (fun m : D.obj i ⟶ t.pt => m.map a) (hf i)).trans
      (ConcreteCategory.congr_hom h a).symm

/-- Restrict hypotheses along the inclusion of one stage. -/
def Local (Γ : (ambient D).Judgment → Prop) (i : J) :=
  (D.obj i).Derives (fun y => Γ (inject D i y))

def Later (Γ : (ambient D).Judgment → Prop) (i : J) (x : (D.obj i).Judgment) : Prop :=
  ∃ (j : J) (f : i ⟶ j), Local D Γ j ((D.map f).map x)

variable (Γ : (ambient D).Judgment → Prop)

lemma local_map {i j : J} (u : i ⟶ j) {x : (D.obj i).Judgment} (h : Local D Γ i x) :
    Local D Γ j ((D.map u).map x) := by
  apply (D.map u).derives _ h
  intro y p
  apply Derives.hyp
  exact (along D u y).symm ▸ p

lemma later_of_local {i : J} {x : (D.obj i).Judgment} (h : Local D Γ i x) : Later D Γ i x := by
  refine ⟨i, 𝟙 _, ?_⟩
  rw [D.map_id]
  exact h

variable [IsFilteredOrEmpty J]

lemma gather {i : J} (ps : List (D.obj i).Judgment) (hs : ∀ p ∈ ps, Later D Γ i p) :
    ∃ (j : J) (f : i ⟶ j), ∀ p ∈ ps, Local D Γ j ((D.map f).map p) := by
  induction ps with
  | nil => exact ⟨i, 𝟙 _, by simp⟩
  | cons p ps ih =>
    obtain ⟨j, f, hp⟩ := hs p List.mem_cons_self
    obtain ⟨k, g, hps⟩ := ih (fun q mem => hs q (List.mem_cons_of_mem _ mem))
    obtain ⟨l, u, v, square⟩ := IsFiltered.span f g
    refine ⟨l, f ≫ u, ?_⟩
    rw [List.forall_mem_cons]
    constructor
    · rw [D.map_comp]
      exact local_map D Γ u hp
    · intro q mem
      rw [square, D.map_comp]
      exact local_map D Γ v (hps q mem)

lemma later_of_same {i j : J} {x : (D.obj i).Judgment} {y : (D.obj j).Judgment}
    (same : inject D i x = inject D j y) (h : Later D Γ j y) : Later D Γ i x := by
  obtain ⟨k, f, hk⟩ := h
  obtain ⟨l, u, v, heq⟩ :=
    (Types.FilteredColimit.colimit_eq_iff (D ⋙ judgments)
      (i := i) (j := k) (xi := x) (xj := (D.map f).map y)).mp (same.trans (along D f y).symm)
  change (D.map u).map x = (D.map v).map ((D.map f).map y) at heq
  exact ⟨l, u, heq.symm ▸ local_map D Γ v hk⟩

lemma finite_support {x : (ambient D).Judgment} (h : (ambient D).Derives Γ x) :
    ∀ (i : J) (a : (D.obj i).Judgment), inject D i a = x → Later D Γ i a := by
  induction h with
  | hyp p =>
    intro i a ha
    apply later_of_local D Γ
    exact .hyp (ha.symm ▸ p)
  | infer r _ ih =>
    obtain ⟨i, x, ps, rule, rfl, rfl⟩ := r
    intro k b hb
    have later (p : (D.obj i).Judgment) (m : p ∈ ps) : Later D Γ i p :=
      ih (inject D i p) (List.mem_map.mpr ⟨p, m, rfl⟩) i p rfl
    obtain ⟨j, f, ready⟩ := gather D Γ ps later
    exact later_of_same D Γ hb ⟨j, f, (D.map f).realize rule ready⟩

/-- An ambient derivation, possibly mixing stages and assumptions, is
equivalent to one local derivation after a single transition. -/
theorem derives_iff {i : J} (x : (D.obj i).Judgment) :
    (ambient D).Derives Γ (inject D i x) ↔ Later D Γ i x := by
  constructor
  · intro h
    exact finite_support D Γ h i x rfl
  · rintro ⟨j, f, h⟩
    rw [← along D f x]
    exact (inclusion D j).derives (fun _ p => .hyp p) h

theorem holds_iff {i : J} (x : (D.obj i).Judgment) :
    (ambient D).Holds (inject D i x) ↔ ∃ (j : J) (f : i ⟶ j), (D.obj j).Holds ((D.map f).map x) :=
  derives_iff D (fun _ => False) x

/-- This realization uses the generated inference theory on the actual
colimit of labels. -/
abbrev realization : IndDiagram.Realization (𝟭 InferenceTheory.{u}) :=
  fun X => ⟨cocone X.F, isColimit X.F⟩

abbrev realize : Ind InferenceTheory.{u} ⥤ InferenceTheory.{u} :=
  IndDiagram.extend (𝟭 _) realization

variable {X Y : IndDiagram InferenceTheory.{u}}

def transport (f : X.value ⟶ Y.value) : ambient X.F ⟶ ambient Y.F :=
  IndDiagram.descend (𝟭 _) (realization X) (realization Y) f

theorem transport_inject {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : IndDiagram.Represents f i j a)
    (x : (X.F.obj i).Judgment) :
    (transport f).map (inject X.F i x) = inject Y.F j (a.map x) :=
  congrArg (fun g : X.F.obj i ⟶ ambient Y.F => g.map x)
    (IndDiagram.ι_descend (𝟭 _) (realization X) (realization Y) h)

/-- A change of presentation by an ind-isomorphism preserves and reflects
the entire relative consequence relation, pulling hypotheses back. -/
theorem transport_iff (e : X.value ≅ Y.value) (Δ : (ambient Y.F).Judgment → Prop)
    (x : (ambient X.F).Judgment) :
    (ambient Y.F).Derives Δ ((transport e.hom).map x) ↔
      (ambient X.F).Derives (fun y => Δ ((transport e.hom).map y)) x := by
  have inv (y : (ambient Y.F).Judgment) :
      (transport e.hom).map ((transport e.inv).map y) = y :=
    congrArg (fun g : ambient Y.F ⟶ ambient Y.F => g.map y)
      (IndDiagram.descendIso (𝟭 _) (realization X) (realization Y) e).inv_hom_id
  have left : (transport e.inv).map ((transport e.hom).map x) = x :=
    congrArg (fun g : ambient X.F ⟶ ambient X.F => g.map x)
      (IndDiagram.descendIso (𝟭 _) (realization X) (realization Y) e).hom_inv_id
  constructor
  · intro h
    have carried := (transport e.inv).derives
      (Δ := fun y => Δ ((transport e.hom).map y)) (fun y p => .hyp ((inv y).symm ▸ p)) h
    exact left ▸ carried
  · exact (transport e.hom).derives (fun _ p => .hyp p)

@[simp]
lemma transport_id (X : IndDiagram InferenceTheory.{u}) :
    transport (𝟙 X.value) = 𝟙 (ambient X.F) :=
  IndDiagram.descend_id _ (realization X)

lemma transport_comp {Z : IndDiagram InferenceTheory.{u}}
    (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) :
    transport (f ≫ g) = transport f ≫ transport g :=
  IndDiagram.descend_comp _ (realization X) (realization Y) (realization Z) f g

end
end InferenceTheory

end Mettapedia.GSLT
