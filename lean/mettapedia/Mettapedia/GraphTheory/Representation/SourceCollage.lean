module

public import Mettapedia.GraphTheory.Representation.SourceAmalgamation

/-!
# Keeping the sources even when the receiver identifies them

Use the collage of the representable profunctors from source schemas
to the receiving schema. The construction of the underlying category
is standard (compare Schultz et al., Algebraic Databases, Example 2.19).
Here equations are imposed only after export. We prove the universal
property for the whole instance, with varying source and target readings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GraphTheory.Representation.SourceCollage

open CategoryTheory SourceAmalgamation

universe u

variable {I B : Type u} [Category.{u} B] {A : I → Type u} [∀ i, Category.{u} (A i)]
    (K : ∀ i, A i ⥤ B)

inductive Site (_vocab : ∀ i, A i ⥤ B) : Type u
  | home (i : I) (a : A i)
  | view (b : B)

open Site

variable {K}

inductive Arrow : Site K → Site K → Type u
  | native {i} {a a' : A i} (f : a ⟶ a') : Arrow (.home i a) (.home i a')
  | exportTo {i} {a : A i} {b : B} (h : (K i).obj a ⟶ b) : Arrow (.home i a) (.view b)
  | after {b c : B} (g : b ⟶ c) : Arrow (.view b) (.view c)

namespace Arrow

def stay : ∀ s : Site K, Arrow s s
  | .home _ a => .native (𝟙 a)
  | .view b => .after (𝟙 b)

def travel : {s t z : Site K} → Arrow s t → Arrow t z → Arrow s z
  | _,_,_,.native f,.native g => .native (f ≫ g)
  | _,_,_,.native (i := i) f,.exportTo g => .exportTo ((K i).map f ≫ g)
  | _,_,_,.exportTo f,.after g => .exportTo (f ≫ g)
  | _,_,_,.after f,.after g => .after (f ≫ g)

end Arrow

instance : Category (Site K) where
  Hom := Arrow
  id := Arrow.stay
  comp := Arrow.travel
  id_comp f := by cases f <;> simp [Arrow.stay, Arrow.travel]
  comp_id f := by cases f <;> simp [Arrow.stay, Arrow.travel]
  assoc f g h := by cases f <;> cases g <;> cases h <;> simp [Arrow.travel]

variable (K)

def source (i : I) : A i ⥤ Site K where
  obj := home i
  map := Arrow.native

def receiver : B ⥤ Site K where
  obj := view
  map := Arrow.after

def publish (i : I) : source K i ⟶ K i ⋙ receiver K where
  app a := Arrow.exportTo (𝟙 _)
  naturality {a a'} f := by
    change Arrow.exportTo ((K i).map f ≫ 𝟙 _) = Arrow.exportTo (𝟙 _ ≫ (K i).map f)
    simp

/-- Identification at the receiver gives no path for rewriting the
local records backwards. -/
theorem one_way (i : I) (a : A i) (b : B) :
    IsEmpty ((receiver K).obj b ⟶ (source K i).obj a) :=
  ⟨by intro f; cases f⟩

variable {K} {X : ∀ i, A i ⥤ Type u} (L : Links K X)

def row : Site K → Type u
  | .home i a => (X i).obj a
  | .view b => Carrier L b

def move : {s t : Site K} → Arrow s t → (row L s ⟶ row L t)
  | _,_,.native (i := i) f => (X i).map f
  | _,_,.exportTo (i := i) (a := a) h => ↾(fun x => position L ⟨i,a,x,h⟩)
  | _,_,.after g => (amalgam L).map g

/-- All source tables, all cross-schema fields and the merged receiver,
in one functor. Only its last part is quotiented. -/
def archive : Site K ⥤ Type u where
  obj := row L
  map := move L
  map_id s := by
    cases s with
    | home i a => exact (X i).map_id a
    | view b => exact (amalgam L).map_id b
  map_comp := by
    intro s t z f g
    cases f with
    | @native i _ _ f =>
      cases g with
      | native g => exact (X i).map_comp f g
      | exportTo g =>
        apply ConcreteCategory.hom_ext
        intro x
        exact Quot.sound (Equation.field f x g)
    | exportTo h => cases g; rfl
    | after f =>
      cases g with
      | after g => exact (amalgam L).map_comp f g

def original (i : I) : X i ≅ source K i ⋙ archive L :=
  NatIso.ofComponents (fun a => Iso.refl ((X i).obj a)) (by
    intro a b f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

def shared : amalgam L ≅ receiver K ⋙ archive L :=
  NatIso.ofComponents (fun b => Iso.refl ((amalgam L).obj b)) (by
    intro a b f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable {Y : Site K ⥤ Type u}

def send (r : ∀ i, X i ⟶ source K i ⋙ Y) (i : I) : X i ⟶ K i ⋙ receiver K ⋙ Y :=
  r i ≫ Functor.whiskerRight (publish K i) Y ≫ (Functor.associator _ _ _).hom

theorem sent {b : B} (r : ∀ i, X i ⟶ source K i ⋙ Y) (p : Ref K X b) :
    read (send r) p = Y.map (Arrow.exportTo p.via) ((r p.src).app p.kind p.row) := by
  let y : Y.obj (.home p.src p.kind) := (r p.src).app p.kind p.row
  have e := (Y.map_comp_apply (Arrow.exportTo (𝟙 ((K p.src).obj p.kind)))
    (Arrow.after p.via) y).symm
  change _ = Y.map (Arrow.exportTo (𝟙 _ ≫ p.via)) y at e
  rw [Category.id_comp] at e
  exact e

def localPart (k : archive L ⟶ Y) (i : I) : X i ⟶ source K i ⋙ Y :=
  (original L i).hom ≫ Functor.whiskerLeft (source K i) k

theorem sent_local {b : B} (k : archive L ⟶ Y) (p : Ref K X b) :
    read (send (localPart L k)) p = k.app (.view b) (position L p) := by
  rw [sent]
  cases p with
  | mk i a x f =>
    exact (ConcreteCategory.congr_hom (k.naturality
      (show home i a ⟶ view b from Arrow.exportTo f)) x).symm

theorem respects_links (k : archive L ⟶ Y) :
    Compatible L (send (localPart L k)) := by
  intro b p q e
  rw [sent_local, sent_local, ← read_inclusion L p,
    ← read_inclusion L q, compatible_inclusion L _ _ e]

def interpret (r : ∀ i, X i ⟶ source K i ⋙ Y) (ok : Compatible L (send r)) :
    archive L ⟶ Y where
  app s := match s with
    | .home i a => (r i).app a
    | .view b => (extend L (send r) ok).app b
  naturality := by
    intro s t f
    cases f with
    | @native i _ _ f => exact (r i).naturality f
    | after g => exact (extend L (send r) ok).naturality g
    | @exportTo i a b h =>
      apply ConcreteCategory.hom_ext
      intro x
      exact sent r ⟨i,a,x,h⟩

@[simp] theorem local_interpret (r : ∀ i, X i ⟶ source K i ⋙ Y) (ok : Compatible L (send r)) :
    localPart L (interpret L r ok) = r := by
  funext i
  ext a x
  rfl

@[simp] theorem interpret_local (k : archive L ⟶ Y) :
    interpret L (localPart L k) (respects_links L k) = k := by
  ext s x
  cases s with
  | home => rfl
  | view b =>
    change Carrier L b at x
    induction x using Quot.inductionOn with
    | h p => exact sent_local L k p

/-- A compatible reading on the original records has exactly one extension
over both layers, even if the reading at the receiver is lossy. -/
def universal (Y : Site K ⥤ Type u) :
    (archive L ⟶ Y) ≃ {r : ∀ i, X i ⟶ source K i ⋙ Y // Compatible L (send r)} where
  toFun k := ⟨localPart L k,respects_links L k⟩
  invFun r := interpret L r.1 r.2
  left_inv := interpret_local L
  right_inv r := Subtype.ext (local_interpret L r.1 r.2)

theorem at_home (i : I) (a : A i) :
    Function.Bijective (((original L i).hom).app a) :=
  ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩⟩

theorem exported {b : B} (p : Ref K X b) :
    read (send (fun i => (original L i).hom)) p = position L p := by
  rw [sent]
  cases p
  rfl

/-- Changing only a receiver, preserving every original record, is
possible exactly if the destination still validates each old link.
An edit that really splits a class therefore needs a fresh projection. -/
theorem update_iff (M : Links K X) :
    (∃ h : archive L ⟶ archive M, localPart L h = fun i => (original M i).hom) ↔
      ∀ b (p q : Ref K X b), L b p q → position M p = position M q := by
  constructor
  · rintro ⟨h,hh⟩ b p q e
    have same := respects_links L h p q e
    rw [hh,exported,exported] at same
    exact same
  · intro valid
    have ok : Compatible L (send (fun i => (original M i).hom)) := by
      intro b p q e
      rw [exported,exported]
      exact valid b p q e
    exact ⟨interpret L _ ok,local_interpret L _ ok⟩

/-- Project to any receiver anew. No comparison from an earlier
receiver is assumed. The common intermediate remembers the sources. -/
theorem rebuild (M : Links K X) :
    ∃! h : archive ⊥ ⟶ archive M, localPart ⊥ h = fun i => (original M i).hom := by
  obtain ⟨h,hh⟩ := (update_iff ⊥ M).mpr (by intro b p q e; exact e.elim)
  refine ⟨h,hh,fun k hk => (universal _ _).injective (Subtype.ext ?_)⟩
  exact hk.trans hh.symm

theorem no_recovery (loss : ¬ Separated L) {M : Links K X} (sep : Separated M) :
    ¬ ∃ h : archive L ⟶ archive M, localPart L h = fun i => (original M i).hom := by
  intro update
  apply loss
  refine (separated_iff_model L).mpr ⟨amalgam M,includeSource M,?_,(faithful_iff M).mpr sep⟩
  intro b p q e
  rw [read_inclusion,read_inclusion]
  exact (update_iff L M).mp update b p q e

end Mettapedia.GraphTheory.Representation.SourceCollage
