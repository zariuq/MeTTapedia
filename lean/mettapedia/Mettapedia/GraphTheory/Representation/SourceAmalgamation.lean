module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Logic.Relation

/-!
# Amalgamating instances of different schemas

Each source has its own schema, instance and vocabulary map. A reference
is a source occurrence followed by a path of the receiving schema. Only
two things impose equations: navigating a source field, and a declared
identification. An assertion *about* two objects can instead be a record
with two references. It imposes no equation.

Before identifications this is the coproduct of left Kan extensions. The
presentation below also gives an exact test for the injectivity of each
source map after identifications, without assuming the schema maps full
or faithful. The test is on source records, not on their printed labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GraphTheory.Representation.SourceAmalgamation

open CategoryTheory

universe u

variable {I B : Type u} [Category.{u} B] {A : I → Type u} [∀ i, Category.{u} (A i)]
  (K : ∀ i, A i ⥤ B) (X : ∀ i, A i ⥤ Type u)

/-- One occurrence seen through a typed sequence of fields. -/
structure Ref (b : B) where
  src : I
  kind : A src
  row : (X src).obj kind
  via : (K src).obj kind ⟶ b

variable {K X} {b c d : B}

def Ref.follow (p : Ref K X b) (f : b ⟶ c) : Ref K X c :=
  ⟨p.src, p.kind, p.row, p.via ≫ f⟩

@[simp] theorem Ref.follow_id (p : Ref K X b) : p.follow (𝟙 b) = p := by
  simp [follow]

@[simp] theorem Ref.follow_comp (p : Ref K X b) (f : b ⟶ c) (g : c ⟶ d) :
    (p.follow f).follow g = p.follow (f ≫ g) := by
  simp [follow]

variable (K X)

def origin (i : I) (a : A i) (x : (X i).obj a) : Ref K X ((K i).obj a) :=
  ⟨i, a, x, 𝟙 _⟩

abbrev Links := ∀ b, Ref K X b → Ref K X b → Prop

variable {K X} (L : Links K X)

/-- The generators include all *forward* images of a link. An incoming
reference is not an inverse field unless the schema says so. -/
inductive Equation : ∀ {b : B}, Ref K X b → Ref K X b → Prop
  | field {i : I} {a a' : A i} {b : B} (f : a ⟶ a') (x : (X i).obj a)
      (g : (K i).obj a' ⟶ b) :
      Equation ⟨i, a, x, (K i).map f ≫ g⟩ ⟨i, a', (X i).map f x, g⟩
  | share {b c : B} {p q : Ref K X b} (h : L b p q) (f : b ⟶ c) :
      Equation (p.follow f) (q.follow f)

abbrev Carrier (b : B) := Quot (@Equation _ _ _ _ _ K X L b)

def position (p : Ref K X b) : Carrier L b := Quot.mk _ p

theorem eq_iff (p q : Ref K X b) :
    position L p = position L q ↔ Relation.EqvGen (Equation L) p q :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem equation_map {p q : Ref K X b} (e : Equation L p q) (f : b ⟶ c) :
    Equation L (p.follow f) (q.follow f) := by
  cases e with
  | field g x k => simpa [Ref.follow] using Equation.field (L := L) g x (k ≫ f)
  | share h g => simpa using Equation.share (L := L) h (g ≫ f)

def along (f : b ⟶ c) : Carrier L b → Carrier L c :=
  Quot.lift (fun p => position L (p.follow f))
    (fun _ _ h => Quot.sound (equation_map L h f))

def amalgam : B ⥤ Type u where
  obj := Carrier L
  map f := ↾(along L f)
  map_id b := by
    ext x
    induction x using Quot.inductionOn with
    | h p =>
      change position L (p.follow (𝟙 b)) = position L p
      rw [Ref.follow_id]
  map_comp f g := by
    ext x
    induction x using Quot.inductionOn with
    | h p =>
      change position L (p.follow (f ≫ g)) = position L ((p.follow f).follow g)
      rw [Ref.follow_comp]

def includeSource (i : I) : X i ⟶ K i ⋙ amalgam L where
  app a := ↾(fun x => position L (origin K X i a x))
  naturality {a a'} f := by
    ext x
    change position L (origin K X i a' ((X i).map f x)) =
      position L ((origin K X i a x).follow ((K i).map f))
    apply Eq.symm
    apply Quot.sound
    simpa [Ref.follow, origin] using Equation.field (L := L) f x (𝟙 _)

variable {Y : B ⥤ Type u}

/-- Interpret a path after interpreting its original record. -/
def read (r : ∀ i, X i ⟶ K i ⋙ Y) (p : Ref K X b) : Y.obj b :=
  Y.map p.via ((r p.src).app p.kind p.row)

theorem read_follow (r : ∀ i, X i ⟶ K i ⋙ Y) (p : Ref K X b) (f : b ⟶ c) :
    read r (p.follow f) = Y.map f (read r p) := by
  simp only [read, Ref.follow, Functor.map_comp]
  rfl

def Compatible (r : ∀ i, X i ⟶ K i ⋙ Y) :=
  ∀ ⦃b⦄ (p q : Ref K X b), L b p q → read r p = read r q

theorem respects {r : ∀ i, X i ⟶ K i ⋙ Y} (ok : Compatible L r)
    {p q : Ref K X b} (e : Equation L p q) : read r p = read r q := by
  cases e with
  | @field i a a' b f x g =>
    have h := ConcreteCategory.congr_hom ((r i).naturality f) x
    change (r i).app a' ((X i).map f x) = Y.map ((K i).map f) ((r i).app a x) at h
    simp only [read, Functor.map_comp, types_comp_apply, h]
  | share h f => rw [read_follow, read_follow, ok _ _ h]

def extend (r : ∀ i, X i ⟶ K i ⋙ Y) (ok : Compatible L r) : amalgam L ⟶ Y where
  app _ := ↾(Quot.lift (read r) (fun _ _ => respects L ok))
  naturality {_ _} f := by
    ext x
    induction x using Quot.inductionOn with
    | h p => exact read_follow r p f

theorem read_inclusion (p : Ref K X b) :
    read (includeSource L) p = position L p := by
  change position L ((origin K X p.src p.kind p.row).follow p.via) = _
  simp [origin, Ref.follow]

theorem compatible_inclusion : Compatible L (includeSource L) := by
  intro b p q h
  rw [read_inclusion, read_inclusion]
  exact Quot.sound (by simpa using Equation.share (L := L) h (𝟙 _))

def restrict (k : amalgam L ⟶ Y) (i : I) : X i ⟶ K i ⋙ Y :=
  includeSource L i ≫ Functor.whiskerLeft (K i) k

theorem read_restrict (k : amalgam L ⟶ Y) (p : Ref K X b) :
    read (restrict L k) p = k.app b (position L p) := by
  rw [← read_inclusion]
  exact (ConcreteCategory.congr_hom (k.naturality p.via)
    ((includeSource L p.src).app p.kind p.row)).symm

theorem compatible_restrict (k : amalgam L ⟶ Y) : Compatible L (restrict L k) := by
  intro b p q e
  rw [read_restrict, read_restrict, ← read_inclusion L p,
    ← read_inclusion L q, compatible_inclusion L _ _ e]

@[simp] theorem restrict_extend (r : ∀ i, X i ⟶ K i ⋙ Y) (ok : Compatible L r) :
    restrict L (extend L r ok) = r := by
  funext i
  ext a x
  change read r (origin K X i a x) = _
  simp only [origin, read, Functor.map_id]
  rfl

@[simp] theorem extend_restrict (k : amalgam L ⟶ Y) :
    extend L (restrict L k) (compatible_restrict L k) = k := by
  ext b x
  induction x using Quot.inductionOn with
  | h p => exact read_restrict L k p

/-- An interpretation of the common instance is precisely a family of
native interpretations satisfying the declared identifications. -/
def universal (Y : B ⥤ Type u) :
    (amalgam L ⟶ Y) ≃ {r : ∀ i, X i ⟶ K i ⋙ Y // Compatible L r} where
  toFun k := ⟨restrict L k, compatible_restrict L k⟩
  invFun r := extend L r.val r.property
  left_inv := extend_restrict L
  right_inv r := Subtype.ext (restrict_extend L r.val r.property)

/-- Equations surviving *every* compatible reading are precisely those
forced by field navigation and the named links, closed under zigzags. -/
theorem forced_iff (p q : Ref K X b) :
    (∀ (T : B ⥤ Type u) (r : ∀ i, X i ⟶ K i ⋙ T), Compatible L r → read r p = read r q) ↔
      Relation.EqvGen (Equation L) p q := by
  rw [← eq_iff]
  constructor
  · intro h
    have e := h (amalgam L) (includeSource L) (compatible_inclusion L)
    rw [read_inclusion, read_inclusion] at e
    exact e
  · intro e T r ok
    exact congrArg ((extend L r ok).app b) e

def Separated :=
  ∀ (i : I) (a : A i) (x y : (X i).obj a),
    Relation.EqvGen (Equation L) (origin K X i a x) (origin K X i a y) → x = y

theorem faithful_iff :
    (∀ i a, Function.Injective ((includeSource L i).app a)) ↔ Separated L :=
  ⟨fun h i a _ _ e => h i a ((eq_iff L _ _).mpr e),
   fun h i a _ _ e => h i a _ _ ((eq_iff L _ _).mp e)⟩

/-- It suffices to find *one* joint model distinguishing each source's
records. Conversely no implementation respecting the links can repair a
collapse forced in the universal one. -/
theorem separated_iff_model :
    Separated L ↔ ∃ (T : B ⥤ Type u) (r : ∀ i, X i ⟶ K i ⋙ T),
      Compatible L r ∧ ∀ i a, Function.Injective ((r i).app a) := by
  constructor
  · intro h
    exact ⟨amalgam L, includeSource L, compatible_inclusion L, (faithful_iff L).mpr h⟩
  · rintro ⟨T, r, ok, inj⟩ i a x y e
    have same := (forced_iff L _ _).mpr e T r ok
    apply inj i a
    simp only [origin, read, Functor.map_id] at same
    exact same

/-- Comparison from the less identified to the more identified instance.
This map does not in general have a retraction. -/
def identify {N : Links K X} (h : L ≤ N) : amalgam L ⟶ amalgam N :=
  extend L (includeSource N) (fun b p q e => compatible_inclusion N p q (h b p q e))

theorem identify_position {N : Links K X} (h : L ≤ N) (p : Ref K X b) :
    (identify L h).app b (position L p) = position N p :=
  read_inclusion N p

theorem identify_comp {M N : Links K X} (h : L ≤ M) (g : M ≤ N) :
    identify L h ≫ identify M g = identify L (h.trans g) := by
  ext b x
  induction x using Quot.inductionOn with
  | h p =>
    change (identify M g).app b ((identify L h).app b (position L p)) =
      (identify L (h.trans g)).app b (position L p)
    rw [identify_position, identify_position, identify_position]

theorem separated_of_le {N : Links K X} (h : L ≤ N) (ok : Separated N) :
    Separated L :=
  (separated_iff_model L).mpr ⟨amalgam N, includeSource N,
    fun b p q e => compatible_inclusion N p q (h b p q e), (faithful_iff N).mpr ok⟩

end Mettapedia.GraphTheory.Representation.SourceAmalgamation
