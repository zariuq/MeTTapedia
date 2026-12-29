module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedThresholds

/-!
# Threshold translation for finite-valued modal systems

A labelled family of groups can describe successors, neighborhoods,
quorums or competing witness sets. Neither finite branching nor a
linear truth order is needed. A join across different groups may
require several different witnesses, exactly what the join table
expresses. In a simultaneous block all thresholds are updated together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

variable {X : Type z} {V : Type a} {Atom : Type u} {Label : Type v} {n : ℕ}

abbrev Frame (Label : Type v) (X : Type z) := Label → X → Set (Set X)

/-- The join of meets and its dual in the original truth lattice. -/
noncomputable def aggregate [CompleteLattice V] (mode : Mode) (choices : X → Set (Set X)) :
    (X → V) →o (X → V) :=
  match mode with
  | .someAll =>
    { toFun := fun f x => ⨆ group : choices x, ⨅ y : group.val, f y.val
      monotone' := fun _ _ h _ => iSup_mono fun _ => iInf_mono fun y => h y.val }
  | .everySome =>
    { toFun := fun f x => ⨅ group : choices x, ⨆ y : group.val, f y.val
      monotone' := fun _ _ h _ => iInf_mono fun _ => iSup_mono fun y => h y.val }

/-- Boolean operations on the rows of the translated program. -/
def alternatives (J : Joins V) (mode : Mode) (choices : X → Set (Set X)) :
    (X → Bits V) →o (X → Bits V) :=
  match mode with
  | .someAll =>
    { toFun := fun f x => close J (fun t => ∃ c ∈ choices x, ∀ y ∈ c, f y t)
      monotone' := by
        intro a b h x
        apply (close J).monotone
        rintro t ⟨c,m,all⟩
        exact ⟨c,m,fun y mem => h y t (all y mem)⟩ }
  | .everySome =>
    { toFun := fun f x t => ∀ c ∈ choices x, close J (fun u => ∃ y ∈ c, f y u) t
      monotone' := by
        intro a b h x t all c mem
        exact (close J).monotone (fun u ⟨y,m,yes⟩ => ⟨y,m,h y u yes⟩) t (all c mem) }

def logical (J : Joins V) (groups : Frame Label X) (valuation : Atom → X → Bits V) :
    Model Atom Label (Table V) X (Bits V) where
  atom := valuation
  gate := read
  modal mode label := alternatives J mode (groups label)
  store := close J

variable [CompleteLattice V]

noncomputable def valued (groups : Frame Label X) (valuation : Atom → X → V) :
    Model Atom Label (Gate V) X V where
  atom := valuation
  gate g := g
  modal mode label := aggregate mode (groups label)
  store := OrderHom.id

variable [DecidableLE V] {values : List V} (cover : ∀ v, v ∈ values)
include cover

theorem alternatives_cut (mode : Mode) (choices : X → Set (Set X)) (f : X → V) :
    alternatives (joins values) mode choices (cut ∘ f) = cut ∘ aggregate mode choices f := by
  funext x
  cases mode with
  | someAll =>
    change close (joins values) (fun u => ∃ c ∈ choices x, ∀ y ∈ c, u ≤ f y) =
      cut (⨆ c : choices x, ⨅ y : c.val, f y.val)
    rw [← close_union cover]
    apply congrArg (fun bits => close (joins values) bits)
    funext u
    apply propext
    constructor
    · rintro ⟨c,m,all⟩
      exact ⟨⟨c,m⟩,le_iInf (fun y => all _ y.property)⟩
    · rintro ⟨c,h⟩
      exact ⟨c.val,c.property,fun y mem => le_trans h (iInf_le _ (⟨y,mem⟩ : c.val))⟩
  | everySome =>
    have onGroup (c : Set X) :
        close (joins values) (fun u => ∃ y ∈ c, u ≤ f y) = cut (⨆ y : c, f y.val) := by
      rw [← close_union cover]
      apply congrArg (fun bits => close (joins values) bits)
      ext u
      exact ⟨fun ⟨y,m,h⟩ => ⟨⟨y,m⟩,h⟩,fun ⟨y,h⟩ => ⟨y.val,y.property,h⟩⟩
    funext u
    change (∀ c ∈ choices x, close (joins values) (fun t => ∃ y ∈ c, t ≤ f y) u) =
      (u ≤ ⨅ c : choices x, ⨆ y : c.val, f y.val)
    simp only [onGroup,cut]
    exact propext ⟨fun h => le_iInf fun c => h c.val c.property,
      fun h c m => le_trans h (iInf_le _ (⟨c,m⟩ : choices x))⟩

variable (groups : Frame Label X) (valuation : Atom → X → V)

theorem table_translation :
    Translation (valued groups valuation)
      (logical (joins values) groups (fun a x => cut (valuation a x))) cut (table values) where
  order := cut_le
  atom := fun _ _ => rfl
  gate := fun _ _ _ => read_table cover _ _
  modal := fun _ _ _ => alternatives_cut cover _ _ _
  store := close_cut cover
  represented := fun bits => ⟨decode bits,(close_eq cover bits).symm⟩

/-- All the threshold tests, including any number of coupled fixed
points over a possibly infinite world space. -/
theorem threshold_translation (p : Program Atom Label (Gate V) n) (env : Env X V n) (x : X) (t : V) :
    (logical (joins values) groups (fun a x => cut (valuation a x))).eval
      (translate (table values) p) (change cut env) x t ↔
      t ≤ (valued groups valuation).eval p env x := by
  rw [(table_translation cover groups valuation).eval p env]
  rfl

theorem reconstruct (p : Program Atom Label (Gate V) n) (env : Env X V n) (x : X) :
    decode ((logical (joins values) groups (fun a x => cut (valuation a x))).eval
      (translate (table values) p) (change cut env) x) =
      (valued groups valuation).eval p env x := by
  rw [(table_translation cover groups valuation).eval p env,Function.comp_apply,decode_cut]

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
