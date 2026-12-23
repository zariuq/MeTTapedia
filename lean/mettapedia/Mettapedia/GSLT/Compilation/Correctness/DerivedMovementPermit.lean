module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementOriginal

/-!
# Which firings can be erased?

The term action alone gives a necessary endpoint test. A declaration
of permitted images is needed as well. The policy keeping every
original key is conservative at those keys, including on failure.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

/-- A request for no commitment. A literal deletion and a displayed
explanation are different observations, even at equal terms. -/
inductive Quiet where
  | erase
  | explain (proof : Proof)

namespace Quiet

variable (Y : Object) (f : Pattern → Pattern) (c : Command)

def image : Quiet → Option (Image Y f c)
  | .erase =>
    if h : f c.first = f c.last then some ⟨[],(nil ..).mpr h,fun _ => rfl⟩
    else none
  | .explain p =>
    if h : p.verify Y.stage.provider Y.stage.definition (.conv (f c.first) (f c.last)) then
      some ⟨[.convert (f c.first) (f c.last) p],
        (cons ..).mpr ⟨rfl,h,(nil ..).mpr rfl⟩,fun _ => rfl⟩
    else none

theorem deletion : (image Y f c .erase).isSome ↔ f c.first = f c.last := by
  rw [image]
  split <;> simp_all

theorem explanation (p : Proof) :
    (image Y f c (.explain p)).isSome ↔
      p.verify Y.stage.provider Y.stage.definition (.conv (f c.first) (f c.last)) := by
  rw [image]
  split <;> simp_all

theorem possible : (∃ h, (image Y f c h).isSome) ↔
    Equivalent Y.stage.provider Y.stage.definition (f c.first) (f c.last) := by
  constructor
  · rintro ⟨h,yes⟩
    cases h with
    | erase =>
      rw [deletion] at yes
      exact ⟨0,yes⟩
    | explain p =>
      exact (Proof.verified_iff _ _ (.conv _ _)).mp ⟨p,(explanation ..).mp yes⟩
  · intro eq
    obtain ⟨p,h⟩ := (Proof.verified_iff Y.stage.provider Y.stage.definition
      (.conv (f c.first) (f c.last))).mpr eq
    exact ⟨.explain p,(explanation ..).mpr h⟩

theorem silent {k : Quiet} {b : Image Y f c} (ok : image Y f c k = some b) :
    Silent b.steps := by
  cases k <;> rw [image] at ok <;> split at ok <;> cases ok <;> rfl

variable {X : Object} {κ : Type}

/-- The interpretation must explicitly provide permission to use a
quiet image. A failed positive request is never tried as a deletion. -/
def reader (authorize : Command → κ → Option Quiet) : Reader X Y κ where
  term := f
  read t k := (authorize t.val k).bind (image Y f t.val)

theorem read_iff (authorize : Command → κ → Option Quiet) (t : Ticket X) (k : κ) :
    ((reader Y f authorize).read t k).isSome ↔
      ∃ choice, authorize t.val k = some choice ∧ (image Y f t.val choice).isSome := by
  simp only [reader,Option.isSome_iff_exists,Option.bind_eq_some_iff]
  rw [exists_comm]
  exact exists_congr fun _ => exists_and_left

end Quiet

namespace Reader

variable {X Y : Object} {κ ι : Type} (r : Reader X Y κ)
    (authorize : Command → ι → Option Quiet)

def extend : Reader X Y (κ ⊕ ι) where
  term := r.term
  read t
    | .inl k => r.read t k
    | .inr i => (authorize t.val i).bind (Quiet.image Y r.term t.val)

theorem explicit (c : Command) (ys : Word) :
    (r.extend authorize).view.sends c ys ↔ r.view.sends c ys ∨
      c.valid X.stage ∧ ∃ i opt b, authorize c i = some opt ∧
        Quiet.image Y r.term c opt = some b ∧ b.steps = ys := by
  constructor
  · rintro ⟨valid,k,b,hit,eq⟩
    cases k with
    | inl l => exact .inl ⟨valid,l,b,hit,eq⟩
    | inr i =>
      obtain ⟨opt,h,ok⟩ := Option.bind_eq_some_iff.mp hit
      exact .inr ⟨valid,i,opt,b,h,ok,eq⟩
  rintro (⟨valid,k,b,hit,rfl⟩|⟨valid,i,opt,b,h,ok,rfl⟩)
  · exact ⟨valid,.inl k,b,hit,rfl⟩
  exact ⟨valid,.inr i,b,Option.bind_eq_some_iff.mpr ⟨_,h,ok⟩,rfl⟩

theorem original (cs : List (Ticket X)) (ks : List κ) :
    (r.extend authorize).replay cs (ks.map Sum.inl) = r.replay cs ks := by
  induction cs generalizing ks with
  | nil => cases ks <;> rfl
  | cons c cs ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      rw [List.map_cons,replay,replay,ih]
      rfl

theorem conservative (p : Path X.stage) (ks : List κ) :
    (r.extend authorize).result p (ks.map Sum.inl) = r.result p ks := by
  apply Option.ext
  intro q
  rw [returned,returned,original]
  rfl

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
