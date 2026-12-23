module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveReuse

/-!
# Proof contents and the origin of a selected occurrence

An insertion history includes the increasing map of old positions.
Equal copies can admit different such maps. Agreement with a given
history need only be checked at addresses the record actually uses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Claim)
open Paths (Mode)

variable {m : Mode} {a b c : m.Offers}

def extent (a : m.Offers) : Claim → Nat
  | .holds .step => a.1.length
  | .holds .equation => a.2.1.length
  | .path => a.2.2.length
  | .apart => 0

structure Growth (a b : m.Offers) where
  position : Addresses
  keeps : Preserves a b position
  order : ∀ k, StrictMonoOn (position k) (Set.Iio (extent a k))

namespace Growth

def identity (a : m.Offers) : Growth a a where
  position _ := id
  keeps := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩
  order _ := strictMono_id.strictMonoOn _

def extend (a extra : m.Offers) : Growth a (append a extra) where
  position _ := id
  keeps := Primitive.keeps a extra
  order _ := strictMono_id.strictMonoOn _

private theorem range {α : Type} {xs ys : List α} {f : Nat → Nat}
    (keep : ∀ i w, xs[i]? = some w → ys[f i]? = some w)
    {i : Nat} (h : i < xs.length) : f i < ys.length :=
  (List.getElem?_eq_some_iff.mp (keep i _ (List.getElem?_eq_getElem h))).choose

theorem bound (u : Growth a b) {k : Claim} {i : Nat} (h : i < extent a k) :
    u.position k i < extent b k := by
  cases k with
  | holds z =>
    cases z with
    | step => exact range u.keeps.1 h
    | equation => exact range u.keeps.2.1 h
  | path => exact range u.keeps.2.2 h
  | apart => exact False.elim (Nat.not_lt_zero _ h)

def comp (u : Growth a b) (v : Growth b c) : Growth a c where
  position k := v.position k ∘ u.position k
  keeps := ⟨fun _ _ h => v.keeps.1 _ _ (u.keeps.1 _ _ h),
    fun _ _ h => v.keeps.2.1 _ _ (u.keeps.2.1 _ _ h),
    fun _ _ h => v.keeps.2.2 _ _ (u.keeps.2.2 _ _ h)⟩
  order k := fun _ hi _ hj lt => v.order k (u.bound hi) (u.bound hj) (u.order k hi hj lt)

def send (u : Growth a b) (r : Record m) := (relocate u.position).send r

theorem send_id (r : Record m) : (identity a).send r = r := Image.send_id _

theorem send_comp (u : Growth a b) (v : Growth b c) (r : Record m) :
    (u.comp v).send r = v.send (u.send r) := (move_twice u.position v.position r).symm

end Growth

def addressOf : Choice m → Option (Claim × Nat)
  | .step i _ => some (.holds .step,i)
  | .equation i _ => some (.holds .equation,i)
  | .path i _ => some (.path,i)
  | .apart => none

def used (r : Record m) : List (Claim × Nat) :=
  r.trace.filterMap (fun x => addressOf x.2)

def tracks (u : Growth a b) (p : Addresses) (r : Record m) :=
  (used r).all fun x => decide (p x.1 x.2 = u.position x.1 x.2)

theorem at_address (p q : Addresses) (c : Choice m) :
    (relocate p).choice c = (relocate q).choice c ↔
      ∀ x, addressOf c = some x → p x.1 x.2 = q x.1 x.2 := by
  cases c <;> simp [relocate,Image.choice,addressOf,Image.identity,Image.link,Image.state]

theorem tracks_iff (u : Growth a b) (p : Addresses) (r : Record m) :
    tracks u p r ↔ (relocate p).send r = u.send r := by
  unfold tracks used Growth.send
  rw [Image.send,Image.send,Record.mk.injEq]
  have same : (relocate (m := m) p).change.send r.receipt =
      (relocate (m := m) u.position).change.send r.receipt := rfl
  rw [and_iff_right same,List.map_inj_left,List.all_eq_true]
  constructor
  · intro h x mem
    exact Prod.ext rfl ((at_address ..).mpr fun z hit =>
      of_decide_eq_true (h z (List.mem_filterMap.mpr ⟨x,mem,hit⟩)))
  · intro x z mem
    obtain ⟨v,seen,eq⟩ := List.mem_filterMap.mp mem
    exact decide_eq_true ((at_address ..).mp (congrArg Prod.snd (x v seen)) z eq)

theorem follows (s : Steps) {a b : s.mode.Offers} (u : Growth a b) (p : Addresses)
    {r : Record s.mode} (seen : (offered s a).audit r.receipt r.trace)
    (selected : tracks u p r) : retained b p r := by
  have good := u.keeps.selected s seen
  have moved := (audit_iff s a b u.position (r := r) seen).mpr good
  apply (audit_iff s a b p (r := r) seen).mp
  rw [(tracks_iff u p r).mp selected]
  exact moved

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
