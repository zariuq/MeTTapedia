module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicGrowth

/-!
# Transport of registered calls through growing support

A new client can require an earlier declaration at a new width, so
integer position alone is not stable. Decode the old position, carry
the key and obtain the new position. No operand is recomputed. This
transports calls, not formation certificates for changed declarations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open JudgmentTelescopes (Library)

namespace Support

structure Extension (s t : Support) : Prop where
  families : s.families = t.families
  members : s.keys ⊆ t.keys

variable {s t u : Support} {x y z : Judgments.Call}

theorem Extension.refl (s : Support) : s.Extension s := ⟨rfl,List.Subset.refl _⟩

theorem Extension.trans (h : s.Extension t) (g : t.Extension u) : s.Extension u :=
  ⟨h.families.trans g.families,fun {_} m => g.members (h.members m)⟩

theorem grow {fs : List Family} {xs ys : List Judgments.Call}
    (left : support fs xs = .ok s) (right : support fs ys = .ok t)
    (more : xs ⊆ ys) : s.Extension t := by
  obtain ⟨a,p⟩ := support_exact left
  obtain ⟨b,q⟩ := support_exact right
  refine ⟨a.trans b.symm,fun {k} inside => (q k).mpr ?_⟩
  obtain ⟨d,m,need⟩ := (p k).mp inside
  refine ⟨d,m,?_⟩
  cases d with
  | fixed _ => exact need
  | indexed j =>
    obtain ⟨c,h,r⟩ := need
    exact ⟨c,more h,r⟩

theorem Extension.locate (h : s.Extension t) {k : Key} (seen : s.locate x = some k) :
    t.locate x = some k := by
  have inside := h.members (s.located seen).1
  simp only [Support.locate,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
  obtain ⟨d,hd,k,hk,_,_,rfl⟩ := seen
  simp [Support.locate,← h.families,hd,hk,inside]

/-- Recover the slot from a displayed position, rejecting noncanonical
numbers and positions not present in the new support. -/
def relocate (s t : Support) (w : Judgments.Call) : Option Judgments.Call := do
  let i ← w.head.toNat?
  guard (i.repr = w.head)
  let k ← s.keys[i]?
  guard (k ∈ t.keys)
  return ⟨position t.keys k,w.args⟩

theorem Extension.carries (h : s.Extension t) (seen : s.call x = .ok y) :
    ∃ z, t.call x = .ok z ∧ relocate s t y = some z := by
  obtain ⟨a,k,m,_,found,b⟩ := s.retains seen
  refine ⟨⟨position t.keys k,x.args⟩,?_,?_⟩
  · simp [call,h.locate found];rfl
  · simp [relocate,b,a,position,Nat.toNat?_repr,List.getElem?_idxOf m,h.members m]

theorem Extension.square (h : s.Extension t) (left : s.call x = .ok y) :
    relocate s t y = some z ↔ t.call x = .ok z := by
  obtain ⟨z',l,r⟩ := h.carries left
  simp [r,l]

theorem identity (seen : s.call x = .ok y) : relocate s s y = some y :=
  ((Extension.refl s).square seen).mpr seen

theorem composition (h : s.Extension t) (g : t.Extension u) (seen : s.call x = .ok y) :
    (relocate s t y).bind (relocate t u) = relocate s u y := by
  obtain ⟨p,hp,e⟩ := h.carries seen
  obtain ⟨q,hq,f⟩ := g.carries hp
  rw [e,Option.bind_some, f, ((h.trans g).square seen).mpr hq]

theorem injective (h : s.Extension t) {x' y' : Judgments.Call}
    (a : s.call x = .ok y) (b : s.call x' = .ok y')
    (eq : relocate s t y = relocate s t y') : x = x' ∧ y = y' := by
  obtain ⟨q,hq,e⟩ := h.carries a
  have q' := (h.square b).mp (eq.symm.trans e)
  obtain rfl := t.faithful x x' q hq q'
  exact ⟨rfl,Except.ok.inj (a.symm.trans b)⟩

end Support

variable {library : Library} {root : Atom} {name : Option String}
  {xs ys : List Judgments.Call}

/-- Two successful compilations of the same selected source can
reorder old clients and add new ones. The comparison is then forced. -/
theorem Reading.grow (r : Reading library root name xs) (q : Reading library root name ys)
    (more : xs ⊆ ys) : r.slots.Extension q.slots := by
  have partsEq := congrArg Prod.snd (Except.ok.inj (r.original.symm.trans q.original))
  change r.syntaxParts = q.syntaxParts at partsEq
  have earlier := r.computed
  rw [partsEq] at earlier
  exact Support.grow earlier q.computed (by
    intro x m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun k => more k)))

end Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic
