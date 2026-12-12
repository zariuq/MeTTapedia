module

public import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaSemantics

/-! # Physical binder identities in a checked HOL arena

Every open term or scope identifies distinct, previously introduced binder
rows. Type instantiation retains those physical identities. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
open Mettapedia.Languages.OpenTheory

def Value.binderIds : Value → List Nat
  | .scope s | .term s _ => s.map Prod.fst
  | _ => []

structure OrderedScope (licensed : Nat → Prop) (limit : Nat) (ids : List Nat) : Prop where
  decreasing : ids.Pairwise (· > ·)
  bound : ∀ i ∈ ids, i < limit ∧ licensed i

namespace OrderedScope

theorem empty (p : Nat → Prop) (limit : Nat) : OrderedScope p limit [] :=
  ⟨by simp,by simp⟩

theorem grow (h : OrderedScope p n ids) : OrderedScope p (n+1) ids :=
  ⟨h.decreasing, fun i hi => ⟨Nat.lt_succ_of_lt (h.bound i hi).1,(h.bound i hi).2⟩⟩

theorem push (h : OrderedScope p n ids) (valid : p n) : OrderedScope p (n+1) (n :: ids) := by
  refine ⟨List.pairwise_cons.mpr ⟨fun i hi => (h.bound i hi).1,h.decreasing⟩,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with eq | inside
  · subst i; exact ⟨by omega,valid⟩
  · exact h.grow.bound i inside

theorem pop (h : OrderedScope p n (i::ids)) : OrderedScope p n ids :=
  ⟨(List.pairwise_cons.mp h.decreasing).2,fun j hj => h.bound j (List.mem_cons_of_mem _ hj)⟩

end OrderedScope

private theorem typed_ids (h : TypedAt s t v) : v.binderIds = s.map Prod.fst := by
  rw [h.2]; rfl

theorem formation_scopes (pc : Nat) (head : Head) (inputs : List Value) (result : Value)
    (form : Forms pc head inputs result) (p : Nat → Prop)
    (parents : ∀ x ∈ inputs, OrderedScope p pc x.binderIds)
    (declares : head = .binder → p pc) : OrderedScope p (pc+1) result.binderIds := by
  fun_cases interpret pc head inputs
  case case1 | case2 | case3 | case5 | case15 =>
    simp [Forms] at form; subst result; apply OrderedScope.empty
  case case4 => obtain ⟨_,_,rfl⟩ := form; apply OrderedScope.empty
  case case6 s t =>
    subst result
    exact (parents (.scope s) (by simp)).push (declares rfl)
  case case7 name s t =>
    subst result; exact (parents (.scope s) (by simp)).grow
  case case8 s c t =>
    subst result; exact (parents (.scope s) (by simp)).grow
  case case9 b s =>
    obtain ⟨_,_,rfl⟩ := form; exact (parents (.scope s) (by simp)).grow
  case case10 s f u a =>
    rw [typed_ids form.2]; exact (parents (.term s f) (by simp)).grow
  case case11 id t outer s body =>
    rw [typed_ids form.2]
    exact (parents (.scope ((id,t)::outer)) (by simp)).pop.grow
  case case12 id t outer s body =>
    rw [typed_ids form.2]
    exact (parents (.scope ((id,t)::outer)) (by simp)).grow
  case case13 => obtain ⟨_,_,_,_,rfl⟩ := form; apply OrderedScope.empty
  case case14 b outer dom body arg _s =>
    rw [typed_ids form.2]
    exact (parents (.term (b::outer) (.app (.abs dom body) arg)) (by simp)).grow
  case case16 => obtain ⟨_,_,rfl⟩ := form; apply OrderedScope.empty
  case case17 => obtain ⟨_,_,_,_,_,_,_,rfl⟩ := form; apply OrderedScope.empty
  case case18 b outer input es _s =>
    obtain ⟨_,_,_,_,_,_,ok⟩ := form
    rw [typed_ids ok]
    exact (parents (.term (b::outer) input) (by simp)).grow
  case case19 => obtain ⟨_,_,_,_,rfl⟩ := form; apply OrderedScope.empty
  case case20 b outer input es _s =>
    obtain ⟨_,_,_,ok⟩ := form
    rw [typed_ids ok,instantiateScope_ids]
    exact (parents (.term (b::outer) input) (by simp)).grow
  case case21 s es =>
    obtain ⟨_,_,rfl⟩ := form
    simp only [Value.binderIds,instantiateScope_ids]
    exact (parents (.scope s) (by simp)).grow
  case case22 => simp [Forms.eq_22, *] at form

theorem Select.subset {past : List Value} {ids : List Nat} {xs : List Value}
    (h : Select past ids xs) : xs ⊆ past := by
  induction h with
  | nil => simp
  | cons get _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact List.mem_of_getElem? get
    · exact ih mem

theorem OrderedScope.mono (h : OrderedScope p n ids) (le : n ≤ m) : OrderedScope p m ids :=
  ⟨h.decreasing,fun i hi => ⟨lt_of_lt_of_le (h.bound i hi).1 le,(h.bound i hi).2⟩⟩

private theorem Derivation.address_scopes (p : Nat → Prop)
    {past : List Value} {rs : List Row} {out : List Value} (h : Derivation past rs out)
    (old : ∀ i v, past[i]? = some v → OrderedScope p (i+1) v.binderIds)
    (licensed : ∀ i r, rs[i]? = some r → r.head = .binder → p (past.length+i)) :
    ∀ i v, out[i]? = some v → OrderedScope p (i+1) v.binderIds := by
  induction h with
  | nil => exact old
  | @cons past row rs parents value result selected form _ rest =>
    apply rest
    · intro i v found
      by_cases inside : i < past.length
      · exact old _ _ (by simpa [List.getElem?_append_left inside] using found)
      · have ge : past.length ≤ i := by omega
        rw [List.getElem?_append_right ge] at found
        cases diff : i - past.length with
        | succ k => simp [diff] at found
        | zero =>
          have index : i = past.length := by omega
          subst i
          have eq : value = v := by simpa using found
          subst v
          apply formation_scopes _ _ _ _ form p _ (fun b => by simpa using licensed 0 row rfl b)
          intro x hx
          obtain ⟨n,lt,atIndex⟩ := List.mem_iff_getElem.mp (selected.subset hx)
          exact (old n x (List.getElem?_eq_some_iff.mpr ⟨lt,atIndex⟩)).mono (by omega)
    · intro i r found decl
      have ok := licensed (i+1) r (by simpa using found) decl
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok

/-- At address i, every scope ID is at most i and names a physical binder
in this same arena. A new binder may identify its own declaration row. -/
theorem every_binder_owned_at {rs : List Row} {cache : Cache} (ok : replay rs = some cache)
    {i : Nat} {v : Value} (found : cache[i]? = some v) :
    OrderedScope (fun k => ∃ r, rs[k]? = some r ∧ r.head = .binder) (i+1) v.binderIds := by
  apply ((replay_iff_derivation ..).mp ok).address_scopes _ (by simp) _ i v (by simpa using found)
  intro k r read decl
  simpa using (show ∃ r', rs[k]? = some r' ∧ r'.head = .binder from ⟨r,read,decl⟩)

end Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
