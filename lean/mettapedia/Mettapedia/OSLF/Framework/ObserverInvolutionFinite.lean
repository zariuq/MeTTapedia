module

public import Mettapedia.OSLF.Framework.ObserverInvolutionViews

/-!
# Finite quotient of the projection graph

A transition chooses an arbitrary equivalent representative and enters
one of its immediate lexical children. This includes the bodies of
binders, without substituting a value. Even repeated exploration, with
unbounded conversion between moves, reaches exactly the normal subterms
and their toggles. Hence twice the number of nodes suffices. The carrier
list can include repetitions if the same class occurs at several positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Unary

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts

variable {f c : String} {p q t : Pattern} {xs ys : List Pattern}

theorem child_size (h : q ∈ children p) : sizeOf q < sizeOf p := by
  cases p with
  | bvar | fvar => cases h
  | apply c xs | collection _ xs _ =>
    have lt := List.sizeOf_lt_of_mem (show q ∈ xs from h)
    simp only [Pattern.apply.sizeOf_spec,Pattern.collection.sizeOf_spec]
    omega
  | lambda | multiLambda =>
    obtain rfl := List.mem_singleton.mp h
    simp
  | subst =>
    rcases List.mem_cons.mp h with rfl|m
    · simp; omega
    · obtain rfl := List.mem_singleton.mp m
      simp

def entries (p : Pattern) : List Pattern := p :: ((children p).attach.flatMap fun x => entries x.val)
termination_by sizeOf p
decreasing_by exact child_size x.property

theorem entries_iff :
    q ∈ entries p ↔ q = p ∨ ∃ t ∈ children p, q ∈ entries t := by
  rw [entries,List.mem_cons,List.mem_flatMap]
  simp

theorem root (p : Pattern) : p ∈ entries p := entries_iff.mpr (.inl rfl)

theorem entries_induction {P : Pattern → Prop} {p q : Pattern}
    (next : ∀ a b, P a → b ∈ children a → P b)
    (start : P p) (inside : q ∈ entries p) : P q := by
  rcases entries_iff.mp inside with rfl | ⟨t,h,m⟩
  · exact start
  · exact entries_induction next (next p t start h) m
termination_by sizeOf p
decreasing_by exact child_size h

theorem down (head : q ∈ entries p) (below : t ∈ children q) : t ∈ entries p := by
  have within : ∀ z ∈ entries q, z ∈ entries p := by
    refine entries_induction (P := fun w => ∀ z ∈ entries w, z ∈ entries p)
      ?_ (fun _ h => h) head
    exact fun a b prev h z m => prev z (entries_iff.mpr (.inr ⟨b,h,m⟩))
  exact within t (entries_iff.mpr (.inr ⟨t,below,root t⟩))

theorem entries_fixed (h : q ∈ entries (normal f p)) : normal f q = q :=
  entries_induction (P := fun w => normal f w = w)
    (fun _ _ ok step => fixed_child ok step) (normal_idempotent _ _) h

/-- Raw projection with unrestricted conversion on both sides. -/
def Edge (f : String) (p q : Pattern) : Prop :=
  ∃ x y, (theory f).r p x ∧ y ∈ children x ∧ (theory f).r y q

def next (f : String) (p : Pattern) : List Pattern :=
  (presentations f p).flatMap children

theorem next_iff : normal f q ∈ next f p ↔ Edge f p q := by
  constructor
  · intro h
    obtain ⟨x,seen,mem⟩ := List.mem_flatMap.mp h
    exact ⟨x,_,presented seen,mem,(theory f).symm (to_normal _ _)⟩
  · rintro ⟨x,y,h,m,e⟩
    refine List.mem_flatMap.mpr ⟨shallow f x,covered h,?_⟩
    rw [children_shallow,← sound e]
    exact List.mem_map_of_mem m

/-- Zero or more projections and a final change of representative. -/
def Reach (f : String) (p q : Pattern) : Prop :=
  ∃ t, Relation.ReflTransGen (Edge f) p t ∧ (theory f).r t q

theorem Reach.change (h : Reach f p q) (e : (theory f).r q t) : Reach f p t := by
  obtain ⟨a,path,eq⟩ := h
  exact ⟨a,path,(theory f).trans eq e⟩

theorem Reach.follow (h : Reach f p q) (edge : Edge f q t) : Reach f p t := by
  obtain ⟨a,path,eq⟩ := h
  obtain ⟨x,y,l,m,r⟩ := edge
  exact ⟨t,.tail path ⟨x,y,(theory f).trans eq l,m,r⟩,(theory f).refl _⟩

theorem Reach.child (h : Reach f p q) (m : t ∈ children q) : Reach f p t :=
  h.follow ⟨q,t,(theory f).refl _,m,(theory f).refl _⟩

theorem Reach.toggled (h : Reach f p q) (fixed : normal f q = q) : Reach f p (toggle f q) := by
  have e : (theory f).r q (wrap f (toggle f q)) :=
    wrapper_iff.mpr (by rw [fixed_toggle fixed,fixed])
  exact h.follow ⟨_,_,e,List.mem_singleton_self _,(theory f).refl _⟩


def carrier (f : String) (p : Pattern) : List Pattern :=
  (entries (normal f p)).flatMap fun t => [t,toggle f t]

theorem mem_carrier :
    t ∈ carrier f p ↔ ∃ z ∈ entries (normal f p), t = z ∨ t = toggle f z := by
  simp [carrier]

theorem carrier_length (f : String) (p : Pattern) :
    (carrier f p).length = 2 * (entries (normal f p)).length := by
  unfold carrier
  generalize entries (normal f p) = nodes
  induction nodes with
  | nil => rfl
  | cons _ _ ih => simp [ih,Nat.mul_add]

theorem carrier_toggle (h : q ∈ carrier f p) : toggle f q ∈ carrier f p := by
  obtain ⟨z,m,rfl|rfl⟩ := mem_carrier.mp h
  · exact mem_carrier.mpr ⟨_,m,.inr rfl⟩
  · have ok : Clear f z := entries_fixed m ▸ clear f z
    exact mem_carrier.mpr ⟨_,m,.inl ok.twice⟩

theorem carrier_children (h : q ∈ carrier f p) (child : t ∈ children q) : t ∈ carrier f p := by
  suffices t ∈ entries (normal f p) from mem_carrier.mpr ⟨t,this,.inl rfl⟩
  obtain ⟨z,m,rfl|rfl⟩ := mem_carrier.mp h
  · exact down m child
  · cases e : argument f z with
    | none =>
      rw [toggle_plain e] at child
      obtain rfl := List.mem_singleton.mp child
      exact m
    | some a =>
      rw [argument_iff.mp e,toggle_wrap] at child
      exact down (down m (by rw [argument_iff.mp e]; exact List.mem_singleton_self _)) child

theorem carrier_closed (h : normal f q ∈ carrier f p) (edge : Edge f q t) :
    normal f t ∈ carrier f p := by
  obtain ⟨r,pres,child⟩ := List.mem_flatMap.mp (next_iff.mpr edge)
  rcases mem_presentations.mp pres with rfl | rfl
  · exact carrier_children h child
  · rw [List.mem_singleton.mp child]
    exact carrier_toggle h

theorem reach_iff : Reach f p q ↔ normal f q ∈ carrier f p := by
  constructor
  · rintro ⟨t,path,eq⟩
    rw [← sound eq]
    clear eq
    induction path with
    | refl => exact mem_carrier.mpr ⟨_,root _,.inl rfl⟩
    | tail _ step ih => exact carrier_closed ih step
  · intro m
    obtain ⟨x,h,eq⟩ := mem_carrier.mp m
    have begin_ : Reach f p (normal f p) := ⟨_,.refl,to_normal _ _⟩
    have visit := entries_induction (P := Reach f p)
      (fun _ _ reached member => reached.child member) begin_ h
    have last : Reach f p (normal f q) := by
      rcases eq with e|e
      · rw [e]; exact visit
      · rw [e]; exact visit.toggled (entries_fixed h)
    exact last.change ((theory f).symm (to_normal _ _))

/-- The computed finite carrier has no unreachable extras. -/
theorem carrier_exact :
    t ∈ carrier f p ↔ Reach f p t ∧ normal f t = t := by
  constructor
  · intro h
    have fixed : normal f t = t := by
      obtain ⟨z,m,rfl|rfl⟩ := mem_carrier.mp h
      · exact entries_fixed m
      · exact fixed_toggle (entries_fixed m)
    exact ⟨reach_iff.mpr (fixed.symm ▸ h),fixed⟩
  · rintro ⟨reached,fixed⟩
    rw [← fixed]
    exact reach_iff.mp reached

end Mettapedia.OSLF.Framework.ObserverExtension.Unary

