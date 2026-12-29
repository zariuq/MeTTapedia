module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory

/-!
# Joining a family declaration with an independent extension

A family supplies declarations, feature permissions and a set of
computation rules. Agreement on names alone cannot determine this set.
The family check looks up a permission for every tagged rule. Once
those lookups have succeeded, an extension preserving their values can
neither remove nor add an active rule for this family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.FamilyAgreement

open Theory Layout
open _root_.Lean (Name DefinitionSafety)

variable {a b t u : Theory} {r : Request} {p q : AxiomPolicy}

theorem extend (larger : Grows a b) {n : Name} {f : Features}
    (seen : r.extend a.index n = some f) : r.extend b.index n = some f := by
  unfold Request.extend at *
  cases hit : r.lookup n <;> rw [hit] at seen
  · exact larger.features seen
  · exact seen

theorem active (earlier : Family p a r) (more : Grows a b) :
    r.active (r.extend b.index) = r.active (r.extend a.index) := by
  exact (Request.stable earlier.known (fun _ _ h => extend more h)).2

/-- Every part of the old declaration is retained after a successful
recheck at the new base, including its original equation origins. -/
theorem move (earlier : Family p a r) (more : Grows a b)
    (valid : Valid b) (later : Family q b r) :
    Grows (addFamily a r) (addFamily b r) := by
  have previous : Grows b (addFamily b r) :=
    (later.grows valid).trans (grows_contribute ..)
  refine ⟨more.revision,more.projection,⟨?_,?_⟩,fun _ _ h => extend more h,?_⟩
  · intro n ci read
    change (r.records.foldl Env.extend a.env).lookup n = some ci at read
    rcases Env.lookup_foldl_extend read with ⟨member,rfl⟩ | prior
    · exact Env.lookup_foldl_extend_of_mem (E := b.env) later.distinct member
    · exact previous.names.lookup (more.names.lookup prior)
  · intro h
    change (r.records.foldl Env.extend a.env).quotInit = true at h
    rw [Env.quotInit_foldl_extend] at h
    exact previous.names.quotInit (more.names.quotInit h)
  · rintro o law (prior | ⟨n,source,registered⟩)
    · exact previous.equations (more.equations prior)
    exact .inr ⟨n,source,by rw [active earlier more]; exact registered⟩

/-- An upper bound for both contributors already contains every
observation of the combined declaration. No check against a stale
signature is used to establish that the combination is admitted. -/
theorem upper (earlier : Family p a r) (more : Grows a b)
    (base : Grows b t) (branch : Grows (addFamily a r) t) :
    Grows (addFamily b r) t := by
  refine ⟨base.revision,base.projection,⟨?_,?_⟩,?_,?_⟩
  · intro n ci read
    change (r.records.foldl Env.extend b.env).lookup n = some ci at read
    rcases Env.lookup_foldl_extend read with ⟨member,rfl⟩ | prior
    · exact branch.names.lookup
        (Env.lookup_foldl_extend_of_mem (E := a.env) earlier.distinct member)
    exact base.names.lookup prior
  · intro h
    change (r.records.foldl Env.extend b.env).quotInit = true at h
    rw [Env.quotInit_foldl_extend] at h
    exact base.names.quotInit h
  · intro n f h
    change (r.lookup n).orElse (fun _ => b.index n) = some f at h
    cases hit : r.lookup n <;> rw [hit] at h
    · exact base.features h
    apply branch.features
    change (r.lookup n).orElse (fun _ => a.index n) = some f
    rw [hit]
    exact h
  · rintro o law (prior | ⟨n,source,registered⟩)
    · exact base.equations prior
    rw [active earlier more] at registered
    exact branch.equations (.inr ⟨n,source,registered⟩)

/-- The rechecked family is a least upper bound in the extension
preorder. The condition makes no claim that arbitrary edits commute. -/
theorem join_iff (earlier : Family p a r) (more : Grows a b)
    (valid : Valid b) (later : Family q b r) :
    Grows (addFamily b r) t ↔ Grows b t ∧ Grows (addFamily a r) t :=
  ⟨fun h => ⟨((later.grows valid).trans (grows_contribute ..)).trans h,
      (move earlier more valid later).trans h⟩,
    fun ⟨left,right⟩ => upper earlier more left right⟩

/-- Agreement is extensional even when the internal order of insertion
is observable to the builder. Both directions include all feature bits. -/
structure Agreement (t u : Theory) : Prop where
  forward : Grows t u
  backward : Grows u t

theorem Agreement.same (h : Agreement t u) {U : Nat} {s : DefinitionSafety}
    {Γ : List LocalDecl} {x y T : Expr} :
    Derives t U s Γ x y T ↔ Derives u U s Γ x y T :=
  ⟨Derives.weakenTheory h.forward,Derives.weakenTheory h.backward⟩

theorem Agreement.equations (h : Agreement t u) (law : Equation) :
    t.equations law ↔ u.equations law :=
  ⟨h.forward.laws,h.backward.laws⟩

theorem Agreement.lookup (h : Agreement t u) (n : Name) :
    t.visible.lookup n = u.visible.lookup n := by
  cases left : t.visible.lookup n with
  | none =>
    cases right : u.visible.lookup n with
    | none => rfl
    | some ci => exact ((h.backward.visible.lookup right).symm.trans left).symm
  | some ci => exact (h.forward.visible.lookup left).symm

theorem Agreement.index (h : Agreement t u) (n : Name) : t.index n = u.index n := by
  cases left : t.index n with
  | none =>
    cases right : u.index n with
    | none => rfl
    | some f => exact ((h.backward.features right).symm.trans left).symm
  | some f => exact (h.forward.features left).symm

theorem Agreement.allow (h : Agreement t u) (feature : Features → Bool) (n : Name) :
    t.allow feature n = u.allow feature n := by
  rw [Theory.allow,Theory.allow,h.forward.revision,h.index]

theorem both_orders {r' : Request}
    (valid : Valid a) (left : Family p a r) (right : Family q a r')
    (leftValid : Valid (addFamily a r)) (rightValid : Valid (addFamily a r'))
    (afterLeft : Family q (addFamily a r) r') (afterRight : Family p (addFamily a r') r) :
    Agreement (addFamily (addFamily a r) r') (addFamily (addFamily a r') r) := by
  have l : Grows a (addFamily a r) := (left.grows valid).trans (grows_contribute ..)
  have r₀ : Grows a (addFamily a r') := (right.grows valid).trans (grows_contribute ..)
  constructor
  · apply (join_iff right l leftValid afterLeft).mpr
    exact (And.symm ((join_iff left r₀ rightValid afterRight).mp (Grows.refl _)))
  · apply (join_iff left r₀ rightValid afterRight).mpr
    exact (And.symm ((join_iff right l leftValid afterLeft).mp (Grows.refl _)))

theorem conflict {n : Name} {x y : Features} (first : a.index n = some x)
    (second : b.index n = some y) (changed : x ≠ y) :
    ¬ ∃ joined, Grows a joined ∧ Grows b joined := by
  rintro ⟨_,l,r⟩
  exact changed (Option.some.inj ((l.features first).symm.trans (r.features second)))

end Mettapedia.Languages.Lean.Spec.Revision.FamilyAgreement
