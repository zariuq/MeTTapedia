module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionGrowth

/-!
# State invariants for the revised admission history

A stored rule has a registered origin, a permission to compute and
closed sides. The closed signature is distinct from the view that
hides theorem proofs. An extension cannot retroactively enable a
previously inactive rule, because registration checks its permission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Theory

open _root_.Lean (Name DefinitionSafety)
open Layout

def empty : Theory := ⟨.v438,.semEqZero,Env.empty,fun _ => none,fun _ _ => False⟩

def append (t : Theory) (cs : List ConstInfo) : Theory :=
  { t with env := cs.foldl Env.extend t.env }

def contribute (t : Theory) (extra : Origin → Equation → Prop) : Theory :=
  { t with registered := fun p df => t.registered p df ∨ extra p df }

def register (t : Theory) (o : Origin) (laws : List Equation) : Theory :=
  t.contribute fun p df => p = o ∧ df ∈ laws

/-- The stored bodies in the full environment also include proofs of
theorems. They were checked before the restricted view hid them. -/
structure Valid (t : Theory) : Prop where
  revision : t.revision = .v438
  index : Supported t.env t.index
  closed : EnvClosed t.env t.equations
  bodies : ∀ ⦃n ci v⦄, t.env.lookup n = some ci → ci.deltaValue? = some v → t.permitted v
  laws : ∀ ⦃df⦄, t.equations df → t.permitted df.lhs ∧ t.permitted df.rhs
  active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o

variable {t u : Theory} {cs : List ConstInfo} {o : Origin} {xs : List Equation}
    {U : Nat} {s : DefinitionSafety} {x y T : Expr}

theorem init : Valid empty where
  revision := rfl
  index := Supported.empty _
  closed := ⟨(by intro c ci h; cases h),(by intro c ci val h; cases h),
    fun ⟨_,bad,_⟩ => nomatch bad⟩
  bodies := by intro n ci v h; cases h
  laws := fun _ ⟨_,bad,_⟩ => nomatch bad
  active := fun _ _ h => nomatch h

theorem Valid.hidden (ok : Valid t) : EnvClosed t.visible t.equations := by
  rw [visible,ok.revision]
  exact ok.closed.hideProofs

theorem Valid.scoped (ok : Valid t) : Scoped t where
  delta := by
    intro n ci v found body
    rw [visible,ok.revision] at found
    exact ok.bodies (Env.View.lookup_full (Env.hideProofs_view t.env) found (by rintro _ _ _ _ rfl; cases body)) body
  extra := ok.laws

theorem Valid.stored (ok : Valid t) (h : Derives t U s [] x y T) :
    x.ClosedN 0 ∧ t.permitted x := by
  have erased := h.forget (fun _ => ok.hidden)
  exact ⟨(TypedDefEq.closedN ok.hidden erased trivial).1,
    (h.permitted ok.scoped (by intro A v m; cases m)).1⟩

theorem grows_append (fresh : ∀ ci ∈ cs, t.env.lookup ci.name = none)
    (distinct : (cs.map ConstInfo.name).Nodup) : Grows t (t.append cs) :=
  ⟨rfl,rfl,Env.LE.foldl_extend fresh distinct,fun _ _ h => h,fun _ _ h => h⟩

theorem grows_contribute (t : Theory) (extra : Origin → Equation → Prop) :
    Grows t (t.contribute extra) :=
  ⟨rfl,rfl,Env.LE.refl _,fun _ _ h => h,fun _ _ h => .inl h⟩

theorem grows_register (t : Theory) (o : Origin) (xs : List Equation) :
    Grows t (t.register o xs) :=
  ⟨rfl,rfl,Env.LE.refl _,fun _ _ h => h,fun _ _ h => .inl h⟩

def Stored (t : Theory) (ci : ConstInfo) : Prop :=
  ci.type.ClosedN 0 ∧ ∀ v, ci.deltaValue? = some v → v.ClosedN 0 ∧ t.permitted v

/-- Extending only records and permissions preserves all active laws. -/
theorem Valid.records (ok : Valid t) (more : Grows t u)
    (supported : Supported u.env u.index)
    (stored : ∀ ⦃n ci⦄, u.env.lookup n = some ci → t.env.lookup n = some ci ∨ Stored u ci)
    (same : ∀ ⦃p df⦄, u.registered p df → t.registered p df) : Valid u := by
  have body {n ci} (found : u.env.lookup n = some ci) : Stored u ci := by
    rcases stored found with old | new
    · exact ⟨ok.closed.type_closed old,fun _ val =>
        ⟨ok.closed.value_closed old val,more.allowed (ok.bodies old val)⟩⟩
    · exact new
  have old {df} (used : u.equations df) : t.equations df := by
    obtain ⟨p,h,_⟩ := used
    exact ⟨p,same h,ok.active (same h)⟩
  exact ⟨more.revision.symm.trans ok.revision,supported,
    ⟨fun h => (body h).1,fun h v => ((body h).2 _ v).1,fun h => ok.closed.eqn_closed (old h)⟩,
    fun _ _ _ h v => ((body h).2 _ v).2,fun _ h =>
      ⟨more.allowed (ok.laws (old h)).1,more.allowed (ok.laws (old h)).2⟩,
    fun _ _ h => more.enabled (ok.active (same h))⟩

theorem Valid.append (ok : Valid t)
    (fresh : ∀ ci ∈ cs, t.env.lookup ci.name = none) (distinct : (cs.map ConstInfo.name).Nodup)
    (stored : ∀ ci ∈ cs, Stored t ci) : Valid (t.append cs) := by
  have more := grows_append fresh distinct
  apply ok.records more (ok.index.grow more.names) _ (fun _ _ h => h)
  intro n ci found
  rcases Env.lookup_foldl_extend (E := t.env) (added := cs) found with ⟨member,_⟩ | prior
  · have c := stored ci member
    exact .inr ⟨c.1,fun v eq => ⟨(c.2 v eq).1,more.allowed (c.2 v eq).2⟩⟩
  · exact .inl prior

/-- Generated equations are typed independently of permission to fire them. -/
structure RuleTyped (t : Theory) (df : Equation) : Prop where
  levels : df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars
  left : Derives t df.uvars (if df.isUnsafe then .unsafe else .safe) [] df.lhs df.lhs df.type
  right : Derives t df.uvars (if df.isUnsafe then .unsafe else .safe) [] df.rhs df.rhs df.type

structure LawChecked (t : Theory) (o : Origin) (df : Equation) : Prop extends RuleTyped t df where
  enabled : t.enabled df o

theorem Valid.contribute {extra : Origin → Equation → Prop} (ok : Valid t)
    (checked : ∀ p df, extra p df → LawChecked t p df) : Valid (t.contribute extra) := by
  have previous {df} (law : (t.contribute extra).equations df) :
      t.equations df ∨ ∃ p, extra p df := by
    obtain ⟨p,(old | new),_⟩ := law
    · exact .inl ⟨p,old,ok.active old⟩
    · exact .inr ⟨p,new⟩
  have more := grows_contribute t extra
  refine ⟨ok.revision,ok.index,⟨ok.closed.type_closed,ok.closed.value_closed,?_⟩,
    fun _ _ _ a b => more.allowed (ok.bodies a b),?_,?_⟩
  · intro df h
    rcases previous h with prior | ⟨p,member⟩
    · exact ok.closed.eqn_closed prior
    have entry := checked p df member
    have typing := entry.left.forget (fun _ => ok.hidden)
    exact ⟨(ok.stored entry.left).1,(ok.stored entry.right).1,(closed_of_typed ok.hidden typing).2⟩
  · intro df h
    rcases previous h with prior | ⟨p,member⟩
    · exact ⟨more.allowed (ok.laws prior).1,more.allowed (ok.laws prior).2⟩
    exact ⟨more.allowed (ok.stored (checked p df member).left).2,
      more.allowed (ok.stored (checked p df member).right).2⟩
  · intro p df h
    rcases h with prior | member
    · exact ok.active prior
    · exact (checked p df member).enabled

theorem Valid.register (ok : Valid t)
    (checked : ∀ df ∈ xs, LawChecked t o df) : Valid (t.register o xs) :=
  ok.contribute (extra := fun p df => p = o ∧ df ∈ xs)
    (by rintro p df ⟨rfl,m⟩; exact checked df m)

end Mettapedia.Languages.Lean.Spec.Revision.Theory
