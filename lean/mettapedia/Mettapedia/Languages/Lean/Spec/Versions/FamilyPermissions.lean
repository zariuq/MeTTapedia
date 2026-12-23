module

public import Mettapedia.Languages.Lean.Spec.Versions.FamilyLayout

/-!
# Feature lookups from checked family signatures

The index contains permissions of original type formers. Auxiliary
families take part in the block check but do not publish any new
names. Each returned permission comes from the same position as its
type former and remains valid under fresh declaration extensions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Layout

open Block Features
open _root_.Lean (Name)

variable {E E' : Env} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {policy : AxiomPolicy} {r : Request} {n : Name} {f : Features}
    {index profile : Permissions}

private theorem paired {d : InductDecl} {t : InductiveType} {head : Features}
    {types : List InductiveType} {flags : List Features} {k : Nat}
    (aligned : Aligned d head types flags) (member : (t,f) ∈ (types.take k).zip flags) :
    Permitted d t f := by
  unfold Aligned at aligned
  induction aligned generalizing k with
  | nil => simp at member
  | cons pair _ ih =>
    cases k with
    | zero => simp at member
    | succ k =>
      rw [List.take_succ_cons,List.zip_cons_cons] at member
      rcases List.mem_cons.mp member with h | rest
      · cases h
        exact pair.2
      · exact ih rest

/-- A reported name denotes an actual stored family. Its permissions
are tied to the reconstructed declaration whose records were checked. -/
theorem Verified.lookup (checked : Verified .v438 pg policy E eqs r profile) (hit : r.lookup n = some f) :
    ∃ t ∈ r.d.types.take r.d.norig, t.name = n ∧ Permitted r.d t f ∧
      typeInfo r.d r.isUnsafe t ∈ r.records := by
  have explicit := checked.matchesProfile.2
  obtain ⟨head,more,entry,permission,_⟩ := explicit
  simp only [Request.lookup,entry,Option.getD_some,Option.map_eq_some_iff] at hit
  obtain ⟨⟨t,a⟩,found,equal⟩ := hit
  change a = f at equal
  subst a
  have member := List.mem_of_find?_eq_some found
  have original := (List.of_mem_zip member).1
  have exactName := List.find?_some found
  refine ⟨t,original,nameEqB_iff.mp exactName,paired (head := head) permission member,?_⟩
  rw [Request.records,checked.matchesProfile.1]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem original))

def Supported (E : Env) (index : Permissions) : Prop :=
  ∀ ⦃n f⦄, index n = some f →
    ∃ (pg : ProjGuardPolicy) (policy : AxiomPolicy) (initial : Env)
      (eqs : Equation → Prop) (r : Request) (profile : Permissions), Verified .v438 pg policy initial eqs r profile ∧
      r.lookup n = some f ∧ (r.after initial).LE E

theorem Supported.empty (E : Env) : Supported E (fun _ => none) := fun _ _ h => nomatch h

theorem Supported.grow (old : Supported E index) (later : E.LE E') : Supported E' index := by
  intro n f hit
  obtain ⟨pg,p,i,q,r,s,h,a,b⟩ := old hit
  exact ⟨pg,p,i,q,r,s,h,a,b.trans later⟩

theorem Supported.extend (old : Supported E index) (checked : Verified .v438 pg policy E eqs r profile) :
    Supported (r.after E) (r.extend index) := by
  intro n f hit
  unfold Request.extend at hit
  cases h : r.lookup n with
  | none =>
    rw [h] at hit
    exact old.grow checked.grows hit
  | some a =>
    rw [h] at hit
    cases hit
    exact ⟨pg,policy,E,eqs,r,profile,checked,h,Env.LE.refl _⟩

theorem Supported.stored (old : Supported E index) (hit : index n = some f) :
    ∃ (d : InductDecl) (u : Bool) (t : InductiveType), t.name = n ∧ Permitted d t f ∧
      E.lookup n = some (typeInfo d u t) := by
  obtain ⟨_,_,_,_,r,_,checked,localHit,later⟩ := old hit
  obtain ⟨t,_,name,perm,mem⟩ := checked.lookup localHit
  subst n
  exact ⟨_,_,_,rfl,perm,later.lookup (checked.present mem)⟩

theorem Supported.keep (old : Supported E index) (hit : index n = some f)
    (checked : Verified .v438 pg policy E eqs r profile) : r.extend index n = some f := by
  obtain ⟨d,u,t,rfl,_,before⟩ := old.stored hit
  unfold Request.extend
  cases observe : r.lookup t.name with
  | none => exact hit
  | some other =>
    obtain ⟨t',_,name,_,m⟩ := checked.lookup observe
    have fresh := checked.fresh _ m
    change E.lookup t'.name = none at fresh
    rw [name,before] at fresh
    contradiction

/-- A projectable type's fields respect the result sort after every
choice of universe arguments. -/
theorem Supported.project (known : Supported E index) (hit : index n = some f)
    (allowed : f.projections = true) :
    ∃ (d : InductDecl) (u : Bool) (t : InductiveType),
      E.lookup n = some (typeInfo d u t) ∧ t.ctors.length = 1 ∧ t.indices.length = 0 ∧
      ∀ c ∈ t.ctors, ∀ field ∈ c.fields, ∀ us,
        FieldGuard.Pointwise (t.level.inst us) (field.level.inst us) := by
  obtain ⟨d,u,t,_,valid,stored⟩ := known.stored hit
  exact ⟨d,u,t,stored,(valid.project allowed).1,(valid.project allowed).2.1,
    fun _ c _ m => valid.field_stable allowed c m⟩

theorem Supported.eta (known : Supported E index) (hit : index n = some f)
    (allowed : f.eta = true) :
    f.projections = true ∧
      ∃ (d : InductDecl) (u : Bool) (t : InductiveType),
        E.lookup n = some (typeInfo d u t) ∧ isRecB d = false := by
  obtain ⟨d,u,t,_,valid,stored⟩ := known.stored hit
  exact ⟨(valid.expand allowed).1,d,u,t,stored,(valid.expand allowed).2⟩

/-- A generated auxiliary type inherits its projections and K from
the earlier container, the common permissions from the block, and
has eta disabled. No permission is invented for an unknown name. -/
def inherited (index : Permissions) (head : Features) (t : InductiveType) (f : Features) : Bool :=
  match t.container with
  | none => true
  | some c => (index c.name).any fun prior => decide (f = auxiliary head prior)

def Request.inheritedB (r : Request) (index : Permissions) : Bool :=
  match r.explicit with
  | some (head::rest) =>
      (r.d.types.zip (head::rest)).all fun (t,f) => inherited index head t f
  | _ => false

def Request.Inherited (r : Request) (index : Permissions) : Prop :=
  ∃ head rest, r.explicit = some (head::rest) ∧
    ∀ t f, (t,f) ∈ r.d.types.zip (head::rest) →
      ∀ c, t.container = some c →
        ∃ origin, index c.name = some origin ∧ f = auxiliary head origin

theorem Request.inherited_iff :
    r.inheritedB index = true ↔ r.Inherited index := by
  cases shape : r.explicit with
  | none => simp [Inherited,inheritedB,shape]
  | some flags =>
    cases flags with
    | nil => simp [Inherited,inheritedB,shape]
    | cons head more =>
      simp only [Inherited,inheritedB,shape,List.all_eq_true]
      constructor
      · intro all
        refine ⟨head,more,rfl,?_⟩
        intro t f m c h
        have grant := all (t,f) m
        simpa [inherited,h,Option.any_eq_true] using grant
      · rintro ⟨_,_,eq,p⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj eq)
        rintro ⟨t,f⟩ m
        cases hc : t.container with
        | none => simp [inherited,hc]
        | some c => simpa [inherited,hc,Option.any_eq_true] using p t f m c hc

theorem Request.Inherited.grow (prior : r.Inherited index) {later : Permissions}
    (keep : ∀ ⦃n f⦄, index n = some f → later n = some f) : r.Inherited later := by
  obtain ⟨first,rest,explicit,sources⟩ := prior
  refine ⟨first,rest,explicit,?_⟩
  intro t f m c h
  obtain ⟨origin,hit,choice⟩ := sources t f m c h
  exact ⟨origin,keep hit,choice⟩

end Mettapedia.Languages.Lean.Spec.Revision.Layout
