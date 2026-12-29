module

public import Mettapedia.Languages.Lean.Spec.NestedTraversal
public import Mettapedia.Languages.Lean.Spec.Versions.ContainerAuthority
public import Mettapedia.Languages.Lean.Spec.Versions.ContainerParameters

/-!
# A recursor signature never calls its own block of recursors

The method telescope uses indices of recursive arguments, under new
binders. It introduces hypotheses in place of recursive calls. This
distinction is needed when installing a group of signatures before
the corresponding equations and reading its public names at a
different universe arity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.SignatureSupport

open Expr Revision
open Recursors (Policy)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Nested (mentions_appN mentions_mono)

variable {d : InductDecl} {i j k : Nat} {xs ys : List Expr} {ns : List Name}
    {x : Expr} {c : Constructor} {p : Policy}

abbrev Clear (ns : List Name) (xs : List Expr) := ∀ e ∈ xs, e.mentions ns = false

theorem telescope :
    (forallTel xs x).mentions ns = false ↔ Clear ns xs ∧ x.mentions ns = false := by
  induction xs with
  | nil => simp [Clear]
  | cons a xs ih => simp only [forallTel_cons,mentions,Bool.or_eq_false_iff,
      ih,Clear,List.forall_mem_cons,and_assoc]

theorem vars (ns : List Name) (k n : Nat) : Clear ns (bvarsFrom k n) := by
  induction n with
  | zero => simp [Clear,bvarsFrom]
  | succ n ih => exact List.forall_mem_cons.mpr ⟨rfl,ih⟩

theorem append (a : Clear ns xs) (b : Clear ns ys) : Clear ns (xs ++ ys) :=
  fun _ hit => (List.mem_append.mp hit).elim (a _) (b _)

theorem lift (a : Clear ns xs) (n k : Nat) : Clear ns (liftTel n k xs) := by
  induction xs generalizing k with
  | nil => simp [Clear,liftTel]
  | cons e xs ih =>
    rw [liftTel]
    exact List.forall_mem_cons.mpr ⟨(mentions_liftN _ _ _ _).trans (a _ List.mem_cons_self),
      ih (List.forall_mem_cons.mp a).2 _⟩

theorem indep (a : Clear ns xs) (k : Nat) : Clear ns (indepTel k xs) := by
  induction xs generalizing k with
  | nil => simp [Clear,indepTel]
  | cons e xs ih =>
    rw [indepTel]
    exact List.forall_mem_cons.mpr ⟨(mentions_liftN _ _ _ _).trans (a _ List.mem_cons_self),
      ih (List.forall_mem_cons.mp a).2 _⟩

theorem shifted (a : Clear ns xs) (n k : Nat) : Clear ns (xs.map (·.liftN n k)) := by
  intro e mem
  obtain ⟨f,hit,rfl⟩ := List.mem_map.mp mem
  exact (mentions_liftN _ _ _ _).trans (a _ hit)

theorem levels (a : Clear ns xs) (p : Policy) (d : InductDecl) :
    Clear ns (xs.map (p.liftLevels d)) := by
  intro e mem
  obtain ⟨f,hit,rfl⟩ := List.mem_map.mp mem
  exact (mentions_instL _ _ _).trans (a _ hit)

/-- All occurrences are spelled before lifting or substituting
universes. For a recursive field its declared alias can be omitted. -/
def FreshField (ns : List Name) (f : Field) :=
  match f.kind with
  | .nonrecursive => f.type.mentions ns = false
  | .recursive xs _ is => Clear ns xs ∧ Clear ns is

structure Input (ns : List Name) (d : InductDecl) : Prop where
  params : Clear ns d.params
  indices : ∀ t ∈ d.types, Clear ns t.indices
  subject : ∀ i, i < d.ntypes → d.containerOf i = none → d.typeName i ∉ ns
  constructor : ∀ i c, (i,c) ∈ d.ctors → c.name ∉ ns
  container : ∀ j C, d.containerOf j = some C → C.name ∉ ns ∧ Clear ns C.args
  fields : ∀ entry ∈ d.ctors, ∀ f ∈ entry.2.fields, FreshField ns f
  returns : ∀ entry ∈ d.ctors, Clear ns entry.2.ret

theorem name {n : Name} (hit : n ∉ ns) (ls : List VLevel) :
    (Expr.const n ls).mentions ns = false := by
  rw [mentions,any_nameEqB]
  exact Bool.eq_false_iff.mpr (fun h => hit (List.contains_iff_mem.mp h))

variable (b : Input ns d)
include b

theorem indices (i : Nat) : Clear ns (d.indicesOf i) := by
  rw [InductDecl.indicesOf]
  split
  · exact b.indices _ (List.mem_of_getElem? (by assumption))
  · simp [Clear]

theorem subject (inside : i < d.ntypes) (k : Nat) (args : Clear ns xs) :
    (d.typeApp i k xs).mentions ns = false := by
  rw [InductDecl.typeApp]
  split
  · rename_i C origin
    obtain ⟨fresh,ok⟩ := b.container _ _ origin
    exact (mentions_appN ..).mpr ⟨name fresh _,append (shifted ok _ _) args⟩
  · rename_i bare
    exact (mentions_appN ..).mpr ⟨name (b.subject _ inside bare) _,append (vars _ _ _) args⟩

theorem constructed (entry : (i,c) ∈ d.ctors) (k : Nat) (args : Clear ns xs) :
    (d.ctorApp i c k xs).mentions ns = false := by
  rw [InductDecl.ctorApp]
  have fresh := b.constructor _ _ entry
  split
  · rename_i C origin
    exact (mentions_appN ..).mpr
      ⟨name fresh _,append (shifted (b.container _ _ origin).2 _ _) args⟩
  · exact (mentions_appN ..).mpr ⟨name fresh _,append (vars _ _ _) args⟩

theorem domains {fs : List Field} {n : Nat}
    (well : d.FieldsScoped n fs) (fresh : ∀ f ∈ fs, FreshField ns f) (k : Nat) :
    Clear ns (ConstructorTelescopes.domains d k fs) := by
  induction fs generalizing n k with
  | nil => simp [Clear,ConstructorTelescopes.domains]
  | cons f fs ih =>
    rw [ConstructorTelescopes.domains]
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp fresh
    refine List.forall_mem_cons.mpr ⟨?_,ih well.2 tail _⟩
    rw [ConstructorTelescopes.canonical]
    unfold FreshField at first
    cases kind : f.kind with
    | nonrecursive => rw [kind] at first; exact first
    | recursive xs j is =>
      rw [kind] at first
      exact telescope.mpr ⟨first.1,subject b (well.1.2 _ _ _ kind).1 _ first.2⟩


theorem motive (q : Policy) (inside : i < d.ntypes) :
    (q.motive d i).mentions ns = false := by
  apply telescope.mpr
  refine ⟨levels (indices b i) _ _,?_⟩
  rw [mentions,Policy.liftLevels,mentions_instL,subject b inside _ (vars _ _ _),Policy.target]
  split <;> rfl

theorem motives (q : Policy) : Clear ns (q.motives d) := by
  apply indep
  intro e mem
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
  exact motive b q (List.mem_range.mp inside)

theorem hypothesis (q : Policy) (entry : (i,c) ∈ d.ctors) (n : Nat)
    {pos : Nat × List Expr × Nat × List Expr} (hit : pos ∈ InductDecl.recFields c.fields) :
    (q.recursiveField d false n pos).mentions ns = false := by
  obtain ⟨k,xs,j,is⟩ := pos
  obtain ⟨lt,kind⟩ := InductDecl.mem_recFields hit
  have fresh := b.fields _ entry _ (List.getElem_mem lt)
  change FreshField ns (c.fields[k]) at fresh
  change c.fields[k].kind = .recursive xs j is at kind
  rw [FreshField,kind] at fresh
  rw [Policy.recursiveField]
  apply telescope.mpr
  refine ⟨lift (lift (levels fresh.1 _ _) _ _) _ _,?_⟩
  rw [mentions,Bool.or_eq_false_iff,mentions_appN,mentions_appN]
  refine ⟨⟨rfl,?_⟩,rfl,vars _ _ _⟩
  intro e mem
  obtain ⟨x,ok,rfl⟩ := List.mem_map.mp mem
  rw [mentions_liftN,mentions_liftN]
  exact levels fresh.2 _ _ _ ok

variable (valid : d.Scoped) (fits : ∀ i c, (i,c) ∈ d.ctors →
    c.fields.map Field.type = ConstructorTelescopes.domains d 0 c.fields)
include valid fits

theorem minor (q : Policy) (entry : (i,c) ∈ d.ctors) :
    (q.minor d i c).mentions ns = false := by
  have fields : Clear ns (c.fields.map Field.type) := by
    rw [fits _ _ entry]
    exact domains b (valid.fields _ entry) (b.fields _ entry) _
  apply telescope.mpr
  refine ⟨append (lift ?_ _ _) (indep ?_ _),?_⟩
  · simpa only [List.map_map,Function.comp_def] using levels fields q d
  · intro e mem
    obtain ⟨pos,hit,rfl⟩ := List.mem_map.mp mem
    exact hypothesis b q entry _ hit
  · rw [mentions,Bool.or_eq_false_iff,Policy.liftLevels,mentions_instL,mentions_appN]
    refine ⟨⟨rfl,?_⟩,constructed b entry _ (vars _ _ _)⟩
    intro e mem
    obtain ⟨x,ok,rfl⟩ := List.mem_map.mp mem
    rw [mentions_liftN,mentions_liftN]
    exact levels (b.returns _ entry) _ _ _ ok

theorem prefixTel (q : Policy) : Clear ns (q.prefixTel d) := by
  refine append (append (levels b.params q d) (motives b q)) (indep ?_ _)
  intro e mem
  obtain ⟨⟨i,c⟩,entry,rfl⟩ := List.mem_map.mp mem
  exact minor b valid fits q entry

theorem signature (q : Policy) (inside : i < d.ntypes) :
    (q.signature d i).mentions ns = false := by
  apply telescope.mpr
  refine ⟨append (prefixTel b valid fits _) (lift (levels (indices b i) _ _) _ _),?_⟩
  rw [mentions,Bool.or_eq_false_iff,Policy.liftLevels,mentions_instL,
    mentions,Bool.or_eq_false_iff,mentions_appN]
  exact ⟨subject b inside _ (vars _ _ _),⟨rfl,vars _ _ _⟩,rfl⟩

omit valid fits b in
/-- The result concerns the type only. A call in a method body
contains a genuine recursive constant, even at zero arguments. -/
theorem call (q : Policy) (d : InductDecl) (i k : Nat) :
    (q.head d i k).mentions [d.recNameOf i] = true := by
  apply Decidable.byContradiction
  rw [Bool.not_eq_true]
  intro nope
  have missing := ((mentions_appN ..).mp nope).1
  simp [mentions,nameEqB_iff.mpr (rfl : d.recNameOf i = d.recNameOf i)] at missing


omit b valid fits

open PublishedNames (names entries Partition)
open ContainerParameters (later Available)

def recursors (d : InductDecl) := (List.range d.ntypes).map d.recNameOf

theorem included {n : Name} (mem : n ∈ recursors d) : n ∈ names d := by
  rw [ContainerParameters.names_eq]
  exact List.mem_append_right _ (List.mem_append_right _ mem)

theorem avoids {xs : List Expr} (fresh : Clear (names d) xs) : Clear (recursors d) xs :=
  fun _ m => mentions_mono (fun _ h => included h) (fresh _ m)

theorem outside {n : Name} (distinct : (names d).Nodup) {role : BlockNames.Role}
    (other : ∀ i, role ≠ .recursor i) (hit : BlockNames.find n (entries d) = some role) :
    n ∉ recursors d := by
  intro mem
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
  exact other i (Option.some.inj (hit.symm.trans
    (PublishedNames.recursor_at distinct (List.mem_range.mp inside))))

theorem earlier (distinct : (names d).Nodup) (before : Partition d)
    (source : ContainerAuthority.External d) (args : Available d)
    (params : Clear (names d) d.params)
    (ind : ∀ t ∈ d.types, Clear (names d) t.indices)
    (fields : ∀ entry ∈ d.ctors, ∀ f ∈ entry.2.fields, FreshField (names d) f)
    (returns : ∀ entry ∈ d.ctors, Clear (names d) entry.2.ret) :
    Input (recursors d) d where
  params := avoids params
  indices _ m := avoids (ind _ m)
  subject _ inside bare := outside distinct (by nofun) (PublishedNames.type_at distinct before inside bare)
  constructor i c entry := by
    obtain ⟨ty,seen,mem⟩ := InductDecl.mem_ctors.mp entry
    obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
    have slot := ConstructorOrder.member.mpr ⟨ty,seen,hit⟩
    cases how : d.containerOf i with
    | none => exact outside distinct (by nofun) (PublishedNames.constructor_at distinct before slot how)
    | some C => exact fun m => ContainerAuthority.copied_ctor source how slot (included m)
  container j C fromOld := by
    refine ⟨fun h => ContainerAuthority.copied_type source fromOld (included h),?_⟩
    exact fun e mem => mentions_mono (fun _ h => List.mem_append_right _ h) (args j C fromOld e mem).2
  fields entry m f hit := by
    have given := fields entry m f hit
    unfold FreshField at given ⊢
    cases how : f.kind with
    | nonrecursive =>
      rw [how] at given
      exact mentions_mono (fun _ h => included h) given
    | recursive =>
      rw [how] at given
      exact ⟨avoids given.1,avoids given.2⟩
  returns _ m := avoids (returns _ m)

theorem excludes (b : Input (recursors d) d) (valid : d.Scoped)
    (fits : ∀ i c, (i,c) ∈ d.ctors → c.fields.map Field.type = ConstructorTelescopes.domains d 0 c.fields)
    (q : Policy) (inside : i < d.ntypes) (ls : List VLevel) :
    ((q.signature d i).instL ls).mentions (recursors d) = false := by
  rw [mentions_instL]
  exact signature b valid fits q inside

end Mettapedia.Languages.Lean.Spec.SignatureSupport
