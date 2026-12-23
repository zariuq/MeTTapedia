module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorNames

/-!
# Checked views of the same constructor

Every earlier operation at a declaration position is related to
the final operation by a typed permutation. The number of local
binders follows each field as well as its dependent type. In
particular, a function-valued field cannot silently acquire a binder.

The interpretation exposes either the closed operation as a value
or its application to actual fields. The latter uses the very same
checked telescope permutation, with no name-based defaults.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ContextualOperationDeclarations (Operation Argument)
open ModuleSource
open ModuleSource.JudgmentTelescopes (Section)
open DependentFormation.Standard (defaults)
open DependentSignatures (Scope Profile TelescopePermutation)
open LbnfDecode (Decode)

def localDepths (op : Operation) := op.arguments.map (fun a => a.locals.length)

variable {p q : Profile Tower.Head}

def checked (old current : Operation) (p q : Profile Tower.Head) :
    Option (TelescopePermutation p q) := do
  let f ← TelescopePermutation.named p q (fieldNames old) (fieldNames current)
  guard (TelescopePermutation.reorder f.slots (localDepths old) = some (localDepths current))
  return f

theorem checked_iff (old current : Operation) (f : TelescopePermutation p q) :
    checked old current p q = some f ↔
      TelescopePermutation.Matches (fieldNames old) (fieldNames current) f.slots ∧
        TelescopePermutation.reorder f.slots (localDepths old) = some (localDepths current) := by
  rw [← TelescopePermutation.named_iff]
  constructor
  · intro yes
    simp only [checked,guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at yes
    obtain ⟨_,named,_,ok,rfl⟩ := yes
    split at ok
    · exact ⟨named,by assumption⟩
    · contradiction
  · rintro ⟨names,shape⟩
    simp [checked,names,shape]

def compatible (xs : Registry) (current : Version) (result : Profile Tower.Head)
    (prior : Version) : Bool :=
  match profile xs prior with
  | none => false
  | some original => (checked prior.operation current.operation original result).isSome

def resolve (xs : Registry) (s : Named) : Decode (DeclName × Profile Tower.Head) := do
  let some now := profile xs s.active | throw s!"unknown type in {s.label}"
  unless s.prior.all (compatible xs s.active now) do
    throw s!"replacement of {s.label} changes a dependent field or its result"
  return (key xs s,now)

theorem replacement {xs : Registry} {s : Named} {name p}
    (ok : resolve xs s = .ok (name,p)) {v} (used : v ∈ s.prior) :
    ∃ (q : Profile Tower.Head) (f : TelescopePermutation q p),
      profile xs v = some q ∧
      TelescopePermutation.Matches (fieldNames v.operation) (fieldNames s.active.operation) f.slots ∧
      TelescopePermutation.reorder f.slots (localDepths v.operation) =
        some (localDepths s.active.operation) := by
  unfold resolve at ok
  split at ok
  · split at ok
    · rename_i all
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
      have good := List.all_eq_true.mp all v used
      unfold compatible at good
      split at good
      · contradiction
      · rename_i q seen
        obtain ⟨f,computed⟩ := Option.isSome_iff_exists.mp good
        exact ⟨q,f,seen,(checked_iff ..).mp computed⟩
    · contradiction
  · contradiction

structure Interpretation where
  source : Spelling
  name : DeclName
  before : Profile Tower.Head
  after : Profile Tower.Head
  change : TelescopePermutation before after

def interpret (xs : Registry) (old current : Named) : Option Interpretation := do
  guard (old.kind = current.kind)
  let q ← profile xs current.active
  if old.active = current.active then
    return ⟨spelling old,key xs current,q,q,.identity q⟩
  let p ← profile xs old.active
  let f ← checked old.active.operation current.active.operation p q
  return ⟨spelling old,key xs current,p,q,f⟩

theorem selected {xs : Registry} {old current : Named} {i : Interpretation}
    (ok : interpret xs old current = some i) :
    i.source = spelling old ∧ i.name = key xs current ∧
    profile xs old.active = some i.before ∧ profile xs current.active = some i.after := by
  simp only [interpret,guard,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,a,after,h⟩ := ok
  split at h
  · rename_i same
    cases h
    exact ⟨rfl,rfl,by simpa only [same] using after,after⟩
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p,before,_,_,eq⟩ := h
    cases eq
    exact ⟨rfl,rfl,before,after⟩

abbrev View := List Interpretation

def reading (xs scope : Registry) : Option View :=
  scope.zipIdx.mapM fun (old,i) => do
    let current ← xs[i]?
    interpret xs old current

theorem position {xs earlier : Registry} {v : View} (ok : reading xs earlier = some v)
    (i : Fin earlier.length) :
    ∃ current k, xs[i.val]? = some current ∧ v[i.val]? = some k ∧
      interpret xs (earlier.get i) current = some k := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp ok)
  have size : i.val < earlier.zipIdx.length := by simp
  have further : i.val < v.length := size.trans_eq all.1
  have here := all.2 i.val size further
  simp only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add,
    bind,Option.bind_eq_some_iff] at here
  obtain ⟨current,which,active⟩ := here
  exact ⟨current,_,which,List.getElem?_eq_getElem further,active⟩

def lookup (v : View) (k : Kind) (name : String) : Option Interpretation :=
  v.find? (fun i => i.source.available && i.source.kind == k && i.source.label == name)

theorem available {v : View} {k : Kind} {name : String} {i : Interpretation}
    (found : lookup v k name = some i) :
    i ∈ v ∧ i.source.available ∧ i.source.kind = k ∧ i.source.label = name := by
  have yes := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at yes
  exact ⟨List.mem_of_find?_eq_some found,yes.1.1,yes.1.2,yes.2⟩

def Interpretation.image (i : Interpretation) : Image :=
  ⟨i.name,i.before.arity,i.after.arity,i.change.slots⟩

private theorem telescope_size {H : Type} {n : Nat}
    (projections : DependentSignatures.Projections H) (scope : Scope H n) (ctx : Ctx H n)
    (fields : List InductiveSyntax.Binder) (result : InductiveSyntax.Term)
    {t : Profile H} (ok : DependentSignatures.telescope projections scope ctx fields result =
      some t) : t.arity = n + fields.length := by
  induction fields generalizing n with
  | nil =>
    simp only [DependentSignatures.telescope,bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl
  | cons arg fields ih =>
    rw [DependentSignatures.telescope] at ok
    obtain ⟨a,_,seen⟩ := Option.bind_eq_some_iff.mp ok
    have used := ih _ _ seen
    simp only [List.length_cons]
    omega

private theorem field_count {xs : Registry} {v : Version} {t : Profile Tower.Head}
    (ok : profile xs v = some t) :
    t.arity = (fieldNames v.operation).length := by
  have count := telescope_size _ _ _ _ _ ok
  simpa [ContextualOperationDeclarations.Operation.declaration,fieldNames] using count

private theorem layout_checked (label : DeclName) {xs ys : List String} {m n : Nat}
    {f : Fin m ≃ Fin n} (matchAt : TelescopePermutation.Matches xs ys f) :
    layout label xs ys = some ⟨label,m,n,f⟩ := by
  have lhs := matchAt.1
  have rhs := matchAt.2.1
  subst m n
  have same := (TelescopePermutation.permutation_iff xs ys f).mpr matchAt
  by_cases eq : xs = ys
  · subst ys
    have r : TelescopePermutation.Matches xs xs (Equiv.refl (Fin xs.length)) :=
      ⟨rfl,rfl,matchAt.2.2.1,matchAt.2.2.1,fun _ => rfl⟩
    have id := (TelescopePermutation.permutation_iff _ _ _).mpr r
    obtain rfl := Option.some.inj (same.symm.trans id)
    simp [layout]
  · simp [layout,eq,same]

/-- Constructor names inside the types of fields and names used in
terms have the same image, including their order of application. -/
theorem common_image {xs : Registry} {old current : Named} {i : Interpretation}
    (ok : interpret xs old current = some i) :
    layout (key xs current) (fieldNames old.active.operation)
      (fieldNames current.active.operation) = some i.image := by
  simp only [interpret,guard,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,a,after,h⟩ := ok
  split at h
  · rename_i same
    cases h
    have count := field_count after
    simp only [layout,same,ite_true,pure,Option.some.injEq,Interpretation.image,
      TelescopePermutation.identity]
    rw [count,same]
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p,_,change,made,eq⟩ := h
    cases eq
    exact layout_checked _ ((checked_iff ..).mp made).1

def term (i : Interpretation) : Tower.Tm 0 := i.image.term

def globals (v : View) (k : Kind) : Scope Tower.Head 0 := fun name =>
  ((lookup v k name <|> lookup v (if k = .operation then .family else .operation) name).map term)
    <|> collectionGlobal name <|> defaults.globals name <|> universe? name

variable (i : Interpretation) {n : Nat}

def apply (args : Sub Tower.Head i.before.arity n) :=
  DependentSignatures.ConstructorImage.invoke i.name i.change.slots args

theorem typed {R : Rules Tower.Head} {Γ : Tower.Ctx n}
    (declared : FormationSensitive.DeclarationSpine R Γ (.const i.name) (liftClosed i.after.type))
    {args : Sub Tower.Head i.before.arity n}
    (admitted : FormationSensitive.CtxMor R i.before.arguments Γ args) :
    FormationSensitive.DeclarationSpine R Γ (apply i args) (subst args i.before.result) :=
  DependentSignatures.ConstructorImage.typed i.name i.change declared admitted

theorem under_binder (args : Sub Tower.Head i.before.arity n) :
    liftSub (i.change.move args) = fun j => liftSub args (liftRen i.change.slots.symm j) :=
  i.change.below_binder args

theorem replay (args : Sub Tower.Head i.before.arity n)
    (moves : ¬ ∀ j, (i.change.slots j).val = j.val) :
    (FormationCheckedTelescopePrograms.applicationCode i.before.arguments args
      (i.change.body i.name)).check (fun _ _ => False) FormationCheckedTelescopePrograms.noRoot
      (i.before.apply (liftClosed (term i)) args) (apply i args) = true := by
  have whole : term i = i.change.abstraction i.name := by
    change (if ∀ j, (i.change.slots j).val = j.val then Tm.const i.name
      else DependentSignatures.ConstructorImage.sectionTerm i.name i.change.slots) = _
    rw [ite_eq_right moves,DependentSignatures.ConstructorImage.section_eq]
  rw [whole,apply,DependentSignatures.ConstructorImage.interpreted]
  exact i.change.replay _ _

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.replacement
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.position
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.typed
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.replay

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.common_image
