module

public import Mettapedia.Languages.Lean.Spec.Versions.ConstructorTelescopes

/-!
# Reading recursive arguments at their displayed types

A field can have three presentations. Its declaration contains a
domain, the kernel supplies a type for the method binder, and a
recursive argument has a telescope ending in a particular family.
The last is what a constructor with a bound family variable displays.

Replace only the type of the method binder. The original constructor
declarations, universe choices and locations of recursive calls must
survive. The conversion relating the products is supplied by the
field judgments of a checked family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
namespace CanonicalRecursion

open InductDecl Expr
open ConstructorTelescopes (canonical domains)
open Lean4Lean (VLevel)

variable {d : InductDecl} {i k : Nat} {f : Field} {fs : List Field} {c : Constructor}

def fields (d : InductDecl) : Nat → List Field → List Field
  | _, [] => []
  | k, f :: fs => {f with type := canonical d k f} :: fields d (k+1) fs

def constructor (d : InductDecl) (c : Constructor) :=
  {c with fields := fields d 0 c.fields}

def family (d : InductDecl) (t : InductiveType) :=
  {t with ctors := t.ctors.map (constructor d)}

def display (d : InductDecl) : InductDecl :=
  {d with types := d.types.map (family d)}

theorem types (d : InductDecl) (k : Nat) (fs : List Field) :
    (fields d k fs).map Field.type = domains d k fs := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih => rw [fields,List.map_cons,domains,ih]

theorem unchanged {A : Type} (observe : Field → A)
    (stable : ∀ f t, observe {f with type := t} = observe f) (d : InductDecl)
    (k : Nat) (fs : List Field) : (fields d k fs).map observe = fs.map observe := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih =>
    rw [fields,List.map_cons,List.map_cons,stable,ih]

theorem length (d : InductDecl) (k : Nat) (fs : List Field) :
    (fields d k fs).length = fs.length := by
  simpa only [List.length_map] using congrArg List.length (unchanged Field.dom (fun _ _ => rfl) d k fs)

theorem ntypes (d : InductDecl) : (display d).ntypes = d.ntypes := by
  simp [InductDecl.ntypes,display]

theorem norig (d : InductDecl) : (display d).norig = d.norig := by
  simp only [InductDecl.norig,display,List.takeWhile_map,List.length_map]
  rfl

theorem typeName (d : InductDecl) : (display d).typeName = d.typeName := by
  funext j
  simp only [InductDecl.typeName,display,List.getElem?_map,Option.map_map]
  rfl

theorem container (d : InductDecl) : (display d).containerOf = d.containerOf := by
  funext j
  simp only [containerOf,display,List.getElem?_map]
  cases d.types[j]? <;> rfl

theorem indices (d : InductDecl) : (display d).indicesOf = d.indicesOf := by
  funext j
  simp only [indicesOf,display,List.getElem?_map]
  cases d.types[j]? <;> rfl

theorem applied (d : InductDecl) : (display d).typeApp = d.typeApp := by
  funext j depth is
  rw [typeApp,container,typeName,typeApp]
  rfl

theorem recursor (d : InductDecl) : (display d).recNameOf = d.recNameOf := by
  funext j
  rw [recNameOf,norig,typeName,recNameOf]

theorem public_type (d : InductDecl) (i : Nat) (c : Constructor) :
    (display d).ctorType i (constructor d c) = d.ctorType i c := by
  rw [ctorType,ctorType,typeName]
  simp only [constructor,unchanged Field.dom (fun _ _ => rfl),length]
  rfl

theorem constructors (d : InductDecl) :
    (display d).ctors = d.ctors.map fun p => (p.1,constructor d p.2) := by
  simp only [ctors,display,List.zipIdx_map,List.flatMap_map,List.map_flatMap,List.map_map]
  congr 1
  funext ⟨t,i⟩
  simp [family,Function.comp_def]

theorem at_constructor (d : InductDecl) (i j : Nat) (t : InductiveType)
    (here : d.types[i]? = some t) (read : t.ctors[j]? = some c) :
    (display d).types[i]? = some (family d t) ∧
    (family d t).ctors[j]? = some (constructor d c) := by
  simp [display,family,here,read]

theorem result (d : InductDecl) : (display d).resultLevel = d.resultLevel := by
  cases d with | mk u ps ts => cases ts <;> rfl

theorem in_return (d : InductDecl) (c : Constructor) :
    fieldsInRet (constructor d c) = fieldsInRet c := by
  have move := congrArg (fun xs => xs.zipIdx) (unchanged Field.level (fun _ _ => rfl) d 0 c.fields)
  letI : DecidableRel ((· ≈ ·) : VLevel → VLevel → Prop) := VLevel.instDecidableRelEquiv
  have byLevel (xs : List Field) :
      ((xs.map Field.level).zipIdx.all fun p =>
        decide (p.1 ≈ .zero) || c.ret.contains (.bvar (xs.length - 1 - p.2))) =
      (xs.zipIdx.all fun p =>
        decide (p.1.level ≈ .zero) || c.ret.contains (.bvar (xs.length - 1 - p.2))) := by
    rw [List.zipIdx_map,List.all_map]
    rfl
  unfold fieldsInRet constructor
  dsimp only
  refine (byLevel (fields d 0 c.fields)).symm.trans (Eq.trans ?_ (byLevel c.fields))
  rw [move,length]

theorem elimination (d : InductDecl) : (display d).largeElim = d.largeElim := by
  rw [largeElim,result,largeElim]
  cases h : d.types with
  | nil => simp [display,h]
  | cons t ts =>
    cases ts with
    | cons => simp [display,h]
    | nil =>
      cases cs : t.ctors with
      | nil => simp [display,h,family,cs]
      | cons c cs' =>
        cases cs' <;> simp [display,h,family,cs,in_return]

theorem levels (d : InductDecl) : (display d).blockLevels = d.blockLevels := by
  rw [blockLevels,elimination,blockLevels]
  rfl

theorem to_rec (d : InductDecl) : (display d).toRec = d.toRec := by
  funext x
  rw [toRec,levels,toRec]


theorem field_scoped (valid : d.Scoped) (ok : d.FieldScoped (d.nparams + k) f) :
    (display d).FieldScoped ((display d).nparams + k) {f with type := canonical d k f} := by
  refine ⟨?_,?_⟩
  · change (canonical d k f).ClosedN (d.nparams + k)
    unfold canonical
    cases how : f.kind with
    | nonrecursive => exact ok.1
    | recursive xs j is =>
      obtain ⟨_,bound,good⟩ := ok.2 xs j is how
      apply bound.forallTel
      rw [Nat.add_assoc]
      exact valid.typeApp j (by rw [← Nat.add_assoc]; exact good)
  · intro xs j is shape
    rw [ntypes]
    exact ok.2 xs j is shape

theorem fields_scoped (valid : d.Scoped) (ok : d.FieldsScoped (d.nparams + k) fs) :
    (display d).FieldsScoped ((display d).nparams + k) (fields d k fs) := by
  induction fs generalizing k with
  | nil => exact ok
  | cons f fs ih =>
    rw [FieldsScoped] at ok
    rw [fields,FieldsScoped]
    exact ⟨field_scoped valid ok.1, ih (k := k+1) ok.2⟩

theorem scope (valid : d.Scoped) : (display d).Scoped where
  params := valid.params
  indices := by
    intro t h
    obtain ⟨original,mem,rfl⟩ := List.mem_map.mp h
    exact valid.indices original mem
  type := by
    intro t h
    rw [norig,display,← List.map_take] at h
    obtain ⟨original,mem,rfl⟩ := List.mem_map.mp h
    exact valid.type original mem
  container := by
    intro t h C atC
    obtain ⟨original,mem,rfl⟩ := List.mem_map.mp h
    exact valid.container _ mem C atC
  ctorType := by
    intro dc h here
    rw [constructors] at h
    obtain ⟨⟨j,a⟩,mem,rfl⟩ := List.mem_map.mp h
    rw [container] at here
    change ((display d).ctorType j (constructor d a)).ClosedN 0
    rw [public_type]
    exact valid.ctorType _ mem here
  fields := by
    intro dc h
    rw [constructors] at h
    obtain ⟨original,mem,rfl⟩ := List.mem_map.mp h
    exact fields_scoped (k := 0) valid (valid.fields _ mem)
  ret := by
    intro dc h
    rw [constructors] at h
    obtain ⟨original,mem,rfl⟩ := List.mem_map.mp h
    simp only [constructor,length]
    exact valid.ret original mem

/-- All names, indices and parameter arguments on the right hand
side are still those of the displayed family itself. -/
theorem fixed (d : InductDecl) (k : Nat) (f : Field) :
    canonical (display d) k {f with type := canonical d k f} = canonical d k f := by
  simp only [canonical,applied]
  cases f.kind <;> rfl

theorem same_fields (d : InductDecl) (k : Nat) (xs : List Field) :
    fields (display d) k (fields d k xs) = fields d k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons f xs ih => rw [fields,fields,fixed,ih]

theorem idempotent (d : InductDecl) : display (display d) = display d := by
  have stable (t : InductiveType) : family (display d) (family d t) = family d t := by
    simp [family,List.map_map,Function.comp_def,constructor,same_fields]
  change {display d with types := (d.types.map (family d)).map (family (display d))} = _
  rw [List.map_map,show family (display d) ∘ family d = family d from funext stable]
  rfl

theorem at_fields (d : InductDecl) (i : Nat) (c : Constructor)
    (h : (i,c) ∈ (display d).ctors) :
    c.fields.map Field.type = domains (display d) 0 c.fields := by
  have same := h
  rw [constructors] at same
  obtain ⟨⟨j,c'⟩,_,eq⟩ := List.mem_map.mp same
  change (j,constructor d c') = (i,c) at eq
  cases eq
  rw [← types,constructor]
  simp only [same_fields]


theorem locations (d : InductDecl) (k : Nat) (fs : List Field) :
    recFields (fields d k fs) = recFields fs := by
  let calls (kinds : List FieldKind) := kinds.zipIdx.filterMap fun (kind,p) =>
    match kind with
    | .nonrecursive => none
    | .recursive xs j is => some (p,xs,j,is)
  have byKind (xs : List Field) : calls (xs.map Field.kind) = recFields xs := by
    unfold calls
    rw [List.zipIdx_map,List.filterMap_map]
    rfl
  rw [← byKind,← byKind fs,unchanged Field.kind (fun _ _ => rfl)]

theorem names (d : InductDecl) : (display d).typeNames = d.typeNames := by
  rw [typeNames,norig,typeNames]
  simp only [display,← List.map_take,List.map_map]
  rfl

theorem mentions (d : InductDecl) : (display d).isRec = d.isRec := by
  simp only [InductDecl.isRec,constructors,names,List.any_map]
  apply congrArg (List.any d.ctors)
  funext p
  have preserved := congrArg (fun terms => terms.any (Expr.mentions d.typeNames))
    (unchanged Field.dom (fun _ _ => rfl) d 0 p.2.fields)
  simp only [List.any_map] at preserved
  simp only [Function.comp_def,constructor]
  exact congrArg (fun b => p.2.params.any (Expr.mentions d.typeNames) || b) preserved

theorem recursion (d : InductDecl) : Block.isRecB (display d) = Block.isRecB d := by
  simp only [Block.isRecB,mentions,constructors,List.any_map,Function.comp_def,constructor,locations]

theorem motive (d : InductDecl) : (display d).motiveType = d.motiveType := by
  funext j
  simp only [motiveType,indices,to_rec,applied,elimSort,elimination]

theorem recOp (d : InductDecl) : (display d).recConst = d.recConst := by
  funext j
  rw [recConst,recursor,recUvars,elimination,recConst,recUvars]
  rfl

theorem constant (d : InductDecl) (k i : Nat) (c : Constructor) (args : List Expr) :
    (display d).ctorApp i (constructor d c) k args = d.ctorApp i c k args := by
  rw [ctorApp,container,ctorApp]
  rfl

/-- After stripping the binder list, the displayed product uses
the same family and the same return indices. -/
theorem product (d : InductDecl) (i : Nat) (c : Constructor) :
    forallTel ((constructor d c).fields.map Field.type)
        ((display d).typeApp i (constructor d c).fields.length (constructor d c).ret) =
      ConstructorTelescopes.displayed d i c := by
  rw [applied,ConstructorTelescopes.displayed]
  simp only [constructor,types,length]

theorem at_header {t : Theory} {r : Layout.Request} (stage : HeaderStage t r)
    {ty : InductiveType} (atType : r.d.types[i]? = some ty) (atCtor : c ∈ ty.ctors) :
    let result := r.d.typeApp i c.fields.length c.ret
    let level := Expr.sort (ConstructorTelescopes.bound ty.level c.fields)
    let J := familyJ t r.safety r.d.uvars r.d.params.reverse
    let c' := constructor r.d c
    let product' := forallTel (c'.fields.map Field.type)
      ((display r.d).typeApp i c'.fields.length c'.ret)
    J (forallTel (c.fields.map Field.dom) result) product' level ∧
    J (forallTel (c.fields.map Field.type) result) product' level := by
  dsimp only
  rw [product]
  exact ConstructorTelescopes.comparison stage atType atCtor

end CanonicalRecursion
end Mettapedia.Languages.Lean.Spec.Revision
