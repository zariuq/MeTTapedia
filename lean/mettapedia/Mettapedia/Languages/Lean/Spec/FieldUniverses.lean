module

public import Mettapedia.Languages.Lean.Spec.ConstructorFormation

/-!
# Changing the inferred universe annotations of a family

A field's level belongs to its derivation. It is absent from both
the constructor's declared domain and the family header. Replacing
these annotations preserves the two signatures. Elimination is a
separate question because a field's proof status can affect it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldUniverses

open Lean4Lean (VLevel)
open Expr InductDecl Revision.ConstructorTelescopes

abbrev Assignment := Constructor → List VLevel

/-- Pair the positions in the row with the inferred sorts. Unpaired
positions are retained by the operation. For a checked row the two
lists have equal length. -/
def put : List Field → List VLevel → List Field
  | [],_ => []
  | fs,[] => fs
  | f::fs,u::us => {f with level := u} :: put fs us

variable (pick : Assignment) (d : InductDecl) (c : Constructor)

def annotate (c : Constructor) := {c with fields := put c.fields (pick c)}
def member (ty : InductiveType) := {ty with ctors := ty.ctors.map (annotate pick)}
def group (d : InductDecl) := {d with types := d.types.map (member pick)}

theorem observed {α : Type} (inspect : Field → α)
    (keep : ∀ f u, inspect {f with level := u} = inspect f)
    (fs : List Field) (us : List VLevel) :
    (put fs us).map inspect = fs.map inspect := by
  induction fs generalizing us with
  | nil => rfl
  | cons _ _ ih =>
    cases us with
    | nil => rfl
    | cons => rw [put,List.map_cons,List.map_cons,keep,ih]

theorem length (fs : List Field) (us : List VLevel) :
    (put fs us).length = fs.length := by
  simpa only [List.length_map] using
    congrArg List.length (observed Field.kind (fun _ _ => rfl) fs us)

theorem recorded {fs : List Field} {us : List VLevel} (size : us.length = fs.length) :
    (put fs us).map Field.level = us := by
  induction fs generalizing us with
  | nil => cases us <;> first | rfl | cases size
  | cons f fs ih =>
    cases us with
    | nil => cases size
    | cons u us => rw [put,List.map_cons,ih (Nat.succ.inj size)]

theorem recover (fs : List Field) : put fs (fs.map Field.level) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.map_cons,put,ih]

theorem arity : (group pick d).ntypes = d.ntypes := List.length_map ..

theorem originals : (group pick d).norig = d.norig := by
  simp only [norig,group,List.takeWhile_map,List.length_map]
  rfl

theorem level : (group pick d).resultLevel = d.resultLevel := by
  cases d with | mk _ _ ts => cases ts <;> rfl

theorem names : (group pick d).typeNames = d.typeNames := by
  rw [typeNames,originals,typeNames]
  simp only [group,← List.map_take,List.map_map]
  rfl

theorem name : (group pick d).typeName = d.typeName := by
  funext i
  simp only [typeName,group,List.getElem?_map,Option.map_map]
  rfl

theorem container : (group pick d).containerOf = d.containerOf := by
  funext i
  simp only [containerOf,group,List.getElem?_map]
  cases d.types[i]? <;> rfl

theorem indices : (group pick d).indicesOf = d.indicesOf := by
  funext i
  simp only [indicesOf,group,List.getElem?_map]
  cases d.types[i]? <;> rfl

theorem application : (group pick d).typeApp = d.typeApp := by
  funext i k is
  rw [typeApp,container,name,typeApp]
  rfl

theorem constructors :
    (group pick d).ctors = d.ctors.map fun p => (p.1,annotate pick p.2) := by
  simp only [ctors,group,List.zipIdx_map,List.flatMap_map,List.map_flatMap,List.map_map]
  congr 1
  funext ⟨t,i⟩
  simp [member,Function.comp_def]

theorem calls (fs : List Field) (us : List VLevel) : recFields (put fs us) = recFields fs := by
  let collect (ks : List FieldKind) := ks.zipIdx.filterMap fun (kind,p) =>
    match kind with
    | .nonrecursive => none
    | .recursive xs j is => some (p,xs,j,is)
  have project (xs : List Field) : collect (xs.map Field.kind) = recFields xs := by
    unfold collect
    rw [List.zipIdx_map,List.filterMap_map]
    rfl
  rw [← project,← project fs,observed Field.kind (fun _ _ => rfl)]

theorem mentions : (group pick d).isRec = d.isRec := by
  simp only [InductDecl.isRec,constructors,names,List.any_map]
  apply congrArg (List.any d.ctors)
  funext p
  have kept := congrArg (fun terms => terms.any (Expr.mentions d.typeNames))
    (observed Field.dom (fun _ _ => rfl) p.2.fields (pick p.2))
  simp only [List.any_map] at kept
  exact congrArg (fun b => p.2.params.any (Expr.mentions d.typeNames) || b) kept

theorem recursive : Block.isRecB (group pick d) = Block.isRecB d := by
  simp only [Block.isRecB,mentions,constructors,List.any_map,Function.comp_def,annotate,calls]

theorem reflexive : Block.isReflexiveB (group pick d) = Block.isReflexiveB d := by
  simp only [Block.isReflexiveB,Block.writtenReflexive,constructors,names,List.any_map]
  apply congrArg (List.any d.ctors)
  funext p
  have kept := congrArg (fun terms => terms.any (Block.writtenFunction d.typeNames))
    (observed Field.dom (fun _ _ => rfl) p.2.fields (pick p.2))
  simp only [List.any_map] at kept
  exact congrArg (fun b => p.2.params.any (Block.writtenFunction d.typeNames) || b) kept

theorem header (b : Bool) (ty : InductiveType) :
    Block.typeInfo (group pick d) b (member pick ty) = Block.typeInfo d b ty := by
  rw [Block.typeInfo,arity,originals,names,recursive,reflexive,Block.typeInfo]
  simp only [member,List.map_map]
  rfl

theorem headers (b : Bool) : Block.typeInfos (group pick d) b = Block.typeInfos d b := by
  rw [Block.typeInfos,originals,Block.typeInfos]
  simp only [group,← List.map_take,List.map_map]
  exact List.map_congr_left (fun x _ => header pick d b x)

theorem signature (i : Nat) :
    (group pick d).ctorType i (annotate pick c) = d.ctorType i c := by
  rw [ctorType,name,ctorType]
  simp only [annotate,observed Field.dom (fun _ _ => rfl),length]
  rfl

theorem position (i : Nat) :
    Block.ctorIdx (group pick d) i (annotate pick c) = Block.ctorIdx d i c := by
  simp only [Block.ctorIdx,group,List.getElem?_map,Option.map_map,Function.comp_def,
    member,List.map_map]
  rfl

theorem record (b : Bool) (i : Nat) :
    Block.ctorInfo (group pick d) b i (annotate pick c) = Block.ctorInfo d b i c := by
  rw [Block.ctorInfo,signature,name,position,Block.ctorInfo]
  simp only [annotate,length]
  rfl


theorem difference (pick : Assignment) (d : InductDecl) :
    (group pick d).largeElim ≠ d.largeElim →
    ¬ VLevel.succ .zero ≤ d.resultLevel ∧
    ∃ ty c, d.types = [ty] ∧ ty.ctors = [c] ∧ fieldsInRet (annotate pick c) ≠ fieldsInRet c := by
  intro changed
  have bound : ¬ VLevel.succ .zero ≤ d.resultLevel := by
    intro lower
    simp [largeElim,level,lower] at changed
  refine ⟨bound,?_⟩
  rw [largeElim,level,largeElim] at changed
  simp only [decide_eq_false bound,Bool.false_or] at changed
  change (match d.types.map (member pick) with
    | [t] => match t.ctors with
      | [] => true
      | [a] => fieldsInRet a
      | _ => false
    | _ => false) ≠ _ at changed
  cases h : d.types with
  | nil => rw [h] at changed; exact (changed rfl).elim
  | cons ty ts =>
    rw [h] at changed
    cases ts with
    | cons => exact (changed rfl).elim
    | nil =>
      simp only [List.map_cons,List.map_nil,member] at changed
      cases eq : ty.ctors with
      | nil => rw [eq] at changed; exact (changed rfl).elim
      | cons c cs =>
        rw [eq] at changed
        cases cs with
        | nil => exact ⟨ty,c,rfl,eq,changed⟩
        | cons => exact (changed rfl).elim

theorem always_large (lower : VLevel.succ .zero ≤ d.resultLevel) :
    (group pick d).largeElim = d.largeElim :=
  by simp [largeElim,level,lower]


/-- The domain is Prop itself, which lives one universe above zero.
This example compares metadata, with no premise that the forged
annotation could have been derived. -/
def witness : InductDecl :=
  ⟨0, [], [⟨`Witness, .sort .zero, [], .zero,
    [⟨`Witness.mk, [], [⟨.sort .zero,.sort .zero,.succ .zero,.nonrecursive⟩], []⟩], none⟩]⟩

def lowered : Assignment := fun _ => [.zero]

theorem different_elimination :
    Block.typeInfos (group lowered witness) false = Block.typeInfos witness false ∧
    (∀ i c, Block.ctorInfo (group lowered witness) false i (annotate lowered c) =
      Block.ctorInfo witness false i c) ∧
    witness.largeElim = false ∧ (group lowered witness).largeElim = true ∧
    witness.recUvars ≠ (group lowered witness).recUvars := by
  refine ⟨headers ..,fun _ _ => record ..,?_⟩
  decide +kernel

end Mettapedia.Languages.Lean.Spec.FieldUniverses
