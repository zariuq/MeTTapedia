module

public import Mettapedia.Languages.Lean.Spec.NestedEquations

/-!
# Public projection of a temporary mutual declaration

Remove the temporary type and constructor records. Keep every recursor,
rename the auxiliary recursors, and restore each constructor name in its
computation rules. The two ways of computing these public records agree
in their entirety. This includes the original source names, the counts
of indices, motives and minors, and the complete right sides.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr InductDecl Block

variable (p : Expansion)

def publicNames : List Name := (p.auxiliary.types.take p.originals).map InductiveType.name

def publicName (n : Name) : Name := ((p.image n).map Expansion.Image.name).getD n

def copied (n : Name) : Bool := ((p.image n).bind Expansion.Image.container).isSome

def projectRule (r : RecRule) : RecRule :=
  ⟨publicName p r.ctor,r.nfields,restoreLambda p r.rhs⟩

/-- Only records in the temporary block are projected. Records already
in the base environment are reused unchanged. -/
def projectInfo : ConstInfo → Option ConstInfo
  | .inductInfo n u T np ni _ _ cs recFlag reflex flag =>
    if copied p n then none else
      some (.inductInfo n u T np ni p.copies.length (publicNames p) cs recFlag reflex flag)
  | .ctorInfo n u T family i np nf flag =>
    if copied p n then none else some (.ctorInfo n u (restoreForall p T) family i np nf flag)
  | .recInfo n u T _ np ni nt nm rs k flag =>
    some (.recInfo (publicName p n) u (restoreForall p T) (publicNames p) np ni nt nm
      (rs.map (projectRule p)) k flag)
  | _ => none

theorem public_names : (restore p).typeNames = publicNames p := by
  rw [InductDecl.typeNames,originals,publicNames,List.map_take,List.map_take]
  congr 1
  apply List.ext_getElem?
  intro i
  simp [type_at,restoreType,Function.comp_def]

theorem original_names {j : Nat} (first : j < p.originals) (t : InductiveType) :
    (restoreType p j t).ctors.map Constructor.name = t.ctors.map Constructor.name := by
  simp [restoreType,restoreCtor,Expansion.constructorName,Expansion.copyAt,first,Function.comp_def]

theorem original_idx {j : Nat} (first : j < p.originals) (c : Constructor) :
    Block.ctorIdx (restore p) j (restoreCtor p j c) = Block.ctorIdx p.auxiliary j c := by
  rw [Block.ctorIdx,Block.ctorIdx,type_at]
  cases p.auxiliary.types[j]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some,original_names p first]
    simp [restoreCtor,Expansion.constructorName,Expansion.copyAt,first]

def recursiveB (d : InductDecl) : Bool :=
  d.ctors.any fun dc => !(recFields dc.2.fields).isEmpty

theorem recursive_iff (d : InductDecl) :
    recursiveB d ↔ ∃ dc ∈ d.ctors, recFields dc.2.fields ≠ [] := by
  simp [recursiveB]

theorem recursive_restore : recursiveB (restore p) = recursiveB p.auxiliary := by
  rw [recursiveB,ctors,List.any_map,recursiveB]
  simp [Function.comp_def,recursive_fields]

/-- Retain the observation at every constructor binder. An aggregate
flag can hide a lost occurrence in another constructor. -/
def domainView (names : List Name) (e : Expr) : Bool × Bool :=
  ((match e with | .forallE .. => true | _ => false), e.mentions names)

def domainViews (d : InductDecl) : List (List (Bool × Bool)) :=
  d.ctors.map fun dc =>
    (dc.2.params ++ dc.2.fields.map Field.dom).map (domainView d.typeNames)

theorem domainViews_recursive (d : InductDecl) :
    (domainViews d).any (·.any Prod.snd) = d.isRec := by
  simp only [domainViews, List.any_map, List.any_append, Function.comp_def, domainView,
    InductDecl.isRec]

theorem domainViews_reflexive (d : InductDecl) :
    (domainViews d).any (·.any (fun b => b.1 && b.2)) = isReflexiveB d := by
  have inspect (e : Expr) :
      ((domainView d.typeNames e).1 && (domainView d.typeNames e).2) =
        writtenFunction d.typeNames e := by
    cases e <;> rfl
  simp only [domainViews, List.any_map, List.any_append, Function.comp_def, inspect,
    isReflexiveB, writtenReflexive]

theorem reflexive_restore (preserved : domainViews (restore p) = domainViews p.auxiliary) :
    isReflexiveB (restore p) = isReflexiveB p.auxiliary := by
  rw [← domainViews_reflexive, preserved, domainViews_reflexive]

theorem no_eta {d : InductDecl} (recursive : recursiveB d) : d.etaRules = [] := by
  obtain ⟨dc,mem,nonempty⟩ := (recursive_iff d).mp recursive
  have absent (i : Nat) : d.structCtor i = none := by
    rw [structCtor]
    split
    · rename_i h
      exact False.elim (nonempty (List.isEmpty_iff.mp (List.all_eq_true.mp h.2 dc mem)))
    · rfl
  simp [etaRules,absent]

private theorem prefix_map {α β : Type} (xs : List α) (cut : Nat) (f : α → Option β)
    (g : Nat → α → β)
    (row : ∀ i x, xs[i]? = some x → f x = if i < cut then some (g i x) else none) :
    xs.filterMap f = (xs.mapIdx g).take cut := by
  induction xs generalizing cut g with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (cut-1) (fun i x => g (i+1) x) (by
      intro i x atI
      rw [row (i+1) x (by simpa using atI)]
      simp [show i+1 < cut ↔ i < cut-1 by omega])
    cases cut <;> simp [row 0 a rfl,tail]

private theorem keep_map {α β : Type} (xs : List α) (test : α → Bool) (f : α → Option β)
    (g : α → β) (row : ∀ x ∈ xs, f x = if test x then some (g x) else none) :
    xs.filterMap f = (xs.filter test).map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    specialize ih fun x hx => row x (List.mem_cons_of_mem _ hx)
    cases h : test a <;> simp [row a List.mem_cons_self,h,ih]

namespace Layout

variable {p} (h : Layout p)
include h

theorem copied_type {j : Nat} {t : InductiveType} (slot : p.auxiliary.types[j]? = some t) :
    copied p t.name = (p.containerAt j).isSome := by
  have inside := (List.getElem?_eq_some_iff.mp slot).1
  have img := h.type_head (j := j) inside
  simp only [InductDecl.typeName,slot,Option.map_some,Option.getD_some] at img
  rw [copied,img]
  unfold Expansion.typeImage
  cases p.containerAt j <;> rfl

theorem copied_ctor {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors) :
    copied p c.name = (p.containerAt j).isSome := by rw [copied,h.ctor_head mem]; rfl

theorem classified {j : Nat} (inside : j < p.auxiliary.ntypes) :
    (p.containerAt j).isSome = decide (¬ j < p.originals) := by
  have enough := h.positive
  by_cases first : j < p.originals
  · simp [Expansion.containerAt,Expansion.copyAt,first]
  · have within : j - p.originals < p.copies.length := by
      unfold Expansion.originals at *
      omega
    simp [Expansion.containerAt,Expansion.copyAt,first,List.getElem?_eq_getElem within]

theorem kTarget : Block.kTarget (restore p) = Block.kTarget p.auxiliary := by
  have many : 1 < p.auxiliary.types.length := Nat.lt_of_le_of_lt h.nested h.positive
  rw [Block.kTarget,Block.kTarget,resultLevel]
  unfold restore
  cases eq : p.auxiliary.types with
  | nil => rfl
  | cons t ts =>
    cases ts with
    | nil => simp [eq] at many
    | cons => simp only [List.mapIdx_cons]

theorem typeInfos (preserved : domainViews (restore p) = domainViews p.auxiliary) (flag : Bool) :
    (Block.typeInfos p.auxiliary flag).filterMap (projectInfo p) =
      Block.typeInfos (restore p) flag := by
  have count : (restore p).ntypes - (restore p).norig = p.copies.length := by
    rw [ntypes,originals,Expansion.originals]
    have := h.positive
    omega
  have recEq : isRecB (restore p) = isRecB p.auxiliary := by
    change (_ || recursiveB (restore p)) = (_ || recursiveB p.auxiliary)
    rw [recursive_restore, ← domainViews_recursive, preserved, domainViews_recursive]
  rw [Block.typeInfos,Block.typeInfos,h.ordinary,InductDecl.ntypes,List.take_length,
    List.filterMap_map,originals,List.map_take]
  have types : (restore p).types.map (Block.typeInfo (restore p) flag) =
      p.auxiliary.types.mapIdx (fun j t => Block.typeInfo (restore p) flag (restoreType p j t)) := by
    apply List.ext_getElem?
    intro i
    simp [type_at,Function.comp_def]
  rw [types]
  apply prefix_map
  intro i t slot
  have inside := (List.getElem?_eq_some_iff.mp slot).1
  simp only [Function.comp_apply,Block.typeInfo,projectInfo,h.copied_type slot,h.classified inside,
    count,public_names,recEq,reflexive_restore _ preserved,nparams,uvars,decide_eq_true_eq]
  by_cases first : i < p.originals
  · rw [original_names p first]
    simp [restoreType,first]
  · simp [first]

variable {J JT : Judgment} {old} (checked : WF J old JT p.auxiliary)
include checked

theorem ctorInfos (flag : Bool) :
    ((p.auxiliary.ctors.filter (·.1 < p.auxiliary.norig)).map
      (fun x => Block.ctorInfo p.auxiliary flag x.1 x.2)).filterMap (projectInfo p) =
    ((restore p).ctors.filter (·.1 < (restore p).norig)).map
      (fun x => Block.ctorInfo (restore p) flag x.1 x.2) := by
  have every : p.auxiliary.ctors.filter (·.1 < p.auxiliary.norig) = p.auxiliary.ctors := by
    apply List.filter_eq_self.mpr
    rintro ⟨j,c⟩ used
    exact decide_eq_true (h.ordinary.symm ▸ lt_ntypes_of_mem_ctors used)
  rw [every,List.filterMap_map,ctors,originals,List.filter_map,List.map_map]
  apply keep_map
  rintro ⟨j,c⟩ mem
  simp only [Function.comp_apply,Block.ctorInfo,projectInfo,h.copied_ctor mem,
    h.classified (lt_ntypes_of_mem_ctors mem),decide_eq_true_eq,field_count,typeName,nparams,uvars]
  by_cases first : j < p.originals
  · rw [h.ctorType checked mem first,original_idx p first]
    simp [restoreCtor,Expansion.constructorName,Expansion.copyAt,first]
  · simp [first]

theorem recRules (j : Nat) :
    (Block.recRules p.auxiliary j).map (projectRule p) = Block.recRules (restore p) j := by
  rw [Block.recRules,Block.recRules,ctors,List.zipIdx_map,List.filter_map,List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨d,c⟩,m⟩ member
  obtain ⟨used,same⟩ := List.mem_filter.mp member
  have mem : (d,c) ∈ p.auxiliary.ctors :=
    List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp used)
  obtain rfl : d = j := of_decide_eq_true same
  have rhs := congrArg Equation.rhs (h.iota checked mem m)
  simp only [restoreEquation] at rhs
  simp only [Function.comp_apply,projectRule,publicName,h.ctor_head mem,
    Expansion.constructorImage,Option.map_some,Option.getD_some,rhs,Prod.map,id_eq,field_count]
  rfl

theorem recInfo (flag : Bool) {j : Nat} (inside : j < p.auxiliary.ntypes) :
    projectInfo p (Block.recInfo p.auxiliary flag j) =
      some (Block.recInfo (restore p) flag j) := by
  simp only [Block.recInfo,projectInfo,publicName,h.rec_head inside,Option.map_some,Option.getD_some,
    h.recUvars,h.recType inside,public_names,nparams,indices,length_restoreTel,ntypes,nminors,
    h.recRules checked,h.kTarget,recursor]

theorem blockInfos (preserved : domainViews (restore p) = domainViews p.auxiliary) (flag : Bool) :
    (Block.blockInfos p.auxiliary flag).filterMap (projectInfo p) =
      Block.blockInfos (restore p) flag := by
  rw [Block.blockInfos_eq_typeInfos_append,Block.blockInfos_eq_typeInfos_append,
    List.filterMap_append,List.filterMap_append,h.typeInfos preserved,h.ctorInfos checked,ntypes,
    List.filterMap_map]
  have recs := keep_map (List.range p.auxiliary.ntypes) (fun _ => true)
    (projectInfo p ∘ Block.recInfo p.auxiliary flag) (Block.recInfo (restore p) flag)
    (fun j hj => h.recInfo checked flag (List.mem_range.mp hj))
  rw [recs,List.filter_eq_self.mpr (fun _ _ => rfl)]

theorem blockEqns (recursive : recursiveB p.auxiliary) (flag : Bool) :
    (Block.blockEqns p.auxiliary flag).map (restoreEquation p) =
      Block.blockEqns (restore p) flag := by
  have rec' : recursiveB (restore p) := by rwa [recursive_restore]
  rw [Block.blockEqns,Block.blockEqns,no_eta recursive,no_eta rec',List.append_nil,
    List.append_nil,← h.iotaRules checked,List.map_map,List.map_map]
  rfl

end Layout

#print axioms Layout.recInfo
#print axioms Layout.blockInfos
#print axioms Layout.blockEqns

end Mettapedia.Languages.Lean.Spec.Nested
