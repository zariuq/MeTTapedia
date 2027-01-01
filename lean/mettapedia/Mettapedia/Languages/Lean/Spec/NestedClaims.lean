module

public import Mettapedia.Languages.Lean.Spec.Containers
public import Mettapedia.Languages.Lean.Spec.BlockClaims

/-!
# The judgments used by a restored block

Check the parameter telescope and public type formers before introducing
their names. Check the specialized family applications and constructor
telescopes once those names are available. The containers themselves
must be declared in the base environment. On an ordinary block these
are exactly the two stages of the original formation rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr Block
open Check (Res)

/-- The type formers introduced between the two stages are precisely
the public prefix. The remaining records stand for applications. -/
structure Staged (J : Judgment) (old : InductDecl → Prop) (JT : Judgment) (d : InductDecl)
    (marked : Bool := false) : Prop where
  positive : 0 < d.norig
  copies : ∀ t ∈ d.types.drop d.norig, t.container.isSome
  params : J.TelWF d.uvars [] d.params
  declared : ∀ t ∈ d.types.take d.norig, TypeWF J old d t
  applied : ∀ t ∈ d.types.drop d.norig, TypeWF JT old d t
  constructors : ∀ dc ∈ d.ctors, CtorWF JT d dc.1 dc.2 marked

section

variable {J JT : Judgment} {old : InductDecl → Prop} {d : InductDecl}

theorem ordinary_iff {marked : Bool} (flat : d.norig = d.ntypes) :
    Staged J old JT d marked ↔ WF J old JT d marked := by
  constructor
  · intro h
    have declared := h.declared
    rw [flat,InductDecl.ntypes,List.take_length] at declared
    exact ⟨h.positive,h.copies,h.params,declared,h.constructors⟩
  · rintro ⟨pos,copies,params,types,ctors⟩
    refine ⟨pos,copies,params,fun t ht => types t (List.mem_of_mem_take ht),?_,ctors⟩
    rw [flat,InductDecl.ntypes,List.drop_length]
    exact fun _ h => nomatch h

theorem Staged.together {marked : Bool} (ok : Staged J old JT d marked)
    (raise : ∀ U Γ e f A, J U Γ e f A → JT U Γ e f A) :
    WF JT old JT d marked := by
  refine ⟨ok.positive,ok.copies,ok.params.mono raise,?_,ok.constructors⟩
  intro t ht
  rw [← List.take_append_drop d.norig d.types] at ht
  rcases List.mem_append.mp ht with publicType | copy
  · exact (ok.declared t publicType).mono raise (fun _ x => x)
  · exact ok.applied t copy

end

variable (present : InductDecl → Bool) (prior : List InductDecl) (so : SortOracle)

def applicationClaims (d : InductDecl) (t : InductiveType) : Res (List Claim) :=
  match t.container with
  | none => .no
  | some C =>
    if t.level.WF d.uvars ∧ t.level ≈ d.resultLevel ∧ (∀ l ∈ C.levels, l.WF d.uvars) ∧
        containerInB present prior C (t.ctors.map Constructor.name) = true then
      let head := appN (.const C.name C.levels) C.args
      (telClaims so d.uvars d.params.reverse t.indices).map fun rest =>
        (d.uvars,d.params.reverse,head,head,forallTel t.indices (.sort t.level)) :: rest
    else .no

/-- A copied constructor is an existing constructor specialized at its
container arguments. Its source declaration is never reinstalled. -/
def constructorClaims (fo : FieldOracle) (d : InductDecl) (i : Nat) (c : Constructor)
    (marked : Bool := false) : Res (List Claim) :=
  match d.containerOf i with
  | none => ctorClaims fo d i c marked
  | some _ =>
    if ResultIndices marked d i c then
      let fields := c.fields.map Field.type
      let head := d.ctorApp i c 0 []
      let result := forallTel fields (d.typeApp i c.fields.length c.ret)
      (Res.zipWith (· ++ ·) (fieldsClaims fo d d.params.reverse c.fields marked)
        (argsClaims d.uvars (fields.reverse ++ d.params.reverse) c.ret
          (liftTel c.fields.length 0 (d.indicesOf i)))).map fun rest =>
            (d.uvars,d.params.reverse,head,head,result) :: rest
    else .no

def stagedClaims (base : SortOracle) (later : FieldOracle) (d : InductDecl)
    (marked : Bool := false) : Res (List Claim × List Claim) :=
  if 0 < d.norig ∧ (d.types.drop d.norig).all (·.container.isSome) = true then
    Res.zipWith Prod.mk
      (Res.zipWith (· ++ ·) (telClaims base d.uvars [] d.params)
        (allClaims (typeClaims base d) (d.types.take d.norig)))
      (Res.zipWith (· ++ ·)
        (allClaims (applicationClaims present prior later.levels d) (d.types.drop d.norig))
        (allClaims (fun dc : Nat × Constructor => constructorClaims later d dc.1 dc.2 marked) d.ctors))
  else .no

variable {present prior so} {J JT : Judgment} {old : InductDecl → Prop} {d : InductDecl}

theorem applicationClaims_sound {t : InductiveType} {cs : List Claim}
    (known : ∀ c, present c = true → old c)
    (issued : applicationClaims present prior so d t = .ok cs) (holds : JT.AllAt cs) :
    TypeWF JT old d t := by
  unfold applicationClaims at issued
  split at issued
  · cases issued
  · rename_i C hg
    split at issued
    · rename_i good
      obtain ⟨_,rest,rfl⟩ := Res.map_eq_ok issued
      rw [Judgment.AllAt.cons] at holds
      refine ⟨good.1,good.2.1,telClaims_sound rest holds.2,?_⟩
      rw [hg]
      exact ⟨good.2.2.1,holds.1,containerIn_of_B known good.2.2.2⟩
    · cases issued

theorem constructorClaims_sound {marked : Bool} {fo : FieldOracle} {i : Nat} {c : Constructor} {cs : List Claim}
    (issued : constructorClaims fo d i c marked = .ok cs) (holds : JT.AllAt cs) :
    CtorWF JT d i c marked := by
  unfold constructorClaims at issued
  split at issued
  · exact ctorClaims_sound issued holds
  · rename_i C hg
    split at issued
    · rename_i disjoint
      obtain ⟨_,combined,rfl⟩ := Res.map_eq_ok issued
      obtain ⟨_,_,fields,args,rfl⟩ := Res.zipWith_eq_ok combined
      rw [Judgment.AllAt.cons,Judgment.AllAt.append] at holds
      refine ⟨fieldsClaims_sound fields holds.2.1,argsClaims_sound args holds.2.2,disjoint,?_⟩
      rw [hg]
      exact holds.1
    · cases issued

theorem stagedClaims_sound {marked : Bool} {base : SortOracle} {later : FieldOracle} {cs ts : List Claim}
    (known : ∀ c, present c = true → old c)
    (issued : stagedClaims present prior base later d marked = .ok (cs,ts))
    (first : J.AllAt cs) (second : JT.AllAt ts) : Staged J old JT d marked := by
  unfold stagedClaims at issued
  split at issued
  · rename_i shape
    obtain ⟨_,_,hs,hc,eq⟩ := Res.zipWith_eq_ok issued
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨_,_,hp,ht,rfl⟩ := Res.zipWith_eq_ok hs
    obtain ⟨_,_,ha,hk,rfl⟩ := Res.zipWith_eq_ok hc
    rw [Judgment.AllAt.append] at first second
    refine ⟨shape.1,List.all_eq_true.mp shape.2,telClaims_sound hp first.1,?_,?_,?_⟩
    · intro t m
      obtain ⟨_,h,checked⟩ := allClaims_sound ht first.2 t m
      exact typeClaims_sound h checked
    · intro t m
      obtain ⟨_,h,checked⟩ := allClaims_sound ha second.1 t m
      exact applicationClaims_sound known h checked
    · intro ctor m
      obtain ⟨_,h,checked⟩ := allClaims_sound hk second.2 ctor m
      exact constructorClaims_sound h checked
  · cases issued

#print axioms ordinary_iff
#print axioms Staged.together
#print axioms stagedClaims_sound

end Mettapedia.Languages.Lean.Spec.Nested
