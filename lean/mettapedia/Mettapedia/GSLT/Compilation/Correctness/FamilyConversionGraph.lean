module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversionSteps

/-!
# Typed contextual events with changes of representative

An event retains the central firing and both exterior typed states.
Equations act on the two exterior boundaries, leaving the obligations
inside the firing as written. Positions are those of the selected
representative. Restricting to the empty address gives exactly the
records of the resolved step search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open IndexedOperational (OperationalTheory OperationalTranslation EventSpan)
open ContextualReduction (Judgment)
open ResolvedCollections (Visit)

variable {A B C : Stage}

def scope (a b : Point A) :=
  a.val.free = b.val.free ∧ a.val.ambient = b.val.ambient

def ask (a b : Point A) : Judgment :=
  ⟨a.val.free,a.val.ambient,a.val.sort,b.val.sort⟩

def same (a b : Point A) :=
  scope a b ∧ a.val.sort = b.val.sort ∧ (EqAt A).r a.val.term b.val.term

theorem same_refl (a : Point A) : same a a :=
  ⟨⟨rfl,rfl⟩,rfl,(EqAt A).iseqv.refl _⟩

theorem same_symm {a b : Point A} (h : same a b) : same b a :=
  ⟨⟨h.1.1.symm,h.1.2.symm⟩,h.2.1.symm,(EqAt A).iseqv.symm h.2.2⟩

theorem same_trans {a b c : Point A} (h : same a b) (k : same b c) : same a c :=
  ⟨⟨h.1.1.trans k.1.1,h.1.2.trans k.1.2⟩,h.2.1.trans k.2.1,(EqAt A).iseqv.trans h.2.2 k.2.2⟩

theorem carry_same {f : A ⟶ B} (ok : supported f) {a b : Point A} (h : same a b) :
    same (point f a) (point f b) :=
  ⟨⟨congrArg (fun x => x.map f.syntaxMap.symbols) h.1.1,
    congrArg (FormationImages.types f.syntaxMap.symbols) h.1.2⟩,
    congrArg (LanguageDef.mapTypeExpr f.syntaxMap.symbols) h.2.1,(supported_iff f).mp ok h.2.2⟩

abbrev Policy := Address → Prop

def root : Policy := fun p => p = []

variable (keep : Policy) (side : Side)

def theory (A : Stage) : GSLT where
  Term := Point A
  equations := ⟨same,⟨same_refl,fun h => same_symm h,fun h k => same_trans h k⟩⟩
  rewrites a b := ∃ e : (events side).obj A,
    keep e.val.place ∧ same a (ends side e).1 ∧ same (ends side e).2 b
  rewrites_resp_left := by
    rintro a b c h ⟨e,permitted,pre,post⟩
    exact ⟨c,⟨e,permitted,same_trans (same_symm h) pre,post⟩,same_refl _⟩
  rewrites_resp_right := by
    rintro a b c ⟨e,permitted,pre,post⟩ h
    exact ⟨e,permitted,pre,same_trans post h⟩

def system : Language ⥤ OperationalTheory where
  obj X := ⟨theory keep side X.obj⟩
  map f :=
    { mapTerm := point f.hom
      mapEquiv := fun h => carry_same f.property h
      mapStep := by
        rintro a b ⟨e,ok,pre,post⟩
        exact ⟨(events side).map f.hom e,ok,carry_same f.property pre,carry_same f.property post⟩ }
  map_id _ := OperationalTranslation.ext (funext point_id)
  map_comp f g := OperationalTranslation.ext (funext (point_comp f.hom g.hom))

structure Occurrence (A : Stage) where
  start : Point A
  central : (events side).obj A
  finish : Point A
  permitted : keep central.val.place
  before : same start (ends side central).1
  after : same (ends side central).2 finish

variable {keep side}

@[ext] theorem Occurrence.ext {e p : Occurrence keep side A}
    (initial : e.start = p.start) (fired : e.central = p.central) (last : e.finish = p.finish) : e = p := by
  cases e
  cases p
  cases initial
  cases fired
  cases last
  rfl

def Occurrence.act {f : A ⟶ B} (ok : supported f) (e : Occurrence keep side A) :
    Occurrence keep side B :=
  ⟨point f e.start,(events side).map f e.central,point f e.finish,
    e.permitted,carry_same ok e.before,carry_same ok e.after⟩

variable (keep side)

def occurrences : Language ⥤ Type where
  obj X := Occurrence keep side X.obj
  map f := TypeCat.ofHom (Occurrence.act f.property)
  map_id _ := ConcreteCategory.hom_ext _ _ fun e =>
    Occurrence.ext (point_id e.start) (Subtype.ext e.central.val.act_id) (point_id e.finish)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun e =>
    Occurrence.ext (point_comp f.hom g.hom e.start) (Subtype.ext (e.central.val.act_comp f.hom g.hom))
      (point_comp f.hom g.hom e.finish)

def evidence : EventSpan (system keep side) where
  events := occurrences keep side
  endpoints _ e := (e.start,e.finish)
  natural _ _ := rfl
  covers _ a b := by
    constructor
    · rintro ⟨e,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨_,e.permitted,e.before,e.after⟩
    · rintro ⟨e,ok,pre,post⟩
      exact ⟨⟨a,e,b,ok,pre,post⟩,rfl⟩

/-- Forgetting the boundary conversions commutes with the old action
on the entire nested firing, including its formation choices. -/
def central : occurrences keep side ⟶ wideSubcategoryInclusion supported ⋙ events side where
  app _ := TypeCat.ofHom Occurrence.central
  naturality _ _ _ := rfl

def systems : system keep .source ≅ system keep .program :=
  NatIso.ofComponents (fun A =>
    { hom :=
        { mapTerm := id
          mapEquiv := id
          mapStep := fun ⟨p,h⟩ => ⟨comparison.hom.app A.obj p,h⟩ }
      inv :=
        { mapTerm := id
          mapEquiv := id
          mapStep := fun ⟨p,h⟩ => ⟨comparison.inv.app A.obj p,h⟩ }
      hom_inv_id := OperationalTranslation.ext rfl
      inv_hom_id := OperationalTranslation.ext rfl }) (fun _ => OperationalTranslation.ext rfl)

def firings : occurrences keep .source ≅ occurrences keep .program :=
  NatIso.ofComponents (fun A =>
    { hom := TypeCat.ofHom fun e => ⟨e.start,comparison.hom.app A.obj e.central,e.finish,
        e.permitted,e.before,e.after⟩
      inv := TypeCat.ofHom fun e => ⟨e.start,comparison.inv.app A.obj e.central,e.finish,
        e.permitted,e.before,e.after⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

noncomputable def compileInd : IndDiagram.lift (system keep .source) ≅
    IndDiagram.lift (system keep .program) := IndDiagram.liftFunctor.mapIso (systems keep)

noncomputable def realized (X : IndDiagram Language) :
    ProofRelevant.ExactTranslation ((evidence keep .source).realized X) ((evidence keep .program).realized X) :=
  (evidence keep .source).comparison (evidence keep .program) (systems keep) (firings keep)
    (fun _ _ => rfl) X

theorem root_iff (x y : Point A) :
    (theory root .program A).Step x y ↔ scope x y ∧
      ∃ z : Record A, z.target = y.val.term ∧ Observed A (ask x y) x.val.term z := by
  constructor
  · rintro ⟨⟨⟨j,s,place,d,t⟩,valid⟩,atRoot_,pre,post⟩
    change place = [] at atRoot_
    subst place
    have vars : x.val.free = j.free := pre.1.1
    have ctx : x.val.ambient = j.ambient := pre.1.2
    have left : x.val.sort = j.input := pre.2.1
    have right : j.output = y.val.sort := post.2.1
    have both : scope x y := ⟨vars.trans post.1.1,ctx.trans post.1.2⟩
    have fixed : ask x y = j := by
      unfold ask
      rw [vars,ctx,left,← right]
    rw [fixed]
    have start : HasType A.family.signature j.free j.ambient x.val.term j.input := by
      rw [← vars,← ctx,← left]
      exact x.property
    have finish : HasType A.family.signature j.free j.ambient y.val.term j.output := by
      have vars' : j.free = y.val.free := post.1.1
      have ctx' : j.ambient = y.val.ambient := post.1.2
      rw [vars',ctx',right]
      exact y.property
    have atHole := valid.2.2
    change Control.SortedSelection _ _ j s [] t d at atHole
    cases atHole with
    | root h =>
      obtain ⟨tr,order⟩ := (A.family.issued_iff ..).mp h.2
      exact ⟨both,⟨s,_,t,_,y.val.term⟩,rfl,start,finish,pre.2.2,post.2.2,
        tr,congrArg (List.map Visit.offer) order⟩
  · rintro ⟨sc,z,last,_,_,pre,post,tr,offers⟩
    have yes := (A.family.issued_iff ..).mpr ⟨tr,rfl⟩
    refine ⟨atRoot (A := A) (ask x y) z.before z.proof z.after _ yes,rfl,
      ⟨⟨rfl,rfl⟩,rfl,pre⟩,⟨sc,rfl,?_⟩⟩
    rw [last] at post
    exact post

#print axioms compileInd
#print axioms realized
#print axioms root_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion
