module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramScripts
public import Mettapedia.CategoryTheory.IndRelationCorrespondence

/-!
# Substitution of blocks in a submitted event word

The same interpretation is used at every event of the source script.
One event consumes a whole receiving block. The check on lists is
independent of traversing an intrinsically typed path. Its endpoints
are read from the submitted events. No search from endpoints can
supply an omitted branch of the interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Selected)
open CallConversion (RequestAt)
open ScopedPremiseCorrespondence (answer Response)

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open Derived (History Block Firing Controller)

variable {A B : Stage} {f : Derived.State A → Derived.State B}

/-- Each position binds the next control state and one whole block.
This state can record the input index, an allocation history or a
command from a checked program of interpretations. -/
def substitutes (u : Controller A B f) :
    u.Memory → List Event → u.Memory → List Event → Prop
  | s,[],t,ys => s = t ∧ [] = ys
  | s,e :: es,t,ys =>
      ∃ (h : Event.program A e) (m : u.Memory)
        (b : Block B (f e.start) (f e.finish)) (ts : List Event),
        u.read s ⟨e,h⟩ ⟨rfl⟩ = some (m,b) ∧ substitutes u m es t ts ∧ word b.val ++ ts = ys

theorem word_append {x y z : Derived.State A} (p : Derived.Trace A x y)
    (q : Derived.Trace A y z) :
    word (p.append _ q) = word p ++ word q := by
  rw [word,EventPath.sites_append,List.map_append]
  rfl

theorem substitute_iff (u : Controller A B f) {x y : Derived.State A}
    (p : Derived.Trace A x y) (s t : u.Memory) (ys : List Event) :
    substitutes u s (word p) t ys ↔
      ∃ q, u.walk s p = some (t,q) ∧ word q = ys := by
  induction p generalizing s t ys with
  | nil =>
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,rfl,rfl⟩
    · rintro ⟨q,h,rfl⟩
      cases h
      exact ⟨rfl,rfl⟩
  | @cons a b c e h p ih =>
    obtain ⟨left,right⟩ := Prod.mk.inj h.down
    subst a b
    change substitutes u s (e.val :: word p) t ys ↔ _
    erw [substitutes,Controller.walk.eq_2]
    constructor
    · rintro ⟨_,m,d,tail,one,more,rfl⟩
      obtain ⟨q,last,rfl⟩ := (ih m t tail).mp more
      refine ⟨d.val.append _ q,Option.bind_eq_some_iff.mpr ⟨(m,d),?_,?_⟩,word_append _ _⟩
      · cases h; exact one
      · exact Option.map_eq_some_iff.mpr ⟨(t,q),last,rfl⟩
    · rintro ⟨q,run,rfl⟩
      obtain ⟨⟨m,d⟩,one,rest⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨k,last⟩,edge,eq⟩ := Option.map_eq_some_iff.mp rest
      cases eq
      refine ⟨e.property,m,d,word last,?_,(ih _ _ _).mpr ⟨last,edge,rfl⟩,(word_append _ _).symm⟩
      cases h; exact one

theorem substitution (u : Controller A B f) (p : History A) (q : History B) :
    q.start = f p.start ∧ q.finish = f p.finish ∧
      (∃ t, substitutes u u.initial (word p.block.val) t (word q.block.val)) ↔ u.image p = some q := by
  rcases p with ⟨x,y,b⟩
  rcases q with ⟨r,s,d⟩
  change r = f x ∧ s = f y ∧ (∃ t, substitutes u u.initial (word b.val) t (word d.val)) ↔
    (u.carry u.initial b).map (fun c => History.mk (f x) (f y) c.2) = some ⟨r,s,d⟩
  constructor
  · rintro ⟨rfl,rfl,t,yes⟩
    obtain ⟨q,h,same⟩ := (substitute_iff u b.val _ _ _).mp yes
    have eq := injective _ _ same
    subst q
    exact Option.map_eq_some_iff.mpr ⟨(t,d),(u.carry_iff ..).mpr h,rfl⟩
  · intro yes
    obtain ⟨⟨t,c⟩,h,eq⟩ := Option.map_eq_some_iff.mp yes
    cases eq
    exact ⟨rfl,rfl,t,(substitute_iff u b.val _ _ _).mpr ⟨_,(u.carry_iff ..).mp h,rfl⟩⟩

variable {L M N : Derived.Language}

/-- The arrow remembers a relation, and can have several presentations
by admissible open actions. -/
def Allowed (g : L ⟶ M) (u : Controller L.stage M.stage g.term) :=
  ∀ p q, u.image p = some q → g.carries p q

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

def translates (g : L ⟶ M) (p : Script X a prior L) (q : Script X a prior M) :=
  q.start = g.term p.start ∧ q.finish = g.term p.finish ∧
    ∃ u : Controller L.stage M.stage g.term, Allowed g u ∧
      ∃ t, substitutes u u.initial p.commands t q.commands

theorem transport (g : L ⟶ M) (p : History L.stage) (q : History M.stage) :
    translates X a prior g (encode X a prior L p) (encode X a prior M q) ↔ g.carries p q := by
  constructor
  · rintro ⟨l,r,u,follows,trace⟩
    exact follows p q ((substitution u p q).mp ⟨l,r,trace⟩)
  · intro hit
    obtain ⟨actions,spec⟩ := g.realized
    obtain ⟨u,chosen,h⟩ := (spec p q).mp hit
    obtain ⟨l,r,trace⟩ := (substitution u p q).mpr h
    exact ⟨l,r,u,fun x y yes => (spec x y).mpr ⟨u,chosen,yes⟩,trace⟩

theorem identity (p q : Script X a prior L) :
    translates X a prior (𝟙 L) p q ↔ p = q := by
  obtain ⟨x,rfl⟩ := commands_surjective X a prior L p
  obtain ⟨y,rfl⟩ := commands_surjective X a prior L q
  rw [transport]
  exact ⟨fun h => congrArg (encode X a prior L) (Derived.Growth.strict.normal _ _ _ h),
    fun h => (commands_injective X a prior L h) ▸ Derived.image_id x⟩

theorem composition (g : L ⟶ M) (h : M ⟶ N) (p : Script X a prior L) (r : Script X a prior N) :
    translates X a prior (g ≫ h) p r ↔
      ∃ q, translates X a prior g p q ∧ translates X a prior h q r := by
  obtain ⟨x,rfl⟩ := commands_surjective X a prior L p
  obtain ⟨z,rfl⟩ := commands_surjective X a prior N r
  rw [transport]
  constructor
  · rintro ⟨y,l,m⟩
    exact ⟨_,(transport X a prior g _ _).mpr l,(transport X a prior h _ _).mpr m⟩
  · rintro ⟨q,l,m⟩
    obtain ⟨y,rfl⟩ := commands_surjective X a prior M q
    exact ⟨y,(transport ..).mp l,(transport ..).mp m⟩

def executions : LaxRelFunctor.{0} Derived.Language where
  obj := Script X a prior
  rel := translates X a prior
  rel_id _ x := (identity X a prior x x).mpr rfl
  rel_comp g h _ _ _ left right := (composition X a prior g h _ _).mpr ⟨_,left,right⟩

noncomputable def correspondence :
    LaxRelFunctor.Correspondence Derived.histories (executions X a prior) where
  encode := scripts X a prior
  matches_iff := transport X a prior

theorem strict : (executions X a prior).Strict :=
  (correspondence X a prior).strict Derived.Growth.strict

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
