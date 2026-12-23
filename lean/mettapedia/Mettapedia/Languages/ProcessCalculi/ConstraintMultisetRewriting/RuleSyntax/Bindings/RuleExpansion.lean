module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RuleRequests

/-!
# A request program for every rule occurrence

The extension of the input frame is an argument, independently of the size
of the type of frames. The program reads the board, opens the selected rule, chooses addresses,
checks the guards in declaration order and binds the collection answers.
It returns the actual firing witness as well as its proposed edit.
Consistency is the final publication condition.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule

open Interface (Frames)
open Bulk (Board visible)
open Adaptive (Returns ask thenDo done returns_ask returns_then returns_done)
open LocalProgram (consistent)
open MeTTaCalculus.OccurrenceCommits

universe uObj uExt uSite
variable {Obj : Type uObj} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {a : Obj} {E : Extensions.{uObj,0,uExt} Hom} {P : Program.{uObj,0,uSite} Tm}
  [DecidableEq O] [One Q]

/-- A witness is built from the responses rather than supplied as a
primitive answer. -/
def witness (P : Program.{uObj,0,uSite} Tm) (i : P.Site) (m : Opening E a (P.rule i).locals)
    (sel : Selection O) (seen : List (Finset O)) : Firing O E P a :=
  ⟨P.rule i,⟨i,rfl⟩,m.1,m.2,sel,seen⟩

variable (X : Frames Tm Hom) (order : Bulk.Listing O)

def prepare (P : Program.{uObj,0,uSite} Tm) (i : P.Site) (ext : E.Ext a) :
    Code Tm E O Q a (Firing O E P a × Change Tm Hom O Q a) :=
  thenDo (Bulk.whole order) fun board =>
    let r := P.rule i
    ask (.call (.openAt ext r.locals)) (board,r.terms) fun σ =>
    thenDo (locations r board.present) fun sel =>
      let body := r.body.map (X.act σ)
      let conditions := problem X board (E.weaken ext) body sel
      thenDo (checkAll conditions body.checks) fun _ =>
      thenDo (gatherAll conditions (r.collect.map (X.act σ))) fun seen =>
      done (witness P i ⟨ext,σ⟩ sel seen,issue X board (E.weaken ext) body sel)

variable (s : Snapshot Tm O Q)
  (f : Firing O E P s.frame) (p : Change Tm Hom O Q s.frame)

/-- All rule premises except solvability, which the publication policy
will check on the resulting annotated facts. -/
def Ready : Prop :=
  f.Shapes X (underlying s) ∧ enabled s f ∧
  X.Entails (f.information X (underlying s)) (fun _ σ => f.Holds X (underlying s) σ)

omit [One Q] in
private theorem tests (en : enabled s f) :
    ((∀ c ∈ (f.opened X).checks, guard X (context X s f) c) ∧
      ∀ pair ∈ (f.collectOpened X).zip f.seen, collects X (context X s f) pair.1 pair.2) ↔
      X.Entails (f.information X (underlying s)) (fun _ σ => f.Holds X (underlying s) σ) := by
  constructor
  · rintro ⟨checks,regions⟩ b σ model
    exact ⟨fun c hc => (guard_iff X s f en c).mp (checks _ hc) b σ model,
      fun pair hp => (collects_iff X s f en _ _).mp (regions _ hp) b σ model⟩
  · intro h
    exact ⟨fun c hc => (guard_iff X s f en c).mpr (fun b σ model => (h b σ model).1 c hc),
      fun q hq => (collects_iff X s f en _ _).mpr (fun b σ model => (h b σ model).2 q hq)⟩

theorem prepare_iff (i : P.Site) (ext : E.Ext s.frame) :
    Returns (interp X E s.frame (Access.atCut s)) (prepare X order P i ext) (f,p) ↔
      f.site = i ∧ f.ext = ext ∧ Ready X s f ∧ Exact.delta X (underlying s) f = p := by
  rw [prepare,returns_then]
  simp only [Bulk.whole_iff,exists_eq_left']
  simp only [returns_ask,returns_then,returns_done,locations_iff,
    gatherAll_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨σ,freshOpen,sel,⟨⟨take,make,tlen,rlen,mlen⟩,en⟩,
      ⟨⟩,checks,seen,⟨len,regions⟩,rfl,rfl⟩
    let g : Firing O E P s.frame := witness P i ⟨ext,σ⟩ sel seen
    have enabled_g : enabled s g := en
    refine ⟨rfl,rfl,⟨⟨(fresh_iff X s g).mp freshOpen,take,make,tlen,rlen,mlen,?_⟩,
      enabled_g,(tests X s g enabled_g).mp
        ⟨(checkAll_iff (E := E) X (Access.atCut s) _ _).mp checks,regions⟩⟩,(edits X s g enabled_g).symm⟩
    rw [List.length_map] at len
    exact len
  · rintro ⟨rfl,rfl,⟨⟨fr,take,make,tlen,rlen,mlen,clen⟩,en,satisfied⟩,rfl⟩
    obtain ⟨checks,regions⟩ := (tests X s f en).mpr satisfied
    have freshOpen := (fresh_iff X s f).mpr fr
    have delta_eq := edits X s f en
    rcases f with ⟨rule,⟨i,hi⟩,e,σ,sel,seen⟩
    change P.rule i = rule at hi
    subst rule
    refine ⟨σ,freshOpen,sel,⟨⟨take,make,tlen,rlen,mlen⟩,en⟩,
      PUnit.unit,(checkAll_iff (E := E) X (Access.atCut s) _ _).mpr checks,seen,⟨?_,regions⟩,rfl,delta_eq⟩
    rw [List.length_map]
    exact clen


theorem legal (ready : Ready X s f) :
    (Exact.delta X (underlying s) f : Change Tm Hom O Q s.frame).Legal s := by
  obtain ⟨⟨_,nd,nm,_,_,made,_⟩,en,_⟩ := ready
  exact ⟨nd,nm,by simpa [Exact.delta,Firing.opened,RuleInstance.map] using made.symm,
    en.taken_subset,en.kept_subset,en.apart,en.fresh,fun _ h => nomatch h⟩

theorem information :
    ((Exact.delta X (underlying s) f : Change Tm Hom O Q s.frame).facts X s).map Prod.fst =
      f.information X (underlying s) := by
  change (publish X s (Exact.delta X (underlying s) f)).erase.knowledge = _
  rw [erase_facts]
  simp [Exact.delta,Firing.information,List.map_map,Function.comp_def]
  rfl

def machine (Q : Type) [One Q] (E : Extensions.{uObj,0,uExt} Hom) (P : Program.{uObj,0,uSite} Tm) :
    LocalProgram.System (Solver Tm E O Q) Tm Hom O Q where
  Site _ := P.Site
  Input := E.Ext
  service := service X E
  code _ i ext := thenDo (prepare X order P i ext) fun y => done y.2
  prior _ _ := 1

abbrev offered (i : P.Site) (ext : E.Ext s.frame) (xs : Adaptive.History (Ops Tm E O Q s.frame)) :=
  Mettapedia.GSLT.Dynamics.ResumptionAlgebra.Authorized
    (Adaptive.admits (interp X E s.frame (Access.atCut s)))
    (prepare X order P i ext) xs (f,p)

/-- Projection of the completed firing to its edit loses no operation
from the transcript. Reading the same transcript recovers its firing. -/
theorem projects (i : P.Site) (ext : E.Ext s.frame) (xs : Adaptive.History (Ops Tm E O Q s.frame)) :
    LocalProgram.issued (machine X order Q E P) s i ext xs p ↔
      ∃ f : Firing O E P s.frame, offered X order s f p i ext xs := by
  let k := fun y : Firing O E P s.frame × Change Tm Hom O Q s.frame =>
    done (Op := Ops Tm E O Q s.frame) y.2
  have split := Mettapedia.GSLT.Dynamics.ResumptionAlgebra.authorized_bind
    (Adaptive.admits (interp X E s.frame (Access.atCut s))) (prepare X order P i ext) k xs p
  constructor
  · intro h
    obtain ⟨⟨f,c⟩,us,vs,run,⟨last,_⟩,rfl⟩ := split.mp h
    obtain ⟨rfl,rfl⟩ := (Mettapedia.GSLT.Dynamics.ResumptionAlgebra.records_pure c p vs).mp last
    exact ⟨f,by simpa using run⟩
  · rintro ⟨f,h⟩
    exact split.mpr ⟨(f,p),xs,[],h,⟨.done _,fun _ z => nomatch z⟩,(List.append_nil _).symm⟩

/-- This correspondence is indexed by the original firing, including
the authoring site, opening, addresses and all collection claims. -/
theorem admitted_iff (i : P.Site) (ext : E.Ext s.frame) :
    (∃ xs, offered X order s f p i ext xs ∧ p.Legal s ∧ consistent X p.target (p.facts X s)) ↔
      f.site = i ∧ f.ext = ext ∧ f.Admits X (underlying s) ∧ Exact.delta X (underlying s) f = p := by
  constructor
  · rintro ⟨xs,off,_,sol⟩
    obtain ⟨site,frame,⟨sh,en,guards⟩,rfl⟩ := (prepare_iff X order s f p i ext).mp ⟨xs,off⟩
    unfold consistent at sol
    rw [information] at sol
    exact ⟨site,frame,⟨sh,en,sol,guards⟩,rfl⟩
  · rintro ⟨site,frame,⟨sh,en,sol,guards⟩,rfl⟩
    have ready : Ready X s f := ⟨sh,en,guards⟩
    obtain ⟨xs,h⟩ := (prepare_iff X order s f _ i ext).mpr ⟨site,frame,ready,rfl⟩
    refine ⟨xs,h,legal X s f ready,?_⟩
    unfold consistent
    rw [information]
    exact sol

/-- Execution of the local request program and the exact firing relation
have the same projected moves. -/
theorem correspondence (E : Extensions.{uObj,0,uExt} Hom) (P : Program.{uObj,0,uSite} Tm)
    (t : State Tm O) :
    (∃ u, (LocalProgram.execute X (consistent X) (machine X order Q E P)).Moves s u ∧ u.erase = t) ↔
      ∃ f : Firing O E P s.frame, f.Admits X s.erase ∧ f.result X s.erase = t := by
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨i,e,xs,c,run,ok,sol,rfl⟩ := (LocalProgram.produces ..).mp h
    obtain ⟨f,off⟩ := (projects X order s c i e xs).mp run
    obtain ⟨_,_,ad,rfl⟩ := (admitted_iff X order s f c i e).mp ⟨xs,off,ok,sol⟩
    exact ⟨f,ad,(Exact.publish_delta X s f).symm⟩
  · rintro ⟨f,ad,rfl⟩
    obtain ⟨xs,off,ok,sol⟩ := (admitted_iff X order s f _ f.site f.ext).mpr ⟨rfl,rfl,ad,rfl⟩
    exact ⟨_,(LocalProgram.produces ..).mpr
      ⟨f.site,f.ext,xs,_,(projects ..).mpr ⟨f,off⟩,ok,sol,rfl⟩,
      Exact.publish_delta X s f⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule
