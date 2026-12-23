module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult

/-!
# Comparing qualified offers from two desks

One request can consult either of two desks. At each desk all eligible
offers are replies of the same installed rule. A change to the second
desk is invisible to the first derivation but may change the winner.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Decisions

open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (execute consistent)

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type} (X : Frames Tm Hom)

abbrev arg : Args := (0,1,3)
abbrev World (Tm : Obj → Type) := Snapshot (Data Tm) ℕ ℕ
abbrev Transcript (s : World Tm) (Hom : Obj → Obj → Type) :=
  Bindings.Search.Trace (body (Data Tm s.frame) (Edit Tm Hom s.frame))

/-- The extra expert at slot 2 might have a much higher priority.
Whether the program even consults that slot depends on slot 1. -/
def start (a : Obj) (first : Row) (more : List Offer) : World Tm :=
  ⟨a,[],{0,1,2},fun
    | 0 => .inr .task
    | 1 => .inr first
    | _ => .inr (.expert more)⟩

variable (a : Obj) (xs ys : List Offer)

abbrev D := (desk X 1).compile
abbrev A := execute (extend X Row) (consistent (extend X Row)) (D X)
abbrev WorldAt : World Tm := start a (.expert xs) ys

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Decisions

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets

open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (execute consistent evaluate Event best)
open MeTTaCalculus.OccurrenceCommits
open Decisions

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type} (X : Frames Tm Hom)
  (a : Obj) (xs ys : List Offer)

inductive Side | first | second
  deriving DecidableEq

def input : Side → Args
  | .first => arg
  | .second => (0,2,3)

def menuAt : Side → List Offer
  | .first => xs
  | .second => ys

variable (i : Side)
def reply (o : Offer) : Transcript (WorldAt (Tm := Tm) a xs ys) Hom :=
  let v : Opinion := (o,none)
  let d := report X a (input i) v
  ⟨some (.inr .task),⟨some (.inr (.expert (menuAt xs ys i))),⟨Sum.inl v, Sum.inl (v,⟨d,d⟩)⟩⟩⟩

theorem issued_iff (t : Transcript (WorldAt (Tm := Tm) a xs ys) Hom) :
    t ∈ results X (WorldAt a xs ys) (input i) ↔
      ∃ o ∈ menuAt xs ys i, o.eligible = true ∧ reply X a xs ys i o = t := by
  rw [checked]
  rcases t with ⟨u,v,w,t⟩
  have task : (Access.atCut (WorldAt (Tm := Tm) a xs ys)).slot (input i).1 =
      some (.inr .task) := by cases i <;> rfl
  have expert : (Access.atCut (WorldAt (Tm := Tm) a xs ys)).slot (input i).2.1 =
      some (.inr (.expert (menuAt xs ys i))) := by cases i <;> rfl
  let slots := (Access.atCut (WorldAt (Tm := Tm) a xs ys)).slot
  change (slots (input i).1 = u ∧ slots (input i).2.1 = v ∧
    w ∈ menu X a .primary (u,v) ∧ _) ↔ _
  unfold slots
  rw [task,expert]
  constructor
  · rintro ⟨rfl,rfl,h,ok⟩
    obtain ⟨o,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨fo,yes⟩ := List.mem_filter.mp m
    refine ⟨o,fo,yes,?_⟩
    rcases t with ⟨v,d,e⟩|⟨b,t⟩
    · obtain ⟨tag,h,ret⟩ := ok
      cases tag
      change d ∈ [report X a (input i) (o,none)] at h
      change d = e at ret
      obtain rfl := List.mem_singleton.mp h
      cases ret
      rfl
    · cases ok.1
  · rintro ⟨o,fo,yes,h⟩
    cases h
    exact ⟨rfl,rfl,List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨fo,yes⟩,rfl⟩,
      rfl,List.mem_singleton.mpr rfl,rfl⟩

def issue (o : Offer) (m : o ∈ menuAt xs ys i) (h : o.eligible = true) :
    Event (D X) (WorldAt a xs ys) :=
  ⟨PUnit.unit,input i,_,report X a (input i) (o,none),
    issued X _ ((issued_iff X a xs ys i _).mpr ⟨o,m,h,rfl⟩)⟩

theorem allowed (o : Offer) (m : o ∈ menuAt xs ys i) (h : o.eligible = true) :
    (A X).allows (issue X a xs ys i o m h) := by
  change (report X a (input i) (o,none)).Legal (WorldAt a xs ys) ∧ _
  constructor
  · cases i <;> refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,?_,?_,?_,?_,
      by intro _ no; exact (List.not_mem_nil no).elim⟩ <;>
      simp [report,input,arg,WorldAt,start,Change.commit,Selection.commit]
  · exact ⟨a,(extend X Row).id a,fun _ e => nomatch e⟩

theorem priority (o : Offer) (m : o ∈ menuAt xs ys i) (h : o.eligible = true) :
    evaluate (D X) (WorldAt a xs ys) (pricing X 1) (issue X a xs ys i o m h) = o.priority := by
  change 1 * (1 * (1 * (1 * (o.priority * 1)))) = o.priority
  simp

theorem exact_replies (e : Event (D X) (WorldAt a xs ys)) (h : e.input = input i) :
    ∃ (o : Offer) (m : o ∈ menuAt xs ys i) (ok : o.eligible = true),
      e = issue X a xs ys i o m ok := by
  rcases e with ⟨⟨⟩,source,trail,c,run⟩
  change source = input i at h
  subst source
  obtain ⟨t,v,rfl,rfl⟩ := (Adaptive.exact ((desk X 1).language.meaning (WorldAt a xs ys))
    (body (Data Tm a) (Edit Tm Hom a)) (PUnit.unit,input i) trail c).mp run
  have found := (checked X (WorldAt a xs ys) (input i) t).mpr v
  obtain ⟨o,m,ok,rfl⟩ := (issued_iff X a xs ys i t).mp found
  exact ⟨o,m,ok,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets
