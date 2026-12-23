module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.DialogMenu

/-!
# A sample on each side of an update

One processor can run this schedule. The first reading is eight,
a writer publishes seven, and the next reading is seven. Serving
the two replies in one uninterrupted interaction forbids this record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (Returns thenDo done)
open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (System consistent)
open MeTTaCalculus.OccurrenceCommits (fire)
open Relation (ReflTransGen)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Q A E J O G : Type} {R : Q → Type}


namespace Trials

inductive Request
  | sample
  | write (n : Nat)

abbrev Reply : Request → Type
  | .sample => Nat
  | .write _ => Unit

inductive Client
  | observer
  | editor

inductive Report
  | samples (x y : Nat)
  | updated

abbrev Code := Computation Request Reply Report
abbrev Job := Task Client Reply Report
abbrev Items := Multiset (Cell Client Reply Report Nat)

def menu : Menu Client Reply Nat
  | .observer,.sample,n => [(n,n)]
  | .editor,.write m,_ => [((),m)]
  | _,_,_ => []

abbrev H := supplies menu

def finish (r : Report) : Code := Mettapedia.GSLT.Dynamics.ResumptionAlgebra.pure r
def again (n : Nat) : Code :=
  perform .sample fun m => finish (.samples n m)
def sample : Code := perform .sample again
def update : Code := perform (.write 7) fun _ => finish .updated

def first : Job := ⟨.observer,sample,[]⟩
def middle : Job := ⟨.observer,again 8,[⟨.sample,8⟩]⟩
def last : Job := ⟨.observer,finish (.samples 8 7),[⟨.sample,7⟩,⟨.sample,8⟩]⟩
def writer : Job := ⟨.editor,update,[]⟩
def wrote : Job := ⟨.editor,finish .updated,[⟨.write 7,()⟩]⟩

theorem read_eight : Respond H first 8 middle 8 :=
  Respond.reply (H := H) (j := .observer) (e := 8) (f := 8) (q := Request.sample) (k := again) (xs := []) 8 (by simp [H,supplies,menu])

theorem edit : Respond H writer 8 wrote 7 :=
  Respond.reply (H := H) (j := .editor) (e := 8) (f := 7) (q := Request.write 7) (k := fun _ => finish .updated) (xs := []) ()
    (by simp [H,supplies,menu])

theorem read_seven : Respond H middle 7 last 7 :=
  Respond.reply (H := H) (j := .observer) (e := 7) (f := 7) (q := Request.sample) (k := fun n => finish (.samples 8 n))
    (xs := [⟨.sample,8⟩]) 7 (by simp [H,supplies,menu])

def start : Items := {.inl first,.inr 8,.inl writer}
def target : Items := {.inl last,.inr 7,.inl wrote}

private theorem outside {V : Type} (x y z : V) :
    x ::ₘ y ::ₘ z ::ₘ 0 = z ::ₘ y ::ₘ x ::ₘ 0 := by
  rw [Multiset.cons_swap x y,Multiset.cons_swap x z,Multiset.cons_swap y z]

theorem interleaving : ReflTransGen (PairStep H) start target := by
  let a : Items := {.inl middle,.inr 8,.inl writer}
  let b : Items := {.inl wrote,.inr 7,.inl middle}
  have x : PairStep H start a := ⟨_,_,_,_,{.inl writer},rfl,read_eight,rfl⟩
  have y : PairStep H a b := by
    refine ⟨_,_,_,_,{.inl middle},?_,edit,rfl⟩
    exact outside (V := Cell Client Reply Report Nat) (.inl middle) (.inr 8) (.inl writer)
  have z : PairStep H b target := by
    refine ⟨_,_,_,_,{.inl wrote},?_,read_seven,rfl⟩
    exact outside (V := Cell Client Reply Report Nat) (.inl wrote) (.inr 7) (.inl middle)
  exact ((ReflTransGen.single x).tail y).tail z

variable (X : Frames Tm Hom) (a : Obj) (prior : G)

def desk : World Tm ℕ G Client Reply Report Nat :=
  ⟨a,[],{0,1,2},fun i => if i = 0 then .inr (.inl first) else
    if i = 1 then .inr (.inr 8) else .inr (.inl writer)⟩

theorem live_run :
    ∃ t, ReflTransGen (execution X H prior).Moves (desk a) t ∧ board t = target := by
  have ok : valid X (desk (G := G) a) := ⟨a,X.id a,fun _ h => by cases h⟩
  rw [run_iff H X prior ok]
  have init : board (desk (G := G) (Tm := Tm) a) = start := by
    simp [board,entry,desk,start]
    rfl
  rw [init]
  exact interleaving

theorem uninterrupted (n m : Nat) (e f : Nat) :
    Reaches H X a prior (state .observer sample [] e)
      (state .observer (finish (.samples n m)) [⟨.sample,m⟩,⟨.sample,n⟩] f) ↔
      n = e ∧ m = e ∧ f = e := by
  have eq := complete_iff H .observer X a prior sample [⟨.sample,n⟩,⟨.sample,m⟩]
    (.samples n m) e f
  refine eq.trans ?_
  constructor
  · rintro ⟨_,seen⟩
    cases seen with
    | cons h t =>
      cases t with
      | cons g stop =>
        cases stop
        simp [H,supplies,menu] at h g
        exact ⟨h.1,g.1.trans h.2,g.2.trans h.2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨Records.ask (R := Reply) (q := Request.sample) (k := again) _
      (.ask (q := Request.sample) (k := fun r => finish (.samples f r)) f (.done _)),
      .cons (f := f) (by simp [H,supplies,menu]) (.cons (f := f) (by simp [H,supplies,menu]) (.nil _))⟩

end Trials

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog
