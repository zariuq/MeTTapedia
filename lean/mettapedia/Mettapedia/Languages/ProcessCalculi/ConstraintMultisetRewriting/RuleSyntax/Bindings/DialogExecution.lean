module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.DialogBoard

/-!
# A complete record of interactions with a changing object

Following a journal is separate from checking the suspended program.
The former checks each reply against the object left by the preceding
reply. The latter checks which question was asked next.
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


variable (H : Handler J R E)

abbrev Config (J : Type) (R : Q → Type) (A E : Type) := Task J R A × E

def pair (x : Config J R A E) : Multiset (Cell J R A E) := {.inl x.1,.inr x.2}

def tick (x y : Config J R A E) : Prop := Respond H x.1 x.2 y.1 y.2

theorem pair_injective : Function.Injective (pair (J := J) (R := R) (A := A) (E := E)) := by
  intro x y h
  have t : Sum.inl x.1 ∈ pair y := h ▸ (by simp [pair] : Sum.inl x.1 ∈ pair x)
  have e : Sum.inr x.2 ∈ pair y := h ▸ (by simp [pair] : Sum.inr x.2 ∈ pair x)
  exact Prod.ext (by simpa [pair] using t) (by simpa [pair] using e)

theorem one (x : Config J R A E) (ms : Multiset (Cell J R A E)) :
    PairStep H (pair x) ms ↔ ∃ y, tick H x y ∧ ms = pair y := by
  constructor
  · rintro ⟨t,u,e,f,r,eq,act,rfl⟩
    have left : Sum.inl t ∈ pair x := by rw [eq];simp
    have right : Sum.inr e ∈ pair x := by rw [eq];simp
    obtain rfl : t = x.1 := by simpa [pair] using left
    obtain rfl : e = x.2 := by simpa [pair] using right
    have empty : r = 0 := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp eq.symm)
    exact ⟨(u,f),act,by rw [empty];rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨x.1,y.1,x.2,y.2,0,rfl,h,rfl⟩

theorem pair_path (x y : Config J R A E) :
    ReflTransGen (PairStep H) (pair x) (pair y) ↔ ReflTransGen (tick H) x y := by
  constructor
  · intro path
    have project {ms : Multiset (Cell J R A E)} (p : ReflTransGen (PairStep H) (pair x) ms) :
        ∃ z, ReflTransGen (tick H) x z ∧ ms = pair z := by
      induction p with
      | refl => exact ⟨x,.refl,rfl⟩
      | tail _ step ih =>
        obtain ⟨z,h,rfl⟩ := ih
        obtain ⟨w,act,eq⟩ := (one H z _).mp step
        exact ⟨w,h.tail act,eq⟩
    obtain ⟨z,h,eq⟩ := project path
    exact (pair_injective eq).symm ▸ h
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((one H ..).mpr ⟨_,h,rfl⟩)

variable (j : J)

inductive Applies : E → Transcript R → E → Prop
  | nil (e) : Applies e [] e
  | cons {e f g} {q : Q} {r : R q} {xs : Transcript R} :
    H j q e r f → Applies f xs g → Applies e (⟨q,r⟩ :: xs) g

def state (p : Computation Q R A) (past : Transcript R) (e : E) : Config J R A E :=
  (⟨j,p,past⟩,e)

theorem sound {x : Config J R A E} {a : A} {z : Transcript R} {f : E}
    (path : ReflTransGen (tick H) x (state j (Mettapedia.GSLT.Dynamics.ResumptionAlgebra.pure a) z f)) :
    ∃ xs, x.1.name = j ∧ z = xs.reverse ++ x.1.past ∧
      Records x.1.rest xs a ∧ Applies H j x.2 xs f := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl,rfl,.done a,.nil f⟩
  | @head x y step _ ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨u,g⟩ := y
    change Respond H t e u g at step
    cases step with
    | @reply name q k ys _ _ r ok =>
      obtain ⟨xs,same,eq,run,used⟩ := ih
      change name = j at same
      subst name
      refine ⟨⟨q,r⟩::xs,rfl,?_,.ask r run,.cons ok used⟩
      rw [List.reverse_cons,List.append_assoc]
      exact eq

theorem complete {p : Computation Q R A} {xs : Transcript R} {a : A} {e f : E}
    (rec : Records p xs a) (serves : Applies H j e xs f) (past : Transcript R) :
    ReflTransGen (tick H) (state j p past e) (state j (Mettapedia.GSLT.Dynamics.ResumptionAlgebra.pure a) (xs.reverse ++ past) f) := by
  induction rec generalizing past e with
  | done =>
    cases serves
    exact .refl
  | @ask q k a xs r tail ih =>
    cases serves with
    | cons offered more =>
      rw [List.reverse_cons,List.append_assoc]
      refine .head ?_ (ih more (⟨q,r⟩ :: past))
      exact Respond.reply (k := k) (xs := past) r offered

variable (X : Frames Tm Hom) (a : Obj) (prior : G)

def boot (x : Config J R A E) : World Tm ℕ G J R A E :=
  ⟨a,[],{0,1},fun i => if i = 0 then .inr (.inl x.1) else .inr (.inr x.2)⟩

theorem starts (x : Config J R A E) : valid X (boot (G := G) a x) ∧
    board (boot (Tm := Tm) (G := G) a x) = pair x := by
  constructor
  · exact ⟨a,X.id a,fun _ h => by cases h⟩
  · simp [boot,board,pair,entry]
    rfl

def Reaches (x y : Config J R A E) :=
  ∃ t, ReflTransGen (execution X H prior).Moves (boot a x) t ∧ board t = pair y

theorem reaches_iff (x y : Config J R A E) :
    Reaches H X a prior x y ↔ ReflTransGen (tick H) x y := by
  obtain ⟨ok,first⟩ := starts (G := G) X a x
  rw [Reaches,run_iff H X prior ok,first,pair_path]

theorem complete_iff (p : Computation Q R A) (xs : Transcript R) (result : A) (e f : E) :
    Reaches H X a prior (state j p [] e) (state j (Mettapedia.GSLT.Dynamics.ResumptionAlgebra.pure result) xs.reverse f) ↔
      Records p xs result ∧ Applies H j e xs f := by
  rw [reaches_iff]
  constructor
  · intro path
    obtain ⟨ys,_,eq,r,u⟩ := sound H j path
    change xs.reverse = ys.reverse ++ [] at eq
    rw [List.append_nil,List.reverse_inj] at eq
    subst ys
    exact ⟨r,u⟩
  · rintro ⟨r,u⟩
    simpa using complete H j r u []

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog
