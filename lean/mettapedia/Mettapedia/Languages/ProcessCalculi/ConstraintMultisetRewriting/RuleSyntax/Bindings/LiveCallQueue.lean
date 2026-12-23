module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallFamilies

/-!
# One continuous store execution for an ordered sequence of tasks

The queue can advance past a task only when it has reached an accepted
terminal control. A blocked or refused request is not a terminal value.
Completion retains the full result of every task in order. Book lookup,
question comparison and publication are the same operations as for a
single task.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

namespace Queue

open Relation (ReflTransGen)

variable {P Q Y S : Type} (inspect : View Q Y S) (accepted : S → Bool)

/-- Pending tasks followed by completed tasks in reverse order. -/
abbrev State (S : Type) := List S × List S

def view : View Q Y (State S)
  | ([],_) => none
  | (x :: xs,back) =>
    match inspect x with
    | none => if accepted x then some (.inr (xs,x::back)) else none
    | some (.inr y) => some (.inr (y::xs,back))
    | some (.inl (q,k)) => some (.inl (q, fun a => (k a :: xs,back)))

variable (b : Option (Book P Q Y))

inductive Next : State S → State S → Prop
  | advance {x y xs back} : Jump inspect b x y → Next (x::xs,back) (y::xs,back)
  | publish {x xs back} : inspect x = none → accepted x → Next (x::xs,back) (xs,x::back)

theorem one (x z : State S) :
    Jump (view inspect accepted) b x z ↔ Next inspect accepted b x z := by
  constructor
  · rcases x with ⟨_|⟨x,xs⟩,back⟩
    · simp [Jump,view]
    cases h : inspect x with
    | none =>
      cases a : accepted x with
      | false => simp [Jump,view,h,a]
      | true =>
        intro step
        have eq : (xs,x::back) = z := by simpa [Jump,view,h,a] using step
        subst z
        exact .publish h a
    | some action =>
      cases action with
      | inr y =>
        intro step
        have eq : (y::xs,back) = z := by simpa [Jump,view,h] using step
        subst z
        exact .advance (.inl h)
      | inl request =>
        obtain ⟨q,k⟩ := request
        rintro (done|⟨d,p,u,lib,v,rfl⟩)
        · simp [view,h] at done
        · rw [view,h] at v
          obtain ⟨same,rfl⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj v))
          subst q
          exact .advance (.inr ⟨d,p,k,lib,h,rfl⟩)
  · intro step
    cases step with
    | publish stopped verified => simp [Jump,view,stopped,verified]
    | @advance x y xs back h =>
      rcases h with immediate|⟨d,p,k,lib,v,rfl⟩
      · exact Or.inl (by rw [view,immediate])
      · exact Or.inr ⟨d,p,fun a => (k a::xs,back),lib,by rw [view,v],rfl⟩

def Finished (x y : S) :=
  ReflTransGen (Jump inspect b) x y ∧ inspect y = none ∧ accepted y

theorem sound {s : State S} {out : List S}
    (path : ReflTransGen (Next inspect accepted b) s ([],out)) :
    ∃ ys, out = ys.reverse ++ s.2 ∧ List.Forall₂ (Finished inspect accepted b) s.1 ys := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl,.nil⟩
  | head step _ ih =>
    obtain ⟨ys,history,records⟩ := ih
    cases step with
    | @publish x xs back no yes =>
      refine ⟨x::ys,?_,.cons ⟨.refl,no,yes⟩ records⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using history
    | advance h =>
      refine ⟨ys,history,?_⟩
      cases records with
      | cons first tail =>
        exact .cons ⟨.head h first.1,first.2⟩ tail

theorem execute_one {x y : S} {xs back : List S} (path : ReflTransGen (Jump inspect b) x y) :
    ReflTransGen (Next inspect accepted b) (x::xs,back) (y::xs,back) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.advance step)

theorem complete {xs ys : List S} (h : List.Forall₂ (Finished inspect accepted b) xs ys)
    (back : List S) : ReflTransGen (Next inspect accepted b) (xs,back) ([],ys.reverse ++ back) := by
  induction h generalizing back with
  | nil => exact .refl
  | @cons x y xs ys first _ ih =>
    have step := execute_one inspect accepted b (xs := xs) (back := back) first.1
    have post := step.tail (.publish first.2.1 first.2.2)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact post.trans (ih _)

theorem path_iff (xs ys : List S) :
    ReflTransGen (Jump (view inspect accepted) b) (xs,[]) ([],ys.reverse) ↔
      List.Forall₂ (Finished inspect accepted b) xs ys := by
  have eq : Jump (view inspect accepted) b = Next inspect accepted b :=
    funext fun _ => funext fun _ => propext (one ..)
  rw [eq]
  constructor
  · intro path
    obtain ⟨zs,history,h⟩ := sound inspect accepted b path
    change ys.reverse = zs.reverse ++ [] at history
    rw [List.append_nil,List.reverse_inj] at history
    exact history.symm ▸ h
  · intro h
    simpa only [List.append_nil] using complete inspect accepted b h []

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem run (lib : Book P Q Y) (xs ys : List S) :
    Reaches X (view inspect accepted) a prior lib (xs,[]) ([],ys.reverse) ↔
      List.Forall₂ (Finished inspect accepted (some lib)) xs ys := by
  rw [reaches_iff, path_iff]

end Queue
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
