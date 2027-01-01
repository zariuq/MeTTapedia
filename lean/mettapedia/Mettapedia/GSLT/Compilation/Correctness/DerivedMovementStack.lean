module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementCategory

/-!
# Checking an equation certificate by the higher-order call machine

A task keeps the outstanding claims paired with the submitted proof
trees. The live book supplies the child claims of one inference.
The task has to match their number and order before any child can
run. A successful step removes exactly one inference node.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Check

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open EngineCoded.Schematic.Uniform.Conversion (Claim Label rules dataOf)
open Engine (RelationEnv)

abbrev Request := Claim × Label
abbrev Reply := Option (List Claim)
abbrev Jobs := List (Claim × Proof)
abbrev State := Option Jobs

/-- Consult the language about one inference, with no subtree passed
to the service. In particular the service cannot pick proofs for the
requested premises. -/
def book (env : RelationEnv) (lang : LanguageDef.Source) : LiveCalls.Book Request Request Reply :=
  fun p => (p,rules env (dataOf lang) p.1 p.2)

def resume (ps : List Proof) (tail : Jobs) : Reply → State
  | none => none
  | some qs => if qs.length = ps.length then some (qs.zip ps ++ tail) else none

def view : LiveCalls.View Request Reply State
  | some ((q,.infer l ps)::tail) => some (.inl ((q,l),resume ps tail))
  | _ => none

def advance (env : RelationEnv) (lang : LanguageDef.Source) : State → Option State
  | some ((q,.infer l ps)::tail) => some (resume ps tail (rules env (dataOf lang) q l))
  | _ => none

mutual
def nodes : Proof → ℕ
  | .infer _ ps => nodesList ps + 1
def nodesList : List Proof → ℕ
  | [] => 0
  | p :: ps => nodes p + nodesList ps
end

def work : State → ℕ
  | none => 0
  | some xs => nodesList (xs.map Prod.snd)

variable (env : RelationEnv) (lang : LanguageDef.Source)

def valid : State → Prop
  | none => False
  | some xs => ∀ j ∈ xs, j.2.verify env lang j.1

abbrev Step := LiveCalls.Jump view (some (book env lang))

theorem step (x y : State) : Step env lang x y ↔ advance env lang x = some y := by
  cases x with
  | none => simp [Step,LiveCalls.Jump,view,advance]
  | some xs =>
    cases xs with
    | nil => simp [Step,LiveCalls.Jump,view,advance]
    | cons j xs =>
      obtain ⟨q,⟨l,ps⟩⟩ := j
      constructor
      · rintro (no|⟨lib,p,k,eq,read,rfl⟩)
        · simp [view] at no
        cases eq
        obtain ⟨first,rfl⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj read))
        change (q,l) = p at first
        subst p
        rfl
      intro result
      cases result
      exact .inr ⟨book env lang,(q,l),resume ps xs,rfl,rfl,rfl⟩

theorem checks (qs : List Claim) (ps : List Proof) :
    Proof.verifyList env lang qs ps ↔
      qs.length = ps.length ∧ ∀ j ∈ qs.zip ps, j.2.verify env lang j.1 := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp [Proof.verifyList]
  | cons p ps ih =>
    cases qs with
    | nil => simp [Proof.verifyList]
    | cons q qs =>
      simp only [Proof.verifyList,Bool.and_eq_true,ih,List.length_cons,Nat.succ.injEq,
        List.zip_cons_cons,List.forall_mem_cons]
      tauto

theorem resumed (ps : List Proof) (tail : Jobs) (qs : Reply) :
    valid env lang (resume ps tail qs) ↔
      (∃ list, qs = some list ∧ Proof.verifyList env lang list ps) ∧ valid env lang (some tail) := by
  cases qs with
  | none => simp [resume,valid]
  | some qs =>
    rw [resume]
    by_cases h : qs.length = ps.length <;>
      simp only [h,ite_true,ite_false,valid,Option.some.injEq,exists_eq_left',checks,
        List.forall_mem_append] <;> tauto

theorem invariant {x y : State} (jump : Step env lang x y) :
    valid env lang y ↔ valid env lang x := by
  have move := (step ..).mp jump
  rcases x with _|⟨_|⟨⟨q,⟨l,ps⟩⟩,xs⟩⟩ <;> try contradiction
  cases move
  rw [resumed]
  simp only [valid,List.forall_mem_cons,Proof.verify]
  cases rules env (dataOf lang) q l <;> simp

theorem nodes_append (us vs : List Proof) : nodesList (us ++ vs) = nodesList us + nodesList vs := by
  induction us with
  | nil => simp [nodesList]
  | cons a us ih => simp only [List.cons_append,nodesList,ih];omega

theorem work_step {x y : State} (jump : Step env lang x y) (ok : valid env lang y) :
    work x = work y + 1 := by
  have move := (step ..).mp jump
  rcases x with _|⟨_|⟨⟨q,⟨l,ps⟩⟩,xs⟩⟩ <;> try contradiction
  cases move
  obtain ⟨⟨qs,hit,yes⟩,_⟩ := (resumed ..).mp ok
  have len := ((checks ..).mp yes).1
  simp only [work,List.map_cons,nodesList,nodes,hit,resume,ite_eq_left len,List.map_append,nodes_append]
  rw [List.map_snd_zip (by omega)]
  omega

end Check

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
