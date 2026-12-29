module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordEta
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Projection typing and computation in a mixed library

The displayed constructor gives the field telescope after its
parameters. Computing a projection additionally needs the constructor
application, with its parameters removed before indexing the arguments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image name)
open UnseenValues (expr level convert)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From)
open CodedDerivations
open scoped UnseenValues
open AppliedFamily (field appAt)
open ProjectionInputs (project record selection earlier)
open Spec (Expr)
open Spec.ProjectionWalk (Select)
open Lean4Lean (VLevel)
open FieldSpine (spine)
open ScopedConstructors (arguments)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Compared Observation)
open ContextualAssumptions (Locals)
open SelectedSpine (TermAt)

namespace RecordProjection

noncomputable section

variable {N : Type} {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {owner ctor : Lean.Name} {ls : List VLevel}
    {ps args ts : List Expr} {i n : Nat} {x y S A b v : Expr}
    {r : TermAt N Ω}

/-- The two sources of projection permission, each paired with the
corresponding domain checks. -/
inductive Head (old : Library N) (hs : Facts Judged (Names N) Ω)
    (s : TermAt N Ω) (c : T (Names N) Ω name) (k : T (Names N) Ω pos)
    (b t : TermAt N Ω) : Option (T (Names N) Ω level) → Prop where
  | declared (w : T (Names N) Ω ConstructorLookup.eta) :
      Observation old hs (record s c k w b t) → Head old hs s c k b t none
  | inferred (l : T (Names N) Ω level) :
      Observation old hs (earlier s c k b t l) → Head old hs s c k b t (some l)

def Display (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (owner : Lean.Name) (i : Nat) (x S A b : Expr) :=
  ∃ s r t c guard, env.write S = some s ∧ env.write b = some r ∧ env.write c = some t ∧
    Head old hs s (env.recordAt owner).1 (env.recordAt owner).2 r t guard ∧
    Select (ProjectionSpelling.Allowed (From (Issued old)) hs guard env) owner x 0 i c A

theorem Display.select (M : Places N) (locals : Locals hs)
    (display : Display old env hs owner i x S A b) {e s : TermAt N Ω}
    (obj : env.write x = some e) (ty : env.write S = some s) :
    ∃ r a, env.write b = some r ∧ env.write A = some a ∧
      From (Issued old) ⟨Ω,hs,selection s (env.recordAt owner).1 (env.recordAt owner).2
        e (position i) r a⟩ := by
  obtain ⟨_,r,t,c,guard,stated,builder,encoded,permission,read⟩ := display
  obtain rfl := Option.some.inj (ty.symm.trans stated)
  obtain ⟨a,result,route⟩ := ProjectionSpelling.encode obj encoded read
  refine ⟨r,a,builder,result,ProjectionSteps.selection_steps.generate
    (pageOf logicText).derivesBy_closed ?_⟩
  cases permission with
  | declared w seen =>
    exact .recordField _ _ _ _ _ w _ _ _
      (seen.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (ProjectionTrace.plain_of_walk route)
  | inferred l seen =>
    exact .earlierField _ _ _ _ _ _ _ l _
      (seen.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (ProjectionTrace.conditional_of_walk route)

theorem project (M : Places N) (locals : Locals hs)
    (display : Display old env hs owner i x S A b) (typed : Compared old env hs x y S) :
    Compared old env hs (.proj owner i x) (.proj owner i y) A := by
  obtain ⟨_,_,_,l,r,t,q⟩ := typed
  obtain ⟨_,_,_,a,sel⟩ := display.select M locals l t
  refine ⟨_,_,_,?_,?_,a,FieldArguments.congruence q sel⟩
  · rw [Scope.write,l]; rfl
  · rw [Scope.write,r]; rfl

/-- Each application uses its own original domain, including the
values which earlier arguments have already substituted into it. -/
theorem applySpine (fn : Compared old env hs x x S) (start : ts[0]? = some S)
    (steps : ∀ j : Nat, j < args.length →
      ∃ D B, ts[j]? = some (.forallE D B) ∧
        ts[j+1]? = some (B.inst (args.getD j (.sort .zero))) ∧
        Compared old env hs (args.getD j (.sort .zero)) (args.getD j (.sort .zero)) D) :
    ∃ R, ts[args.length]? = some R ∧ Compared old env hs (x.appN args) (x.appN args) R := by
  induction args generalizing x S ts with
  | nil => exact ⟨_,start,fn⟩
  | cons a args ih =>
    obtain ⟨D,B,first,next,typed⟩ := steps 0 (Nat.succ_pos _)
    obtain rfl := Option.some.inj (start.symm.trans first)
    refine ih (ts := ts.drop 1) (x := .app x a) (S := B.inst a) (fn.app typed) ?_ ?_ |>.imp
      (fun r h => ⟨?_,h.2⟩)
    · rw [List.getElem?_drop]; exact next
    · intro j hj
      simpa only [List.getElem?_drop,Nat.add_comm 1 j,Nat.add_comm 1 (j+1),List.getD_cons_succ] using
        steps (j+1) (Nat.succ_lt_succ hj)
    · simpa only [List.getElem?_drop,List.length_cons,Nat.add_comm 1] using h.1

theorem argument {xs : List (TermAt N Ω)} (read : arguments env args = some xs)
    (hit : args[i]? = some v) : ∃ a, env.write v = some a ∧ xs[i]? = some a := by
  have paired := ScopedConstructors.aligned read
  clear read
  induction paired generalizing i with
  | nil => simp at hit
  | cons left _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,left,rfl⟩
    | succ i => exact ih hit

/-- The selected argument is determined by the field ordinal after
the parameters. No new equality between it and the projection is
needed as an input. -/
theorem compute (M : Places N) (locals : Locals hs)
    (display : Display old env hs owner i (x.appN args) S A (x.appN (args.take n)))
    (typed : Compared old env hs (x.appN args) (x.appN args) S)
    (hit : args[n+i]? = some v) :
    Compared old env hs (.proj owner i (x.appN args)) v A := by
  obtain ⟨e,_,_,l,r,t,q⟩ := typed
  obtain rfl := Option.some.inj (l.symm.trans r)
  obtain ⟨b,_,builder,a,sel⟩ := display.select M locals l t
  have split : env.write ((x.appN (args.take n)).appN (args.drop n)) = some e := by
    rw [← Expr.appN_append,List.take_append_drop]
    exact l
  obtain ⟨_,xs,fn,spelled,eq⟩ := RecordEta.application split
  obtain rfl := Option.some.inj (builder.symm.trans fn)
  obtain ⟨z,value,found⟩ := argument spelled (show (args.drop n)[i]? = some v by
    rw [List.getElem?_drop]; exact hit)
  have read := (FieldSpine.lookup (J₀ := Issued old) (hs := hs)
    (by rintro _ ⟨_,_,rfl⟩; exact ⟨by nofun,by nofun⟩)
    (by intro j m; cases locals j m <;> exact ⟨by nofun,by nofun⟩) b xs i z).mpr found
  rw [← eq] at read
  refine ⟨_,_,_,?_,value,a,FieldArguments.compute q sel read⟩
  rw [Scope.write,l]; rfl

end
end RecordProjection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
