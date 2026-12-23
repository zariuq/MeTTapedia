module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StepSequences
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ServiceProjections
public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation

/-!
# Distinguishing proper observations by sort

A constructor whose result is a fixed sort puts both ends of a
congruence step in the same fibre, even if they display the sort
differently. A service whose projections select different rigid sorts
can consequently consume only a single action of such an interpretation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments IndCompiler.Contextual
open DependentFormation (rigid rigid_adjustment rigid_equality)
open Program (Parts SameFibre)
open Motion (Endpoint Query observe)

variable {P : Program} {n i : Nat} {s : MovementTelescopes.Site}

def fixedResults (P : Program) :=
  (List.range P.source.sites.length).all fun j =>
    (atPosition P j).all fun c => match c.head.before.result with
      | .const _ => true
      | _ => false

theorem column_sort {view : Entry} {pos : Option Nat} {op : ConstructorNames.Interpretation}
    {c : DeclName} {v : Endpoint n} {Γ : Context n}
    {hs : List (Call P.root.judgments n)} {args : Assignment op.before.arity n}
    (formed : P.root.Formed)
    (atSite : P.root.entry.atPosition pos = some view) (member : op ∈ view.view)
    (fixed : op.before.result = .const c)
    (typed : Motion.AtPoint P.root ⟨n,Γ,hs,v⟩)
    (value : unpack op v.value = some args) :
    Conv Tower.rules.headEq (.const c) v.type Tower.rules.computation := by
  have term := (formed_iff.mp typed).2.2
  rw [← unpack_head _ _ _ value] at term
  have fields := (constructor_fields atSite member term).1
  have spine := ConstructorNames.typed op (registered_head formed.constants atSite member Γ) fields
  have adj := spine.adjustment
    (EmptyRootConversion.piConversionBoundary (rules P.root.entry) rfl LevelTower.headEq_symmetric)
    term.typing
  rw [fixed,subst] at adj
  exact rigid_adjustment rfl
    (EmptyRootConversion.churchRosser (rules P.root.entry) rfl LevelTower.headEq_symmetric)
    (x := .const c) rfl adj (.refl _)

private theorem slot_sort {p : Port} {op : ConstructorNames.Interpretation}
    {k : Fin op.before.arity} {c : DeclName} {v : Endpoint n} {Γ : Context n}
    {hs : List (Call P.root.judgments n)} {args : Assignment op.before.arity n}
    (formed : P.root.Formed) (read : p.field P.root.entry s = some ⟨op,k⟩)
    (fixed : op.before.result = .const c)
    (typed : Motion.AtPoint P.root ⟨n,Γ,hs,v⟩)
    (value : unpack op v.value = some args) :
    Conv Tower.rules.headEq (.const c) v.type Tower.rules.computation := by
  obtain ⟨view,atSite,member⟩ := Port.field_visible read
  exact column_sort formed atSite member fixed typed value

theorem one_sort (formed : P.root.Formed) (ok : fixedResults P)
    {X x Y y : P.State} (part : Parts i X x Y y) : SameFibre X Y := by
  obtain ⟨site,p,n,Γ,hs,a,b,m,Δ,ks,u,v,here,port,hX,hY,_,_,inside⟩ := part.written
  obtain ⟨op,j,left,right,read,l,r,_,_⟩ := Port.child_step.mp inside
  have chosen := List.all_eq_true.mp ok i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp here).choose)
  simp only [atPosition,here,port,read,bind,pure,Option.bind_some,Option.all_some] at chosen
  cases fixed : op.before.result <;> simp only [fixed] at chosen <;> try contradiction
  have hx : Motion.AtPoint P.root ⟨n,Γ,hs,a⟩ := hX ▸ X.property
  have hy : Motion.AtPoint P.root ⟨n,Γ,hs,b⟩ := hY ▸ Y.property
  exact (Program.sameFibre_iff hX hY).mpr (.trans _ _ _
    (.symm _ _ (slot_sort formed read fixed hx l)) (slot_sort formed read fixed hy r))

def separating (P : Program) :=
  P.services.all fun s => match s.types with
  | .projected _ l r => rigid l.type && rigid r.type && decide (l.type ≠ r.type)
  | _ => false

private theorem rigid_lift {t : Term 0} (ok : rigid t) :
    rigid (liftClosed t : Term n) := by
  have lift {k m : Nat} (x : Term k) (f : Ren k m) :
      rigid (rename f x) = rigid x := by
    induction x generalizing m <;> simp_all [rigid,rename]
  rw [liftClosed,lift]
  exact ok

private theorem projected_type {p : PortProjection} {e : Entry} {xs : List (Term n)} {v : Endpoint n}
    (present : p.apply e xs = some v) : v.type = liftClosed p.type := by
  unfold PortProjection.apply at present
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp present
  dsimp only at rest
  split at rest
  · split at rest <;> first | contradiction | (cases rest; rfl)
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; rfl

theorem service_step (ok : separating P) {q r : Query P.root}
    (used : P.child (.inr i) q = some r) (formed : Motion.Typed P.root r) :
    ∃ x y : P.State, observe r = .step x.val y.val ∧ ¬ SameFibre x y := by
  obtain ⟨s,here,active⟩ := Option.bind_eq_some_iff.mp used
  have test := List.all_eq_true.mp ok s (List.mem_of_getElem? here)
  cases spec : s.types with
  | projected ts l r =>
    simp only [spec,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨left,right⟩,diff⟩ := test
    obtain ⟨n,Γ,hs,g⟩ := q
    cases g with
    | judgment c =>
      cases one : l.apply P.root.entry (forward c.values) with
      | none => simp [Service.child,spec,one] at active
      | some a =>
        cases two : r.apply P.root.entry (forward c.values) with
        | none => simp [Service.child,spec,one,two] at active
        | some b =>
          simp [Service.child,spec,one,two,guard] at active
          split at active <;> try contradiction
          split at active <;> try contradiction
          cases active
          obtain ⟨ha,hb⟩ := (Motion.step_points P.root (x := ⟨n,Γ,hs,a⟩)
            (y := ⟨n,Γ,hs,b⟩) rfl).mp formed
          refine ⟨⟨_,ha⟩,⟨_,hb⟩,rfl,fun compatible => ?_⟩
          have eq := (Program.sameFibre_iff (P := P) (x := ⟨_,ha⟩)
            (y := ⟨_,hb⟩) rfl rfl).mp compatible
          rw [projected_type one,projected_type two] at eq
          have equal := rigid_equality (R := Tower.rules) rfl
            (EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric)
            (rigid_lift left) (rigid_lift right) (.conversion eq)
          have pulled := congrArg (subst (fun _ : Fin n => (.head (.sort Tower.zero) : Term 0))) equal
          exact diff (by simpa [TelescopeAbstraction.liftClosed_zero] using pulled)
    | _ => simp [Service.child] at active
  | _ => simp [spec] at test

#print axioms one_sort
#print axioms service_step

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
