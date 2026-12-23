module

public import Mettapedia.Validation.Lean.PeTTa.Readback

/-!
# Simultaneous substitution implemented by the PeTTa traversal

Substituends have no loose bound indices but may mention locals.
Reading the same local at depth d therefore implements a lift by d
in the mathematical syntax. This accounts both for variables replaced
by arguments and for variables outside the substituted block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Mettapedia.Languages.Lean.Spec (Expr)

variable {h j : Heap} {Γ : Scope.Context} {d : Nat} {x y : Tree} {e : Expr}
  {p : Program} {s t : State} {args : List Tree} {σ : List Expr}

theorem Meaning.opened (source : Meaning h Γ (d + σ.length) x e)
    (arguments : List.Forall₂ (Meaning h Γ 0) args σ)
    (result : x.opened args d = some y) :
    Meaning h Γ d y (e.substAll σ 0 d) := by
  generalize cut : d + σ.length = depth at source
  induction source generalizing d y with
  | @bound depth i lt =>
    rw [Tree.opened] at result
    rw [Expr.substAll_bvar]
    by_cases inside : i < d
    · rw [ite_eq_left inside] at result ⊢
      cases result
      exact .bound inside
    rw [ite_eq_right inside] at result ⊢
    have inRange : i-d < σ.length := by omega
    have hasArg : i-d < args.length := by rwa [arguments.length_eq]
    have meaning := arguments.get hasArg inRange
    rw [List.getElem?_eq_getElem hasArg] at result
    cases result
    rw [List.getElem?_eq_getElem inRange, Option.map_some,Option.getD_some]
    simpa only [zero_add,List.get_eq_getElem] using meaning.lift d
  | @free depth i level id a here ref =>
    cases result
    rw [Expr.substAll_bvar,ite_eq_right (by omega : ¬ depth + i < d),
      List.getElem?_eq_none (by omega : σ.length ≤ depth + i - d),
      Option.map_none,Option.getD_none,show depth+i-σ.length+0 = d+i by omega]
    exact .free here ref
  | sort => cases result; exact .sort
  | const known => cases result; exact .const known
  | nat => cases result; exact .nat
  | str => cases result; exact .str
  | app _ _ left right | lam _ _ left right | pi _ _ left right =>
    simp only [Tree.opened,Branch.under,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at result
    obtain ⟨_,l,_,r,rfl⟩ := result
    first
    | exact .app (left l cut) (right r cut)
    | exact .lam (left l cut) (right r (by omega))
    | exact .pi (left l cut) (right r (by omega))
  | letE _ _ _ a v b =>
    simp only [Tree.opened,Branch.under,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at result
    obtain ⟨_,⟨_,l,_,r,rfl⟩,_,body,rfl⟩ := result
    exact .letE (a l cut) (v r cut) (b body (by omega))
  | proj known _ arg =>
    simp only [Tree.opened,Branch.under,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at result
    obtain ⟨_,rfl,_,a,rfl⟩ := result
    exact .proj known (arg a cut)

/-- A proof-line reference interpreted in the common heap. -/
def Denotes (h : Heap) (Γ : Scope.Context) (d : Nat) (ref : Atom) (e : Expr) : Prop :=
  ∃ (i : Nat) (x : Tree), ref = number i ∧ Read h.nodes i x ∧ Meaning h Γ d x e

variable {ref value : Atom} {refs : List Atom} {law : ImageLaw}

theorem Denotes.stays (known : Denotes h Γ d ref e) (grow : Growth p law s h t j) :
    Denotes j Γ d ref e := by
  obtain ⟨i,x,rfl,read,meaning⟩ := known
  exact ⟨_,_,rfl,read.more grow.nodes,meaning.stays grow⟩

theorem Denotes.closed (known : Denotes h Γ d ref e) : e.ClosedN (d + Γ.length) := by
  obtain ⟨_,_,_,_,meaning⟩ := known
  exact meaning.scoped.2

theorem Denotes.arguments (known : List.Forall₂ (Denotes h Γ d) refs σ) :
    ∃ xs : Opening.Args, refs = Opening.refs xs ∧ Opening.Present h.nodes xs ∧
      List.Forall₂ (Meaning h Γ d) (Opening.values xs) σ := by
  induction known with
  | nil => exact ⟨[],rfl,by simp [Opening.Present],.nil⟩
  | cons first _ ih =>
    obtain ⟨xs,rfl,present,meanings⟩ := ih
    obtain ⟨i,x,rfl,seen,meaning⟩ := first
    refine ⟨(i,x)::xs,rfl,?_,.cons meaning meanings⟩
    intro entry found
    rcases List.mem_cons.mp found with rfl | earlier
    · exact seen
    · exact present _ earlier

/-- A successful call to the actual opening function returns a reference
to simultaneous substitution. The final state still admits the same
conclusion about future image hits. -/
theorem Opening.Code.sound (code : Opening.Code p) (memory : Memory p Terms.substitution s h)
    (source : Denotes h Γ σ.length ref e) (inputs : List.Forall₂ (Denotes h Γ 0) refs σ)
    (run : Invokes p s "kernel:open" [ref,.expression refs] t [value]) :
    ∃ j, Growth p Terms.substitution s h t j ∧ Denotes j Γ 0 value (e.substAll σ 0 0) := by
  obtain ⟨i,x,rfl,seen,meaning⟩ := source
  obtain ⟨xs,rfl,present,arguments⟩ := Denotes.arguments inputs
  obtain ⟨j,grow,k,y,rfl,computed,read⟩ := code.run memory present seen run
  have actual := Meaning.opened (d := 0) (by rwa [Nat.zero_add] : Meaning h Γ (0+σ.length) x e)
    arguments computed
  exact ⟨_,grow,k,y,rfl,read,actual.stays grow⟩

theorem Opening.Code.instantiate (code : Opening.Code p) (memory : Memory p Terms.substitution s h)
    {arg : Atom} {a : Expr} (source : Denotes h Γ 1 ref e) (input : Denotes h Γ 0 arg a)
    (run : Invokes p s "kernel:open" [ref,.expression [arg]] t [value]) :
    ∃ j, Growth p Terms.substitution s h t j ∧ Denotes j Γ 0 value (e.inst a 0) := by
  have result := code.sound memory (σ := [a]) source (.cons input .nil) run
  simpa only [Expr.substAll_cons,Expr.substAll_nil,Expr.liftN_zero] using result

end Terms

end Mettapedia.Validation.Lean.PeTTa
