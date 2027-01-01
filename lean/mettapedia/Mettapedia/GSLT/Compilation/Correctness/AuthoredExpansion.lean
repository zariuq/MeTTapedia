module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredEventSpan
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch

/-!
# Interpreting a constructor by a declared expression

The target may declare the image of an operation by an equation whose
right side is an expression in its arguments. For example, an operation
can become two applications of successor. The interpreter reads the
selected law in the emitted program, including any binding declarations
and conditional premises. A use names both an orientation and an answer.
No choice of normal form is assumed.

An expansion traverses the input once. Addresses refer to the unexpanded
term. The arguments of an operation are interpreted before its defining
equation fires. Missing or unsuccessful choices yield no expansion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion

open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Equivalent equivalentSetoid equivalent_fixed)
open ReferenceStep.EquationClosure (Instance Edge generate)
open DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation)
open ConditionalSearch (representatives representatives_exact outputs outputs_exact)
open ScopedPremiseCorrespondence.RequestInputs (translate)

structure Use where
  position : Nat
  orientation : Orientation := .forward
  round : Nat := 0
  choice : Nat := 0
  hints : List Pattern := []

section Reading

variable (env : Engine.RelationEnv) (l : LanguageDef.Source)

def read (u : Use) (d : Nat) (x : Pattern) : Option Pattern := do
  let code := ScopedContexts.compile env l
  let law ← code.laws[u.position]?
  (outputs code.image u.hints (representatives u.hints env l)
    u.round d x (law.atSide u.orientation))[u.choice]?

theorem at_equation {u : Use} {d : Nat} {x y : Pattern} :
    read env l u d x = some y ↔
      ∃ e, l.equations[u.position]? = some e ∧
        (outputs (translate .schematic env l) u.hints (representatives u.hints env l)
          u.round d x (EquationFirings.orient e u.orientation .schematic))[u.choice]? = some y := by
  simp only [read,ScopedContexts.compile,ConditionalClosure.compile,List.getElem?_map]
  cases l.equations[u.position]? <;> simp [EquationFirings.atSide_declareWith]

theorem selected {u : Use} {d : Nat} {x y : Pattern} (yes : read env l u d x = some y) :
    ∃ e, l.equations[u.position]? = some e ∧
      Instance .schematic env l (equivalentSetoid env l) e u.orientation d x y := by
  obtain ⟨e,atPos,hit⟩ := (at_equation env l).mp yes
  refine ⟨e,atPos,(ConditionalExecution.fires_iff (equivalentSetoid env l) env l
    .schematic e u.orientation d x y).mp ?_⟩
  exact (outputs_exact (representatives_exact u.hints env l)
    (translate .schematic env l) u.hints d x _).sound u.round _ (List.mem_of_getElem? hit)

/-- The selected occurrence is sufficient. The search does not need
another occurrence of the same equation or another orientation. -/
theorem realizable (pos : Nat) (dir : Orientation) (hints : List Pattern) (d : Nat)
    (x y : Pattern) :
    (∃ n i, read env l ⟨pos,dir,n,i,hints⟩ d x = some y) ↔
    ∃ e, l.equations[pos]? = some e ∧
      Instance .schematic env l (equivalentSetoid env l) e dir d x y := by
  constructor
  · rintro ⟨_,_,yes⟩
    exact selected env l yes
  · rintro ⟨e,atPos,h⟩
    obtain ⟨n,enough⟩ := (ConditionalSearch.instance_iff
      (representatives_exact hints env l) hints env l e dir d x y).mp h
    obtain ⟨i,hit⟩ := List.mem_iff_get.mp (enough n le_rfl)
    exact ⟨n,i.val,(at_equation env l).mpr
      ⟨e,atPos,List.getElem?_eq_some_iff.mpr ⟨i.isLt,hit⟩⟩⟩

theorem sound {u : Use} {d : Nat} {x y : Pattern} (yes : read env l u d x = some y) :
    Equivalent env l x y := by
  obtain ⟨e,atPos,hit⟩ := selected env l yes
  unfold Equivalent
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨e,List.mem_of_getElem? atPos,u.orientation,d,hit⟩))

variable (U : Setoid Pattern)

theorem under (c : OneHoleContext) {x y : Pattern} (p : (generate .schematic env l U).r x y) :
    (generate .schematic env l U).r (c.fill x) (c.fill y) := by
  change Relation.EqvGen (Edge .schematic env l U) _ _ at p
  induction p with
  | rel a b h =>
    cases h with
    | apply inner step =>
      rw [← OneHoleContext.fill_comp,← OneHoleContext.fill_comp]
      exact .rel _ _ (.apply _ step)
  | refl => exact .refl _
  | symm _ _ _ a => exact .symm _ _ a
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

private theorem each (node : List Pattern → Pattern)
    (context : List Pattern → List Pattern → OneHoleContext)
    (place : ∀ pre rest x, (context pre rest).fill x = node (pre ++ x::rest))
    {xs ys} (h : List.Forall₂ (generate .schematic env l U).r xs ys) (pre : List Pattern) :
    (generate .schematic env l U).r (node (pre ++ xs)) (node (pre ++ ys)) := by
  induction h generalizing pre with
  | nil => exact (generate .schematic env l U).iseqv.refl _
  | @cons x y xs ys same _ ih =>
    have front := under env l U (context pre xs) same
    rw [place,place] at front
    exact (generate .schematic env l U).iseqv.trans front
      (by simpa only [List.append_assoc,List.singleton_append] using! ih (pre ++ [y]))

theorem fill (c : OneHoleContext) {x y : Pattern} (p : Equivalent env l x y) :
    Equivalent env l (c.fill x) (c.fill y) := by
  have action := @under env l (equivalentSetoid env l) c x y
  rw [equivalent_fixed] at action
  exact action p

end Reading

/-- A decision may depend on the written child address, the actual
scope and all the interpreted operands. Returning none retains the
operation with its interpreted operands. -/
abbrev Plan := List Nat → Nat → String → List Pattern → Option Use

variable (env : Engine.RelationEnv) (l : LanguageDef.Source) (plan : Plan)

mutual
def expand (path : List Nat) (depth : Nat) : Pattern → Option Pattern
  | .fvar x => some (.fvar x)
  | .bvar i => some (.bvar i)
  | .apply op args => do
    let fields ← children path depth 0 args
    match plan path depth op fields with
    | none => some (.apply op fields)
    | some u => read env l u depth (.apply op fields)
  | .lambda name t => (expand (path ++ [0]) (depth+1) t).map (.lambda name)
  | .multiLambda n names t => (expand (path ++ [0]) (depth+n) t).map (.multiLambda n names)
  | .subst t u => do
    let body ← expand (path ++ [0]) (depth+1) t
    let arg ← expand (path ++ [1]) depth u
    return .subst body arg
  | .collection k xs tail => (children path depth 0 xs).map fun ys => .collection k ys tail
termination_by structural x => x

def children (path : List Nat) (depth i : Nat) : List Pattern → Option (List Pattern)
  | [] => some []
  | x::xs => do
    let y ← expand (path ++ [i]) depth x
    let ys ← children path depth (i+1) xs
    return y::ys
termination_by structural xs => xs
end

section Lifting

/-- It suffices to account for the selected outer applications.
All inner changes then follow from ordinary congruence. -/
def Justified (U : Setoid Pattern) := ∀ path d op xs u y, plan path d op xs = some u →
      read env l u d (.apply op xs) = some y →
        (generate .schematic env l U).r (.apply op xs) y

variable (U : Setoid Pattern)

mutual
theorem lift_term (legal : Justified env l plan U) (path : List Nat) (d : Nat) : ∀ x {y},
    expand env l plan path d x = some y → (generate .schematic env l U).r x y
  | .fvar _,_,h | .bvar _,_,h => by cases h; exact (generate .schematic env l U).iseqv.refl _
  | .lambda _ t,_,h => by
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp h
    exact under env l U (.lambda _ .hole) (lift_term legal _ _ t p)
  | .multiLambda _ _ t,_,h => by
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp h
    exact under env l U (.multiLambda _ _ .hole) (lift_term legal _ _ t p)
  | .subst t u,_,h => by
    simp only [expand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨body,p,arg,q,rfl⟩ := h
    exact (generate .schematic env l U).iseqv.trans
      (under env l U (.substBody .hole u) (lift_term legal _ _ t p))
      (under env l U (.substReplacement body .hole) (lift_term legal _ _ u q))
  | .apply op xs,_,h => by
    obtain ⟨fields,p,chosen⟩ := Option.bind_eq_some_iff.mp h
    have mapped := each env l U (.apply op) (fun pre rest => .apply op pre .hole rest)
      (fun _ _ _ => rfl) (lift_fields legal _ _ _ xs p) []
    refine (generate .schematic env l U).iseqv.trans mapped ?_
    cases site : plan path d op fields with
    | none => rw [site] at chosen; cases chosen; exact (generate .schematic env l U).iseqv.refl _
    | some u => rw [site] at chosen; exact legal _ _ _ _ _ _ site chosen
  | .collection k xs tail,_,h => by
    obtain ⟨fields,p,rfl⟩ := Option.map_eq_some_iff.mp h
    exact each env l U (fun zs => .collection k zs tail)
      (fun pre rest => .collection k pre .hole rest tail)
      (fun _ _ _ => rfl) (lift_fields legal _ _ _ xs p) []
termination_by structural x _ _ => x

theorem lift_fields (legal : Justified env l plan U) (path : List Nat) (d i : Nat) : ∀ xs {ys},
    children env l plan path d i xs = some ys → List.Forall₂ (generate .schematic env l U).r xs ys
  | [],_,h => by cases h; exact .nil
  | x::xs,_,h => by
    simp only [children,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨y,p,ys,q,rfl⟩ := h
    exact .cons (lift_term legal _ _ x p) (lift_fields legal _ _ _ xs q)
termination_by structural xs _ _ => xs
end

end Lifting

theorem equivalent (path : List Nat) (d : Nat) (x : Pattern) {y}
    (p : expand env l plan path d x = some y) : Equivalent env l x y := by
  have claim := lift_term env l plan (equivalentSetoid env l)
  unfold Justified at claim
  rw [equivalent_fixed] at claim
  exact claim (fun _ _ _ _ _ _ _ ok => sound env l ok) path d x p

theorem fields_equivalent (path : List Nat) (d i : Nat) (xs : List Pattern) {ys}
    (p : children env l plan path d i xs = some ys) : List.Forall₂ (Equivalent env l) xs ys := by
  have claim := lift_fields env l plan (equivalentSetoid env l)
  unfold Justified at claim
  rw [equivalent_fixed] at claim
  exact claim (fun _ _ _ _ _ _ _ ok => sound env l ok) path d i xs p

#print axioms realizable
#print axioms equivalent

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion
