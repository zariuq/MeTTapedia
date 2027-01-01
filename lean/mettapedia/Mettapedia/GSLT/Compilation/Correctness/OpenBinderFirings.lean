module

public import Mettapedia.GSLT.Compilation.Correctness.OpenEventDerivations
public import Mettapedia.GSLT.Compilation.Correctness.SelectedRootImages

/-!
# An open proof through a binding field

An occurrence of the rule with premise S → U captures S under the
abstraction. Its result binds U at that same depth. Substitution acts on
the ambient context of a request, independently of the displayed binder
name. The rule takes one step for exactly the child witness supplied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.BindingField

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open EngineCoded.Schematic.Uniform
open Conversion (Claim rules dataOf)
open Substitution (liftBVars liftBVars_zero)

structure Schema where
  label : String
  op : String
  types : List (String × TypeExpr)
  index : Nat

def condition := Premise.congruence (.fvar "S") (.fvar "U")
def initial (x : Pattern) : Bindings := [("S",x)]
def output (y : Pattern) : Bindings := [("U",y)]
def final (x y : Pattern) : Bindings := [("U",y),("S",x)]
def answer (x y : Pattern) (w : Witness) :=
  Witness.premiseStep w y (output y) (final x y)

namespace Schema

variable (b : Schema) {E : Engine.RelationEnv} {L : LanguageDef.Source}

def wrap (x : Pattern) (display : Option String := none) :=
  Pattern.apply b.op [.lambda display x]

def written : RewriteRule :=
  ⟨b.label,b.types,[condition],b.wrap (.fvar "S"),b.wrap (.fvar "U"),none⟩

abbrev frame := Inputs.schematic.start b.written

def proof (x y : Pattern) (w : Witness) :=
  Witness.rule b.index (initial x) [answer x y w]

theorem depth : Inputs.schematic.level b.frame condition = 1 := by
  rfl

theorem head (x : Pattern) (display : Option String) :
    Inputs.schematic.matchLeft b.written (b.wrap x display) = [initial x] := by
  change (if b.op == b.op && ([Pattern.lambda none (.fvar "S")].length ==
      [Pattern.lambda display x].length) then _ else _) = _
  rw [beq_self_eq_true]
  change [[("S",liftBVars 0 0 x)]] = _
  rw [liftBVars_zero]
  rfl

theorem reduct (x y : Pattern) :
    ruleReduct? b.written (final x y) .schematic = some (b.wrap y) := by
  change some (b.wrap (liftBVars 0 0 y)) = _
  rw [liftBVars_zero]

theorem request (x y : Pattern) :
    Inputs.schematic.request? b.frame (initial x) 1 (.fvar "S") (final x y) = some x := by
  change some (liftBVars 0 0 x) = _
  rw [liftBVars_zero]

theorem matched (x y : Pattern) :
    Inputs.schematic.outputs b.frame 1 (.fvar "U") y
      (Inputs.schematic.enter? (initial x) (.fvar "S") (final x y)) = [output y] := by
  change [[("U",liftBVars 0 0 y)]] = _
  rw [liftBVars_zero]
  rfl

theorem resolved (x y : Pattern) :
    Inputs.schematic.resolve? (initial x) (.fvar "S") (output y) (final x y) =
      some (final x y) := by
  rfl

variable (declared : L.rewrites[b.index]? = some b.written)
include declared

/-- Exact admission with the actual step checked under the binder.
No decision procedure for the child relation is needed. -/
theorem valid (x y : Pattern) (d : Witness) (display : Option String) :
    StepValid E L (b.wrap x display) (b.proof x y d) (b.wrap y) ↔ StepValid E L x d y := by
  constructor
  · intro h
    cases h with
    | rule atRule _ ps =>
      cases Option.some.inj (atRule.symm.trans declared)
      cases ps with
      | cons first =>
        cases first with
        | step read sent taken =>
          have actual : stepEndpoints condition = some (.fvar "S",.fvar "U") := rfl
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans actual))
          rw [b.depth,b.request] at sent
          cases Option.some.inj sent
          exact taken
  · intro step
    refine .rule (final := final x y) declared (by rw [b.head]; exact List.mem_singleton_self _)
      (.cons ?_ (.nil _)) (b.reduct x y)
    exact .step (source := .fvar "S") (target := .fvar "U") rfl (b.request x y) step
      (by rw [b.depth,b.matched];exact List.mem_singleton_self _) (resolved _ _)

theorem check (x y : Pattern) (d : Witness) (display : Option String) :
    checkStep E L (b.wrap x display) (b.proof x y d) = some (b.wrap y) ↔
      checkStep E L x d = some y := by
  rw [checkStep_eq_some_iff,checkStep_eq_some_iff,b.valid declared]

/-- The uniform lifting of a proof in an arbitrary caller telescope.
The root, request, supplied proof and result share one parameter. -/
theorem liftAround {D : Type} {Γ : List (D → Claim)}
    (x a c y : D → Pattern) (w : D → Witness) (display : Option String)
    (left : Open E L Γ (fun σ => .conv (x σ) (a σ)))
    (child : Open E L Γ (fun σ => .step (a σ) (w σ) (c σ)))
    (right : Open E L Γ (fun σ => .conv (c σ) (y σ))) :
    Open E L Γ (fun σ => .step (b.wrap (x σ) display) (b.proof (x σ) (y σ) (w σ))
      (b.wrap (y σ))) := by
  refine Open.rule (fun σ => b.wrap (x σ) display) (fun σ => b.wrap (y σ))
    (fun σ => b.proof (x σ) (y σ) (w σ)) (fun σ => final (x σ) (y σ))
    (fun σ => .premises b.frame (initial (x σ)) [condition] [answer (x σ) (y σ) (w σ)]
      (final (x σ) (y σ))) ?_ ?_
  · intro σ
    have head : initial (x σ) ∈ Inputs.schematic.matchLeft b.written (b.wrap (x σ) display) := by
      rw [b.head]
      exact List.mem_singleton_self _
    simp only [rules,Conversion.stepRule,proof,Conversion.witnessRule,dataOf,declared,
      Conversion.listed_iff.mpr head,b.reduct,decide_true,Bool.and_self,ite_true]
    rfl
  refine Open.cons (fun _ => b.frame) (fun σ => initial (x σ))
    (fun σ => final (x σ) (y σ)) (fun σ => final (x σ) (y σ))
    (fun _ => condition) (fun _ => []) (fun σ => answer (x σ) (y σ) (w σ))
    (fun _ => []) ?_ (Open.nil (fun _ => Inputs.schematic.next b.frame)
      (fun σ => final (x σ) (y σ)))
  refine Open.premise _ x a c y y w ?_ left child right (Open.refl _)
  intro σ
  have read : stepEndpoints condition = some (.fvar "S",.fvar "U") := rfl
  have found : Conversion.listed (output (y σ)) [output (y σ)] = true :=
    Conversion.listed_iff.mpr (List.mem_singleton_self _)
  simp only [rules,Conversion.premiseStepRule,answer,Conversion.witnessStep,read,b.depth,
    b.request,b.matched,found,decide_eq_true (Schema.resolved (x σ) (y σ)),decide_true,Bool.and_self,ite_true]

theorem lift {D : Type} {Γ : List (D → Claim)}
    (x y : D → Pattern) (w : D → Witness) (display : Option String)
    (child : Open E L Γ (fun σ => .step (x σ) (w σ) (y σ))) :
    Open E L Γ (fun σ => .step (b.wrap (x σ) display) (b.proof (x σ) (y σ) (w σ))
      (b.wrap (y σ))) :=
  b.liftAround declared x x y y w display (Open.refl _) child (Open.refl _)

omit declared in
theorem substitutes {n m : Nat} (t : Pattern) (σ : Context n m) (display : Option String) :
    under 0 (b.wrap t display) σ = b.wrap (under 1 t σ) display := by
  simp [under,wrap,ContextSubstitution.substitute]

/-- At each ambient assignment use the exact derivation in the first
local slot. The expression under the binder uses the lifted assignment.
The derivation does not assume the conclusion for any instance. -/
theorem image {n m : Nat} (s t : Pattern) (w : Context n m → Witness)
    (display : Option String) :
    Open E L [fun σ : Context n m => .step (under 1 s σ) (w σ) (under 1 t σ)]
      (fun σ => .step (under 0 (b.wrap s display) σ)
        (b.proof (under 1 s σ) (under 1 t σ) (w σ)) (under 0 (b.wrap t) σ)) := by
  simp only [b.substitutes]
  exact b.lift declared (under 1 s) (under 1 t) w display
    (Open.caller (Γ := [fun σ : Context n m => .step (under 1 s σ) (w σ) (under 1 t σ)])
      ⟨0,Nat.zero_lt_succ _⟩)

theorem specialize {n m : Nat} (s t : Pattern)
    (left : s.isWellScopedAt (n+1)) (right : t.isWellScopedAt (n+1))
    (w : Context n m → Witness) (display : Option String) (σ : Context n m)
    (child : StepValid E L (under 1 s σ) (w σ) (under 1 t σ) (declaredBoundaryPolicy E L)) :
    (under 0 (b.wrap s display) σ).isWellScopedAt m ∧
    (under 0 (b.wrap t) σ).isWellScopedAt m ∧
    StepValid E L (under 0 (b.wrap s display) σ)
      (b.proof (under 1 s σ) (under 1 t σ) (w σ)) (under 0 (b.wrap t) σ)
      (declaredBoundaryPolicy E L) := by
  refine ⟨?_,?_,?_⟩
  · rw [b.substitutes]
    simp [wrap,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,(local_binders 1 σ left).1]
  · rw [b.substitutes]
    simp [wrap,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,(local_binders 1 σ right).1]
  · apply (b.image declared s t w display).holds σ
    intro i
    match i with
    | ⟨0,_⟩ => exact child

#print axioms valid
#print axioms specialize
#print axioms image

end Schema

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.BindingField
