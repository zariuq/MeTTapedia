module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Articles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorLookup
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Lean expressions in the authored logic

The terms of a declaration can be read under an arbitrary binding
context before one chooses an algorithm for checking declarations.
The same representation serves returned indices, dependent
projections and the ordinary rules for constants. A local variable
outside the context makes the entire reading fail.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace UnseenValues

/-! ## Schemes and values as terms -/

/-- The operation of the logic with this name. -/
scoped macro "operation% " name:str : term =>
  `((⟨evaluated% (operationNames.idxOf $name), by decide +kernel⟩ : Fin ConstructorLookup.count))

/-- The judgment of the logic with this name. -/
scoped macro "judgment% " name:str : term =>
  `((⟨evaluated% (judgmentNames.idxOf $name), by decide +kernel⟩ : Fin LogicRange.judgmentCount))

theorem expr_arity : H "Expr" = some 0 := by decide +kernel
theorem level_arity : H "Level" = some 0 := by decide +kernel
theorem head_arity : H "Head" = some 0 := by decide +kernel
theorem value_arity : H "Value" = some 0 := by decide +kernel

variable {U : Type}

/-- The expressions. -/
abbrev expr : Ty H U := .con "Expr" [] expr_arity
/-- The universe levels. -/
abbrev level : Ty H U := .con "Level" [] level_arity
/-- What a constant is known by: a declared name at levels, or a part of an inductive type. -/
abbrev head : Ty H U := .con "Head" [] head_arity
/-- The values of constants. -/
abbrev value : Ty H U := .con "Value" [] value_arity

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

section
variable (τ : Parameter [] → Ty H U)

def sayingAt (A : T F Γ expr) (V : T F Γ value) : T F Γ scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Says"), τ⟩, rfl⟩) (.cons A (.cons V .nil))
def forLevelsAt (S : T F (level :: Γ) scheme) : T F Γ scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "ForLevels"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([level], scheme)] Γ from .cons S .nil)
def assumedAt : T F Γ value := .op (.inl ⟨.declared ⟨.inl (operation% "Assumed"), τ⟩, rfl⟩) .nil
def definedAt (v : T F Γ expr) : T F Γ value :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Defined"), τ⟩, rfl⟩) (.cons v .nil)
def provedAt (v : T F Γ expr) : T F Γ value :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Proved"), τ⟩, rfl⟩) (.cons v .nil)
def hiddenAt (v : T F Γ expr) : T F Γ value :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Hidden"), τ⟩, rfl⟩) (.cons v .nil)
def primitiveAt : T F Γ value := .op (.inl ⟨.declared ⟨.inl (operation% "Primitive"), τ⟩, rfl⟩) .nil
def declaredAt (c : T F Γ name) : T F Γ head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Declared"), τ⟩, rfl⟩) (.cons c .nil)
def atLevelAt (h : T F Γ head) (l : T F Γ level) : T F Γ head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "AtLevel"), τ⟩, rfl⟩) (.cons h (.cons l .nil))
def constAt (h : T F Γ head) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Const"), τ⟩, rfl⟩) (.cons h .nil)

def saysAt (h : T F Γ head) (S : T F Γ scheme) : J F Γ :=
  ⟨⟨.inl (judgment% "says"), τ⟩, .cons h (.cons S .nil)⟩
def sameHeadAt (h k : T F Γ head) : J F Γ := ⟨⟨.inl (judgment% "same"), τ⟩, .cons h (.cons k .nil)⟩
def convertAt (a b A : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (judgment% "eq"), τ⟩, .cons a (.cons b (.cons A .nil))⟩
def sameLevelAt (l m : T F Γ level) : J F Γ := ⟨⟨.inl (judgment% "level"), τ⟩, .cons l (.cons m .nil)⟩
end

/-- `Says A V`: the constant has the type `A` and the value `V`. -/
abbrev saying (A : T F Γ expr) (V : T F Γ value) : T F Γ scheme := sayingAt noSorts A V
/-- `ForLevels ^u. S`: the scheme `S` for every level `u`. -/
abbrev forLevels (S : T F (level :: Γ) scheme) : T F Γ scheme := forLevelsAt noSorts S
/-- `Assumed`: the constant is an axiom. -/
abbrev assumed : T F Γ value := assumedAt noSorts
/-- `Defined v`: the constant is defined by `v`. -/
abbrev defined (v : T F Γ expr) : T F Γ value := definedAt noSorts v
/-- `Proved v`: the constant is a theorem with the proof `v`. -/
abbrev proved (v : T F Γ expr) : T F Γ value := provedAt noSorts v
/-- `Hidden v`: the constant is opaque. -/
abbrev hidden (v : T F Γ expr) : T F Γ value := hiddenAt noSorts v
/-- `Primitive`: the constant belongs to an inductive type or to a quotient. -/
abbrev primitive : T F Γ value := primitiveAt noSorts
/-- `Declared c`. -/
abbrev declared (c : T F Γ name) : T F Γ head := declaredAt noSorts c
/-- `AtLevel h l`. -/
abbrev atLevel (h : T F Γ head) (l : T F Γ level) : T F Γ head := atLevelAt noSorts h l
/-- `Const h`: the constant as an expression. -/
abbrev const (h : T F Γ head) : T F Γ expr := constAt noSorts h

/-- `says(h, S)`: `h` is known by the scheme `S`. -/
abbrev headSays (h : T F Γ head) (S : T F Γ scheme) : J F Γ := saysAt noSorts h S
/-- `same(h, k)`: `h` and `k` are the same up to equal levels. -/
abbrev sameHead (h k : T F Γ head) : J F Γ := sameHeadAt noSorts h k
/-- `a ≡ b : A`. -/
abbrev convert (a b A : T F Γ expr) : J F Γ := convertAt noSorts a b A
/-- `l ≈ m`. -/
abbrev sameLevel (l m : T F Γ level) : J F Γ := sameLevelAt noSorts l m

section
variable (τ : Parameter [] → Ty H U)
def zeroAt : T F Γ level := .op (.inl ⟨.declared ⟨.inl (operation% "lean:zero"), τ⟩, rfl⟩) .nil
def sortAt (l : T F Γ level) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:sort"), τ⟩, rfl⟩) (.cons l .nil)
end

/-- `lean:sort(lean:zero)`: the type of propositions. -/
abbrev prop : T F Γ expr := sortAt noSorts (zeroAt noSorts)


end UnseenValues

open UnseenValues (expr level)
open scoped UnseenValues

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

namespace Elimination

/-- Transport a term below a fresh expression binder. -/
abbrev under {s : Ty H V} (t : T B Ω s) : T B (expr :: Ω) s :=
  weaken (S := ParametricSource.ParameterTerms Terms B) t

end Elimination

/-! ## Products, levels and field positions -/

open ConstructorLookup (pos)

noncomputable section

def Returned.fieldAt (τ : Parameter [] → Ty H V) (a : T B Ω expr) (b : T B (expr :: Ω) expr) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:pi"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms B) [([],expr),([expr],expr)] Ω from
      .cons a (.cons b .nil))

def FieldLevels.supAt (τ : Parameter [] → Ty H V) (l m : T B Ω level) : T B Ω level :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:max"), τ⟩, rfl⟩) (.cons l (.cons m .nil))

abbrev FieldLevels.sup (u l : T B Ω level) := FieldLevels.supAt noSorts u l

def InductiveAdmission.firstAt (τ : Parameter [] → Ty H V) : T B Ω pos := .op (.inl ⟨.declared ⟨.inl (operation% "First"),τ⟩,rfl⟩) .nil

def CopiedConstructors.nextAt (τ : Parameter [] → Ty H V) (k : T B Ω pos) : T B Ω pos :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Next"),τ⟩,rfl⟩) (.cons k .nil)

end

namespace AppliedFamily

noncomputable section

def appAt (τ : Parameter [] → Ty H V) (f i : T B Ω expr) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:app"), τ⟩, rfl⟩) (.cons f (.cons i .nil))

def field (a : T B Ω expr) (b : T B (expr :: Ω) expr) := Returned.fieldAt noSorts a b

end

end AppliedFamily

namespace FieldIndices

set_option smartUnfolding false

open Elimination (under)
open AppliedFamily (field appAt)
open ConstructorLookup (pos first following)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean

theorem lit_arity : H "Literal" = some 0 := by decide +kernel
abbrev lit {V : Type} : Ty H V := .con "Literal" [] lit_arity

/-- External names, levels and literals are supplied by their own
representations. A projection identifies both its block and its member. -/
structure Scope (B : Frame (Constructor.signature Terms V)) (Ω : List (Ty H V)) where
  localAt : Nat → Option (T B Ω expr)
  universeAt : VLevel → T B Ω level
  constantAt : Lean.Name → List VLevel → T B Ω UnseenValues.head
  recordAt : Lean.Name → T B Ω Articles.name × T B Ω pos
  literalAt : Lean.Literal → T B Ω lit

namespace Scope

noncomputable section

def push (env : Scope B Ω) : Scope B (expr :: Ω) where
  localAt
    | 0 => some (.var .zero)
    | i+1 => (env.localAt i).map (fun e => under e)
  universeAt l := under (env.universeAt l)
  constantAt c us := under (env.constantAt c us)
  recordAt c := (under (env.recordAt c).1,under (env.recordAt c).2)
  literalAt l := under (env.literalAt l)

def lam (a : T B Ω expr) (b : T B (expr :: Ω) expr) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:lam"), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms B) [([],expr),([expr],expr)] Ω from
      .cons a (.cons b .nil))

def bind (a v : T B Ω expr) (b : T B (expr :: Ω) expr) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:let"), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms B) [([],expr),([],expr),([expr],expr)] Ω from
      .cons v (.cons a (.cons b .nil)))

def literal (l : T B Ω lit) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:lit"), noSorts⟩, rfl⟩) (.cons l .nil)

def position : Nat → T B Ω pos
  | 0 => first
  | n+1 => following (position n)

def project (owner : T B Ω Articles.name × T B Ω pos) (n : Nat) (e : T B Ω expr) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Field"), noSorts⟩, rfl⟩)
    (.cons owner.1 (.cons owner.2 (.cons (position n) (.cons e .nil))))

/-- Structural representation of an expression. An unbound
variable aborts the entire representation, including under a function. -/
def write : {Γ : List (Ty H V)} → Scope B Γ → Spec.Expr → Option (T B Γ expr)
  | _,env,.bvar i => env.localAt i
  | _,env,.sort u => some (UnseenValues.sortAt noSorts (env.universeAt u))
  | _,env,.const c us => some (UnseenValues.const (env.constantAt c us))
  | _,env,.lit l => some (literal (env.literalAt l))
  | _,env,.app f a => do return appAt noSorts (← write env f) (← write env a)
  | _,env,.lam a b => do return lam (← write env a) (← write env.push b)
  | _,env,.forallE a b => do return field (← write env a) (← write env.push b)
  | _,env,.letE a v b => do return bind (← write env a) (← write env v) (← write env.push b)
  | _,env,.proj c n e => do return project (env.recordAt c) n (← write env e)

end

end Scope

namespace Scope

def Names (env : Scope B Ω) (x : Var Ω expr) (n : Nat) : Prop :=
  ∀ i, env.localAt i = some (.var x) ↔ i = n

private theorem fresh {S : Mettapedia.OSLF.Binding.Signature} {Γ : Ctx S} {s : S.Srt}
    (i : Term S Γ s) : (weaken i : Term S (s :: Γ) s) ≠ .var .zero := by
  intro eq
  cases i <;> cases eq

private theorem previous {S : Mettapedia.OSLF.Binding.Signature} {Γ : Ctx S} {s : S.Srt}
    (i : Term S Γ s) (x : Var Γ s) :
    (weaken i : Term S (s :: Γ) s) = .var (.succ x) ↔ i = .var x := by
  constructor
  · intro eq
    cases i <;> cases eq
    rfl
  · rintro rfl
    rfl

theorem newest (env : Scope B Ω) : env.push.Names .zero 0 := by
  intro i
  cases i with
  | zero => exact iff_of_true rfl rfl
  | succ i =>
    change Option.map (fun e => under e) (env.localAt i) = some (.var .zero) ↔ _
    cases env.localAt i with
    | none => exact iff_of_false (by nofun) (by nofun)
    | some e =>
      exact iff_of_false (fun eq => fresh (S := ParametricSource.ParameterTerms Terms B) e (Option.some.inj eq))
        (by nofun)

theorem later {env : Scope B Ω} {x : Var Ω expr} {n : Nat} (name : env.Names x n) :
    env.push.Names (.succ x) (n+1) := by
  intro i
  cases i with
  | zero => exact iff_of_false (by nofun) (by nofun)
  | succ i =>
    change Option.map (fun e => under e) (env.localAt i) = some (.var (.succ x)) ↔ _
    rw [Nat.succ_inj,← name i]
    cases env.localAt i with
    | none => exact iff_of_false (by nofun) (by nofun)
    | some e =>
      simpa only [Option.map_some,Option.some.injEq] using
        previous (S := ParametricSource.ParameterTerms Terms B) e x

end Scope

namespace Scope

variable {env : Scope B Ω} {x : Var Ω expr} {n : Nat}

theorem variable_iff (name : env.Names x n) (e : Spec.Expr) :
    env.write e = some (.var x) ↔ e = .bvar n := by
  cases e with
  | bvar i => rw [write,name i,Spec.Expr.bvar.injEq]
  | sort | const | lit => rw [write]; exact iff_of_false (by nofun) (by nofun)
  | app f a =>
    rw [write]
    cases env.write f <;> cases env.write a <;> exact iff_of_false (by nofun) (by nofun)
  | lam a b | forallE a b =>
    rw [write]
    cases env.write a <;> cases env.push.write b <;> exact iff_of_false (by nofun) (by nofun)
  | letE a v b =>
    rw [write]
    cases env.write a <;> cases env.write v <;> cases env.push.write b <;>
      exact iff_of_false (by nofun) (by nofun)
  | proj c i a =>
    rw [write]
    cases env.write a <;> exact iff_of_false (by nofun) (by nofun)

theorem member_iff (name : env.Names x n) {is : List Spec.Expr} {js : List (T B Ω expr)}
    (render : List.Forall₂ (fun e t => env.write e = some t) is js) :
    (.var x : T B Ω expr) ∈ js ↔ Spec.Expr.bvar n ∈ is := by
  induction render with
  | nil => simp
  | @cons i j is js first rest ih =>
    rw [List.mem_cons,List.mem_cons,ih]
    refine or_congr ?_ Iff.rfl
    rw [eq_comm (a := Spec.Expr.bvar n),← variable_iff name i,first,Option.some.injEq]
    exact eq_comm

theorem no_capture (env : Scope B Ω) :
    env.push.push.write (.bvar 1) = some (.var (.succ .zero)) ∧
    env.push.push.write (.bvar 1) ≠ some (.var .zero) ∧
    env.push.write (.app (.bvar 0) (.bvar 0)) ≠ some (.var .zero) := by
  exact ⟨(variable_iff (later (newest env)) _).mpr rfl,
    (fun eq => by cases (variable_iff (newest env.push) (.bvar 1)).mp eq),
    (fun eq => by cases (variable_iff (newest env) (.app (.bvar 0) (.bvar 0))).mp eq)⟩

end Scope

end FieldIndices

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
