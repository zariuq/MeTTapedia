module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Spine
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionK
public import Mettapedia.Languages.Lean.Spec.Versions.RecursorObservation
public import Mettapedia.Languages.Lean.Spec.Versions.ConversionReuse
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory

/-! # Conversion under release-specific permissions

The legacy reader works over its selected equations. In a revised
environment, the unrestricted extended search is not an admission
procedure. Use the common fragment for an executable leaf and retain
the revised judgments on every other premise until the root. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


open Mettapedia.Languages.Lean.Spec.Revision
open Lean4Lean (VLevel)
open Value

namespace Context

theorem earlier {c : Context} {budget depth : Nat} {s t A : Expr}
    {eqs : Mettapedia.Languages.Lean.Spec.Equation → Prop}
    (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (accepted : c.accepts budget depth s t A) :
    Revision.Derives (.legacy c.guard c.env eqs) c.levels c.safety c.locals s t A :=
  Revision.Derives.ofEarlier (c.accepts_sound closed enabled accepted)

end Context

namespace Permissions

variable (t : Theory) (U : Nat) (s : Lean.DefinitionSafety) (Γ : List LocalDecl)
local notation "D" => Revision.Derives t U s

/-- Turn the first typed comparison into the composite application.
Changing a type along the spine requires revised evidence as well. -/
theorem application {A T f g : Expr} {xs ys : List Expr}
    (fn : D Γ f g A) (args : ApplicationSpine (D Γ) A xs ys T) :
    D Γ (f.appN xs) (g.appN ys) T := by
  induction args generalizing f g with
  | nil => exact fn
  | arg a _ ih => exact ih (.appDF fn a)
  | convert c _ ih => exact ih (.defeqDF c fn)

/-- A proposal of the common checker, or component comparisons with
their original contexts and dependent types. -/
inductive Parts : Expr → Expr → Expr → Prop where
  | checked {rules depth x y A} :
      (∀ df ∈ rules, t.equations df) →
      Revision.Conversion.ask t rules ⟨U,s,Γ,x,y,A⟩ depth = .ok () → Parts x y A
  | app {f g x y A B} : D Γ f g (.forallE A B) → D Γ x y A →
      Parts (.app f x) (.app g y) (B.inst x)
  | lam {a b x y u B} : D Γ a b (.sort u) → D (.cdecl a :: Γ) x y B →
      Parts (.lam a x) (.lam b y) (.forallE a B)
  | pi {a b x y u v} : D Γ a b (.sort u) → D (.cdecl a :: Γ) x y (.sort v) →
      Parts (.forallE a x) (.forallE b y) (.sort (.imax u v))
  | letE {a b v w x y u B} :
      D Γ a b (.sort u) → D Γ v w a → D (.ldecl a v :: Γ) x y B →
      Parts (.letE a v x) (.letE b w y) (B.inst v)

theorem parts {x y A : Expr} (h : Parts t U s Γ x y A) : D Γ x y A := by
  cases h with
  | checked laws ok => exact Revision.Conversion.typed laws ok
  | app f a => exact .appDF f a
  | lam a b => exact .lamDF a b
  | pi a b => exact .forallEDF a b
  | letE a v b => exact .letDF a v b

/-- `expose` additionally permits delta and literal expansion. The
computation permission of a registered equation lives in t.equations. -/
inductive Head : Bool → Expr → Expr → Expr → Prop where
  | localValue {expose i val A} : LocalValLookup Γ i val A → Head expose (.bvar i) val A
  | beta {expose A x B a} : D (.cdecl A :: Γ) x x B → D Γ a a A →
      Head expose (.app (.lam A x) a) (x.inst a) (B.inst a)
  | zeta {expose A x B a} : D Γ a a A → D (.ldecl A a :: Γ) x x B →
      Head expose (.letE A a x) (x.inst a) (B.inst a)
  | delta {expose c ci v} {ls : List VLevel} : expose = true → t.visible.lookup c = some ci →
      constAllowed s ci → ci.deltaValue? = some v → ci.type.LevelWF ci.uvars →
      v.LevelWF ci.uvars → (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      Head expose (.const c ls) (v.instL ls) (ci.type.instL ls)
  | equation {expose df} {ls : List VLevel} : t.equations df → eqAllowed s df →
      df.lhs.LevelWF df.uvars → df.rhs.LevelWF df.uvars → df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      Head expose (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  | k {expose laws depth n ls xs x y} : (∀ df ∈ laws, t.equations df) →
      KRule.replace t laws depth U s Γ n ls xs x = some y →
      Head expose x y ((Expr.const n ls).appN xs)
  | nat {expose n} : expose = true → t.visible.lookup natName = some natInductInfo →
      D Γ (natLitToConstructor n) (natLitToConstructor n) (.const natName []) →
      Head expose (.lit (.natVal n)) (natLitToConstructor n) (.const natName [])
  | text {expose str} : expose = true → t.revision = .v436 →
      (∃ ci, t.visible.lookup stringName = some ci ∧ constAllowed s ci) →
      D Γ (strLitToConstructor str) (strLitToConstructor str) (.const stringName []) →
      Head expose (.lit (.strVal str)) (strLitToConstructor str) (.const stringName [])

theorem head {b : Bool} {x y A : Expr} (h : Head t U s Γ b x y A) : D Γ x y A := by
  cases h with
  | localValue p => exact .bvarZeta p
  | beta a b => exact .beta a b
  | zeta a b => exact .zeta a b
  | delta _ a b c d e f g => exact .delta a b c d e f g
  | equation a b c d e f g => exact .extra a b c d e f g
  | k laws ok => exact (KRule.sound laws ok).2.2
  | nat _ a b => exact .natLitDF a b
  | text _ a b c => exact .strLitDF a b c

/-- The expanded term has to type at the same family, including its
parameters. Only a declared eta family permits the operation. -/
inductive Record : Expr → Expr → Expr → Prop where
  | expand {tn indU nP nN allNms isRefl uInd ctorNm ctorU nF uCtor e} {ls : List VLevel} {params : List Expr}
      {ΓT ΔC : List Expr} {lT : VLevel} {BC : Expr} :
      t.allow Features.eta tn →
      t.visible.lookup tn = some (.inductInfo tn indU (Expr.forallTel ΓT (.sort lT)) nP 0 nN allNms
        [ctorNm] false isRefl uInd) →
      t.visible.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      ΓT.length = nP → ΔC.length = nP + nF → ls.length = indU → params.length = nP →
      D Γ e e ((Expr.const tn ls).appN params) →
      D Γ ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
          ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
          ((Expr.const tn ls).appN params) →
      Record e ((Expr.const ctorNm ls).appN
        (params ++ (List.range nF).map (fun j => Expr.proj tn j e))) ((Expr.const tn ls).appN params)

def operations : Methods where
  ask := D Γ
  parts := Parts t U s Γ
  functionEta x y T := ∃ A B, T = .forallE A B ∧
    x = .lam A (.app y.lift (.bvar 0)) ∧ D Γ y y T
  structureEta := Record t U s Γ
  head := Head t U s Γ
  change A B := A = B ∨ ∃ u, D Γ A B (.sort u)
  proposition p := D Γ p p (.sort .zero)

theorem legal : Laws (operations t U s Γ) where
  parts := parts t U s Γ
  fn := by rintro x y T ⟨a,b,rfl,rfl,typed⟩; exact .eta typed
  record := by
    intro x y T h
    cases h with
    | expand a b c d e f g h i => exact .structEta a b c d e f g h i
  head := head t U s Γ
  change := by
    rintro x y a b (rfl | ⟨u,h⟩) eq
    · exact eq
    · exact .defeqDF h eq
  trans := Revision.Derives.trans
  symm := Revision.Derives.symm
  proofs := Revision.Derives.proofIrrel

theorem licensed {x y A : Expr} {p : Pattern}
    (steps : Relation.ReflTransGen (Rewrites definition) query p)
    (answer : A ∈ (eval (operations t U s Γ).model (stateValuation (operations t U s Γ).model)
      [term x,term y] p).types) : D Γ x y A :=
  run_sound (legal t U s Γ) steps x y answer

theorem sound {x y A : Expr} {p : Pattern} {policy : AxiomPolicy}
    (history : History policy t)
    (steps : Relation.ReflTransGen (Rewrites definition) query p)
    (answer : A ∈ (eval (operations t U s Γ).model (stateValuation (operations t U s Γ).model)
      [term x,term y] p).types) :
    TypedDefEq true t.guard t.visible t.equations U s Γ x y A ∧
      Evidence.Supports t s (fun u => Revision.Derives u U s Γ x y A) := by
  have h := licensed t U s Γ steps answer
  exact ⟨history.typed h,h.support⟩

end Permissions

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
