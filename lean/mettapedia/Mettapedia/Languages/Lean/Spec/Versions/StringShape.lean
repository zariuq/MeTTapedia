module

public import Mettapedia.Languages.Lean.Spec.Versions.StringValidity

/-!
# Reading a direct byte representation of String

The installed family determines its constructor. The payload is a
ByteArray. An optional second field is a proof in the proposition
read from the constructor's actual type. Changing either of the
constructor or predicate names is harmless when the declarations
change coherently. A name alone grants no permission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text

open _root_.Lean (Name)
open Lean4Lean Bytes Check

structure Shape where
  name : Name
  condition : Option Condition

namespace Shape

def fields : Option Condition → List Expr
  | none => [bytes]
  | some g => [bytes,g.test (.bvar 0)]

def result (g : Option Condition) := Expr.forallTel ((fields g).drop 1) typeOf

def header (d : Shape) :=
  ConstInfo.inductInfo stringName 0 kind 0 0 0 [stringName] [d.name] false false false

def builder (d : Shape) :=
  ConstInfo.ctorInfo d.name 0 (Expr.forallTel (fields d.condition) typeOf) stringName
    0 0 (fields d.condition).length false

def parse (E : Env) : Option Shape :=
  match E.lookup stringName with
  | some (.inductInfo _ _ _ _ _ _ _ [c] ..) =>
    match E.lookup c with
    | some (.ctorInfo _ _ (.forallE _ (.const _ [])) ..) => some ⟨c,none⟩
    | some (.ctorInfo _ _ (.forallE _ (.forallE (.const p []) _)) ..) =>
      some ⟨c,some (.fixed p)⟩
    | some (.ctorInfo _ _ (.forallE _ (.forallE (.app (.const p []) (.bvar 0)) _)) ..) =>
      some ⟨c,some (.applied p)⟩
    | _ => none
  | _ => none

/-- These declarations suffice to construct a string. Permission to
observe a literal as a record is a separate, revision-dependent matter. -/
def describes (E : Env) (d : Shape) :=
  foundB (E.lookup stringName) d.header && foundB (E.lookup d.name) d.builder &&
  decide (mono E `ByteArray = some kind) && d.condition.all (Condition.declared E)

def present (t : Theory) (d : Shape) :=
  t.revision == .v438 && d.describes t.visible

structure Installed (t : Theory) (d : Shape) : Prop where
  revision : t.revision = .v438
  family : t.visible.lookup stringName = some d.header
  constructor : t.visible.lookup d.name = some d.builder
  byteType : mono t.visible `ByteArray = some kind
  declared : ∀ g ∈ d.condition, g.declared t.visible

variable {t : Theory} {Γ : List LocalDecl} {d : Shape} {k : Constructors}
    {x y : Expr} {p q : Option Expr} {g : Condition}

theorem present_iff : present t d ↔ Installed t d := by
  simp only [present,describes,Bool.and_eq_true,beq_iff_eq,foundB_iff,decide_eq_true_eq,
    Option.all_eq_true,and_assoc]
  constructor
  · rintro ⟨a,b,c,h,f⟩
    exact ⟨a,b,c,h,f⟩
  · rintro ⟨a,b,c,h,f⟩
    exact ⟨a,b,c,h,f⟩

theorem Installed.read (ok : Installed t d) : parse t.visible = some d := by
  rw [parse,ok.family]
  change (match t.visible.lookup d.name with
    | some (.ctorInfo _ _ (.forallE _ (.const _ [])) ..) => some ⟨d.name,none⟩
    | some (.ctorInfo _ _ (.forallE _ (.forallE (.const p []) _)) ..) =>
      some ⟨d.name,some (.fixed p)⟩
    | some (.ctorInfo _ _ (.forallE _ (.forallE (.app (.const p []) (.bvar 0)) _)) ..) =>
      some ⟨d.name,some (.applied p)⟩
    | _ => none) = some d
  rw [ok.constructor]
  obtain ⟨name,_ | (_ | _)⟩ := d <;> rfl

theorem unique {d' : Shape} (left : Installed t d) (right : Installed t d') : d = d' :=
  Option.some.inj (left.read.symm.trans right.read)

def canonical : Shape := ⟨`String.ofByteArray,some (.applied `ByteArray.IsValidUTF8)⟩

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

/-- A proof, when present, is compared at the left payload. -/
inductive ProofAt (t : Theory) (Γ : List LocalDecl) (b : Expr) :
    Option Condition → Option Expr → Option Expr → Prop
  | plain : ProofAt t Γ b none none none
  | typed {g : Condition} {p q : Expr} :
      Derives t 0 .safe Γ p q (g.test b) → ProofAt t Γ b (some g) (some p) (some q)

def wrap (d : Shape) (b : Expr) : Option Expr → Expr
  | none => .app (.const d.name []) b
  | some h => .app (.app (.const d.name []) b) h

def proofField (d : Shape) (e : Expr) : Option Expr :=
  d.condition.map fun _ => evidence e

def proposal (E : Env) (d : Shape) : Option (Option Expr) :=
  match d.condition with
  | none => some none
  | some condition => (condition.witness E).map fun c => some (.const c [])

theorem proposal_iff {E : Env} :
    (d.proposal E).isSome ↔
      ∀ g ∈ d.condition, ∃ p c, g.Reduces E p ∧ NullaryProof E p c := by
  cases choice : d.condition <;> simp [proposal,choice,Condition.witness_iff]

theorem proposal_sound (yes : d.proposal t.visible = some p) (data : J x x bytes) :
    ProofAt t Γ x d.condition p p := by
  unfold proposal at yes
  cases use : d.condition with
  | none => rw [use] at yes; cases yes; exact .plain
  | some condition =>
    rw [use] at yes
    obtain ⟨n,source,rfl⟩ := Option.map_eq_some_iff.mp yes
    exact .typed (Condition.prove source data)

theorem instantiated (g : Condition) (b : Expr) :
    (result (some g)).inst b = .forallE (g.test b) typeOf := by
  cases g <;> simp [result,fields,Expr.forallTel,Condition.test,typeOf,Expr.inst,
    Expr.instVar,Expr.liftN_zero]

theorem Installed.type (ok : Installed t d) : J typeOf typeOf kind :=
  .constDF ok.family (by simp [constAllowed,header,ConstInfo.isUnsafe,ConstInfo.isPartial])
    (by change kind.LevelWF 0; decide) (fun _ m => nomatch m) (fun _ m => nomatch m) rfl .nil

theorem fields_scoped (g : Option Condition) : (Expr.forallTel (fields g) typeOf).LevelWF 0 := by
  rcases g with _ | (_ | _) <;>
    simp [Expr.forallTel,fields,Condition.test,bytes,typeOf,Expr.LevelWF]

theorem creator_of_record (ok : t.visible.lookup d.name = some d.builder) :
    J (.const d.name []) (.const d.name []) (.forallE bytes (result d.condition)) := by
  have ty := Derives.constDF (t := t) (Γ := Γ) (U := 0)
    (safety := .safe) (ls := []) (ls' := []) ok
    (by simp [constAllowed,builder,ConstInfo.isUnsafe,ConstInfo.isPartial])
    (fields_scoped d.condition) (fun _ m => nomatch m) (fun _ m => nomatch m) rfl .nil
  rcases d with ⟨name,_ | (_ | _)⟩ <;> exact ty

theorem Installed.creator (ok : Installed t d) :
    J (.const d.name []) (.const d.name []) (.forallE bytes (result d.condition)) :=
  creator_of_record ok.constructor

theorem construct_of_record (ok : t.visible.lookup d.name = some d.builder) (data : J x y bytes)
    (proof : ProofAt t Γ x d.condition p q) :
    J (d.wrap x p) (d.wrap y q) typeOf := by
  have fn := Derives.appDF (A := bytes) (B := result d.condition) (creator_of_record ok) data
  obtain ⟨name,cond⟩ := d
  cases cond with
  | none => cases proof; exact fn
  | some g =>
    cases proof with
    | typed h =>
      change J _ _ ((result (some g)).inst x) at fn
      rw [instantiated] at fn
      exact .appDF (A := g.test x) (B := typeOf) fn h

theorem Installed.construct (ok : Installed t d) (data : J x y bytes)
    (proof : ProofAt t Γ x d.condition p q) :
    J (d.wrap x p) (d.wrap y q) typeOf :=
  construct_of_record ok.constructor data proof

end Shape

end Mettapedia.Languages.Lean.Spec.Revision.Text
