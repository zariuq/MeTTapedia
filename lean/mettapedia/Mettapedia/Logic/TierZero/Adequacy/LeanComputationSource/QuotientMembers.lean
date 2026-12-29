module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadInstantiation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ExpressionSyntax
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermWeakening
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The four quotient constants in the authored Lean logic

A quotient declaration introduces four primitive constants: the type of
classes `Quot`, the class constructor `Quot.mk`, the lift `Quot.lift`,
and induction over classes `Quot.ind`.

* `QuotientScope`: interprets universe parameters and the constant
  heads (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `Eq`) in a
  `FieldIndices.Scope`.
* `write_quotientType`, `write_quotMkType`, `write_quotLiftType`,
  `write_quotIndType`, `write_soundType`, `spec_constants_match`: exact
  syntactic agreement between the specification's
  `Revision.quotientConstants` (and `Revision.soundType`) and the types
  emitted by `LeanQuotients.module` across both editions `v436` and `v438`.
* `quotientMember_from`, `classMember_from`, `liftMember_from`,
  `inductionMember_from`, `sameInduction_from`: availability of the five
  member and congruence rules directly in `reconstructed logicText`.
* `induction_says_iff`, `same_induction_iff`, `quotient_members_invert`,
  `quotientConstants_correspond`: full inversion over `logicText`,
  showing that when a declared quotient head says its quotient scheme in
  a library with distinct names, each of the four member heads says
  precisely its specified primitive type and nothing else.
* `controls`: edition separation at `Prop` (`Sort 0` vs `Sort (max 1 0)`
  vs `Sort (max 0 0)`), opacity (`Primitive`, never `Defined`), shared
  tail invariance across editions, and `Quot.sound` revision pinning.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved answer)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects ParameterTerms)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level head value saying forLevels primitive defined declared atLevel const
  headSays sameHead convert sameLevel sayingAt primitiveAt atLevelAt constAt saysAt sameHeadAt
  sameLevelAt sortAt zeroAt prop operationOf firstOf secondOf)
open scoped UnseenValues
open ConstructorLookup (pos first)
open AppliedFamily (appAt field)
open Elimination (under)
open Ordinary (From from_iff)
open QuotientAgreement (edition tag asks answer)
open Lean4Lean (VLevel)
open _root_.Lean (QuotKind)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace QuotientMembers

/-! ## Weakening below multiple expression binders -/

section Weakening
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- Transport a term below `n` fresh expression binders. -/
noncomputable def underN : (n : Nat) → {s : Ty H V} → T B Ω s → T B (List.replicate n expr ++ Ω) s
  | 0, _, t => t
  | n + 1, _, t => under (underN n t)

/-- An unknown without arguments, below a list of fresh binders. -/
noncomputable def writtenUnder (Δ : List (Ty H V)) {b : Ty H V} (t : T B Ω b) :
    T B (Δ ++ Ω) b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [])
    (argsToSub (S := ParameterTerms Terms B) .nil)
    (GuardedPremises.liftCaller Δ (unit (Δ := Ω) B))) t

theorem writtenUnder_eq_rename (Δ : List (Ty H V)) {b : Ty H V} (t : T B Ω b) :
    writtenUnder Δ t =
      Mettapedia.OSLF.Binding.rename (fun _ v => Mettapedia.OSLF.Binding.weakenVar Δ v) t :=
  Mettapedia.OSLF.Binding.bind_var_eq_rename _ _

theorem underN_eq_rename (n : Nat) {b : Ty H V} (t : T B Ω b) :
    underN n t =
      Mettapedia.OSLF.Binding.rename
        (fun _ v => Mettapedia.OSLF.Binding.weakenVar (List.replicate n expr) v) t := by
  induction n with
  | zero =>
      exact (Mettapedia.OSLF.Binding.rename_id t).symm
  | succ n ih =>
      change Mettapedia.OSLF.Binding.rename (fun _ v => .succ v) (underN n t) = _
      rw [ih, Mettapedia.OSLF.Binding.rename_comp]
      rfl

theorem writtenUnder_replicate (n : Nat) {b : Ty H V} (t : T B Ω b) :
    writtenUnder (List.replicate n expr) t = underN n t :=
  (writtenUnder_eq_rename (List.replicate n expr) t).trans (underN_eq_rename n t).symm

/-- Applying `FieldIndices.Scope.push` `n` times. -/
noncomputable def pushN : (n : Nat) → FieldIndices.Scope B Ω →
    FieldIndices.Scope B (List.replicate n expr ++ Ω)
  | 0, env => env
  | n + 1, env => (pushN n env).push

theorem pushN_universeAt (env : FieldIndices.Scope B Ω) (n : Nat) (l : VLevel) :
    (pushN n env).universeAt l = underN n (env.universeAt l) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

theorem pushN_constantAt (env : FieldIndices.Scope B Ω) (n : Nat) (c : _root_.Lean.Name)
    (us : List VLevel) :
    (pushN n env).constantAt c us = underN n (env.constantAt c us) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

end Weakening

/-! ## Authored quotient operations, heads and member types -/

noncomputable section Syntax
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

section
variable (τ : Parameter [] → Ty H V)

def quotientAt (e : T B Ω head) (u : T B Ω level) (a : T B Ω edition) : T B Ω scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Quotient"), τ⟩, rfl⟩) (.cons e (.cons u (.cons a .nil)))

def memberAt (h : T B Ω head) (k : T B Ω pos) : T B Ω head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Member"), τ⟩, rfl⟩) (.cons h (.cons k .nil))

def constructorOfAt (d : T B Ω head) (i : T B Ω pos) : T B Ω head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "ConstructorOf"), τ⟩, rfl⟩) (.cons d (.cons i .nil))

def recursorAt (d : T B Ω head) (l : T B Ω level) : T B Ω head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Recursor"), τ⟩, rfl⟩) (.cons d (.cons l .nil))

def inductionAt (d : T B Ω head) : T B Ω head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Induction"), τ⟩, rfl⟩) (.cons d .nil)

def classSortAt (a : T B Ω edition) (u v : T B Ω level) : J B Ω :=
  ⟨⟨.inl (judgment% "classSort"), τ⟩, .cons a (.cons u (.cons v .nil))⟩

def appExprAt (f a : T B Ω expr) : T B Ω expr := appAt τ f a
def piExprAt (a : T B Ω expr) (b : T B (expr :: Ω) expr) : T B Ω expr := Returned.fieldAt τ a b

end

/-- `Quotient e u t`: the scheme of a quotient declaration at equality `e`,
level `u`, and edition `t`. -/
abbrev quotientSchemeRaw (e : T B Ω head) (u : T B Ω level) (a : T B Ω edition) : T B Ω scheme :=
  quotientAt noSorts e u a

/-- `Quotient e u rev`: the scheme of a quotient declaration at revision `rev`. -/
abbrev quotientScheme (e : T B Ω head) (u : T B Ω level) (rev : Revision) : T B Ω scheme :=
  quotientSchemeRaw e u (tag rev)

abbrev member (h : T B Ω head) (k : T B Ω pos) : T B Ω head := memberAt noSorts h k
abbrev constructorOf (d : T B Ω head) (i : T B Ω pos) : T B Ω head := constructorOfAt noSorts d i
abbrev recursor (d : T B Ω head) (l : T B Ω level) : T B Ω head := recursorAt noSorts d l
abbrev induction (d : T B Ω head) : T B Ω head := inductionAt noSorts d

/-- `Member h First`: the authored head of `Quot.{u}`. -/
abbrev quotHead (h : T B Ω head) : T B Ω head := member h first
/-- `ConstructorOf (Member h First) First`: the authored head of `Quot.mk.{u}`. -/
abbrev classHead (h : T B Ω head) : T B Ω head := constructorOf (quotHead h) first
/-- `Recursor (Member h First) v`: the authored head of `Quot.lift.{u, v}`. -/
abbrev liftHead (h : T B Ω head) (v : T B Ω level) : T B Ω head := recursor (quotHead h) v
/-- `Induction (Member h First)`: the authored head of `Quot.ind.{u}`. -/
abbrev indHead (h : T B Ω head) : T B Ω head := induction (quotHead h)
/-- `Member (AtLevel e v) First`: the authored head of `Eq.{v}`. -/
abbrev eqHead (e : T B Ω head) (v : T B Ω level) : T B Ω head := member (atLevel e v) first

abbrev appExpr (f a : T B Ω expr) : T B Ω expr := appAt noSorts f a

theorem classSortAt_noSorts (rev : Revision) (u v : T B Ω level) :
    classSortAt noSorts (tag rev) u v = asks rev u v := by
  cases rev <;> rfl

/-- The relation domain `A → A → Prop` below a binder for `A`. -/
def relType : T B (expr :: Ω) expr :=
  field (.var .zero) (field (.var (.succ .zero)) prop)

/-- `Π (A : Sort u) (R : A → A → Prop), Sort v`, the authored type of `Quot.{u}`. -/
def quotType (u v : T B Ω level) : T B Ω expr :=
  field (sortAt noSorts u) (field relType (sortAt noSorts (underN 2 v)))

/-- `Π (A : Sort u) (R : A → A → Prop) (a : A), Quot A R`, the authored type of `Quot.mk.{u}`. -/
def classType (h : T B Ω head) (u : T B Ω level) : T B Ω expr :=
  field (sortAt noSorts u)
    (field relType
      (field (.var (.succ .zero))
        (appExpr (appExpr (const (quotHead (underN 3 h))) (.var (.succ (.succ .zero))))
          (.var (.succ .zero)))))

/-- `Π (A : Sort u) (R : A → A → Prop) (B : Sort v) (f : A → B)
(p : ∀ a b : A, R a b → Eq.{v} B (f a) (f b)) (q : Quot A R), B`,
the authored type of `Quot.lift.{u, v}`. -/
def liftType (h e : T B Ω head) (u v : T B Ω level) : T B Ω expr :=
  let e7 : T B (List.replicate 7 expr ++ Ω) head := underN 7 e
  let v7 : T B (List.replicate 7 expr ++ Ω) level := underN 7 v
  let h5 : T B (List.replicate 5 expr ++ Ω) head := underN 5 h
  let A_at_0 : T B (List.replicate 4 expr ++ Ω) expr := .var (.succ (.succ (.succ .zero)))
  let A_at_1 : T B (List.replicate 5 expr ++ Ω) expr := .var (.succ (.succ (.succ (.succ .zero))))
  let R_at_2 : T B (List.replicate 6 expr ++ Ω) expr := .var (.succ (.succ (.succ (.succ .zero))))
  let B_at_3 : T B (List.replicate 7 expr ++ Ω) expr := .var (.succ (.succ (.succ (.succ .zero))))
  let f_at_3 : T B (List.replicate 7 expr ++ Ω) expr := .var (.succ (.succ (.succ .zero)))
  let a_at_3 : T B (List.replicate 7 expr ++ Ω) expr := .var (.succ (.succ .zero))
  let b_at_3 : T B (List.replicate 7 expr ++ Ω) expr := .var (.succ .zero)
  let eqBody : T B (List.replicate 7 expr ++ Ω) expr :=
    appExpr (appExpr (appExpr (const (eqHead e7 v7)) B_at_3) (appExpr f_at_3 a_at_3))
      (appExpr f_at_3 b_at_3)
  let invTy : T B (List.replicate 4 expr ++ Ω) expr :=
    field A_at_0
      (field A_at_1
        (field (appExpr (appExpr R_at_2 (.var (.succ .zero))) (.var .zero)) eqBody))
  let qDom : T B (List.replicate 5 expr ++ Ω) expr :=
    appExpr (appExpr (const (quotHead h5)) (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ (.succ .zero))))
  field (sortAt noSorts u)
    (field relType
      (field (sortAt noSorts (underN 2 v))
        (field (field (.var (.succ (.succ .zero))) (.var (.succ .zero)))
          (field invTy
            (field qDom (.var (.succ (.succ (.succ .zero)))))))))

/-- `Π (A : Sort u) (R : A → A → Prop) (B : Quot A R → Prop)
(p : ∀ a : A, B (Quot.mk A R a)) (q : Quot A R), B q`,
the authored type of `Quot.ind.{u}`. -/
def indType (h : T B Ω head) (u : T B Ω level) : T B Ω expr :=
  let h2 : T B (List.replicate 2 expr ++ Ω) head := underN 2 h
  let h4 : T B (List.replicate 4 expr ++ Ω) head := underN 4 h
  let qTy2 : T B (List.replicate 2 expr ++ Ω) expr :=
    appExpr (appExpr (const (quotHead h2)) (.var (.succ .zero))) (.var .zero)
  let qTy4 : T B (List.replicate 4 expr ++ Ω) expr :=
    appExpr (appExpr (const (quotHead h4)) (.var (.succ (.succ (.succ .zero)))))
      (.var (.succ (.succ .zero)))
  let mkBody : T B (List.replicate 4 expr ++ Ω) expr :=
    appExpr (.var (.succ .zero))
      (appExpr (appExpr (appExpr (const (classHead h4)) (.var (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ .zero)))) (.var .zero))
  field (sortAt noSorts u)
    (field relType
      (field (field qTy2 prop)
        (field (field (.var (.succ (.succ .zero))) mkBody)
          (field qTy4 (appExpr (.var (.succ (.succ .zero))) (.var .zero))))))

/-- `Π (A : Sort u) (R : A → A → Prop) (a b : A) (h : R a b),
Eq.{v} (Quot A R) (Quot.mk A R a) (Quot.mk A R b)`,
the authored statement of `Quot.sound`. -/
def soundType (h e : T B Ω head) (u v : T B Ω level) : T B Ω expr :=
  let h5 : T B (List.replicate 5 expr ++ Ω) head := underN 5 h
  let e5 : T B (List.replicate 5 expr ++ Ω) head := underN 5 e
  let v5 : T B (List.replicate 5 expr ++ Ω) level := underN 5 v
  let A5 : T B (List.replicate 5 expr ++ Ω) expr := .var (.succ (.succ (.succ (.succ .zero))))
  let R5 : T B (List.replicate 5 expr ++ Ω) expr := .var (.succ (.succ (.succ .zero)))
  let a5 : T B (List.replicate 5 expr ++ Ω) expr := .var (.succ (.succ .zero))
  let b5 : T B (List.replicate 5 expr ++ Ω) expr := .var (.succ .zero)
  let q5 := appExpr (appExpr (const (quotHead h5)) A5) R5
  let mk5 := appExpr (appExpr (const (classHead h5)) A5) R5
  let eq5 := appExpr (const (eqHead e5 v5)) q5
  field (sortAt noSorts u)
    (field relType
      (field (.var (.succ .zero))
        (field (.var (.succ (.succ .zero)))
          (field (appExpr (appExpr (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero))
            (appExpr (appExpr eq5 (appExpr mk5 a5)) (appExpr mk5 b5))))))

end Syntax

/-! ## Exact syntactic agreement with `Spec.Revision.quotientConstants` -/

section SpecAgreement
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- A `FieldIndices.Scope` interpreting the quotient universe parameters and
the constant heads involved in the four quotient declarations. -/
structure QuotientScope (env : FieldIndices.Scope B Ω) (rev : Revision)
    (h e : T B Ω head) (u v : T B Ω level) : Prop where
  zero : env.universeAt .zero = zeroAt noSorts
  param0 : env.universeAt (.param 0) = u
  param1 : env.universeAt (.param 1) = v
  quotSort : env.universeAt (rev.quotSort (.param 0)) = answer rev u
  quotConst : env.constantAt quotName [.param 0] = quotHead h
  quotMkConst : env.constantAt quotMkName [.param 0] = classHead h
  eqAtV : env.constantAt eqName [.param 1] = eqHead e v

/-- A concrete `FieldIndices.Scope` realizing `QuotientScope` for any revision,
quotient head, equality head, and well-formed level terms `u₀, v₀`. -/
noncomputable def canonicalScope (f : Nat → T B Ω level)
    (h e : T B Ω head) (u₀ v₀ : VLevel)
    (dummyRecord : T B Ω Articles.name × T B Ω pos)
    (dummyLit : T B Ω FieldIndices.lit) : FieldIndices.Scope B Ω where
  localAt _ := none
  universeAt l := LevelAgreement.encode f (l.inst [u₀, v₀])
  constantAt c us :=
    if c = quotName then quotHead h
    else if c = quotMkName then classHead h
    else if c = quotLiftName then liftHead h (LevelAgreement.encode f v₀)
    else if c = quotIndName then indHead h
    else if c = eqName then
      match us with
      | [l] => eqHead e (LevelAgreement.encode f (l.inst [u₀, v₀]))
      | _ => e
    else h
  recordAt _ := dummyRecord
  literalAt _ := dummyLit

theorem canonicalScope_valid (f : Nat → T B Ω level) (rev : Revision)
    (h e : T B Ω head) (u₀ v₀ : VLevel)
    (dummyRecord : T B Ω Articles.name × T B Ω pos)
    (dummyLit : T B Ω FieldIndices.lit) :
    QuotientScope (canonicalScope f h e u₀ v₀ dummyRecord dummyLit) rev h e
      (LevelAgreement.encode f u₀) (LevelAgreement.encode f v₀) where
  zero := rfl
  param0 := rfl
  param1 := rfl
  quotSort := by
    change LevelAgreement.encode f ((rev.quotSort (.param 0)).inst [u₀, v₀]) =
      answer rev (LevelAgreement.encode f u₀)
    rw [Revision.quotSort_inst, QuotientAgreement.answer_encode]
    rfl
  quotConst := by simp [canonicalScope]
  quotMkConst := by simp [canonicalScope, quotMkName, quotName]
  eqAtV := by
    simp [canonicalScope, eqName, quotName, quotMkName, quotLiftName, quotIndName]
    rfl

theorem canonicalScope_eqAtQuotSort (f : Nat → T B Ω level) (rev : Revision)
    (h e : T B Ω head) (u₀ v₀ : VLevel)
    (dummyRecord : T B Ω Articles.name × T B Ω pos)
    (dummyLit : T B Ω FieldIndices.lit) :
    (canonicalScope f h e u₀ v₀ dummyRecord dummyLit).constantAt eqName [rev.quotSort (.param 0)] =
      eqHead e (answer rev (LevelAgreement.encode f u₀)) := by
  simp only [canonicalScope, eqName, quotName, quotMkName, quotLiftName, quotIndName]
  simp only [show (`Eq : _root_.Lean.Name) ≠ `Quot by simp,
    show (`Eq : _root_.Lean.Name) ≠ `Quot.mk by simp,
    show (`Eq : _root_.Lean.Name) ≠ `Quot.lift by simp,
    show (`Eq : _root_.Lean.Name) ≠ `Quot.ind by simp, ↓reduceIte]
  rw [Revision.quotSort_inst, QuotientAgreement.answer_encode]
  rfl

private theorem underN_quotHead (n : Nat) (h : T B Ω head) :
    underN n (quotHead h) = quotHead (underN n h) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

private theorem underN_classHead (n : Nat) (h : T B Ω head) :
    underN n (classHead h) = classHead (underN n h) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

private theorem underN_eqHead (n : Nat) (e : T B Ω head) (v : T B Ω level) :
    underN n (eqHead e v) = eqHead (underN n e) (underN n v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

private theorem underN_zeroAt (n : Nat) :
    underN n (zeroAt noSorts : T B Ω level) = zeroAt noSorts := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

private theorem write_forall {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {a b : Spec.Expr} {x : T B Γ expr} {y : T B (expr :: Γ) expr}
    (ha : env.write a = some x) (hb : env.push.write b = some y) :
    env.write (.forallE a b) = some (field x y) := by
  rw [FieldIndices.Scope.write, ha, hb]; rfl

private theorem write_app {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {f a : Spec.Expr} {x y : T B Γ expr}
    (hf : env.write f = some x) (ha : env.write a = some y) :
    env.write (.app f a) = some (appExpr x y) := by
  rw [FieldIndices.Scope.write, hf, ha]; rfl

private theorem write_sort {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {l : VLevel} {u : T B Γ level} (hl : env.universeAt l = u) :
    env.write (.sort l) = some (sortAt noSorts u) := by
  rw [FieldIndices.Scope.write, hl]

private theorem write_const {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {c : _root_.Lean.Name} {us : List VLevel} {h : T B Γ head}
    (hc : env.constantAt c us = h) :
    env.write (.const c us) = some (const h) := by
  rw [FieldIndices.Scope.write, hc]

private theorem write_relType {env : FieldIndices.Scope B Ω} {rev : Revision}
    {h e : T B Ω head} {u v : T B Ω level} (sc : QuotientScope env rev h e u v) :
    env.push.write (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) = some relType := by
  refine write_forall _ rfl (write_forall _ rfl (write_sort _ ?_))
  change (pushN 3 env).universeAt .zero = zeroAt noSorts
  rw [pushN_universeAt, sc.zero, underN_zeroAt]

/-- `Quot.{u}`: exact `FieldIndices.Scope.write` agreement with `Revision.quotientType`. -/
theorem write_quotientType {env : FieldIndices.Scope B Ω} {rev : Revision}
    {h e : T B Ω head} {u v : T B Ω level} (sc : QuotientScope env rev h e u v) :
    env.write rev.quotientType = some (quotType u (answer rev u)) := by
  refine write_forall _ (write_sort _ sc.param0) (write_forall _ (write_relType sc) (write_sort _ ?_))
  change (pushN 2 env).universeAt (rev.quotSort (.param 0)) = underN 2 (answer rev u)
  rw [pushN_universeAt, sc.quotSort]

/-- `Quot.mk.{u}`: exact `FieldIndices.Scope.write` agreement with `canonicalQuotMkType`. -/
theorem write_quotMkType {env : FieldIndices.Scope B Ω} {rev : Revision}
    {h e : T B Ω head} {u v : T B Ω level} (sc : QuotientScope env rev h e u v) :
    env.write canonicalQuotMkType = some (classType h u) := by
  refine write_forall _ (write_sort _ sc.param0)
    (write_forall _ (write_relType sc)
      (write_forall _ rfl (write_app _ (write_app _ (write_const _ ?_) rfl) rfl)))
  change (pushN 3 env).constantAt quotName [.param 0] = quotHead (underN 3 h)
  rw [pushN_constantAt, sc.quotConst, underN_quotHead]

/-- `Quot.lift.{u, v}`: exact `FieldIndices.Scope.write` agreement with `canonicalQuotLiftType`. -/
theorem write_quotLiftType {env : FieldIndices.Scope B Ω} {rev : Revision}
    {h e : T B Ω head} {u v : T B Ω level} (sc : QuotientScope env rev h e u v) :
    env.write canonicalQuotLiftType = some (liftType h e u v) := by
  refine write_forall _ (write_sort _ sc.param0)
    (write_forall _ (write_relType sc)
      (write_forall _ (write_sort _ ?_)
        (write_forall _ (write_forall _ rfl rfl)
          (write_forall _
            (write_forall _ rfl
              (write_forall _ rfl
                (write_forall _ (write_app _ (write_app _ rfl rfl) rfl)
                  (write_app _ (write_app _ (write_app _ (write_const _ ?_) rfl)
                    (write_app _ rfl rfl)) (write_app _ rfl rfl)))))
            (write_forall _ (write_app _ (write_app _ (write_const _ ?_) rfl) rfl) rfl)))))
  · change (pushN 2 env).universeAt (.param 1) = underN 2 v
    rw [pushN_universeAt, sc.param1]
  · change (pushN 7 env).constantAt eqName [.param 1] = eqHead (underN 7 e) (underN 7 v)
    rw [pushN_constantAt, sc.eqAtV, underN_eqHead]
  · change (pushN 5 env).constantAt quotName [.param 0] = quotHead (underN 5 h)
    rw [pushN_constantAt, sc.quotConst, underN_quotHead]

/-- `Quot.ind.{u}`: exact `FieldIndices.Scope.write` agreement with `canonicalQuotIndType`. -/
theorem write_quotIndType {env : FieldIndices.Scope B Ω} {rev : Revision}
    {h e : T B Ω head} {u v : T B Ω level} (sc : QuotientScope env rev h e u v) :
    env.write canonicalQuotIndType = some (indType h u) := by
  refine write_forall _ (write_sort _ sc.param0)
    (write_forall _ (write_relType sc)
      (write_forall _ (write_forall _ (write_app _ (write_app _ (write_const _ ?_) rfl) rfl) (write_sort _ ?_))
        (write_forall _
          (write_forall _ rfl
            (write_app _ rfl (write_app _ (write_app _ (write_app _ (write_const _ ?_) rfl) rfl) rfl)))
          (write_forall _ (write_app _ (write_app _ (write_const _ ?_) rfl) rfl) (write_app _ rfl rfl)))))
  · change (pushN 2 env).constantAt quotName [.param 0] = quotHead (underN 2 h)
    rw [pushN_constantAt, sc.quotConst, underN_quotHead]
  · change (pushN 3 env).universeAt .zero = zeroAt noSorts
    rw [pushN_universeAt, sc.zero, underN_zeroAt]
  · change (pushN 4 env).constantAt quotMkName [.param 0] = classHead (underN 4 h)
    rw [pushN_constantAt, sc.quotMkConst, underN_classHead]
  · change (pushN 4 env).constantAt quotName [.param 0] = quotHead (underN 4 h)
    rw [pushN_constantAt, sc.quotConst, underN_quotHead]

/-- `Quot.sound`: exact `FieldIndices.Scope.write` agreement with `Revision.soundType`. -/
theorem write_soundType {env : FieldIndices.Scope B Ω} {rev : Revision}
    {h e : T B Ω head} {u v : T B Ω level} (sc : QuotientScope env rev h e u v)
    (eqQuot : env.constantAt eqName [rev.quotSort (.param 0)] = eqHead e (answer rev u)) :
    env.write rev.soundType = some (soundType h e u (answer rev u)) := by
  refine write_forall _ (write_sort _ sc.param0)
    (write_forall _ (write_relType sc)
      (write_forall _ rfl
        (write_forall _ rfl
          (write_forall _ (write_app _ (write_app _ rfl rfl) rfl)
            (write_app _
              (write_app _
                (write_app _ (write_const _ ?_)
                  (write_app _ (write_app _ (write_const _ ?_) rfl) rfl))
                (write_app _ (write_app _ (write_app _ (write_const _ ?_) rfl) rfl) rfl))
              (write_app _ (write_app _ (write_app _ (write_const _ ?_) rfl) rfl) rfl))))))
  · change (pushN 5 env).constantAt eqName [rev.quotSort (.param 0)] =
      eqHead (underN 5 e) (underN 5 (answer rev u))
    rw [pushN_constantAt, eqQuot, underN_eqHead]
  · change (pushN 5 env).constantAt quotName [.param 0] = quotHead (underN 5 h)
    rw [pushN_constantAt, sc.quotConst, underN_quotHead]
  · change (pushN 5 env).constantAt quotMkName [.param 0] = classHead (underN 5 h)
    rw [pushN_constantAt, sc.quotMkConst, underN_classHead]
  · change (pushN 5 env).constantAt quotMkName [.param 0] = classHead (underN 5 h)
    rw [pushN_constantAt, sc.quotMkConst, underN_classHead]

/-- The authored head corresponding to each of the four `Spec.QuotKind`s. -/
noncomputable def headForKind (h : T B Ω head) (v : T B Ω level) : QuotKind → T B Ω head
  | .type => quotHead h
  | .ctor => classHead h
  | .lift => liftHead h v
  | .ind => indHead h

/-- The authored type corresponding to each of the four `Spec.QuotKind`s. -/
noncomputable def typeForKind (rev : Revision) (h e : T B Ω head) (u v : T B Ω level) :
    QuotKind → T B Ω expr
  | .type => quotType u (answer rev u)
  | .ctor => classType h u
  | .lift => liftType h e u v
  | .ind => indType h u

/-- The specification name and universe arity for each `Spec.QuotKind`. -/
def expectedName : QuotKind → _root_.Lean.Name
  | .type => quotName
  | .ctor => quotMkName
  | .lift => quotLiftName
  | .ind => quotIndName

def expectedUvars : QuotKind → Nat
  | .type => 1
  | .ctor => 1
  | .lift => 2
  | .ind => 1

/-- Every entry of `rev.quotientConstants` is a primitive `quotInfo` whose name,
universe arity, `deltaValue? = none`, and `FieldIndices.Scope.write` type match
the authored rules of `LeanQuotients.module` on both revisions. -/
theorem spec_constants_match {env : FieldIndices.Scope B Ω} {rev : Revision}
    {h e : T B Ω head} {u v : T B Ω level} (sc : QuotientScope env rev h e u v) :
    ∀ ci ∈ rev.quotientConstants,
      ∃ k : QuotKind,
        ci = .quotInfo (expectedName k) (expectedUvars k) ci.type k ∧
        ci.deltaValue? = none ∧
        env.write ci.type = some (typeForKind rev h e u v k) := by
  intro ci mem
  simp only [Revision.quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
    List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨.type, rfl, rfl, write_quotientType sc⟩
  · exact ⟨.ctor, rfl, rfl, write_quotMkType sc⟩
  · exact ⟨.lift, rfl, rfl, write_quotLiftType sc⟩
  · exact ⟨.ind, rfl, rfl, write_quotIndType sc⟩

end SpecAgreement

/-! ## Literal readings of the five member and congruence rules in `logicText` -/

def memberPositions : List Nat := evaluated%
  (["QuotientMember", "ClassMember", "LiftMember", "InductionMember", "SameInduction"].map names.idxOf)

abbrev memberRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules memberPositions

noncomputable def quotientMemberReading : Reading (withRules logicText memberRules) :=
  let E := scope (names := []) [("h", head), ("e", head), ("u", level), ("t", edition), ("v", level)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 5))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 5))) .nil
  let t : T (unknowns E) [] edition := .op (.inr (.mk (3 : Fin 5))) .nil
  let v : T (unknowns E) [] level := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E
    ([premise [] (headSays h (quotientSchemeRaw e u t)), premise [] (classSortAt noSorts t u v)],
      headSays (quotHead h) (saying (quotType u v) primitive))

noncomputable def classMemberReading : Reading (withRules logicText memberRules) :=
  let E := scope (names := []) [("h", head), ("e", head), ("u", level), ("t", edition)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 4))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 4))) .nil
  let t : T (unknowns E) [] edition := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E
    ([premise [] (headSays h (quotientSchemeRaw e u t))],
      headSays (classHead h) (saying (classType h u) primitive))

noncomputable def liftMemberReading : Reading (withRules logicText memberRules) :=
  let E := scope (names := []) [("h", head), ("e", head), ("u", level), ("v", level), ("t", edition)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 5))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 5))) .nil
  let v : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 5))) .nil
  let t : T (unknowns E) [] edition := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E
    ([premise [] (headSays h (quotientSchemeRaw e u t)), premise [] (sameLevel v v)],
      headSays (liftHead h v) (saying (liftType h e u v) primitive))

noncomputable def inductionMemberReading : Reading (withRules logicText memberRules) :=
  let E := scope (names := []) [("h", head), ("e", head), ("u", level), ("t", edition)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 4))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 4))) .nil
  let t : T (unknowns E) [] edition := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E
    ([premise [] (headSays h (quotientSchemeRaw e u t))],
      headSays (indHead h) (saying (indType h u) primitive))

noncomputable def sameInductionReading : Reading (withRules logicText memberRules) :=
  let E := scope (names := []) [("d", head), ("k", head)]
  let d : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 2))) .nil
  let k : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E
    ([premise [] (sameHead d k)], sameHead (induction d) (induction k))

noncomputable abbrev allMemberReadings : List (Reading (withRules logicText memberRules)) :=
  [quotientMemberReading, classMemberReading, liftMemberReading,
    inductionMemberReading, sameInductionReading]

theorem members_read : readings (withRules logicText memberRules) = .ok allMemberReadings := by
  kernel_reflexivity

theorem members_present :
    allMemberReadings = (part (found logicText) memberPositions).map (·.within memberRules) := by
  have inside : ∀ i ∈ memberPositions, i < logicText.rules.length := by
    have ok : memberPositions.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  exact Except.ok.inj (members_read.symm.trans (readings_part logic_coded.1 inside))

section Uses
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

private def five {P : Fin 5 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) :
    ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem member_holds (holds : ∀ r ∈ found logicText, r.Holds B C D) :
    ∀ r ∈ allMemberReadings, r.Holds (d := withRules logicText memberRules) B C D := by
  rw [members_present]
  exact List.forall_mem_map.mpr fun r mem => holds r (mem_of_part mem)

variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem quotientMember_use (θ : Given quotientMemberReading σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 5)
    let e : T B Ω head := kernel! θ (1 : Fin 5)
    let u : T B Ω level := kernel! θ (2 : Fin 5)
    let t : T B Ω edition := kernel! θ (3 : Fin 5)
    let v : T B Ω level := kernel! θ (4 : Fin 5)
    Goes C D hs quotientMemberReading σ θ ↔
      (D ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩ ∧ D ⟨Ω, hs, classSortAt noSorts t u v⟩ →
        D ⟨Ω, hs, headSays (quotHead h) (saying (quotType u v) primitive)⟩) := by
  intro h e u t v
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written h) (quotientAt (image σ) (written e) (written u) (written t))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      classSortAt (image σ) (written t) (written u) (written v)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := saysAt (image σ) (memberAt (image σ) (written h) (InductiveAdmission.firstAt (image σ)))
      (sayingAt (image σ)
        (piExprAt (image σ) (sortAt (image σ) (written u))
          (piExprAt (image σ)
            (piExprAt (image σ) (.var .zero)
              (piExprAt (image σ) (.var (.succ .zero)) (sortAt (image σ) (zeroAt (image σ)))))
            (sortAt (image σ) (writtenUnder (List.replicate 2 expr) v))))
        (primitiveAt (image σ))))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, writtenUnder_replicate]; rfl)

theorem classMember_use (θ : Given classMemberReading σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 4)
    let e : T B Ω head := kernel! θ (1 : Fin 4)
    let u : T B Ω level := kernel! θ (2 : Fin 4)
    let t : T B Ω edition := kernel! θ (3 : Fin 4)
    Goes C D hs classMemberReading σ θ ↔
      (D ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩ →
        D ⟨Ω, hs, headSays (classHead h) (saying (classType h u) primitive)⟩) := by
  intro h e u t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written h) (quotientAt (image σ) (written e) (written u) (written t))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := saysAt (image σ)
      (constructorOfAt (image σ) (memberAt (image σ) (written h) (InductiveAdmission.firstAt (image σ)))
        (InductiveAdmission.firstAt (image σ)))
      (sayingAt (image σ)
        (piExprAt (image σ) (sortAt (image σ) (written u))
          (piExprAt (image σ)
            (piExprAt (image σ) (.var .zero)
              (piExprAt (image σ) (.var (.succ .zero)) (sortAt (image σ) (zeroAt (image σ)))))
            (piExprAt (image σ) (.var (.succ .zero))
              (appExprAt (image σ)
                (appExprAt (image σ)
                  (constAt (image σ) (memberAt (image σ) (writtenUnder (List.replicate 3 expr) h)
                    (InductiveAdmission.firstAt (image σ))))
                  (.var (.succ (.succ .zero))))
                (.var (.succ .zero))))))
        (primitiveAt (image σ))))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, writtenUnder_replicate]; rfl)

theorem liftMember_use (θ : Given liftMemberReading σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 5)
    let e : T B Ω head := kernel! θ (1 : Fin 5)
    let u : T B Ω level := kernel! θ (2 : Fin 5)
    let v : T B Ω level := kernel! θ (3 : Fin 5)
    let t : T B Ω edition := kernel! θ (4 : Fin 5)
    Goes C D hs liftMemberReading σ θ ↔
      (D ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩ ∧ D ⟨Ω, hs, sameLevel v v⟩ →
        D ⟨Ω, hs, headSays (liftHead h v) (saying (liftType h e u v) primitive)⟩) := by
  intro h e u v t
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written h) (quotientAt (image σ) (written e) (written u) (written t))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameLevelAt (image σ) (written v) (written v)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := saysAt (image σ)
      (recursorAt (image σ) (memberAt (image σ) (written h) (InductiveAdmission.firstAt (image σ))) (written v))
      (sayingAt (image σ)
        (piExprAt (image σ) (sortAt (image σ) (written u))
          (piExprAt (image σ)
            (piExprAt (image σ) (.var .zero)
              (piExprAt (image σ) (.var (.succ .zero)) (sortAt (image σ) (zeroAt (image σ)))))
            (piExprAt (image σ) (sortAt (image σ) (writtenUnder (List.replicate 2 expr) v))
              (piExprAt (image σ) (piExprAt (image σ) (.var (.succ (.succ .zero))) (.var (.succ .zero)))
                (piExprAt (image σ)
                  (piExprAt (image σ) (.var (.succ (.succ (.succ .zero))))
                    (piExprAt (image σ) (.var (.succ (.succ (.succ (.succ .zero)))))
                      (piExprAt (image σ)
                        (appExprAt (image σ) (appExprAt (image σ) (.var (.succ (.succ (.succ (.succ .zero)))))
                          (.var (.succ .zero))) (.var .zero))
                        (appExprAt (image σ)
                          (appExprAt (image σ)
                            (appExprAt (image σ)
                              (constAt (image σ)
                                (memberAt (image σ)
                                  (atLevelAt (image σ) (writtenUnder (List.replicate 7 expr) e)
                                    (writtenUnder (List.replicate 7 expr) v))
                                  (InductiveAdmission.firstAt (image σ))))
                              (.var (.succ (.succ (.succ (.succ .zero))))))
                            (appExprAt (image σ) (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))))
                          (appExprAt (image σ) (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))))))
                  (piExprAt (image σ)
                    (appExprAt (image σ)
                      (appExprAt (image σ)
                        (constAt (image σ) (memberAt (image σ) (writtenUnder (List.replicate 5 expr) h)
                          (InductiveAdmission.firstAt (image σ))))
                        (.var (.succ (.succ (.succ (.succ .zero))))))
                      (.var (.succ (.succ (.succ .zero)))))
                    (.var (.succ (.succ (.succ .zero))))))))))
        (primitiveAt (image σ))))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, written_eq,
        writtenUnder_replicate, writtenUnder_replicate, writtenUnder_replicate, writtenUnder_replicate]; rfl)

theorem inductionMember_use (θ : Given inductionMemberReading σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 4)
    let e : T B Ω head := kernel! θ (1 : Fin 4)
    let u : T B Ω level := kernel! θ (2 : Fin 4)
    let t : T B Ω edition := kernel! θ (3 : Fin 4)
    Goes C D hs inductionMemberReading σ θ ↔
      (D ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩ →
        D ⟨Ω, hs, headSays (indHead h) (saying (indType h u) primitive)⟩) := by
  intro h e u t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written h) (quotientAt (image σ) (written e) (written u) (written t))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := saysAt (image σ)
      (inductionAt (image σ) (memberAt (image σ) (written h) (InductiveAdmission.firstAt (image σ))))
      (sayingAt (image σ)
        (piExprAt (image σ) (sortAt (image σ) (written u))
          (piExprAt (image σ)
            (piExprAt (image σ) (.var .zero)
              (piExprAt (image σ) (.var (.succ .zero)) (sortAt (image σ) (zeroAt (image σ)))))
            (piExprAt (image σ)
              (piExprAt (image σ)
                (appExprAt (image σ)
                  (appExprAt (image σ)
                    (constAt (image σ) (memberAt (image σ) (writtenUnder (List.replicate 2 expr) h)
                      (InductiveAdmission.firstAt (image σ))))
                    (.var (.succ .zero)))
                  (.var .zero))
                (sortAt (image σ) (zeroAt (image σ))))
              (piExprAt (image σ)
                (piExprAt (image σ) (.var (.succ (.succ .zero)))
                  (appExprAt (image σ) (.var (.succ .zero))
                    (appExprAt (image σ)
                      (appExprAt (image σ)
                        (appExprAt (image σ)
                          (constAt (image σ)
                            (constructorOfAt (image σ)
                              (memberAt (image σ) (writtenUnder (List.replicate 4 expr) h)
                                (InductiveAdmission.firstAt (image σ)))
                              (InductiveAdmission.firstAt (image σ))))
                          (.var (.succ (.succ (.succ .zero)))))
                        (.var (.succ (.succ .zero))))
                      (.var .zero))))
                (piExprAt (image σ)
                  (appExprAt (image σ)
                    (appExprAt (image σ)
                      (constAt (image σ) (memberAt (image σ) (writtenUnder (List.replicate 4 expr) h)
                        (InductiveAdmission.firstAt (image σ))))
                      (.var (.succ (.succ (.succ .zero)))))
                    (.var (.succ (.succ .zero))))
                  (appExprAt (image σ) (.var (.succ (.succ .zero))) (.var .zero)))))))
        (primitiveAt (image σ))))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq,
        writtenUnder_replicate, writtenUnder_replicate]; rfl)

theorem sameInduction_use (θ : Given sameInductionReading σ B Ω) :
    let d : T B Ω head := kernel! θ (0 : Fin 2)
    let k : T B Ω head := kernel! θ (1 : Fin 2)
    Goes C D hs sameInductionReading σ θ ↔
      (D ⟨Ω, hs, sameHead d k⟩ → D ⟨Ω, hs, sameHead (induction d) (induction k)⟩) := by
  intro d k
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameHeadAt (image σ) (written d) (written k)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := sameHeadAt (image σ) (inductionAt (image σ) (written d))
      (inductionAt (image σ) (written k)))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq, written_eq])

/-! ## Forward availability in `From A` and `reconstructed logicText` -/

private theorem closed_member_holds (C : GuardedPremises.Interpretation B)
    {A : ClosedJudgment Judged B → Prop} :
    ∀ r ∈ allMemberReadings, r.Holds (d := withRules logicText memberRules) B C (From A) := by
  have d : (pageOf logicText).Closed B (From A) := (pageOf logicText).derivesBy_closed
  have all := ((closed_iff_readings (readings_found logic_coded.1) B C (From A)).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) (From A)).mp
      (((pageOf logicText).closed_logic B C (From A)).mpr d))).2
  exact member_holds all

theorem quotientMember_step {A : ClosedJudgment Judged B → Prop}
    {h e : T B Ω head} {u v : T B Ω level} {t : T B Ω edition}
    (said : From A ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩)
    (sort : From A ⟨Ω, hs, classSortAt noSorts t u v⟩) :
    From A ⟨Ω, hs, headSays (quotHead h) (saying (quotType u v) primitive)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have r := closed_member_holds I (A := A) quotientMemberReading (by simp)
  exact (quotientMember_use (C := I) hs noSorts (five (kernel! h) (kernel! e) (kernel! u) (kernel! t) (kernel! v))).mp
    (r _ _ _ hs) ⟨said, sort⟩

theorem quotientMember_from {A : ClosedJudgment Judged B → Prop}
    (X : Places V) (M : Places B.Names)
    {h e : T B Ω head} {u : T B Ω level} {rev : Revision}
    (said : From A ⟨Ω, hs, headSays h (quotientScheme e u rev)⟩) :
    From A ⟨Ω, hs, headSays (quotHead h) (saying (quotType u (answer rev u)) primitive)⟩ := by
  have sort : From A ⟨Ω, hs, asks rev u (answer rev u)⟩ :=
    fun D under _ => QuotientAgreement.available X M under hs rev u
  rw [← classSortAt_noSorts] at sort
  exact quotientMember_step hs said sort

theorem classMember_from {A : ClosedJudgment Judged B → Prop}
    {h e : T B Ω head} {u : T B Ω level} {t : T B Ω edition}
    (said : From A ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩) :
    From A ⟨Ω, hs, headSays (classHead h) (saying (classType h u) primitive)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have r := closed_member_holds I (A := A) classMemberReading (by simp)
  exact (classMember_use (C := I) hs noSorts (four (kernel! h) (kernel! e) (kernel! u) (kernel! t))).mp
    (r _ _ _ hs) said

theorem liftMember_from {A : ClosedJudgment Judged B → Prop}
    {h e : T B Ω head} {u v : T B Ω level} {t : T B Ω edition}
    (said : From A ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩)
    (wf : From A ⟨Ω, hs, sameLevel v v⟩) :
    From A ⟨Ω, hs, headSays (liftHead h v) (saying (liftType h e u v) primitive)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have r := closed_member_holds I (A := A) liftMemberReading (by simp)
  exact (liftMember_use (C := I) hs noSorts (five (kernel! h) (kernel! e) (kernel! u) (kernel! v) (kernel! t))).mp
    (r _ _ _ hs) ⟨said, wf⟩

theorem inductionMember_from {A : ClosedJudgment Judged B → Prop}
    {h e : T B Ω head} {u : T B Ω level} {t : T B Ω edition}
    (said : From A ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩) :
    From A ⟨Ω, hs, headSays (indHead h) (saying (indType h u) primitive)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have r := closed_member_holds I (A := A) inductionMemberReading (by simp)
  exact (inductionMember_use (C := I) hs noSorts (four (kernel! h) (kernel! e) (kernel! u) (kernel! t))).mp
    (r _ _ _ hs) said

theorem sameInduction_from {A : ClosedJudgment Judged B → Prop} {d k : T B Ω head}
    (eq : From A ⟨Ω, hs, sameHead d k⟩) :
    From A ⟨Ω, hs, sameHead (induction d) (induction k)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have r := closed_member_holds I (A := A) sameInductionReading (by simp)
  exact (sameInduction_use (C := I) hs noSorts (two (kernel! d) (kernel! k))).mp (r _ _ _ hs) eq

end Uses

/-! ## Inversion of `InductionMember` and `SameInduction` over `logicText` -/

section SoleInversions

def inductionOp : Nat := evaluated% (operationNames.idxOf "Induction")

def indSaysPos : List Nat := evaluated% (["InductionMember"].map names.idxOf)
def indSaysRest : List Nat := evaluated%
  (["Start", "Level", "TypeMember", "ConstructorMember", "RecursorMember",
    "QuotientMember", "ClassMember", "LiftMember"].map names.idxOf)

def notInductionHead : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ (.node (.inl (.operation i _)) _) _) => i != inductionOp
  | _ => false

def indSaysOther (n : Nat) := Focus.testAt notInductionHead indSaysRest n
kernel_checks indSaysDifferent : indSaysOther below 8

theorem indSays_covers : Focus.Covers (judgment% "says") indSaysPos indSaysRest notInductionHead where
  all := by kernel_reflexivity
  other := indSaysDifferent

def isInductionHead (t : Tree) : Bool := ((firstOf t).bind operationOf).any (· == inductionOp)

theorem indSays_misses (t : SchemeTree) (h : notInductionHead t = true) (ss : List SortCode) (vs : List Tree) :
    isInductionHead (instanceOf ss vs 0 t) = false := by
  match t, h with
  | .node (.inl (.judgment j js)) (.cons n (.node (.inl (.operation i ls)) fs) rest), h =>
    have root : (firstOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n (.node (.inl (.operation i ls)) fs) rest)))).bind operationOf = some i := by kernel_rfl
    unfold isInductionHead
    rw [root, Option.any_some]
    exact bne_iff_ne.mp h |> beq_false_of_ne

def sameIndPos : List Nat := evaluated% (["SameInduction"].map names.idxOf)
def sameIndRest : List Nat := evaluated%
  (["SameStart", "SameLevel", "SameMember", "SameConstructor", "SameRecursor"].map names.idxOf)

def sameIndOther (n : Nat) := Focus.testAt notInductionHead sameIndRest n
kernel_checks sameIndDifferent : sameIndOther below 5

theorem sameInd_covers : Focus.Covers (judgment% "same") sameIndPos sameIndRest notInductionHead where
  all := by kernel_reflexivity
  other := sameIndDifferent

abbrev indSaysRule : List (Scheme H ParametricDecode.Rule) := part logicText.rules indSaysPos
abbrev sameIndRule : List (Scheme H ParametricDecode.Rule) := part logicText.rules sameIndPos

theorem indSays_present :
    [inductionMemberReading.within indSaysRule] =
      (part (found logicText) indSaysPos).map (·.within indSaysRule) := by
  have inside : ∀ i ∈ indSaysPos, i < logicText.rules.length := by
    have ok : indSaysPos.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  have read : readings (withRules logicText indSaysRule) =
      .ok [inductionMemberReading.within indSaysRule] := by kernel_reflexivity
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

theorem sameInd_present :
    [sameInductionReading.within sameIndRule] =
      (part (found logicText) sameIndPos).map (·.within sameIndRule) := by
  have inside : ∀ i ∈ sameIndPos, i < logicText.rules.length := by
    have ok : sameIndPos.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  have read : readings (withRules logicText sameIndRule) =
      .ok [sameInductionReading.within sameIndRule] := by kernel_reflexivity
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

/-- `InductionMember` is the unique introduction for `says(Induction d, S)` in `logicText`. -/
theorem induction_says_iff
    (clean : ∀ a, A a → HeadInstantiation.Clear a)
    (localFacts : ∀ a ∈ hs, HeadInstantiation.Clear a)
    {d : T B Ω head} {S : T B Ω scheme} :
    From A ⟨Ω, hs, headSays (induction d) S⟩ ↔
      ∃ h e u t, d = quotHead h ∧ S = saying (indType h u) primitive ∧
        From A ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩ := by
  obtain ⟨C⟩ := exists_interpretation B
  constructor
  · intro derived
    let Rec (q : Query Judged B) : Prop :=
      (∀ a ∈ q.hypotheses, HeadInstantiation.Clear a) →
        isInductionHead (shape LogicRange.numbers (plain q.conclusion)) = true →
        ∀ d' S', q.conclusion = headSays (induction d') S' →
          ∃ h e u t, d' = quotHead h ∧ S' = saying (indType h u) primitive ∧
            From A ⟨q.context, q.hypotheses, headSays h (quotientSchemeRaw e u t)⟩
    have cl : (pageOf logicText).Closed B (fun q => From A q ∧ Rec q) := by
      refine indSays_covers.closed C (pageOf logicText).derivesBy_closed
        (fun mem hyps _ _ _ eq => False.elim (hyps _ mem (congrArg (·.head.index) eq)))
        (fun _ apart _ _ _ _ eq => False.elim (apart (congrArg (·.head.index) eq))) ?_ ?_
      · intro t h ss vs q shap _ yes
        rw [shap, indSays_misses t h ss vs] at yes
        contradiction
      · have within : (∀ r ∈ part (found logicText) indSaysPos, r.Holds B C (fun q => From A q ∧ Rec q)) ↔
            inductionMemberReading.Holds B C (fun q => From A q ∧ Rec q) := by
          have e : (∀ r ∈ part (found logicText) indSaysPos, r.Holds B C (fun q => From A q ∧ Rec q)) ↔
              (∀ r ∈ [inductionMemberReading.within indSaysRule], r.Holds B C (fun q => From A q ∧ Rec q)) := by
            rw [indSays_present, List.forall_mem_map]; rfl
          rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; rfl
        rw [within]
        intro Γ σ θ hs₀
        refine (inductionMember_use (C := C) hs₀ σ θ).mpr fun prem => ?_
        refine ⟨inductionMember_from hs₀ prem.1, fun _ _ d' S' eq => ?_⟩
        cases eq
        exact ⟨_, _, _, _, rfl, rfl, prem.1⟩
    have res := (derived (fun q => From A q ∧ Rec q) cl ?_).2
    · exact res localFacts (by kernel_rfl) d S rfl
    · intro ps q rule all
      refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1),
        fun _ _ _ _ eq => ?_⟩
      rcases rule with law | line
      · cases law; cases eq
      · cases line with
        | line _ hit => exact False.elim (clean _ hit (congrArg (·.head.index) eq))
  · rintro ⟨h, e, u, t, rfl, rfl, prem⟩
    exact inductionMember_from hs prem

/-- `SameInduction` is the unique introduction for `same(Induction d, k)` in `logicText`. -/
theorem same_induction_iff
    (clean : ∀ a, A a → HeadLevels.Clear a)
    (localFacts : ∀ a ∈ hs, HeadLevels.Clear a)
    {d k : T B Ω head} :
    From A ⟨Ω, hs, sameHead (induction d) k⟩ ↔
      ∃ k', k = induction k' ∧ From A ⟨Ω, hs, sameHead d k'⟩ := by
  obtain ⟨C⟩ := exists_interpretation B
  constructor
  · intro derived
    let Rec (q : Query Judged B) : Prop :=
      (∀ a ∈ q.hypotheses, HeadLevels.Clear a) →
        isInductionHead (shape LogicRange.numbers (plain q.conclusion)) = true →
        ∀ d' k', q.conclusion = sameHead (induction d') k' →
          ∃ k₀, k' = induction k₀ ∧ From A ⟨q.context, q.hypotheses, sameHead d' k₀⟩
    have cl : (pageOf logicText).Closed B (fun q => From A q ∧ Rec q) := by
      refine sameInd_covers.closed C (pageOf logicText).derivesBy_closed
        (fun mem hyps _ _ _ eq => False.elim (hyps _ mem (congrArg (·.head.index) eq)))
        (fun _ apart _ _ _ _ eq => False.elim (apart (congrArg (·.head.index) eq))) ?_ ?_
      · intro t h ss vs q shap _ yes
        rw [shap, indSays_misses t h ss vs] at yes
        contradiction
      · have within : (∀ r ∈ part (found logicText) sameIndPos, r.Holds B C (fun q => From A q ∧ Rec q)) ↔
            sameInductionReading.Holds B C (fun q => From A q ∧ Rec q) := by
          have e : (∀ r ∈ part (found logicText) sameIndPos, r.Holds B C (fun q => From A q ∧ Rec q)) ↔
              (∀ r ∈ [sameInductionReading.within sameIndRule], r.Holds B C (fun q => From A q ∧ Rec q)) := by
            rw [sameInd_present, List.forall_mem_map]; rfl
          rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; rfl
        rw [within]
        intro Γ σ θ hs₀
        refine (sameInduction_use (C := C) hs₀ σ θ).mpr fun prem => ?_
        refine ⟨sameInduction_from hs₀ prem.1, fun _ _ d' k' eq => ?_⟩
        cases eq
        exact ⟨_, rfl, prem.1⟩
    have res := (derived (fun q => From A q ∧ Rec q) cl ?_).2
    · exact res localFacts (by kernel_rfl) d k rfl
    · intro ps q rule all
      refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1),
        fun _ _ _ _ eq => ?_⟩
      rcases rule with law | line
      · cases law; cases eq
      · cases line with
        | line _ hit => exact False.elim (clean _ hit (congrArg (·.head.index) eq))
  · rintro ⟨k', rfl, prem⟩
    exact sameInduction_from hs prem

end SoleInversions

/-! ## Full `says` inversion for all four quotient members via `CodedDerivations` -/

section FullMemberInversion

def saysId : Nat := evaluated% (judgmentNames.idxOf "says")
def levelId : Nat := evaluated% (judgmentNames.idxOf "level")
def memberOp : Nat := evaluated% (operationNames.idxOf "Member")
def ctorOfOp : Nat := evaluated% (operationNames.idxOf "ConstructorOf")
def recOp : Nat := evaluated% (operationNames.idxOf "Recursor")
def inductiveOp : Nat := evaluated% (operationNames.idxOf "Inductive")
def quotientOp : Nat := evaluated% (operationNames.idxOf "Quotient")
def firstOp : Nat := evaluated% (operationNames.idxOf "First")
def primitiveOp : Nat := evaluated% (operationNames.idxOf "Primitive")
def piOp : Nat := evaluated% (operationNames.idxOf "lean:pi")
def sortOp : Nat := evaluated% (operationNames.idxOf "lean:sort")
def zeroOp : Nat := evaluated% (operationNames.idxOf "lean:zero")
def appOp : Nat := evaluated% (operationNames.idxOf "lean:app")
def constOp : Nat := evaluated% (operationNames.idxOf "Const")
def atLevelOp : Nat := evaluated% (operationNames.idxOf "AtLevel")

def allSaysRules : List (Nat × InferenceCode) := evaluated%
  ((((codes.take firstOwn).zipIdx).filter fun c =>
    (judgmentOf c.1.conclusion).any (Nat.beq saysId)).map Prod.swap)

theorem says_scattered : LogicRange.Scattered (Nat.beq saysId) allSaysRules where
  read := by kernel_reflexivity
  only := by kernel_reflexivity

def saysEntryNames : List String :=
  ["Start", "Level", "TypeMember", "ConstructorMember", "RecursorMember",
   "QuotientMember", "ClassMember", "LiftMember", "InductionMember"]

def saysEntryCodes : List InferenceCode := evaluated% (saysEntryNames.map codeOf)

theorem allSays_exact : allSaysRules.map Prod.snd = saysEntryCodes := by kernel_reflexivity

def memberTreeT (h k : Tree) : Tree := .node (.operation memberOp []) (.cons 0 h (.cons 0 k .nil))
def ctorOfTreeT (d i : Tree) : Tree := .node (.operation ctorOfOp []) (.cons 0 d (.cons 0 i .nil))
def recTreeT (d v : Tree) : Tree := .node (.operation recOp []) (.cons 0 d (.cons 0 v .nil))
def firstTreeT : Tree := .node (.operation firstOp []) .nil
def saysTreeT (h S : Tree) : Tree := .node (.judgment saysId []) (.cons 0 h (.cons 0 S .nil))
def classSortTreeT (t u v : Tree) : Tree :=
  .node (.judgment QuotientAgreement.place []) (.cons 0 t (.cons 0 u (.cons 0 v .nil)))
def quotientTreeT (e u t : Tree) : Tree :=
  .node (.operation quotientOp []) (.cons 0 e (.cons 0 u (.cons 0 t .nil)))
def levelEqTreeT (u v : Tree) : Tree :=
  .node (.judgment levelId []) (.cons 0 u (.cons 0 v .nil))
def piTreeT (a b : Tree) : Tree := .node (.operation piOp []) (.cons 0 a (.cons 1 b .nil))
def sortTreeT (l : Tree) : Tree := .node (.operation sortOp []) (.cons 0 l .nil)
def zeroTreeT : Tree := .node (.operation zeroOp []) .nil
def appTreeT (f a : Tree) : Tree := .node (.operation appOp []) (.cons 0 f (.cons 0 a .nil))
def constTreeT (h : Tree) : Tree := .node (.operation constOp []) (.cons 0 h .nil)
def atLevelTreeT (h l : Tree) : Tree := .node (.operation atLevelOp []) (.cons 0 h (.cons 0 l .nil))
def sayingPrimitiveT (A : Tree) : Tree :=
  .node (.operation UnseenValues.saysOperation [])
    (.cons 0 A (.cons 0 (.node (.operation primitiveOp []) .nil) .nil))

def relTreeT : Tree := piTreeT (.idx 0) (piTreeT (.idx 1) (sortTreeT zeroTreeT))
def quotTypeTreeT (u v : Tree) : Tree := piTreeT (sortTreeT u) (piTreeT relTreeT (sortTreeT (v.lift 0 2)))
def classTypeTreeT (h u : Tree) : Tree :=
  piTreeT (sortTreeT u)
    (piTreeT relTreeT
      (piTreeT (.idx 1)
        (appTreeT (appTreeT (constTreeT (memberTreeT (h.lift 0 3) firstTreeT)) (.idx 2)) (.idx 1))))
def liftTypeTreeT (h e u v : Tree) : Tree :=
  piTreeT (sortTreeT u)
    (piTreeT relTreeT
      (piTreeT (sortTreeT (v.lift 0 2))
        (piTreeT (piTreeT (.idx 2) (.idx 1))
          (piTreeT
            (piTreeT (.idx 3)
              (piTreeT (.idx 4)
                (piTreeT (appTreeT (appTreeT (.idx 4) (.idx 1)) (.idx 0))
                  (appTreeT
                    (appTreeT
                      (appTreeT (constTreeT (memberTreeT (atLevelTreeT (e.lift 0 7) (v.lift 0 7)) firstTreeT))
                        (.idx 4))
                      (appTreeT (.idx 3) (.idx 2)))
                    (appTreeT (.idx 3) (.idx 1))))))
            (piTreeT (appTreeT (appTreeT (constTreeT (memberTreeT (h.lift 0 5) firstTreeT)) (.idx 4)) (.idx 3))
              (.idx 3))))))

/-- A head `h` is non-inductive in a coded derivation predicate `R` if `R` never
derives `says(h, Inductive l E r B)`. -/
def NoInductiveAt (R : SequentCode → Prop) (Δ : List SortCode) (hs : List Tree) (h : Tree) : Prop :=
  ∀ l E r B, ¬ R ⟨Δ, hs, saysTreeT h (.node (.operation inductiveOp [])
    (.cons 0 l (.cons 0 E (.cons 0 r (.cons 0 B .nil)))))⟩

/-- For any coded derivation predicate `R`, if `h` cannot say an inductive scheme,
then `Member h k`, `ConstructorOf (Member h k) i`, and `Recursor (Member h k) v`
can only be derived by `QuotientMember`, `ClassMember`, and `LiftMember`. -/
def QuotientSaysInvariant (R : SequentCode → Prop) (q : SequentCode) : Prop :=
  (∀ t ∈ q.hypotheses, statedBy t ≠ some saysId) →
  (∀ h k S, q.conclusion = saysTreeT (memberTreeT h k) S →
    NoInductiveAt R q.context q.hypotheses h →
    ∃ e u t v, k = firstTreeT ∧
      R ⟨q.context, q.hypotheses, saysTreeT h (quotientTreeT e u t)⟩ ∧
      R ⟨q.context, q.hypotheses, classSortTreeT t u v⟩ ∧
      S = sayingPrimitiveT (quotTypeTreeT u v)) ∧
  (∀ h k i S, q.conclusion = saysTreeT (ctorOfTreeT (memberTreeT h k) i) S →
    NoInductiveAt R q.context q.hypotheses h →
    ∃ e u t, k = firstTreeT ∧ i = firstTreeT ∧
      R ⟨q.context, q.hypotheses, saysTreeT h (quotientTreeT e u t)⟩ ∧
      S = sayingPrimitiveT (classTypeTreeT h u)) ∧
  (∀ h k v S, q.conclusion = saysTreeT (recTreeT (memberTreeT h k) v) S →
    NoInductiveAt R q.context q.hypotheses h →
    ∃ e u t, k = firstTreeT ∧
      R ⟨q.context, q.hypotheses, saysTreeT h (quotientTreeT e u t)⟩ ∧
      R ⟨q.context, q.hypotheses, levelEqTreeT v v⟩ ∧
      S = sayingPrimitiveT (liftTypeTreeT h e u v))

theorem invariant_of_outside {R : SequentCode → Prop} {q : SequentCode} {i : Nat}
    (tag : statedBy q.conclusion = some i) (other : Nat.beq i saysId = false) :
    QuotientSaysInvariant R q := by
  have ne : i ≠ saysId := fun eq => Bool.false_ne_true (other.symm.trans (eq ▸ Nat.beq_refl saysId))
  intro _
  refine ⟨fun h k S eq _ => ?_, fun h k i' S eq _ => ?_, fun h k v S eq _ => ?_⟩
  all_goals
    rw [eq] at tag
    exact False.elim (ne (Option.some.inj tag).symm)

theorem invariant_of_hyp {R : SequentCode → Prop} {Δ : List SortCode} {hs : List Tree} {t : Tree}
    (mem : t ∈ hs) : QuotientSaysInvariant R ⟨Δ, hs, t⟩ := by
  intro clean
  refine ⟨fun h k S eq _ => ?_, fun h k i' S eq _ => ?_, fun h k v S eq _ => ?_⟩
  all_goals
    have bad := clean t mem
    change t = _ at eq
    rw [eq] at bad
    exact False.elim (bad rfl)

private theorem supplied_lift_tree (n : Nat) (t : Tree) :
    t.substituteMany (SignatureIndexedABT.Scheme.supplied n []) = t.lift 0 n :=
  (congrArg (fun x => Term.substituteMany (SignatureIndexedABT.Scheme.supplied n []) x)
    (SignatureIndexedABT.Scheme.lift_nothing t).symm).trans
    (SignatureIndexedABT.Scheme.substitute_supplied_lift n [] t)

private theorem supplied_nil_tree (t : Tree) :
    t.substituteMany (SignatureIndexedABT.Scheme.supplied 0 []) = t :=
  (supplied_lift_tree 0 t).trans (SignatureIndexedABT.Scheme.lift_nothing t)

private theorem map_lift_zero (hs : List Tree) : hs.map (·.lift 0 0) = hs :=
  (List.map_congr_left fun x _ => SignatureIndexedABT.Scheme.lift_nothing x).trans (List.map_id hs)

set_option smartUnfolding true in
private theorem says_rules_step {R : SequentCode → Prop} :
    ∀ c ∈ saysEntryCodes,
      ∀ sorts vs Δ hs, (∀ a ∈ c.premises, R (a.sequent sorts vs Δ hs)) →
        QuotientSaysInvariant R ⟨Δ, hs, instanceOf sorts vs 0 c.conclusion⟩ := by
  intro c mem sorts vs Δ hs args _
  simp only [saysEntryCodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- 1. Start
  · refine ⟨fun _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_⟩ <;>
      simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, ctorOfTreeT, recTreeT, saysId, memberOp, ctorOfOp, recOp] at eq
  -- 2. Level
  · refine ⟨fun _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_⟩ <;>
      simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, ctorOfTreeT, recTreeT, saysId, memberOp, ctorOfOp, recOp] at eq
  -- 3. TypeMember
  · refine ⟨fun h k S eq noInd => ?_, fun _ _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_⟩
    · simp only [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, saysId, memberOp, Term.node.injEq, Fields.cons.injEq,
        true_and, and_true, Nat.zero_add, supplied_nil_tree] at eq
      obtain ⟨⟨rfl, _⟩, _⟩ := eq
      have p0 := args _ List.mem_cons_self
      simp only [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
        SortCode.substAll, List.map_nil, List.nil_append, List.length_nil,
        map_lift_zero, Nat.zero_add, supplied_nil_tree] at p0
      exact False.elim (noInd _ _ _ _ (by simpa [saysTreeT, saysId, inductiveOp] using p0))
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, ctorOfTreeT, saysId, ctorOfOp] at eq
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, recTreeT, saysId, recOp] at eq
  -- 4. ConstructorMember
  · refine ⟨fun _ _ _ eq _ => ?_, fun h k i S eq noInd => ?_, fun _ _ _ _ eq _ => ?_⟩
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, saysId, memberOp] at eq
    · simp only [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, ctorOfTreeT, memberTreeT, saysId, ctorOfOp, memberOp, Term.node.injEq,
        Fields.cons.injEq, true_and, and_true, Nat.zero_add, supplied_nil_tree] at eq
      obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := eq
      have p0 := args _ List.mem_cons_self
      simp only [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
        SortCode.substAll, List.map_nil, List.nil_append, List.length_nil,
        map_lift_zero, Nat.zero_add, supplied_nil_tree] at p0
      exact False.elim (noInd _ _ _ _ (by simpa [saysTreeT, saysId, inductiveOp] using p0))
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, recTreeT, saysId, recOp] at eq
  -- 5. RecursorMember
  · refine ⟨fun _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_, fun h k v S eq noInd => ?_⟩
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, saysId, memberOp] at eq
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, ctorOfTreeT, saysId, ctorOfOp] at eq
    · simp only [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, recTreeT, memberTreeT, saysId, recOp, memberOp, Term.node.injEq,
        Fields.cons.injEq, true_and, and_true, Nat.zero_add, supplied_nil_tree] at eq
      obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := eq
      have p0 := args _ List.mem_cons_self
      simp only [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
        SortCode.substAll, List.map_nil, List.nil_append, List.length_nil,
        map_lift_zero, Nat.zero_add, supplied_nil_tree] at p0
      exact False.elim (noInd _ _ _ _ (by simpa [saysTreeT, saysId, inductiveOp] using p0))
  -- 6. QuotientMember
  · refine ⟨fun h k S eq _ => ?_, fun _ _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_⟩
    · simp only [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, saysId, memberOp, Term.node.injEq, Fields.cons.injEq,
        true_and, and_true, Nat.zero_add, supplied_nil_tree] at eq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
      have p0 := args _ List.mem_cons_self
      have p1 := args _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
        SortCode.substAll, List.map_nil, List.nil_append, List.length_nil,
        map_lift_zero, Nat.zero_add, supplied_nil_tree] at p0 p1
      refine ⟨_, _, _, _, rfl, p0, p1, ?_⟩
      simp only [sayingPrimitiveT, quotTypeTreeT, piTreeT, sortTreeT, relTreeT, zeroTreeT,
        UnseenValues.saysOperation, primitiveOp, piOp, sortOp, zeroOp,
        Nat.reduceAdd, supplied_lift_tree]
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, ctorOfTreeT, saysId, ctorOfOp] at eq
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, recTreeT, saysId, recOp] at eq
  -- 7. ClassMember
  · refine ⟨fun _ _ _ eq _ => ?_, fun h k i S eq _ => ?_, fun _ _ _ _ eq _ => ?_⟩
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, saysId, memberOp] at eq
    · simp only [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, ctorOfTreeT, memberTreeT, saysId, ctorOfOp, memberOp, Term.node.injEq,
        Fields.cons.injEq, true_and, and_true, Nat.zero_add, supplied_nil_tree] at eq
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := eq
      have p0 := args _ List.mem_cons_self
      simp only [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
        SortCode.substAll, List.map_nil, List.nil_append, List.length_nil,
        map_lift_zero, Nat.zero_add, supplied_nil_tree] at p0
      refine ⟨_, _, _, rfl, rfl, p0, ?_⟩
      simp only [sayingPrimitiveT, classTypeTreeT, piTreeT, sortTreeT, relTreeT, zeroTreeT,
        appTreeT, constTreeT, memberTreeT, firstTreeT,
        UnseenValues.saysOperation, primitiveOp, piOp, sortOp, zeroOp, appOp, constOp,
        memberOp, firstOp, Nat.reduceAdd, supplied_lift_tree]
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, recTreeT, saysId, recOp] at eq
  -- 8. LiftMember
  · refine ⟨fun _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_, fun h k v S eq _ => ?_⟩
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, saysId, memberOp] at eq
    · simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, ctorOfTreeT, saysId, ctorOfOp] at eq
    · simp only [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, recTreeT, memberTreeT, saysId, recOp, memberOp, Term.node.injEq,
        Fields.cons.injEq, true_and, and_true, Nat.zero_add, supplied_nil_tree] at eq
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := eq
      have p0 := args _ List.mem_cons_self
      have p1 := args _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
        SortCode.substAll, List.map_nil, List.nil_append, List.length_nil,
        map_lift_zero, Nat.zero_add, supplied_nil_tree] at p0 p1
      refine ⟨_, _, _, rfl, p0, p1, ?_⟩
      simp only [sayingPrimitiveT, liftTypeTreeT, piTreeT, sortTreeT, relTreeT, zeroTreeT,
        appTreeT, constTreeT, memberTreeT, atLevelTreeT, firstTreeT,
        UnseenValues.saysOperation, primitiveOp, piOp, sortOp, zeroOp, appOp, constOp,
        memberOp, atLevelOp, firstOp, Nat.reduceAdd, supplied_lift_tree]
  -- 9. InductionMember
  · refine ⟨fun _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_, fun _ _ _ _ eq _ => ?_⟩ <;>
      simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
        saysTreeT, memberTreeT, ctorOfTreeT, recTreeT, saysId, memberOp, ctorOfOp, recOp] at eq

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
  (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)}

private abbrev tr {s : Ty H V} (t : T B Ω s) : Tree := (coding LogicRange.numbers X M).tree t

/-- Existential coding of a query predicate `D` into `SequentCode`.
Membership witnesses an actual well-typed query in `D`, ruling out ill-sorted
trees and yielding typed witnesses for premises on inversion. -/
def Coded {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) (D : Query Judged B → Prop) (q : SequentCode) : Prop :=
  ∃ q₀ : Query Judged B, codeSequent X M LogicRange.numbers (allProved q₀) = q ∧ D q₀

private theorem allAlone_allProved {V : Type} {B : Frame (Constructor.signature Terms V)}
    (q : Query Judged B) : allAlone (allProved q) = q := by
  obtain ⟨Γ, hs, j⟩ := q
  have h1 : hs.map (alone ∘ plain) = hs := by
    induction hs with
    | nil => rfl
    | cons a as ih =>
      obtain ⟨⟨i, σ⟩, args⟩ := a
      exact congrArg (List.cons _) ih
  obtain ⟨⟨i, σ⟩, args⟩ := j
  simp only [allAlone, allProved, List.map_map, h1]
  rfl

theorem coded_iff {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {D : Query Judged B → Prop} {q₀ : Query Judged B} :
    Coded X M D (codeSequent X M LogicRange.numbers (allProved q₀)) ↔ D q₀ := by
  constructor
  · rintro ⟨q₁, same, ok⟩
    have eqA := congrArg allAlone (codeSequent_injective same)
    have eq1 : q₁ = q₀ := (allAlone_allProved q₁).symm.trans (eqA.trans (allAlone_allProved q₀))
    exact eq1 ▸ ok
  · intro ok
    exact ⟨q₀, rfl, ok⟩

private theorem claims_ne_says (c : (claims H).Site) :
    Nat.beq (LogicRange.numbers.judgment (.inr c)) saysId = false := by
  rcases c with (⟨_ | _⟩ | _ | _) <;> decide +kernel

omit [DecidableEq V] in
include X M in
/-- Full inversion of `QuotientMember`, `ClassMember`, and `LiftMember` over the
entire `reconstructed logicText`, requiring only that external lines and local
hypotheses do not assert `says`. -/
theorem quotient_members_invert {A : ClosedJudgment Judged B → Prop}
    (cleanA : ∀ a, A a → HeadInstantiation.Clear a)
    {hs : Facts Judged B Ω} {j : J B Ω}
    (derived : From A ⟨Ω, hs, j⟩) :
    QuotientSaysInvariant (Coded X M (From A))
      (codeSequent X M LogicRange.numbers (allProved (rs := Judged) (B := B) ⟨Ω, hs, j⟩)) := by
  let D : Query Judged B → Prop := From A
  let R : SequentCode → Prop := Coded X M D
  let Q : Query Judged B → Prop := fun q =>
    D q ∧ QuotientSaysInvariant R (codeSequent X M LogicRange.numbers (allProved q))
  have dClosed : (pageOf logicText).Closed B D := (pageOf logicText).derivesBy_closed
  have dRec : (pageOf logicText).proving.Closed B (Recorded D) :=
    (pageOf logicText).closed_recorded.mpr dClosed
  have allP_allA : ∀ q₀ : Query (JudgmentsWithProofs.table Judged (nothing H)) B, allProved (allAlone q₀) = q₀ := by
    intro q₀
    obtain ⟨q', hq'⟩ := exists_allProved q₀
    rw [← hq', allAlone_allProved]
  have qClosed : (pageOf logicText).Closed B Q := by
    have hP : (pageOf logicText).proving.Closed B (fun q => Q (allAlone q)) := by
      refine ⟨?_, ?_⟩
      · intro Γ hs₀ j₀ mem
        refine ⟨dRec.hypothesis mem, ?_⟩
        exact (congrArg (fun q => QuotientSaysInvariant R (codeSequent X M LogicRange.numbers q))
          (allP_allA ⟨Γ, hs₀, j₀⟩)).mpr (invariant_of_hyp (List.mem_map_of_mem mem))
      · intro s Ω₀ σ θ hs₀ premises _
        have dPrem : ∀ a ∈ (pageOf logicText).proving.asks s,
            Recorded D (JudgmentsWithProofs.premise σ a.hypotheses (plain a.judgment) θ hs₀) :=
          fun a mem => (premises a mem).1
        have dRes := dRec.rule s σ θ hs₀ dPrem (fun _ mem => (checks_nothing mem).elim)
        refine ⟨dRes, ?_⟩
        refine (congrArg (fun q => QuotientSaysInvariant R (codeSequent X M LogicRange.numbers q))
          (allP_allA ⟨Ω₀, hs₀, SuppliedJudgments.answer σ θ ((pageOf logicText).proving.conclusion s)⟩)).mpr ?_
        obtain ⟨Y, L, hCode⟩ := codeOfSite LogicRange.logicFormers s
        have known : SortsAre LogicRange.numbers.formers Y.number X.number
            ((Y.all.map σ).map (codeTy LogicRange.numbers.formers X.number)) σ := fun w => by
          rw [List.map_map, List.getElem?_map, Y.found]
          rfl
        let us : List (Value B Ω₀) := L.all.map fun n =>
          ⟨((((pageOf logicText).proving.frame s).arity n).1.map (Ty.subst σ),
            (((pageOf logicText).proving.frame s).arity n).2.subst σ), θ n⟩
        have valuesAre : ValuesAre LogicRange.numbers X M L.number
            (valueTrees LogicRange.numbers X M us) θ := fun n => by
          rw [valueTrees, List.map_map, List.getElem?_map, L.found]
          rfl
        have conclEq : codeSequent X M LogicRange.numbers
            ⟨Ω₀, hs₀, SuppliedJudgments.answer σ θ ((pageOf logicText).proving.conclusion s)⟩ =
            ⟨Ω₀.map (codeTy LogicRange.numbers.formers X.number),
              hs₀.map (codeJudgment LogicRange.numbers X M),
              instanceOf ((Y.all.map σ).map (codeTy LogicRange.numbers.formers X.number))
                (valueTrees LogicRange.numbers X M us) 0 (LogicRange.codeOfReading s.reading).conclusion⟩ := by
          unfold LogicRange.codeOfReading
          rw [← hCode]
          exact congrArg (SequentCode.mk _ _) (code_answer known valuesAre _)
        refine (congrArg (QuotientSaysInvariant R) conclEq).mpr ?_
        have rPrem : ∀ p ∈ (LogicRange.codeOfReading s.reading).premises,
            R (p.sequent ((Y.all.map σ).map (codeTy LogicRange.numbers.formers X.number))
              (valueTrees LogicRange.numbers X M us)
              (Ω₀.map (codeTy LogicRange.numbers.formers X.number))
              (hs₀.map (codeJudgment LogicRange.numbers X M))) := by
          intro p mem
          unfold LogicRange.codeOfReading at mem
          rw [← hCode] at mem
          obtain ⟨a, there, rfl⟩ := List.mem_map.mp mem
          let qa := JudgmentsWithProofs.premise σ a.hypotheses (plain a.judgment) θ hs₀
          refine ⟨allAlone qa, ?_, (premises a there).1⟩
          exact (congrArg (codeSequent X M LogicRange.numbers) (allP_allA qa)).trans
            (codeSequent_premise known valuesAre a hs₀)
        let j_s := (pageOf logicText).conclusion s
        let idx := LogicRange.numbers.judgment j_s.head.index
        by_cases selected : Nat.beq idx saysId = true
        · cases h : j_s.head.index with
          | inl k =>
            have sel : Nat.beq k.val saysId = true := by
              unfold idx at selected; rw [h] at selected; exact selected
            have inEntries : LogicRange.codeOfReading s.reading ∈ saysEntryCodes := by
              rw [← allSays_exact]
              exact says_scattered.contains s h (Nat.beq_eq.mpr (Nat.beq_eq.mp sel).symm)
            exact says_rules_step _ inEntries _ _ _ _ rPrem
          | inr c =>
            exfalso
            unfold idx at selected; rw [h, claims_ne_says c] at selected; contradiction
        · have states : judgmentOf (LogicRange.codeOfReading s.reading).conclusion = some idx := by
            rw [← (codeOfSite LogicRange.logicFormers s).conclusion_eq, judgmentOf_code]; rfl
          exact invariant_of_outside (statedBy_instanceOf _ _ 0 states)
            (Bool.not_eq_true _ |>.mp selected)
    have hClosed := ((pageOf logicText).closed_proving (fun q => Q (allAlone q))).mp hP
    have hEq : (fun q => Q (allAlone (allProved q))) = Q := funext fun q => congrArg Q (allAlone_allProved q)
    exact hEq ▸ hClosed
  refine (derived Q qClosed ?_).2
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), ?_⟩
  rcases rule with law | line
  · cases law; exact invariant_of_outside (statedBy_code LogicRange.numbers X M (plain _)) (claims_ne_says _)
  · cases line with
    | @line Γ₀ _ a hit =>
      have cl := cleanA a hit
      have ne : LogicRange.numbers.judgment (everywhere Γ₀ a).head.index ≠ saysId := by
        change LogicRange.numbers.judgment a.head.index ≠ saysId
        cases h : a.head.index with
        | inl i =>
          intro eq
          apply cl
          rw [h]
          exact congrArg Sum.inl (Fin.ext eq)
        | inr c =>
          intro eq
          have bad := claims_ne_says c
          rw [eq] at bad
          exact Bool.false_ne_true (bad.symm.trans (Nat.beq_refl saysId))
      exact invariant_of_outside (statedBy_code LogicRange.numbers X M (plain (everywhere Γ₀ a)))
        (beq_false_of_ne ne)

end FullMemberInversion

/-! ## Bidirectional specification on libraries and separating controls -/

section LibrarySpecification

open Files (Names Issued)
open HeadLevels (instanceAt localContext origin)

variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
  (Δ : List (Ty H Empty)) {U : Nat}
  {lib : List (N × Files.Says N)} {q : N} {ls : List VLevel}
  {hs : Facts LogicRange.Judged (Names N) (LevelAgreement.context Δ U)}

private theorem tree_underN_eq {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)} (n : Nat) {s : Ty H V} (t : T B Ω s) :
    (coding LogicRange.numbers X M).tree (underN n t) = ((coding LogicRange.numbers X M).tree t).lift 0 n := by
  rw [underN_eq_rename, (coding LogicRange.numbers X M).tree_weaken (List.replicate n expr) t,
    List.length_replicate]

private theorem code_quotType {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)}
    (u v : T B Ω level) :
    (coding LogicRange.numbers X M).tree (quotType u v) =
      quotTypeTreeT ((coding LogicRange.numbers X M).tree u) ((coding LogicRange.numbers X M).tree v) := by
  change piTreeT (sortTreeT ((coding LogicRange.numbers X M).tree u))
    (piTreeT relTreeT (sortTreeT ((coding LogicRange.numbers X M).tree (underN 2 v)))) = _
  rw [tree_underN_eq]; rfl

private theorem code_classType {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)}
    (h : T B Ω head) (u : T B Ω level) :
    (coding LogicRange.numbers X M).tree (classType h u) =
      classTypeTreeT ((coding LogicRange.numbers X M).tree h) ((coding LogicRange.numbers X M).tree u) := by
  change piTreeT (sortTreeT ((coding LogicRange.numbers X M).tree u))
    (piTreeT relTreeT
      (piTreeT (.idx 1)
        (appTreeT (appTreeT (constTreeT (memberTreeT ((coding LogicRange.numbers X M).tree (underN 3 h)) firstTreeT))
          (.idx 2)) (.idx 1)))) = _
  rw [tree_underN_eq]; rfl

private theorem code_liftType {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)}
    (h e : T B Ω head) (u v : T B Ω level) :
    (coding LogicRange.numbers X M).tree (liftType h e u v) =
      liftTypeTreeT ((coding LogicRange.numbers X M).tree h) ((coding LogicRange.numbers X M).tree e)
        ((coding LogicRange.numbers X M).tree u) ((coding LogicRange.numbers X M).tree v) := by
  change piTreeT (sortTreeT ((coding LogicRange.numbers X M).tree u))
    (piTreeT relTreeT
      (piTreeT (sortTreeT ((coding LogicRange.numbers X M).tree (underN 2 v)))
        (piTreeT (piTreeT (.idx 2) (.idx 1))
          (piTreeT
            (piTreeT (.idx 3)
              (piTreeT (.idx 4)
                (piTreeT (appTreeT (appTreeT (.idx 4) (.idx 1)) (.idx 0))
                  (appTreeT
                    (appTreeT
                      (appTreeT (constTreeT (memberTreeT (atLevelTreeT
                        ((coding LogicRange.numbers X M).tree (underN 7 e))
                        ((coding LogicRange.numbers X M).tree (underN 7 v))) firstTreeT))
                        (.idx 4))
                      (appTreeT (.idx 3) (.idx 2)))
                    (appTreeT (.idx 3) (.idx 1))))))
            (piTreeT (appTreeT (appTreeT (constTreeT (memberTreeT
              ((coding LogicRange.numbers X M).tree (underN 5 h)) firstTreeT)) (.idx 4)) (.idx 3))
              (.idx 3)))))) = _
  rw [tree_underN_eq, tree_underN_eq, tree_underN_eq, tree_underN_eq]; rfl

private theorem quotScheme_ne_inductive {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)}
    (e : T B Ω head) (u : T B Ω level) (rev : Revision) (l E r B' : Tree) :
    (coding LogicRange.numbers X M).tree (quotientScheme e u rev) ≠
      .node (.operation inductiveOp []) (.cons 0 l (.cons 0 E (.cons 0 r (.cons 0 B' .nil)))) := by
  intro eq
  cases rev <;> cases eq

private theorem claims_ne_classSort (c : (claims H).Site) :
    Nat.beq (LogicRange.numbers.judgment (.inr c)) QuotientAgreement.place = false := by
  rcases c with (⟨_ | _⟩ | _ | _) <;> decide +kernel

private theorem unpack_says_coded {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
    {D : Query Judged B → Prop} {hT ST : Tree}
    (hit : Coded X M D ⟨Ω.map (codeTy LogicRange.numbers.formers X.number),
      (hs.map plain).map (codeJudgment LogicRange.numbers X M), saysTreeT hT ST⟩) :
    ∃ (h : T B Ω head) (S : T B Ω scheme),
      (coding LogicRange.numbers X M).tree h = hT ∧
      (coding LogicRange.numbers X M).tree S = ST ∧
      D ⟨Ω, hs, headSays h S⟩ := by
  obtain ⟨⟨Ω', hs', j'⟩, eq, ok⟩ := hit
  obtain ⟨hΩ, hHs, hJ⟩ := SequentCode.mk.inj eq
  obtain rfl := List.map_injective_iff.mpr (codeTy_injective LogicRange.numbers.formers X) hΩ
  obtain rfl := map_plain_injective (List.map_injective_iff.mpr (codeJudgment_injective LogicRange.numbers X M) hHs)
  obtain ⟨⟨k, σ⟩, args⟩ := j'
  cases k with
  | inr c =>
    exfalso
    have bad : LogicRange.numbers.judgment (.inr c) = saysId := by
      have := congrArg statedBy hJ
      rw [statedBy_code] at this
      exact Option.some.inj this
    have fls := claims_ne_says c
    rw [bad] at fls
    exact Bool.false_ne_true (fls.symm.trans (Nat.beq_refl saysId))
  | inl i =>
    have hi : i = judgment% "says" := Fin.ext (by
      have := congrArg statedBy hJ
      rw [statedBy_code] at this
      exact Option.some.inj this)
    subst hi
    obtain rfl : σ = noSorts := sorts_none σ
    match args with
    | .cons h (.cons S .nil) =>
      change Term.node _ (.cons 0 ((coding LogicRange.numbers X M).tree h)
        (.cons 0 ((coding LogicRange.numbers X M).tree S) .nil)) =
        Term.node _ (.cons 0 hT (.cons 0 ST .nil)) at hJ
      cases hJ
      exact ⟨h, S, rfl, rfl, ok⟩

private theorem unpack_classSort_coded {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
    {D : Query Judged B → Prop} {tT uT vT : Tree}
    (hit : Coded X M D ⟨Ω.map (codeTy LogicRange.numbers.formers X.number),
      (hs.map plain).map (codeJudgment LogicRange.numbers X M), classSortTreeT tT uT vT⟩) :
    ∃ (t : T B Ω edition) (u v : T B Ω level),
      (coding LogicRange.numbers X M).tree t = tT ∧
      (coding LogicRange.numbers X M).tree u = uT ∧
      (coding LogicRange.numbers X M).tree v = vT ∧
      D ⟨Ω, hs, classSortAt noSorts t u v⟩ := by
  obtain ⟨⟨Ω', hs', j'⟩, eq, ok⟩ := hit
  obtain ⟨hΩ, hHs, hJ⟩ := SequentCode.mk.inj eq
  obtain rfl := List.map_injective_iff.mpr (codeTy_injective LogicRange.numbers.formers X) hΩ
  obtain rfl := map_plain_injective (List.map_injective_iff.mpr (codeJudgment_injective LogicRange.numbers X M) hHs)
  obtain ⟨⟨k, σ⟩, args⟩ := j'
  cases k with
  | inr c =>
    exfalso
    have bad : LogicRange.numbers.judgment (.inr c) = QuotientAgreement.place := by
      have := congrArg statedBy hJ
      rw [statedBy_code] at this
      exact Option.some.inj this
    have fls := claims_ne_classSort c
    rw [bad] at fls
    exact Bool.false_ne_true (fls.symm.trans (Nat.beq_refl QuotientAgreement.place))
  | inl i =>
    have hi : i = judgment% "classSort" := Fin.ext (by
      have := congrArg statedBy hJ
      rw [statedBy_code] at this
      exact Option.some.inj this)
    subst hi
    obtain rfl : σ = noSorts := sorts_none σ
    match args with
    | .cons t (.cons u (.cons v .nil)) =>
      change Term.node _ (.cons 0 ((coding LogicRange.numbers X M).tree t)
        (.cons 0 ((coding LogicRange.numbers X M).tree u)
          (.cons 0 ((coding LogicRange.numbers X M).tree v) .nil))) =
        Term.node _ (.cons 0 tT (.cons 0 uT (.cons 0 vT .nil))) at hJ
      cases hJ
      exact ⟨t, u, v, rfl, rfl, rfl, ok⟩

private theorem local_says_clear
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j) :
    ∀ t ∈ ((localContext M Δ hs).map plain).map (codeJudgment LogicRange.numbers noParameters M),
      statedBy t ≠ some saysId := by
  intro t mem eq
  obtain ⟨j', mem', rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, memJ, rfl⟩ := List.mem_map.mp mem'
  have hi : LogicRange.numbers.judgment j.head.index = saysId := by
    have hst : statedBy (codeJudgment LogicRange.numbers noParameters M (plain (tests := nothing H) j)) =
        some (LogicRange.numbers.judgment j.head.index) :=
      statedBy_code LogicRange.numbers noParameters M (plain j)
    exact Option.some.inj (hst.symm.trans eq)
  rcases List.mem_append.mp memJ with param | other
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp param
    have fls : LogicRange.numbers.judgment (.inl (judgment% "level")) ≠ saysId := by decide +kernel
    exact fls hi
  · have cl := ambient j other
    cases h : j.head.index with
    | inl i =>
      rw [h] at hi
      exact cl (by rw [h]; exact congrArg Sum.inl (Fin.ext hi))
    | inr c =>
      rw [h] at hi
      have fls := claims_ne_says c
      rw [hi] at fls
      exact Bool.false_ne_true (fls.symm.trans (Nat.beq_refl saysId))

include I in
private theorem quotient_head_not_inductive
    (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ l ∈ ls, l.WF U)
    {s : Files.Says N} (mem : (q, s) ∈ lib)
    {e : T (Names N) (LevelAgreement.context Δ U) head}
    {u : T (Names N) (LevelAgreement.context Δ U) level} {rev : Revision}
    (opens : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) s) ls.reverse
      (quotientScheme e u rev)) :
    NoInductiveAt (Coded noParameters M (From (Issued lib)))
      ((LevelAgreement.context Δ U).map (codeTy LogicRange.numbers.formers noParameters.number))
      (((localContext M Δ hs).map plain).map (codeJudgment LogicRange.numbers noParameters M))
      ((coding LogicRange.numbers noParameters M).tree (instanceAt M Δ U q ls)) := by
  intro l E r B' hInd
  obtain ⟨h', S', eqH, eqS, derivedInd⟩ := unpack_says_coded (B := Names N) noParameters M hInd
  have hEq : h' = instanceAt M Δ U q ls := (coding LogicRange.numbers noParameters M).tree_injective eqH
  subst hEq
  have derivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
    (hs := hs) ambient wf).mpr ⟨s, mem, opens⟩
  have sameS : quotientScheme e u rev = S' :=
    HeadInstantiation.unique M I Δ ordered ambient wf derivedQuot ((from_iff I _).mp derivedInd)
  rw [← sameS] at eqS
  exact quotScheme_ne_inductive noParameters M e u rev l E r B' eqS

include I in
private theorem quotient_head_unique_args
    (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ l ∈ ls, l.WF U)
    {s : Files.Says N} (mem : (q, s) ∈ lib)
    {e : T (Names N) (LevelAgreement.context Δ U) head}
    {u : T (Names N) (LevelAgreement.context Δ U) level} {rev : Revision}
    (opens : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) s) ls.reverse
      (quotientScheme e u rev))
    {e' : T (Names N) (LevelAgreement.context Δ U) head}
    {u' : T (Names N) (LevelAgreement.context Δ U) level}
    {t' : T (Names N) (LevelAgreement.context Δ U) edition}
    (other : From (Issued lib) ⟨LevelAgreement.context Δ U, localContext M Δ hs,
      headSays (instanceAt M Δ U q ls) (quotientSchemeRaw e' u' t')⟩) :
    e' = e ∧ u' = u ∧ t' = tag rev := by
  have derivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
    (hs := hs) ambient wf).mpr ⟨s, mem, opens⟩
  have eq := HeadInstantiation.unique M I Δ ordered ambient wf ((from_iff I _).mp other) derivedQuot
  have fields := eq_of_heq (Term.op.inj eq).2
  cases fields
  exact ⟨rfl, rfl, rfl⟩

private theorem classSort_clean_lib :
    ∀ j, Issued lib j → QuotientAgreement.separate j := by
  rintro _ ⟨⟨_, _⟩, _, rfl⟩
  change LogicRange.numbers.judgment (.inl (judgment% "issued")) ≠ QuotientAgreement.place
  decide +kernel

private theorem classSort_clean_local
    (classClean : ∀ j ∈ hs, QuotientAgreement.separate j) :
    ∀ j ∈ localContext M Δ hs, QuotientAgreement.separate j := by
  intro j mem
  rcases List.mem_append.mp mem with param | other
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp param
    change LogicRange.numbers.judgment (.inl (judgment% "level")) ≠ QuotientAgreement.place
    decide +kernel
  · exact classClean j other

/-- **Exact bidirectional specification of `Quot.{u}` (`QuotientMember`)** in any
library with distinct names containing a quotient declaration `q`. -/
theorem quotientMember_iff
    (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧
      LevelAgreement.separate j ∧ QuotientAgreement.separate j)
    (wf : ∀ l ∈ ls, l.WF U)
    {s : Files.Says N} (mem : (q, s) ∈ lib)
    {e : T (Names N) (LevelAgreement.context Δ U) head}
    {u : T (Names N) (LevelAgreement.context Δ U) level} {rev : Revision}
    (opens : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) s) ls.reverse
      (quotientScheme e u rev))
    (S : T (Names N) (LevelAgreement.context Δ U) scheme) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs,
        headSays (quotHead (instanceAt M Δ U q ls)) S⟩ ↔
      S = saying (quotType u (answer rev u)) primitive := by
  have amb3 : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧ LevelAgreement.separate j :=
    fun j h => ⟨(ambient j h).1, (ambient j h).2.1, (ambient j h).2.2.1⟩
  constructor
  · intro derived
    have inv := quotient_members_invert noParameters M HeadInstantiation.clean_lib
      ((from_iff I _).mpr derived)
    have noInd := quotient_head_not_inductive M I Δ ordered amb3 wf mem opens
    obtain ⟨eT, uT, tT, vT, _, hSays, hSort, eqS⟩ :=
      (inv (local_says_clear M Δ (fun j h => (ambient j h).1))).1 _ _ _ rfl noInd
    obtain ⟨h', S', eqH, eqQ, dSays⟩ := unpack_says_coded (B := Names N) noParameters M hSays
    obtain ⟨t', u', v', eqT, eqU, eqV, dSort⟩ := unpack_classSort_coded (B := Names N) noParameters M hSort
    have hh : h' = instanceAt M Δ U q ls := (coding LogicRange.numbers noParameters M).tree_injective eqH
    subst hh
    have hDerivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
      (hs := hs) amb3 wf).mpr ⟨s, mem, opens⟩
    have hSameS : S' = quotientScheme e u rev :=
      HeadInstantiation.unique M I Δ ordered amb3 wf ((from_iff I _).mp dSays) hDerivedQuot
    rw [hSameS] at eqQ
    have hTrees : (coding (A := Names N) LogicRange.numbers noParameters M).tree e = eT ∧
        (coding (A := Names N) LogicRange.numbers noParameters M).tree u = uT ∧
        (coding (A := Names N) LogicRange.numbers noParameters M).tree (tag (Γ := LevelAgreement.context Δ U) rev) = tT := by
      change Term.node _ (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree e)
        (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree u)
          (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree (tag (Γ := LevelAgreement.context Δ U) rev)) .nil))) =
        Term.node _ (.cons 0 eT (.cons 0 uT (.cons 0 tT .nil))) at eqQ
      cases eqQ
      exact ⟨rfl, rfl, rfl⟩
    have ht : t' = tag (Γ := LevelAgreement.context Δ U) rev :=
      (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective (eqT.trans hTrees.2.2.symm)
    have hu : u' = u :=
      (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective (eqU.trans hTrees.2.1.symm)
    subst t'; subst u'
    have dSort' : DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
        ⟨LevelAgreement.context Δ U, localContext M Δ hs, QuotientAgreement.asks rev u v'⟩ :=
      (from_iff I _).mp dSort
    have hv : v' = answer rev u :=
      (QuotientAgreement.derives_iff noParameters M I classSort_clean_lib
        (classSort_clean_local M Δ (fun j h => (ambient j h).2.2.2)) rev u v').mp dSort'
    subst hv
    refine (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective ?_
    have eqS' : (coding (A := Names N) LogicRange.numbers noParameters M).tree S = _ := eqS
    rw [eqS', ← hTrees.2.1, ← eqV]
    exact (congrArg sayingPrimitiveT (code_quotType noParameters M u (answer rev u))).symm
  · rintro rfl
    have derivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
      (hs := hs) amb3 wf).mpr ⟨s, mem, opens⟩
    exact (from_iff I _).mp (quotientMember_from (localContext M Δ hs) noParameters M ((from_iff I _).mpr derivedQuot))

/-- **Exact bidirectional specification of `Quot.mk.{u}` (`ClassMember`)**. -/
theorem classMember_iff
    (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ l ∈ ls, l.WF U)
    {s : Files.Says N} (mem : (q, s) ∈ lib)
    {e : T (Names N) (LevelAgreement.context Δ U) head}
    {u : T (Names N) (LevelAgreement.context Δ U) level} {rev : Revision}
    (opens : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) s) ls.reverse
      (quotientScheme e u rev))
    (S : T (Names N) (LevelAgreement.context Δ U) scheme) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs,
        headSays (classHead (instanceAt M Δ U q ls)) S⟩ ↔
      S = saying (classType (instanceAt M Δ U q ls) u) primitive := by
  constructor
  · intro derived
    have inv := quotient_members_invert noParameters M HeadInstantiation.clean_lib
      ((from_iff I _).mpr derived)
    have noInd := quotient_head_not_inductive M I Δ ordered ambient wf mem opens
    obtain ⟨eT, uT, tT, _, _, hSays, eqS⟩ :=
      (inv (local_says_clear M Δ (fun j h => (ambient j h).1))).2.1 _ _ _ _ rfl noInd
    obtain ⟨h', S', eqH, eqQ, dSays⟩ := unpack_says_coded (B := Names N) noParameters M hSays
    have hh : h' = instanceAt M Δ U q ls := (coding LogicRange.numbers noParameters M).tree_injective eqH
    subst hh
    have hDerivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
      (hs := hs) ambient wf).mpr ⟨s, mem, opens⟩
    have hSameS : S' = quotientScheme e u rev :=
      HeadInstantiation.unique M I Δ ordered ambient wf ((from_iff I _).mp dSays) hDerivedQuot
    rw [hSameS] at eqQ
    change Term.node _ (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree e)
      (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree u)
        (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree (tag (Γ := LevelAgreement.context Δ U) rev)) .nil))) =
      Term.node _ (.cons 0 eT (.cons 0 uT (.cons 0 tT .nil))) at eqQ
    cases eqQ
    refine (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective ?_
    have eqS' : (coding (A := Names N) LogicRange.numbers noParameters M).tree S = _ := eqS
    rw [eqS']
    exact (congrArg sayingPrimitiveT (code_classType noParameters M (instanceAt M Δ U q ls) u)).symm
  · rintro rfl
    have derivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
      (hs := hs) ambient wf).mpr ⟨s, mem, opens⟩
    exact (from_iff I _).mp (classMember_from (localContext M Δ hs) ((from_iff I _).mpr derivedQuot))

/-- **Exact bidirectional specification of `Quot.lift.{u, v}` (`LiftMember`)**
at any well-scoped target universe `v₀`. -/
theorem liftMember_iff
    (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ l ∈ ls, l.WF U) {v₀ : VLevel} (hv : v₀.WF U)
    {s : Files.Says N} (mem : (q, s) ∈ lib)
    {e : T (Names N) (LevelAgreement.context Δ U) head}
    {u : T (Names N) (LevelAgreement.context Δ U) level} {rev : Revision}
    (opens : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) s) ls.reverse
      (quotientScheme e u rev))
    (S : T (Names N) (LevelAgreement.context Δ U) scheme) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs,
        headSays (liftHead (instanceAt M Δ U q ls) (origin M Δ U v₀)) S⟩ ↔
      S = saying (liftType (instanceAt M Δ U q ls) e u (origin M Δ U v₀)) primitive := by
  constructor
  · intro derived
    have inv := quotient_members_invert noParameters M HeadInstantiation.clean_lib
      ((from_iff I _).mpr derived)
    have noInd := quotient_head_not_inductive M I Δ ordered ambient wf mem opens
    obtain ⟨eT, uT, tT, _, hSays, _, eqS⟩ :=
      (inv (local_says_clear M Δ (fun j h => (ambient j h).1))).2.2 _ _ _ _ rfl noInd
    obtain ⟨h', S', eqH, eqQ, dSays⟩ := unpack_says_coded (B := Names N) noParameters M hSays
    have hh : h' = instanceAt M Δ U q ls := (coding LogicRange.numbers noParameters M).tree_injective eqH
    subst hh
    have hDerivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
      (hs := hs) ambient wf).mpr ⟨s, mem, opens⟩
    have hSameS : S' = quotientScheme e u rev :=
      HeadInstantiation.unique M I Δ ordered ambient wf ((from_iff I _).mp dSays) hDerivedQuot
    rw [hSameS] at eqQ
    change Term.node _ (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree e)
      (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree u)
        (.cons 0 ((coding (A := Names N) LogicRange.numbers noParameters M).tree (tag (Γ := LevelAgreement.context Δ U) rev)) .nil))) =
      Term.node _ (.cons 0 eT (.cons 0 uT (.cons 0 tT .nil))) at eqQ
    cases eqQ
    refine (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective ?_
    have eqS' : (coding (A := Names N) LogicRange.numbers noParameters M).tree S = _ := eqS
    rw [eqS']
    exact (congrArg sayingPrimitiveT
      (code_liftType noParameters M (instanceAt M Δ U q ls) e u (origin M Δ U v₀))).symm
  · rintro rfl
    have derivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
      (hs := hs) ambient wf).mpr ⟨s, mem, opens⟩
    have derivedV : DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
        ⟨LevelAgreement.context Δ U, localContext M Δ hs, sameLevel (origin M Δ U v₀) (origin M Δ U v₀)⟩ :=
      LevelAgreement.derives_of_equal (B := Names N) noParameters M I Δ hs
        (LevelInferences.equal_iff.mpr ⟨hv, hv, VLevel.equiv_def.mpr (fun _ => rfl)⟩)
    exact (from_iff I _).mp
      (liftMember_from (localContext M Δ hs) ((from_iff I _).mpr derivedQuot) ((from_iff I _).mpr derivedV))

/-- **Exact bidirectional specification of `Quot.ind.{u}` (`InductionMember`)**. -/
theorem inductionMember_iff
    (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ l ∈ ls, l.WF U)
    {s : Files.Says N} (mem : (q, s) ∈ lib)
    {e : T (Names N) (LevelAgreement.context Δ U) head}
    {u : T (Names N) (LevelAgreement.context Δ U) level} {rev : Revision}
    (opens : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) s) ls.reverse
      (quotientScheme e u rev))
    (S : T (Names N) (LevelAgreement.context Δ U) scheme) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs,
        headSays (indHead (instanceAt M Δ U q ls)) S⟩ ↔
      S = saying (indType (instanceAt M Δ U q ls) u) primitive := by
  have localClear : ∀ j ∈ localContext M Δ hs, HeadInstantiation.Clear j := by
    intro j m
    rcases List.mem_append.mp m with param | other
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp param
      nofun
    · exact (ambient j other).1
  refine (from_iff I _).symm.trans ?_
  rw [induction_says_iff HeadInstantiation.clean_lib localClear]
  constructor
  · rintro ⟨h', e', u', t', eqH, rfl, prem⟩
    have fields := eq_of_heq (Term.op.inj eqH).2
    cases fields
    obtain ⟨_, rfl, _⟩ := quotient_head_unique_args M I Δ ordered ambient wf mem opens prem
    rfl
  · rintro rfl
    have derivedQuot := (HeadInstantiation.obtains_iff M I Δ (lib := lib) (a := q) (ls := ls)
      (hs := hs) ambient wf).mpr ⟨s, mem, opens⟩
    exact ⟨instanceAt M Δ U q ls, e, u, tag rev, rfl, rfl, (from_iff I _).mpr derivedQuot⟩

/-- **Unified correspondence between `Spec.Revision.quotientConstants` and
`reconstructed logicText`** across both editions (`Revision.v436` and
`Revision.v438`): every specification quotient constant has matching name,
universe arity (`1, 1, 2, 1`), `deltaValue? = none` (`Primitive`),
`FieldIndices.Scope.write` type, and exact bidirectional `says` derivation. -/
theorem quotientConstants_correspond
    (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧
      LevelAgreement.separate j ∧ QuotientAgreement.separate j)
    (wf : ∀ l ∈ ls, l.WF U) {v₀ : VLevel} (hv : v₀.WF U)
    {s : Files.Says N} (mem : (q, s) ∈ lib)
    {e : T (Names N) (LevelAgreement.context Δ U) head}
    {u : T (Names N) (LevelAgreement.context Δ U) level} {rev : Revision}
    (opens : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) s) ls.reverse
      (quotientScheme e u rev))
    {env : FieldIndices.Scope (Names N) (LevelAgreement.context Δ U)}
    (sc : QuotientScope env rev (instanceAt M Δ U q ls) e u (origin M Δ U v₀)) :
    ∀ ci ∈ rev.quotientConstants,
      ∃ (k : QuotKind) (A : T (Names N) (LevelAgreement.context Δ U) expr),
        ci = .quotInfo (expectedName k) (expectedUvars k) ci.type k ∧
        ci.deltaValue? = none ∧
        env.write ci.type = some A ∧
        ∀ S, DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
          ⟨LevelAgreement.context Δ U, localContext M Δ hs,
            headSays (headForKind (instanceAt M Δ U q ls) (origin M Δ U v₀) k) S⟩ ↔
          S = saying A primitive := by
  have amb3 : ∀ j ∈ hs, HeadInstantiation.Clear j ∧ HeadLevels.Unissued j ∧ LevelAgreement.separate j :=
    fun j h => ⟨(ambient j h).1, (ambient j h).2.1, (ambient j h).2.2.1⟩
  intro ci hci
  obtain ⟨k, hInfo, hDelta, hWrite⟩ := spec_constants_match sc ci hci
  refine ⟨k, typeForKind rev (instanceAt M Δ U q ls) e u (origin M Δ U v₀) k, hInfo, hDelta, hWrite, fun S => ?_⟩
  cases k with
  | type => exact quotientMember_iff M I Δ ordered ambient wf mem opens S
  | ctor => exact classMember_iff M I Δ ordered amb3 wf mem opens S
  | lift => exact liftMember_iff M I Δ ordered amb3 wf hv mem opens S
  | ind => exact inductionMember_iff M I Δ ordered amb3 wf mem opens S

/-! ## Separating controls across both editions -/

/-- Separating controls on `reconstructed logicText`:
1. At `u = .zero`, `QuotientMember` separates `.v436` (`Sort 0`) from `.v438`
   (`Sort (max 1 0)`) and rejects `.max .zero .zero` on `.v436` as well as
   swapped edition sorts on both editions.
2. None of the four quotient members can say a `Defined` value (no delta unfolding). -/
theorem controls_edition_separation
    {e : T (Names N) (LevelAgreement.context Δ 0) head}
    (lib436 lib438 : List (N × Files.Says N))
    (ord436 : (lib436.map (·.1)).Nodup) (ord438 : (lib438.map (·.1)).Nodup)
    {s436 s438 : Files.Says N}
    (mem436 : (q, s436) ∈ lib436) (mem438 : (q, s438) ∈ lib438)
    (open436 : HeadInstantiation.Opens (origin M Δ 0)
      (HeadInstantiation.inContext (LevelAgreement.context Δ 0) s436) []
      (quotientScheme e (origin M Δ 0 .zero) .v436))
    (open438 : HeadInstantiation.Opens (origin M Δ 0)
      (HeadInstantiation.inContext (LevelAgreement.context Δ 0) s438) []
      (quotientScheme e (origin M Δ 0 .zero) .v438)) :
    let h := instanceAt M Δ 0 q []
    let u0 := origin M Δ 0 .zero
    let derivesOn := fun (lib : List (N × Files.Says N)) (S : T (Names N) (LevelAgreement.context Δ 0) scheme) =>
      DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
        ⟨LevelAgreement.context Δ 0, localContext M Δ (U := 0) [], headSays (quotHead h) S⟩
    derivesOn lib436 (saying (quotType u0 (origin M Δ 0 .zero)) primitive) ∧
    ¬ derivesOn lib436 (saying (quotType u0 (origin M Δ 0 (.max (.succ .zero) .zero))) primitive) ∧
    ¬ derivesOn lib436 (saying (quotType u0 (origin M Δ 0 (.max .zero .zero))) primitive) ∧
    derivesOn lib438 (saying (quotType u0 (origin M Δ 0 (.max (.succ .zero) .zero))) primitive) ∧
    ¬ derivesOn lib438 (saying (quotType u0 (origin M Δ 0 .zero)) primitive) ∧
    (∀ A body, ¬ derivesOn lib438 (saying A (defined body))) := by
  dsimp only
  have h436 := fun S => quotientMember_iff M I Δ (U := 0) (lib := lib436) (q := q) (ls := [])
    (hs := []) ord436 (fun _ h => nomatch h) (fun _ h => nomatch h) mem436 open436 S
  have h438 := fun S => quotientMember_iff M I Δ (U := 0) (lib := lib438) (q := q) (ls := [])
    (hs := []) ord438 (fun _ h => nomatch h) (fun _ h => nomatch h) mem438 open438 S
  have ans436 : answer .v436 (origin M Δ 0 .zero) = origin M Δ 0 .zero := rfl
  have ans438 : answer .v438 (origin M Δ 0 .zero) = origin M Δ 0 (.max (.succ .zero) .zero) := rfl
  have quotType_v_inj : ∀ {v₁ v₂ : T (Names N) (LevelAgreement.context Δ 0) level},
      saying (quotType (origin M Δ 0 .zero) v₁) primitive =
        saying (quotType (origin M Δ 0 .zero) v₂) primitive →
      (LevelAgreement.tree noParameters M v₁).lift 0 2 =
        (LevelAgreement.tree noParameters M v₂).lift 0 2 := by
    intro v₁ v₂ eq
    have hA := (UnseenValues.saying_injective eq).1
    have eqT := congrArg (coding LogicRange.numbers noParameters M).tree hA
    rw [code_quotType, code_quotType] at eqT
    simp only [quotTypeTreeT, piTreeT, sortTreeT, Term.node.injEq, Fields.cons.injEq,
      true_and, and_true] at eqT
    exact eqT
  refine ⟨(h436 _).mpr (by rw [ans436]), ?_, ?_, (h438 _).mpr (by rw [ans438]), ?_, ?_⟩
  · intro bad
    have hV := quotType_v_inj ((h436 _).mp bad)
    rw [ans436] at hV
    change (LevelAgreement.tree (B := Names N) noParameters M (LevelAgreement.encode _ (.max (.succ .zero) .zero))).lift 0 2 =
      (LevelAgreement.tree (B := Names N) noParameters M (LevelAgreement.encode _ .zero)).lift 0 2 at hV
    rw [LevelAgreement.tree_encode, LevelAgreement.tree_encode] at hV
    cases hV
  · intro bad
    have hV := quotType_v_inj ((h436 _).mp bad)
    rw [ans436] at hV
    change (LevelAgreement.tree (B := Names N) noParameters M (LevelAgreement.encode _ (.max .zero .zero))).lift 0 2 =
      (LevelAgreement.tree (B := Names N) noParameters M (LevelAgreement.encode _ .zero)).lift 0 2 at hV
    rw [LevelAgreement.tree_encode, LevelAgreement.tree_encode] at hV
    cases hV
  · intro bad
    have hV := quotType_v_inj ((h438 _).mp bad)
    rw [ans438] at hV
    change (LevelAgreement.tree (B := Names N) noParameters M (LevelAgreement.encode _ .zero)).lift 0 2 =
      (LevelAgreement.tree (B := Names N) noParameters M (LevelAgreement.encode _ (.max (.succ .zero) .zero))).lift 0 2 at hV
    rw [LevelAgreement.tree_encode, LevelAgreement.tree_encode] at hV
    cases hV
  · intro A body bad
    have eq := (h438 _).mp bad
    have hv := (UnseenValues.saying_injective eq).2
    have hTree := congrArg (coding LogicRange.numbers noParameters M).tree hv
    cases hTree

/-- Shared tail invariance and `Quot.sound` revision pinning controls:
the non-`Quot` member lookups are unchanged across `.v436` and `.v438`, while
`Quot.sound` accepts only the matching revision's canonical type. -/
theorem controls_tail_and_sound (E : Spec.Env) (rev w : Revision) (inst : rev.Installed E) :
    (∀ n, n ≠ quotName → (Revision.install .v436 E).lookup n = (Revision.install .v438 E).lookup n) ∧
    (w.checkSound E 1 w.soundType = true ↔ w = rev) ∧
    (¬ Revision.quotSort .v438 .zero ≈ Revision.quotSort .v436 .zero) := by
  refine ⟨fun n ne => Revision.install_unchanged .v436 .v438 E ne, ?_, Revision.quotSort_prop⟩
  rw [inst.checkSound_exact]
  constructor
  · rintro ⟨rfl, _, _⟩; rfl
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩

end LibrarySpecification

end QuotientMembers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
