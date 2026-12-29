module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DigitSubstitution
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordVocabulary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedTarget
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading numerals by value and fixed recursors by their public coordinates

The same number may have several spellings. A fixed recursor may
show an expression for zero in place of its omitted level. Both
carry the owner specified by the directory. All expression forms
retain their original binding structure. This reading agrees with
the printer on its image and uniquely determines the expression
whenever the names in use are distinct.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open Articles (Terms)
open UnseenValues (expr head level const sortAt)
open CodedDerivations (Places)
open Files (Names)
open RecursorSubstitution (Map apply)
open Arithmetic (digits numeral)
open ParametricSource (ParameterTerms)
open SelectedSpine (TermAt)
open FamilyIndices (R move)
open FieldIndices (Scope)
open ScopeReflection (Slots Separates Rendered)
open Spec (Expr)
open AppliedFamily (field appAt)
open Elimination (under)
open LiteralSyntax (number written seqBytes)
open _root_.Lean (Name)

namespace ValueWords

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {M : Places N} {U other : Nat}
    {P Q : Name → Prop} {src dst : Scope (Names N) Γ} {a : TermAt N Γ}
    {x y : Expr}

structure Encoding (env : Scope (Names N) Γ) : Prop where
  numeric : ∀ n, ∃ h, env.literalAt (.natVal n) = number h (numeral n)
  text : ∀ s, ∃ h bytes, env.literalAt (.strVal s) = written h bytes

theorem Encoding.known {h k : T (Names N) Γ head}
    (literals : src.literalAt = LiteralSyntax.encode h k) : Encoding src where
  numeric n := ⟨h,by rw [literals]; rfl⟩
  text s := ⟨k,_,by rw [literals]; rfl⟩

theorem numeral_fixed (ρ : R (Names N) Γ Δ) (n : Nat) :
    rename ρ (numeral n) = numeral n := by
  rw [← bind_var_eq_rename]
  exact RecordVocabulary.numeral_fixed _ _

theorem number_fixed (ρ : R (Names N) Γ Δ) (h : T (Names N) Γ head) (n : Nat) :
    rename ρ (number h (numeral n)) = number (rename ρ h) (numeral n) :=
  congrArg (number (rename ρ h)) (numeral_fixed ρ n)

theorem Encoding.move (ok : Encoding src) (ρ : R (Names N) Γ Δ) :
    Encoding (FamilyIndices.move ρ src) where
  numeric n := by
    obtain ⟨h,eq⟩ := ok.numeric n
    exact ⟨_,(congrArg (rename ρ) eq).trans (number_fixed ρ h n)⟩
  text s := by
    obtain ⟨h,bytes,eq⟩ := ok.text s
    exact ⟨rename ρ h,rename ρ bytes,congrArg (rename ρ) eq⟩

theorem Encoding.push (ok : Encoding src) : Encoding src.push where
  numeric := (ok.move (Δ := expr :: Γ) (fun _ x => .succ x)).numeric
  text := (ok.move (Δ := expr :: Γ) (fun _ x => .succ x)).text

inductive Word (M : Places N) (other U : Nat) (P : Name → Prop) :
    {Ω : List (Ty H Empty)} → Scope (Names N) Ω → TermAt N Ω → Expr → Prop where
  | slot {Ω} {env : Scope (Names N) Ω} {i x} :
      env.localAt i = some (.var x) → Word M other U P env (.var x) (.bvar i)
  | sortLevel {Ω} {env : Scope (Names N) Ω} {l : Lean4Lean.VLevel} {a} :
      l.WF U → env.universeAt l = a → Word M other U P env (sortAt noSorts a) (.sort l)
  | name {Ω} {env : Scope (Names N) Ω} {c h} {ls : List Lean4Lean.VLevel} :
      P c → (∀ l ∈ ls, l.WF U) → FixedTarget.Form U env c ls h → Word M other U P env (const h) (.const c ls)
  | numeric {Ω} {env : Scope (Names N) Ω} {h : T (Names N) Ω head} {n}
      {d : T (Names N) Ω digits} :
      DigitSubstitution.number M other d = n → env.literalAt (.natVal n) = number h (numeral n) →
      Word M other U P env (Scope.literal (number h d)) (.lit (.natVal n))
  | text {Ω} {env : Scope (Names N) Ω} {s h bytes} :
      env.literalAt (.strVal s) = written h bytes →
      Word M other U P env (Scope.literal (written h bytes)) (.lit (.strVal s))
  | app {Ω} {env : Scope (Names N) Ω} {a b x y} :
      Word M other U P env a x → Word M other U P env b y →
      Word M other U P env (appAt noSorts a b) (.app x y)
  | abstraction {Ω} {env : Scope (Names N) Ω} {a b x y} :
      Word M other U P env a x → Word M other U P env.push b y →
      Word M other U P env (Scope.lam a b) (.lam x y)
  | product {Ω} {env : Scope (Names N) Ω} {a b x y} :
      Word M other U P env a x → Word M other U P env.push b y →
      Word M other U P env (field a b) (.forallE x y)
  | shared {Ω} {env : Scope (Names N) Ω} {a b c x y z} :
      Word M other U P env a x → Word M other U P env b y → Word M other U P env.push c z →
      Word M other U P env (Scope.bind a b c) (.letE x y z)
  | fieldAt {Ω} {env : Scope (Names N) Ω} {c i x a j k b} :
      P c → env.recordAt c = (a,j) → Scope.position i = k → Word M other U P env b x →
      Word M other U P env (ProjectionInputs.projectAt noSorts a j k b) (.proj c i x)

theorem Word.scope (read : Word M other U P src a x) : x.LevelWF U ∧ x.NamesIn P := by
  induction read with
  | slot | numeric | text => exact ⟨trivial,trivial⟩
  | sortLevel wf _ => exact ⟨wf,trivial⟩
  | name active wf _ => exact ⟨wf,active⟩
  | app _ _ l r | abstraction _ _ l r | product _ _ l r =>
    exact ⟨⟨l.1,r.1⟩,l.2,r.2⟩
  | shared _ _ _ l m r => exact ⟨⟨l.1,m.1,r.1⟩,l.2,m.2,r.2⟩
  | fieldAt live _ _ _ h => exact ⟨h.1,live,h.2⟩

theorem Word.across (left : Word M other U P src a x) (right : Word M other U Q dst a y)
    (ok : Separates U P Q src dst) (same : src.constantAt = dst.constantAt) : x = y := by
  induction left generalizing y with
  | slot fromLeft =>
    cases right with
    | slot fromRight => exact congrArg Expr.bvar (ok.slot _ _ _ fromLeft fromRight)
  | sortLevel wf q =>
    cases right with
    | sortLevel valid v => exact congrArg Expr.sort (ok.level _ _ wf valid (q.trans v.symm))
  | name p wf h =>
    cases right with
    | name q valid k =>
      obtain ⟨eq,es⟩ := ok.name _ _ _ _ p q wf valid (h.unique k same)
      exact congrArg₂ Expr.const eq es
  | numeric value _ =>
    cases right with
    | numeric another _ => exact congrArg (fun n => Expr.lit (.natVal n)) (value.symm.trans another)
  | text read =>
    cases right with
    | text other => exact congrArg Expr.lit (ok.data _ _ (read.trans other.symm))
  | app _ _ l r =>
    cases right with
    | app a b => exact congrArg₂ Expr.app (l a ok same) (r b ok same)
  | abstraction _ _ l r =>
    cases right with
    | abstraction a b => exact congrArg₂ Expr.lam (l a ok same) (r b ok.bind (by simp only [Scope.push,same]))
  | product _ _ l r =>
    cases right with
    | product a b => exact congrArg₂ Expr.forallE (l a ok same) (r b ok.bind (by simp only [Scope.push,same]))
  | shared _ _ _ l m r =>
    cases right with
    | shared a b c => rw [l a ok same,m b ok same,r c ok.bind (by simp only [Scope.push,same])]
  | fieldAt live recd pos _ ih =>
    cases right with
    | fieldAt active row index sub =>
      rw [ok.record _ _ live active (recd.trans row.symm),ProjectionTrace.positions (pos.trans index.symm),ih sub ok same]

theorem Word.unique (left : Word M other U P src a x) (right : Word M other U Q src a y)
    (ok : Separates U P Q src src) : x = y :=
  left.across right ok rfl

theorem printed (M : Places N) (other : Nat) (codec : Encoding src)
    (read : Rendered U P src x a) : Word M other U P src a x := by
  induction read with
  | localAt h => exact .slot h
  | sortLevel wf eql => exact .sortLevel wf eql
  | name known wf eql => exact .name known wf (.exact eql)
  | @value _ _ lit _ eq =>
    cases lit with
    | natVal n =>
      obtain ⟨h,rep⟩ := codec.numeric n
      rw [← eq,rep]
      exact .numeric (DigitSubstitution.printed _ _ _) rep
    | strVal s =>
      obtain ⟨h,bytes,rep⟩ := codec.text s
      rw [← eq,rep]
      exact .text rep
  | app _ _ l r => exact .app (l codec) (r codec)
  | lam _ _ l r => exact .abstraction (l codec) (r codec.push)
  | product _ _ l r => exact .product (l codec) (r codec.push)
  | shared _ _ _ l m r => exact .shared (l codec) (m codec) (r codec.push)
  | project live recd idx _ ih => exact .fieldAt live recd idx (ih codec)

theorem canonical (M : Places N) (other : Nat) (slots : Slots src) (codec : Encoding src)
    (read : ReadbackScope.Reads U P src a x) : Word M other U P src a x :=
  printed M other codec (ScopeReflection.render slots read.levels read.names read.word)

end
end ValueWords
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
