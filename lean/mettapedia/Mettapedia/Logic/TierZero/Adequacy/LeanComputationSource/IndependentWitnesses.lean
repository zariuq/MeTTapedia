module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedTransport
import all Init.Data.Repr
import all Lean.Level

/-!
# Joining selected comparisons from mixed libraries

A selection can import a name without exposing the rest of the block to local proof search. Two contributors may offer distinct representatives for a witness. Such a join demands their comparison and the open family's typing.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace IndependentWitnesses

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (convert sortAt)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open AppliedFamily (field appAt)
open Elimination (inside)
open ContextualAssumptions (letFacts)
open ContextualAnswer (Selected)
open SelectedSpine (Answer Host TermAt)
open MixedAnswers (Local Aligned Under Spelled Compared Imported)
open Spec (Expr LocalDecl ConstInfo Revision)
open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)

variable {N : Type}

noncomputable section

/-- All information required of the receiver's directory for a
public entry. The body and its proof need never be observed. -/
structure Entry (t : Revision.Theory) (U : Nat) (s : DefinitionSafety)
    (n : Lean.Name) (ls ms : List VLevel) (ci : ConstInfo) : Prop where
  seen : t.visible.lookup n = some ci
  safe : Spec.constAllowed s ci
  levels : ci.type.LevelWF ci.uvars
  left : ∀ l ∈ ls, l.WF U
  right : ∀ l ∈ ms, l.WF U
  arity : ls.length = ci.uvars
  same : List.Forall₂ (· ≈ ·) ls ms

/-- Nodes are local requests, observations of issued names, and ways
to fit them together. Open requests retain their own fresh binder.
The two inputs of a comparison need not have identical syntax. -/
inductive Piece (M : Places N) (old : Library N) (t : Revision.Theory) (U : Nat)
    (s : DefinitionSafety) : {Ω : List (Ty H Empty)} → Scope (Names N) Ω →
    Facts Judged (Names N) Ω → List LocalDecl → Expr → Expr → Expr → Prop where
  | request {Ω} {env : Scope (Names N) Ω} {hs Γ x y A} :
      Local M old env hs t U s Γ x y A → Piece M old t U s env hs Γ x y A
  | imported {Ω} {env : Scope (Names N) Ω} {hs Γ n ls ms ci} :
      Entry t U s n ls ms ci → Imported old env hs n ls ms (ci.type.instL ls) →
      Piece M old t U s env hs Γ (.const n ls) (.const n ms) (ci.type.instL ls)
  /-- A library can expose a converted type when its stored type
  uses a different domain in a telescope. The receiver checks the
  conversion at a sort and still requires the issued head at both
  sets of levels. -/
  | displayed {Ω} {env : Scope (Names N) Ω} {hs Γ n ls ms ci T u} :
      Entry t U s n ls ms ci → Revision.Derives t U s Γ (ci.type.instL ls) T (.sort u) →
      Imported old env hs n ls ms T →
      Piece M old t U s env hs Γ (.const n ls) (.const n ms) T
  | definition {Ω} {env : Scope (Names N) Ω} {hs Γ n ls ci v} :
      Entry t U s n ls ls ci → ci.deltaValue? = some v → v.LevelWF ci.uvars →
      MixedTransport.Body old env hs n ls (v.instL ls) (ci.type.instL ls) →
      Piece M old t U s env hs Γ (.const n ls) (v.instL ls) (ci.type.instL ls)
  | equation {Ω} {env : Scope (Names N) Ω} {hs Γ df ls} :
      MixedTransport.Enabled old t U s env hs df ls →
      Piece M old t U s env hs Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  | shift {Ω} {env : Scope (Names N) Ω} {hs Γ x y A B d} :
      Spec.EnvClosed t.visible t.equations → Aligned N env hs Γ → env.write B = some d →
      Piece M old t U s env hs Γ x y A →
      Piece M old t U s env.push (inside hs d) (.cdecl B :: Γ) x.lift y.lift A.lift
  | shiftLet {Ω} {env : Scope (Names N) Ω} {hs Γ x y A B v d w} :
      Spec.EnvClosed t.visible t.equations → Aligned N env hs Γ →
      env.write B = some d → env.write v = some w →
      Piece M old t U s env hs Γ x y A →
      Piece M old t U s env.push (letFacts hs d w) (.ldecl B v :: Γ) x.lift y.lift A.lift
  | reverse {Ω} {env : Scope (Names N) Ω} {hs Γ x y A} :
      Piece M old t U s env hs Γ x y A → Piece M old t U s env hs Γ y x A
  | chain {Ω} {env : Scope (Names N) Ω} {hs Γ x y z A} :
      Piece M old t U s env hs Γ x y A → Piece M old t U s env hs Γ y z A →
      Piece M old t U s env hs Γ x z A
  | sort {Ω} {env : Scope (Names N) Ω} {hs Γ} {u v : VLevel} :
      u.WF U → v.WF U → u ≈ v →
      env.universeAt (.succ u) = FieldSorting.riseAt noSorts (env.universeAt u) →
      MixedAnswers.Observation old hs (UnseenValues.sameLevel (env.universeAt u) (env.universeAt v)) →
      Piece M old t U s env hs Γ (.sort u) (.sort v) (.sort (.succ u))
  | slot {Ω} {env : Scope (Names N) Ω} {hs Γ i A} :
      Spec.LocalTyLookup Γ i A → Piece M old t U s env hs Γ (.bvar i) (.bvar i) A
  | value {Ω} {env : Scope (Names N) Ω} {hs Γ i v A} :
      Spec.LocalValLookup Γ i v A → Piece M old t U s env hs Γ (.bvar i) v A
  | apply {Ω} {env : Scope (Names N) Ω} {hs Γ x y a c A B} :
      Piece M old t U s env hs Γ x y (.forallE A B) → Piece M old t U s env hs Γ a c A →
      Piece M old t U s env hs Γ (.app x a) (.app y c) (B.inst a)
  | change {Ω} {env : Scope (Names N) Ω} {hs Γ x y A B u} :
      Piece M old t U s env hs Γ A B (.sort u) → Piece M old t U s env hs Γ x y A →
      Piece M old t U s env hs Γ x y B
  | abstraction {Ω} {env : Scope (Names N) Ω} {hs Γ x y A A' B u d} :
      env.write A = some d → Piece M old t U s env hs Γ A A' (.sort u) →
      Piece M old t U s env.push (inside hs d) (.cdecl A :: Γ) x y B →
      Piece M old t U s env hs Γ (.lam A x) (.lam A' y) (.forallE A B)
  | product {Ω} {env : Scope (Names N) Ω} {hs Γ x y A A' u v d} :
      env.write A = some d →
      env.universeAt (.imax u v) = ProjectionInputs.productAt noSorts (env.universeAt u) (env.universeAt v) →
      Piece M old t U s env hs Γ A A' (.sort u) →
      Piece M old t U s env.push (inside hs d) (.cdecl A :: Γ) x y (.sort v) →
      Piece M old t U s env hs Γ (.forallE A x) (.forallE A' y) (.sort (.imax u v))
  | eta {Ω} {env : Scope (Names N) Ω} {hs Γ x A B} :
      Piece M old t U s env hs Γ x x (.forallE A B) →
      Piece M old t U s env hs Γ (.lam A (.app x.lift (.bvar 0))) x (.forallE A B)
  | proofIrrel {Ω} {env : Scope (Names N) Ω} {hs Γ p h k} :
      env.universeAt .zero = UnseenValues.zeroAt noSorts →
      Piece M old t U s env hs Γ p p (.sort .zero) →
      Piece M old t U s env hs Γ h h p → Piece M old t U s env hs Γ k k p →
      Piece M old t U s env hs Γ h k p
  | letE {Ω} {env : Scope (Names N) Ω} {hs Γ x y A A' B u a c d w} :
      env.write A = some d → env.write a = some w →
      Piece M old t U s env hs Γ A A' (.sort u) →
      Piece M old t U s env hs Γ a c A →
      Piece M old t U s env.push (letFacts hs d w) (.ldecl A a :: Γ) x y B →
      Piece M old t U s env hs Γ (.letE A a x) (.letE A' c y) (B.inst a)
  | zeta {Ω} {env : Scope (Names N) Ω} {hs Γ x A B a d w} :
      env.write A = some d → env.write a = some w →
      Piece M old t U s env hs Γ a a A →
      Piece M old t U s env.push (letFacts hs d w) (.ldecl A a :: Γ) x x B →
      Piece M old t U s env hs Γ (.letE A a x) (x.inst a) (B.inst a)
  | reduce {Ω} {env : Scope (Names N) Ω} {hs Γ x A B d a} :
      env.write A = some d →
      Piece M old t U s env.push (inside hs d) (.cdecl A :: Γ) x x B →
      Piece M old t U s env hs Γ a a A →
      Piece M old t U s env hs Γ (.app (.lam A x) a) (x.inst a) (B.inst a)
  | unique {Ω} {env : Scope (Names N) Ω} {hs Γ x y A d} :
      t.revision = .v438 → env.write A = some d →
      Piece M old t U s env hs Γ x x A → Piece M old t U s env hs Γ y y A →
      Piece M old t U s env.push.push (inside (inside hs d) (under d))
        (Spec.GenericPair.context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2) →
      Piece M old t U s env hs Γ x y A
  | supply {Ω} {env : Scope (Names N) Ω} {hs Γ x y A B d a} :
      Spec.EnvClosed t.visible t.equations → env.write A = some d →
      Piece M old t U s env.push (inside hs d) (.cdecl A :: Γ) x y B →
      Piece M old t U s env hs Γ a a A →
      Piece M old t U s env hs Γ (x.inst a) (y.inst a) (B.inst a)
  | supplyLet {Ω} {env : Scope (Names N) Ω} {hs Γ x y A B d w a v} :
      Spec.EnvClosed t.visible t.equations → env.write A = some d → env.write v = some w →
      Piece M old t U s env.push (letFacts hs d w) (.ldecl A v :: Γ) x y B →
      Piece M old t U s env hs Γ a v A →
      Piece M old t U s env hs Γ (x.inst a) (y.inst a) (B.inst a)
  | plug {Ω} {env : Scope (Names N) Ω} {hs Γ x y A B u d a} :
      env.write A = some d → Piece M old t U s env hs Γ A A (.sort u) →
      Piece M old t U s env.push (inside hs d) (.cdecl A :: Γ) x y B →
      Piece M old t U s env hs Γ a a A →
      Piece M old t U s env hs Γ (x.inst a) (y.inst a) (B.inst a)
  | related {Ω} {env : Scope (Names N) Ω} {hs Γ x y A B u v d a c} :
      env.write A = some d → Piece M old t U s env hs Γ A A (.sort u) →
      Piece M old t U s env.push (inside hs d) (.cdecl A :: Γ) B B (.sort v) →
      Piece M old t U s env.push (inside hs d) (.cdecl A :: Γ) x y B →
      Piece M old t U s env hs Γ a c A →
      Piece M old t U s env hs Γ (x.inst a) (y.inst c) (B.inst a)

variable {M : Places N} {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {old small : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {x y A : Expr}

theorem contraction {B a : Expr} (body : Under old env hs A x x B)
    (arg : Compared old env hs a a A) :
    Compared old env hs (.app (.lam A x) a) (x.inst a) (B.inst a) := by
  obtain ⟨_,_,_,i,k,v,h⟩ := arg
  obtain rfl := Option.some.inj (i.symm.trans k)
  obtain ⟨_,_,_,l,r,w,q⟩ := body.at_term v
  obtain rfl := Option.some.inj (l.symm.trans r)
  refine ⟨_,_,_,?_,ScopeSubstitution.plug l i,ScopeSubstitution.plug w i,
    BinderDischarge.beta (pageOf logicText).derivesBy_closed q h⟩
  rw [Scope.write,Scope.write,v,l,i]
  rfl

theorem Piece.assemble (input : Piece M old t U s env hs Γ x y A) (ok : Aligned N env hs Γ) :
    Compared old env hs x y A ∧ Revision.Derives t U s Γ x y A := by
  induction input with
  | request answer => exact answer.recover ok.locals
  | imported e got =>
    exact ⟨got.source M ok.locals,.constDF e.seen e.safe e.levels e.left e.right e.arity e.same⟩
  | displayed e types got =>
    exact ⟨got.source M ok.locals,.defeqDF types
      (.constDF e.seen e.safe e.levels e.left e.right e.arity e.same)⟩
  | definition e value wf body =>
    exact ⟨MixedTransport.unfold_at M ok.locals body,
      .delta e.seen e.safe value e.levels wf e.left e.arity⟩
  | equation enable => exact enable.read M ok.locals _
  | shift closed prior _ _ ih =>
    obtain ⟨earlier,typed⟩ := ih prior
    exact ⟨MixedTransport.shift earlier _,typed.weak closed _⟩
  | shiftLet closed prior _ _ _ ih =>
    obtain ⟨earlier,typed⟩ := ih prior
    exact ⟨MixedTransport.shiftLet earlier _ _,typed.weak closed _⟩
  | reverse _ ih => exact ⟨MixedTransport.symmetric (ih ok).1,.symm (ih ok).2⟩
  | chain _ _ left right =>
    exact ⟨MixedTransport.transitive (left ok).1 (right ok).1,.trans (left ok).2 (right ok).2⟩
  | @sort Ω env hs Γ u v valid good eq rise levels =>
    have same := levels.read M ok.locals (by
      change 2 < LogicRange.judgmentCount
      decide +kernel) (by kernel_rfl)
    obtain ⟨I⟩ := exists_interpretation (Names N)
    have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
      (pageOf logicText).derivesBy_closed
    have formed := (FieldSorting.sort_use hs noSorts
      (two (kernel! (env.universeAt u)) (kernel! (env.universeAt v)))).mp
      ((FieldSorting.rules closed I).1 _ _ _ hs) same
    exact ⟨⟨_,_,_,by rw [Scope.write]; rfl,by rw [Scope.write]; rfl,by rw [Scope.write,rise]; rfl,formed⟩,
      .sortDF valid good eq⟩
  | slot lookup => exact ⟨ok.variableAt lookup,.bvar lookup⟩
  | value lookup => exact ⟨ok.atLet lookup,.bvarZeta lookup⟩
  | apply _ _ f a => exact ⟨(f ok).1.app (a ok).1,.appDF (f ok).2 (a ok).2⟩
  | change _ _ f a => exact ⟨(f ok).1.change (a ok).1,.defeqDF (f ok).2 (a ok).2⟩
  | abstraction w _ _ dom body =>
    obtain ⟨a,b⟩ := body (ok.bind w)
    exact ⟨(dom ok).1.abstracted ⟨_,w,a⟩,.lamDF (dom ok).2 b⟩
  | product w levels _ _ dom body =>
    obtain ⟨a,b⟩ := body (ok.bind w)
    exact ⟨(dom ok).1.product ⟨_,w,a⟩ levels,.forallEDF (dom ok).2 b⟩
  | eta _ fn => exact ⟨(fn ok).1.eta,.eta (fn ok).2⟩
  | proofIrrel zero _ _ _ p h k =>
    exact ⟨MixedAnswers.Compared.proofIrrel zero (p ok).1 (h ok).1 (k ok).1,
      .proofIrrel (p ok).2 (h ok).2 (k ok).2⟩
  | letE ty val _ _ _ dom arg body =>
    obtain ⟨l,r⟩ := body (ok.letE ty val)
    exact ⟨MixedAnswers.Compared.bind ty val (dom ok).1 (arg ok).1 l,
      .letDF (dom ok).2 (arg ok).2 r⟩
  | zeta ty val _ _ arg body =>
    obtain ⟨l,r⟩ := body (ok.letE ty val)
    exact ⟨MixedAnswers.Compared.zeta ty val (arg ok).1 l,.zeta (arg ok).2 r⟩
  | reduce w _ _ body arg =>
    obtain ⟨a,b⟩ := body (ok.bind w)
    exact ⟨contraction ⟨_,w,a⟩ (arg ok).1,.beta b (arg ok).2⟩
  | unique rev ty _ _ _ left right pair =>
    obtain ⟨l,r⟩ := pair ((ok.bind ty).bind (ArithmeticContext.lift ty))
    exact ⟨MixedTransport.specialize ty (left ok).1 (right ok).1 l,
      .unique rev (left ok).2 (right ok).2 r⟩
  | supply closed ty _ _ body arg =>
    obtain ⟨l,r⟩ := body (ok.bind ty)
    exact ⟨MixedTransport.supply l ty (arg ok).1,r.inst_cdecl closed (arg ok).2⟩
  | supplyLet closed ty value _ _ body arg =>
    obtain ⟨l,r⟩ := body (ok.letE ty value)
    exact ⟨MixedTransport.supplyLet l ty value (arg ok).1,r.inst_ldecl closed (arg ok).2⟩
  | plug w _ _ _ dom body arg =>
    obtain ⟨a,b⟩ := body (ok.bind w)
    exact ⟨(dom ok).1.cut ⟨_,w,a⟩ (arg ok).1,Spec.DependentAgreement.same (dom ok).2 b (arg ok).2⟩
  | related w _ _ _ _ dom family body args =>
    obtain ⟨f,g⟩ := family (ok.bind w)
    obtain ⟨a,b⟩ := body (ok.bind w)
    exact ⟨(dom ok).1.congruence ⟨_,w,f⟩ ⟨_,w,a⟩ (args ok).1,
      Spec.DependentAgreement.related (dom ok).2 g b (args ok).2⟩

/-- Replacing private proof bodies is harmless also below binders.
The observed hypotheses themselves are held fixed. -/
theorem shorten (alike : UnseenValues.AlikeLists old small)
    (h : Compared old env hs x y A) : Compared small env hs x y A := by
  obtain ⟨l,r,T,left,right,ty,answer⟩ := h
  obtain ⟨C⟩ := exists_interpretation (Names N)
  refine ⟨l,r,T,left,right,ty,(Ordinary.from_iff C _).mpr ?_⟩
  have self : ∀ j ∈ hs, ∃ k ∈ hs, UnseenValues.Like j k := fun j m => ⟨j,m,.same j⟩
  exact (UnseenValues.derives_iff_of_alike (C := C) alike.line alike.symm.line self self
    (UnseenValues.convert_shows l r T)).mp ((Ordinary.from_iff C _).mp answer)

/-- After the workers finish, even the receiving interpreter and the
order of the library can change. Validation of the reference reads is
independent of how the source library is stored. -/
theorem Piece.reusable {es : List Spec.Equation} (input : Piece M old t U s env hs Γ x y A)
    (ok : Aligned N env hs Γ) (complete : Revision.Core.Complete t es) :
    ∃ facts, Revision.Evidence.validate t es s facts = true ∧
      ∀ (later : Revision.Theory) (next : List Spec.Equation) (short live : Library N),
        Revision.Evidence.SameProfile t later → Revision.Core.Complete later next →
        Revision.Evidence.validate later next s facts = true →
        UnseenValues.AlikeLists old short → (∀ e ∈ short, e ∈ live) →
        Spelled env x y A (fun a b T => ∀ F : Host N,
          Selected F (Issued live) ⟨Ω,hs,convert a b T⟩) ∧
        Revision.Derives later U s Γ x y A := by
  obtain ⟨source,checked⟩ := input.assemble ok
  obtain ⟨facts,matched,move⟩ := checked.support
  refine ⟨facts,(Revision.Evidence.validate_iff complete).mpr matched,?_⟩
  intro later next short live profile all valid same kept
  obtain ⟨a,b,T,left,right,ty,proof⟩ := (shorten same source).weaken kept
  exact ⟨⟨a,b,T,left,right,ty,fun F => ContextualAnswer.run M F proof⟩,
    move later profile ((Revision.Evidence.validate_iff all).mp valid)⟩

theorem Piece.current (input : Piece M old t U s env hs Γ x y A)
    (ok : Aligned N env hs Γ) (closed : Spec.EnvClosed t.visible t.equations) :
    Spelled env x y A (fun a b T => ∀ F : Host N,
      Selected F (Issued old) ⟨Ω,hs,convert a b T⟩) ∧
    Spec.TypedDefEq true t.guard t.visible t.equations U s Γ x y A := by
  obtain ⟨⟨a,b,T,l,r,ty,proof⟩,checked⟩ := input.assemble ok
  exact ⟨⟨a,b,T,l,r,ty,fun F => ContextualAnswer.run M F proof⟩,checked.forget (fun _ => closed)⟩

theorem no_escape {i : Nat} (ok : Aligned N env hs Γ) (high : Γ.length ≤ i) :
    ¬ Piece M old t U s env hs Γ (.bvar i) y A := fun present =>
  ok.no_escape high (present.assemble ok).1

end

end IndependentWitnesses
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
