module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedHeaders
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Querying the published natural family

The answers about the four public constants are unconditionally
exact. The converse for arithmetic conversion uses uniqueness of
reference typing up to conversion under introduced local declarations.
No declaration answer or selected conversion is assumed in deriving
the two recursor cases.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Judged J)
open UnseenValues (expr level head convert saying primitive headSays sameHead)
open Mettapedia.Languages.Lean
open GuardedPremises (Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec Spec.Revision
open Files (Issued)
open MixedAnswers (Spelled)
open _root_.Lean (Name)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host)
open NaturalEquations (library theory)
open IndependentWitnesses (Entry)
open Lean4Lean (VLevel)

open NumeralHeader (named)
open ConstructorLookup (first)
open IssuedVocabulary (Visible)
open FieldIndices.Scope (position)

namespace NaturalNames

noncomputable section

open Mettapedia.GSLT.LanguageDef
open UnseenValues (const)
open ContextualAssumptions (Locals)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {D : ReadbackScope.Reader Symbol U (book U).names}

open ReadbackScope (Reads)
open IssuedVocabulary (Preserves)
open OpenContributions (Extension)
open SelectedSpine (TermAt)
open ReadbackTerms (Entered)
open ValueWords (reading)

theorem only_primitive {h : T Base Ω head} {t : TermAt Symbol Ω}
    {v : T Base Ω UnseenValues.value} (locals : Locals hs)
    (seen : From (Issued library) ⟨Ω,hs,headSays h (saying t v)⟩) :
    v = primitive := by
  cases DeclarationOrigins.classified locals seen with
  | direct path => cases (isolated path).2
  | former | constructorAt | eliminator | classes | classOf | lift | induct => rfl

theorem visible (U : Nat) {n : Name} {ci : ConstInfo} (decl : theory.visible.lookup n = some ci) :
    ∃ key, Visible (book U) key n ci := by
  obtain ⟨hit,rfl⟩ := NaturalConversion.visible decl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact ⟨_,type_site U⟩
  · exact ⟨_,zero_site U⟩
  · exact ⟨_,succ_site U⟩
  · exact ⟨_,recursor_site U⟩

theorem history : Revision.History .standard theory :=
  .step .empty NaturalConversion.admission.step

open IssuedVocabulary (Stack)
variable {env : Scope Base Ω} {Γ : List LocalDecl} {n : Name} {ls ms : List VLevel} {ci : ConstInfo}

theorem stack_equal (stack : Stack (vocabulary U) env hs) (entry : Entry theory U .safe n ls ms ci) :
    From (Issued library) ⟨Ω,hs,sameHead (env.constantAt n ls) (env.constantAt n ms)⟩ := by
  induction stack with
  | start =>
    obtain ⟨_,_,_,_,same⟩ := imported entry
    exact same.read M (initial_context U).locals
      (by change ConstantInformation.sameJudgment < LogicRange.judgmentCount; decide +kernel) (by kernel_rfl)
  | push _ keep ih =>
    exact Substitutive.more (MixedTransport.move library)
      (Substitutive.weaken (MixedTransport.move library) [expr] ih) (fun _ h => keep h)

theorem selected_fact (F : Host) {q : J Base Ω} (locals : Locals hs)
    (position : ContextualAnswer.position ⟨Ω,hs,q⟩ < LogicRange.judgmentCount)
    (part : aboutArticles (ContextualAnswer.position ⟨Ω,hs,q⟩) = false) :
    ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,q⟩ ↔ From (Issued library) ⟨Ω,hs,q⟩ :=
  MixedHeaders.selected M NaturalMembers.ordered F locals position part

theorem written_type {h : T Base Ω head} {t : TermAt Symbol Ω} {v : T Base Ω UnseenValues.value}
    (locals : Locals hs) (stack : Stack (vocabulary U) env hs)
    (seen : From (Issued library) ⟨Ω,hs,headSays h (saying t v)⟩)
    (entry : Entry theory U .safe n ls ms ci) (key : env.constantAt n ls = h) :
    env.write (ci.type.instL ls) = some t := by
  obtain ⟨_,site⟩ := visible U entry.seen
  obtain ⟨_,_,read,proof⟩ := site.announce (caller_entries U) stack entry.left entry.arity
  rw [key] at proof
  obtain ⟨rfl,_⟩ := UniqueDeclaration.signature M NaturalMembers.ordered locals seen proof
  exact read.word

section
variable [Preserves D] (path : D.path (vocabulary U) env hs Γ) (ctx : (book U).Context env hs Γ D)
include path ctx

theorem header_at {h : T Base Ω head} {t : TermAt Symbol Ω} {v : T Base Ω UnseenValues.value} :
    From (Issued library) ⟨Ω,hs,headSays h (saying t v)⟩ ↔
      v = primitive ∧ ∃ n ls ci, Entry theory U .safe n ls ls ci ∧
        env.constantAt n ls = h ∧ env.write (ci.type.instL ls) = some t := by
  have answer := MixedHeaders.header (R := book U) (h := h) (w := t) history.valid.hidden
    (caller_entries U) ((directory (D := D)).catalog NaturalMembers.ordered (caller_entries U))
    NaturalMembers.ordered path ctx
  constructor
  · intro seen
    obtain ⟨c,us,info,entry,_,address,printed⟩ := answer.mp ⟨v,seen⟩
    exact ⟨only_primitive ctx.locals seen,c,us,info,entry,address,printed⟩
  · rintro ⟨rfl,c,us,info,entry,address,printed⟩
    obtain ⟨_,site⟩ := visible U entry.seen
    obtain ⟨v,seen⟩ := answer.mpr ⟨c,us,info,entry,site.active,address,printed⟩
    obtain rfl := only_primitive ctx.locals seen
    exact seen

theorem pairs_at {h k : T Base Ω head} {t : TermAt Symbol Ω} :
    From (Issued library) ⟨Ω,hs,headSays h (saying t primitive)⟩ ∧
      From (Issued library) ⟨Ω,hs,sameHead h k⟩ ↔
    ∃ n ls ms ci, Entry theory U .safe n ls ms ci ∧
      env.constantAt n ls = h ∧ env.constantAt n ms = k ∧ env.write (ci.type.instL ls) = some t := by
  have answers := MixedHeaders.paired (R := book U) (h := h) (k := k) (w := t) history.valid.hidden
    (caller_entries U) (directory (D := D)) NaturalMembers.ordered path ctx
  constructor
  · rintro ⟨seen,same⟩
    obtain ⟨c,us,vs,info,entry,_,details⟩ := answers.mp ⟨⟨primitive,seen⟩,same⟩
    exact ⟨c,us,vs,info,entry,details⟩
  · rintro ⟨c,us,vs,info,entry,details⟩
    obtain ⟨_,site⟩ := visible U entry.seen
    obtain ⟨⟨v,seen⟩,same⟩ := answers.mpr ⟨c,us,vs,info,entry,site.active,details⟩
    obtain rfl := only_primitive ctx.locals seen
    exact ⟨seen,same⟩

theorem available_at (F : Host) (known : active n) (wf : ∀ l ∈ ls, l.WF U) :
    (∃ a v, ContextualAnswer.Selected F (Issued library)
      ⟨Ω,hs,headSays (env.constantAt n ls) (saying a v)⟩) ↔
      ∃ y T, Revision.Derives theory U .safe Γ (.const n ls) y T :=
  MixedHeaders.available (R := book U) (caller_entries U)
    ((directory (D := D)).catalog NaturalMembers.ordered (caller_entries U)) NaturalMembers.ordered
    path ctx F rfl rfl history known wf

theorem selected_pairs_at {h k : T Base Ω head} {t : TermAt Symbol Ω} (F : Host) :
    ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,headSays h (saying t primitive)⟩ ∧
      ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,sameHead h k⟩ ↔
    ∃ n ls ms ci, Entry theory U .safe n ls ms ci ∧
      env.constantAt n ls = h ∧ env.constantAt n ms = k ∧ env.write (ci.type.instL ls) = some t :=
  (and_congr (selected_fact F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
    (selected_fact F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))).trans
      (pairs_at path ctx)

end

theorem header {h : T Base (params U) head} {t : TermAt Symbol (params U)} {v : T Base (params U) UnseenValues.value} :
    From (Issued library) ⟨params U,context Symbol U,headSays h (saying t v)⟩ ↔
      v = primitive ∧ ∃ n ls ci, Entry theory U .safe n ls ls ci ∧
        (vocabulary U).constantAt n ls = h ∧ (vocabulary U).write (ci.type.instL ls) = some t :=
  header_at (D := ReadbackScope.printed Symbol U (book U).names) (initial U) (initial_context U)

theorem compared_heads {h k : T Base (params U) head} {t : TermAt Symbol (params U)} :
    From (Issued library) ⟨params U,context Symbol U,headSays h (saying t primitive)⟩ ∧
      From (Issued library) ⟨params U,context Symbol U,sameHead h k⟩ ↔
    ∃ n ls ms ci, Entry theory U .safe n ls ms ci ∧
      (vocabulary U).constantAt n ls = h ∧ (vocabulary U).constantAt n ms = k ∧ (vocabulary U).write (ci.type.instL ls) = some t :=
  pairs_at (D := ReadbackScope.printed Symbol U (book U).names) (initial U) (initial_context U)

theorem signature {n : Name} {ls : List VLevel} (known : active n) (wf : ∀ l ∈ ls, l.WF U)
    (t : TermAt Symbol (params U)) :
    From (Issued library) ⟨params U,context Symbol U,headSays ((vocabulary U).constantAt n ls) (saying t primitive)⟩ ↔
      ∃ ci, theory.visible.lookup n = some ci ∧ ls.length = ci.uvars ∧
        (vocabulary U).write (ci.type.instL ls) = some t := by
  rw [header]
  constructor
  · rintro ⟨_,c,us,ci,entry,key,read⟩
    obtain ⟨_,site⟩ := visible U entry.seen
    obtain ⟨rfl,rfl⟩ := (separate U).name _ _ _ _ site.active known entry.left wf key
    exact ⟨ci,entry.seen,entry.arity,read⟩
  · rintro ⟨ci,decl,size,read⟩
    obtain ⟨_,site⟩ := visible U decl
    exact ⟨rfl,n,ls,ci,⟨decl,site.safe,site.levels,wf,wf,size,ReferenceConversion.reflexive _⟩,rfl,read⟩

theorem selected_header (F : Host) {n : Name} {ls : List VLevel}
    (known : active n) (wf : ∀ l ∈ ls, l.WF U) (t : TermAt Symbol (params U)) :
    ContextualAnswer.Selected F (Issued library)
      ⟨params U,context Symbol U,headSays ((vocabulary U).constantAt n ls) (saying t primitive)⟩ ↔
      ∃ ci, theory.visible.lookup n = some ci ∧ ls.length = ci.uvars ∧
        (vocabulary U).write (ci.type.instL ls) = some t := by
  rw [← signature known wf]
  exact selected_fact F (initial_context U).locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)

theorem selected_arity (F : Host) {n : Name} {ls : List VLevel} {ci : ConstInfo}
    (decl : theory.visible.lookup n = some ci) (wf : ∀ l ∈ ls, l.WF U) :
    (∃ t, ContextualAnswer.Selected F (Issued library)
      ⟨params U,context Symbol U,headSays ((vocabulary U).constantAt n ls) (saying t primitive)⟩) ↔ ls.length = ci.uvars := by
  obtain ⟨_,site⟩ := visible U decl
  constructor
  · rintro ⟨t,answer⟩
    obtain ⟨c,hit,size,_⟩ := (selected_header F site.active wf t).mp answer
    obtain rfl := Option.some.inj (decl.symm.trans hit)
    exact size
  · intro size
    have ready : Entry theory U .safe n ls ls ci :=
      ⟨decl,site.safe,site.levels,wf,wf,size,ReferenceConversion.reflexive _⟩
    obtain ⟨t,_,word,_⟩ := imported ready
    exact ⟨_,(selected_header F site.active wf t).mpr ⟨ci,decl,size,word⟩⟩

theorem recursor_arity (F : Host) {ls : List VLevel} (wf : ∀ l ∈ ls, l.WF U) :
    (∃ t, ContextualAnswer.Selected F (Issued library)
      ⟨params U,context Symbol U,headSays ((vocabulary U).constantAt recName ls) (saying t primitive)⟩) ↔ ls.length = 1 :=
  selected_arity F (recursor_site U).seen wf

theorem missing_target (F : Host) :
    ¬ ∃ t, ContextualAnswer.Selected F (Issued library)
      ⟨params U,context Symbol U,headSays ((vocabulary U).constantAt recName []) (saying t primitive)⟩ :=
  fun found => Nat.zero_ne_one ((recursor_arity (U := U) F (ls := []) (by simp)).mp found)

theorem supplied_target (F : Host) (u : VLevel) (wf : u.WF U) :
    ∃ t, ContextualAnswer.Selected F (Issued library)
      ⟨params U,context Symbol U,headSays ((vocabulary U).constantAt recName [u]) (saying t primitive)⟩ :=
  (recursor_arity F (ls := [u]) (List.forall_mem_singleton.mpr wf)).mpr rfl

theorem no_third_constructor (locals : Locals hs) {t : TermAt Symbol Ω} :
    ¬ From (Issued library) ⟨Ω,hs,FamilyMember.lookup (named 0)
      (ConstructorMember.ctorName (named 0) first (position 2)) (const (.var .zero)) contents t⟩ := by
  intro seen
  obtain ⟨j,l,m,_,eq,hit,lt⟩ := slots.constructorAt M locals seen
  obtain ⟨_,zeroOrOne⟩ := indices hit lt
  have rank := ProjectionTrace.positions eq
  omega

theorem no_second_recursor (locals : Locals hs) {t x y : TermAt Symbol Ω} {m : T Base Ω level} :
    ¬ From (Issued library) ⟨Ω,hs,RecursorConclusions.demand (named 0) m
      (NumeralHeader.recursiveAt noSorts) contents (RecursorRanges.typeGoal (named 0) 1) x y t⟩ := by
  intro seen
  obtain ⟨j,eq,lt⟩ := (RecursorRanges.request locals bounds seen).family
  obtain rfl := ProjectionTrace.positions eq
  exact (by decide : ¬ 1 < [2].length) lt

theorem no_third_rule (locals : Locals hs) {t x y : TermAt Symbol Ω} {m : T Base Ω level} :
    ¬ From (Issued library) ⟨Ω,hs,RecursorConclusions.demand (named 0) m
      (NumeralHeader.recursiveAt noSorts) contents (RecursorRanges.ruleGoal (named 0) 0 2) x y t⟩ := by
  intro seen
  obtain ⟨j,l,m,_,eq,hit,lt⟩ := (RecursorRanges.request locals bounds seen).method
  obtain ⟨_,zeroOrOne⟩ := indices hit lt
  have rank := ProjectionTrace.positions eq
  omega

/-- All typed reference comparisons have a selected proof, even for
open terms and motives depending on the caller's universes. -/
theorem every {x y A : Expr} (path : Extension (vocabulary U) env hs Γ)
    (proof : Revision.Derives theory U .safe Γ x y A) :
    Spelled env x y A (fun l r a => ∀ F : Host, ContextualAnswer.Selected F (Issued library)
      ⟨Ω,hs,convert l r a⟩) :=
  ReferenceConversion.selected (caller_entries U) (caller_projections U) proof path

theorem inactive : ProjectionFree.Inactive theory := by
  intro n _ _ _ _ _ _ _ _ _ _ _ enabled
  exact Bool.false_ne_true ((NaturalConversion.no_fields n).1.symm.trans enabled)

theorem spines : TypedSpine.Signature theory .safe := TypedSpine.inactive history inactive

theorem types : TypeFormation.Signature theory .safe := TypeFormation.safe history inactive rfl

theorem sources : NameSources active theory.visible theory.equations .safe := by
  constructor
  · intro name ci found _
    obtain ⟨_,info⟩ := visible 0 found
    exact ⟨info.active,info.names⟩
  · intro _ _ _ found _ body
    rw [NaturalConversion.no_delta found] at body
    cases body
  · intro df hit _
    obtain ⟨l,r,a⟩ := supported hit (ls := VLevel.params df.uvars) VLevel.params_length
    exact ⟨(Expr.namesIn_instL ..).mp l.names,(Expr.namesIn_instL ..).mp r.names,
      (Expr.namesIn_instL ..).mp a.names⟩

theorem support {other : Nat}
    (agree : ∀ Γ, Entered .introduced U active theory .safe Γ → NumericArguments.Coherence theory U .safe Γ) :
    ValueOperations.Support (book U) other 0 :=
  .spines ⟨rfl,spines,fun Γ ctx => .inl (agree Γ ctx)⟩

variable (typing : ∀ Γ, Entered .introduced U active theory .safe Γ → TypedSpine.Unique theory U .safe Γ)
include typing

theorem correspondence (other : Nat) : MixedReadback.Correspondence (book U) (reading (book U) other) where
  ordered := NaturalMembers.ordered
  root := fun _ => rfl
  distinct := separate U
  entries := caller_entries U
  projections := .inl (caller_projections U)
  start := ValueWords.Route.start (ValueWords.Encoding.known (h := named 0) (k := named 6) rfl) (fun _ => rfl)
  access := ⟨inferInstance,directory.catalog NaturalMembers.ordered (caller_entries U),.inl fields,
    .coherent (numbers U) ⟨rfl,spines,history.valid.hidden,types,.inl typing⟩,no_text⟩

theorem selected (F : Host) {env : Scope Base Ω} {Γ : List LocalDecl}
    (path : Extension (vocabulary U) env hs Γ) (entered : Entered .introduced U active theory .safe Γ)
    {a b w : TermAt Symbol Ω} {x y A : Expr}
    (left : Reads U active env a x) (right : Reads U active env b y) (ty : Reads U active env w A) :
    ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,convert a b w⟩ ↔
      Revision.Derives theory U .safe Γ x y A :=
  (correspondence typing 0).selected_at path
    (ReadbackContexts.levels (fun _ => history.valid.hidden) entered)
    (ReadbackContexts.names (fun _ => history.valid.hidden) sources entered) entered F left right ty

theorem named_query (F : Host) (path : Extension (vocabulary U) env hs Γ)
    (entered : Entered .introduced U active theory .safe Γ) {x y A : Expr} :
    (∃ a b w, Reads U active env a x ∧ Reads U active env b y ∧ Reads U active env w A ∧
      ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,convert a b w⟩) ↔
      Revision.Derives theory U .safe Γ x y A :=
  (correspondence typing 0).named path entered history.valid.hidden sources F

theorem declaration (F : Host) {p : Articles.Policy} {ci : ConstInfo} {S : Files.Says Symbol}
    (input : MixedFormation.Printed active (vocabulary U) ci S) (policy : MixedFormation.PolicyFor .standard p ci) :
    Execution.Uses F p library S ↔ Revision.Single .standard theory ci :=
  MixedFormation.selected (correspondence typing 0) rfl F
    history.valid input policy

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
