module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublishChoice
import all Init.Data.Repr
import all Lean.Level

/-!
# Two dependent applications under a shared witness

One contributor uses only the type of the selector. The other supplies its value from a different library slice. The proof can retain the redex or discharge the binder before it is sent.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation hiding one
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace TwiceChoice

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (headSays saying assumed primitive const sameHead sameLevel convert sortAt prop zeroAt)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open AppliedFamily (field appAt)
open Elimination (inside)
open QuotientMembers (member)
open ThreeFamilies (Symbol M Base Host existence)
open StandardQuestions (choose)
open StandardMembers (FromLib called)
open StandardAssumptions (zero one imp closed)
open UsingChoice (context)
open StandardInstallation (choiceRecord)
open MixedAnswers (Local Aligned Under Spelled Compared Imported Observation observe)
open IndependentWitnesses (Piece Entry)
open Spec (Expr LocalDecl ConstInfo Revision choiceName nonemptyName nonemptyIntroName
  canonicalChoiceType canonicalNonemptyType NonemptyInstalled)
open Lean4Lean (VLevel)

noncomputable section

abbrev z := VLevel.zero
abbrev p := Expr.sort z
abbrev ne := Expr.const nonemptyName [z]
abbrev has (x : Expr) := Expr.app ne x
abbrev request := has (has (.bvar 0))
abbrev operator : Expr := .forallE p (.forallE (has (.bvar 0)) (.bvar 1))
abbrev witness := Expr.const choiceName [z]
abbrev resultSort := VLevel.imax (.succ z) (.imax z z)

abbrev carrier := ConstInfo.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
  [nonemptyName] [nonemptyIntroName] false false false

/-- Only the observations made by these expressions. All occurrences
of Nonempty go through its public member position. -/
structure Layout {Ω} (env : Scope Base Ω) : Prop where
  low : env.universeAt z = zero
  high : env.universeAt (.succ z) = one
  small : env.universeAt (.imax z z) = imp zero zero
  result : env.universeAt resultSort = imp one (imp zero zero)
  family : env.constantAt nonemptyName [z] = member (called 2 zero) first
  choice : env.constantAt choiceName [z] = called 6 zero

variable {Ω : List (Ty H Empty)} {env : Scope Base Ω} {hs : Facts Judged Base Ω}
    {Γ : List LocalDecl} {t : Revision.Theory} {v : Revision} {old : Library Symbol}

/-- Use the ordinary level reader. Other public names are left alone. -/
def start (base : Scope Base []) : Scope Base [] :=
  UsingChoice.namesAt {base with localAt := fun _ => none, universeAt := LevelFacts.read M 0}

theorem layout (base : Scope Base []) : Layout (start base) := by
  have observed : UsingChoice.Reads (start base) := UsingChoice.directory _ (LevelFacts.zero M 0)
  exact ⟨observed.universeZero,rfl,rfl,rfl,observed.nonempty,observed.choice⟩

theorem Layout.bind (ok : Layout env) : Layout env.push := by
  exact ⟨congrArg under ok.low,congrArg under ok.high,congrArg under ok.small,
    congrArg under ok.result,congrArg under ok.family,congrArg under ok.choice⟩

theorem Layout.operator (ok : Layout env) :
    env.write TwiceChoice.operator = some (ChoiceAdmission.choiceType (called 2 zero) zero) := by
  simp only [Scope.write,Scope.push,ok.low,ok.family]
  rfl

structure Installed (t : Revision.Theory) : Prop where
  family : t.visible.lookup nonemptyName = some carrier
  choice : t.visible.lookup choiceName = some choiceRecord

theorem installed (ne : NonemptyInstalled t.env) (ch : t.env.lookup choiceName = some choiceRecord) :
    Installed t := by
  constructor
  · cases h : t.revision <;> simp [Revision.Theory.visible,Revision.visible,h,Spec.Env.hideProofs,
      ConstInfo.hideProof,ne.1,carrier]
  · cases h : t.revision <;> simp [Revision.Theory.visible,Revision.visible,h,Spec.Env.hideProofs,
      ConstInfo.hideProof,ch,choiceRecord]

theorem Installed.nonempty (i : Installed t) : Entry t 0 .safe nonemptyName [z] [z] carrier := by
  refine ⟨i.family,?_,?_,?_,?_,rfl,.cons rfl .nil⟩
  · simp [Spec.constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]
  · simp [canonicalNonemptyType,Spec.Expr.LevelWF,VLevel.WF,ConstInfo.type,ConstInfo.uvars]
  · simp [z,VLevel.WF]
  · simp [z,VLevel.WF]

theorem Installed.select (i : Installed t) : Entry t 0 .safe choiceName [z] [z] choiceRecord := by
  refine ⟨i.choice,?_,ChoiceAdmission.choiceType_levelWF,?_,?_,rfl,.cons rfl .nil⟩
  · simp [choiceRecord,Spec.constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]
  · simp [z,VLevel.WF]
  · simp [z,VLevel.WF]

theorem ordered (v : Revision) : ((context v).map Prod.fst).Nodup := by
  change ([6,5,4,3,2,1,0] : List Symbol).Nodup
  decide

/-- Only one row of the previous library is needed per imported name. -/
theorem singleton {name : Symbol} {line : Files.Says Symbol} {j : J Base Ω}
    (mem : (name,line) ∈ old) (proof : FromLib [(name,line)] ⟨Ω,hs,j⟩) :
    Observation old hs j :=
  observe M (small := [(name,line)]) (by simp)
    (fun _ m => List.mem_singleton.mp m ▸ mem) proof

set_option smartUnfolding false in
theorem nonempty_heads (hs : Facts Judged Base Ω) (present : (2,existence v) ∈ old) :
    let h := member (called 2 zero) (first : T Base Ω pos)
    FromLib old ⟨Ω,hs,headSays h (saying (field prop prop) primitive)⟩ ∧
    FromLib old ⟨Ω,hs,sameHead h h⟩ := by
  intro h
  rw [StandardQuestions.ne_line,QuotientAdmission.publish_one_eq_forLevels] at present
  obtain ⟨same,atName⟩ := HeadIntroductions.seen (facts := hs) present
  have wf : FromLib old ⟨Ω,hs,sameLevel zero zero⟩ := UsingChoice.level_zero
  have yes : FromLib old ⟨Ω,hs,headSays (called 2 zero)
      (InductiveAdmission.declaration zero
        (EquationPermission.policy v Revision.Controls.propOnly)
        (DeclaredFeatures.simpleAt noSorts) (ChoiceAdmission.nonemptyBlock zero))⟩ := by
    cases v <;> exact HeadInstantiation.sufficient (.step atName wf)
  exact ⟨FamilyMember.statement hs (closed old) yes (.more .start),
    HeadIntroductions.member (closed old) first (HeadLevels.sufficient (.step same wf))⟩

set_option smartUnfolding false in
theorem choice_heads (hs : Facts Judged Base Ω) (present : (6,choose) ∈ old) :
    let h := called 6 (zero : T Base Ω level)
    FromLib old ⟨Ω,hs,headSays h (saying (ChoiceAdmission.choiceType (called 2 zero) zero) assumed)⟩ ∧
    FromLib old ⟨Ω,hs,sameHead h h⟩ := by
  intro h
  rw [choose,QuotientAdmission.publish_one_eq_forLevels] at present
  obtain ⟨same,atName⟩ := HeadIntroductions.seen (facts := hs) present
  have wf : FromLib old ⟨Ω,hs,sameLevel zero zero⟩ := UsingChoice.level_zero
  have yes : FromLib old ⟨Ω,hs,headSays (called 6 zero)
      (saying (ChoiceAdmission.choiceType (called 2 zero) zero) assumed)⟩ :=
    HeadInstantiation.sufficient (.step atName wf)
  exact ⟨yes,HeadLevels.sufficient (.step same wf)⟩

theorem nonempty_at (ok : Layout env) (mem : (2,existence v) ∈ old) :
    Imported old env hs nonemptyName [z] [z] (canonicalNonemptyType.instL [z]) := by
  have line := nonempty_heads (old := [(2,existence v)]) (v := v) hs List.mem_cons_self
  refine ⟨field prop prop,primitive,?_,?_,?_⟩
  · change env.write (.forallE p p) = _
    simp only [Scope.write,Scope.push,ok.low]
    rfl
  · rw [ok.family]
    exact singleton mem line.1
  · rw [ok.family]
    exact singleton mem line.2

theorem choice_at (ok : Layout env) (mem : (6,choose) ∈ old) :
    Imported old env hs choiceName [z] [z] operator := by
  have line := choice_heads (old := [(6,choose)]) hs List.mem_cons_self
  refine ⟨_,assumed,ok.operator,?_,?_⟩
  · rw [ok.choice]
    exact singleton mem line.1
  · rw [ok.choice]
    exact singleton mem line.2

abbrev Work (t : Revision.Theory) (old : Library Symbol) (env : Scope Base Ω)
    (hs : Facts Judged Base Ω) (Γ : List LocalDecl) :=
  Piece M old t 0 .safe env hs Γ

theorem proposition (ok : Layout env) : Work t old env hs Γ p p (.sort (.succ z)) := by
  refine .sort trivial trivial rfl (by rw [ok.high,ok.low]; rfl) ?_
  rw [ok.low]
  exact observe M (small := []) List.nodup_nil (fun _ h => nomatch h) UsingChoice.level_zero

theorem family (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old) :
    Work t old env hs Γ ne ne (.forallE p p) :=
  .imported i.nonempty (nonempty_at ok mem)

theorem selector (i : Installed t) (ok : Layout env) (mem : (6,choose) ∈ old) :
    Work t old env hs Γ witness witness operator :=
  .imported i.select (choice_at ok mem)

abbrev selectAt (w P h : Expr) := Expr.app (.app w P) h

/-- Instantiating the result type first lifts the chosen proposition
past the proof argument. Applying that argument removes the lift. -/
theorem obtain_at {w P h : Expr}
    (fn : Work t old env hs Γ w w operator)
    (propType : Work t old env hs Γ P P p) (evidence : Work t old env hs Γ h h (has P)) :
    Work t old env hs Γ (selectAt w P h) (selectAt w P h) P := by
  have stage := Piece.apply (B := .forallE (has (.bvar 0)) (.bvar 1)) fn propType
  have result : (Expr.forallE (has (.bvar 0)) (.bvar 1)).inst P =
      .forallE (has P) (P.liftN 1) := by
    change Expr.forallE (has (P.liftN 0)) (P.liftN 1) = _
    rw [Expr.liftN_zero]
  rw [result] at stage
  have finish := Piece.apply stage evidence
  rw [Expr.inst_lift_self] at finish
  exact finish

theorem form (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old) {x : Expr}
    (arg : Work t old env hs Γ x x p) : Work t old env hs Γ (has x) (has x) p :=
  .apply (B := p) (family i ok mem) arg

theorem prop_read (ok : Layout env) : env.write p = some prop := by rw [Scope.write,ok.low]

theorem request_read (ok : Layout env) :
    env.push.write request = some (appAt noSorts (const (member (called 2 zero) first))
      (appAt noSorts (const (member (called 2 zero) first)) (.var .zero))) := by
  simp only [Scope.write,Scope.push,ok.family]
  rfl

theorem operator_formed (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old) :
    Work t old env hs Γ operator operator (.sort resultSort) := by
  refine .product (v := .imax z z) (u := .succ z) (prop_read ok) ?_ (proposition ok) ?_
  · rw [ok.high,ok.small]
    exact ok.result
  · have read : env.push.write (has (.bvar 0)) =
        some (appAt noSorts (const (member (called 2 zero) first)) (.var .zero)) := by
      simp only [Scope.write,Scope.push,ok.family]
      rfl
    refine .product (u := z) (v := z) read ?_ (form i ok.bind mem (.slot .zeroC)) (.slot (.succ .zeroC))
    rw [ok.bind.low]
    exact ok.bind.small

abbrev body : Expr :=
  selectAt (.bvar 0) (.bvar 2) (selectAt (.bvar 0) (has (.bvar 2)) (.bvar 1))

/-- The body has no occurrence of the choice axiom. It checks with
just the earlier inductive declaration and the three local inputs. -/
theorem participant (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old) :
    Work t old env hs [LocalDecl.cdecl operator,.cdecl request,.cdecl p]
      body body (.bvar 2) := by
  let G := [LocalDecl.cdecl operator,.cdecl request,.cdecl p]
  have w : Work t old env hs G (.bvar 0) (.bvar 0) operator := .slot .zeroC
  have a : Work t old env hs G (.bvar 2) (.bvar 2) p := .slot (.succ (.succ .zeroC))
  have h : Work t old env hs G (.bvar 1) (.bvar 1) (has (has (.bvar 2))) := .slot (.succ .zeroC)
  exact obtain_at w a (obtain_at w (form i ok mem a) h)

abbrev target := Expr.forallE p (.forallE request (.bvar 1))
abbrev answer (step : Expr) := Expr.lam p (.lam request step)
abbrev redex := Expr.app (.lam operator body) witness
abbrev applied := body.inst witness

theorem need {hs : Facts Judged Base (expr :: Ω)} (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old) :
    Work t old env.push hs (.cdecl p :: Γ) request request p :=
  form i ok.bind mem (form i ok.bind mem (.slot .zeroC))

theorem goal (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old) :
    Work t old env hs Γ target target (.sort resultSort) := by
  refine .product (v := .imax z z) (u := .succ z) (prop_read ok) ?_ (proposition ok) ?_
  · rw [ok.high,ok.small]
    exact ok.result
  · refine .product (u := z) (v := z) (request_read ok) ?_ (need i ok mem) (.slot (.succ .zeroC))
    rw [ok.bind.low]
    exact ok.bind.small

/-- Both assembled proofs share the two outer binders, regardless
of when the selector's binder was discharged. -/
theorem finish {e : Expr} (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old)
    (step : ∀ localFacts, Work t old env.push.push localFacts [.cdecl request,.cdecl p]
      e e (.bvar 1)) :
    Work t old env hs [] (answer e) (answer e) target :=
  .abstraction (prop_read ok) (proposition ok)
    (.abstraction (request_read ok) (need i ok mem) (step _))

theorem assembled (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old)
    (ch : (6,choose) ∈ old) :
    Work t old env hs [] (answer redex) (answer redex) target ∧
    Work t old env hs [] (answer applied) (answer applied) target := by
  constructor
  · apply finish i ok mem
    intro facts
    exact .apply (B := .bvar 2)
      (.abstraction ok.bind.bind.operator (operator_formed i ok.bind.bind mem)
        (participant i ok.bind.bind.bind mem)) (selector i ok.bind.bind ch)
  · apply finish i ok mem
    intro facts
    exact .plug (B := .bvar 2) ok.bind.bind.operator (operator_formed i ok.bind.bind mem)
      (participant i ok.bind.bind.bind mem) (selector i ok.bind.bind ch)

theorem ask {base : Scope Base []} (i : Installed t) (v : Revision) :
    Work t (context v) (start base) [] [] target target (.sort resultSort) ∧
    Work t (context v) (start base) [] [] (answer redex) (answer redex) target ∧
    Work t (context v) (start base) [] [] (answer applied) (answer applied) target := by
  have mem : (2,existence v) ∈ context v :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  exact ⟨goal i (layout base) mem,assembled i (layout base) mem List.mem_cons_self⟩

theorem aligned (base : Scope Base []) : Aligned Symbol (start base) [] [] :=
  .start (n := 0) fun _ => rfl

theorem different : answer redex ≠ answer applied := by
  intro eq
  have bad := Expr.lam.inj (Expr.lam.inj eq).2
  have step : redex = selectAt witness (.bvar 1) (selectAt witness (has (.bvar 1)) (.bvar 0)) := bad.2
  cases step

/-- The two results are related by beta in the body and congruence
at the two outer binders. This comparison uses no proof irrelevance. -/
theorem contracts (i : Installed t) (ok : Layout env) (mem : (2,existence v) ∈ old)
    (ch : (6,choose) ∈ old) :
    Work t old env hs [] (answer redex) (answer applied) target := by
  refine .abstraction (prop_read ok) (proposition ok) ?_
  refine .abstraction (request_read ok) (need i ok mem) ?_
  exact .reduce (B := .bvar 2) ok.bind.bind.operator
    (participant i ok.bind.bind.bind mem) (selector i ok.bind.bind ch)

/-- The receiver can ask for the comparison of the open and discharged
forms as one closed question, with either edition's permissions. -/
theorem receive (base : Scope Base []) (i : Installed t) (v : Revision) :
    Spelled (start base) (answer redex) (answer applied) target (fun l r T =>
      ∀ F : Host, ContextualAnswer.Selected F (Issued (context v)) ⟨[],[],convert l r T⟩) ∧
    Revision.Derives t 0 .safe [] (answer redex) (answer applied) target := by
  have mem : (2,existence v) ∈ context v :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨⟨a,b,T,l,r,ty,proof⟩,typed⟩ :=
    (contracts (hs := []) i (layout base) mem List.mem_cons_self).assemble (aligned base)
  exact ⟨⟨a,b,T,l,r,ty,fun F => ContextualAnswer.run M F proof⟩,typed⟩

end

end TwiceChoice
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
