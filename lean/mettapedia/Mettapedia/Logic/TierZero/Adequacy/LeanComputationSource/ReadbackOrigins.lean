module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackGuards
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Where primitive authorizations come from

Opening an issued scheme specializes its level telescope. A member
of an inductive group, a generated recursor or a quotient operation
can itself supply an ordinary type and value. None of those generated
signatures can authorize a further primitive family.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

namespace ReadbackOrigins

noncomputable section

variable {N : Type} {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {j : J (Names N) Ω}
    {h : T (Names N) Ω head} {S : T (Names N) Ω scheme}

def tag (S : T (Names N) Ω scheme) :=
  operationOf (shapeOf LogicRange.numbers S)

def header (j : J (Names N) Ω) :=
  (secondOf (shape LogicRange.numbers (plain j))).bind operationOf

theorem on_scheme (h : T (Names N) Ω head) (S : T (Names N) Ω scheme) :
    header (headSays h S) = tag S := rfl

/-- All substitutions at a terminal leave the displayed operation
unchanged. Level binders may enclose any such terminal. -/
inductive Ends (i : Nat) : {Ω : List (Ty H Empty)} → T (Names N) Ω scheme → Prop where
  | terminal {Ω : List (Ty H Empty)} {S : T (Names N) Ω scheme} :
      i ≠ levelsOperation →
      (∀ ⦃Δ : List (Ty H Empty)⦄ (δ : Local (Names N) Ω Δ),
        tag (bind (S := ParameterTerms Terms (Names N)) δ S) = some i) → Ends i S
  | levels {Ω : List (Ty H Empty)} {S : T (Names N) (level::Ω) scheme} : Ends i S → Ends i (forLevels S)

variable {i : Nat}

theorem Ends.says (a : TermAt N Ω) (v : T (Names N) Ω UnseenValues.value) :
    Ends saysOperation (saying a v) :=
  .terminal (by decide +kernel) (by intro _ _; rfl)

theorem Ends.now (endAt : Ends i S) : tag S = some levelsOperation ∨ tag S = some i := by
  cases endAt with
  | levels => exact .inl rfl
  | terminal _ fixed =>
    have tagHere := fixed (fun _ x => .var x)
    rw [bind_id] at tagHere
    exact .inr tagHere

theorem Ends.move (endAt : Ends i S) (δ : Local (Names N) Ω Δ) :
    Ends i (bind (S := ParameterTerms Terms (Names N)) δ S) := by
  induction endAt generalizing Δ with
  | terminal last stable =>
    refine .terminal last ?_
    intro Ω ε
    rw [bind_comp]
    exact stable _
  | levels _ ih => exact .levels (ih (liftSub δ [level]))

theorem Ends.rename (endAt : Ends i S) (ρ : Ren (ParameterTerms Terms (Names N)) Ω Δ) :
    Ends i (Mettapedia.OSLF.Binding.rename (S := ParameterTerms Terms (Names N)) ρ S) := by
  induction endAt generalizing Δ with
  | terminal last stable =>
    refine .terminal last ?_
    intro Ω ε
    rw [bind_rename]
    exact stable _
  | levels _ ih => exact .levels (ih (liftRen ρ [level]))

theorem Ends.opened {S : T (Names N) (level::Ω) scheme} (endAt : Ends i (forLevels S))
    (l : T (Names N) Ω level) : Ends i (openAt S l) := by
  cases endAt with
  | terminal last stable =>
    have eq := stable (fun _ x => .var x)
    exact (last (Option.some.inj (eq.symm.trans rfl))).elim
  | levels inner => exact inner.move _

/-- Membership and specialization are kept separately, so a client
can recover the exact prefix of level applications. -/
inductive Path (old : Library N) (hs : Facts Judged (Names N) Ω) :
    T (Names N) Ω head → T (Names N) Ω scheme → Prop where
  | start {a s} : (a,s) ∈ old →
      Path old hs (declared (constant a)) (inContext Ω s)
  | step {h S l} : Path old hs h (forLevels S) → From (Issued old) ⟨Ω,hs,sameLevel l l⟩ →
      Path old hs (atLevel h l) (openAt S l)

theorem Path.generated (path : Path old hs h S) :
    From (Issued old) ⟨Ω,hs,headSays h S⟩ := by
  induction path with
  | start q => exact HeadInstantiation.sufficient (.start
      (HeadLevels.line (show Issued old _ from ⟨_,q,rfl⟩)))
  | step _ p ih => exact HeadInstantiation.sufficient (.step ih p)

theorem Path.ends (path : Path old hs h S) {allowed : Nat → Prop}
    (classified : ∀ a s, (a,s) ∈ old → ∃ i, allowed i ∧ Ends i s) :
    ∃ i, allowed i ∧ Ends i S := by
  induction path with
  | start q =>
    obtain ⟨i,ok,src⟩ := classified _ _ q
    exact ⟨i,ok,src.rename _⟩
  | @step _ _ l _ _ ih =>
    obtain ⟨i,ok,out⟩ := ih
    exact ⟨i,ok,out.opened l⟩

def signature : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ _ (.cons _ (.node (.inl (.operation i _)) _) _)) =>
    i == saysOperation
  | _ => false

theorem cover : Focus.Covers (judgment% "says") HeadInstantiation.positions
    HeadInstantiation.others signature where
  all := HeadInstantiation.covers.all
  other := by
    have result : (List.range HeadInstantiation.others.length).all
        (Focus.testAt signature HeadInstantiation.others) = true := by kernel_reflexivity
    exact fun i h => List.all_eq_true.mp result i (List.mem_range.mpr h)

def Accounted (generated : Bool) (old : Library N) (q : Query Judged (Names N)) :=
  Locals q.hypotheses → q.conclusion.head.index = .inl (judgment% "says") →
    (∃ h S, q.conclusion = headSays h S ∧ Path old q.hypotheses h S) ∨
    (generated = true ∧ header q.conclusion = some saysOperation)

theorem simple {t : SchemeTree} (sig : signature t = true)
    (ss : List SortCode) (vs : List Tree) (shapeEq : shape LogicRange.numbers (plain j) = instanceOf ss vs 0 t) :
    header j = some saysOperation := by
  unfold header
  rw [shapeEq]
  match t,sig with
  | .node (.inl (.judgment i js)) (.cons b x (.cons c (.node (.inl (.operation k ls)) fs) rest)),sig =>
    exact congrArg some (show k = saysOperation from beq_iff_eq.mp sig)

variable {generated : Bool}

theorem atLevels {T₁ : T (Names N) (level::Ω) scheme}
    (ok : Accounted generated old ⟨Ω,hs,headSays h (forLevels T₁)⟩) (locals : Locals hs) :
    Path old hs h (forLevels T₁) := by
  rcases ok locals rfl with ⟨_,_,eq,p⟩ | ⟨_,impossible⟩
  · cases eq; exact p
  · cases impossible

abbrev Lifted (generated : Bool) (old : Library N) (q : Query Judged (Names N)) :=
  From (Issued old) q ∧ Accounted generated old q

theorem direct {c : T (Names N) Ω Articles.name} (locals : Locals hs)
    (line : From (Issued old) ⟨Ω,hs,issued c S⟩) : Path old hs (declared c) S := by
  have quiet : ∀ j ∈ hs, HeadLevels.Unissued j := by
    intro j h
    cases locals _ h <;> nofun
  obtain ⟨_,⟨⟨a,s⟩,hit,rfl⟩,eq⟩ := HeadLevels.issued_from quiet (fun no => no rfl) line
  change issued (constant a) (inContext Ω s) = issued c S at eq
  cases eq
  exact .start hit

theorem starts (C : GuardedPremises.Interpretation (Names N)) :
    ∀ r ∈ part (found logicText) HeadInstantiation.positions, r.Holds (Names N) C (Lifted generated old) := by
  refine (HeadInstantiation.intro_iff C).mpr ?_
  intro Γ facts h S need
  have proved : HeadInstantiation.Requires (From (Issued old)) facts h S := by
    cases need with
    | start line => exact .start line.1
    | step prior wf => exact .step prior.1 wf.1
  refine ⟨HeadInstantiation.sufficient proved,fun locals _ => .inl ⟨h,S,rfl,?_⟩⟩
  cases need with
  | start line => exact direct locals line.1
  | step prior wf => exact .step (atLevels prior.2 locals) wf.1

theorem locally (mem : j ∈ hs) : Accounted generated old ⟨Ω,hs,j⟩ := by
  intro locals eq
  cases locals _ mem <;> cases eq

theorem external {q : Query Judged (Names N)}
    (different : q.conclusion.head.index ≠ .inl (judgment% "says")) : Accounted generated old q :=
  fun _ eq => (different eq).elim

theorem concluded (closed : (pageOf logicText).Closed (Names N) (Lifted generated old))
    (seen : From (Issued old) ⟨Ω,hs,j⟩) : Accounted generated old ⟨Ω,hs,j⟩ := by
  refine (seen _ closed ?_).2
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),external ?_⟩
  rcases law with test | line
  · cases test; nofun
  · cases line with
    | line _ hit => exact HeadInstantiation.clean_lib _ hit

theorem reached (seen : From (Issued old) ⟨Ω,hs,j⟩) : Accounted true old ⟨Ω,hs,j⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  refine concluded (cover.closed (D := From (Issued old)) (E := Accounted true old) C
    (pageOf logicText).derivesBy_closed locally (fun _ => external) ?_ (starts C)) seen
  exact fun _ sig ss vs _ eq _ _ => .inr ⟨rfl,simple sig ss vs eq⟩

/-- Upper bounds on the terminal operations need only be checked
on the issued lines. They propagate to the open use of a scheme. -/
def Excludes (prohibited : List Nat) (old : Library N) :=
  ∀ c S, (c,S) ∈ old → ∃ i, i ∉ prohibited ∧ Ends i S

structure Restriction (prohibited : List Nat) (old : Library N) : Prop where
  levels : levelsOperation ∉ prohibited
  ordinary : saysOperation ∉ prohibited
  issued : Excludes prohibited old

theorem Restriction.permitted {prohibited : List Nat} (outside : Restriction prohibited old)
    (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,j⟩)
    (atSays : j.head.index = .inl (judgment% "says")) (eq : header j = some i) :
    i ∉ prohibited := by
  rcases reached seen locals atSays with ⟨h,S,claim,path⟩ | ⟨_,sig⟩
  · change j = _ at claim
    rw [claim,on_scheme] at eq
    obtain ⟨n,ok,typed⟩ := path.ends (allowed := fun x => x ∉ prohibited) outside.issued
    rcases typed.now with lv | term
    · exact Option.some.inj (lv.symm.trans eq) ▸ outside.levels
    · exact Option.some.inj (term.symm.trans eq) ▸ ok
  · exact Option.some.inj (sig.symm.trans eq) ▸ outside.ordinary

end
end ReadbackOrigins
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
