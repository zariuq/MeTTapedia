module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RuleTrees
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathPremiseDomains

/-!
# Specializing interpretations of root rules

An image can use a target proof of the mapped conclusion or a chain
of target rules between the mapped endpoints. Ordinary judgments and
equations of the source are available to these open proofs. An inequality
that happened to be true in the source is deliberately absent. Using
a path as an input to a rule additionally needs a single path judgment
at the receiver. A chain of separately true observations need not supply it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments
open IndCompiler.Contextual
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Caller Goal Endpoint RuleTree RulePath Established GivenGoals HasRequests)
open Program (Reads Reading)

variable {A B : Program} {a : ActionOf A B} {m n : Nat}
    {Δ : Context m} {inputs : List (Goal B.root.judgments m)}

/-- Two possibilities for a single source rule. -/
inductive Derivation (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m)) :
    Goal B.root.judgments m → Prop where
  | tree {q} (p : RuleTree B Δ inputs q) : Derivation B Δ inputs q
  | chain {x y : Endpoint m} (p : RulePath B Δ inputs x y) :
      Derivation B Δ inputs (.step x y)

theorem Derivation.atCaller {Γ : Context n} {σ : Assignment m n}
    {hs : List (Call B.root.judgments n)} {g : Goal B.root.judgments m}
    (plan : Derivation B Δ inputs g) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) (q : B.Claim)
    (result : q.val = ⟨_,Γ,hs,g.atSub σ⟩) : Reads (.any B) q := by
  rcases q with ⟨q,ok⟩
  change q = _ at result
  subst q
  cases plan with
  | tree p => exact .proved (p.specialize formed call prior).choose_spec
  | chain p => exact p.reads formed call prior ok

def plain {ds : DependentJudgments.Signature} : Goal ds m → Bool
  | .judgment _ | .equation .. | .path .. => true
  | _ => false

/-- Only a path used as a rule premise requires a domain in which
the underlying path questions can be joined. -/
def Supplies (a : ActionOf A B) (p : Goal A.root.judgments m) : Prop :=
  ∀ {n} (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment m n) (ok : Motion.Typed A.root ⟨_,Γ,hs,p.atSub σ⟩) (x y : B.State),
    Motion.observe (a.claim ⟨⟨_,Γ,hs,p.atSub σ⟩,ok⟩).val = .path x.val y.val →
    ∃ U, Program.PathDomain B U ∧ U x

theorem supplies_other {p : Goal A.root.judgments m}
    (other : ∀ x y, p ≠ .path x y) : Supplies a p := by
  intro n Γ hs σ ok x y seen
  rw [ActionOf.shape] at seen
  cases p with
  | path u v => exact absurd rfl (other u v)
  | _ => cases seen

def PremiseDomains (a : ActionOf A B) (i : A.root.Index) : Prop :=
  ∀ ps, HasRequests (A.root.atIndex i) ps → ∀ p ∈ ps, Supplies a p

/-- A proper step that expands to a path cannot be used blindly
as a proper-step premise. A judgment or an equation needs no extra
condition. -/
theorem plain_input {Γ : Context n} {hs : List (Call A.root.judgments n)}
    {σ : Assignment m n} {p : Goal A.root.judgments m} {R : Reading B}
    (kind : plain p) (supply : Supplies a p) (given : Known a R ⟨_,Γ,hs,p.atSub σ⟩) :
    Established B ⟨_,ConstantExpansion.expandCtx a.val.symbols Γ,hs.map a.val.call,
      (a.val.goal p).atSub (a.val.arguments σ)⟩ := by
  obtain ⟨ok,_,ready⟩ := given
  rw [← a.val.goal_subst]
  refine ⟨a.property.sequent ok,?_⟩
  let q : A.Claim := ⟨⟨_,Γ,hs,p.atSub σ⟩,ok⟩
  change B.closed (a.claim q)
  have visible : positive A q := by
    cases p <;> first | rfl | cases kind
  cases ready visible with
  | proved done => exact done
  | @path x y seen go =>
    obtain ⟨_,domain,start⟩ := supply Γ hs σ ok x y seen
    exact domain.use_path seen start go
  | step seen _ =>
    rw [ActionOf.shape] at seen
    cases p <;> contradiction

def sourceGoals (a : ActionOf A B) (ps : List (Goal A.root.judgments m)) :=
  (ps.filter plain).map a.val.goal

/-- The selected site is an actual position in the elaborated source.
The substitution at a later use is not an argument of the proof plan. -/
def RootImage (a : ActionOf A B) (i : A.root.Index) : Prop :=
  let r := A.root.atIndex i
  ∃ ps, HasRequests r ps ∧ Derivation B (ConstantExpansion.expandCtx a.val.symbols r.telescope)
    (sourceGoals a ps) (a.val.goal r.conclusion)

theorem RootImage.specialize {i : A.root.Index} (image : RootImage a i)
    (formed : B.root.Formed) (domains : PremiseDomains a i)
    (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n) :
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Motion.Tasks.Holds A.root.entry (Known a (.any B)) f.obligations →
    ∀ ok, Reads (.any B) (a.claim ⟨f.result,ok⟩) := by
  intro f used ok
  obtain ⟨ps,ordered,plan⟩ := image
  have call := (Caller.supplied used).mapped a
  refine plan.atCaller formed call ?_ _ ?_
  · intro p present
    obtain ⟨goal,selected,rfl⟩ := List.mem_map.mp present
    obtain ⟨member,kind⟩ := List.mem_filter.mp selected
    exact plain_input kind (domains ps ordered goal member) (ordered.children used goal member)
  · change a.val.sequent f.result = _
    simp only [f,Motion.applyAt,OpenAction.sequent,a.val.goal_subst]

/-- Every declared root and every permission has its own check. The
root part now follows solely from open plans at the formal arguments. -/
theorem PositiveImages.ofRoots (formed : B.root.Formed)
    (images : ∀ i, RootImage a i) (domains : ∀ i, PremiseDomains a i)
    (extra : ∀ (q : A.Claim) use, A.grants q use →
      (∀ p ∈ A.premises use, Supplied a (.any B) p) → positive A q →
      Reads (.any B) (a.claim q)) :
    PositiveImages a (.any B) where
  site i := (images i).specialize formed (domains i)
  extra := extra

#print axioms RootImage.specialize
#print axioms PositiveImages.ofRoots

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
