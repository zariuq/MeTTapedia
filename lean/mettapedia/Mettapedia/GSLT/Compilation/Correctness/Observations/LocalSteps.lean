module

public import Mettapedia.GSLT.Compilation.Correctness.Families.FixedQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Observations.PositiveMovements

/-!
# Proper steps of a map that can erase other rules

An interpretation of a declaration can specify a single action
even when an adjacent declaration is erased. Read the actual rule
body, including the selected name and the ordered premise positions.
Only the translated ordinary premises and paths may be used in the
receiving derivation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Preserves)
open Motion (Caller Established Goal RuleTree)
open Program (Reads)
open WrittenPath (Positions connects)

variable {m n : Nat} {A B : Program} {a : ActionOf A B} {Δ : Context m}

def resolveOne (B : Program) (Δ : Context m) (names : List String) (ps : Positions B m)
    (k : Nat) (g : Goal B.root.judgments m) : Option Atom → Bool
  | none => Motion.OpenSearch.search B Δ (ps.filterMap id) k g
  | some (.grounded (.string name)) => byName B Δ ps k name g
  | some body =>
    match g with
    | .step x y => (WrittenPath.fromDeclaration B Δ names x y body).toOption.any fun path =>
      decide (x = path.1 ∧ path.2.length = 1) && connects B Δ ps k y x path.2
    | _ => false

theorem resolved_one {names : List String} {ps : Positions B m} {k : Nat}
    {g : Goal B.root.judgments m} {body : Option Atom}
    (seen : resolveOne B Δ names ps k g body) : RuleTree B Δ (ps.filterMap id) g := by
  unfold resolveOne at seen
  split at seen
  · exact Motion.OpenSearch.tree (Motion.OpenSearch.sound seen)
  · exact byName_tree seen
  · split at seen <;> try contradiction
    obtain ⟨⟨start,items⟩,_,used⟩ := (Option.any_eq_true ..).mp seen
    obtain ⟨size,chain⟩ := Bool.and_eq_true_iff.mp used
    obtain ⟨_,short⟩ := of_decide_eq_true size
    obtain ⟨item,rfl⟩ := List.length_eq_one_iff.mp short
    obtain ⟨first,endAt⟩ := Bool.and_eq_true_iff.mp chain
    obtain ⟨_,_,accepted⟩ := List.any_eq_true.mp first
    exact (of_decide_eq_true endAt) ▸ WrittenPath.matching_tree accepted

def singleAt (a : ActionOf A B) (h : Hop) (k : Nat) (i : A.root.Index) : Bool :=
  let site := A.root.original i
  let r := A.root.atIndex i
  (rewritePairs A h).toOption.any fun rows =>
    (Motion.rootRequests A.root i).any fun ps =>
      (Motion.clause site.statement).any fun c =>
        resolveOne B (expandCtx a.val.symbols r.telescope)
          (c.arguments.map (·.name)).reverse (positions a ps) k (a.val.goal r.conclusion)
          ((rewriteName site).bind fun name => rows.lookup name)

def SingleImage (a : ActionOf A B) (i : A.root.Index) : Prop :=
  let r := A.root.atIndex i
  ∃ ps, Motion.HasRequests r ps ∧ RuleTree B (expandCtx a.val.symbols r.telescope)
    (sourceGoals a ps) (a.val.goal r.conclusion)

theorem single_image {h : Hop} {k : Nat} {i : A.root.Index}
    (accepted : singleAt a h k i) : SingleImage a i := by
  obtain ⟨_,_,checked⟩ := (Option.any_eq_true ..).mp accepted
  obtain ⟨ps,formed,checked⟩ := (Option.any_eq_true ..).mp checked
  obtain ⟨_,_,done⟩ := (Option.any_eq_true ..).mp checked
  refine ⟨ps,Motion.rootRequests_sound formed,?_⟩
  rw [← parents]
  exact resolved_one done

theorem delivered {q : A.Claim} (sorts : B.Retypes) (kind : plain q.val.goal)
    (reply : Reads (.any B) (a.claim q)) : B.closed (a.claim q) := by
  cases reply with
  | proved done => exact done
  | path seen go => exact (Program.path_answer sorts seen).mp go
  | step seen _ =>
    rw [ActionOf.shape] at seen
    obtain ⟨⟨_,_,_,g⟩,_⟩ := q
    cases g <;> contradiction

theorem SingleImage.actual {i : A.root.Index} (image : SingleImage a i)
    (formed : B.root.Formed) (sorts : B.Retypes)
    {Γ : Context n} {hs : List (Call A.root.judgments n)} {σ : Assignment (A.root.atIndex i).size n}
    (used : Motion.Tasks.Holds A.root.entry (Known a (.any B))
      (Motion.applyAt (A.root.atIndex i) Γ hs σ).obligations) :
    Established B (a.val.sequent (Motion.applyAt (A.root.atIndex i) Γ hs σ).result) := by
  obtain ⟨ps,ordered,tree⟩ := image
  simp only [Motion.applyAt,OpenAction.sequent,a.val.goal_subst]
  refine tree.specialize formed ((Caller.supplied used).mapped a) ?_
  intro p present
  obtain ⟨g,list,rfl⟩ := List.mem_map.mp present
  obtain ⟨mem,kind⟩ := List.mem_filter.mp list
  obtain ⟨ok,_,carried⟩ := ordered.children used g mem
  let ask : A.Claim := ⟨⟨n,Γ,hs,g.atSub σ⟩,ok⟩
  have pos : positive A ask := by cases g <;> first | rfl | cases kind
  have simple : plain ask.val.goal := by cases g <;> exact kind
  have result : Established B (a.val.sequent ask.val) :=
    ⟨a.property.sequent ok,delivered sorts simple (carried pos)⟩
  simpa only [ask,OpenAction.sequent,a.val.goal_subst] using result

/-- An instance of one selected rule, before adjoining conversions. -/
def FiresAt (A : Program) (i : A.root.Index) (x y : A.State) : Prop :=
  ∃ (n : Nat) (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n),
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Motion.observe f.result = .step x.val y.val ∧
      Motion.Tasks.Holds A.root.entry (Established A) f.obligations

theorem SingleImage.fires {i : A.root.Index} {x y : A.State} (image : SingleImage a i)
    (formed : B.root.Formed) (sorts : B.Retypes) (sent : Preserves a (.any B))
    (go : FiresAt A i x y) : B.LocalEdge (a.state x) (a.state y) := by
  obtain ⟨n,Γ,hs,σ,seen,used⟩ := go
  have supply : Motion.Tasks.Holds A.root.entry (Known a (.any B))
      (Motion.applyAt (A.root.atIndex i) Γ hs σ).obligations := by
    refine ⟨used.1,used.2.1,fun v mem => ?_⟩
    obtain ⟨typed,proof⟩ := used.2.2 v mem
    exact ⟨typed,proof,fun pos => sent ⟨v,typed⟩ pos proof⟩
  obtain ⟨ok,proof⟩ := image.actual formed sorts supply
  refine ⟨⟨_,ok⟩,(B.view_step ..).mpr ?_,proof⟩
  change observe (a.val.sequent _) = _
  rw [a.val.observe,seen]
  rfl

theorem single_step {i : A.root.Index} {s t x y : A.State} {h : Hop} {k : Nat}
    (accepted : singleAt a h k i) (formed : B.root.Formed) (sorts : B.Retypes)
    (sent : Preserves a (.any B)) (left : A.sourceGraph.Equiv s x)
    (use : FiresAt A i x y) (right : A.sourceGraph.Equiv y t) :
    B.sourceGraph.Step (a.state s) (a.state t) :=
  ⟨_,_,sent.conversion left,(single_image accepted).fires formed sorts sent use,sent.conversion right⟩

#print axioms single_step

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
