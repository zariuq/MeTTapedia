module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequenceRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RelativeInputs

/-!
# Open plans which transmit paths as premises

The same rule search determines the local uses of declarations. The
additional test inspects the intermediate types in a written image.
A path of length zero still has its ordinary reachability meaning.
It cannot serve as a nonempty action here.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open DependentJudgments IndCompiler.Contextual
open Motion (Caller Endpoint Expansion Goal RuleTree GivenGoals HasRequests)
open WrittenPath (Positions connects)

variable {A B : Program} {a : ActionOf A B} {m n : Nat} {Δ : Context m}

namespace WrittenPath

def continuing (target : Endpoint m) : Endpoint m → List (Instruction m) → Bool
  | _, [] => false
  | _, [_] => true
  | x, item :: next :: rest =>
    decide (x.type = item.finish.type ∧ x.type = target.type) &&
      continuing target item.finish (next :: rest)

theorem expands {ps : Positions B m} {k : Nat} {x y : Endpoint m}
    {items : List (Instruction m)} (chain : connects B Δ ps k y x items)
    (steps : continuing y x items) : Expansion B Δ (ps.filterMap id) x y := by
  induction items generalizing x with
  | nil => contradiction
  | cons item rest ih =>
    obtain ⟨one,last⟩ := Bool.and_eq_true_iff.mp chain
    obtain ⟨_,_,accepted⟩ := List.any_eq_true.mp one
    have front := matching_tree accepted
    cases rest with
    | nil =>
      have endAt : item.finish = y := of_decide_eq_true last
      exact endAt ▸ Expansion.one front
    | cons next rest =>
      obtain ⟨types,tail⟩ := Bool.and_eq_true_iff.mp steps
      obtain ⟨first,finish⟩ := of_decide_eq_true types
      exact .more front first finish (ih last tail)

end WrittenPath

inductive PlanAt (B : Program) (Δ : Context m) (ps : List (Goal B.root.judgments m)) :
    Goal B.root.judgments m → Prop where
  | direct {g} (use : RuleTree B Δ ps g) : PlanAt B Δ ps g
  | path {x y : Endpoint m} (use : Expansion B Δ ps x y) : PlanAt B Δ ps (.step x y)

/-- The extra check is only on explicitly expanded steps. The other
forms are admitted through the original open declaration search. -/
def keepsAction (B : Program) (Δ : Context m) (names : List String) (q : Goal B.root.judgments m) :
    Option Atom → Bool
  | none | some (.grounded (.string _)) => true
  | some body =>
    match q with
    | .step x y => (WrittenPath.fromDeclaration B Δ names x y body).toOption.any fun path =>
      WrittenPath.continuing y x path.2
    | _ => false

theorem plan_at {g : Goal B.root.judgments m} {names : List String} {ps : Positions B m}
    {k : Nat} {body : Option Atom} (checked : resolve B Δ names ps k g body)
    (present : keepsAction B Δ names g body) : PlanAt B Δ (ps.filterMap id) g := by
  unfold resolve at checked
  split at checked
  · rcases Motion.OpenSearch.inferred_sound checked with tree | ⟨_,_,rfl,steps⟩
    · exact .direct tree
    · exact .path steps
  · exact .direct (byName_tree checked)
  · rename_i b other
    split at checked <;> try contradiction
    rename_i x y
    obtain ⟨path,read,done⟩ := (Option.any_eq_true ..).mp checked
    unfold keepsAction at present
    split at present
    · contradiction
    · rename_i name same
      exact False.elim (other name (Option.some.inj same))
    · rename_i label _ eq
      cases Option.some.inj eq
      simp only [read,Option.any_some] at present
      exact .path (WrittenPath.expands (Bool.and_eq_true_iff.mp done).2 present)

def retains (a : ActionOf A B) (rows : List (String × Atom)) (i : A.root.Index) : Bool :=
  let site := A.root.original i
  let r := A.root.atIndex i
  (Motion.clause site.statement).any fun c =>
    keepsAction B (ConstantExpansion.expandCtx a.val.symbols r.telescope)
      (c.arguments.map (·.name)).reverse (a.val.goal r.conclusion)
      ((rewriteName site).bind fun name => rows.lookup name)

/-- The receiving derivation and the test for an actual action
refer to the same written choice at the same occurrence. -/
theorem plan_of_check {rows : List (String × Atom)} {k : Nat} {i : A.root.Index}
    (used : checkAt a rows k i) (cond : retains a rows i) :
    let r := A.root.atIndex i
    ∃ ps, HasRequests r ps ∧ PlanAt B (ConstantExpansion.expandCtx a.val.symbols r.telescope)
      (sourceGoals a ps) (a.val.goal r.conclusion) := by
  obtain ⟨ps,formed,checked⟩ := (Option.any_eq_true ..).mp used
  obtain ⟨c,parsed,check⟩ := (Option.any_eq_true ..).mp checked
  simp only [retains,parsed,Option.any_some] at cond
  exact ⟨ps,Motion.rootRequests_sound formed,by rw [← parents]; exact plan_at check cond⟩

theorem PlanAt.specialize {g : Goal B.root.judgments m} {inputs : List (Goal B.root.judgments m)}
    (p : PlanAt B Δ inputs g) (formed : B.root.Formed) (sorts : Motion.noSteps inputs)
    {Γ : Context n} {σ : Assignment m n} {hs : List (Call B.root.judgments n)}
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) (q : B.Claim)
    (result : q.val = ⟨_,Γ,hs,g.atSub σ⟩) : Motion.Result B q := by
  obtain ⟨q,typed⟩ := q
  change q = _ at result
  subst q
  cases p with
  | direct tree =>
    have proof := tree.specialize formed call prior
    cases g with
    | step => exact .named (tree.starts formed sorts call prior)
    | _ => exact .ordinary (fun _ _ h => by contradiction) proof.choose_spec
  | path run =>
    obtain ⟨first,last,steps⟩ := run.specialize formed sorts call prior
    exact .longer (x := ⟨_,first⟩) (y := ⟨_,last⟩) rfl steps

/-- This relation is the induction hypothesis available at a premise.
A negative test on a formal argument never becomes a positive assertion. -/
abbrev Carried (a : ActionOf A B) := Relative a (Program.Produced B)

abbrev Earlier (a : ActionOf A B) := Available a (Program.Produced B)

theorem ordinary_parents (a : ActionOf A B) (ps : List (Goal A.root.judgments m)) :
    Motion.noSteps (sourceGoals a ps) := by
  intro p mem x y
  obtain ⟨g,inList,rfl⟩ := List.mem_map.mp mem
  have kind := (List.mem_filter.mp inList).2
  cases g <;> simp [plain,OpenAction.goal] at kind ⊢

theorem at_request {rows : List (String × Atom)} {k : Nat} {i : A.root.Index}
    (formed : B.root.Formed) (checked : checkAt a rows k i) (retain : retains a rows i)
    (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n) :
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Motion.Tasks.Holds A.root.entry (Earlier a) f.obligations →
    ∀ ok, Motion.Result B (a.claim ⟨f.result,ok⟩) := by
  intro f ready typed
  obtain ⟨ps,ordered,plan⟩ := plan_of_check checked retain
  apply plan.specialize formed (ordinary_parents a ps) ((Caller.supplied ready).mapped a)
  · intro p present
    obtain ⟨g,list,rfl⟩ := List.mem_map.mp present
    obtain ⟨mem,kind⟩ := List.mem_filter.mp list
    obtain ⟨ok,_,carried⟩ := ordered.children ready g mem
    let ask : A.Claim := ⟨⟨n,Γ,hs,g.atSub σ⟩,ok⟩
    have pos : positive A ask := by cases g <;> first | rfl | cases kind
    have delivered := (carried pos).answer (by
      intro x y seen
      rw [ActionOf.shape] at seen
      cases g <;> contradiction)
    have result : Motion.Established B (a.val.sequent ask.val) :=
      ⟨a.property.sequent ok,delivered⟩
    simpa only [ask,OpenAction.sequent,a.val.goal_subst] using result
  · simp only [f,ActionOf.claim,Motion.applyAt,OpenAction.sequent,a.val.goal_subst]

#print axioms plan_of_check
#print axioms at_request

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
