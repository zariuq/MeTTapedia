module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPrograms
public import Mettapedia.GSLT.Compilation.Correctness.InferenceSearch

/-!
# The two formation calls at a compiled judgment site
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.TypeTheory.TelescopeJudgment (weakenHyps)
open Judgments.Meaning (Model Assign Judgment readCall readArgs declIndex places
  slots leaves leavesList Leaf readFacts names weakening Instance signature)
open JudgmentCalls (returns)
open InferenceSearch (Goal)

theorem at_root {S : Mettapedia.TypeTheory.JudgmentDerivation.Signature.{0}}
    (L : JudgmentCalls.Layout S) (q : S.Judgment) (r : S.Rule q) :
    (∃ kids, returns L q (.node q r kids)) ↔
      ∀ i, ∃ t, returns L (S.hypothesis r i) t := by
  constructor
  · rintro ⟨ts,seen⟩
    obtain ⟨d,emitted,_⟩ := (JudgmentCalls.returns_iff ..).mp seen
    cases d with
    | node rule ds =>
      rw [JudgmentCalls.emit_node] at emitted
      cases emitted
      exact fun i => (JudgmentCalls.answers_iff ..).mpr ⟨ds i⟩
  · intro children
    have ds : ∀ i, Nonempty (Derivation S (S.hypothesis r i)) :=
      fun i => (JudgmentCalls.answers_iff ..).mp (children i)
    let d := Derivation.node r (fun i => Classical.choice (ds i))
    refine ⟨_,(JudgmentCalls.returns_iff ..).mpr ⟨d,rfl,fun _ e => ?_⟩⟩
    exact JudgmentCalls.emit_injective L e

theorem leaf_at_end (guards : List Judgments.Premise) (l r : Call) :
    leavesList [] [] (guards ++ [.call l,.call r]) =
      leavesList [] [] guards ++ [⟨[],[],l⟩,⟨[],[],r⟩] := by
  induction guards with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append,leavesList,ih,List.append_assoc]

theorem declaration_at {ds : List Declaration} {label : String} {i : Fin ds.length}
    (seen : declIndex ds label = some i) : (ds.get i).name = label := by
  induction ds with
  | nil => cases seen
  | cons d ds ih =>
    rw [declIndex] at seen
    split at seen
    · cases seen; assumption
    · obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp seen
      exact ih found

variable {M : Model} {ds : List Declaration} {rs : List Inference} {q : Goal M ds}
  {p : Program} {r : Record}

theorem arguments_read {a : Assign M.Val} {ts : List TypeExpr} {ps : List Pattern}
    {values : List M.Val} (seen : readArgs M [] a ts ps = some values) :
    values.length = ts.length := by
  induction ts generalizing ps values with
  | nil => cases ps <;> cases seen; rfl
  | cons t ts ih =>
    cases ps with
    | nil => cases seen
    | cons v ps =>
      rw [readArgs] at seen
      obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp later
      exact congrArg Nat.succ (ih ok)

/-- Reading one conclusion determines both diagonals. In particular
the right premise cannot receive the index of a different proof. -/
theorem diagonals (included : r ∈ p.conversions) {a : Assign M.Val} {j : Judgment M p.declarations}
    (seen : readCall M p.declarations [] a r.inference.conclusion = some j) :
    p.declarations.get j.1 = r.declaration ∧
    ∃ (x y : M.Val) (is : List M.Val),
      j.2 = x :: y :: is ∧ is.length = r.indices.length ∧
      readCall M p.declarations [] a (r.call r.rule.left r.rule.left) =
        some (j.1,x :: x :: is) ∧
      readCall M p.declarations [] a (r.call r.rule.right r.rule.right) =
        some (j.1,y :: y :: is) := by
  obtain ⟨_,_,_,issued⟩ := p.generated included
  unfold readCall at seen
  obtain ⟨i,found,later⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨vals,values,eq⟩ := Option.map_eq_some_iff.mp later
  subst j
  have decl := issued.unique _ (List.get_mem _ i) (declaration_at found)
  have shape : places (p.declarations.get i) =
      .base r.carrier :: .base r.carrier :: r.indices.map Prod.snd := by
    rw [decl]
    exact issued.fields
  change declIndex p.declarations r.declaration.name = some i at found
  change readArgs M [] a (places (p.declarations.get i))
    (r.rule.left :: r.rule.right :: r.arguments) = some vals at values
  rw [shape,readArgs,readArgs] at values
  obtain ⟨x,left,rest⟩ := Option.bind_eq_some_iff.mp values
  obtain ⟨_,second,rfl⟩ := Option.map_eq_some_iff.mp rest
  obtain ⟨y,right,lastRead⟩ := Option.bind_eq_some_iff.mp second
  obtain ⟨is,indices,rfl⟩ := Option.map_eq_some_iff.mp lastRead
  refine ⟨decl,x,y,is,rfl,by simpa only [List.length_map] using arguments_read indices,?_,?_⟩
  all_goals simp only [readCall,Record.call,found,Option.bind_some,
    show places p.declarations[i] = _ from shape,readArgs,left,right,indices,Option.map_some]

abbrev Answer (M : Model) (ds : List Declaration) (rs : List Inference) (q : Goal M ds) :=
  ∃ t, returns (TelescopeCalls.Authored.compiled M ds rs) q t

def Fired (M : Model) (ds : List Declaration) (rs : List Inference) (q : Goal M ds)
    (i : Fin rs.length) (u : Instance M ds (rs.get i) q.concl) :=
  ∃ children, returns (TelescopeCalls.Authored.compiled M ds rs) q
    (.node q (.inr ⟨i,u⟩) children)

theorem fired_iff (i : Fin rs.length) (u : Instance M ds (rs.get i) q.concl) :
    Fired M ds rs q i u ↔ ∀ k : Fin (slots (rs.get i)).length,
      Answer M ds rs (TelescopeCalls.atPort (S := signature M ds rs) weakening q i u k) :=
  at_root (TelescopeCalls.Authored.compiled M ds rs) q (.inr ⟨i,u⟩)

def goalAt (q : Goal M ds) (a : Assign M.Val) (item : Leaf)
    (facts : (readFacts M ds item.scope.length a item.facts).isSome)
    (premise : (readCall M ds (names item.scope) a item.call).isSome) : Goal M ds :=
  ⟨Judgments.Meaning.contexts.extAll q.vars (item.scope.map Prod.snd).reverse,
    List.append ((readFacts M ds item.scope.length a item.facts).get facts)
      (weakenHyps (Jd := Judgments.Meaning.judgments M ds)
        weakening.wk (item.scope.map Prod.snd).reverse q.hyps),
    (readCall M ds (names item.scope) a item.call).get premise⟩

theorem answered {i : Fin rs.length} {u : Instance M ds (rs.get i) q.concl}
    (ok : Fired M ds rs q i u) {call : Call} {j : Judgment M ds}
    (atSite : (⟨[],[],call⟩ : Leaf) ∈ slots (rs.get i))
    (seen : readCall M ds [] u.assign call = some j) :
    Answer M ds rs ⟨q.vars,q.hyps,j⟩ := by
  obtain ⟨k,loc⟩ := List.mem_iff_get.mp atSite
  have child := (fired_iff i u).mp ok k
  have position : ∀ l ∈ slots (rs.get i), l = ⟨[],[],call⟩ →
      ∀ facts premise, goalAt q u.assign l facts premise = (⟨q.vars,q.hyps,j⟩ : Goal M ds) := by
    rintro _ _ rfl facts premise
    have value : (readCall M ds [] u.assign call).get premise = j :=
      Option.some.inj ((Option.some_get premise).trans seen)
    change (⟨q.vars,[] ++ q.hyps,(readCall M ds [] u.assign call).get premise⟩ : Goal M ds) = _
    rw [value]
    rfl
  have actual := position _ (List.get_mem _ k) loc (u.facts _ (List.get_mem _ k))
    (u.premises _ (List.get_mem _ k))
  rw [← actual]
  exact child

theorem formed_at {q : Goal M p.declarations} {i : Fin p.inferences.length}
    {u : Instance M p.declarations (p.inferences.get i) q.concl}
    (included : r ∈ p.conversions) (origin : p.inferences.get i = r.inference)
    (ok : Fired M p.declarations p.inferences q i u) :
    ∃ (x y : M.Val) (is : List M.Val),
      q.concl.2 = x :: y :: is ∧ is.length = r.indices.length ∧
      Answer M p.declarations p.inferences ⟨q.vars,q.hyps,(q.concl.1,x :: x :: is)⟩ ∧
      Answer M p.declarations p.inferences ⟨q.vars,q.hyps,(q.concl.1,y :: y :: is)⟩ := by
  have read : readCall M p.declarations [] u.assign r.inference.conclusion = some q.concl := by
    exact (congrArg (fun w : Inference => readCall M p.declarations [] u.assign w.conclusion)
      origin.symm).trans u.concl
  obtain ⟨_,x,y,is,shape,length,lhs,rhs⟩ := diagonals included read
  have locations : slots (p.inferences.get i) =
      leavesList [] [] r.guards ++ [⟨[],[],r.call r.rule.left r.rule.left⟩,
        ⟨[],[],r.call r.rule.right r.rule.right⟩] := by
    rw [origin,slots,Record.inference]
    exact leaf_at_end ..
  refine ⟨x,y,is,shape,length,answered ok ?_ lhs,answered ok ?_ rhs⟩
  all_goals rw [locations]; simp

theorem missing_diagonal {q : Goal M p.declarations} {i : Fin p.inferences.length}
    (included : r ∈ p.conversions) (origin : p.inferences.get i = r.inference)
    {x y : M.Val} {is : List M.Val} (arguments : q.concl.2 = x :: y :: is)
    (missing :
      ¬ Answer M p.declarations p.inferences ⟨q.vars,q.hyps,(q.concl.1,x :: x :: is)⟩ ∨
      ¬ Answer M p.declarations p.inferences ⟨q.vars,q.hyps,(q.concl.1,y :: y :: is)⟩) :
    ¬ ∃ u, Fired M p.declarations p.inferences q i u := by
  rintro ⟨u,ok⟩
  obtain ⟨a,b,js,shape,_,left,right⟩ := formed_at included origin ok
  obtain ⟨rfl,same⟩ := List.cons.inj (arguments.symm.trans shape)
  obtain ⟨rfl,rfl⟩ := List.cons.inj same
  exact missing.elim (fun h => h left) (fun h => h right)

#print axioms missing_diagonal
#print axioms at_root
#print axioms diagonals
#print axioms fired_iff
#print axioms formed_at

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
