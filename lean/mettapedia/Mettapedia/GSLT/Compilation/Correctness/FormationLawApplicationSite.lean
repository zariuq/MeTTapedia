module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawApplications
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawContexts
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPositions

/-!
# Dependent application at an authored inference

The declaration chooses both the order of the calls and the use of
the codomain. Its occurrence in the selected program fixes the compiled
scheme. The two premise receipts keep the caller's entire sequent context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call)
open Judgments.Meaning (Model Assign Judgment Instance slots Leaf names readCall readArgs
  readFacts conditionsList signature weakening declIndex places)
open InferenceSearch (Goal Tests)

namespace Replay

variable {M : Model} {ds : List Declaration} {rs : List Inference} {q : Goal M ds}
  {i : Fin rs.length} {a : Assign M.Val} {l r : Call} {x y z : Judgment M ds}

private theorem direct_port (u : Instance M ds (rs.get i) q.concl)
    (k : Fin (slots (rs.get i)).length)
    (slot : (slots (rs.get i)).get k = ⟨[],[],l⟩)
    (seen : readCall M ds [] u.assign l = some x) :
    TelescopeCalls.atPort (S := signature M ds rs) weakening q i u k =
      (⟨q.vars,q.hyps,x⟩ : Goal M ds) := by
  have atLeaf : ∀ b : Leaf, b = ⟨[],[],l⟩ → ∀ facts premise,
      goalAt q u.assign b facts premise = (⟨q.vars,q.hyps,x⟩ : Goal M ds) := by
    rintro _ rfl facts premise
    have value : (readCall M ds [] u.assign l).get premise = x :=
      Option.some.inj ((Option.some_get premise).trans seen)
    change (⟨q.vars,[] ++ q.hyps,(readCall M ds [] u.assign l).get premise⟩ : Goal M ds) = _
    rw [value]
    rfl
  exact atLeaf _ slot (u.facts _ (List.get_mem _ k)) (u.premises _ (List.get_mem _ k))

private theorem two_ports (u : Instance M ds (rs.get i) q.concl)
    (layout : slots (rs.get i) = [⟨[],[],l⟩,⟨[],[],r⟩])
    (left : readCall M ds [] u.assign l = some x)
    (right : readCall M ds [] u.assign r = some y) :
    children ds rs q i u = [⟨q.vars,q.hyps,x⟩,⟨q.vars,q.hyps,y⟩] := by
  let ps := fun k : Fin (slots (rs.get i)).length =>
    TelescopeCalls.atPort (S := signature M ds rs) weakening q i u k
  change List.ofFn ps = _
  simp only [List.get_eq_getElem] at layout
  apply List.ext_getElem
  · simp [layout]
  intro k hk bound
  rw [List.getElem_ofFn]
  match k with
  | 0 => exact direct_port u _ (by simp [List.get_eq_getElem,layout]) left
  | 1 => exact direct_port u _ (by simp [List.get_eq_getElem,layout]) right
  | _+2 => simp at bound

variable [DecidableEq M.Val] {test : Tests M}

/-- For two direct calls, reading the three judgments is all the local
work. The remaining tests are precisely the two ordered child replays. -/
theorem pair_iff {d : Inference} {k n : Nat} {cs : List (Receipt M)}
    (position : rs[k]? = some d) (pair : d.premises = [.call l,.call r])
    (out : readCall M ds [] a d.conclusion = some z)
    (left : readCall M ds [] a l = some x) (right : readCall M ds [] a r = some y) :
    verify test ds rs (.rule k a n cs) q ↔ q.concl = z ∧
      sequence test ds rs cs [⟨q.vars,q.hyps,x⟩,⟨q.vars,q.hyps,y⟩] := by
  obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp position
  have layout : slots rs[k] = [⟨[],[],l⟩,⟨[],[],r⟩] := by rw [slots,pair]; rfl
  have ready : (InferenceSearch.admissible test ds rs[k] q.concl a).run n = true ↔
      q.concl = z := by
    have empty : conditionsList [] rs[k].premises = [] := by rw [pair]; rfl
    simp only [InferenceSearch.admissible,OpenTypingSearch.Test.both,
      OpenTypingSearch.Test.exactTest, Bool.and_eq_true, decide_eq_true_eq]
    rw [empty,layout]
    simp [InferenceSearch.every,OpenTypingSearch.Test.known,out,names,left,right,readFacts]
    exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩
  rw [verify,dite_eq_left hk]
  dsimp only [InferenceSearch.check]
  by_cases ok : (InferenceSearch.admissible test ds rs[k] q.concl a).run n = true
  · simp only [List.get_eq_getElem,dite_eq_left ok,and_iff_right (ready.mp ok)]
    rw [two_ports _ layout left right]
  · simp [ok,show q.concl ≠ z from mt ready.mpr ok]

/-- At fixed hypotheses a receipt has a unique conclusion, including
the case of a particular local hypothesis among repeated facts. -/
theorem unique_conclusion {c : Receipt M}
    (first : verify test ds rs c (⟨q.vars,q.hyps,x⟩ : Goal M ds))
    (second : verify test ds rs c (⟨q.vars,q.hyps,y⟩ : Goal M ds)) : x = y := by
  cases c with
  | localAt k =>
    rw [verify] at first second
    obtain ⟨u,_,a⟩ := List.any_eq_true.mp first
    obtain ⟨v,_,b⟩ := List.any_eq_true.mp second
    exact (Mettapedia.TypeTheory.TelescopeJudgment.Var.eq_of_idx u v
      ((beq_iff_eq.mp a).trans (beq_iff_eq.mp b).symm)).1
  | rule k a n cs =>
    obtain ⟨bound,_⟩ := selected first
    have pos := List.getElem?_eq_getElem (l := rs) bound
    exact Option.some.inj ((conclusion first pos).symm.trans (conclusion second pos))

/-- Completeness of replay with the root occurrence and substitution
retained. Only the finite test level and the child receipts vary. -/
theorem entered_iff (test : Tests M) (k : Nat) :
    (∃ h : k < rs.length, ∃ u, u.assign = a ∧ Fired M ds rs q ⟨k,h⟩ u) ↔
      ∃ n cs, verify test ds rs (.rule k a n cs) q := by
  constructor
  · rintro ⟨bound,u,rfl,yes⟩
    obtain ⟨n,known⟩ := InferenceSearch.eventually_checked test ds u
    have children_ok : ∀ t ∈ children ds rs q ⟨k,bound⟩ u, ∃ c, verify test ds rs c t := by
      intro t mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      exact (verify_iff test _).mpr ((fired_iff _ u).mp yes j)
    obtain ⟨cs,ok⟩ := run_children children_ok
    refine ⟨n,cs,?_⟩
    simp only [verify,dite_eq_left bound,known n le_rfl]
    exact ok
  · rintro ⟨_,_,accepted⟩
    exact entered accepted

end Replay

namespace Patterns.Application

open Closed (values)
open ContextSubstitution (substitute substitute_comp substitute_id single
  substitute_single_eq_instantiateBVar)
open Substitution (instantiateBVar)
open IncomingNames (abstractOver)
open Judgments.Meaning (liftK)
open Engine (RelationEnv)

def expr := TypeExpr.base "Expr"
def typing : Declaration := ⟨"typing",[expr],[expr],.ordinary⟩
def app (f a : Pattern) := Pattern.apply "App" [f,a]
def pi (A B : Pattern) := Pattern.apply "Pi" [A,.lambda none B]

def codomain (t : Pattern) := Pattern.apply Pattern.evalHead [.fvar "B",t]
def product := Pattern.apply "Pi" [.fvar "A",.lambda (some "x") (codomain (.bvar 0))]
def function : Call := ⟨"typing",[.fvar "f",product]⟩
def argument : Call := ⟨"typing",[.fvar "a",.fvar "A"]⟩

/-- Syntactic recognition of the named inference, before reading its
calls. In particular the binder occurs in the function premise alone. -/
def rule : Inference :=
  ⟨"Application",[("f",expr),("a",expr),("A",expr),("B",.arrow expr expr)],
    [.call function,.call argument],
    ⟨"typing",[app (.fvar "f") (.fvar "a"),codomain (.fvar "a")]⟩⟩

def assign (f a A B : Pattern) := values rule [f,a,A,B]

/-- Selection keeps the occurrence in the original table, before the
generated conversion rules, as well as the resolved judgment head. -/
structure Site (p : Program) where
  position : Nat
  head : Fin p.declarations.length
  literal : p.unchanged
  original : p.original[position]? = some rule
  named : declIndex p.declarations "typing" = some head
  declared : p.declarations[head] = typing

def locate (p : Program) (literal : p.unchanged) (i : Nat) : Option (Site p) :=
  if root : p.original[i]? = some rule then
    match h : declIndex p.declarations "typing" with
    | none => none
    | some j =>
      if d : p.declarations[j] = typing then some ⟨i,j,literal,root,h,d⟩ else none
  else none

variable {p : Program} (s : Site p)

theorem Site.selected : p.inferences[s.position]? = some rule := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp s.original
  rw [Program.inferences,List.getElem?_append_left bound]
  exact s.original

/-- This particular visit supplied the scheme at the same ordinal. -/
theorem Site.resolved :
    (∃ e : InferenceVisits.Choice p.input.proof,
      p.input.ordinary[s.position]? = some e ∧ p.input.accepts e ∧ e.2.candidate = rule) ∧
    ∃ k : FamilyFormation.Site p.signature, k.position.val = s.position ∧
      JudgmentFormation.inference (ParametricDecode.heads p.typed.context.families) rule =
        .ok (p.signature.rules.get k.position) := by
  have source := s.original
  rw [Program.original,List.getElem?_map] at source
  obtain ⟨e,found,read⟩ := Option.map_eq_some_iff.mp source
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp s.selected
  obtain ⟨k,whereAt,scheme⟩ := p.at_original s.literal ⟨s.position,bound⟩
  refine ⟨⟨e,found,(p.input.ordinary_iff e).mp (List.mem_of_getElem? found),read⟩,
    k,whereAt,?_⟩
  rwa [← eq]

/-- The extra binder weakens the free variables of the body while
keeping index zero for its parameter. Opening with that fresh variable
recovers the body even in a nonempty context. -/
theorem fresh (B : Pattern) :
    instantiateBVar (.bvar 0) (ren (liftK 1 (· + 1)) B) = B := by
  rw [← substitute_single_eq_instantiateBVar,ren,substitute_comp]
  refine Eq.trans ?_ (substitute_id B)
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftK,substitute,single]

private theorem at_bound (f a A B : Pattern) :
    term 1 (assign f a A B) (codomain (.bvar 0)) = some B := by
  have value : use 1 (assign f a A B) "B" =
      some (abstractOver 1 (ren (liftK 1 (· + 1)) B)) :=
    congrArg some (ren_abs (· + 1) 1 B)
  rw [codomain,term,terms,term,value]
  exact congrArg some (fresh B)

private theorem at_argument (f a A B : Pattern) :
    term 0 (assign f a A B) (codomain (.fvar "a")) = some (instantiateBVar a B) := by
  have body : use 0 (assign f a A B) "B" = some (abstractOver 1 B) :=
    congrArg some (ren_id (abstractOver 1 B))
  have arg : use 0 (assign f a A B) "a" = some a := congrArg some (ren_id a)
  rw [codomain,term,terms,term,body,terms,term,arg]
  rfl

private theorem read_typing {g : Guards} {σ : Assign Pattern} {u v x y : Pattern}
    (first : term 0 σ (CoreReduction.bindNames [] u) = some x)
    (last : term 0 σ (CoreReduction.bindNames [] v) = some y) :
    readCall (model g) p.declarations [] σ ⟨"typing",[u,v]⟩ = some (s.head,[x,y]) := by
  simp only [readCall,s.named,Option.bind_some,s.declared,places,typing]
  change ((term 0 σ (CoreReduction.bindNames [] u)).bind fun t =>
    ((term 0 σ (CoreReduction.bindNames [] v)).bind fun w =>
      (some []).map (w :: ·)).map (t :: ·)).map (s.head, ·) = _
  rw [first,last]
  rfl

theorem Site.reads (g : Guards) (f a A B : Pattern) :
    let read := readCall (model g) p.declarations [] (assign f a A B)
    read rule.conclusion = some (s.head,[app f a,instantiateBVar a B]) ∧
    read function = some (s.head,[f,pi A B]) ∧
    read argument = some (s.head,[a,A]) := by
  have fn : term 0 (assign f a A B) (.fvar "f") = some f := congrArg some (ren_id f)
  have arg : term 0 (assign f a A B) (.fvar "a") = some a := congrArg some (ren_id a)
  have dom : term 0 (assign f a A B) (.fvar "A") = some A := congrArg some (ren_id A)
  refine ⟨read_typing s ?_ (at_argument f a A B),read_typing s fn ?_,read_typing s arg dom⟩
  · change term 0 _ (app (.fvar "f") (.fvar "a")) = _
    rw [app,term,terms,fn,terms,arg]
    rfl
  · change term 0 _ product = _
    rw [product,term,terms,dom,terms,term]
    change ((some A).bind fun t =>
      (((term 1 (assign f a A B) (codomain (.bvar 0))).map (.lambda none)).bind fun w =>
        (some []).map (w :: ·)).map (t :: ·)).bind (build "Pi") = _
    rw [at_bound]
    rfl

open Closed (Request Evidence semantics replay tests)

namespace Site

variable {env : RelationEnv}

abbrev ask (q : Request p env) (e T : Pattern) : Request p env :=
  ⟨q.vars,q.hyps,(s.head,[e,T])⟩

/-- Exact receipt decomposition. In particular neither an extra call
nor a missing argument can be hidden behind a successful answer. -/
theorem replay_iff (q : Request p env) (f a A B : Pattern)
    (n : Nat) (cs : List (Evidence p env)) :
    replay p env (.rule s.position (assign f a A B) n cs) q ↔
      q.concl = (s.head,[app f a,instantiateBVar a B]) ∧
      ∃ cf ca, cs = [cf,ca] ∧ replay p env cf (s.ask q f (pi A B)) ∧
        replay p env ca (s.ask q a A) := by
  obtain ⟨out,left,right⟩ := s.reads (Closed.guards p env) f a A B
  rw [Replay.pair_iff s.selected rfl out left right]
  apply and_congr_right
  intro _
  match cs with
  | [] | [_] | _ :: _ :: _ :: _ => simp [Replay.sequence]
  | [cf,ca] => simp [Replay.sequence,ask,replay]; rfl

theorem two_iff (q : Request p env) (f a A B : Pattern)
    (n : Nat) (cf ca : Evidence p env) :
    replay p env (.rule s.position (assign f a A B) n [cf,ca]) q ↔
      q.concl = (s.head,[app f a,instantiateBVar a B]) ∧
      replay p env cf (s.ask q f (pi A B)) ∧ replay p env ca (s.ask q a A) := by
  simp [s.replay_iff]

/-- At the selected site with these operands, the compiled call returns
exactly when the function and argument have the indicated types. -/
theorem fired_iff (q : Request p env) (f a A B : Pattern) :
    (∃ h : s.position < p.inferences.length, ∃ u, u.assign = assign f a A B ∧
      Fired (semantics p env) p.declarations p.inferences q ⟨s.position,h⟩ u) ↔
    q.concl = (s.head,[app f a,instantiateBVar a B]) ∧
      Answer (semantics p env) p.declarations p.inferences (s.ask q f (pi A B)) ∧
      Answer (semantics p env) p.declarations p.inferences (s.ask q a A) := by
  refine (Replay.entered_iff (q := q) (rs := p.inferences) (a := assign f a A B)
    (tests p env) s.position).trans ?_
  rw [← Closed.replay_iff,← Closed.replay_iff]
  constructor
  · rintro ⟨n,cs,ok⟩
    obtain ⟨out,cf,ca,_,left,right⟩ := (s.replay_iff q f a A B n cs).mp ok
    exact ⟨out,⟨cf,left⟩,ca,right⟩
  · rintro ⟨out,⟨cf,left⟩,ca,right⟩
    exact ⟨0,[cf,ca],(s.two_iff q f a A B 0 cf ca).mpr ⟨out,left,right⟩⟩

theorem applied (q : Request p env) (f a A B : Pattern)
    (fn : Answer (semantics p env) p.declarations p.inferences (s.ask q f (pi A B)))
    (arg : Answer (semantics p env) p.declarations p.inferences (s.ask q a A)) :
    Answer (semantics p env) p.declarations p.inferences
      (s.ask q (app f a) (instantiateBVar a B)) := by
  obtain ⟨_,_,_,_,returned⟩ :=
    (s.fired_iff (s.ask q (app f a) (instantiateBVar a B)) f a A B).mpr ⟨rfl,fn,arg⟩
  exact ⟨_,returned⟩

theorem stale (q : Request p env) (f a A B T : Pattern)
    (wrong : T ≠ instantiateBVar a B) (n : Nat) (cs : List (Evidence p env)) :
    ¬ replay p env (.rule s.position (assign f a A B) n cs) (s.ask q (app f a) T) := by
  intro accepted
  have eq := ((s.replay_iff _ f a A B n cs).mp accepted).1
  exact wrong (List.cons.inj (List.cons.inj (Prod.mk.inj eq).2).2).1

/-- This particular argument receipt cannot be reused at another
domain, even when it is a local hypothesis. -/
theorem incompatible (q : Request p env) (f a A B b C : Pattern)
    (n : Nat) (cf ca : Evidence p env) (seen : replay p env ca (s.ask q b C))
    (different : b ≠ a ∨ C ≠ A) :
    ¬ replay p env (.rule s.position (assign f a A B) n [cf,ca]) q := by
  intro accepted
  have actual := ((s.two_iff q f a A B n cf ca).mp accepted).2.2
  have eq := Replay.unique_conclusion (q := q) seen actual
  obtain ⟨term,tail⟩ := List.cons.inj (Prod.mk.inj eq).2
  exact different.elim (· term) (· (List.cons.inj tail).1)

open Closed (Proposal Context issueList check sort Sorted)

/-- The four sort tests of the selected proposal. In particular `B`
is tested as an abstraction over one extra variable. -/
def sorts (p : Program) (Γ : Context) (f a A B : Pattern) :=
  InferenceSearch.every (sort p Γ (assign f a A B)) rule.context

private theorem issue_apply (env : RelationEnv) (n : Nat) (Γ : Context)
    (f a A B : Pattern) (cf ca : Proposal) :
    Closed.issue p env n Γ (.apply s.position [f,a,A,B] [cf,ca]) =
      if (sorts p Γ f a A B).run n then do
        let left ← Closed.issue p env n Γ cf
        let right ← Closed.issue p env n Γ ca
        return .rule s.position (assign f a A B) n [left,right]
      else none := by
  rw [Closed.issue,s.selected]
  have nodup : (rule.context.map Prod.fst).Nodup := by decide
  have count : [f,a,A,B].length = rule.context.length := rfl
  have shape : slots rule = [⟨[],[],function⟩,⟨[],[],argument⟩] := rfl
  by_cases ok : (sorts p Γ f a A B).run n
  · rw [ite_eq_left ok]
    simp only [sorts,assign] at ok
    simp only [bind,pure,Option.bind_some,guard,nodup,count,ok,↓reduceIte,shape,issueList,
      Closed.entered,List.map_nil,List.nil_append]
    cases Closed.issue p env n Γ cf <;> cases Closed.issue p env n Γ ca <;> rfl
  · rw [ite_eq_right ok]
    simp only [sorts,assign] at ok
    simp only [bind,pure,Option.bind_some,guard,nodup,count,ok,↓reduceIte]
    rfl

/-- The executable sorted check factors at exactly the same two
children, with one common variable context and one common test level. -/
theorem check_iff (q : Request p env) (n : Nat) (Γ : Context)
    (f a A B : Pattern) (cf ca : Proposal) :
    check p env n (.apply s.position [f,a,A,B] [cf,ca]) q Γ ↔
      (sorts p Γ f a A B).run n ∧ q.concl = (s.head,[app f a,instantiateBVar a B]) ∧
      check p env n cf (s.ask q f (pi A B)) Γ ∧ check p env n ca (s.ask q a A) Γ := by
  unfold check
  rw [s.issue_apply]
  by_cases scope : (show Nat from q.vars) = Γ.length
  · by_cases ok : (sorts p Γ f a A B).run n
    · cases h : Closed.issue p env n Γ cf <;> cases k : Closed.issue p env n Γ ca <;>
        simp [scope,ok,ask,s.two_iff]
    · simp [ok,scope]
  · simp [scope]

open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open CoreReduction (telescopeDepth)
open DirectedEventually (Eventually)

abbrev Expression (p : Program) (Γ : Context) (t : Pattern) :=
  HasType p.input.family.signature (fun _ => none) Γ t expr

private theorem slot_sort {σ : Assign Pattern} (Γ : Context)
    (key : String) (T : TypeExpr) (x : Pattern)
    (hit : σ key = some (telescopeDepth T,x)) :
    Sorted p Γ σ (key,T) ↔
      HasType p.input.family.signature (fun _ => none) Γ (abstractOver (telescopeDepth T) x) T := by
  simp [Sorted,hit]

theorem sorts_iff (p : Program) (Γ : Context) (f a A B : Pattern) :
    Eventually (fun n => (sorts p Γ f a A B).run n = true) ↔
      Expression p Γ f ∧ Expression p Γ a ∧ Expression p Γ A ∧ Expression p (expr :: Γ) B := by
  have valid : Eventually (fun n => (sorts p Γ f a A B).run n = true) ↔
      ∀ formal ∈ rule.context, Sorted p Γ (assign f a A B) formal := by
    refine ⟨fun ok => ?_,(sorts p Γ f a A B).complete⟩
    obtain ⟨n,t⟩ := ok.witness
    exact (sorts p Γ f a A B).sound n t
  rw [valid]
  simp only [rule,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  rw [slot_sort Γ "f" expr f rfl,slot_sort Γ "a" expr a rfl,slot_sort Γ "A" expr A rfl,
    slot_sort Γ "B" (.arrow expr expr) B rfl]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  change HasType _ _ Γ (.lambda none B) (.arrow expr expr) ↔ _
  exact ⟨fun h => by cases h; assumption,HasType.lambda⟩

/-- At sufficiently large test levels the only sort obligations are
those of the declared context. The body gets one more variable, while
the premise calls themselves both stay in the original context. -/
theorem eventually_iff (q : Request p env) (Γ : Context)
    (f a A B : Pattern) (cf ca : Proposal) :
    Eventually (fun n => check p env n (.apply s.position [f,a,A,B] [cf,ca]) q Γ = true) ↔
      (Expression p Γ f ∧ Expression p Γ a ∧ Expression p Γ A ∧ Expression p (expr :: Γ) B) ∧
      q.concl = (s.head,[app f a,instantiateBVar a B]) ∧
      Eventually (fun n => check p env n cf (s.ask q f (pi A B)) Γ = true) ∧
      Eventually (fun n => check p env n ca (s.ask q a A) Γ = true) := by
  have constant (P : Prop) : Eventually (fun _ => P) ↔ P :=
    ⟨fun h => h.witness.choose_spec,Eventually.of_const⟩
  simp only [s.check_iff,Eventually.and_iff,sorts_iff,constant]

end Site

#print axioms Replay.pair_iff
#print axioms Replay.entered_iff
#print axioms Replay.unique_conclusion
#print axioms fresh
#print axioms Site.resolved
#print axioms Site.replay_iff
#print axioms Site.fired_iff
#print axioms Site.applied
#print axioms Site.stale
#print axioms Site.incompatible
#print axioms Site.check_iff
#print axioms Site.eventually_iff

end Patterns.Application

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
