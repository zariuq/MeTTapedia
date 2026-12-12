module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
public import Mettapedia.GSLT.Compilation.DemandRunner
public import Mettapedia.GSLT.Compilation.Uniform.ScopeClauses

/-! # The beta request made by a local evaluation strategy

The guest joins a single clause for its presented beta rule to the existing
twenty-five scope clauses. Its answer exists exactly at a beta redex and is
the capture-avoiding instance. Each such answer appears at a finite budget
of the Transform demand runner.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest
open Mettapedia.OSLF.MeTTaIL Syntax Substitution
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.ComputedConditions (Relations)
open Mettapedia.GSLT.Compilation.Uniform
open Uniform.DemandTransformation Uniform.ScopeClauses
open RootRewritesOnTheStep (appTerm symTerm labelCode encode encodeList numeral optionRow)
open PatternRows (encode_apply_inv encode_lambda_inv encodeList_nil_inv encodeList_cons_inv)

def relation : Nat := 0

def application (head : String) (args : List Tm) : Tm :=
  appTerm (symTerm 2) (appTerm (symTerm (labelCode head)) (EquationRules.listTerm args))

def lambda (b : Tm) := appTerm (symTerm 3) (appTerm (symTerm 0) b)

def redexRow (n : Beta.Names) (b a : Tm) : Tm :=
  let f := application n.abstraction [lambda b]
  application n.application (if n.functionLast then [a,f] else [f,a])

def clause (n : Beta.Names) : Clause :=
  let b := if n.functionLast then 1 else 0
  let a := if n.functionLast then 0 else 1
  { relation, input := redexRow n (.var b) (.var a), output := .var 2,
    body := [.ask instantiateRelation (UnificationClauses.triple (symTerm 0) (.var a) (.var b)) (.var 2)] }

def program (n : Beta.Names) := clause n :: scopeClauses

theorem scope (n : Beta.Names) : ScopeProgram (program n) where
  included _ h := List.mem_cons_of_mem _ h
  only c member low _ := by
    obtain rfl | inside := List.mem_cons.mp member
    · simp [clause,relation,atMostRelation] at low
    · exact inside

theorem moded (n : Beta.Names) : ∀ c ∈ program n, Moded c := by
  intro c mem
  obtain rfl | inside := List.mem_cons.mp mem
  · apply moded_of_check
    cases h : n.functionLast <;> simp [modedCheck,clause,redexRow,application,lambda,h,EquationRules.listTerm,
      UnificationClauses.triple,goalInputs,boundAt,goalUnknowns]
  · exact scopeClauses_moded c inside

private def packed (head : String) (args : List Expr) :=
  Expr.app (.sym 2) (.app (.sym (labelCode head)) (args.foldr Expr.app (.sym 0)))

private def absRow (head : String) (b : Expr) :=
  packed head [.app (.sym 3) (.app (.sym 0) b)]

private theorem packed_inv {head : String} {xs : List Expr} {t : Pattern}
    (eq : packed head xs = encode t) :
    ∃ ys, t = .apply head ys ∧ xs = ys.map encode := by
  obtain ⟨k,ys,rfl,headEq,bodyEq⟩ := encode_apply_inv eq
  have h := RootRewritesOnTheStep.labelCode_injective (Expr.sym.inj headEq)
  subst k
  refine ⟨ys,rfl,?_⟩
  clear eq
  induction xs generalizing ys with
  | nil => rw [encodeList_nil_inv bodyEq]; rfl
  | cons x xs ih =>
    obtain ⟨y,rest,rfl,rfl,tail⟩ := encodeList_cons_inv bodyEq
    exact congrArg (List.cons (encode y)) (ih rest tail)

private theorem abs_inv {head : String} {b : Expr} {t : Pattern} (eq : absRow head b = encode t) :
    ∃ body, t = .apply head [.lambda none body] ∧ b = encode body := by
  obtain ⟨ys,rfl,vals⟩ := packed_inv eq
  cases ys with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨hx,more⟩ := List.cons.inj vals
    have emp : xs = [] := by simpa using more.symm
    subst xs
    obtain ⟨d,body,rfl,name,bodyEq⟩ := encode_lambda_inv hx
    obtain rfl : d = none := RootRewritesOnTheStep.optionRow_injective name.symm
    exact ⟨_,rfl,bodyEq⟩

private theorem names_iff (n : Beta.Names) {R : Relations} (x y : Expr) :
    Derives R (program n) relation x y ↔
      ∃ (θ : Nat → Expr), inst θ (clause n).input = x ∧ θ 2 = y ∧
        Derives R (program n) instantiateRelation
          (.app (.app (.sym 0) (θ (if n.functionLast then 0 else 1))) (θ (if n.functionLast then 1 else 0))) (θ 2) := by
  constructor
  · intro h
    obtain ⟨c,member,isRel,θ,inp,out,body⟩ := derives_cases h
    obtain rfl | other := List.mem_cons.mp member
    · exact ⟨θ,inp,out,body _ List.mem_cons_self⟩
    · have low := (scopeClauses_relation c other).1
      rw [isRel] at low
      contradiction
  · rintro ⟨θ,inEq,outEq,body⟩
    have fired := derives_of_clause (program := program n) (R := R) (c := clause n) List.mem_cons_self θ
      (fun g inside => (List.mem_singleton.mp inside) ▸ body)
    exact inEq ▸ outEq ▸ fired

/-- All input terms, including malformed ones. The native beta template has
an anonymous binder because the public reader erases binder displays first. -/
theorem derives_iff (n : Beta.Names) {R : Relations} (t : Pattern) (y : Expr) :
    Derives R (program n) relation (encode t) y ↔ ∃ b a,
      t = n.app (.apply n.abstraction [.lambda none b]) a ∧ y = encode (instantiateBVar a b) := by
  rw [names_iff]
  cases h : n.functionLast <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    constructor
    · rintro ⟨θ,input,output,request⟩
      simp only [clause,redexRow,application,lambda,h,Bool.false_eq_true,ite_false,ite_true,EquationRules.listTerm,
        RootRewritesOnTheStep.inst_appTerm,RootRewritesOnTheStep.inst_symTerm,inst_unknown] at input
      obtain ⟨args,rfl,slots⟩ := packed_inv (xs := [_,_]) input
      cases args with
      | nil => contradiction
      | cons x more =>
        cases more with
        | nil => simp at slots
        | cons z rest =>
          obtain ⟨first,last⟩ := List.cons.inj slots
          obtain ⟨second,empty⟩ := List.cons.inj last
          have nil_ : rest = [] := by simpa using empty.symm
          subst rest
          first
          | obtain ⟨b,rfl,bi⟩ := abs_inv first
            rw [bi,second] at request
            exact ⟨b,z,by simp [Beta.Names.app,h],output.symm.trans ((instantiate_iff (scope n) 0 z b).mp request)⟩
          | obtain ⟨b,rfl,bi⟩ := abs_inv second
            rw [bi,first] at request
            exact ⟨b,x,by simp [Beta.Names.app,h],output.symm.trans ((instantiate_iff (scope n) 0 x b).mp request)⟩
    · rintro ⟨b,a,rfl,rfl⟩
      let v := encode (instantiateBVar a b)
      first
      | refine ⟨pick [encode b,encode a,v],?_,rfl,?_⟩
        · simp [clause,redexRow,application,lambda,h,EquationRules.listTerm,encode,encodeList,Beta.Names.app,pick,optionRow]
        · exact (instantiate_iff (scope n) 0 a b).mpr rfl
      | refine ⟨pick [encode a,encode b,v],?_,rfl,?_⟩
        · simp [clause,redexRow,application,lambda,h,EquationRules.listTerm,encode,encodeList,Beta.Names.app,pick,optionRow]
        · exact (instantiate_iff (scope n) 0 a b).mpr rfl

theorem reachable_iff (n : Beta.Names) {R : Relations} (provider : DemandSaturation.AnswerSource R)
    (t : Pattern) (y : Expr) :
    (∃ budget, y ∈ DemandRunner.successors provider (program n) [relation] (encode t) budget) ↔
      ∃ b a, t = n.app (.apply n.abstraction [.lambda none b]) a ∧ y = encode (instantiateBVar a b) := by
  rw [DemandRunner.moves_iff provider (moded n)]
  simpa [Moves] using derives_iff (R := R) n t y

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest
