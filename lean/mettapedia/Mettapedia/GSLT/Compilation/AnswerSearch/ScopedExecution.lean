module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedProgram

/-!
# Four fixed equations suffice for the scoped identity example

The rule body receives the answer of the judgment for the fresh
variable. It checks the required type by pattern matching. Successful
and unsuccessful head matches are checked on all ABTs. No run outcome
or bound on the number of assumptions occurs among the hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Identity

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program matchValue matchBinding)
open CompletedEquations PeTTaExecution
open Hosting.Premises
open ModedInferences
open Syntax (numeral)
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

def inside : Atom := Dictionary.bank encode [(.idx 0,base)]

def rhs : Atom :=
  .expression [.symbol "let",encode base,
    .expression [.symbol "infer-row",numeral 0,.expression [.symbol "quote",inside]],
    .expression [.symbol "quote",encode base]]

def instructions : List (Atom × Atom) := [(encode identity,rhs)]
def concrete : Program := Dictionary.host instructions

theorem four : concrete.equations.length = 4 := rfl

variable (f : Provider)

def layout : Layout (Dictionary.Request T ⊕ Q) T :=
  Dictionary.layout encode (page f).inputs

def env (q : Q) : Subst := [("rows",Dictionary.bank encode ((page f).inputs q).rows)]

theorem local_arguments (q : Q) :
    (layout f).inputs (.inr (below q)) = [numeral 0,inside] := by
  change Dictionary.arguments encode ((page f).inputs (below q)) = _
  unfold Dictionary.arguments Page.inputs
  simp only [page,f.local_scope]
  rfl

theorem template (q : Q) :
    Body (layout f) concrete (.call (.inr (below q))) (env f q)
      (.expression [.symbol "infer-row",numeral 0,.expression [.symbol "quote",inside]]) := by
  apply Body.call
  refine ⟨Dictionary.arity encode (page f).inputs instructions (.inr (below q)),rfl,?_⟩
  rw [local_arguments]
  exact .cons (.grounded _) (.cons (.quoted inside rfl) (.nil _))

theorem test_base (env : Subst) (a : T) :
    matchBinding env (encode base) (encode a) = if base = a then some env else none := by
  have lit : SpaceSemantics.Literal (encode base) :=
    .expression [] (by simp) (by simp)
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro s h; cases h),
    SpaceSemantics.matchValue_literal lit]
  simp [injective.eq_iff]

theorem branch (q : Q) :
    Body (layout f) concrete
      (.letE (.call (.inr (below q))) (fun a => if base = a then .quote base else .empty))
      (env f q) rhs := by
  refine Body.pattern (template f q) ?_ ?_
  · intro a h
    change matchBinding _ _ (encode a) = _ at h
    rw [test_base] at h
    split at h
    · cases h
    · rename_i ne
      rw [ite_eq_right ne]
  · intro a more h
    change matchBinding _ _ (encode a) = _ at h
    rw [test_base] at h
    split at h
    · rename_i eq
      rw [ite_eq_left eq]
      cases h
      exact .quote rfl
    · cases h

theorem selected_rule (q : Q) :
    selected "infer-row" (Dictionary.arguments encode ((page f).inputs q))
      (Dictionary.rule (encode identity,rhs)) =
      if identity = q.input then some (.evaluate (env f q) rhs) else none := by
  have lit : SpaceSemantics.Literal (encode identity) := by
    refine .expression [numeral 1,numeral 0,.expression []] ?_ ?_
    · intro a b h
      cases h
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .grounded _
      · exact .grounded _
      · exact .expression [] (by simp) (by simp)
  change selected "infer-row" [encode q.input,Dictionary.bank encode ((page f).inputs q).rows] _ = _
  by_cases same : identity = q.input
  · have eq : encode identity = encode q.input := congrArg encode same
    rw [ite_eq_left same]
    simp only [selected,Dictionary.rule,↓reduceIte,matchValue.matchValues]
    rw [SpaceSemantics.matchValue_literal lit,ite_eq_left eq]
    simp [matchValue,matchAtom,Subst.lookup,env]
  · have ne := mt (@injective identity q.input) same
    simp only [selected,Dictionary.rule,↓reduceIte,matchValue.matchValues,
      SpaceSemantics.matchValue_literal lit,ne,same]
    rfl

theorem localShape :
    Dictionary.ImplementsRules encode (page f).inputs instructions ((page f).ruleCode tests) := by
  intro q
  rw [code]
  change Selection (layout f) concrete _
    ([Dictionary.rule (encode identity,rhs)].filterMap
      (selected "infer-row" (Dictionary.arguments encode ((page f).inputs q))))
  rw [List.filterMap_cons,selected_rule]
  by_cases hit : identity = q.input
  · rw [ite_eq_left hit,ite_eq_left hit,Code.subst,Code.subst,Code.subst]
    have renameK (v : T) :
        Code.subst (fun x : Q => .call (.inr x : Dictionary.Request T ⊕ Q))
          (if base = v then .quote base else .empty) =
          if base = v then .quote base else .empty := by
      split <;> rfl
    simp only [renameK]
    exact .join (left := [_]) (right := []) (.one (branch f q)) .none
  · rw [ite_eq_right hit,ite_eq_right hit]
    exact .none

theorem all_calls (q : Q) (w z : World) (b : Multiset T) :
    ReturnsBag (layout f) concrete (.inr q) w b z ↔
      (page f).clauses.Ends .written q b ∧ w = z :=
  (page f).realized_iff tests (localShape f) injective q w z b

theorem answer_count {q : Q} {w z : World} {b : Multiset T}
    (run : ReturnsBag (layout f) concrete (.inr q) w b z) (a : T) :
    (a ∈ b ↔ ModedInferences.Derives syntaxPage (page f).supplies q a) ∧
    Finite {t // CallReturn.Evaluation (ModedInferences.program syntaxPage (page f).supplies)
      (.call q) a t} ∧
    b.count a = Nat.card {t // CallReturn.Evaluation
      (ModedInferences.program syntaxPage (page f).supplies) (.call q) a t} :=
  ((page f).operational tests wellModed (localShape f) injective run a).2

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Identity
