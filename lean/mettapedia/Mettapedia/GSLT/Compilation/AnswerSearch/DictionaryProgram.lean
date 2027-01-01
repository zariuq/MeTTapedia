module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Dictionary
public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution

/-!
# Realizing local assumptions with two PeTTa equations

One head reads the front row, checking the requested key by a
repeated variable. The second head recurses on the tail regardless
of that comparison. These equations do not grow when loading a longer
context. A third equation passes the current inputs to the lookup.
The remaining equations are precisely the user-defined rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Dictionary

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation matchValue)
open CompletedEquations PeTTaExecution
open Eval (Control)

universe u v
variable {Q : Type u} {V : Type v}

def invoke (key rows : Atom) : Atom := .expression [.symbol "lookup-row",key,rows]

def front : Equation := ⟨"lookup-row",
  [.var "key",.expression [.symbol "cons",.expression [.var "key",.var "answer"],.var "tail"]],
  .var "answer"⟩

def tail : Equation := ⟨"lookup-row",
  [.var "key",.expression [.symbol "cons",.var "entry",.var "tail"]],
  invoke (.var "key") (.var "tail")⟩

def delegate : Equation := ⟨"infer-row",[.var "key",.var "rows"],
  invoke (.var "key") (.var "rows")⟩

def rule (r : Atom × Atom) : Equation := ⟨"infer-row",[r.1,.var "rows"],r.2⟩

def host (rules : List (Atom × Atom)) : Program where
  equations := [front,tail,delegate] ++ rules.map rule
  declarations := []

theorem size (rules : List (Atom × Atom)) :
    (host rules).equations.length = 3 + rules.length := by simp [host];omega

variable (encode : V → Atom) (source : Q → Request V)

def entry (p : V × V) : Atom := .expression [encode p.1,encode p.2]
def bank (rows : List (V × V)) : Atom := .expression (rows.map (entry encode))
def arguments (r : Request V) : List Atom := [encode r.key,bank encode r.rows]

/-- The private lookup uses two operands. An inference can receive
additional information that has no role in the lookup itself. -/
def layoutWith (extras : Q → List Atom) : Layout (Request V ⊕ Q) V where
  head := Sum.elim (fun _ => "lookup-row") (fun _ => "infer-row")
  inputs := Sum.elim (arguments encode) (fun q => arguments encode (source q) ++ extras q)
  encode := encode

def layout : Layout (Request V ⊕ Q) V := layoutWith encode source (fun _ => [])

def frontEnv (key answer rest : Atom) : Subst :=
  [("tail",rest),("answer",answer),("key",key)]
def tailEnv (key first rest : Atom) : Subst := [("tail",rest),("entry",first),("key",key)]

variable (rules : List (Atom × Atom))

theorem arity (x : Request V ⊕ Q) :
    OrdinaryCall (host rules) ((layout encode source).head x) ((layout encode source).inputs x) := by
  cases x <;> exact ⟨rfl,rfl,rfl,List.mem_cons_self⟩

theorem var_match (env : Subst) (name : String) (a : Atom) :
    matchValue env (.var name) a =
      match env.lookup name with
      | none => some ((name,a)::env)
      | some b => if a = b then some env else none := by
  rw [BetaInlining.matchValue_atomic _ _ _ (by simp)]
  simp [matchAtom]
  cases env.lookup name <;> rfl

theorem lookup_rows [DecidableEq V] (faithful : Function.Injective encode)
    (key : V) (rows : List (V × V)) :
    (layout encode source).rows (host rules) (.inl ⟨key,rows⟩) =
      match rows with
      | [] => []
      | (a,b) :: rest =>
        (if a = key then
          [Control.evaluate (frontEnv (encode key) (encode b) (bank encode rest)) front.body]
          else []) ++
        [Control.evaluate (tailEnv (encode key) (entry encode (a,b)) (bank encode rest)) tail.body] := by
  change (([front,tail,delegate] ++ rules.map rule).filterMap
    (selected "lookup-row" (arguments encode ⟨key,rows⟩))) = _
  have extra : (rules.map rule).filterMap (selected "lookup-row" (arguments encode ⟨key,rows⟩)) = [] := by
    simp [List.filterMap_map,rule,selected]
  rw [List.filterMap_append,extra,List.append_nil]
  cases rows with
  | nil =>
    simp [front,tail,delegate,selected,arguments,bank,
      matchValue.matchValues,matchValue,matchAtom,Subst.lookup,List.find?]
  | cons row rest =>
    obtain ⟨a,b⟩ := row
    by_cases same : a = key
    · subst a
      simp [front,tail,delegate,selected,arguments,bank,entry,
        matchValue.matchValues,matchValue,matchAtom,Subst.lookup,List.find?,frontEnv,tailEnv]
    · have diff := mt (@faithful a key) same
      simp [front,tail,delegate,selected,arguments,bank,entry,
        matchValue.matchValues,matchValue,matchAtom,Subst.lookup,List.find?,tailEnv,
        same,diff]

theorem main_rows (q : Q) :
    (layout encode source).rows (host rules) (.inr q) =
      .evaluate [("rows",bank encode (source q).rows),("key",encode (source q).key)]
        delegate.body ::
        (rules.map rule).filterMap (selected "infer-row" (arguments encode (source q))) := by
  change (([front,tail,delegate] ++ rules.map rule).filterMap
    (selected "infer-row" (arguments encode (source q)))) = _
  rw [List.filterMap_append]
  simp [front,tail,delegate,selected,arguments,matchValue.matchValues,var_match,Subst.lookup,List.find?]

variable [DecidableEq V]

/-- Only the equation bodies of the authored rules still require
a local check. The enumerator handles hypotheses and facts for all
inputs independently of that check. -/
def ImplementsRules (body : Equations Q V) :=
  ∀ q, Selection (layout encode source) (host rules)
    ((body q).subst (fun i => .call (.inr i)))
    ((rules.map rule).filterMap (selected "infer-row" (arguments encode (source q))))

/-- To use the lookup in a larger program, keep its two equations
private. Only check the incoming variables and the syntactic selection
of the remaining rules. No assumption about a recursive run is needed. -/
theorem install (faithful : Function.Injective encode)
    (body : Equations Q V) (extras : Q → List Atom) (p : Program)
    (regular : ∀ i, OrdinaryCall p ((layoutWith encode source extras).head i)
      ((layoutWith encode source extras).inputs i))
    (reserved : ∀ r, (layoutWith encode source extras).rows p (.inl r) =
      (layout encode source).rows (host []) (.inl r))
    (primary : ∀ q, ∃ ctx rows,
      (layoutWith encode source extras).rows p (.inr q) =
        Control.evaluate ctx delegate.body :: rows ∧
      ctx.lookup "key" = some (encode (source q).key) ∧
      ctx.lookup "rows" = some (bank encode (source q).rows) ∧
      Selection (layoutWith encode source extras) p
        ((body q).subst (fun i => .call (.inr i))) rows) :
    Implements (layoutWith encode source extras) p (program source body) where
  arity := regular
  rows x := by
    cases x with
    | inl r =>
      obtain ⟨key,rows⟩ := r
      rw [reserved,lookup_rows encode source [] faithful]
      cases rows with
      | nil => exact .none
      | cons row rest =>
        obtain ⟨a,b⟩ := row
        change Selection _ _
          ((scan ⟨key,(a,b)::rest⟩).subst (fun i => .call (.inl i : Request V ⊕ Q))) _
        have recurse : Body (layoutWith encode source extras) p
            (.call (.inl ⟨key,rest⟩))
            (tailEnv (encode key) (entry encode (a,b)) (bank encode rest)) tail.body :=
          .call ⟨regular _, rfl,.cons (.bound "key" _ rfl)
            (.cons (.bound "tail" _ rfl) (.nil _))⟩
        rw [scan,Code.subst]
        apply Selection.join
        · split
          · exact .one (.bound rfl)
          · exact .none
        · exact .one recurse
    | inr q =>
      obtain ⟨env,rows,selectedRows,key,rowsEq,shape⟩ := primary q
      rw [selectedRows]
      have first : Body (layoutWith encode source extras) p (.call (.inl (source q)))
          env delegate.body :=
        .call ⟨regular _, rfl,.cons (.bound "key" _ key)
          (.cons (.bound "rows" _ rowsEq) (.nil _))⟩
      have twice (e : Code Q V) :
          (e.subst (fun i => .call (.inr i : Request V ⊕ Q))).subst
            (fun i => .call (Sum.map id id i)) = e.subst (fun i => .call (.inr i : Request V ⊕ Q)) := by
        induction e <;> simp only [Code.subst,Sum.map_inr,id_eq, *]
      change Selection _ _ ((client source body q).subst (fun i => .call (Sum.map id id i))) _
      rw [client, Code.subst, twice]
      exact .join (left := [_]) (.one first) shape

theorem implements (faithful : Function.Injective encode)
    (body : Equations Q V) (localRules : ImplementsRules encode source rules body) :
    Implements (layout encode source) (host rules) (program source body) := by
  refine install encode source faithful body (fun _ => []) (host rules)
    (arity _ _ _) ?_ ?_
  · rintro ⟨key,rows⟩
    change (layout encode source).rows (host rules) _ = _
    rw [lookup_rows encode source rules faithful,lookup_rows encode source [] faithful]
  · intro q
    exact ⟨_,_,main_rows encode source rules q,rfl,rfl,localRules q⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Dictionary
