module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeGuard

/-!
# Retaining selected assumptions across a binder

At the outer site the premise has a fixed input. Its local view consists
of the entire shifted bank, telescope and family vector. Forming this
view uses the scope operation of the premise. It neither looks up the
new key nor evaluates a judgment. The program performs both tasks.

The same equations work for every question, including a telescope with
open dependent types and any number of assumptions in arbitrary families.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.ScopeCollision.Family

open Hosting.Premises
open ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Literal matchValue matchBinding)
open CompletedEquations PeTTaExecution

def below (q : Q) : Q := retained.question Empty.elim q

theorem child (q : Q) (v : Empty → T) : retained.question v q = below q := by
  have same : v = Empty.elim := funext (fun x => nomatch x)
  rw [same]
  rfl

theorem code (q : Q) :
    (page restricted).ruleCode tests q =
      if key = q.input then
        .superpose (.letE (.call (below q)) fun a =>
          if answer = a then .quote answer else .empty) .empty
      else .empty := by
  have known (s : Found Nat Empty) :
      LanguageDef.SignatureIndexedABT.Scheme.fill id s.value 0 conclusion.input = key := rfl
  have result (s : Found Nat Empty) :
      LanguageDef.SignatureIndexedABT.Scheme.fill id s.value 1 conclusion.output = answer := rfl
  unfold Page.ruleCode compile Page.authored
  change translate (([Citation.inference (F := single restricted) ()].filterMap
    (pick tests q)).foldr _ _) = _
  have choose :
      pick tests q (.inference ()) =
        if key = q.input then
          some (Clause.use (below q) fun a => if answer = a then .give answer else .fail)
        else none := by
    change (Found.matched ([] : Found Nat Empty) 0 conclusion.input q.input).map
      (emit restricted q (fun _ => true) [retained]) = _
    rw [Found.matched,known]
    split
    · simp only [Option.map_some,emit,child,↓reduceIte]
      congr 2
      funext a
      have m (s : Found Nat Empty) :
          s.matched retained.binders.length retained.judgment.output a =
            if answer = a then some (s ++ LanguageDef.SignatureIndexedABT.Scheme.proposals
              1 conclusion.output a) else none := by
        change s.matched 1 conclusion.output a = _
        rw [Found.matched,result]
      rw [m]
      by_cases good : answer = a
      · rw [ite_eq_left good,ite_eq_left good]
        rfl
      · rw [ite_eq_right good,ite_eq_right good]
    · rfl
  by_cases hit : key = q.input
  · simp only [List.filterMap_cons,choose,hit,↓reduceIte,List.filterMap_nil,
      List.foldr_cons,List.foldr_nil,translate]
    congr 2
    funext a
    split <;> rfl
  · simp only [List.filterMap_cons,choose,hit,↓reduceIte,List.filterMap_nil,List.foldr_nil,translate]

def bank (q : Q) := Dictionary.bank encode ((page restricted).inputs q).rows
def telescope (q : Q) : Atom := .expression (q.context.map encode)
def familiesOf (q : Q) : Atom := .expression (Frame.tags q.hypotheses)

def views (q : Q) : Atom :=
  if key = q.input then
    .expression [bank (below q),telescope (below q),familiesOf (below q)]
  else .expression []

def request : Atom :=
  .expression [.symbol "infer-row",Syntax.numeral 1,.var "shifted",
    .var "under",.var "retained",.expression [.symbol "quote",.expression []]]

def rhs : Atom :=
  .expression [.symbol "let",encode answer,request,Root.yieldAnswer]

def arm : Frame.Arm :=
  {key := encode key, views := .expression [.var "shifted",.var "under",.var "retained"],body := rhs}

def program := Frame.host [arm]
def layout := Frame.layout (page restricted) encode views

def bindings (q : Q) : Subst :=
  [("retained",familiesOf (below q)),("under",telescope (below q)),
   ("shifted",bank (below q)),("families",familiesOf q),
   ("telescope",telescope q),("rows",bank q)]

theorem selected_rule (q : Q) :
    selected "infer-row" (Frame.arguments (page restricted) encode views q) (Frame.equation arm) =
      if key = q.input then some (.evaluate (bindings q) rhs) else none := by
  change selected "infer-row" [encode q.input,bank q,telescope q,familiesOf q,views q] _ = _
  simp only [selected,Frame.equation,arm,↓reduceIte,matchValue.matchValues,match_key]
  split
  · rename_i h
    simp [views,h,matchValue.matchValues,Dictionary.var_match,Subst.lookup,List.find?,bindings,matchValue]
  · rfl

theorem arguments (q : Q) :
    layout.inputs (.inr (below q)) =
      [Syntax.numeral 1,bank (below q),telescope (below q),familiesOf (below q),.expression []] := by
  have ground : key ≠ (below q).input := by intro e;cases e
  change [Syntax.numeral 1,bank (below q),telescope (below q),familiesOf (below q),views (below q)] = _
  rw [views,ite_eq_right ground]

theorem recursive_call (q : Q) :
    Body layout program (.call (.inr (below q))) (bindings q) request := by
  apply Body.call
  refine ⟨Frame.arity (page restricted) encode views [arm] (.inr (below q)),rfl,?_⟩
  rw [arguments]
  exact .cons (.grounded _) (.cons (.bound "shifted" _ rfl)
    (.cons (.bound "under" _ rfl) (.cons (.bound "retained" _ rfl)
      (.cons (.quoted (.expression []) rfl) (.nil _)))))

theorem test (env : Subst) (a : T) :
    matchBinding env (encode answer) (encode a) = if answer = a then some env else none := by
  have lit : Literal (encode answer) := tag_literal 1
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro s h; cases h),
    SpaceSemantics.matchValue_literal lit]
  simp [faithful.eq_iff]

theorem branch (q : Q) :
    Body layout program
      (.letE (.call (.inr (below q))) (fun a => if answer = a then .quote answer else .empty))
      (bindings q) rhs := by
  refine Body.pattern (recursive_call q) ?_ ?_
  · intro a h
    change matchBinding _ _ (encode a) = _ at h
    rw [test] at h
    split at h
    · cases h
    · rename_i ne
      rw [ite_eq_right ne]
  · intro a more h
    change matchBinding _ _ (encode a) = _ at h
    rw [test] at h
    split at h
    · rename_i eq
      rw [ite_eq_left eq]
      cases h
      exact .quote rfl
    · cases h

theorem shape : Frame.ImplementsRules (page restricted) encode views [arm] tests := by
  intro q
  rw [code]
  unfold Frame.chosen
  rw [List.map_cons,List.filterMap_cons,selected_rule]
  by_cases hit : key = q.input
  · rw [ite_eq_left hit,ite_eq_left hit,Code.subst,Code.subst,Code.subst]
    have renameK (v : T) :
        Code.subst (fun x : Q => .call (.inr x : Dictionary.Request T ⊕ Q))
          (if answer = v then .quote answer else .empty) =
          if answer = v then .quote answer else .empty := by
      split <;> rfl
    simp only [renameK]
    exact .join (left := [_]) (right := []) (.one (branch q)) .none
  · rw [ite_eq_right hit,ite_eq_right hit]
    exact .none

theorem returns (q : Q) (w z : World) (b : Multiset T) :
    ReturnsBag layout program (.inr q) w b z ↔
      (page restricted).clauses.Ends .written q b ∧ w = z :=
  Frame.realized_iff (page restricted) encode views [arm] tests faithful shape _ _ _ _

theorem distinguished (w : World) :
    ReturnsBag layout program (.inr (tagged 0)) w {answer} w ∧
    ReturnsBag layout program (.inr (tagged 1)) w 0 w := by
  rw [returns,returns,← (page restricted).definition_eq tests,← compile_iff,← compile_iff]
  exact ⟨⟨⟨[answer],families.2.1,rfl⟩,rfl⟩,⟨⟨[],families.2.2,rfl⟩,rfl⟩⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.ScopeCollision.Family
