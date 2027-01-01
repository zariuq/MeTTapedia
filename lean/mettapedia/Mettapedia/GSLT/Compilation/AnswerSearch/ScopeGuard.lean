module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeSyntax
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeCollision
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeFrame

/-!
# An inference that can fire only at the root

An empty telescope is checked by one ordinary argument pattern. The
same four equations serve all terms, telescope lengths and assumptions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.ScopeCollision

open Hosting.Premises
open ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Literal matchValue)
open CompletedEquations PeTTaExecution

def encode : T → Atom := Syntax.numbered id

theorem faithful : Function.Injective encode := Syntax.numbered_faithful Function.injective_id

theorem tag_literal (n : Nat) : Literal (encode (.node n .nil)) := by
  refine .expression [Syntax.numeral n] ?_ ?_
  · intro a b h
    cases h
  · intro a h
    obtain rfl := List.mem_singleton.mp h
    exact .grounded _

theorem match_key (q : Q) :
    matchValue [] (encode key) (encode q.input) =
      if key = q.input then some [] else none := by
  rw [SpaceSemantics.matchValue_literal (show Literal (encode key) from tag_literal 0)]
  simp [faithful.eq_iff]

namespace Root

def plain (_ : Q) : Atom := .expression []

def yieldAnswer : Atom := .expression [.symbol "quote",encode answer]

def arm : Frame.Arm := {key := encode key, telescope := .expression [], body := yieldAnswer}

def program := Frame.host [arm]
def layout := Frame.layout (page atRoot) encode plain

theorem code (q : Q) :
    (page atRoot).ruleCode guard q =
      if key = q.input then
        .superpose (if q.context.isEmpty then .quote answer else .empty) .empty
      else .empty := by
  unfold Page.ruleCode compile Page.authored
  change translate (([Citation.inference (F := single atRoot) ()].filterMap
    (pick guard q)).foldr _ _) = _
  have choose :
      pick guard q (.inference ()) =
        if key = q.input then
          some (if q.context.isEmpty then .give answer else .fail) else none := by
    change (Found.matched ([] : Found Nat Empty) 0 conclusion.input q.input).map
      (emit atRoot q (fun _ => q.context.isEmpty) []) = _
    have found (s : Found Nat Empty) :
        LanguageDef.SignatureIndexedABT.Scheme.fill id s.value 0 conclusion.input = key := rfl
    rw [Found.matched,found]
    split
    · simp only [Option.map_some,emit]
      rfl
    · rfl
  by_cases same : key = q.input
  · simp only [List.filterMap_cons,choose,same,↓reduceIte,List.filterMap_nil,
      List.foldr_cons,List.foldr_nil,translate]
    split <;> rfl
  · simp only [List.filterMap_cons,choose,same,↓reduceIte,List.filterMap_nil,List.foldr_nil,translate]

def env (q : Q) : Subst :=
  [("views",plain q),("families",.expression (Frame.tags q.hypotheses)),
    ("rows",Dictionary.bank encode ((page atRoot).inputs q).rows)]

theorem selected_root (q : Q) :
    selected "infer-row" (Frame.arguments (page atRoot) encode plain q) (Frame.equation arm) =
      if key = q.input then
        if q.context.isEmpty then some (.evaluate (env q) yieldAnswer) else none
      else none := by
  change selected "infer-row" [encode q.input,Dictionary.bank encode ((page atRoot).inputs q).rows,
    .expression (q.context.map encode),.expression (Frame.tags q.hypotheses),plain q] _ = _
  simp only [selected,Frame.equation,arm,↓reduceIte,matchValue.matchValues,match_key]
  split
  · cases h : q.context with
    | nil =>
      simp [matchValue.matchValues,Dictionary.var_match,Subst.lookup,List.find?,env,plain,matchValue]
    | cons x xs =>
      simp [matchValue.matchValues,Dictionary.var_match,Subst.lookup,matchValue]
  · rfl

theorem shape : Frame.ImplementsRules (page atRoot) encode plain [arm] guard := by
  intro q
  rw [code]
  unfold Frame.chosen
  rw [List.map_cons,List.filterMap_cons,selected_root]
  by_cases same : key = q.input
  · rw [ite_eq_left same,ite_eq_left same,Code.subst]
    by_cases atBase : q.context.isEmpty = true
    · rw [ite_eq_left atBase,ite_eq_left atBase]
      exact .join (left := [_]) (right := []) (.one (.quote rfl)) .none
    · rw [ite_eq_right atBase,ite_eq_right atBase]
      exact .join (left := []) (right := []) .none .none
  · rw [ite_eq_right same,ite_eq_right same]
    exact .none

theorem returns (q : Q) (w z : World) (b : Multiset T) :
    ReturnsBag layout program (.inr q) w b z ↔
      (page atRoot).clauses.Ends .written q b ∧ w = z :=
  Frame.realized_iff (page atRoot) encode plain [arm] guard faithful shape _ _ _ _

theorem distinguished (w : World) :
    ReturnsBag layout program (.inr root) w {answer} w ∧
    ReturnsBag layout program (.inr inner) w 0 w := by
  rw [returns,returns,← (page atRoot).definition_eq guard,← compile_iff,← compile_iff]
  exact ⟨⟨⟨[answer],telescope.2.1,rfl⟩,rfl⟩,⟨⟨[],telescope.2.2,rfl⟩,rfl⟩⟩

end Root
end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.ScopeCollision
