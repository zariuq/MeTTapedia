module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedQueries
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedTrace

/-! # Source ordinals, live firing receipts and ordered queries -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding
open EvaluationAuthoredScopedRule (effective selectSpec consistent?)
open Control.AuthoredEvaluation (AnswerDemand AnswerResult)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def Session.value? {p : Compiled} (o : Nat) (w : Session p) :=
  EvaluationAuthoredScopedRule.WorldObjects.valueAt? p.machine.language p.machine.spec w.table w.objects w.store w.knowledge o

def Session.next {p : Compiled} (o : Nat) (can : Write Nat → Bool) (w : Session p) := (w.advance o can).map Prod.snd

def Session.ask {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) (request : AnswerDemand) (rounds : Nat) :
    AnswerResult Pattern := AnswerDemand.run (Session.next o can) (Session.value? o) rounds [w] request

theorem Session.ask_exact {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) (request : AnswerDemand) (rounds : Nat) :
    w.ask o can request rounds = request.observe
      (Control.FairOccurrenceEnumeration.prefixAnswers (Session.next o can) (Session.value? o) [w] rounds)
      (Control.FairOccurrenceEnumeration.status (Session.next o can) [w] rounds) := AnswerDemand.run_exact ..

/-- Every issued move comes from an admitted source row at the selected focus. -/
theorem Session.offers_iff {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) (h : Hit Nat) :
    h ∈ w.offers o can ↔ ∃ sort term path focus obj,
      w.objects[o]? = some (sort,term) ∧ selectSpec p.machine.spec term = .redex path focus ∧
      EvaluationAuthoredScopedRule.WorldObjects.object? (effective p.machine.language) sort term = some obj ∧
      ∃ row ∈ p.rows, h ∈ row.atObject w.table obj path focus w.store o w.knowledge can := by
  cases src : w.objects[o]? with
  | none => simp [Session.offers,src]
  | some pair =>
    obtain ⟨sort,term⟩ := pair
    cases sel : selectSpec p.machine.spec term with
    | value | blocked => simp [Session.offers,src,sel]
    | redex path focus =>
      cases seen : EvaluationAuthoredScopedRule.WorldObjects.object? (effective p.machine.language) sort term <;>
        simp [Session.offers,src,sel,seen,List.mem_flatMap]

/-- Exactly the generated closed clause must fire: one take, the retained reads
in their recorded order, and one in-place result. The successor knowledge is
the old history followed by the observations from this firing. -/
def Effect {O : Type} [DecidableEq O] (h : Hit O) (store : Store O) (k : EquationStore Tree) (can : Write O → Bool) (o : O) : Prop :=
  ∃ old made updated : Tree, ∃ retained : List Tree,
    h.taken.1 = o ∧ retained.length = h.reads.length ∧ can (.put h.taken made) = true ∧
    h.state.knowledge = k ++ (old :: retained).map (fun t => (t,t)) ∧
    h.state.present = store.live ∧ h.state.label o = updated ∧
    (∀ x, x ≠ o → h.state.label x = store.label x) ∧
    let clause : Clause Unit := {core := ⟨(),⟨[old],retained,[],[],[made]⟩,[]⟩,outputs := [.atTake 0]}
    Fires (E := CollectionPublication.E) (.parts RulePositions.anywhere {clauses := {clause}})
      ground (Interchange.state () k store) h.state can

open LanguageDef.BindingSyntax
open EvaluationScopedSchemaTerms (toFamily)
variable {l : LanguageDef.Source} {O : Type} [DecidableEq O]
local instance sessionTreeEq : DecidableEq Tree := Interchange.Ground.structuralEq

private theorem published_effect (ordinal : Nat) (sort : TypeExpr) (targets : Pattern → List (Term (signatureOf l) [] sort))
    (table : List Nat) {outer : TypeExpr} (obj : Term (signatureOf l) [] outer)
    (path : Path) (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) (ports : List Path) {h : Hit O}
    (mem : h ∈ publishTargets ordinal sort targets table obj path focus store o k can ports) :
    h.ordinal = ordinal ∧ Effect h store k can o := by
  unfold publishTargets at mem
  dsimp only [Id.run] at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  rename_i reads found
  obtain ⟨obj',_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨state,issued,last⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj last
  have fires := EvaluationReadReplacement.fires issued
  obtain ⟨_,_,_,_,grant,updated,_,stateEq⟩ := EvaluationReadReplacement.commit_iff.mp issued
  subst state
  exact ⟨rfl,_,_,updated,reads.map Prod.snd,rfl,by simp,grant,rfl,rfl,Function.update_self ..,
    (fun _ ne => Function.update_of_ne ne ..),fires⟩

theorem Row.effects (row : Row l) (table : List Nat) {outer : TypeExpr} (obj : Term (signatureOf l) [] outer)
    (path : Path) (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool)
    {h : Hit O} (mem : h ∈ row.atObject table obj path focus store o k can) :
    h.ordinal = row.ordinal.val ∧ Effect h store k can o := by
  cases row with
  | mk j ty plan =>
    cases plan with
    | literal a b =>
      simp only [Row.atObject] at mem
      exact published_effect j ty _ table obj path focus store o k can [] mem
    | firstOrder a b =>
      simp only [Row.atObject] at mem
      exact published_effect j ty _ table obj path focus store o k can [] mem
    | captureSubstitution a b ports =>
      simp only [Row.atObject] at mem
      exact published_effect j ty _ table obj path focus store o k can ports mem
    | stepPremises qs guest =>
      obtain ⟨⟨w,candidate⟩,_,result⟩ := List.mem_flatMap.mp mem
      obtain ⟨hit,issued,rfl⟩ := List.mem_map.mp result
      exact published_effect j ty _ table obj path focus store o k can [] (h := hit) issued
    | «scoped» c =>
      simp only [Row.atObject,EvaluationAuthoredScopedRule.Row.atObject,List.mem_map,Option.mem_toList] at mem
      obtain ⟨w,hit,rfl⟩ := mem
      obtain ⟨e,issued,end_⟩ := Option.bind_eq_some_iff.mp hit
      cases Option.some.inj end_
      obtain ⟨ctx,red,q,_,_,_,_,_,_,grant,eqn,fired⟩ := c.physical_event table (toFamily (embed obj)) path focus store o k can issued
      let hc := c.headsAt table
      let out := ScopedHeapTransfer.coded hc (ScopedEncoding.fillContext ctx q.result)
      refine ⟨rfl,ScopedHeapTransfer.coded hc red,ScopedHeapTransfer.coded hc q.result,out,
        [ScopedHeapTransfer.coded hc q.read],rfl,rfl,grant,?_,?_,?_,?_,fired⟩
      · change e.state.knowledge = _
        rw [eqn]; rfl
      · change e.state.present = _
        rw [eqn]; rfl
      · change e.state.label o = out
        rw [eqn]; exact Function.update_self ..
      · intro x ne
        change e.state.label x = _
        rw [eqn]; exact Function.update_of_ne ne ..

theorem Session.fires {p : Compiled} {w : Session p} {o : Nat} {can : Write Nat → Bool} {h : Hit Nat}
    (mem : h ∈ w.offers o can) : Effect h w.store w.knowledge can o := by
  obtain ⟨_,_,_,_,_,_,_,_,row,_,fromRow⟩ := (w.offers_iff o can h).mp mem
  exact (row.effects _ _ _ _ _ _ _ _ fromRow).2

theorem Session.preserves_knowledge {p : Compiled} {w : Session p} {o : Nat} {can : Write Nat → Bool} {h : Hit Nat}
    (mem : h ∈ w.offers o can) (ok : consistent? w.knowledge = true) : consistent? h.state.knowledge = true := by
  obtain ⟨_,_,_,_,_,_,_,hist,_⟩ := Session.fires mem
  simp [hist,consistent?,List.all_append] at ok ⊢
  exact ok

/-- The fair all-answers query eventually publishes precisely the values
on finite paths through the public, permission-checked mixed machine. -/
theorem Session.eventual_iff {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) (v : Pattern) :
    (∃ rounds, v ∈ (w.ask o can .all rounds).answers) ↔
      ∃ n z, Control.FairOccurrenceEnumeration.AtDepth (fun a b : Session p => ∃ h, (h,b) ∈ a.advance o can)
        [w] n z ∧ z.value? o = some v := by
  have one (a b : Session p) : b ∈ Session.next o can a ↔ ∃ h, (h,b) ∈ a.advance o can := by
    simp [Session.next,List.mem_map,Prod.exists]
  simpa only [Session.ask_exact,AnswerDemand.observe] using
    Control.FairOccurrenceEnumeration.eventually_iff (Session.next o can) one (Session.value? o) [w] v

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
