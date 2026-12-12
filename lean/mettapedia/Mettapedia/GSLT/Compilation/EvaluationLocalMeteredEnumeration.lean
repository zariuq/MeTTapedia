module

public import Mettapedia.GSLT.Compilation.EvaluationLocalMeteredReadback
import all Mettapedia.GSLT.Compilation.EvaluationLocalMeteredReadback
import all Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

/-! # Executable finite guest waves

Inspect the authored word, follow every offered occurrence, and resume
each returned field with the allowance it leaves. The list certifies
membership in the metered source semantics in both directions.
-/

public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls

open Control.LocalStrategy (Language Item Place inspect inspect_iff)
open Control.LocalStrategy.Budget (Result Run)
open private size_and_identity from Mettapedia.GSLT.Compilation.EvaluationLocalMeteredReadback
open private child_of_offer from Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

variable {T M F E : Type}

structure Wave (l : Language T M F E) (fuel : Nat) (mode : M) (term : T) (word : List (Item M F)) where
  replies : List (Outcome T E)
  exact : ∀ observed, observed ∈ replies ↔ Delivers l fuel mode term word observed.1 observed.2

private def combine (first : List E) (after : Outcome T E) : Outcome T E :=
  (first ++ after.1, after.2)

private def Resumes (l : Language T M F E) (fuel : Nat) (mode : M) (place : Place T)
    (rest : List (Item M F)) (child reply : Outcome T E) : Prop :=
  match child.2 with
  | .pending .. => reply = child
  | .answer v => ∃ tail : Outcome T E,
      Delivers l (fuel - child.1.length) mode (place.put v) rest tail.1 tail.2 ∧
        combine child.1 tail = reply

abbrev Smaller : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

private def buildWave (l : Language T M F E) (rank : T → Nat)
    (descends : ∀ t f x, l.locate t f = some x → rank x.child < rank t)
    (fuel : Nat) (mode : M) (term : T) (word : List (Item M F))
    (recur : ∀ fuel' mode' term' (word' : List (Item M F)),
      Smaller (fuel', rank term', word'.length) (fuel, rank term, word.length) →
      Wave l fuel' mode' term' word') : Wave l fuel mode term word := by
  cases offered : inspect l mode term word with
  | value =>
    refine ⟨[([], .answer term)], ?_⟩
    rintro ⟨history,result⟩
    constructor
    · rintro found
      have same := List.mem_singleton.mp found
      cases same
      exact .value offered
    · intro source
      cases source <;> simp_all
  | stuck | pending =>
    refine ⟨[], ?_⟩
    rintro ⟨history,result⟩
    exact ⟨fun no => False.elim (List.not_mem_nil no), fun source => by cases source <;> simp_all⟩
  | root first more =>
    cases fuel with
    | zero =>
      let cut (candidate : E × T) : Outcome T E := ([],.pending term candidate.1)
      refine ⟨(first :: more).map cut, ?_⟩
      rintro ⟨history,result⟩
      constructor
      · rintro found
        obtain ⟨⟨event,reduct⟩,chosen,same⟩ := List.mem_map.mp found
        cases same
        exact .cut offered chosen
      · intro source
        cases source with
        | @cut _ _ _ _ _ event reduct ready chosen =>
          rw [offered] at ready
          cases ready
          exact List.mem_map_of_mem (f := cut) chosen
        | value | resume | childCut => simp_all
    | succ left =>
      let branches (candidate : E × T) : Wave l left mode candidate.2 (l.word mode candidate.2) :=
        recur left mode candidate.2 (l.word mode candidate.2) (Prod.Lex.left _ _ (by omega))
      let add (event : E) (seen : Outcome T E) : Outcome T E := (event :: seen.1, seen.2)
      refine ⟨(first :: more).flatMap (fun p => (branches p).replies.map (add p.1)), ?_⟩
      rintro ⟨history,result⟩
      constructor
      · rintro found
        obtain ⟨⟨event,reduct⟩,chosen, branch⟩ := List.mem_flatMap.mp found
        obtain ⟨⟨tail,end_⟩,present,same⟩ := List.mem_map.mp branch
        cases same
        exact .root offered chosen ((branches (event,reduct)).exact _ |>.mp present)
      · intro source
        cases source with
        | @root _ _ _ _ _ _ event reduct tail _ ready chosen ran =>
          rw [offered] at ready
          cases ready
          exact List.mem_flatMap.mpr ⟨(event,reduct), chosen, List.mem_map.mpr
            ⟨(tail,result), (branches (event,reduct)).exact _ |>.mpr ran, rfl⟩⟩
        | value | resume | childCut => simp_all
  | child sub x rest =>
    have located := child_of_offer ((inspect_iff ..).mp offered)
    have shorter := located.2
    have smaller : rank x.child < rank term := by
      obtain ⟨field, selected⟩ := located.1
      exact descends term field x selected
    have restores : x.put x.child = term := by
      obtain ⟨_, selected⟩ := located.1
      exact l.readback selected
    let children := recur fuel sub x.child (l.word sub x.child) (Prod.Lex.right _ (Prod.Lex.left _ _ smaller))
    let resume (received : {r : Outcome T E // r ∈ children.replies}) :
        {rows : List (Outcome T E) // ∀ r, r ∈ rows ↔ Resumes l fuel mode x rest received.1 r} := by
      cases answer : received.1.2 with
      | pending redex event => exact ⟨[received.1], fun _ => by simp [Resumes, answer]⟩
      | answer v =>
        have complete := (children.exact _).mp received.2
        have bounds := size_and_identity complete
        have decreases : fuel - received.1.1.length < fuel ∨
            (fuel - received.1.1.length = fuel ∧ x.put v = term) := by
          cases earlier : received.1.1 with
          | nil => exact .inr ⟨by simp, by rw [bounds.2 answer earlier, restores]⟩
          | cons e es => exact .inl (by simp only [earlier,List.length_cons] at bounds ⊢; omega)
        let next := recur (fuel - received.1.1.length) mode (x.put v) rest (by
          rcases decreases with paid | ⟨sameFuel, restored⟩
          · exact Prod.Lex.left _ _ paid
          · rw [sameFuel, restored]
            exact Prod.Lex.right _ (Prod.Lex.right _ shorter))
        exact ⟨next.replies.map (combine received.1.1), fun r => by
          simp only [List.mem_map, next.exact, Resumes, answer]⟩
    refine ⟨children.replies.attach.flatMap (fun entry => (resume entry).1), ?_⟩
    rintro ⟨history,result⟩
    constructor
    · rintro found
      obtain ⟨⟨⟨earlier,childResult⟩,present⟩,_,found⟩ := List.mem_flatMap.mp found
      have branch := (resume ⟨(earlier,childResult),present⟩).2 _ |>.mp found
      have child := (children.exact (earlier, childResult)).mp present
      cases childResult with
      | pending red e =>
        have same : (history,result) = (earlier,.pending red e) := branch
        cases same
        exact .childCut offered child
      | answer value =>
        obtain ⟨⟨later,out⟩,available,same⟩ := branch
        cases same
        exact .resume offered child available
    · intro source
      cases source with
      | @childCut _ _ _ _ _ _ _ _ redex event ready child =>
        rw [offered] at ready
        cases ready
        let known := (children.exact (history, .pending redex event)).mpr child
        refine List.mem_flatMap.mpr ⟨⟨(history,.pending redex event),known⟩, List.mem_attach _ _, ?_⟩
        exact (resume ⟨(history,.pending redex event),known⟩).2 _ |>.mpr rfl
      | @resume _ _ _ _ _ _ _ earlier value later _ ready child tail =>
        rw [offered] at ready
        cases ready
        let known := (children.exact (earlier,.answer value)).mpr child
        refine List.mem_flatMap.mpr ⟨⟨(earlier,.answer value),known⟩, List.mem_attach _ _, ?_⟩
        exact (resume ⟨(earlier,.answer value),known⟩).2 _ |>.mpr ⟨(later,result),tail,rfl⟩
      | value | cut | root => simp_all

private def enumerateAt (l : Language T M F E) (rank : T → Nat)
    (descends : ∀ t f x, l.locate t f = some x → rank x.child < rank t) (q : Request T M F) :
    Wave l q.fuel q.mode q.term q.word :=
  buildWave l rank descends q.fuel q.mode q.term q.word
    (fun left sub subject word _ => enumerateAt l rank descends ⟨left,sub,subject,word⟩)
termination_by (q.fuel, rank q.term, q.word.length)
decreasing_by assumption

def enumerate (l : Language T M F E) (rank : T → Nat)
    (descends : ∀ t f x, l.locate t f = some x → rank x.child < rank t)
    (fuel : Nat) (mode : M) (term : T) (word : List (Item M F)) : Wave l fuel mode term word :=
  enumerateAt l rank descends ⟨fuel,mode,term,word⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls
