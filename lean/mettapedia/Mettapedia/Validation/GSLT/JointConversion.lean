module

public meta import Mettapedia.GSLT.Compilation.Correctness.JointDerivation
public meta import Mettapedia.GSLT.Compilation.Correctness.JointSearch

public import Mettapedia.GSLT.Compilation.Correctness.JointSearch

/-!
# Conditional conversion and a circular premise

The only equation changes Cold to Ready using a permit. The transition
from Ready to Done has no condition. In one context the permit can be
obtained independently. In the other context its only justification
would be the very equality which needs it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.JointConversion

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open JointDerivation
open RelationReads (Use)
open EquationClosure (Instance)

inductive Room where
  | openDoor
  | closedDoor
  deriving DecidableEq

inductive Application where
  | key
  | cyclic (room : Room)

def cold := Pattern.apply "Cold" []
def ready := Pattern.apply "Ready" []
def done := Pattern.apply "Done" []

def permit : Use := ⟨"permit",[],[]⟩
def aliasLaw : Equation := ⟨"Activate",[],[.relationQuery "permit" []],cold,ready,none⟩
def finish : RewriteRule := ⟨"Finish",[],[],ready,done,none⟩
def language := LanguageDef.Source.ofRows "Doors" [] [] [aliasLaw] [finish]

def calculus : System Room Room Application Application where
  language _ := language
  ambient _ := .empty
  requests γ u j := u = permit ∧ j = γ
  origin i := i
  conclusion
    | .key => .openDoor
    | .cyclic γ => γ
  premises
    | .key => []
    | .cyclic γ => [.equal γ cold ready]

def listing : Search.Presentation calculus where
  instances
    | 0 => [.cyclic .openDoor,.cyclic .closedDoor]
    | 1 => [.key]
    | _ => []
  facts γ
    | 0 => [⟨permit,γ,rfl,rfl⟩]
    | _ => []

theorem coverage : Search.Covers listing := by
  constructor
  · intro i
    cases i with
    | key => exact ⟨1,List.mem_cons_self ..⟩
    | cyclic γ => cases γ <;> exact ⟨0,by simp [listing]⟩
  · rintro γ ⟨u,j,h⟩
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,List.mem_cons_self ..⟩

def table := RelationReads.extend .empty [permit]

theorem actual : Equivalent table language cold ready := by
  refine ⟨1,Relation.EqvGen.rel _ _ (.apply .hole (s := cold) (t := ready)
    (.inr ⟨aliasLaw,by decide +kernel,.forward,0,?_⟩))⟩
  rw [Instance]
  simp only [show Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw aliasLaw = true by decide +kernel,ite_true]
  refine ⟨by decide +kernel,[],by decide +kernel,[.base []],[],
    .equationalCons (.equationalQuery ?_) (.equationalNil _),by decide +kernel⟩
  exact ⟨[],by decide +kernel,[],.nil,[],by decide +kernel,by decide +kernel⟩

theorem positive : calculus.Valid (.step .openDoor cold done) := by
  intro D model
  have key : D .openDoor := model .key (by simp [calculus])
  let batch : (calculus.supply D .openDoor).Batch :=
    ⟨[permit],by
      intro u m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨.openDoor,⟨rfl,rfl⟩,key⟩⟩
  exact ⟨batch,ready,done,actual,⟨.rule 0 [] [],.equationalRule (rule := finish) (final := [])
    rfl (by decide +kernel) (.equationalNil _) (by decide +kernel)⟩,
    batch.equalities.iseqv.refl _⟩

theorem found :
    ∃ n, Search.check listing n (.step .openDoor cold done) = true :=
  (Search.search_iff coverage _).mpr positive

private theorem unlicensed {T : EquationClosure.Theory} {env : Engine.RelationEnv}
    (empty : ∀ xs, env.tuples "permit" xs = []) {e dir depth a b} (given : e ∈ language.equations) :
    ¬ Instance .schematic env language T e dir depth a b := by
  intro hit
  have he : e = aliasLaw := List.mem_singleton.mp given
  subst e
  rw [Instance] at hit
  rw [ite_eq_left (show Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw aliasLaw = true by decide +kernel)] at hit
  obtain ⟨_,bs,_,ws,final,h,_⟩ := hit
  rw [EquationFirings.same_premises] at h
  change Inputs.PremisesValid _ _ _ _ _ [.relationQuery "permit" []] _ _ _ at h
  cases h with
  | equationalCons head tail =>
    cases head with
    | equationalStep endPair => cases endPair
    | equationalQuery valid =>
      obtain ⟨tuple,seen,_⟩ := valid
      simp only [Guard.provided] at seen
      split at seen <;> simp [Engine.builtinRelationTuples,empty] at seen

def unlocked (j : Room) := j = .openDoor

theorem isolated : calculus.Model unlocked := by
  intro i all
  cases i with
  | key => rfl
  | cyclic γ =>
    cases γ with
    | openDoor => rfl
    | closedDoor =>
      obtain ⟨f,n,eq⟩ := all (.equal .closedDoor cold ready) List.mem_cons_self
      have empty : f.rows = [] := by
        cases rows : f.rows with
        | nil => rfl
        | cons u us =>
          obtain ⟨j,⟨_,rfl⟩,bad⟩ := f.approved u (by rw [rows]; simp)
          cases bad
      have denied : ∀ xs, f.provider.tuples "permit" xs = [] := by
        simp [ConversionReads.Supply.Batch.provider,empty,RelationReads.extend,calculus,
          System.supply,Engine.RelationEnv.empty]
      have same : cold = ready := by
        cases n with
        | zero => exact eq
        | succ n =>
          change Relation.EqvGen (EquationClosure.Edge .schematic f.provider language
            (EquationClosure.level .schematic f.provider language n)) cold ready at eq
          generalize cold = s, ready = t at eq ⊢
          induction eq with
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih jk => exact ih.trans jk
          | rel _ _ e =>
            cases e with
            | apply c arg =>
              rcases arg with h | ⟨_,inside,_,_,proof⟩
              · cases h with
                | bagPerm m _ _ | setPerm m _ _ | setDedup m _ => cases m
                | flatten r _ _ | singleton r _ _ | unitElim r _ _ | emptyUnit r _ _ => cases r.authored
              · exact False.elim (unlicensed denied inside proof)
      exact False.elim ((by decide +kernel : cold ≠ ready) same)

theorem circular : ¬∃ n, Search.check listing n (.claim .closedDoor) = true :=
  fun found => by cases (Search.search_iff coverage _).mp found unlocked isolated

theorem no_return :
    ¬∃ tree, JudgmentCalls.returns calculus.layout (.equal .closedDoor cold ready) tree := by
  intro h
  have equal := (calculus.answers_iff _).mp h
  exact circular ((Search.search_iff coverage _).mpr (fun _ model =>
    model (.cyclic .closedDoor) (by simpa [calculus] using equal _ model)))

#guard !(Search.check listing 1 (.claim .openDoor))
#guard Search.check listing 2 (.claim .openDoor)
#guard Search.check listing 3 (.equal .openDoor cold ready)
#guard Search.check listing 3 (.step .openDoor cold done)
#guard !(Search.check listing 3 (.step .closedDoor cold done))

end Mettapedia.Validation.GSLT.JointConversion
