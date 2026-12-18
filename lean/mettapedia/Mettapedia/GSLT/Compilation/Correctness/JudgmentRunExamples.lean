module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedJudgmentRun
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentReductionExamples
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearchExamples
public meta import Mettapedia.GSLT.Compilation.Correctness.PresentedJudgmentRun
public meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentReductionExamples
public meta import Mettapedia.GSLT.Compilation.Correctness.AuthoredSearchExamples

/-!
# A single typed trial with three observations

The early language has no equations. Its unused judgment convert is
identified with allow when it is interpreted in the next language.
There, a new hypothesis uses convert and gives an equality enabling
a move under a binder. One index cone must account for the identified
maps, a newly valid sequent and the new move.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Examples

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory
open WalkingParallelPair
open ContextualPresentation (Interpretation FiniteGenerators DecidableNames)
open AuthoredStages.Examples (support full supported free joined)
open Mettapedia.OSLF.Binding (mapSorts_id)
open IndexedOperational.OperationalColimits (Test)

def early : JudgmentReduction :=
  { bare with assumptions := [claim .allow outer inner, claim .allow outer inner] }

def rename (a : Head) : A ⟶ A where
  forms :=
    { TheoryMaps.JudgmentMap.ident A.arity with
      head := fun h => match h with
        | .convert => a
        | .allow => .allow
        | .reduce => .reduce }
  proof := (Interpretation.ident A).proof
  assign := (Interpretation.ident A).assign

def renameAt (a : Head) : early ⟶ early where
  hom := rename a
  context := mapSorts_id _
  sort := rfl
  assumptions := by
    intro j h
    rcases List.mem_cons.mp h with rfl | h
    · exact (Translation.id early).assumptions _ (List.mem_cons_self ..)
    · obtain rfl := List.mem_singleton.mp h
      exact (Translation.id early).assumptions _ (List.mem_cons_self ..)
  laws := by intro c mem; cases mem
  transitions := by
    intro c hc
    obtain ⟨d,hd,proof⟩ := Translation.identity_roles early early.steps c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨d,hd,proof⟩

def expand : early ⟶ R where
  hom := 𝟙 _
  context := mapSorts_id _
  sort := rfl
  assumptions j h := (Translation.id R).assumptions j (by
    rcases List.mem_cons.mp h with rfl | h
    · exact .head _
    · obtain rfl := List.mem_singleton.mp h
      exact .head _)
  laws := by intro c mem; cases mem
  transitions := (Translation.id R).transitions

def collapse := renameAt .allow ≫ expand

abbrev G := parallelPair collapse collapse

def finite : FiniteGenerators A :=
  ⟨inferInstanceAs (Fintype Unit),fun _ => inferInstanceAs (Fintype Bool),
    ⟨{Head.allow,Head.reduce,Head.convert},by intro x; cases x <;> simp⟩,
    inferInstanceAs (Fintype Empty)⟩

def names : DecidableNames A :=
  ⟨inferInstanceAs (DecidableEq Unit),fun _ => inferInstanceAs (DecidableEq Bool),
    inferInstanceAs (DecidableEq Head),inferInstanceAs (DecidableEq Empty)⟩

def typed : R.Reader := by
  let p := @canonical R (fun _ => inferInstanceAs (Encodable Bool)) names.sorts
    (inferInstanceAs (Encodable Empty)) (inferInstanceAs (Encodable Bool)) names.heads
    names.operations names.names fun _ => ⟨0,Equiv.equivOfIsEmpty (Fin 0) Empty⟩
  exact {p with plan := plan}

def direct : early.Reader where
  same := typed.same
  states := typed.states
  plan := plan

def change : R.Chain := [(outer,true,⟨0,by decide⟩,eqProof)]

def action (site : Nat) (refs : List Nat) : R.Firing :=
  (outer,change,inner,(⟨0,by decide⟩,wire site refs),[])

def withHint (proof : R.Firing) : R.Reader where
  same := typed.same
  states := typed.states
  plan := plan
  suggest
    | .contraction,_,_,_ => some proof
    | _,_,_,_ => none

def readers (d : R.Firing) : ∀ i, (G.obj i).Reader
  | .zero => direct
  | .one => withHint d

def labels : ∀ i, DecidableNames (G.obj i).language
  | .zero => names
  | .one => names

def input : ↥support.toFinset := ⟨zero,full zero⟩
def arrival : ↥support.toFinset := ⟨one,full one⟩

def request (a : Head) : Request G support.toFinset where
  comparisons := 1
  pair _ := ⟨early,input,input,𝟙 _,renameAt a⟩
  basis _ := finite
  sequents := 1
  hypotheses _ := [⟨input,claim .convert outer inner⟩]
  conclusion _ := ⟨input,claim .allow outer inner⟩
  observations := 1
  first _ := ⟨input,marker⟩
  last _ := ⟨arrival,inner⟩
  query _ := .contraction

def mixed (law : Bool) (a : Head) (d : R.Firing) :=
  Request.search (readers d) labels (AuthoredStages.Examples.parallel law)
    support (by decide) [0,1] (request a)

theorem respects : (AuthoredStages.Examples.parallel true).Respects G := by
  intro i j f g _
  cases f <;> cases g <;> rfl

/-- Every checked kind of observation treats the endpoint literally
until the receipt provides a proof of conversion. -/
theorem local_checks :
    (typed.test .same).check marker outer () = false ∧
    typed.convert.check marker outer change = true ∧
    typed.convert.check outer marker [(marker,false,⟨0,by decide⟩,eqProof)] = true ∧
    typed.convert.check outer marker [(marker,true,⟨0,by decide⟩,eqProof)] = false ∧
    typed.fire.check marker inner (action 3 [0,1]) = true ∧
    typed.fire.check marker inner (action 4 [1,1]) = true ∧
    typed.fire.check marker outer (action 3 [0,1]) = false ∧
    typed.path.check marker inner [(inner,action 4 [1,0])] = true ∧
    typed.path.check marker outer [] = false ∧
    (typed.test .modulo).check marker outer (marker,[],change) = true := by
  decide +kernel

def mask : Head → Head
  | .convert => .allow
  | .allow => .allow
  | .reduce => .reduce

def changeHead (f : Head → Head) (M : TheoryMaps.JudgmentMap arities arities) :
    TheoryMaps.JudgmentMap arities arities := { M with head := f }

theorem repeat_rename : renameAt .allow ≫ renameAt .allow = renameAt .allow := by
  apply Translation.ext
  apply Interpretation.ext
  · let J := TheoryMaps.JudgmentMap.ident A.arity
    change changeHead (mask ∘ mask) (J.comp J) = changeHead mask J
    have same : mask ∘ mask = mask := by funext h; cases h <;> rfl
    rw [same,TheoryMaps.JudgmentMap.ident_comp]
  · intro j
    exact Empty.elim j

theorem identified : collapse = renameAt .allow ≫ collapse := by
  unfold collapse
  rw [← Category.assoc,repeat_rename]

theorem reading (r : ∀ i ∈ support.toFinset, i ⟶ one) :
    (request .allow).trial (readers (action 3 [0,1])) labels one r 2 = true := by
  have move : G.map (r zero (full zero)) = collapse := by
    cases (r zero (full zero)) <;> rfl
  have endAt : G.map (r one (full one)) = 𝟙 R := by
    cases (r one (full one))
    rfl
  have premise :
      Request.fact (F := G) one r ⟨input,claim .convert outer inner⟩ = claim .allow outer inner := by
    unfold Request.fact
    simp only [input,move]
    exact (Interpretation.judgment_comp (rename .allow) (Interpretation.ident A)
      (claim .convert outer inner)).symm.trans ((Interpretation.judgment_ident _).trans
        (Interpretation.judgment_ident (G := A) (claim .allow outer inner)))
  have goal :
      Request.fact (F := G) one r ⟨input,claim .allow outer inner⟩ = claim .allow outer inner := by
    unfold Request.fact
    simp only [input,move]
    exact (Interpretation.judgment_comp (rename .allow) (Interpretation.ident A)
      (claim .allow outer inner)).symm.trans ((Interpretation.judgment_ident _).trans
        (Interpretation.judgment_ident (G := A) (claim .allow outer inner)))
  have firstAt : Request.term (F := G) one r ⟨input,marker⟩ = marker := by
    unfold Request.term
    simp only [input,move]
    exact (Translation.composite_term (renameAt .allow) expand marker).trans
      ((congrArg expand.value (Translation.identity_term early marker)).trans
        (Translation.identity_term R marker))
  have lastAt : Request.term (F := G) one r ⟨arrival,inner⟩ = inner := by
    unfold Request.term
    simp only [arrival,endAt]
    exact Translation.identity_term R inner
  unfold Request.trial
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · apply ((request .allow).compatible_iff ..).mpr
    intro i
    change (𝟙 early) ≫ G.map (r zero (full zero)) = renameAt .allow ≫ G.map (r zero (full zero))
    rw [move,Category.id_comp]
    exact identified
  · dsimp only [request,List.map]
    rw [premise,goal]
    decide +kernel
  · dsimp only [request]
    rw [firstAt,lastAt]
    decide +kernel

private theorem succeeds
    (test : (k : WalkingParallelPair) → (∀ i ∈ support.toFinset, i ⟶ k) → Nat → Bool)
    (ok : ∀ r, test one r 2 = true) :
    (AuthoredStages.Examples.parallel true).search support (by decide) [0,1] test 57 = true := by
  have hit : ((AuthoredStages.Examples.parallel true).visit support (by decide) [0,1] 8).isSome :=
    by decide +kernel
  obtain ⟨⟨k,r⟩,hr⟩ := Option.isSome_iff_exists.mp hit
  have tip : k = one := by
    have edge := r one (full one)
    cases edge
    rfl
  subst k
  change ((AuthoredStages.Examples.parallel true).visit support (by decide) [0,1] 8).any
    (fun s => test s.1 s.2 2) = true
  rw [hr]
  exact ok r

/-- At this index the route word and the proof of the parallel pair
are shared with the proof of a sequent and the contraction. -/
theorem mixed_yes : mixed true .allow (action 3 [0,1]) 57 = true :=
  succeeds ((request .allow).trial (readers (action 3 [0,1])) labels) reading

#guard mixed true .allow (action 3 [0,1]) 57
#guard mixed true .allow (action 4 [1,1]) 57
#guard !mixed true .allow (action 3 [0,2]) 57
#guard !mixed true .allow (action 5 [0,1]) 57
#guard !mixed true .reduce (action 3 [0,1]) 57
#guard !mixed false .allow (action 3 [0,1]) 57

theorem realized : (request .allow).holds (AuthoredStages.Examples.parallel true)
    (free true) joined respects :=
  (Request.colimit_iff (readers (action 3 [0,1])) labels (AuthoredStages.Examples.parallel true)
    (free true) joined respects support (by decide) [0,1] supported _).mp ⟨57,mixed_yes⟩

/-- A non-existent rule proposed at every opportunity cannot
suppress the exhaustive branch. -/
theorem bad_hint : ∃ n, mixed true .allow (action 5 [0,1]) n = true :=
  (Request.colimit_iff (readers (action 5 [0,1])) labels (AuthoredStages.Examples.parallel true)
    (free true) joined respects support (by decide) [0,1] supported _).mpr realized

theorem missing_law (a : Head) (d : R.Firing) (n : Nat) : mixed false a d n = false := by
  simp [mixed,Request.search,PresentedRoutes.Presentation.search,AuthoredStages.Examples.no_cone]

theorem separated : collapse ≠ renameAt .reduce ≫ collapse := by
  intro same
  have wrong := congrArg (fun f : early ⟶ R => f.hom.forms.head Head.convert) same
  change Head.allow = Head.reduce at wrong
  cases wrong

theorem wrong_map (d : R.Firing) (n : Nat) : mixed true .reduce d n = false := by
  by_contra miss
  obtain ⟨_,k,_,r,_,pairs,_⟩ :=
    (Request.search_iff (readers d) labels (AuthoredStages.Examples.parallel true)
      support (by decide) [0,1] (request .reduce)).mp ⟨n,Bool.eq_true_of_not_eq_false miss⟩
  have tip : k = one := by
    have edge := r one (full one)
    cases edge
    rfl
  subst k
  have same := pairs ⟨0,by decide⟩
  change (𝟙 early) ≫ G.map (r zero (full zero)) = renameAt .reduce ≫ G.map (r zero (full zero)) at same
  have leg : G.map (r zero (full zero)) = collapse := by
    cases (r zero (full zero)) <;> rfl
  rw [leg,Category.id_comp] at same
  exact separated same

theorem new_sequent :
    ¬ ContextualPresentation.Open.Witness A
      [claim .convert outer inner] (claim .allow outer inner) := by
  intro h
  have proof := (ContextualPresentation.Open.witness_iff A _ _).mp h
  have excludes : ∀ q : A.stage.source.Judgment,
      A.stage.source.Derives
        (· ∈ ContextualPresentation.Open.inputs A [claim .convert outer inner]) q →
      q ≠ (claim .allow outer inner,()) := by
    intro q pr
    cases pr with
    | hyp mem =>
      obtain rfl := List.mem_singleton.mp mem
      intro eq
      cases eq
    | infer enabled _ =>
      obtain ⟨r,_⟩ := enabled
      let hit : A.rules.Instance (ContextualPresentation.Open.label A) q.1 q.2 := r
      intro eq
      subst q
      obtain ⟨site,_,_,given,_⟩ := hit
      cases site <;> cases given
  exact excludes _ proof rfl

theorem new_move : ¬ early.source.IsRedex marker := by
  rintro ⟨x,move⟩
  let f : early ⟶ bare :=
    { hom := 𝟙 _
      context := mapSorts_id _
      sort := rfl
      assumptions := expand.assumptions
      laws := (Translation.id bare).laws
      transitions := (Translation.id bare).transitions }
  have step := f.action.mapStep move
  have keep : f.action.mapTerm marker = marker := Translation.identity_term early marker
  rw [keep] at step
  exact blocked ⟨_,step⟩

#print axioms new_move
#print axioms new_sequent

#print axioms local_checks
#print axioms realized
#print axioms bad_hint
#print axioms missing_law
#print axioms wrong_map

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Examples
