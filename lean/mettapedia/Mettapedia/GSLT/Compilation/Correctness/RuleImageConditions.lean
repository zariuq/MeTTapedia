module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTyping
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTables
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Structural premises under substitution in an authored theory

A named inference can conclude a judgment, and a movement can conclude
an equation or a step. Thus no declaration can supply a missing proof
of apartness or absence. They are tested on the terms obtained *after*
the assignment, with all the original formation checks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource

variable {ds : Signature} {n m : Nat}

def structural : Goal ds n → Bool
  | .apart .. | .absent .. => true
  | _ => false

theorem structural_subst (σ : Assignment n m) (g : Goal ds n) :
    structural (g.atSub σ) = structural g := by cases g <;> rfl

private theorem result_kind {e : Entry} {guess : Suggestions} {s : Scope n}
    {out : ParametricDecode.Goal} {g : Goal ds n} (read : result e ds guess s out = some g) :
    structural g = false := by
  cases out <;>
    simp only [result,comparison,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read
  · obtain ⟨_,_,rfl⟩ := read
    rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := read
    rfl
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := read
    rfl

theorem Theory.not_structural (T : Theory) (i : T.Index) :
    structural (T.atIndex i).conclusion = false := by
  obtain ⟨e,_,_,p,_,_,ps,g,_,read,eq⟩ := written _ _ _ (T.occurred i)
  have old := result_kind read
  generalize T.atIndex i = value at eq ⊢
  generalize (T.original i).statement = decl at eq
  cases h : LocalReplies.column decl with
  | none =>
    simp [LocalReplies.adapt,h] at eq
    cases eq
    exact old
  | some c =>
    cases a : LocalReplies.domains e c with
    | none => simp [LocalReplies.adapt,h,a] at eq
    | some xs =>
      by_cases good : c.source < p.size
      · simp [LocalReplies.adapt,h,a,good] at eq
        cases eq
        exact old
      · simp [LocalReplies.adapt,h,a,good] at eq

/-- Inversion uses the actual range of the declaration reader.
Hypotheses have judgment heads and cannot discharge structural tests. -/
theorem structural_iff (T : Theory) {q : Query T} (test : structural q.goal) :
    Derives T q ↔ separated q ∧ Valid T.entry q.requirements := by
  have ordinary : observe q = .ordinary := by
    obtain ⟨_,_,_,goal⟩ := q
    cases goal <;> first | rfl | contradiction
  rw [unfold_at,Advance,ordinary]
  refine ⟨fun h => ?_,fun h => Direct.structural _ h.1 h.2⟩
  cases h with
  | source inst =>
    obtain ⟨i,_,_,_,σ,rfl,_⟩ := inst
    change structural ((T.atIndex i).conclusion.atSub σ) = true at test
    rw [structural_subst,T.not_structural] at test
    contradiction
  | structural _ h valid => exact ⟨h,valid⟩
  | _ => contradiction

theorem apart_substitution_iff (T : Theory) (Γ : Context m) (hs : List (Call T.judgments m))
    (σ : Assignment n m) (A x y : Term n) :
    let q : Query T := ⟨m,Γ,hs,(Goal.apart A x y).atSub σ⟩
    Derives T q ↔ subst σ x ≠ subst σ y ∧ Valid T.entry q.requirements := by
  dsimp only
  rw [structural_iff T rfl]
  exact and_congr (separated_iff ..) Iff.rfl

theorem absence_substitution_iff (T : Theory) (Γ : Context m) (hs : List (Call T.judgments m))
    (σ : Assignment n m) (name t : Endpoint n) :
    let q : Query T := ⟨m,Γ,hs,(Goal.absent name t).atSub σ⟩
    Derives T q ↔
      ((∃ i, subst σ name.value = .var i ∧ i ∉ (subst σ t.value).freeVariables) ∨
       (∃ label x, subst σ name.value = .const (.str .anonymous label) ∧
        nominalName? label = some x ∧ x ∉ words (subst σ t.value))) ∧
        Valid T.entry q.requirements := by
  dsimp only
  rw [structural_iff T rfl]
  refine and_congr ?_ Iff.rfl
  cases h : subst σ name.value <;> simp [Goal.atSub,Endpoint.atSub,separated,h,absent_iff]
  case const name =>
    cases name with
    | anonymous | num => simp
    | str head label =>
      cases head <;> simp [Option.any_eq_true]

namespace RuleImage

open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TypeExpr)
open MovementTelescopes (Selection)
open JudgmentTelescopes (Header Rule)
open ContextualOperationDeclarations (Argument)

def point : TypeExpr := .base "Point"
def parameters : List Argument := [⟨"x",[],.name "Point"⟩,⟨"y",[],.name "Point"⟩]
def header : Header := ⟨"rel",parameters,[],.ordinary,some 2,false⟩
def test : Judgments.Premise := .proving .apart point point (.fvar "x") (.fvar "y")
def rule (guarded : Bool) : Rule :=
  ⟨if guarded then "OnlyDiff" else "Always",parameters,if guarded then [test] else [],
    ⟨"rel",[.fvar "x",.fvar "y"]⟩,none⟩

def symbol (name token : String) : GrammarRule :=
  { label := name, category := "Point", params := [], syntaxPattern := [.terminal token] }

def parts : List JudgmentTelescopes.Section :=
  [.objects (.types [.plain "Point"]),.objects (.terms [symbol "A" "a",symbol "B" "b"] []),
    .judgments [header]]

def owner (b : Bool) := if b then "ApartTgt" else "UncondSrc"

def site (b : Bool) : MovementTelescopes.Site :=
  ⟨⟨[],0,owner b,3,0,0⟩,.inference (rule b),2⟩

def selection (b : Bool) : Selection :=
  Selection.mk (.mk parts [site b]) [owner b] (by simp)

theorem assembled : (assemble parts []).toOption.isSome := by decide +kernel

def obj := (assemble parts []).toOption.get assembled
def telescope : Context 2 := .snoc (.snoc .nil (.const `Point)) (.const `Point)
def sig : Signature := [⟨header,2,telescope⟩]
def pair (x y : Term n) : Assignment 2 n := (vector 2 [x,y]).get (by simp [vector])
def rel (x y : Term n) : Call sig n := ⟨⟨0,by decide⟩,pair x y⟩

def readRule (b : Bool) : Scheme sig :=
  let x : Term 2 := Tm.var (1 : Fin 2)
  let y : Term 2 := Tm.var (0 : Fin 2)
  let ask : Goal sig 2 := .apart (.const `Point) x y
  Scheme.mk 2 telescope (if b then together [Guard.ask ask,together []] else together []) (.judgment (rel x y))

/-- The guarded row is lowered by the authored inference reader, with
no inferred operand types required. -/
theorem read (b : Bool) :
    lower obj sig (fun _ _ => none) (site b) = some (readRule b) := by
  cases b with
  | false => rfl
  | true =>
    have data : clause (site true).statement =
        some ⟨parameters,[.proving .apart [] (some (point,point)) (.fvar "x") (.fvar "y")],
          .judgment (rule true).conclusion⟩ := by
      simp [site,clause,rule,test,JudgmentFormation.premise]
    change openClause obj sig _ (site true) = _
    rw [openClause,data]
    rfl

abbrev theory (b : Bool) : Theory where
  source := selection b
  entry := obj
  judgments := sig
  sites := [readRule b]
  advice := fun _ _ => fun _ _ => none
  objects := by cases b <;> rfl
  headers := by
    change signature obj [header] = some sig
    rfl
  installed := by
    change [site b].mapM (fun r => lower obj sig (fun _ _ => none) r) = _
    rw [List.mapM_cons,read]
    rfl

theorem compiled (b : Bool) :
    Motion.compile (selection b) (fun _ _ => fun _ _ => none) = .ok (theory b) :=
  Advice.exactly (theory b)

theorem formed (b : Bool) : (theory b).Formed := by
  apply ((theory b).declared).mp
  have issued : (propose obj 4 (theory b).declarations).isSome := by
    cases b <;> decide +kernel
  obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp issued
  exact proposed _ _ _ proof

private theorem pair_eta (σ : Assignment 2 n) : pair (σ 1) (σ 0) = σ := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ => rfl
  | ⟨k+2,h⟩ => omega

private theorem result_at (b : Bool) (Γ : Context n) (hs : List (Call sig n))
    (σ : Assignment 2 n) :
    (applyAt (readRule b) Γ hs σ).result =
      ⟨n,Γ,hs,.judgment (rel (σ 1) (σ 0))⟩ := by
  have eq : (rel (.var 1) (.var 0) : Call sig 2).atSub σ = rel (σ 1) (σ 0) := by
    refine congrArg (Call.mk (ds := sig) (n := n) ⟨0,by decide⟩) ?_
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ => rfl
    | ⟨k+2,h⟩ => exact absurd (show k+2 < 2 from h) (by omega)
  exact congrArg (fun c => Sequent.mk _ Γ hs (.judgment c)) eq

private theorem inputs {Γ : Context n} {Δ : Context m} {hs : List (Call sig m)}
    {x y : Term n} {σ : Assignment 2 m}
    (hit : (⟨n,Γ,[],.judgment (rel x y)⟩ : Sequent sig) = ⟨m,Δ,hs,.judgment (rel (σ 1) (σ 0))⟩) :
    n = m ∧ HEq Γ Δ ∧ hs = [] ∧ HEq (pair x y) σ := by
  obtain ⟨rfl,same,given,asked⟩ := Sequent.mk.inj hit
  have call := Goal.judgment.inj (eq_of_heq asked)
  have places : pair x y = pair (σ 1) (σ 0) := eq_of_heq (Call.mk.inj call).2
  exact ⟨rfl,same,(eq_of_heq given).symm,heq_of_eq (places.trans (pair_eta σ))⟩

private theorem obligations (b : Bool) (Γ : Context n) (x y : Term n) :
    Tasks.Holds obj (Derives (theory b)) (applyAt (readRule b) Γ [] (pair x y)).obligations ↔
      Valid obj (applyAt (readRule b) Γ [] (pair x y)).obligations.checks ∧
        (b = true → x ≠ y) := by
  cases b with
  | false =>
    have none : (applyAt (readRule false) Γ [] (pair x y)).obligations.children = [] := rfl
    have ready : (applyAt (readRule false) Γ [] (pair x y)).obligations.waiting = [] := rfl
    simp [Tasks.Holds,none,ready]
  | true =>
    let q : Query (theory true) := ⟨n,Γ,[],.apart (.const `Point) x y⟩
    let ps := (applyAt (readRule true) Γ [] (pair x y)).obligations
    have included : q ∈ ps.children := List.mem_singleton_self _
    have seen : Valid obj ps.checks → Valid obj q.requirements := fun v t m =>
      v t (List.mem_append_right _ (secures (theory true) ⟨0,by decide⟩ (pair x y) Γ [] q included m))
    change Tasks.Holds obj (Derives (theory true)) ps ↔ _
    rw [Tasks.Holds,show ps.waiting = [] from rfl,show ps.children = [q] from rfl,
      List.forall_mem_singleton,structural_iff _ rfl]
    exact ⟨fun h => ⟨h.2.1,fun _ => (separated_iff ..).mp h.2.2.1⟩,
      fun h => ⟨rfl,h.1,(separated_iff ..).mpr (h.2 rfl),seen h.1⟩⟩

/-- No hypothesis can supply the requested relation in the empty
hypothesis list. Every assignment and every candidate proof is covered. -/
theorem answer_iff (b : Bool) (Γ : Context n) (x y : Term n) :
    Derives (theory b) ⟨n,Γ,[],.judgment (rel x y)⟩ ↔
      Valid obj (applyAt (readRule b) Γ [] (pair x y)).obligations.checks ∧
        (b = true → x ≠ y) := by
  rw [← obligations,unfold_at]
  change Direct (theory b) (Derives (theory b)) ⟨n,Γ,[],.judgment (rel x y)⟩ ↔ _
  constructor
  · intro yes
    cases yes with
    | source used =>
      obtain ⟨i,m,Δ,hs,σ,eq,ready⟩ := used
      have index : i = ⟨0,show 0 < 1 by decide⟩ :=
        Fin.ext (by have bound : i.val < 1 := i.isLt; change i.val = 0; omega)
      subst i
      obtain ⟨rfl,ctx,rfl,same⟩ := inputs (eq.trans (result_at b Δ hs σ))
      obtain rfl := eq_of_heq ctx
      obtain rfl := eq_of_heq same
      exact ready
    | assumption _ _ _ mem _ => contradiction
    | structural _ h _ => contradiction
  · intro ready
    refine .source ⟨⟨0,show 0 < 1 by decide⟩,n,Γ,[],pair x y,?_,ready⟩
    exact (result_at b Γ [] (pair x y)).symm

/-- The receiving theory checks both the declarations and the result
before accepting an actual movement receipt. -/
theorem accepted_iff (b : Bool) (Γ : Context n) (x y : Term n) :
    (∃ h log, accept (theory b) ⟨n,Γ,[],.judgment (rel x y)⟩ h log) ↔
      Valid obj (applyAt (readRule b) Γ [] (pair x y)).obligations.checks ∧
        (b = true → x ≠ y) := by
  rw [accept_iff,← answer_iff]
  refine ⟨fun h => h.2.2,fun h => ⟨formed b,?_,h⟩⟩
  exact direct_typed _ ((unfold_at _ _).mp h)

def A : Term 0 := .const `A
def B : Term 0 := .const `B

private theorem tested (b : Bool) (Γ : Context n) (x y : Term n)
    (issued : (propose obj 4 (applyAt (readRule b) Γ [] (pair x y)).obligations.checks).isSome)
    (yes : b = true → x ≠ y) :
    ∃ h log, accept (theory b) ⟨n,Γ,[],.judgment (rel x y)⟩ h log := by
  obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp issued
  exact (accepted_iff ..).mpr ⟨proposed _ _ _ proof,yes⟩

/-- Distinct parameters pass the guarded clause, as do distinct
closed points. Identifying them still satisfies every formation check
and the unconditional clause, but no proof of the guarded call exists. -/
theorem diagonal :
    (∃ h log, accept (theory true) (Sequent.mk 2 telescope [] (.judgment (rel (.var 1) (.var 0)))) h log) ∧
    (∃ h log, accept (theory true) ⟨0,.nil,[],.judgment (rel A B)⟩ h log) ∧
    (∃ h log, accept (theory false) ⟨0,.nil,[],.judgment (rel A A)⟩ h log) ∧
    Valid obj (applyAt (readRule true) .nil [] (pair A A)).obligations.checks ∧
    ¬ Derives (theory true) ⟨0,.nil,[],.judgment (rel A A)⟩ := by
  refine ⟨tested true telescope _ _ (by decide +kernel) (by decide +kernel),
    tested true .nil _ _ (by decide +kernel) (by decide +kernel),
    tested false .nil _ _ (by decide +kernel) (by decide +kernel),?_,?_⟩
  · have issued : (propose obj 4 (applyAt (readRule true) .nil [] (pair A A)).obligations.checks).isSome :=
      by decide +kernel
    obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp issued
    exact proposed _ _ _ proof
  · exact fun h => ((answer_iff ..).mp h).2 rfl rfl

end RuleImage

#print axioms Theory.not_structural
#print axioms structural_iff
#print axioms apart_substitution_iff
#print axioms absence_substitution_iff
#print axioms RuleImage.compiled
#print axioms RuleImage.formed
#print axioms RuleImage.answer_iff
#print axioms RuleImage.accepted_iff
#print axioms RuleImage.diagonal

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
