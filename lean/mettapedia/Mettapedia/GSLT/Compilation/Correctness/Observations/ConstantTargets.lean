module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.LocalSteps

/-!
# Excluding spurious steps after a collapse

A useful small negative criterion follows by inspecting the target
of every generating rule. If their outputs belong to a finite list
of constants, the semantics can reach another rigid constant only if
an equation, position or change of display permits it. The finite
test below accounts for all three mechanisms.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program.ConstantTargets

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open Motion (Endpoint AtPoint Query observe Goal Point Sequent)
open FormationSensitive (ContextFormation)
open FamilyReading.Receiving
open PathPremises (Shape)

open Motion.Display (Related)
open Relation (EqvGen)

variable {n : Nat} {P : Program} {T : Motion.Theory} {c : List DeclName}
  {x y z : Point T.judgments} {q : Query T}

/-- The values agree in one context. Their displayed sorts need not
have been supplied in the same spelling. -/
def Equal (T : Motion.Theory) (x y : Point T.judgments) :=
  ∃ (n : Nat) (Γ : Context n) (hs : List (Call T.judgments n)) (a b : Endpoint n),
    x = ⟨_,Γ,hs,a⟩ ∧ y = ⟨_,Γ,hs,b⟩ ∧ Related T a.value b.value

theorem Equal.refl (x : Point T.judgments) : Equal T x x :=
  ⟨_,_,_,_,_,rfl,rfl,.same _⟩

theorem Equal.symm (eq : Equal T x y) : Equal T y x := by
  obtain ⟨_,_,_,_,_,hx,hy,h⟩ := eq
  exact ⟨_,_,_,_,_,hy,hx,.symm h⟩

theorem Equal.trans (l : Equal T x y) (r : Equal T y z) : Equal T x z := by
  obtain ⟨_,_,_,_,_,hx,hy,h⟩ := l
  obtain ⟨_,_,_,_,_,hy',hz,h'⟩ := r
  cases hy.symm.trans hy'
  exact ⟨_,_,_,_,_,hx,hz,.trans h h'⟩

def Ends (T : Motion.Theory) (c : List DeclName) (y : Point T.judgments) :=
  ∃ d ∈ c, Related T y.endpoint.value (.const d)

theorem Equal.transfer (l : Equal T x y) (h : Ends T c x) : Ends T c y := by
  obtain ⟨_,_,_,_,_,rfl,rfl,r⟩ := l
  obtain ⟨d,mem,eq⟩ := h
  exact ⟨d,mem,.trans (.symm r) eq⟩

def allowed (c : List DeclName) {ds : DependentJudgments.Signature} : Goal ds n → Bool
  | .equation .. => false
  | .step _ q => c.any fun d => decide (q.value = .const d)
  | _ => true

def bounded (T : Motion.Theory) (c : List DeclName) :=
  (List.finRange T.source.sites.length).all fun i => allowed c (T.atIndex i).conclusion

def Respects (T : Motion.Theory) (c : List DeclName) (q : Query T) :=
  match observe q with
  | .equation x y => Equal T x y
  | .step _ y => Ends T c y
  | _ => True

theorem law (ok : Respects T c q) (seen : observe q = .equation x y) :
    Equal T x y := by rwa [Respects,seen] at ok

theorem result (ok : Respects T c q) (seen : observe q = .step x y) :
    Ends T c y := by rwa [Respects,seen] at ok

theorem laws (chain : EqvGen (PathConversion.equation observe (Respects T c)) x y) :
    Equal T x y := by
  induction chain with
  | rel l r e =>
    obtain ⟨q,seen,proof⟩ := e
    exact law proof seen
  | refl => exact .refl _
  | symm _ _ _ ab => exact ab.symm
  | trans _ _ _ _ _ ab bc => exact ab.trans bc

theorem root (test : bounded T c) (use : Motion.InstanceAt T (Respects T c) q) :
    Respects T c q := by
  obtain ⟨i,n,Γ,hs,σ,rfl,_⟩ := use
  have yes := List.all_eq_true.mp test i (List.mem_finRange _)
  simp only [Motion.applyAt,Respects]
  cases kind : (T.atIndex i).conclusion with
  | equation => rw [kind] at yes; contradiction
  | step a b =>
    rw [kind] at yes
    obtain ⟨d,mem,h⟩ := List.any_eq_true.mp yes
    have same : b.value = .const d := of_decide_eq_true h
    refine ⟨d,mem,?_⟩
    change Related T (subst σ b.value) (.const d)
    rw [same,subst]
    exact .same _
  | _ => trivial

theorem advance (test : bounded T c) (go : Motion.Advance T (Respects T c) q) :
    Respects T c q := by
  have direct (d : Motion.Direct T (Respects T c) q) : Respects T c q := by
    cases d with
    | source use => exact root test use
    | assumption => trivial
    | structural q apart _ =>
      rcases q with ⟨_,_,_,g⟩
      cases g <;> trivial
    | conversion _ _ _ _ _ _ eq => exact laws eq
  unfold Motion.Advance at go
  cases seen : observe q with
  | ordinary | equation => rw [seen] at go; exact direct go
  | step =>
    rw [seen] at go
    obtain ⟨_,_,_,⟨_,one,act⟩,last⟩ := go
    rw [Respects,seen]
    exact (laws last).transfer (result (root test act) (Motion.observed_step.mp one))
  | path => rw [Respects,seen]; trivial

private theorem shown {r : Query T} {k : Nat}
    (seen : Motion.Display.agrees T k q r) (first : Respects T c q) :
    Respects T c r := by
  obtain ⟨n,Γ,hs,g⟩ := q
  obtain ⟨h,ks,ps,rfl,_,fields,all⟩ := Motion.Display.agrees_sound T seen
  cases h <;> try trivial
  case step a b =>
    cases g <;> try contradiction
    cases fields
    simp only [List.forall_mem_cons] at all
    obtain ⟨d,mem,eq⟩ := first
    exact ⟨d,mem,Related.trans (.symm all.2.2.2.1) eq⟩
  case equation t u v =>
    cases g <;> try contradiction
    cases fields
    simp only [List.forall_mem_cons] at all
    obtain ⟨_,_,_,_,_,hx,hy,eq⟩ := first
    cases hx; cases hy
    exact ⟨_,_,_,_,_,rfl,rfl,.trans (.symm all.2.1) (.trans eq all.2.2.1)⟩

structure Bound (P : Program) (c : List DeclName) : Prop where
  limits : bounded P.root c
  simple : scalarFields P.root
  fields : Column.columns P.root = []
  quiet : isolated P

theorem closed (ok : Bound P c) {p : P.Claim} (proof : P.closed p) : Respects P.root c p.val := by
  refine proof (Respects P.root c) nofun (fun _ _ => advance ok.limits) ?_
  rintro x (⟨k,s,b,y,a⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩) granted ready
  · exact (no_child ok.quiet k (of_decide_eq_true (Bool.and_eq_true_iff.mp granted).1)).elim
  · obtain ⟨_,_,_,path,_⟩ := (P.conversion_iff .modulo ..).mp granted
    rw [Respects,path]; trivial
  · obtain ⟨s,here,_⟩ := (P.provider_iff .modulo ..).mp granted
    have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok.quiet).1
    simp [empty] at here
  · exact shown (display_iff.mp granted) (ready r List.mem_cons_self)
  · obtain ⟨_,_,seen⟩ := (P.congruence_iff ..).mp granted
    have inner := ready r List.mem_cons_self
    have h := Column.inside ok.simple x.property seen
    rcases x with ⟨x,typed⟩
    rcases r with ⟨r,well⟩
    cases h with
    | field _ _ _ _ _ d mem => rw [ok.fields] at mem; contradiction
    | binder =>
      obtain ⟨_,_,_,_,_,hx,hy,eq⟩ := inner
      cases hx; cases hy
      exact ⟨_,_,_,_,_,rfl,rfl,.lam eq⟩

theorem conversion (ok : Bound P c) {a b : P.State} (eq : P.sourceGraph.Equiv a b) :
    Equal P.root a.val b.val := by
  change EqvGen (PathConversion.equation P.view P.closed) a b at eq
  induction eq with
  | rel l r e =>
    obtain ⟨q,seen,proof⟩ := e
    exact law (closed ok proof) ((P.view_equation ..).mp seen)
  | refl => exact .refl _
  | symm _ _ _ ab => exact ab.symm
  | trans _ _ _ _ _ ab bc => exact ab.trans bc

theorem only (ok : Bound P c) {a b : P.State} (go : P.sourceGraph.Step a b) :
    Ends P.root c b.val := by
  obtain ⟨u,v,_,⟨q,seen,proof⟩,last⟩ := go
  exact (conversion ok last).transfer (result (closed ok proof) ((P.view_step ..).mp seen))

/-- Extract the constant targets actually named by the declarations.
The bound test checks that no other shape of conclusion was missed. -/
def targets (P : Program) :=
  (List.finRange P.root.source.sites.length).filterMap fun i =>
    match (P.root.atIndex i).conclusion with
    | .step _ ⟨_,.const d⟩ => some d
    | _ => none

/-- Each permitted output differs from the requested value even
after erasing collection members. This test never uses absence of
a search result. -/
def excludes (P : Program) (c : List DeclName) (y : P.State) :=
  let coarse := fun t : Term y.val.depth => Motion.Display.outline (fun d => .const d) t
  let a := coarse y.val.endpoint.value
  bounded P.root c && scalarFields P.root && (Column.columns P.root).isEmpty &&
    isolated P && Motion.Display.plainTerms P.root &&
    c.all fun d =>
      let b := coarse (.const d)
      DependentFormation.rigid a && DependentFormation.rigid b && decide (a ≠ b)

theorem excludes_step {u v : P.State} (test : excludes P c v) :
    ¬ P.sourceGraph.Step u v := by
  intro go
  simp only [excludes,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨limits,scalar⟩,fields⟩,quiet⟩,plain⟩,reject⟩ := test
  obtain ⟨d,mem,ends⟩ := only ⟨limits,scalar,fields,quiet⟩ go
  obtain ⟨⟨left,right⟩,different⟩ := reject d mem
  have same := Motion.Display.related_forgets (fun d => .const d) plain ends
  obtain ⟨_,l,r⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric same
  exact different ((DependentFormation.rigid_result rfl left l).trans
    (DependentFormation.rigid_result rfl right r).symm)

def disallowed (P : Program) (y : P.State) := excludes P (targets P) y

theorem no_step {u v : P.State} (test : disallowed P v) :
    ¬ P.sourceGraph.Step u v := excludes_step test

#print axioms only
#print axioms no_step

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program.ConstantTargets
