module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathImages

/-!
# Executing observations that allow a step to expand into a path

A route through a growing family can replace one action by several
actions or a conversion. A question read at this scale asks whether its
two points can be connected. A request for a proper step still uses the
original rule system.

The search at a receiver guesses finite lists of typed path questions.
It tests the joins and submits the actual component questions to the
ordinary program. Local assumptions, dependent result sorts and the
identities of the two ends are part of each join. Thus even a path whose
intermediate sorts change need not be squeezed into a single path rule.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open DependentJudgments
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open _root_.CategoryTheory

namespace Program

variable (P : Program)

/-- A list of composable path requests, checked at the actual endpoints. -/
def linked (finish : Motion.Point P.root.judgments) :
    Motion.Point P.root.judgments → List P.Claim → Bool
  | start, [] => decide (start = finish)
  | start, q :: rest =>
    match Motion.observe q.val with
    | .path x y => decide (start = x) && linked finish y rest
    | _ => false

theorem linked_append {x y z : Motion.Point P.root.judgments} {xs ys : List P.Claim}
    (l : P.linked y x xs) (r : P.linked z y ys) : P.linked z x (xs ++ ys) := by
  induction xs generalizing x with
  | nil =>
    simp [linked] at l
    simpa [l] using r
  | cons q qs ih =>
    cases seen : Motion.observe q.val <;> simp [linked, seen] at l ⊢
    exact ⟨l.1, ih l.2⟩

theorem linked_sound {x y : P.State} {qs : List P.Claim}
    (ok : P.linked y.val x.val qs) (done : ∀ q ∈ qs, P.closed q) : P.Reaches x y := by
  induction qs generalizing x with
  | nil =>
    have : x = y := Subtype.ext (of_decide_eq_true ok)
    subst y
    exact .refl
  | cons q qs ih =>
    cases seen : Motion.observe q.val <;> simp [linked, seen] at ok
    rename_i a b
    have formed := (Motion.path_points seen).mp q.property
    let mid : P.State := ⟨b,formed.2⟩
    have first : P.Reaches x mid :=
      .of_path (q := q) (by rw [seen,ok.1]) (done q List.mem_cons_self)
    exact first.trans (ih (x := mid) ok.2 fun t h => done t (List.mem_cons_of_mem _ h))

theorem reaches_iff (x y : P.State) :
    P.Reaches x y ↔ ∃ qs, P.linked y.val x.val qs ∧ ∀ q ∈ qs, P.closed q := by
  refine ⟨?_, fun ⟨_,ok,done⟩ => P.linked_sound ok done⟩
  intro go
  induction go with
  | refl => exact ⟨[], by simp [linked]⟩
  | tail _ edge ih =>
    obtain ⟨qs,ok,done⟩ := ih
    obtain ⟨q,seen,proof⟩ := edge
    refine ⟨qs ++ [q],P.linked_append ok (by simp [linked,seen]),?_⟩
    intro t mem
    rcases List.mem_append.mp mem with inside | singleton
    · exact done t inside
    · obtain rfl := List.mem_singleton.mp singleton
      exact proof

/-- A direct call suffices for every provable sequent. At the path scale
one may instead schedule a list of compatible path calls. -/
def acceptsPlan (q : P.Claim) (qs : List P.Claim) : Bool :=
  decide (qs = [q]) || match Motion.observe q.val with
    | .step x y | .path x y => P.linked y x qs
    | _ => false

theorem reads_iff_plan (q : P.Claim) :
    Reads (.any P) q ↔ ∃ qs, P.acceptsPlan q qs ∧ ∀ t ∈ qs, P.closed t := by
  constructor
  · intro read
    cases read with
    | proved proof => exact ⟨[q],by simp [acceptsPlan,proof]⟩
    | @step x y seen go | @path x y seen go =>
      obtain ⟨qs,valid,done⟩ := (P.reaches_iff x y).mp go
      exact ⟨qs,by simp [acceptsPlan,seen,valid],done⟩
  · rintro ⟨qs,ok,done⟩
    unfold acceptsPlan at ok
    rcases Bool.or_eq_true_iff.mp ok with one | chain
    · obtain rfl := of_decide_eq_true one
      exact .proved (done q List.mem_cons_self)
    · cases seen : Motion.observe q.val with
      | step a b =>
        have formed := (Motion.step_points P.root seen).mp q.property
        exact .step (x := ⟨a,formed.1⟩) (y := ⟨b,formed.2⟩) seen
          (P.linked_sound (by simpa [seen] using chain) done)
      | path a b =>
        have formed := (Motion.path_points seen).mp q.property
        exact .path (x := ⟨a,formed.1⟩) (y := ⟨b,formed.2⟩) seen
          (P.linked_sound (by simpa [seen] using chain) done)
      | _ => simp [seen] at chain

def jobs (qs : List P.Claim) (i : Fin qs.length) : Code.Request P.system :=
  ([], qs.get i)

/-- The only searches inside this test are finite checks at the supplied
rank of the original program. -/
def tryPlan (q : P.Claim) (qs : List P.Claim) (rank : Nat) : Bool :=
  P.acceptsPlan q qs && P.code.tryAll (P.jobs qs) rank

theorem jobs_iff (qs : List P.Claim) :
    (∃ n, P.code.tryAll (P.jobs qs) n) ↔ ∀ q ∈ qs, P.closed q := by
  rw [Code.all_iff]
  simp only [jobs,List.get_eq_getElem]
  simp_rw [P.closed_iff]
  constructor
  · intro solved t mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    simpa [InferenceTheory.Holds] using solved i
  · intro done i
    simpa [InferenceTheory.Holds] using done (qs.get i) (List.get_mem ..)

/-- Search for a list of typed path requests joining two given
endpoints, with a proof of each request at this stage. -/
def joins (x y : P.State) (rank : Nat) : Bool :=
  ((P.code.claims.lists.product (Enumeration.encodable Nat)).atRank rank).any fun plan =>
    P.linked y.val x.val plan.1 && P.code.tryAll (P.jobs plan.1) plan.2

theorem joins_iff (x y : P.State) : (∃ n, P.joins x y n) ↔ P.Reaches x y := by
  unfold joins
  rw [Enumeration.search_iff,P.reaches_iff]
  simp only [Prod.exists,Bool.and_eq_true,exists_and_left,P.jobs_iff]

theorem tryPlan_iff (q : P.Claim) :
    (∃ qs k, P.tryPlan q qs k) ↔ Reads (.any P) q := by
  rw [P.reads_iff_plan]
  simp only [tryPlan,Bool.and_eq_true,exists_and_left,P.jobs_iff]

def pathRead (q : P.Claim) (input : List P.Claim × Nat) : Option (List P.Claim) :=
  if P.tryPlan q input.1 input.2 then some [] else none

theorem pathRead_iff (q : P.Claim) (ps : List P.Claim) :
    ps = [] ∧ Reads (.any P) q ↔ ∃ input, P.pathRead q input = some ps := by
  rw [← P.tryPlan_iff]
  constructor
  · rintro ⟨rfl,qs,n,yes⟩
    exact ⟨(qs,n),by simp [pathRead,yes]⟩
  · rintro ⟨⟨qs,n⟩,ok⟩
    unfold pathRead at ok
    split at ok
    · exact ⟨(Option.some.inj ok).symm,qs,n,by assumption⟩
    · contradiction

/-- Effective presentation of the true statements of a stage. The
semantic closure is never consulted while reading a label. -/
def pathCode : Code P.statements where
  Label := List P.Claim × Nat
  claims := P.code.claims
  labels := P.code.claims.lists.product (Enumeration.encodable Nat)
  read := P.pathRead
  presents := P.pathRead_iff

/-- Execute all component requests on a single queue, in the order
chosen by the caller. A repeated occurrence can schedule another call. -/
def executePlans {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) {m : Nat} (qs : Fin m → P.Claim) :=
  ∃ plans : Fin m → List P.Claim, (∀ i, P.acceptsPlan (qs i) (plans i)) ∧
    ordered X a prior P.system (List.ofFn plans).flatten

theorem executePlans_iff {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) {m : Nat} (qs : Fin m → P.Claim) :
    P.executePlans X a prior qs ↔ ∀ i, Reads (.any P) (qs i) := by
  simp only [executePlans, ordered_iff, reads_iff_plan, closed_iff]
  constructor
  · rintro ⟨plans,checked,run⟩ i
    exact ⟨plans i,checked i,fun x mem =>
      run x (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,mem⟩)⟩
  · intro each
    choose plans checked run using each
    refine ⟨plans,checked,fun x mem => ?_⟩
    obtain ⟨part,hp,inside⟩ := List.mem_flatten.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact run i x inside

end Program

namespace PathStages

open InferenceTheory (ambient inject)

variable {J : Type} [SmallCategory J] [DecidableEq J] {m : Nat}
  (d : PathStages J) (P : PresentedRoutes.Presentation J)
  (sites : List J) (nonempty : sites ≠ []) (links : List Nat)
  (src : Fin m → sites.toFinset)
  (q : ∀ i, (d.stage (src i).val).Claim)

local instance statementEq (A : Program) : DecidableEq A.statements.Judgment :=
  inferInstanceAs (DecidableEq A.Claim)

local instance claimEq (j : J) : DecidableEq (d.statements.obj j).Judgment :=
  statementEq (d.stage j)

/-- Dovetail route enumeration with local proof search. A local
hypothesis is part of the contextual sequent on which the diagram acts. -/
def search (rank : Nat) : Bool :=
  Diagrams.search P d.statements (fun j => (d.stage j).pathCode)
    sites nonempty links src q (fun _ : Fin m => []) id rank

theorem from_empty (S : InferenceTheory.{0}) (x : S.Judgment) :
    S.Derives (· ∈ ([] : List S.Judgment)) x ↔ S.Holds x := by
  have e : (fun y : S.Judgment => y ∈ ([] : List S.Judgment)) = fun _ => False := by
    funext y
    exact propext ⟨List.not_mem_nil,False.elim⟩
  rw [e]

theorem search_iff (free : P.Free) (supported : P.Supported) (respects : P.Respects d.statements)
    (inside : P.Inside sites.toFinset links) :
    let D := (P.diagram free supported d.statements respects).F
    (∃ n, d.search P sites nonempty links src q n) ↔
      ∀ i, (ambient D).Holds (inject D (P.project.obj (src i).val) (q i)) := by
  have result := Diagrams.compile_iff P d.statements (fun j => (d.stage j).pathCode)
    sites nonempty links src q (fun _ : Fin m => []) id free supported respects inside
  exact result.trans (forall_congr' fun _ => from_empty _ _)

/-- At each receiver the tests in a route search can be replaced by
actual steps of the original Transform queue. -/
theorem at_receiver {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    (k : J) (legs : ∀ i ∈ sites.toFinset, i ⟶ k) :
    (∃ n, (d.stage k).pathCode.tryAll
      (Diagrams.receive d.statements sites src q (fun _ : Fin m => []) id k legs) n) ↔
      (d.stage k).executePlans X a prior
        (fun i => d.act (legs _ (src i).property) (q i)) := by
  let probes : Fin m → (d.stage k).Claim := fun i => d.act (legs _ (src i).property) (q i)
  refine ((d.stage k).pathCode.all_iff (fun i => ([],probes i))).trans ?_
  refine Iff.trans ?_ ((d.stage k).executePlans_iff X a prior probes).symm
  exact forall_congr' fun i =>
    (from_empty (d.stage k).statements (probes i)).trans ((d.stage k).statements_iff (probes i))

include nonempty in
/-- A common receiver, including its checked source, is sufficient
even for paths that expand at different places in different questions. -/
theorem execution_iff {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    (free : P.Free) (supported : P.Supported) (respects : P.Respects d.statements)
    (inside : P.Inside sites.toFinset links)
    (input : J → Submission) (installed : ∀ i, (input i).program = d.stage i) :
    let D := (P.diagram free supported d.statements respects).F
    (∀ i, (ambient D).Holds (inject D (P.project.obj (src i).val) (q i))) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
        (∃ n, Installation.check (input k).source (input k).parse n = some (input k).stage ∧
              (input k).stage.program = d.stage k) ∧
        (d.stage k).executePlans X a prior
          (fun i => d.act (legs _ (src i).property) (q i)) := by
  refine (d.search_iff P sites nonempty links src q free supported respects inside).symm.trans ?_
  unfold search Diagrams.search
  rw [P.search_iff, and_iff_right inside]
  refine exists_congr fun k => exists_congr fun word => exists_congr fun legs => ?_
  have valid : ∃ n, Installation.check (input k).source (input k).parse n = some (input k).stage ∧
      (input k).stage.program = d.stage k := by
    obtain ⟨n,ok⟩ := (input k).revisit
    exact ⟨n,ok,installed k⟩
  rw [and_iff_right valid]
  exact and_congr_right fun _ => d.at_receiver sites src q X a prior k legs

end PathStages

#print axioms Program.joins_iff
#print axioms Program.pathRead_iff
#print axioms PathStages.execution_iff

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
