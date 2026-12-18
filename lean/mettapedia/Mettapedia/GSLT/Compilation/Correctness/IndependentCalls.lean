module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
public import Mettapedia.GSLT.Compilation.Correctness.ReturnReplayCompleteness

/-!
# Disjoint families of call presentations

A question, test or rule of an independent component has that
component as its index. The evaluator is unchanged. Each continuation
can ask only questions of its own component. This construction keeps
the order of tests and the identities of all cited rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.Components

universe u

variable {I V : Type u} {Q T R K : I → Type u}

def indexedBody (i : I) : Body (Q i) V (T i) → Body (Sigma Q) V (Sigma T)
  | .refuse => .refuse
  | .yield v => .yield v
  | .check t b => .check ⟨i,t⟩ (indexedBody i b)
  | .invoke q next => .invoke ⟨i,q⟩ (fun v => indexedBody i (next v))
  | .fresh branch rest => .fresh (fun n => indexedBody i (branch n)) (indexedBody i rest)

variable (P : ∀ i, Program (Q i) V (T i) (R i))

inductive Entry : Sigma Q → Sigma R → Body (Sigma Q) V (Sigma T) → Prop
  | original {i : I} {q : Q i} {r : R i} {b : Body (Q i) V (T i)} (h : (P i).entry q r b) :
      Entry ⟨i,q⟩ ⟨i,r⟩ (indexedBody i b)

/-- A family with a common policy for opening names. -/
def assemble (opens : Bool) : Program (Sigma Q) V (Sigma T) (Sigma R) where
  entry := Entry P
  holds t := (P t.1).holds t.2
  opensNames := opens

theorem separate {i j : I} (different : i ≠ j) (q : Q i) (r : R j)
    (b : Body (Sigma Q) V (Sigma T)) : ¬ Entry P ⟨i,q⟩ ⟨j,r⟩ b := by
  intro chosen
  cases chosen
  exact different rfl

theorem scoped_body {opens : Bool} (i : I) (same : (P i).opensNames = opens)
    (b : Body (Q i) V (T i)) :
    (assemble P opens).scopedBody (indexedBody i b) = indexedBody i ((P i).scopedBody b) := by
  cases opens
  · simp only [Program.scopedBody,assemble,same,Bool.false_eq_true,ite_false]
    induction b with
    | refuse | yield | fresh => rfl
    | check _ _ ih => simp only [indexedBody,withoutFresh,ih]
    | invoke _ _ ih => simp only [indexedBody,withoutFresh,ih]
  · simp [Program.scopedBody,assemble,same]

theorem body_iff (i : I) (tests : Sigma T → Prop) (answers : Answers (Sigma Q) V)
    (b : Body (Q i) V (T i)) (v : V) :
    (indexedBody i b).holdsIn tests answers v ↔
      b.holdsIn (fun x => tests ⟨i,x⟩) (fun q => answers ⟨i,q⟩) v := by
  induction b generalizing v with
  | refuse | yield => rfl
  | check _ _ ih => simp only [indexedBody,Body.holdsIn,ih]
  | invoke _ _ ih => simp only [indexedBody,Body.holdsIn,ih]
  | fresh _ _ branches rest => simp only [indexedBody,Body.holdsIn,branches,rest]

variable {opens : Bool} (same : ∀ i, (P i).opensNames = opens)

include same in
theorem consequence (answers : Answers (Sigma Q) V) (i : I) (q : Q i) (v : V) :
    (assemble P opens).consequence answers ⟨i,q⟩ v ↔
      (P i).consequence (fun x => answers ⟨i,x⟩) q v := by
  constructor
  · rintro ⟨_,_,chosen,held⟩
    cases chosen with
    | original found =>
      rw [scoped_body P _ (same i),body_iff] at held
      exact ⟨_,_,found,held⟩
  · rintro ⟨_,_,found,held⟩
    refine ⟨_,_,.original found,?_⟩
    rw [scoped_body P _ (same i),body_iff]
    exact held

include same in
theorem answer (i : I) (q : Q i) (v : V) :
    (assemble P opens).leastModel ⟨i,q⟩ v ↔ (P i).leastModel q v := by
  constructor
  · refine (assemble P opens).leastModel_le (answers := fun p => (P p.1).leastModel p.2)
      ?_ ⟨i,q⟩ v
    rintro ⟨j,p⟩ x h
    exact (P j).consequence_leastModel.le _ _ ((consequence P same _ j p x).mp h)
  · refine (P i).leastModel_le (answers := fun p => (assemble P opens).leastModel ⟨i,p⟩) ?_ q v
    intro p x h
    exact (assemble P opens).consequence_leastModel.le _ _ ((consequence P same _ i p x).mpr h)

def focus (i : I) : Control (Q i) V (T i) → Control (Sigma Q) V (Sigma T)
  | .call q => .call ⟨i,q⟩
  | .run b => .run (indexedBody i b)
  | .returned v => .returned v

def event (i : I) : Event (Q i) V (T i) (R i) → Event (Sigma Q) V (Sigma T) (Sigma R)
  | .enter r => .enter ⟨i,r⟩
  | .checked t => .checked ⟨i,t⟩
  | .push q => .push ⟨i,q⟩
  | .yield v => .yield v
  | .pop v => .pop v
  | .fresh n es => .fresh n (es.map (event i))

include same in
theorem carry (i : I) {q v t} (used : Evaluation (P i) q v t) :
    Evaluation (assemble P opens) (focus i q) v (t.map (event i)) := by
  induction used with
  | enter h _ ih =>
    simp only [List.map_cons,event,focus]
    exact .enter (Entry.original h) ih
  | check h _ ih =>
    simp only [List.map_cons,event,focus,indexedBody]
    refine .check ?_ ih
    exact h
  | invoke _ _ left right =>
    simp only [List.map_cons,List.map_append,event,focus,indexedBody] at *
    exact .invoke left right
  | @fresh branch rest _ tr x avoid values logs allowed outside _ _ cases_ next =>
    simp only [List.map_cons,event,focus,indexedBody]
    exact .fresh (branch := fun n => indexedBody i (branch n))
      (rest := indexedBody i rest) (logs := fun n => (logs n).map (event i))
      (values := values) ((same i).symm.trans allowed) outside cases_ next
  | yield v =>
    simp only [List.map_cons,List.map_nil,event,focus,indexedBody]
    exact .yield v
  | returned v => exact .returned v

include same in
/-- Every accepting trace of an indexed question comes from its own
component. In particular two distinct occurrences cannot exchange
their children, even if they return the same value. -/
theorem recover {q v t} (used : Evaluation (assemble P opens) q v t) :
    ∀ i (c : Control (Q i) V (T i)), q = focus i c →
      ∃ log, Evaluation (P i) c v log ∧ log.map (event i) = t := by
  induction used with
  | @enter q r b value tail chosen _ ih =>
    rintro i c matchAt
    cases c <;> simp only [focus,Control.call.injEq,reduceCtorEq] at matchAt
    subst q
    cases chosen with
    | @original _ _ id body found =>
      obtain ⟨log,ok,rfl⟩ := ih i (.run body) rfl
      exact ⟨_,.enter found ok,by simp [event]⟩
  | @check g b value tail passed _ ih =>
    rintro i c matchAt
    cases c <;> simp only [focus,Control.run.injEq,reduceCtorEq] at matchAt
    rename_i body
    cases body <;> simp only [indexedBody,Body.check.injEq,reduceCtorEq] at matchAt
    rename_i guard rest
    obtain ⟨rfl,rfl⟩ := matchAt
    obtain ⟨log,ok,rfl⟩ := ih i (.run rest) rfl
    exact ⟨_,.check (show (P i).holds guard from passed) ok,by simp [event]⟩
  | @invoke q resume value result first rest _ _ before after =>
    rintro i c matchAt
    cases c <;> simp only [focus,Control.run.injEq,reduceCtorEq] at matchAt
    rename_i body
    cases body <;> simp only [indexedBody,Body.invoke.injEq,reduceCtorEq] at matchAt
    rename_i call next
    obtain ⟨rfl,rfl⟩ := matchAt
    obtain ⟨one,left,rfl⟩ := before i (.call call) rfl
    obtain ⟨two,right,rfl⟩ := after i (.run (next value)) rfl
    exact ⟨_,.invoke left right,by simp [event]⟩
  | @fresh branch rest value t x avoid values logs enabled outside _ _ cases_ more =>
    rintro i c matchAt
    cases c <;> simp only [focus,Control.run.injEq,reduceCtorEq] at matchAt
    rename_i body
    cases body <;> simp only [indexedBody,Body.fresh.injEq,reduceCtorEq] at matchAt
    rename_i fresh next
    obtain ⟨rfl,rfl⟩ := matchAt
    obtain ⟨tail,done,rfl⟩ := more i (.run next) rfl
    have choices : ∀ n, ∃ log, n ∉ avoid →
        Evaluation (P i) (.run (fresh n)) (values n) log ∧ log.map (event i) = logs n := by
      intro n
      by_cases good : n ∉ avoid
      · obtain ⟨tr,h⟩ := cases_ n good i (.run (fresh n)) rfl
        exact ⟨tr,fun _ => h⟩
      · exact ⟨[],fun h => (good h).elim⟩
    choose selected ok using choices
    exact ⟨_,.fresh (logs := selected) (values := values) ((same i).trans enabled) outside
      (fun n h => (ok n h).1) done,by simp [event,(ok x outside).2]⟩
  | yield v =>
    rintro i c matchAt
    cases c <;> simp only [focus,Control.run.injEq,reduceCtorEq] at matchAt
    rename_i body
    cases body <;> simp only [indexedBody,Body.yield.injEq,reduceCtorEq] at matchAt
    subst v
    exact ⟨_,.yield _,by simp [event]⟩
  | returned v =>
    rintro i c matchAt
    cases c <;> simp only [focus,Control.returned.injEq,reduceCtorEq] at matchAt
    subst v
    exact ⟨_,.returned _,rfl⟩

namespace Replay

open ReturnReplay (Move Reader Complete Results)

/-- Place a replay instruction in the selected component. In
particular, a repeated reference keeps its original book index and
is checked against the indexed question. -/
def instruction (i : I) : Move (Q i) V (K i) → Move (Sigma Q) V (Sigma K)
  | .enter k => .enter ⟨i,k⟩
  | .push q => .push ⟨i,q⟩
  | .yield v => .yield v
  | .pop v => .pop v
  | .test => .test
  | .cite n q v => .cite n ⟨i,q⟩ v

theorem instruction_injective (i : I) :
    Function.Injective (instruction (Q := Q) (K := K) (V := V) i) := by
  rintro a b h
  cases a <;> cases b <;> simp [instruction] at h <;> first | rfl | simp_all

variable [DecidableEq I] [∀ i, DecidableEq (Q i)]
  (readers : ∀ i, Reader (P i) (K i))

def clause : Sigma Q → Sigma K → Option (Sigma R × Body (Sigma Q) V (Sigma T))
  | ⟨i,q⟩,⟨j,t⟩ =>
    if h : i = j then
      ((readers i).clause q (h.symm ▸ t)).map fun (r,b) => (⟨i,r⟩,indexedBody i b)
    else none

def reader : Reader (assemble P false) (Sigma K) where
  clause := clause P readers
  entered := by
    rintro ⟨i,q⟩ ⟨j,t⟩ r b ok
    by_cases same : i = j
    · subst j
      simp only [clause,dite_true,Option.map_eq_some_iff] at ok
      obtain ⟨⟨id,body⟩,found,eq⟩ := ok
      cases eq
      exact Entry.original ((readers i).entered found)
    · simp [clause,same] at ok
  test t := (readers t.1).test t.2
  checked := by rintro ⟨i,t⟩ ok; exact (readers i).checked ok
  sameRequest q r := decide (q = r)
  transport := by
    intro q r v same proof
    exact (of_decide_eq_true same).symm ▸ proof

theorem complete (all : ∀ i, Complete (readers i)) : Complete (reader P readers) where
  localScopes := rfl
  names := by
    intro q r b h
    cases h with
    | @original i ask id body use =>
      obtain ⟨ticket,yes⟩ := (all i).names _ _ _ use
      exact ⟨⟨i,ticket⟩,by simp [reader,clause,yes]⟩
  tests := by rintro ⟨i,t⟩ holds; exact (all i).tests t holds
  reflexive := by intro q; simp [reader]

variable [DecidableEq V]

def check (q : Sigma Q) (v : V) (moves : List (Move (Sigma Q) V (Sigma K))) : Bool :=
  match ReturnReplay.replay (reader P readers) #[] (fun _ _ => 1) moves ⟨.call q,[]⟩ with
  | some (⟨.returned w,[]⟩,_) => decide (w = v)
  | _ => false

theorem check_iff (all : ∀ i, Complete (readers i)) (i : I) (q : Q i) (v : V) :
    (∃ moves, check P readers ⟨i,q⟩ v moves) ↔ (P i).leastModel q v := by
  have empty : Results.Valid (assemble P false) #[] := by intro i q v h; simp at h
  rw [← answer P (opens := false) (fun j => (all j).localScopes),
    Program.leastModel_iff_derivable]
  refine Iff.trans ?_ ((complete P readers all).answer empty (fun _ _ => 1) ⟨i,q⟩ v)
  apply exists_congr
  intro moves
  constructor
  · intro yes
    unfold check at yes
    split at yes
    · rename_i w total ok
      obtain rfl := of_decide_eq_true yes
      exact ⟨_,ok⟩
    · contradiction
  · rintro ⟨n,h⟩
    simp [check,h]

end Replay

#print axioms recover
#print axioms Replay.check_iff
#print axioms consequence
#print axioms answer
#print axioms carry

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.Components
