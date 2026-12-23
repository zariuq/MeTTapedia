module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericJudgments
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceAssignments

/-!
# Activation on the numerical telescope

Every successful activation produces the full list of scoped premises
of the corresponding dependent instance, in declaration order. The
converse includes the failure of every individual read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.TelescopeJudgment (weakenHyps)
open Family (assign)

def instantiate (g : Gate) (q : Goal) (vs : Values) (r : Schema) : Option (List Goal) :=
  if vs.map Prod.fst = r.1 ∧
     (vs.all fun t => t.2.2.isWellScopedAt (q.1 + t.2.1)) ∧
     invoke vs 0 r.2.1 = some q.2.2 ∧ r.2.2.2.all (permit g vs) then
    r.2.2.1.mapM (premise q vs)
  else none

private theorem mapM_success {α β : Type} (xs : List α) (fn : α → Option β) :
    (xs.mapM fn).isSome ↔ ∀ x ∈ xs, (fn x).isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons,List.forall_mem_cons,← ih]
    cases fn x <;> cases xs.mapM fn <;> simp

private theorem tabulate {α β : Type} (xs : List α) (fn : α → Option β)
    (ys : Fin xs.length → β) (ok : ∀ i, fn (xs.get i) = some (ys i)) :
    xs.mapM fn = some (List.ofFn ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head : fn x = some (ys ⟨0,by simp⟩) := ok 0
    rw [List.mapM_cons,head,ih (fun i => ys i.succ) (fun i => ok i.succ),List.ofFn_succ]
    rfl

variable (f : Family) (q : f.Question) (vs : Values) (i : Fin f.rules.length)

theorem read_slot (p : Leaf) :
    premise (goal f q) vs (slot f.headers p) =
      (readFacts f.object f.headers p.scope.length (assign vs) p.facts).bind fun hs =>
      (readCall f.object f.headers (names p.scope) (assign vs) p.call).map fun j =>
        ((show Nat from q.vars) + p.scope.length,hs.map (fact f) ++
          (q.hyps.map (fact f)).map (shift p.scope.length),fact f j) := by
  have length : (names p.scope).length = p.scope.length := by simp [names]
  have target := read_call f vs (names p.scope) p.call
  rw [length] at target
  simp only [premise,goal,slot,read_facts,target]
  cases readFacts f.object f.headers p.scope.length (assign vs) p.facts <;>
    cases readCall f.object f.headers (names p.scope) (assign vs) p.call <;> rfl

theorem slot_success (p : Leaf) :
    (premise (goal f q) vs (slot f.headers p)).isSome ↔
      (readCall f.object f.headers (names p.scope) (assign vs) p.call).isSome ∧
      (readFacts f.object f.headers p.scope.length (assign vs) p.facts).isSome := by
  rw [read_slot]
  cases readFacts f.object f.headers p.scope.length (assign vs) p.facts <;>
    cases readCall f.object f.headers (names p.scope) (assign vs) p.call <;> simp <;> rfl

theorem enabled :
    (instantiate f.gate (goal f q) vs (schema f.headers (f.rules.get i))).isSome ↔
      (f.activate q i vs).isSome := by
  have target : invoke vs 0 (call f.headers [] (f.rules.get i).conclusion) = some (fact f q.concl) ↔
      (show Option f.J from readCall f.object f.headers [] (assign vs) (f.rules.get i).conclusion) =
        some q.concl := by
    rw [show 0 = ([] : List String).length from rfl, read_call f]
    generalize (readCall f.object f.headers [] (assign vs) (f.rules.get i).conclusion) = out
    change Option.map (fact f) out = some _ ↔ (show Option f.J from out) = some _
    cases out with
    | none => exact iff_of_false (by intro e; cases e) (by intro e; cases e)
    | some x =>
      exact Option.some_inj.trans (((fact_injective f).eq_iff (a := x) (b := q.concl)).trans
        Option.some_inj.symm)
  unfold instantiate
  split
  · rename_i ok
    simp only [schema,goal,target,List.all_eq_true,List.forall_mem_map,condition] at ok
    change (((slots (f.rules.get i)).map (slot f.headers)).mapM (premise (goal f q) vs)).isSome ↔ _
    rw [mapM_success,List.forall_mem_map]
    simp only [slot_success]
    constructor
    · intro pre
      let d : Instance f.object f.headers (f.rules.get i) q.concl :=
        ⟨assign vs,ok.2.2.1,fun p hp => (pre p hp).1,fun p hp => (pre p hp).2,
         fun c hc => f.permits (ok.2.2.2 c hc)⟩
      exact Option.isSome_iff_exists.mpr ⟨d,(f.activate_iff vs d).mpr ⟨ok.1,ok.2.1,rfl,ok.2.2.2⟩⟩
    · intro h
      obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp h
      rw [← f.activation h]
      exact fun p hp => ⟨d.premises p hp,d.facts p hp⟩
  · rename_i fail
    simp only [schema,goal,target,List.all_eq_true,List.forall_mem_map,condition] at fail
    constructor
    · simp
    · intro h
      obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨namesEq,scopes,same,guards⟩ := (f.activate_iff vs d).mp h
      have targetEq := d.concl
      rw [same] at guards targetEq
      exact (fail ⟨namesEq,scopes,targetEq,guards⟩).elim

theorem at_slot (inst : Instance f.object f.headers (f.rules.get i) q.concl)
    (same : inst.assign = assign vs) (j : Fin (slots (f.rules.get i)).length) :
    premise (goal f q) vs (slot f.headers ((slots (f.rules.get i)).get j)) =
      some (goal f (f.system.hypothesis (judgment := q) (.inr ⟨i,inst⟩) j)) := by
  let p := (slots (f.rules.get i)).get j
  have hp := List.get_mem (slots (f.rules.get i)) j
  let bs := (p.scope.map Prod.snd).reverse
  have bl : bs.length = p.scope.length := by simp [bs]
  let hh := (readFacts f.object f.headers p.scope.length inst.assign p.facts).get (inst.facts p hp)
  let jj := (readCall f.object f.headers (names p.scope) inst.assign p.call).get (inst.premises p hp)
  have he : readFacts f.object f.headers p.scope.length inst.assign p.facts = some hh :=
    (Option.some_get _).symm
  have je : readCall f.object f.headers (names p.scope) inst.assign p.call = some jj :=
    (Option.some_get _).symm
  change premise _ _ (slot _ p) = some ((show Nat from contexts.extAll q.vars bs),
    ((show List f.J from hh) ++ (show List f.J from weakenHyps (Γ := q.vars)
      (Jd := judgments f.object f.headers) weakening.wk bs q.hyps)).map (fact f),fact f jj)
  rw [read_slot,← same,he,je,List.map_append]
  erw [weakened f q.vars bs q.hyps,depth q.vars bs]
  rw [bl]
  rfl

theorem instantiate_eq :
    instantiate f.gate (goal f q) vs (schema f.headers (f.rules.get i)) =
      (f.activate q i vs).map (fun d => (f.expand q i d).map (goal f)) := by
  have eq := enabled f q vs i
  cases h : f.activate q i vs with
  | none =>
    rw [h] at eq
    exact Option.not_isSome_iff_eq_none.mp (fun yes => by cases eq.mp yes)
  | some d =>
    have yes := eq.mpr (by rw [h]; rfl)
    unfold instantiate at yes ⊢
    split at yes
    · rename_i ok
      rw [ite_eq_left ok,Option.map_some,Family.expand,List.map_ofFn]
      change ((slots (f.rules.get i)).map (slot f.headers)).mapM _ = _
      rw [List.mapM_map]
      exact tabulate _ _ _ (at_slot f q vs i d (f.activation h))
    · contradiction

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
