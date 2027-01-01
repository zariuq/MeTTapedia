module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionFormations

/-!
# An omitted variable at two rigid operand positions

A root rewrite may change result sort. One free variable of that
rewrite nevertheless has the same sort at its two occurrences.
Projecting two unary constructor fields can therefore refute all
possible contexts without enumerating the vocabulary of sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings.Operands

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open Unification (Open rigid close?)
open SortInference (Context Problem)

variable {H : Sorts} {V : Type}

/-- The field at a use of a constructor with no sort parameters. -/
def formal (d : Declarations H) (op : String) : Option (Ty H V) := do
  if op = Pattern.evalHead then none else
    let [s] := d.constructors.filter (fun c => c.body.label == op) | none
    if s.names.isEmpty then
      let σ := fun x : Parameter s.names => Ty.param (H := H) (Sum.inr (α := V) (0 + s.names.idxOf x.val))
      let [p] := (s.body.map (Ty.subst σ)).fields | none
      if p.binders.isEmpty then close? p.body else none
    else none

private theorem field {Γ : Context H V} {op : String} {a : Ty H V}
    (read : formal Γ.declarations op = some a)
    (p : Problem H V) (initial : p.next = 0) :
    op ≠ Pattern.evalHead ∧
    ∃ (c : Constructor (Open H V)) (q : Problem H V) (name : String),
      (SortInference.constructor Γ op true).run p = .ok (c,q) ∧
      c.fields = [⟨name,[],rigid a⟩] ∧ q.next = 0 ∧ q.constraints = p.constraints := by
  unfold formal at read
  split at read
  · contradiction
  · rename_i ordinary
    refine ⟨ordinary,?_⟩
    split at read <;> try contradiction
    rename_i s labels
    split at read
    · rename_i names
      dsimp only at read
      split at read <;> try contradiction
      rename_i arg shape
      split at read <;> try contradiction
      rename_i simple
      have valid := (Unification.close?_iff _ _).mp read
      have arity := List.isEmpty_iff.mp names
      have closed := List.isEmpty_iff.mp simple
      rw [SortInference.constructor,labels]
      refine ⟨_,_,arg.name,rfl,?_,?_,rfl⟩
      · change (s.body.map (Ty.subst fun x : Parameter s.names =>
          Ty.param (Sum.inr (α := V) (p.next + s.names.idxOf x.val)))).fields = _
        rw [initial,shape]
        cases arg
        simp_all only
      · change p.next + s.names.length = 0
        rw [initial,arity]
        rfl
    · contradiction

private theorem operand {Γ : Context H V} {op x : String} {a : Ty H V} {v : Open H V}
    (read : formal Γ.declarations op = some a) (lookup : SortInference.lookup Γ x = some v)
    (p : Problem H V) (initial : p.next = 0) :
    ∃ (y : Open H V) (q : Problem H V),
      (SortInference.term Γ (.apply op [.fvar x])).run p = .ok (y,q) ∧ q.next = 0 ∧
      q.constraints = (rigid a,v) :: p.constraints := by
  obtain ⟨ordinary,c,q,name,reading,shape,zero,kept⟩ := field read p initial
  change (∃ y q, (SortInference.descend SortInference.remainder Γ (.apply op [.fvar x])).run p =
    .ok (y,q) ∧ _)
  simp [SortInference.descend,ordinary,SortInference.descendList,lookup,
    StateT.run_bind,reading]
  simp only [bind,Except.bind,shape]
  unfold SortInference.visit SortInference.noteScope
  cases seen : Γ.localNames.contains x <;> refine ⟨_,_,rfl,zero,congrArg (List.cons _) kept⟩

variable {a b : Ty H V} {d : Declarations H} {f g x : String}
  {r : ParametricDecode.Rule (Ty H V)}

private theorem first_two
    (left : formal d f = some a) (right : formal d g = some b)
    (none : r.hypotheses = [])
    (input : r.goal = .rewriting (.apply f [.fvar x]) (.apply g [.fvar x]))
    (given : ∃ t, SortInference.lookup (SortInference.ruleContext d r) x = some t)
    (p : Problem H V) (start : p.next = 0) :
    ∃ (q : Problem H V) (t : Open H V),
      (SortInference.initial d r).run p = .ok ((),q) ∧
        q.constraints = (rigid b,t) :: (rigid a,t) :: p.constraints := by
  obtain ⟨v,seen⟩ := given
  obtain ⟨u,q,first,zero,lower⟩ := operand (Γ := SortInference.ruleContext d r) left seen p start
  let mid := {q with sourceScopes := q.objectScopes.reverse.drop p.objectScopes.length}
  obtain ⟨w,z,second,_,upper⟩ := operand (Γ := SortInference.ruleContext d r) right seen mid zero
  simp [SortInference.initial,SortInference.initialIn,SortInference.hypotheses,none,input,
    StateT.run_bind,first]
  dsimp only [bind,Except.bind]
  erw [second]
  refine ⟨_,rfl,v,?_⟩
  exact upper.trans (congrArg (List.cons _) lower)

/-- Both field constraints survive the root transition. The result
sorts of the two operators are unrestricted. -/
theorem equal_fields [DecidableEq V] (left : formal d f = some a) (right : formal d g = some b)
    (empty : r.hypotheses = []) (plain : r.instances = [])
    (input : r.goal = .rewriting (.apply f [.fvar x]) (.apply g [.fvar x]))
    (given : ∃ t, SortInference.lookup (SortInference.ruleContext d r) x = some t)
    {p : Problem H V} (problem : SortInference.constraints d r = .ok p)
    {ts} (valid : FamilyFormation.Solved p ts) : a = b := by
  obtain ⟨q,t,read,fields⟩ := first_two left right empty input given {tails := r.tails} rfl
  simp [SortInference.constraints,SortInference.collect,SortInference.collectWith,
    plain,read] at problem
  dsimp only [bind,Except.bind] at problem
  split at problem <;> try contradiction
  cases problem
  obtain ⟨_,_,σ,solved,_⟩ := valid
  apply SortEnumeration.rigid_injective
  have keep (e) (h : e ∈ q.constraints) :=
    solved e (List.mem_append_right _ (List.mem_append_right _ h))
  have one := keep (rigid a,t) (by rw [fields]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have two := keep (rigid b,t) (by rw [fields]; exact List.mem_cons_self)
  simpa only [Unification.apply_rigid] using one.trans two.symm

open ParametricDecode (heads)
open TypedOccurrenceReader (Reading written specialize)
open FormationChoices (constraints schema)
open TypedSourceContexts (missing)
open ResolvedCollections (structural solutions)

variable {l : LanguageDef.Source} (R : Reading l)

/-- Read the two fields after structural collection resolution.
The type supplied later for the omitted name is arbitrary. -/
def clash (names : List String) (prepared : DeclaredApplications.Prepared) : Bool :=
  let r := prepared.rule
  match r.left,r.right with
  | .apply first [.fvar u],.apply last [.fvar v] =>
    match formal (V := Parameter []) R.source.signature first,
          formal (V := Parameter []) R.source.signature last with
    | some s,some t => r.typeContext.isEmpty && r.premises.isEmpty &&
        names == [u] && u == v && s != t
    | _,_ => false
  | _,_ => false

def impossible (r : RewriteRule) : Bool :=
  match written r with
  | .error _ => true
  | .ok p =>
    match CollectionViews.apply (l := l) p.val (structural l p.val []).collections with
    | .error _ => true
    | .ok selected => clash R (missing (schema r)) selected

private theorem clash_refutes {prepared : DeclaredApplications.Prepared} {δ : TypedSourceContexts.Context}
    (bad : clash R (δ.map Prod.fst) prepared)
    {s} (issued : ParametricImports.preparedRule (heads R.source.families)
      {prepared with rule := {prepared.rule with typeContext := prepared.rule.typeContext ++ δ}} = .ok s)
    {p} (collected : SortInference.constraints R.source.signature s = .ok p)
    {ts} (valid : FamilyFormation.Solved p ts) : False := by
  unfold clash at bad
  dsimp only at bad
  split at bad <;> try contradiction
  rename_i first u last v left right
  split at bad <;> try contradiction
  rename_i a b f g
  simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq,bne_iff_ne] at bad
  obtain ⟨⟨⟨⟨zero,empty⟩,names⟩,rfl⟩,different⟩ := bad
  have use : ∃ t, δ = [(u,t)] := by
    obtain ⟨⟨x,t⟩,xs,rfl,rfl,tail⟩ := List.map_eq_cons_iff.mp names
    cases List.map_eq_nil_iff.mp tail
    exact ⟨t,rfl⟩
  obtain ⟨t,rfl⟩ := use
  simp [ParametricImports.preparedRule,zero,empty,left,right] at issued
  obtain ⟨arg,_,rfl⟩ := issued
  refine different (equal_fields (x := u) f g ?_ ?_ ?_ ?_ collected valid)
  · rfl
  · rfl
  · rfl
  · exact ⟨rigid arg,by simp [SortInference.ruleContext,SortInference.lookup]⟩

theorem impossible_exact {r : RewriteRule} (bad : impossible R r)
    (δ : TypedSourceContexts.Context) (n : Nat) : solutions R r δ n = [] := by
  unfold impossible at bad
  unfold solutions
  cases h : written r with
  | error => rfl
  | ok raw =>
    simp only [h] at bad
    dsimp only
    cases checked : constraints R r raw.val (structural l raw.val δ) with
    | error => rfl
    | ok q =>
      refine List.eq_nil_iff_forall_not_mem.mpr fun ts member => ?_
      have valid := SortEnumeration.solves _ member
      unfold constraints at checked
      cases spec : specialize l r (structural l raw.val δ) raw.val with
      | error => simp [spec,bind,Except.bind] at checked
      | ok ready =>
        simp only [spec,bind,Except.bind] at checked
        have order := ((TypedSourceContexts.accepts_iff ..).mp (FormationChoices.specialized spec).1).1.2
        cases prep : ParametricImports.preparedRule (heads R.source.families) ready with
        | error => rw [prep] at checked; contradiction
        | ok s =>
          rw [prep] at checked
          unfold specialize at spec
          dsimp only at spec
          split at spec
          · cases selected : CollectionViews.apply (l := l) raw.val
                (structural l raw.val δ).collections with
            | error => simp [selected,bind,Except.bind] at spec
            | ok row =>
              simp only [selected,bind,Except.bind] at spec
              cases spec
              rw [← order] at bad
              change (match CollectionViews.apply (l := l) raw.val (structural l raw.val δ).collections with
                | .error _ => true
                | .ok t => clash R (δ.map Prod.fst) t) = true at bad
              rw [selected] at bad
              exact clash_refutes R (prepared := row) (δ := δ) bad prep checked valid
          · contradiction

#print axioms equal_fields
#print axioms impossible_exact

end Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings.Operands
