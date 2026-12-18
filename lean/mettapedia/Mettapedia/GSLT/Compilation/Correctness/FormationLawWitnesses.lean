module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawIndices

/-!
# Refusing all derivations of an unsupported closed-context request
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

namespace Patterns.Exclusion

open Judgments.Meaning (Assign Judgment readCall readArgs declIndex places)
open InferenceSearch (Goal)

def absent (rs : List Inference) (c : Call) : Bool :=
  match c.args with
  | x :: y :: is =>
    unsupported rs ⟨c.head,x :: x :: is⟩ || unsupported rs ⟨c.head,y :: y :: is⟩
  | _ => false

/-- A proof by exclusion must account for every rule, including the
original inferences of an imported or joined theory. -/
def rejects (p : Program) (c : Call) : Bool :=
  p.inferences.all fun s => !possible c s.conclusion || denied p.inferences s ||
    p.conversions.any fun r => r.inference == s &&
      (disjoint p.inferences r || absent p.inferences c)

variable {g : Guards} {ds : List Declaration} {rs : List Inference}
  {a : Assign Pattern} {n : Nat} {s : Judgment (model g) ds}

theorem root (ok : Answer (model g) ds rs ⟨n,[],s⟩) :
    ∃ i u, Fired (model g) ds rs ⟨n,[],s⟩ i u := by
  obtain ⟨proof⟩ := (TelescopeCalls.Authored.answered ..).mp ok
  refine Mettapedia.TypeTheory.JudgmentDerivation.Derivation.rec
    (S := InferenceSearch.source (model g) ds rs)
    (motive := fun q _ => q.hyps = [] → ∃ i u, Fired (model g) ds rs q i u)
    ?_ proof rfl
  intro q step kids _ empty
  rcases step with pos | ⟨i,u⟩
  · have h : Mettapedia.TypeTheory.TelescopeJudgment.Var ([] : List (Judgment (model g) ds))
        q.concl := empty ▸ pos
    exact nomatch h
  · exact ⟨i,u,(fired_iff ..).mpr fun k => (TelescopeCalls.Authored.answered ..).mpr
      ⟨kids k⟩⟩

private theorem mirrors {x y : Pattern} {is : List Pattern} {label : String}
    (seen : readCall (model g) ds [] a ⟨label,x :: y :: is⟩ = some s) :
    ∃ (l r : Pattern) (js : List Pattern), s.2 = l :: r :: js ∧
      readCall (model g) ds [] a ⟨label,x :: x :: is⟩ = some (s.1,l :: l :: js) ∧
      readCall (model g) ds [] a ⟨label,y :: y :: is⟩ = some (s.1,r :: r :: js) := by
  dsimp only [readCall] at seen ⊢
  obtain ⟨i,found,later⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨vs,fields,rfl⟩ := Option.map_eq_some_iff.mp later
  simp only [found,Option.bind_some]
  generalize places ds[i] = ts at fields ⊢
  cases ts with
  | nil => contradiction
  | cons A ts =>
    cases ts with
    | nil =>
      erw [readArgs] at fields
      obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp fields
      obtain ⟨_,bad,_⟩ := Option.map_eq_some_iff.mp later
      contradiction
    | cons B ts =>
      erw [readArgs,readArgs] at fields
      obtain ⟨l,first,more⟩ := Option.bind_eq_some_iff.mp fields
      obtain ⟨_,rest,rfl⟩ := Option.map_eq_some_iff.mp more
      obtain ⟨r,last,remaining⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨js,indices,rfl⟩ := Option.map_eq_some_iff.mp remaining
      refine ⟨l,r,js,rfl,?_,?_⟩
      · erw [readArgs,readArgs,first,indices]
        rfl
      · erw [readArgs,readArgs,last,indices]
        rfl

variable {p : Program} {c : Call} {v : Judgment (model g) p.declarations}

theorem refused (blocked : rejects p c) (seen : readCall (model g) p.declarations [] a c = some v) :
    ¬ Answer (model g) p.declarations p.inferences ⟨n,[],v⟩ := by
  intro yes
  obtain ⟨i,u,ran⟩ := root yes
  have found := List.all_eq_true.mp blocked _ (List.get_mem p.inferences i)
  rcases Bool.or_eq_true_iff.mp found with before | marked
  · rcases Bool.or_eq_true_iff.mp before with mismatch | missing
    · have eq := calls seen u.concl
      rw [eq] at mismatch
      contradiction
    · exact no_guard (p := p) (i := i) missing ⟨u,ran⟩
  obtain ⟨r,included,hit⟩ := List.any_eq_true.mp marked
  obtain ⟨same,why⟩ := Bool.and_eq_true_iff.mp hit
  have origin := (beq_iff_eq.mp same).symm
  rcases Bool.or_eq_true_iff.mp why with separate | missing
  · exact separated included origin separate ⟨u,ran⟩
  obtain ⟨label,args⟩ := c
  cases args with
  | nil => contradiction
  | cons x args =>
    cases args with
    | nil => contradiction
    | cons y is =>
      obtain ⟨l,r,js,args,first,last⟩ := mirrors seen
      refine missing_diagonal (q := ⟨n,[],v⟩) included origin args ?_ ⟨u,ran⟩
      exact (Bool.or_eq_true_iff.mp missing).imp
        (fun h => no_answer h first) (fun h => no_answer h last)

/-- An open query names the two operands but leaves the index free. -/
def asking (name left right : String) : Call :=
  ⟨name,[.apply left [],.apply right [],.fvar "index"]⟩

theorem any_index {label l r : String} {i : Fin p.declarations.length}
    (d : declIndex p.declarations label = some i) (arity : (places p.declarations[i]).length = 3)
    (left : build l [] = some (.apply l [])) (right : build r [] = some (.apply r []))
    (blocked : rejects p (asking label l r)) (x : Pattern) :
    ¬ Answer (model g) p.declarations p.inferences
      ⟨n,[],(i,[.apply l [],.apply r [],x])⟩ := by
  let assign : Assign Pattern := fun _ => some (0,x)
  refine refused (a := assign) blocked ?_
  unfold asking readCall
  simp only [d,Option.bind_some]
  generalize places p.declarations[i] = ts at arity ⊢
  obtain ⟨A,B,C,rfl⟩ : ∃ A B C, ts = [A,B,C] := List.length_eq_three.mp arity
  have h (t) : (model g).read t [] assign (.fvar "index") = some x :=
    congrArg some (ren_id x)
  have hl (t) : (model g).read t [] assign (.apply l []) = some (.apply l []) := left
  have hr (t) : (model g).read t [] assign (.apply r []) = some (.apply r []) := right
  erw [readArgs,readArgs,readArgs,readArgs,hl,hr,h]
  rfl

#print axioms root
#print axioms refused
#print axioms any_index

end Patterns.Exclusion

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
