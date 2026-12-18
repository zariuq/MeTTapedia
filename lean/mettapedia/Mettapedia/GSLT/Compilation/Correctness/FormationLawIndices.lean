module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawReplay
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawModels

/-!
# Finite obstructions to a common formation index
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

namespace Patterns

open Judgments.Meaning (Assign Judgment readCall readArgs declIndex names slots)
open InferenceSearch (Goal)

namespace Exclusion

/-- Only a rigid constructor at the root constrains a field. In a
formal application the head of the result may depend on the assignment. -/
def head : Pattern → Option String
  | .apply op _ => if op = Pattern.evalHead then none else some op
  | _ => none

def shares (u v : Option String) : Bool := u.isNone || v.isNone || u == v

def compatible : List Pattern → List Pattern → Bool
  | [],[] => true
  | x :: xs,y :: ys => shares (head x) (head y) && compatible xs ys
  | _,_ => false

def possible (a b : Call) : Bool := a.head == b.head && compatible a.args b.args

variable {g : Guards} {ds : List Declaration} {rs : List Inference}
  {a b : Assign Pattern} {scope : List String} {ps qs : List Pattern} {j : Fin ds.length}

/-- Rigid syntax cannot change its head during reading, even if an
operand performs a substitution. -/
theorem rigid {A : TypeExpr} {p x : Pattern} {op : String}
    (seen : read A scope a p = some x) (fixed : head p = some op) : head x = some op := by
  cases p <;> try contradiction
  rename_i label args
  by_cases same : label = Pattern.evalHead
  · simp [head,same] at fixed
  simp only [read,CoreReduction.bindNames,term] at seen
  obtain ⟨xs,_,value⟩ := Option.bind_eq_some_iff.mp seen
  unfold build at value
  rw [ite_eq_right same] at value
  split at value <;> cases value
  exact fixed

theorem field {A B : TypeExpr} {p q x : Pattern}
    (first : (model g).read A [] a p = some x) (second : (model g).read B [] b q = some x) :
    shares (head p) (head q) := by
  cases hp : head p with
  | none => rfl
  | some l =>
    cases hq : head q with
    | none => rfl
    | some r =>
      have same := Option.some.inj ((rigid (A := A) first hp).symm.trans (rigid (A := B) second hq))
      simp [shares,same]

theorem fields {As Bs : List TypeExpr} {xs : List Pattern}
    (first : readArgs (model g) [] a As ps = some xs)
    (second : readArgs (model g) [] b Bs qs = some xs) :
    compatible ps qs := by
  induction ps generalizing qs As Bs xs with
  | nil =>
    cases As <;> cases first
    cases Bs <;> cases qs <;> try contradiction
    · rfl
    · erw [readArgs] at second
      obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp second
      obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp later
      contradiction
  | cons p ps ih =>
    cases As <;> try contradiction
    erw [readArgs] at first
    obtain ⟨_,h,later⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_,tail,rfl⟩ := Option.map_eq_some_iff.mp later
    cases Bs <;> cases qs <;> try contradiction
    · cases second
    erw [readArgs] at second
    obtain ⟨_,k,rest⟩ := Option.bind_eq_some_iff.mp second
    obtain ⟨_,endv,eq⟩ := Option.map_eq_some_iff.mp rest
    cases eq
    exact Bool.and_eq_true_iff.mpr ⟨field h k,ih tail endv⟩

theorem calls {u v : Call} {value : Judgment (model g) ds}
    (first : readCall (model g) ds [] a u = some value)
    (second : readCall (model g) ds [] b v = some value) : possible u v := by
  erw [readCall] at first second
  obtain ⟨i,atU,res⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨_,args,rfl⟩ := Option.map_eq_some_iff.mp res
  obtain ⟨k,atV,res⟩ := Option.bind_eq_some_iff.mp second
  obtain ⟨_,more,eq⟩ := Option.map_eq_some_iff.mp res
  cases eq
  have same := (declaration_at atU).symm.trans (declaration_at atV)
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr same,fields args more⟩

/-- A closed-context answer has an authored root. The assignment is
retained to compare a second judgment at the very same index values. -/
theorem produced {n : Nat} {value : Judgment (model g) ds}
    (yes : Answer (model g) ds rs ⟨n,[],value⟩) :
    ∃ r ∈ rs, ∃ a : Assign Pattern, readCall (model g) ds [] a r.conclusion = some value := by
  obtain ⟨d⟩ := (TelescopeCalls.Authored.answered ..).mp yes
  have root : Nonempty ((InferenceSearch.source (model g) ds rs).Rule ⟨n,[],value⟩) := by
    exact Mettapedia.TypeTheory.JudgmentDerivation.Derivation.rec
      (motive := fun q _ => Nonempty ((InferenceSearch.source (model g) ds rs).Rule q))
      (fun step _ _ => ⟨step⟩) d
  obtain ⟨pos | ⟨i,u⟩⟩ := root
  · exact nomatch pos
  · exact ⟨rs.get i,List.get_mem _ i,u.assign,u.concl⟩

def unsupported (rs : List Inference) (c : Call) : Bool :=
  !(rs.any fun r => possible c r.conclusion)

theorem no_answer {n : Nat} {c : Call} {value : Judgment (model g) ds}
    (blocked : unsupported rs c)
    (asked : readCall (model g) ds [] a c = some value) :
    ¬ Answer (model g) ds rs ⟨n,[],value⟩ := by
  intro yes
  obtain ⟨r,mem,_,answer⟩ := produced yes
  have hit : rs.any fun k => possible c k.conclusion :=
    List.any_eq_true.mpr ⟨r,mem,calls asked answer⟩
  rw [unsupported,hit] at blocked
  contradiction

/-- Two producers can support the conversion only if their indicated
endpoint shapes fit, and all their index positions can agree. -/
def candidate (r : Record) (s t : Inference) : Bool :=
  possible (r.call r.rule.left r.rule.left) s.conclusion &&
    possible (r.call r.rule.right r.rule.right) t.conclusion &&
    compatible (s.conclusion.args.drop 2) (t.conclusion.args.drop 2)

def disjoint (rs : List Inference) (r : Record) : Bool :=
  !(rs.any fun s => rs.any (candidate r s))

theorem common_tail {n : Nat} {As Bs : List TypeExpr} {xs ys is : List Pattern}
    (left : readArgs (model g) [] a As ps = some (xs ++ is))
    (right : readArgs (model g) [] b Bs qs = some (ys ++ is))
    (lx : xs.length = n) (ly : ys.length = n) :
    compatible (ps.drop n) (qs.drop n) := by
  induction n generalizing As Bs ps qs xs ys with
  | zero =>
    simp only [List.length_eq_zero_iff] at lx ly
    subst xs ys
    exact fields left right
  | succ n ih =>
    cases xs <;> cases ys <;> try contradiction
    cases As <;> cases ps <;> try contradiction
    · cases left
    cases Bs <;> cases qs <;> try contradiction
    · cases right
    erw [readArgs,List.cons_append] at left right
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_,l,eq⟩ := Option.map_eq_some_iff.mp next
    cases eq
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨_,r,eq⟩ := Option.map_eq_some_iff.mp next
    cases eq
    exact ih l r (Nat.succ.inj lx) (Nat.succ.inj ly)

theorem same_indices {x y : Pattern} {is : List Pattern} {v w : Call}
    (left : readCall (model g) ds [] a v = some (j,x :: x :: is))
    (right : readCall (model g) ds [] b w = some (j,y :: y :: is)) :
    compatible (v.args.drop 2) (w.args.drop 2) := by
  erw [readCall] at left right
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨_,l,eq⟩ := Option.map_eq_some_iff.mp next
  cases eq
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨_,r,eq⟩ := Option.map_eq_some_iff.mp next
  cases eq
  exact common_tail (xs := [x,x]) (ys := [y,y]) (is := is) l r rfl rfl

variable {p : Program} {r : Record} {i : Fin p.inferences.length}
  {n : Nat} {value : Judgment (model g) p.declarations}

theorem separated (included : r ∈ p.conversions) (origin : p.inferences.get i = r.inference)
    (blocked : disjoint p.inferences r) :
    ¬ ∃ u, Fired (model g) p.declarations p.inferences ⟨n,[],value⟩ i u := by
  rintro ⟨u,yes⟩
  have read : readCall (model g) p.declarations [] u.assign r.inference.conclusion =
      some value :=
    (congrArg (fun z : Inference => readCall (model g) p.declarations [] u.assign z.conclusion)
      origin.symm).trans u.concl
  obtain ⟨_,x,y,is,shape,_,askLeft,askRight⟩ := diagonals included read
  obtain ⟨v,w,js,other,_,left,right⟩ := formed_at included origin yes
  obtain ⟨rfl,same⟩ := List.cons.inj (shape.symm.trans other)
  obtain ⟨rfl,rfl⟩ := List.cons.inj same
  obtain ⟨s,first,_,lhs⟩ := produced left
  obtain ⟨t,second,_,rhs⟩ := produced right
  have both : candidate r s t := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨calls askLeft lhs,calls askRight rhs⟩,same_indices lhs rhs⟩
  have meeting : p.inferences.any fun a => p.inferences.any (candidate r a) :=
    List.any_eq_true.mpr ⟨s,first,List.any_eq_true.mpr ⟨t,second,both⟩⟩
  rw [disjoint,meeting] at blocked
  contradiction

def denied (rs : List Inference) (r : Inference) : Bool :=
  (slots r).any fun l => l.scope.isEmpty && l.facts.isEmpty && unsupported rs l.call

theorem no_guard (blocked : denied p.inferences (p.inferences.get i)) :
    ¬ ∃ u, Fired (model g) p.declarations p.inferences ⟨n,[],value⟩ i u := by
  obtain ⟨⟨scope,facts,c⟩,mem,ok⟩ := List.any_eq_true.mp blocked
  simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨rfl,rfl⟩,absent⟩ := ok
  rintro ⟨u,yes⟩
  obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp (u.premises _ mem)
  exact no_answer absent seen (answered yes mem seen)

#print axioms calls
#print axioms separated
#print axioms no_guard

end Exclusion
end Patterns

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
