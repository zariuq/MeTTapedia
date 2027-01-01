module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication
public import Mettapedia.Data.List.ExceptMapM
public import Mettapedia.Data.Except.BindOk

/-!
# Generic instances of lexical theory parameters

Opening a formal invokes the ordinary theory on recursively opened
arguments. Each lookup belongs to the prefix in which the theory
was declared. The input values of the receiving application play no
part in these lookups or in the evaluation of the required signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Generic

open Mettapedia.OSLF.MeTTaIL.Syntax
open StaticApplication (Satisfies Metadata)

abbrev Environment := List (Path × Closure)
abbrev Parameters := List (String × Closure)

def resolve (ts : Environment) (p : Param) : Except Error (String × Closure) := do
  let c ← lookupTheory {theories := ts} p.theory
  return (p.name,c)

def capture (xs : Parameters) := xs.map fun x => Formal.mk x.1 x.2.name x.2.generic

variable {policy : ApplicationPolicy} {owner : String} {row : Theory}
  {ts : Environment} {c : Closure} {xs : Parameters} {i j k : Nat} {v : Value} {vs : List Value}

theorem resolved (made : ModuleSource.closure ts owner row policy = .ok c) :
    ∃ ys, row.params.mapM (resolve ts) = .ok ys ∧ c.name = owner ∧ c.formals = capture ys := by
  unfold ModuleSource.closure at made
  obtain ⟨ys,ok,h⟩ := Except.bind_eq_ok made
  cases h
  exact ⟨ys,ok,rfl,rfl⟩

theorem lexical (found : row.params.mapM (resolve ts) = .ok xs) :
    List.Forall₂ (fun p target => p.name = target.1 ∧
      lookupTheory {theories := ts} p.theory = .ok target.2) row.params xs := by
  have ps := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ found
  exact List.Forall₂.imp (by
    intro p target hp
    obtain ⟨a,lookup,eq⟩ := Except.bind_eq_ok hp
    cases eq
    exact ⟨rfl,lookup⟩) ps

theorem captured (made : ModuleSource.closure ts owner row policy = .ok c)
    (found : row.params.mapM (resolve ts) = .ok xs) :
    c.formals = capture xs := by
  obtain ⟨ys,other,_,same⟩ := resolved made
  cases Except.ok.inj (other.symm.trans found)
  exact same

/-- Only sources assembled from lexical prefixes enter this class. -/
inductive Declared (policy : ApplicationPolicy) : Closure → Prop where
  | make {ts : Environment} {owner : String} {row : Theory} {c : Closure}
      (prior : ∀ t ∈ ts, Declared policy t.2)
      (made : ModuleSource.closure ts owner row policy = .ok c) : Declared policy c

mutual
/-- Each node cites the source theory and the indexed lookups of its
parameters. The final action at the node is its ordinary application. -/
inductive Opened (policy : ApplicationPolicy) : Closure → Nat → Value → Nat → Prop where
  | apply {ts : Environment} {owner : String} {row : Theory} {c : Closure}
      {xs : Parameters} {args : List Value} {i j k : Nat} {v : Value}
      (made : ModuleSource.closure ts owner row policy = .ok c)
      (found : row.params.mapM (resolve ts) = .ok xs)
      (children : Arguments policy xs i args j)
      (evaluated : c.run args j = .ok (v,k)) : Opened policy c i v k

inductive Arguments (policy : ApplicationPolicy) : Parameters → Nat → List Value → Nat → Prop where
  | nil (i : Nat) : Arguments policy [] i [] i
  | cons {c : Closure} {i : Nat} {v : Value} {j : Nat} {xs : Parameters}
      {vs : List Value} {k : Nat} (name : String) (first : Opened policy c i v j)
      (rest : Arguments policy xs j vs k) :
      Arguments policy ((name,c) :: xs) i (v :: vs) k
end

abbrev inputs (xs : Parameters) := (capture xs).mapM Formal.instantiate

theorem opening (made : ModuleSource.closure ts owner row policy = .ok c)
    (found : row.params.mapM (resolve ts) = .ok xs) :
    c.generic i = .ok (v,k) ↔
      ∃ vs j, inputs xs i = .ok (vs,j) ∧ c.run vs j = .ok (v,k) := by
  rw [Closure.generic,captured made found]
  change ((inputs xs i).bind fun pair => c.run pair.1 pair.2) = .ok (v,k) ↔ _
  constructor
  · intro h
    obtain ⟨⟨ys,n⟩,args,done⟩ := Except.bind_eq_ok h
    exact ⟨ys,n,args,done⟩
  · rintro ⟨ys,n,args,done⟩
    rw [args]
    exact done

theorem inputs_cons {name : String} :
    inputs ((name,c) :: xs) i = .ok (vs,k) ↔
      ∃ v j rest, c.generic i = .ok (v,j) ∧ inputs xs j = .ok (rest,k) ∧ vs = v :: rest := by
  unfold inputs capture
  rw [List.map_cons,List.mapM_cons]
  simp only [bind,StateT.bind,pure,StateT.pure,Except.pure]
  cases first : c.generic i with
  | error err => simp [Except.bind]
  | ok pair =>
    obtain ⟨a,n⟩ := pair
    simp only [Except.bind,Except.ok.injEq,Prod.mk.injEq]
    cases later : inputs xs n with
    | error err => simp [inputs,capture] at later; simp [later]
    | ok pair =>
      obtain ⟨tail,last⟩ := pair
      simp [inputs,capture] at later
      simp [later,and_comm,eq_comm]

theorem Opened.evaluated (h : Opened policy c i v k) : c.generic i = .ok (v,k) := by
  induction h using Opened.rec
    (motive_2 := fun ps m ys n _ => inputs ps m = .ok (ys,n)) with
  | apply made found _ done ih => exact (opening made found).mpr ⟨_,_,ih,done⟩
  | nil => rfl
  | cons _ _ _ first rest => exact inputs_cons.mpr ⟨_,_,_,first,rest,rfl⟩

theorem arguments {params : List Param}
    (prior : ∀ t ∈ ts, ∀ {i v k}, t.2.generic i = .ok (v,k) → Opened policy t.2 i v k)
    (found : params.mapM (resolve ts) = .ok xs) (run : inputs xs i = .ok (vs,k)) :
    Arguments policy xs i vs k := by
  have aligned := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ found
  clear found
  induction aligned generalizing i vs with
  | nil =>
    change Except.ok ([],i) = Except.ok (vs,k) at run
    cases run
    exact .nil _
  | @cons p target rest tail lookup _ ih =>
    obtain ⟨a,selected,eq⟩ := Except.bind_eq_ok lookup
    cases eq
    obtain ⟨value,j,more,first,later,rfl⟩ := inputs_cons.mp run
    unfold lookupTheory at selected
    split at selected
    · rename_i e seen
      cases selected
      exact .cons _ (prior e (List.mem_of_find?_eq_some seen) first) (ih later)
    · contradiction

theorem opened_iff (decl : Declared policy c) :
    c.generic i = .ok (v,k) ↔ Opened policy c i v k := by
  refine ⟨?_,Opened.evaluated⟩
  induction decl generalizing i v k with
  | make _ made ih =>
    intro success
    obtain ⟨ys,found,_,_⟩ := resolved made
    obtain ⟨values,n,got,done⟩ := (opening made found).mp success
    exact .apply made found (arguments (fun x mem => ih x mem) found got) done

theorem admitted (decl : Declared policy c) (receiving param : String) (arg : Value) :
    admitArgument policy receiving param c arg = .ok () ↔
      c.name ∈ arg.instanceOf ∨ ∃ required last,
        Opened policy c 0 required last ∧ Satisfies policy c.name required arg := by
  rw [StaticApplication.admit_iff]
  apply or_congr_right
  apply exists_congr
  intro required
  rw [exists_and_right]
  apply and_congr_left
  intro _
  simp only [← opened_iff decl,StateT.run',Functor.map,Except.map]
  cases c.generic 0 with
  | error _ => simp
  | ok pair => cases pair; simp

/-- The receiving argument affects the inclusion test, never the opened
source. In particular two unrelated arguments see the very same value
and the same private counter. -/
theorem independent {actual other : Value} {receiver param : String}
    (decl : Declared policy c) (left : c.name ∉ actual.instanceOf)
    (right : c.name ∉ other.instanceOf)
    (first : admitArgument policy receiver param c actual = .ok ())
    (second : admitArgument policy receiver param c other = .ok ()) :
    ∃ required last, Opened policy c 0 required last ∧
      Satisfies policy c.name required actual ∧ Satisfies policy c.name required other := by
  obtain ⟨a,r,op,yes⟩ := ((admitted decl _ _ _).mp first).resolve_left left
  obtain ⟨b,s,op',ok⟩ := ((admitted decl _ _ _).mp second).resolve_left right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (op.evaluated.symm.trans op'.evaluated))
  exact ⟨a,r,op,yes,ok⟩

/-- Interface checking uses the same vocabulary as the assembled
language, including built-in token sorts at their actual uses. -/
theorem signature_sorts (formal : String) (required : Value) (x : String) :
    x ∈ (interfaceSignature formal required).typeNames ↔
      x ∈ (flattenRaw formal required).typeNames ∨
      x ∈ (flattenRaw formal required).terms.map GrammarRule.category ∨
      x ∈ SortVocabulary.references (flattenRaw formal required).terms ∧ x ∈ tokenCategories :=
  SortVocabulary.close_iff _ _

theorem argument_sort {formal : String} {required supplied : Value}
    (valid : Metadata formal required supplied) {r : GrammarRule}
    (head : r ∈ (flattenRaw formal required).terms) {a : TermParam} (arg : a ∈ r.params)
    {x : String} (used : x ∈ a.typeExpr.baseNames) :
    x ∈ (flattenRaw formal required).typeNames ∨
      x ∈ (flattenRaw formal required).terms.map GrammarRule.category ∨ x ∈ tokenCategories := by
  have good := LanguageDef.Source.validateTerm_eq_nil_of_validate_eq_nil _ valid.closedSignature r head
  simp only [LanguageDef.Source.validateTerm,List.append_eq_nil_iff] at good
  have ok := List.flatMap_eq_nil_iff.mp good.1.2 a arg
  exact (SortVocabulary.argument head arg used).mp
    (LanguageDef.Source.baseName_mem_of_validateTypeExpr_eq_nil (interfaceSignature formal required).typeNames _ _ ok used)

theorem required_metadata {formal : String} {required supplied : Value}
    (h : Satisfies policy formal required supplied) : Metadata formal required supplied := by
  cases policy with
  | nominal => exact False.elim h
  | staticInclusion => exact h.metadata
  | positiveInclusion => exact h.1

theorem rejects_unknown {actual required : Value} (h : Opened policy c 0 required k)
    (other : c.name ∉ actual.instanceOf) {r : GrammarRule}
    (head : r ∈ (flattenRaw c.name required).terms) {a : TermParam} (arg : a ∈ r.params)
    {x : String} (used : x ∈ a.typeExpr.baseNames)
    (missing : x ∉ (flattenRaw c.name required).typeNames)
    (absent : x ∉ (flattenRaw c.name required).terms.map GrammarRule.category)
    (notToken : x ∉ tokenCategories)
    (receiver param : String) : admitArgument policy receiver param c actual ≠ .ok () := by
  intro accepted
  obtain ⟨v,seen,good⟩ := ((StaticApplication.admit_iff ..).mp accepted).resolve_left other
  have output : c.generic.run' 0 = .ok required := by
    simp [StateT.run',h.evaluated,Functor.map,Except.map]
  cases Except.ok.inj (output.symm.trans seen)
  exact (argument_sort (required_metadata good) head arg used).elim missing (fun q => q.elim absent notToken)

#print axioms rejects_unknown
#print axioms lexical
#print axioms opened_iff
#print axioms admitted
#print axioms independent

end Mettapedia.GSLT.LanguageDef.ModuleSource.Generic
