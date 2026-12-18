module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawEvidence

/-!
# Sorted substitutions for operational formation calls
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

namespace Patterns.Closed

open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open CoreReduction (telescopeDepth)
open IncomingNames (abstractOver)
open Judgments.Meaning (Assign Leaf slots declIndex)
open InferenceSearch (Goal)
open OpenTypingSearch (Test)

inductive Proposal where
  | hyp (index : Nat)
  | unresolved (name : String)
  | apply (position : Nat) (values : List Pattern) (children : List Proposal)
  deriving Repr

abbrev Context := List TypeExpr

variable (p : Program) (env : RelationEnv) (level : Nat)

abbrev Evidence := Receipt (semantics p env)
abbrev Request := Goal (semantics p env) p.declarations

/-- Proposals supply bodies in declaration order. The rule fixes the
number of arguments abstracted over each body. -/
def values (r : Inference) (xs : List Pattern) : Assign Pattern := fun name =>
  ((r.context.zip xs).find? fun pair => pair.1.1 == name).map fun pair =>
    (telescopeDepth pair.1.2,pair.2)

def Sorted (Γ : Context) (a : Assign Pattern) (formal : String × TypeExpr) :=
  ∃ x, a formal.1 = some (telescopeDepth formal.2,x) ∧
    HasType p.input.family.signature (fun _ => none) Γ
      (abstractOver (telescopeDepth formal.2) x) formal.2

def sort (Γ : Context) (a : Assign Pattern) (formal : String × TypeExpr) :
    Test (Sorted p Γ a formal) := by
  unfold Sorted
  cases a formal.1 with
  | none => exact Test.impossible (by simp)
  | some kv =>
    obtain ⟨k,v⟩ := kv
    exact ((Test.exactTest (k = telescopeDepth formal.2)).both
      (OpenTypingSearch.typed p.input.family.signature (fun _ => none) Γ
        (abstractOver (telescopeDepth formal.2) v) formal.2)).via (by simp)

def entered (Γ : Context) (l : Leaf) := l.scope.map Prod.snd ++ Γ

mutual
/-- Each child receives only its own fresh variables in addition to
the caller's. Checking the values against those sorts precedes replay. -/
def issue (Γ : Context) : Proposal → Option (Evidence p env)
  | .hyp i => some (.localAt i)
  | .unresolved _ => none
  | .apply i xs cs => do
    let r ← p.inferences[i]?
    guard (xs.length = r.context.length)
    guard (r.context.map Prod.fst).Nodup
    let a := values r xs
    guard ((InferenceSearch.every (sort p Γ a) r.context).run level)
    let sub ← issueList Γ cs (slots r)
    return .rule i a level sub
termination_by structural proposal => proposal

def issueList (Γ : Context) : List Proposal → List Leaf → Option (List (Evidence p env))
  | [],[] => some []
  | c :: cs,l :: ls => do
    let v ← issue (entered Γ l) c
    let vs ← issueList Γ cs ls
    return v :: vs
  | _,_ => none
termination_by structural cs _ => cs
end

mutual
inductive Checked : Context → Evidence p env → Prop where
  | localAt {Γ} (i) : Checked Γ (.localAt i)
  | rule {Γ i a n cs r}
      (selected : p.inferences[i]? = some r)
      (sorted : ∀ formal ∈ r.context, Sorted p Γ a formal)
      (later : CheckedList Γ cs (slots r)) : Checked Γ (.rule i a n cs)

inductive CheckedList : Context → List (Evidence p env) → List Leaf → Prop where
  | nil {Γ} : CheckedList Γ [] []
  | cons {Γ c cs l ls} (first : Checked (entered Γ l) c) (rest : CheckedList Γ cs ls) :
      CheckedList Γ (c :: cs) (l :: ls)
end

variable {p env level}

mutual
theorem issue_checked {Γ : Context} {c : Proposal} {e : Evidence p env}
    (made : issue p env level Γ c = some e) : Checked p env Γ e := by
  cases c with
  | hyp i =>
    cases made
    exact .localAt _
  | unresolved => contradiction
  | apply i xs cs =>
    rw [issue] at made
    obtain ⟨r,selected,next⟩ := Option.bind_eq_some_iff.mp made
    simp only [guard,bind,pure,Option.bind_eq_some_iff] at next
    obtain ⟨_,first,_,second,_,third,sub,valid,eq⟩ := next
    split at first <;> try contradiction
    split at second <;> try contradiction
    split at third <;> try contradiction
    rename_i ok
    cases eq
    exact .rule selected ((InferenceSearch.every (sort p Γ (values r xs)) r.context).sound
      level ok) (issueList_checked valid)
termination_by sizeOf c

theorem issueList_checked {Γ : Context} {cs : List Proposal} {ls : List Leaf}
    {es : List (Evidence p env)} (made : issueList p env level Γ cs ls = some es) :
    CheckedList p env Γ es ls := by
  cases cs with
  | nil =>
    cases ls <;> cases made
    exact .nil
  | cons c cs =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      rw [issueList] at made
      obtain ⟨e,valid,rest⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨es,ok,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact .cons (issue_checked valid) (issueList_checked ok)
termination_by sizeOf cs
end

variable (p env level)

def check (c : Proposal) (q : Request p env) (Γ : Context := []) : Bool :=
  if (show Nat from q.vars) = Γ.length then
    ((issue p env level Γ c).map fun e => replay p env e q).getD false
  else false

theorem checked (c : Proposal) (q : Request p env) (Γ : Context)
    (ok : check p env level c q Γ) :
    q.vars = Γ.length ∧ ∃ e, issue p env level Γ c = some e ∧ Checked p env Γ e ∧
      replay p env e q ∧ Answer (semantics p env) p.declarations p.inferences q := by
  unfold check at ok
  split at ok
  · rename_i h
    cases eq : issue p env level Γ c with
    | none => rw [eq] at ok; contradiction
    | some e =>
      rw [eq] at ok
      exact ⟨h,e,rfl,issue_checked eq,ok,Replay.sound e q ok⟩
  · contradiction

/-- A convenience for source names unique after assembly. Ambiguous
names cannot choose an ordinal. A caller may always use the ordinal. -/
def byName (p : Program) (name : String) (values : List Pattern := [])
    (children : List Proposal := []) : Proposal :=
  let hits := (List.finRange p.inferences.length).filter fun i => (p.inferences.get i).name == name
  match hits with
  | [i] => .apply i.val values children
  | _ => .unresolved name

def run (head : String) (args : List Pattern) (plan : Proposal) : Bool :=
  match declIndex p.declarations head with
  | none => false
  | some j => check p env level plan ⟨(0 : Nat),[],(j,args)⟩

theorem sound (head : String) (args : List Pattern) (c : Proposal)
    (ok : run p env level head args c) :
    ∃ j, declIndex p.declarations head = some j ∧
      Answer (semantics p env) p.declarations p.inferences ⟨(0 : Nat),[],(j,args)⟩ := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i j eq
  obtain ⟨_,_,_,_,_,ans⟩ := checked p env level c _ [] ok
  exact ⟨j,eq,ans⟩

#print axioms issue_checked
#print axioms checked
#print axioms sound

end Patterns.Closed

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
