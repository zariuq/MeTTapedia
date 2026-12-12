module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextHosting

/-! # Where a local rule can fire
A presentation chooses allowed child ports. The choice can inspect siblings;
a static replacement map is the special case that sees just a head and a port.
A readable address, an allowed address, and a redex are different judgments. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
namespace RulePositions
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
abbrev Policy := BinString → List Tree → Nat → Bool

def top : Policy := fun _ _ _ => false
def anywhere : Policy := fun _ _ _ => true
def replacementMap (mu : BinString → Nat → Bool) : Policy := fun tag _ => mu tag

/-- Failed descent is not a match. In particular a leaf has no implicit
children representing an eventual instantiation. -/
def probe (m : Policy) (t : Tree) : Path → Option Tree
  | [] => some t
  | i::p => match t with
    | .leaf _ => none
    | .node tag xs => if m tag xs i then xs[i]?.bind (probe m · p) else none

inductive ContextStep (m : Policy) (redex : Tree → Tree → Prop) : Tree → Path → Tree → Prop where
  | root : redex a b → ContextStep m redex a [] b
  | child : xs[i]? = some a → m tag xs i = true → ContextStep m redex a p b →
      ContextStep m redex (.node tag xs) (i::p) (.node tag (xs.set i b))

theorem context_exact (m : Policy) (R : Tree → Tree → Prop) (s t : Tree) (p : Path) :
    ContextStep m R s p t ↔ ∃ a b, probe m s p = some a ∧ R a b ∧ Edit s p b t := by
  constructor
  · intro step
    induction step with
    | root h => exact ⟨_,_,rfl,h,.root ..⟩
    | child get allowed _ ih =>
      obtain ⟨a,b,read,rule,edit⟩ := ih
      exact ⟨a,b,by simp [probe,allowed,get,read],rule,.child get edit⟩
  · rintro ⟨a,b,read,rule,edit⟩
    induction edit with
    | root => cases read; exact .root rule
    | @child tag xs i p x _ y get inner ih =>
      by_cases ok : m tag xs i = true
      · exact .child get ok (ih (by simpa [probe,ok,get] using read) rule)
      · simp [probe,ok] at read

theorem monotone {m n : Policy} (incl : ∀ h xs i, m h xs i = true → n h xs i = true)
    (step : ContextStep m R s p t) : ContextStep n R s p t := by
  induction step with
  | root h => exact .root h
  | child get ok _ ih => exact .child get (incl _ _ _ ok) ih

theorem top_exact : ContextStep top R s p t ↔ p = [] ∧ R s t := by
  constructor
  · intro step; cases step with
    | root h => exact ⟨rfl,h⟩
    | child _ ok _ => contradiction
  · rintro ⟨rfl,h⟩; exact .root h

theorem anywhere_exact (t : Tree) (p : Path) : probe anywhere t p = part? t p := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | leaf => rfl
    | node tag xs => simp only [probe,anywhere,ite_true,part?]; cases xs[i]? <;> simp [ih]

/-- A strategy can block a read, but cannot change the value reached
at that address. -/
theorem probe_value (m : Policy) (t : Tree) (p : Path) {v : Tree}
    (found : probe m t p = some v) : part? t p = some v := by
  induction p generalizing t with
  | nil => exact found
  | cons i ps ih =>
    cases t with
    | leaf => cases found
    | node tag xs =>
      cases allow : m tag xs i <;> cases at_ : xs[i]? <;> simp [probe,allow,at_] at found
      simpa [part?,at_] using ih _ found

mutual
/-- Enumerate each *path*, not each distinct interned value. The finite set
retains separate ports to the same child. This is the declarative domain;
a runtime need not materialize it. -/
def addresses (m : Policy) : Tree → Finset Path
  | .leaf _ => {[]}
  | .node tag xs => {[]} ∪ branches m (m tag xs) 0 xs
def branches (m : Policy) (allow : Nat → Bool) (i : Nat) : List Tree → Finset Path
  | [] => ∅
  | t::ts => (if allow i then (addresses m t).image (i::·) else ∅) ∪ branches m allow (i+1) ts
end

mutual
theorem address_exact (m : Policy) (t : Tree) (p : Path) :
    p ∈ addresses m t ↔ (probe m t p).isSome := by
  cases t with
  | leaf => cases p <;> simp [addresses,probe]
  | node tag xs =>
    cases p with
    | nil => simp [addresses,probe]
    | cons i p =>
      rw [addresses,Finset.mem_union,branches_exact m (m tag xs) 0 xs]
      simp only [Finset.mem_singleton,List.cons_ne_nil,false_or,List.cons.injEq]
      cases ok : m tag xs i <;> cases get : xs[i]? <;>
        simp_all [probe]

theorem branches_exact (m : Policy) (allow : Nat → Bool) (i : Nat) (xs : List Tree) (q : Path) :
    q ∈ branches m allow i xs ↔ ∃ j t p, q = (i+j)::p ∧ xs[j]? = some t ∧
      allow (i+j) = true ∧ (probe m t p).isSome := by
  cases xs with
  | nil => simp [branches]
  | cons t ts =>
    simp only [branches,Finset.mem_union,branches_exact m allow (i+1) ts]
    constructor
    · rintro (now | later)
      · split at now
        · rename_i ok
          obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp now
          exact ⟨0,t,p,by simp,rfl,by simpa using ok,(address_exact ..).mp h⟩
        · simp at now
      · obtain ⟨j,s,p,rfl,hit,can,found⟩ := later
        exact ⟨j+1,s,p,by congr 1; omega,hit,by convert can using 2; omega,found⟩
    · rintro ⟨j,s,p,rfl,hit,ok,found⟩
      cases j with
      | zero =>
        cases hit
        left
        simp only [Nat.add_zero] at ok ⊢
        rw [ite_eq_left ok]
        exact Finset.mem_image.mpr ⟨p,(address_exact ..).mpr found,rfl⟩
      | succ j =>
        right
        exact ⟨j,s,p,by congr 1; omega,hit,by convert ok using 2; omega,found⟩
end

end RulePositions
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
