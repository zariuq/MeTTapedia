module

public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadComparison
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch

/-! # A reached callable head cites its captured declaration
Read a pinned cache of actual prepared clauses, not a reconstruction that
would recompile or run a pattern goal. A missing or mismatched record for
an ordinary declaration declines the capture. Agreement with the original
compiler's goal translation is a provider obligation, not established by
raw syntax equality. Source arity excludes added eta formals. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceEvidence
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation)
open PeTTaPresentation (readEquation)
open MainlineBodyPlanning (Clause)
open MainlineClauseExecution (Values Services run)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
variable {G Eta W F E C : Type}

structure Record (G Eta : Type) where
  source : Atom
  plan : Clause G Eta

abbrev Records (G Eta : Type) := Nat → Option (Record G Eta)

def read (r : Records G Eta) (i : Nat) (a : Atom) (eqn : Equation) : Option (Clause G Eta) := do
  let snapshot ← r i
  if snapshot.source = a ∧ snapshot.plan.head.name = eqn.head ∧
      snapshot.plan.head.formals.length = eqn.arguments.length then some snapshot.plan else none

def lookup (r : Records G Eta) (atoms : List Atom) (i : Nat) : Option (Clause G Eta) := do
  let a ← atoms[i]?
  let decl ← readEquation a
  read r i a decl

def capture (r : Records G Eta) : Nat → List Atom → Option (List (Nat × Clause G Eta))
  | _,[] => some []
  | i,a::as => match readEquation a with
    | none => capture r (i+1) as
    | some eqn => do
      let plan ← read r i a eqn
      let tail ← capture r (i+1) as
      return (i,plan)::tail

theorem read_iff (r : Records G Eta) (i : Nat) (a : Atom) (eqn : Equation) (c : Clause G Eta) :
    read r i a eqn = some c ↔ r i = some ⟨a,c⟩ ∧ c.head.name = eqn.head ∧
      c.head.formals.length = eqn.arguments.length := by
  cases h : r i with
  | none => simp [read,h]
  | some v =>
    cases v with
    | mk source plan =>
      by_cases sourceEq : source = a <;> by_cases name : plan.head.name = eqn.head <;>
        by_cases count : plan.head.formals.length = eqn.arguments.length <;> simp_all [read] <;> grind

theorem lookup_iff (r : Records G Eta) (atoms : List Atom) (i : Nat) (c : Clause G Eta) :
    lookup r atoms i = some c ↔ ∃ a eqn, atoms[i]? = some a ∧ readEquation a = some eqn ∧
      r i = some ⟨a,c⟩ ∧ c.head.name = eqn.head ∧ c.head.formals.length = eqn.arguments.length := by
  cases a : atoms[i]? with
  | none => simp [lookup,a]
  | some raw =>
    cases d : readEquation raw with
    | none => simp [lookup,a,d]
    | some eqn => simp [lookup,a,d,read_iff]

/-- All or nothing: not finding an original plan at one slot cannot turn
that declaration into a silent negative alternative. -/
theorem capture_coverage (r : Records G Eta) (start : Nat) (as : List Atom) :
    (capture r start as).isSome = true ↔ ∀ j a eqn, as[j]? = some a → readEquation a = some eqn →
      (read r (start+j) a eqn).isSome = true := by
  induction as generalizing start with
  | nil => simp [capture]
  | cons a as ih =>
    have step : (∀ j v eqn, (a::as)[j]? = some v → readEquation v = some eqn →
        (read r (start+j) v eqn).isSome = true) ↔
        (∀ eqn, readEquation a = some eqn → (read r start a eqn).isSome = true) ∧
        (capture r (start+1) as).isSome = true := by
      rw [ih]
      constructor
      · intro all
        exact ⟨fun eqn h => all 0 a eqn rfl h,
          fun j v eqn atJ h => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all (j+1) v eqn atJ h⟩
      · rintro ⟨head,tail⟩ j v eqn atJ h
        cases j with
        | zero =>
          obtain rfl : a = v := Option.some.inj atJ
          exact head eqn h
        | succ j =>
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail j v eqn atJ h
    rw [step]
    cases dec : readEquation a with
    | none => simp [capture,dec]
    | some eqn =>
      cases plan : read r start a eqn <;> cases later : capture r (start+1) as <;> simp [capture,dec,plan,later]

theorem origin_word (r : Records G Eta) (start : Nat) (atoms : List Atom)
    (xs : List (Nat × Clause G Eta)) (ok : capture r start atoms = some xs) :
    xs.map Prod.fst = (PeTTaStoredApplication.declarations atoms start).map Prod.fst := by
  induction atoms generalizing start xs with
  | nil => cases ok; rfl
  | cons a as ih =>
    cases eqn : readEquation a with
    | none =>
      exact (ih (start+1) xs (by simpa [capture,eqn] using ok)).trans
        (by simp [PeTTaStoredApplication.declarations,List.zipIdx_cons,eqn])
    | some decl =>
      cases p : read r start a decl <;> cases t : capture r (start+1) as <;> simp [capture,eqn,p,t] at ok
      subst xs
      simpa [PeTTaStoredApplication.declarations,List.zipIdx_cons,eqn] using congrArg (start :: ·) (ih _ _ t)

private theorem captured_at (r : Records G Eta) (as : List Atom) (start : Nat)
    (xs : List (Nat × Clause G Eta)) (ok : capture r start as = some xs) (i : Nat) (c : Clause G Eta)
    (used : (i,c) ∈ xs) : ∃ j a eqn, i = start+j ∧ as[j]? = some a ∧ readEquation a = some eqn ∧
      read r i a eqn = some c := by
  induction as generalizing start xs with
  | nil => cases ok; cases used
  | cons a as ih =>
    have later (cs : List (Nat × Clause G Eta)) (t : capture r (start+1) as = some cs)
        (mem : (i,c) ∈ cs) : ∃ j v eqn, i = start+j ∧ (a::as)[j]? = some v ∧
          readEquation v = some eqn ∧ read r i v eqn = some c := by
      obtain ⟨j,v,eqn,off,pos,decl,readC⟩ := ih (start+1) cs t mem
      exact ⟨j+1,v,eqn,by omega,pos,decl,readC⟩
    cases dec : readEquation a with
    | none => exact later xs (by simpa [capture,dec] using ok) used
    | some eqn =>
      cases plan : read r start a eqn <;> cases t : capture r (start+1) as <;> simp [capture,dec,plan,t] at ok
      subst xs
      rcases List.mem_cons.mp used with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨0,a,eqn,rfl,rfl,dec,plan⟩
      · exact later _ t h

theorem captured_lookup (r : Records G Eta) (atoms : List Atom) (xs : List (Nat × Clause G Eta))
    (ok : capture r 0 atoms = some xs) (i : Nat) (c : Clause G Eta) (used : (i,c) ∈ xs) :
    lookup r atoms i = some c := by
  obtain ⟨j,a,eqn,h,atJ,decl,rc⟩ := captured_at r atoms 0 xs ok i c used
  obtain rfl : i=j := by simpa using h
  simp [lookup,atJ,decl,rc]

/-- Locating the declaration really does discharge the calculus's positive
read at that address. It grants no write and says nothing about an unvisited
head alternative. -/
theorem pins_original (r : Records G Eta) (atoms : List Atom) (i : Nat)
    (c : Clause G Eta) (ok : lookup r atoms i = some c) (control) :
    ∃ a eqn, readEquation a = some eqn ∧ r i = some ⟨a,c⟩ ∧
      CataloguePublication.Pinned RulePositions.top (PeTTaAddressedEquationBranch.roots atoms control)
        [((i,[]),PeTTaAddressedEquationBranch.atomCode a)] (atoms.length,[]) := by
  obtain ⟨a,eqn,atI,decoded,original,_,_⟩ := (lookup_iff ..).mp ok
  refine ⟨a,eqn,decoded,original,?_⟩
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  have lt := (List.getElem?_eq_some_iff.mp atI).1
  exact ⟨fun h => (Nat.ne_of_lt lt) (congrArg Prod.fst h),Finset.mem_range.mpr (Nat.lt_succ_of_lt lt),
    by simp [PeTTaAddressedEquationBranch.roots,RulePositions.probe,atI]⟩

/-- A common-namespace comparison made at a selected, original body
boundary has both its variable agreement law and a concrete positive
declaration read. Neither summand executes the head or body. -/
theorem pinned_comparison [DecidableEq C] (r : Records G Eta) (atoms : List Atom)
    (xs : List (Nat × Clause G Eta)) (ok : capture r 0 atoms = some xs) (i : Nat) (c : Clause G Eta)
    (used : (i,c) ∈ xs) (name : IntrinsicTypeFacts.TypeTerm) (args : List IntrinsicTypeFacts.TypeTerm)
    (entered : MainlineClauseExecution.matchingHead name args.length c = true)
    (first : Nat) (env : MainlineOpenTypeGuard.Bindings) (view : W → C) (s : MainlineClauseExecution.Session W)
    (p : ClauseHeadComparison.Claim C) (control)
    (observed : ClauseHeadComparison.compare (lookup r atoms) name args
      (ClauseHeadEvidence.event view args (first+·) i (MainlineClauseExecution.support c)
        .beforeBody (some env) s) p = .agree) :
    (∃ a eqn, readEquation a = some eqn ∧ r i = some ⟨a,c⟩ ∧
      CataloguePublication.Pinned RulePositions.top (PeTTaAddressedEquationBranch.roots atoms control)
        [((i,[]),PeTTaAddressedEquationBranch.atomCode a)] (atoms.length,[])) ∧
      i = p.slot ∧ first = p.firstName ∧ p.cut = view s.world ∧
        ∀ t ∈ ClauseHeadComparison.viewed args first c, ∀ x ∈ t.freeVars, env x = p.bindings x := by
  have found := captured_lookup r atoms xs ok i c used
  exact ⟨pins_original _ _ _ _ found _,(ClauseHeadComparison.agreement_iff _ _ _ _ _ _ found entered ..).mp observed⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceEvidence

