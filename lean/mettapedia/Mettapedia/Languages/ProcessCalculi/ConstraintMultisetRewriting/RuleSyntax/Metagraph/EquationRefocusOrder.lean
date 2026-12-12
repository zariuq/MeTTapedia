module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocus

/-! # Independent ordered reference for redex discovery
Enumerate the complete ordered word of eligible *occurrence paths* before
taking its head. This specification is not the short-circuit search.
No eligible site is lost, even if several paths reach equal subterms. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocus
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions (Policy probe)

mutual
def choices (m : Policy) (test : Tree → Bool) : Tree → List Path
  | .leaf h => if test (.leaf h) then [[]] else []
  | .node h xs => children m test (m h xs) 0 xs ++ (if test (.node h xs) then [[]] else [])
def children (m : Policy) (test : Tree → Bool) (allow : Nat → Bool) (i : Nat) : List Tree → List Path
  | [] => []
  | t::ts => (if allow i then (choices m test t).map (i::·) else []) ++ children m test allow (i+1) ts
end

private theorem first_next (a : Search) (b : Unit → Search) :
    (next a b).found = a.found.orElse (fun _ => (b ()).found) := by
  cases a with | mk c v => cases v <;> rfl

mutual
theorem first_exact (m : Policy) (test : Tree → Bool) (t : Tree) :
    (seek m test t).found = (choices m test t).head? := by
  cases t with
  | leaf h => cases f : test (.leaf h) <;> simp [seek,atRoot,choices,f]
  | node h xs => cases f : test (.node h xs) <;>
      simp [seek,choices,atRoot,first_next,List.head?_append,ports_first,f]
theorem ports_first (m : Policy) (test : Tree → Bool) (allow : Nat → Bool) (i : Nat) (xs : List Tree) :
    (ports m test allow i xs).found = (children m test allow i xs).head? := by
  cases xs with
  | nil => rfl
  | cons t ts =>
    cases f : allow i <;> simp [ports,children,f,extra,first_next,down,first_exact,ports_first,List.head?_append]
end

mutual
theorem eligible (m : Policy) (test : Tree → Bool) (t : Tree) (p : Path) :
    p ∈ choices m test t ↔ ∃ a, probe m t p = some a ∧ test a=true := by
  cases t with
  | leaf h => cases p <;> cases f : test (.leaf h) <;> simp [choices,probe,f]
  | node h xs =>
    cases p with
    | nil => cases f : test (.node h xs) <;>
        simp [choices,children_mem,probe,f]
    | cons i p =>
      cases pass : m h xs i <;> cases g : xs[i]? <;> cases f : test (.node h xs) <;>
        simp [choices,children_mem,probe,pass,g,f]
theorem children_mem (m : Policy) (test : Tree → Bool) (allow : Nat → Bool) (i : Nat) (xs : List Tree) (p : Path) :
    p ∈ children m test allow i xs ↔ ∃ j t q a, p=(i+j)::q ∧ xs[j]?=some t ∧
      allow (i+j)=true ∧ probe m t q=some a ∧ test a=true := by
  cases xs with
  | nil => simp [children]
  | cons t ts =>
    simp only [children,List.mem_append,children_mem]
    constructor
    · rintro (now | later)
      · split at now
        · rename_i pass
          obtain ⟨q,h,rfl⟩ := List.mem_map.mp now
          obtain ⟨a,g,yes⟩ := (eligible m test t q).mp h
          exact ⟨0,t,q,a,by simp,by simp,by simpa using pass,g,yes⟩
        · contradiction
      · obtain ⟨j,t',q,a,rfl,g,pass,found,yes⟩ := later
        exact ⟨j+1,t',q,a,by simp [Nat.add_comm 1,Nat.add_assoc],g,
          by simpa [Nat.add_comm 1,Nat.add_assoc] using pass,found,yes⟩
    · rintro ⟨j,t',q,a,rfl,g,pass,found,yes⟩
      cases j with
      | zero =>
        simp at g; subst t'
        have open_ : allow i=true := by simpa using pass
        left; simpa [open_] using (eligible m test _ q).mpr ⟨a,found,yes⟩
      | succ j =>
        right
        exact ⟨j,t',q,a,by simp [Nat.add_comm 1,Nat.add_assoc],g,by simpa [Nat.add_comm 1,Nat.add_assoc] using pass,found,yes⟩
end

/-- No selected redex means no ready subterm at any *permitted* path. It
does not rule out a rewrite in a quotation or beneath a held argument. -/
theorem none_exact (m : Policy) (test : Tree → Bool) (t : Tree) :
    (seek m test t).found=none ↔ ∀ p a, probe m t p=some a → test a=false := by
  rw [first_exact,List.head?_eq_none_iff]
  constructor
  · intro empty p a atP
    cases yes : test a with
    | false => rfl
    | true =>
      have bad := (eligible m test t p).mpr ⟨a,atP,yes⟩
      simp [empty] at bad
  · intro no
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p member
    obtain ⟨a,atP,yes⟩ := (eligible m test t p).mp member
    simp [no p a atP] at yes

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocus
