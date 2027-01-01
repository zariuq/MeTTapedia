module

public import Mettapedia.GSLT.Parsing.ScopedGrammarExecution

/-!
# Exact restoration and work of a named section

A balanced sequence is charged for its own declarations only. Its
nested sections settle their own bills. Restoring the current frame
visits one stack cell per installed name and one counter per operator
declaration. Duplicate and hidden entries are included.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

variable {N P : Type}

inductive Balanced : List (Event N P) → Nat → Prop
  | nil : Balanced [] 0
  | declaration (d : Declaration N P) : Balanced [.add d] (charge d)
  | seq {xs ys a b} : Balanced xs a → Balanced ys b → Balanced (xs ++ ys) (a+b)
  | block {xs a} (name : N) : Balanced xs a →
      Balanced (.enter name :: (xs ++ [.leave name])) 0

variable [DecidableEq N]
    {g : Limits} {s r z : Machine N P} {items : List (Event N P)} {name : N} {paid n : Nat}

theorem close_enter (s : Machine N P) (name : N) :
    (s.enter name).close name = .ok (s,0) := by
  simp only [Machine.enter,Machine.close,ite_true]
  rfl

theorem close_add (before : s.close name = .ok (r,paid)) (d : Declaration N P) :
    (s.add d).close name = .ok (r,paid + charge d) := by
  obtain ⟨t,stack⟩ := s
  cases stack with
  | nil => contradiction
  | cons pair tail =>
    obtain ⟨n,old⟩ := pair
    by_cases h : n = name
    · simp only [Machine.close,h,ite_true,Except.ok.injEq,Prod.mk.injEq,
        Patch.restore_exact] at before
      obtain ⟨rfl,rfl⟩ := before
      simp only [Machine.add,Machine.close,h,ite_true,Patch.previous,
        Patch.restore_exact,Patch.capture_count]
    · simp [Machine.close,h] at before

theorem run_append (g : Limits) (s : Machine N P) (xs ys : List (Event N P)) :
    run g s (xs ++ ys) =
      match run g s xs with
      | .error e => .error e
      | .ok q => run g q ys :=
  by
    unfold run
    rw [append]
    cases execute (Machine.next g) s xs <;> rfl

theorem leave (closed : s.close name = .ok (r,paid)) (g : Limits) :
    run g s [.leave name] = .ok r := by
  rw [run,execute,Machine.next,closed]
  rfl

/-- Adding a balanced body in front of an eventual successful close
preserves the whole state returned by that close. The exact extra
charge depends only on the declarations at the current depth. -/
theorem Balanced.restores (body : Balanced items n)
    (before : s.close name = .ok (r,paid)) (ok : run g s items = .ok z) :
    z.close name = .ok (r,paid+n) := by
  induction body generalizing s z name paid r with
  | nil =>
    cases ok
    exact before
  | declaration d =>
    cases diagnostic : error g s.current.observe d with
    | some e => rw [refused_declaration diagnostic] at ok; contradiction
    | none =>
      rw [declared diagnostic] at ok
      cases ok
      exact close_add before d
  | @seq xs ys a b first second ih1 ih2 =>
    rw [run_append] at ok
    cases entered : run g s xs with
    | error e => rw [entered] at ok; contradiction
    | ok middle =>
      rw [entered] at ok
      rw [← Nat.add_assoc]
      exact ih2 (ih1 before entered) ok
  | @block xs cost key inner ih =>
    change run g (s.enter key) (xs ++ [.leave key]) = _ at ok
    rw [run_append] at ok
    cases moved : run g (s.enter key) xs with
    | error e => rw [moved] at ok; contradiction
    | ok middle =>
      rw [moved] at ok
      change run g middle [.leave key] = _ at ok
      rw [leave (ih (close_enter s key) moved) g] at ok
      cases ok
      exact before

theorem Balanced.close (body : Balanced items n)
    (ok : run g (s.enter name) items = .ok z) :
    z.close name = .ok (s,n) := by
  simpa only [Nat.zero_add] using body.restores (close_enter s name) ok

/-- No success assumption. A failure propagates with its diagnostic.
If the body succeeds, both production stacks and all reference counts
are returned exactly, along with every older frame. -/
theorem Balanced.section (body : Balanced items n) (g : Limits) (s : Machine N P) (name : N) :
    run g s (.enter name :: (items ++ [.leave name])) =
      (run g (s.enter name) items).map (fun _ => s) := by
  change run g (s.enter name) (items ++ [.leave name]) = _
  rw [run_append]
  cases moved : run g (s.enter name) items with
  | error => rfl
  | ok middle => exact leave (body.close moved) g

end Mettapedia.GSLT.Parsing.ScopedGrammar
