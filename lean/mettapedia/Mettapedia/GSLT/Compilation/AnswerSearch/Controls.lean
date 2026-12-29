module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy
public import Mettapedia.GSLT.Compilation.AnswerSearch.Bags
public import Mettapedia.GSLT.Compilation.AnswerSearch.Multiplicity

/-!
# Separating examples for answer observations

A first answer may be justified when the whole producer cannot finish.
A library with the same completed bags need not have the same finite
beginnings. Changing a bag to a set loses the difference even between
two terminating programs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Controls

open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

inductive Job where
  | loop | before | after | wait | win | both | test | testLoop | collectLoop | few | many
  deriving DecidableEq, Repr

open Job

def tasks : Definition Job Bool
  | loop => .use loop .give
  | before => .alt (.give true) (.use loop .give)
  | after => .alt (.use loop .give) (.give true)
  | wait => .one after .give
  | win => .one before .give
  | both => .alt (.give true) (.give false)
  | test => .one both .give
  | testLoop => .absent loop (.give true)
  | collectLoop => .collect loop fun s => .give (s.card == 0)
  | few => .give true
  | many => .alt (.give true) (.give true)

abbrev code := compile tasks

theorem loop_stops (n : Nat) : run code n loop = .stop := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Producer.flatMap _ (run code n loop) = _
    rw [ih]
    rfl

theorem never_finishes (n : Nat) :
    (run code n before).report = .more [] ∨
    (run code n before).report = .more [true] := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    right
    change Producer.push true (Producer.flatMap _ (run code n loop)).report = _
    rw [loop_stops]
    rfl

theorem reversed_stops (n : Nat) : run code n after = .stop := by
  cases n with
  | zero => rfl
  | succ n =>
    change Producer.append (Producer.flatMap _ (run code n loop)) _ = _
    rw [loop_stops]
    rfl

theorem no_end (m : Multiset Bool) :
    ¬ tasks.Ends .written before m ∧ ¬ tasks.Ends .written after m := by
  constructor
  · intro h
    obtain ⟨xs,n,e,_⟩ := (compiled_iff ..).mp h
    rcases never_finishes n with e' | e' <;> cases e'.symm.trans e
  · intro h
    obtain ⟨xs,n,e,_⟩ := (compiled_iff ..).mp h
    change (run code n after).report = _ at e
    rw [reversed_stops] at e
    cases e

theorem prefix_suffices : tasks.Ends .written win {true} ∧
    ∀ m, ¬ tasks.Ends .written wait m := by
  constructor
  · exact (compiled_iff ..).mpr ⟨[true],2,rfl,rfl⟩
  · intro m h
    obtain ⟨xs,n,e,_⟩ := (compiled_iff ..).mp h
    cases n with
    | zero => cases e
    | succ n =>
      change (Producer.flatMap _ (run code n after).first).report = _ at e
      rw [reversed_stops] at e
      cases e

/-- Two empty sets of completed observations. Replacing the first by
the second still loses the only answer of the enclosing `once`. -/
theorem bags_do_not_justify_a_cut :
    (∀ m, tasks.Ends .written before m ↔ tasks.Ends .written after m) ∧
    tasks.Ends .written win {true} ∧ ¬ tasks.Ends .written wait {true} :=
  ⟨fun m => iff_of_false (no_end m).1 (no_end m).2, prefix_suffices.1, prefix_suffices.2 _⟩

theorem no_false_absence (n : Nat) :
    run code n testLoop = .stop ∧ run code n collectLoop = .stop := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    have blocked (k : Multiset Bool → Code Job Bool) :
        execute (run code n) (.collapse (.call loop) k) = .stop := by
      rw [execute,execute,loop_stops]
      rfl
    exact ⟨blocked (fun b => if b.card = 0 then .quote true else .empty),
      blocked (fun b => .quote (b.card == 0))⟩

theorem unfinished_is_not_empty (m : Multiset Bool) :
    ¬tasks.Ends .written testLoop m ∧ ¬tasks.Ends .written collectLoop m := by
  constructor
  · intro h
    obtain ⟨_,i,e,_⟩ := (compiled_iff ..).mp h
    cases congrArg Producer.report (no_false_absence i).1.symm |>.trans e
  · intro h
    obtain ⟨_,i,e,_⟩ := (compiled_iff ..).mp h
    cases congrArg Producer.report (no_false_absence i).2.symm |>.trans e

/-- For a fixed schedule the first value is determined. Allowing
either branch to run first gives two different possible bags. -/
theorem possible_bags :
    tasks.Ends .either test {true} ∧ tasks.Ends .either test {false} ∧
    ¬tasks.Ends .written test {false} := by
  let ρ := Reported (Definition.step tasks .either)
  have bothOrders : ρ both (.done [true,false]) ∧ ρ both (.done [false,true]) := by
    unfold ρ
    rw [Definition.unfold_at tasks .either both]
    exact ⟨Or.inl ⟨[true],[false],Or.inr rfl,Or.inr rfl,rfl⟩,
      Or.inr ⟨rfl,[false],[true],Or.inr rfl,Or.inr rfl,rfl⟩⟩
  have one (x y : Bool) (h : ρ both (.done [x,y])) : tasks.Ends .either test {x} := by
    refine ⟨[x],?_,rfl⟩
    rw [Definition.unfold_at tasks .either test]
    exact Search.bind_done.mpr ⟨[x],⟨_,Or.inr h,rfl⟩,[x],[],Or.inr rfl,rfl,rfl⟩
  refine ⟨one _ _ bothOrders.1,one _ _ bothOrders.2,?_⟩
  intro wrong
  obtain ⟨xs,h,eq⟩ := (compile_iff ..).mpr wrong
  have found : code.runs .written test (.done [true]) :=
    (end_iff ..).mpr ⟨2,rfl⟩
  rw [unique_end code test h found] at eq
  simp at eq

theorem support_loses_copies :
    tasks.Ends .written few {true} ∧ tasks.Ends .written many {true,true} ∧
    (∀ a, a ∈ ({true} : Multiset Bool) ↔ a ∈ ({true,true} : Multiset Bool)) ∧
    ¬ tasks.Ends .written many {true} := by
  have hf : tasks.Ends .written few {true} := (compiled_iff ..).mpr ⟨[true],1,rfl,rfl⟩
  have hm : tasks.Ends .written many {true,true} := (compiled_iff ..).mpr ⟨[true,true],1,rfl,rfl⟩
  refine ⟨hf,hm,by simp,?_⟩
  intro wrong
  obtain ⟨xs,h,eq⟩ := (compile_iff ..).mpr wrong
  rw [unique_end code many h ((end_iff ..).mpr ⟨1,rfl⟩ : code.runs .written many (.done [true,true]))] at eq
  have count := congrArg Multiset.card eq
  simp at count

/-- Inlining can save a whole call without altering the answer. -/
theorem fewer_calls :
    run code 1 win = .stop ∧
    (run (code.inlineProgram (fun _ _ => true)) 1 win).report = .done [true] ∧
    (run code 2 win).report = .done [true] :=
  ⟨rfl,rfl,rfl⟩

/-- A forward simulation alone permits an extra successful branch. -/
theorem forward_only :
    (∀ v, v ∈ ([true] : List Bool) → v ∈ ([true,false] : List Bool)) ∧
    tasks.Ends .written few {true} ∧ tasks.Ends .written both {true,false} ∧
    ¬tasks.Ends .written few {true,false} := by
  refine ⟨by simp,support_loses_copies.1,(compiled_iff ..).mpr ⟨[true,false],1,rfl,rfl⟩,?_⟩
  intro wrong
  obtain ⟨xs,h,eq⟩ := (compile_iff ..).mpr wrong
  rw [unique_end code few h ((end_iff ..).mpr ⟨1,rfl⟩ : code.runs .written few (.done [true]))] at eq
  have count := congrArg Multiset.card eq
  simp at count

end Mettapedia.GSLT.Compilation.AnswerSearch.Controls
