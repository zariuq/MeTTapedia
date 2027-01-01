module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PatternFusion
public import Mettapedia.GSLT.Compilation.BottomUp.ChosenColumn

/-!
# Reordering pattern bindings without changing their meaning

A decision on a later column may encounter the second occurrence of
a variable first. Raw association lists need not be equal across the
two plans. The set of total assignments extending the final bindings
is independent of the order of the paired tests. It determines both
success and every individual lookup. The argument applies to the
pure structural matcher and includes incoming lexical bindings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (matchValue)
open AnswerSearch.PatternFusion
open ValuePatternLanguage

abbrev Test := Atom × Atom

def solve (initial : Subst) (pairs : List Test) :=
  matchValue.matchValues initial (pairs.map Prod.fst) (pairs.map Prod.snd)

def accepts (σ : Assignment) (e : Option Subst) :=
  ∃ final, e = some final ∧ Agrees σ final

theorem solve_iff (σ : Assignment) (initial : Subst) (pairs : List Test) :
    accepts σ (solve initial pairs) ↔
      Agrees σ initial ∧
        ∀ t ∈ pairs, (encode σ).applyTerm (pattern false t.1) = value t.2 := by
  induction pairs generalizing initial with
  | nil => simp [accepts, solve, matchValue.matchValues]
  | cons t ts ih =>
    have step : accepts σ (solve initial (t :: ts)) ↔
        ∃ next, matchValue initial t.1 t.2 = some next ∧ accepts σ (solve next ts) := by
      unfold accepts solve
      rw [List.map_cons, List.map_cons, matchValue.matchValues]
      cases matchValue initial t.1 t.2 <;> simp
    rw [step, List.forall_mem_cons]
    constructor
    · rintro ⟨mid, eq, ok⟩
      obtain ⟨agree, tail⟩ := (ih _).mp ok
      obtain ⟨base, head⟩ := (fits_iff initial t.1 t.2 σ).mp ⟨mid, eq, agree⟩
      exact ⟨base, head, tail⟩
    · rintro ⟨base, head, tail⟩
      obtain ⟨mid, eq, agree⟩ := (fits_iff initial t.1 t.2 σ).mpr ⟨base, head⟩
      exact ⟨mid, eq, (ih _).mpr ⟨agree, tail⟩⟩

def extend (e : Subst) (otherwise : Atom) : Assignment :=
  fun key => (e.lookup key.2).getD otherwise

theorem extended (e : Subst) (otherwise : Atom) : Agrees (extend e otherwise) e := by
  intro n a eq
  simp [extend, eq]

private theorem determined {e f : Subst} (same : ∀ σ, Agrees σ e → Agrees σ f)
    {n : String} {v : Atom} (hit : f.lookup n = some v) : e.lookup n = some v := by
  have force (a : Atom) := same _ (extended e a) n v hit
  cases h : e.lookup n with
  | some x => simpa [extend, h] using force x
  | none =>
    have a := force (.symbol "left")
    have b := force (.symbol "right")
    simp [extend, h] at a b
    exact (by simp : (Atom.symbol "left") ≠ .symbol "right") (a.trans b.symm) |>.elim

/-- Two failed rows or two successes with the same environment. -/
inductive Equivalent : Option Subst → Option Subst → Prop where
  | miss : Equivalent none none
  | hit {e f : Subst} : (∀ n, e.lookup n = f.lookup n) → Equivalent (some e) (some f)

theorem extensional {a b : Option Subst}
    (same : ∀ σ, accepts σ a ↔ accepts σ b) : Equivalent a b := by
  cases a with
  | none =>
    cases b with
    | none => exact .miss
    | some f =>
      obtain ⟨_, eq, _⟩ := (same _).mpr ⟨f, rfl, extended f (.symbol "x")⟩
      cases eq
  | some e =>
    obtain ⟨f, rfl, _⟩ := (same _).mp ⟨e, rfl, extended e (.symbol "x")⟩
    have both : ∀ σ, Agrees σ e ↔ Agrees σ f := by simpa [accepts] using same
    refine .hit fun n => ?_
    cases eq : f.lookup n with
    | some x => exact determined (fun σ => (both σ).mp) eq
    | none =>
      cases left : e.lookup n with
      | none => rfl
      | some x =>
        have wrong := determined (fun σ => (both σ).mpr) left
        rw [eq] at wrong
        cases wrong

theorem exchange (initial : Subst) {xs ys : List Test} (order : xs.Perm ys) :
    Equivalent (solve initial xs) (solve initial ys) := by
  apply extensional
  intro σ
  simp only [solve_iff, order.mem_iff]

theorem promote_perm {X : Type} (i : ℕ) (xs : List X) : (promote i xs).Perm xs := by
  induction i generalizing xs with
  | zero => exact List.Perm.refl _
  | succ i ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      rw [promote]
      refine List.Perm.trans ?_ ((ih xs).cons x)
      cases promote i xs with
      | nil => exact List.Perm.refl _
      | cons => exact List.Perm.swap _ _ _

theorem later_first (initial : Subst) (i : ℕ) (tests : List Test) :
    Equivalent (solve initial (promote i tests)) (solve initial tests) :=
  exchange initial (promote_perm i tests)

/-- Opening the list field also respects a repeated variable in the
rest of this row. -/
theorem decompose (e : Subst) (p ps x : Atom) (xs : List Atom) (rest : List Test) :
    solve e ((.expression [.symbol "cons", p, ps], .expression (x :: xs)) :: rest) =
      solve e ((p, x) :: (ps, .expression xs) :: rest) := by
  simp only [solve, List.map_cons, matchValue.matchValues, matchValue, Option.bind_eq_bind,
    Option.bind_assoc]

end Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa
