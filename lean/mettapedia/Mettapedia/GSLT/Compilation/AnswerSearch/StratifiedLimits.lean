module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedJoin

/-!
# Where guarded composition stops working

These examples separate stratified leastness from unconditional
leastness, detection of open operands from actual determination, and
a completed open query from a successful instance of its negation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Limits

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open EagerDFS
open Hosting.Premises.CallReturn (Answers)

/-- A single rule, `false ← not true`. -/
def fallback : Definition Bool Unit
  | false => .absent true (.give ())
  | true => .fail

theorem stratified : Ranked fallback (fun q => if q then 0 else 1) := by
  rintro (_|_)
  · exact .absent (by decide : 0 < 1) .give
  · exact .fail

def Closed (M : Answers Bool Unit) :=
  ∀ q v, fires M M (fallback q) v → M q v

/-- Two closed interpretations with empty intersection. The empty
interpretation enables the rule, hence cannot be least. -/
theorem no_global_least : ¬∃ M, Closed M ∧ ∀ N, Closed N → M ≤ N := by
  rintro ⟨M,closed,least⟩
  have left : Closed (fun q _ => q = true) := by
    rintro (_|_) _ h
    · exact (h.1 ⟨(),rfl⟩).elim
    · rfl
  have right : Closed (fun q _ => q = false) := by
    rintro (_|_) _ h
    · rfl
    · cases h
  have none : ¬∃ x, M true x := by
    rintro ⟨x,h⟩
    exact Bool.noConfusion (show true = false from least _ right _ _ h)
  exact Bool.noConfusion (show false = true from least _ left _ _ (closed false () ⟨none,rfl⟩))

open Schema

def denies (p : Bool) : List (Rule Bool) :=
  [⟨p,.var "x",.absent (!p) (.var "x") (.answer (.symbol "yes"))⟩]

theorem separately_checked (p : Bool) :
    Checked (denies p) (fun x => if x = p then 1 else 0) := by
  cases p <;> exact ⟨by decide,by simp [levels,denies,Body.dependencies]⟩

/-- Each component is safe, each has its own stratification and
their heads are disjoint. They have no common ranking. -/
theorem disagreeing_ranks :
    avoids (denies true) (fun h => h ∈ heads (denies false)) ∧
    ¬∃ level, levels (denies false ++ denies true) level := by
  refine ⟨by simp [avoids,heads,denies],?_⟩
  rintro ⟨level,h⟩
  simp [levels,denies,Body.dependencies] at h
  omega

/-- A negative call cannot introduce `y`. Even a syntactically
positive rule with an unbound result loses its ground instances. -/
theorem unchecked_output :
    safe [⟨true,.var "x",.absent false (.var "y") (.answer (.var "x"))⟩] = false ∧
    let bad : Body Bool := .answer (.var "y")
    bad.safe ["x"] = false ∧
    ∀ A N, (∃ σ, bad.holds A N σ (.symbol "answer")) ∧
      ¬fires A N (bad.emit []) (.symbol "answer") := by
  refine ⟨by decide,by decide,?_⟩
  intro A N
  refine ⟨⟨OpenAnswers.assign "answer",?_⟩,fun h => by cases h⟩
  simp [Body.holds,Destination.read,Destination.encode,Destination.decode,OpenAnswers.assign]

open OpenAnswers
open Unifying (unify resolve)

/-- Unification has already bound the formal in both cases. The
variable guard can be moved before the next equation only in the
second case, once the outer constructor is fixed. -/
theorem alias_negative :
    ∃ b c, unify [] (.var "formal") (.var "actual") = .ok b ∧
      unify b (.var "actual") (.expression [.var "inner"]) = .ok c ∧
      b.lookup "formal" = some (.var "actual") ∧
      ¬Guard.Invariant (fun v => ¬ Guard.heIsVar v) (resolve b (.var "formal")) ∧
      Guard.Invariant (fun v => ¬ Guard.heIsVar v) (resolve c (.var "formal")) ∧
      ¬Determined c (.var "formal") := by
  let b : Subst := [("formal",.var "actual")]
  let c : Subst := [("actual",.expression [.var "inner"]),("formal",.expression [.var "inner"])]
  have first : unify [] (.var "formal") (.var "actual") = .ok b := rfl
  have second : unify b (.var "actual") (.expression [.var "inner"]) = .ok c := rfl
  have good := (Unifying.unifyTerms_sound _ _ _ _ _ empty_valid first).1
  have ok := (Unifying.unifyTerms_sound _ _ _ _ _ good second).1
  refine ⟨b,c,first,second,rfl,?_⟩
  rw [Guard.not_variable_iff,Guard.not_variable_iff,determined_iff ok]
  decide +kernel

open OpenAnswers.Controls

/-- An empty substitution with three symbolic answers. Every one
is incompatible with the caller's later choice of green. -/
theorem absence_not_uniform :
    ¬Guard.Uniform [] (fun σ => ¬ Proves system σ (.pick "x")) := by
  have done : (compile search).Returns .written (.pick "x",[]) ↑[red,red,blue] :=
    ⟨_,pick,rfl⟩
  have empty : Satisfies (assign "green") [] := by intro pair h; cases h
  have none : ¬Proves system (assign "green") (.pick "x") := by
    intro yes
    obtain ⟨z,mem,sat⟩ := (models checked empty_valid done _).mp ⟨empty,yes⟩
    rw [Multiset.mem_coe] at mem
    rw [← agrees_iff] at sat
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact (by decide +kernel : ¬ _ = true) sat
  intro stable
  have zero := ((Guard.open_absence_iff checked empty_valid done).mpr stable _ empty).mpr none
  exact (by decide : ([red,red,blue] : Multiset Subst) ≠ 0) zero

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Limits
