module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedModel
public import Mettapedia.GSLT.Compilation.AnswerSearch.ObservedDerivations

/-!
# Completed searches and locally stratified models

A completed run reads exactly the support of the stable model.
This does not require successful searches to be single-valued, or
other questions in the same stratum to terminate. The original
counting theorem then identifies the multiplicity over that support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified

open Hosting.Premises.CallReturn (Answers)

universe u
variable {Q V : Type u} {D : Definition Q V} {level : Q → Nat} {o : Order}
    {M : Answers Q V} {ρ : Replies Q V}

private theorem series_members {f : V → Search V} {F : V → V → Prop}
    (exactBranch : ∀ a xs, f a (.done xs) → ∀ v, v ∈ xs ↔ F a v)
    {xs ys : List V} (run : Search.series f (Search.exactList []) xs (.done ys))
    (v : V) : v ∈ ys ↔ ∃ a ∈ xs, F a v := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := Report.done.inj run
    simp
  | cons a xs ih =>
    obtain ⟨front,more,first,tail,rfl⟩ := run
    rw [List.mem_append,exactBranch _ _ first v,ih tail]
    constructor
    · rintro (yes|⟨b,mem,yes⟩)
      · exact ⟨a,.head _,yes⟩
      · exact ⟨b,.tail _ mem,yes⟩
    · rintro ⟨b,mem,yes⟩
      rcases List.mem_cons.mp mem with rfl|old
      · exact Or.inl yes
      · exact Or.inr ⟨_,old,yes⟩

private theorem answered {q : Q} {xs : List V} (h : Search.start (ρ q) (.done xs)) :
    ρ q (.done xs) := h.resolve_left (by simp)

theorem Reads.members {pos neg : Q → Prop} {c : Clause Q V} (ok : Reads pos neg c)
    (calls : ∀ q xs, ρ q (.done xs) → ∀ v, v ∈ xs ↔ M q v)
    {xs : List V} (run : c.read o ρ (.done xs)) (v : V) :
    v ∈ xs ↔ fires M M c v := by
  induction ok generalizing xs v with
  | fail =>
    obtain rfl : xs = [] := Report.done.inj (run.resolve_left (by simp))
    simp [fires]
  | @give x =>
    obtain rfl : xs = [x] := Report.done.inj (run.resolve_left (by simp))
    simp [fires,eq_comm]
  | alt _ _ left right =>
    rcases run with ⟨as,bs,l,r,rfl⟩|⟨_,bs,as,r,l,rfl⟩
    · exact List.mem_append.trans (or_congr (left l _) (right r _))
    · exact List.mem_append.trans ((or_congr (right r _) (left l _)).trans or_comm)
  | @use q k _ _ more =>
    obtain ⟨args,h,feed⟩ := Search.bind_done.mp run
    have rows := calls q args (answered h)
    rw [series_members (F := fun a => fires M M (k a)) (fun a _ r => more a r) feed,fires]
    exact exists_congr fun a => and_congr_left' (rows a)
  | @absent q a _ _ next =>
    rcases run with ⟨h,body⟩|⟨x,ys,h,e⟩|⟨_,bad⟩
    · have none : ¬∃ x, M q x := by
        rintro ⟨x,yes⟩
        exact List.not_mem_nil ((calls _ _ (answered h) x).mpr yes)
      rw [fires,and_iff_right none]
      exact next body _
    · obtain rfl : xs = [] := Report.done.inj e
      have someAnswer : ∃ x, M q x := ⟨x,(calls _ _ (answered h) x).mp (.head _)⟩
      simp [fires,someAnswer]
    · cases bad

/-- An end marker witnesses the whole support. Partial reports have
no such conclusion, even if they already carry several answers. -/
theorem Ranked.completed (ranked : Ranked D level) {q : Q} {xs : List V}
    (done : Reported (D.step o) q (.done xs)) (v : V) :
    v ∈ xs ↔ model D level q v := by
  let exactAt : Replies Q V := fun i r =>
    ∀ ys, r = .done ys → ∀ a, a ∈ ys ↔ model D level i a
  have sound : Reported (D.step o) ≤ exactAt := by
    refine Reported.least (fun _ _ h => by cases h) ?_
    intro answers earlier i r step ys eq a
    subst r
    rw [ranked.stable.fires_iff]
    exact (ranked i).members (ρ := answers)
      (fun j zs h => earlier j _ h zs rfl) step a
  exact sound q _ done xs rfl v

theorem Ranked.compiled (ranked : Ranked D level) {q : Q} {b : Multiset V}
    (done : (compile D).Returns o q b) (v : V) :
    v ∈ b ↔ model D level q v := by
  obtain ⟨xs,run,rfl⟩ := (compile_iff ..).mp done
  exact ranked.completed run v

theorem Ranked.absence (ranked : Ranked D level) {q : Q} {b : Multiset V}
    (done : (compile D).Returns o q b) :
    b = 0 ↔ ¬ ∃ v, model D level q v := by
  constructor
  · rintro rfl ⟨v,h⟩
    cases (ranked.compiled done v).mpr h
  · intro no
    by_contra nonempty
    obtain ⟨v,h⟩ := Multiset.exists_mem_of_ne_zero nonempty
    exact no ⟨_,(ranked.compiled done v).mp h⟩

/-- Equal answers may have several distinct derivation histories. -/
theorem Ranked.occurrences [DecidableEq V] (ranked : Ranked D level)
    {q : Q} {b : Multiset V} (done : (compile D).Returns .written q b) (v : V) :
    let proves := DerivesUsing D (Reported (D.step .written)) (D q) v
    (model D level q v ↔ ∃ t, proves t) ∧ Finite {t // proves t} ∧
      b.count v = Nat.card {t // proves t} := by
  obtain ⟨fin,count,support⟩ := count_observed D q done v
  exact ⟨(ranked.compiled done _).symm.trans support,fin,count⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified
