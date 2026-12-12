module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagProfiles
public import Mettapedia.Logic.LP.TermEquality

/-! # Exact relative variants without enumerating root permutations
Cache a list of compatible target names for each source name. At a search
prefix, mark *all* aligned names together and reject incompatible bags.
At a leaf, validate the actual whole-bag renaming. Neither matching unary
profiles nor matching a hash is an acceptance certificate. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagAlignment
open Mettapedia.Logic.LP UnificationRenaming NameAlignment OpenBagVariants OpenBagProfiles
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
abbrev Job (V : Type) := V × List V

def jobs (F : Finset σ.vars) (xs ys : List (Term σ)) : List (Job σ.vars) :=
  let targets := (names F ys).map fun y => (y,incidence F ys y)
  (names F xs).map fun x =>
    let shape := incidence F xs x
    (x,(targets.filter (fun t => decide (shape.Perm t.2))).map Prod.fst)

theorem job_domain (F : Finset σ.vars) (xs ys : List (Term σ)) :
    (jobs F xs ys).map Prod.fst = names F xs := by simp [jobs,List.map_map,Function.comp_def]

theorem job_candidates {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) {j : Job σ.vars} (m : j ∈ jobs F xs ys) : e j.1 ∈ j.2 := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  have avail := (names_transport h).mem_iff.mp (List.mem_map_of_mem (f := e) mem)
  apply List.mem_map.mpr
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map_of_mem (f := fun y => (y,incidence F ys y)) avail,
    decide_eq_true (incidence_transport h x)⟩,rfl⟩

def finish (F : Finset σ.vars) (xs ys : List (Term σ)) (as_ bs : List σ.vars) :
    Option (Word σ.vars) := do
  let ms ← align F as_ bs
  if (xs.map (rename (perm ms))).Perm ys then some ms else none

private theorem finish_sound {F : Finset σ.vars} {xs ys : List (Term σ)} {as_ bs : List σ.vars} {ms}
    (ok : finish F xs ys as_ bs = some ms) : Transports F xs ys (perm ms) := by
  obtain ⟨moves,got,good⟩ := Option.bind_eq_some_iff.mp ok
  split at good
  · cases good; exact ⟨(NameAlignment.sound _ _ _ got).2,‹_›⟩
  · contradiction

private theorem finish_complete {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) (as_ bs : List σ.vars) (same : as_.map e = bs)
    (all : ∀ v ∈ names F xs, v ∈ as_) : (finish F xs ys as_ bs).isSome := by
  obtain ⟨ms,got⟩ := Option.isSome_iff_exists.mp (NameAlignment.complete F as_ bs e same h.1)
  obtain ⟨word,fixed⟩ := NameAlignment.sound F as_ bs got
  have agree := List.map_inj_left.mp (word.trans same.symm)
  have terms : xs.map (rename (perm ms)) = xs.map (rename e) := by
    apply List.map_congr_left; intro t mem
    apply Subst.applyTerm_congr; intro v used_
    apply congrArg Term.var
    by_cases public_ : v ∈ F
    · exact (fixed v public_).trans (h.1 v public_).symm
    · exact agree v (all v ((mem_names ..).mpr ⟨⟨t,mem,used_⟩,public_⟩))
  have entire : (xs.map (rename (perm ms))).Perm ys := terms ▸ h.2
  simp [finish,got,entire]

/-- Short-circuiting enumerator. It returns a replayable renaming;
nothing in this routine changes a caller or a stored term. -/
def visit (F : Finset σ.vars) (xs ys : List (Term σ)) (as_ bs : List σ.vars) :
    List (Job σ.vars) → Option (Word σ.vars)
  | [] => finish F xs ys as_ bs
  | (x,candidates)::more => candidates.findSome? fun y =>
    if decide (x ∈ as_) == decide (y ∈ bs) ∧ (view F (x::as_) xs).Perm (view F (y::bs) ys) then
      visit F xs ys (x::as_) (y::bs) more else none

theorem visit_sound {F : Finset σ.vars} {xs ys : List (Term σ)} (as_ bs : List σ.vars)
    (todo : List (Job σ.vars)) {ms} (ok : visit F xs ys as_ bs todo = some ms) :
    Transports F xs ys (perm ms) := by
  induction todo generalizing as_ bs with
  | nil => exact finish_sound ok
  | cons j todo ih =>
    obtain ⟨y,_,hit⟩ := List.exists_of_findSome?_eq_some ok
    split at hit
    · exact ih _ _ hit
    · contradiction

theorem visit_complete {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) (as_ bs : List σ.vars) (todo : List (Job σ.vars))
    (same : as_.map e = bs) (all : ∀ v ∈ names F xs, v ∈ as_ ∨ v ∈ todo.map Prod.fst)
    (available : ∀ j ∈ todo, e j.1 ∈ j.2) : (visit F xs ys as_ bs todo).isSome := by
  induction todo generalizing as_ bs with
  | nil => exact finish_complete h as_ bs same (by simpa using all)
  | cons j more ih =>
    obtain ⟨x,options⟩ := j
    rw [visit,List.findSome?_isSome_iff]
    refine ⟨e x,available _ (.head _),?_⟩
    have ext_ : (x::as_).map e = e x::bs := by simp [same]
    have prior : (e x ∈ bs) ↔ x ∈ as_ := by rw [← same]; simp
    have pass_ := view_transport h ext_
    simp only [prior,beq_self_eq_true,true_and,pass_,ite_true]
    apply ih (x::as_) (e x::bs) ext_ _ (fun j m => available j (.tail _ m))
    intro v member
    rcases all v member with old | later
    · exact Or.inl (.tail _ old)
    · rcases List.mem_cons.mp later with rfl | m
      · exact Or.inl (.head _)
      · exact Or.inr m

def solve (F : Finset σ.vars) (xs ys : List (Term σ)) : Option (Word σ.vars) :=
  if !(decide ((xs.filter closed).Perm (ys.filter closed))) then none else
    let l := xs.filter (fun t => !closed t)
    let r := ys.filter (fun t => !closed t)
    match ProtectedTermVariants.align F l r with
    | some ms => some ms
    | none => visit F l r [] [] (jobs F l r)

theorem sound (F : Finset σ.vars) (xs ys : List (Term σ)) {ms}
    (ok : solve F xs ys = some ms) : Transports F xs ys (perm ms) := by
  apply (split_closed ..).mpr
  unfold solve at ok; split at ok
  · contradiction
  · rename_i rigid
    refine ⟨by simpa using rigid,?_⟩
    dsimp only at ok
    split at ok
    · rename_i moves hit
      cases ok
      obtain ⟨eq,fixed⟩ := ProtectedTermVariants.sound _ _ _ hit
      exact ⟨fixed,eq ▸ List.Perm.refl _⟩
    · exact visit_sound _ _ _ ok

theorem exact (F : Finset σ.vars) (xs ys : List (Term σ)) :
    (solve F xs ys).isSome = true ↔ Same F xs ys := by
  constructor
  · intro yes; obtain ⟨ms,found⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,sound F xs ys found⟩
  · rintro ⟨e,h⟩
    obtain ⟨rigid,open_⟩ := (split_closed ..).mp h
    simp only [solve,rigid,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
    split
    · rfl
    · apply visit_complete open_ [] [] _ rfl
      · simp [job_domain]
      · intro j m; exact job_candidates open_ m

theorem agrees (F : Finset σ.vars) (xs ys : List (Term σ)) :
    (solve F xs ys).isSome = (reference F xs ys).isSome := Bool.eq_iff_iff.mpr ((exact ..).trans (reference_exact ..).symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagAlignment
