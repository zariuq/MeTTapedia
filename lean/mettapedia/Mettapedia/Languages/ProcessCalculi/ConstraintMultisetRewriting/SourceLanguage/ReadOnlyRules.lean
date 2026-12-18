module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ReadOnlyDerivations

/-!
# Read-only rules for local continuations

Build an answer derivation back from the final frame. Dereferencing
requires a principal solution and agreement on the reflected program;
a query requires a determined address. Neither a stuck run nor an
unmatched call is silently discarded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ReadOnlyDerivations

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit FrameLaws PositionSystems

variable {D : Discipline MSig [] ()} {Q : Program mkeys [] () D.Ty} {supply : ℕ → MClosed}
  {w : W} {p : Bag} {r : ℕ} {K : List (Constraint mkeys [] ())}
  {t x v : MData} {c k : Comp mkeys [] () D.Ty} {s : List ℕ}
  {fs : List (Frame mkeys [] () D.Ty)} {ps : List (MData × Comp mkeys [] () D.Ty)}

theorem ret (d : Derives D Q supply r w ⟨K,.value t,fs,ps⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.eval (.ret t),fs,ps⟩ p := by
  apply single (show Solvable K from d.live)
  intro u h
  refine ⟨u,_,⟨Move.ret _ _ _ _ _,?_⟩,.refl u,d.stable h⟩
  intro _ _ moved
  cases moved; exact ⟨rfl,rfl⟩

theorem start (d : Derives D Q supply r w ⟨K,.eval c,.bindTo s x k :: fs,ps⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.eval (.let_ s x c k),fs,ps⟩ p := by
  apply single (show Solvable K from d.live)
  intro u h
  refine ⟨u,_,⟨Move.letStart _ _ _ _ _ _ _ _,?_⟩,.refl u,d.stable h⟩
  intro _ _ moved
  cases moved; exact ⟨rfl,rfl⟩

theorem bindValue (live : Solvable K) (d : ∀ u, Later w u →
    Derives D Q supply r u.fresh ⟨K ++ [(instantiate (openAt mkeys s u.scope) x,v)],
      .eval (k.inst (openAt mkeys s u.scope)),fs,ps⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.value v,.bindTo s x k :: fs,ps⟩ p := by
  apply single live
  intro u h
  refine ⟨u.fresh,_,⟨Move.letBind _ _ _ _ _ _ _ _,?_⟩,.fresh u,d u h⟩
  intro _ _ moved
  cases moved; exact ⟨rfl,rfl⟩

theorem suspend (live : Solvable K) (d : ∀ u, Later w u →
    Derives D Q supply r u.fresh ⟨K,.eval (k.inst (openAt mkeys s u.scope)),fs,
      (instantiate (openAt mkeys s u.scope) x,c) :: ps⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.eval (.delay s x c k),fs,ps⟩ p := by
  apply single live
  intro u h
  refine ⟨u.fresh,_,⟨Move.delay _ _ _ _ _ _ _ _,?_⟩,.fresh u,d u h⟩
  intro _ _ moved
  cases moved; exact ⟨rfl,rfl⟩

theorem remember (live : Solvable K) (d : Derives D Q supply r w ⟨K ++ [(x,v)],.value v,fs,ps⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.value v,.memo x :: fs,ps⟩ p := by
  apply single live
  intro u h
  refine ⟨u,_,⟨Move.memo _ _ _ _ _ _,?_⟩,.refl u,d.stable h⟩
  intro _ _ moved
  cases moved; exact ⟨rfl,rfl⟩

theorem cached (d : Derives D Q supply r w ⟨K,.value x,fs,[]⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.eval (.force x),fs,[]⟩ p := by
  apply single (show Solvable K from d.live)
  intro u h
  refine ⟨u,_,⟨Move.forceDone _ _ _ _ _ (by simp),?_⟩,.refl u,d.stable h⟩
  intro _ _ moved
  rcases force_inv moved with known|⟨_,_,_,_,bad,_⟩
  · exact known
  simp at bad

theorem demand (d : Derives D Q supply r w ⟨K,.eval c,.memo x :: fs,[]⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.eval (.force x),fs,[(x,c)]⟩ p := by
  apply single (show Solvable K from d.live)
  intro u h
  refine ⟨u,_,⟨Move.forcePending _ _ _ x c _ [] [] (fun _ _ _ => rfl),?_⟩,.refl u,d.stable h⟩
  intro _ _ moved
  generalize hp : [(x,c)] = pending at moved
  cases moved with
  | forcePending _ _ _ _ _ before after _ =>
    cases before <;> simp at hp
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hp
    exact ⟨rfl,rfl⟩
  | forceDone _ _ _ _ no =>
    subst pending
    exact (no (x,c) (List.mem_singleton_self _) (fun _ _ _ => rfl)).elim

/-- The selected code must agree for *all* principal solutions.
Solvability alone cannot supply an execution of a reflective call. -/
theorem reflect (poss : ∃ θ, Principal K θ)
    (decided : ∀ θ, Principal K θ → Q.reflect (instantiate θ t) = c)
    (d : Derives D Q supply r w ⟨K,.eval c,fs,ps⟩ p) :
    Derives D Q supply (r+1) w ⟨K,.eval (.run t),fs,ps⟩ p := by
  obtain ⟨θ,hθ⟩ := poss
  apply single (show Solvable K from d.live)
  intro u h
  refine ⟨u,⟨K,.eval c,fs,ps⟩,⟨?_,?_⟩,.refl u,d.stable h⟩
  · rw [← decided θ hθ]
    exact .run _ _ _ _ _ _ hθ
  intro _ _ moved
  cases moved with
  | run _ _ _ _ ρ hρ => rw [decided ρ hρ]; exact ⟨rfl,rfl⟩

/-- Every equation other than the chosen one must be ruled out. -/
theorem call (live : Solvable K)
    (dispatchAt : ∀ u, Later w u →
      (∃ e ∈ Q.equations, Solvable (K ++ [(instantiate (copyAt mkeys u.scope) e.lhs,t)])) ∧
      ∃ child dead,
        ((Q.equations.map (callBranch D u.scope K t fs ps) : List _) : Multiset (B D)) =
          child ::ₘ dead ∧ Derives D Q supply r u.fresh child p ∧
        ∀ d ∈ dead, ¬ Solvable d.store) :
    Derives D Q supply (r+1) w ⟨K,.eval (.apply t),fs,ps⟩ p := by
  apply dispatch live
  intro u h
  obtain ⟨found,child,dead,eq,next,bad⟩ := dispatchAt u h
  refine ⟨u.fresh,child,dead,?_,.fresh u,next,bad⟩
  rw [← eq]
  refine ⟨.apply _ _ _ _ _ found,?_⟩
  intro _ _ moved
  cases moved with
  | apply => exact ⟨rfl,rfl⟩
  | unmatched _ _ _ _ none =>
    obtain ⟨e,mem,ok⟩ := found
    exact (none e mem ok).elim

/-- A query over the declared address. No uniqueness, disjointness
or non-emptiness is assumed of the rows. -/
theorem query {α : Type*} (addr : MClosed) (input : List α)
    (row : α → Row mkeys [] ()) (bag : α → Bag)
    (addressed : Determines K t addr)
    (held : w.spaces addr = (↑(input.map row) : Multiset _))
    (each : ∀ u, Later w u → ∀ i ∈ input, Derives D Q supply r u.fresh
      ⟨K ++ rowUse u.scope (row i) x,.eval k,fs,ps⟩ (bag i)) :
    Derives D Q supply (r+1) w ⟨K,.eval (.query t x k),fs,ps⟩ (input.map bag).sum := by
  rw [Derives]
  refine ⟨addressed.1,fun u h => ?_⟩
  let child := fun i => (⟨K ++ rowUse u.scope (row i) x,.eval k,fs,ps⟩ : B D)
  obtain ⟨R,later⟩ := many input child bag (each u h)
  refine ⟨u.fresh,_,0,R,?_,.fresh u,later,by simp⟩
  rw [add_zero]
  have entered := Move.query (D := D) (P := Q) (supply := supply) u K t x k fs ps addr addressed
  rw [h.2,held,Multiset.map_coe,List.map_map] at entered
  refine ⟨entered,?_⟩
  intro _ _ moved
  cases moved with
  | query _ _ _ _ _ _ other det =>
    obtain ⟨_,target,σ,solved⟩ := addressed.1
    have eq := (det.2 target σ solved).symm.trans (addressed.2 target σ solved)
    obtain rfl := Rigid.include_injective _ _ _ eq
    rw [h.2,held,Multiset.map_coe,List.map_map]
    exact ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ReadOnlyDerivations
