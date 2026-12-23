module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineRecurrence

/-!
# Compactness through simultaneous growth of demands and permissions

Suppose each fixed input at the union has finitely many allowed
complete replies. If arbitrarily late stages have a single causal
implementation, then the union does too. No consistency among the
stage implementations is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Directed

open Prefixes.Growth (Together limit)
universe v
variable {I : Type v} [Nonempty I] {D : I → RelationAt A B}
  (joint : Together D) (finite : FiniteReplies (limit D))

theorem starting {R : RelationAt A B} (h : ∃ u : Controller A B f, Selects R u) :
    Ready R (admitted R f) f [] [] := by
  obtain ⟨u,ok⟩ := h
  have yes := visible_step ok.invariant (reached_nil u)
  exact yes.enlarge (by
    rintro p q ⟨rs,⟨t,run⟩,seg⟩
    exact ⟨u,ok,(realizes ..).mpr ⟨_,_,run,seg⟩⟩)

include joint finite

theorem advance {xs ys} (h : Often D (fun i => Ready (D i) (admitted (D i) f) f xs ys)) :
    Ready (limit D) (recurring D f) f xs ys := by
  rintro e ⟨s,t,⟨k,need⟩,pre⟩
  have response (i : I) :
      ∃ j, Below D i j ∧ ∃ b : Output f e, ∃ p q, admitted (D j) f p q ∧
        word p.block.val = xs ++ [e.val] ∧ word q.block.val = ys ++ word b.val := by
    obtain ⟨j,ij,kj,ok⟩ := meet joint h i k
    exact ⟨j,ij,ok e ⟨s,t,kj _ _ need,pre⟩⟩
  obtain ⟨_,_,_,p,_,_,hp,_⟩ := response k
  obtain ⟨l,covers⟩ := finite p
  let possible := fun q : History B => ∃ b : Output f e, word q.block.val = ys ++ word b.val
  let P := fun i q => admitted (D i) f p q ∧ possible q
  have repeated : Often D (fun i => ∃ q ∈ l, P i q) := by
    intro i
    obtain ⟨j,ij,b,x,y,yes,same,words⟩ := response i
    have eq := same_history x p (same.trans hp.symm)
    subst x
    exact ⟨j,ij,y,covers y ⟨j,(future _ _).allowed _ _ yes⟩,yes,b,words⟩
  obtain ⟨q,_,again⟩ := one_recurs joint l P repeated
  obtain ⟨_,_,_,b,words⟩ := again k
  refine ⟨b,p,q,?_,hp,words⟩
  intro i
  obtain ⟨j,ij,ok,_⟩ := again i
  exact ⟨j,ij,ok⟩

theorem closed : Closed (limit D) (recurring D f) f where
  allowed p q := recurring_allowed D f
  forward p q repeated := by
    apply advance joint finite
    intro i
    obtain ⟨j,ij,ok⟩ := repeated i
    exact ⟨j,ij,(future _ _).forward _ _ ok⟩

theorem start (often : Often D (fun i => ∃ u : Controller A B f, Selects (D i) u)) :
    Ready (limit D) (recurring D f) f [] [] := by
  apply advance joint finite
  intro i
  obtain ⟨j,ij,h⟩ := often i
  exact ⟨j,ij,starting h⟩

theorem exists_at_limit
    (often : Often D (fun i => ∃ u : Controller A B f, Selects (D i) u)) :
    ∃ u : Controller A B f, Selects (limit D) u :=
  (closed_iff ..).mpr ⟨_,closed joint finite,start joint finite often⟩

end Directed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
