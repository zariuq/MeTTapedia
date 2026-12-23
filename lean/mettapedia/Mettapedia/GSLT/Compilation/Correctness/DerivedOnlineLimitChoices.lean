module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLimitService

/-!
# Which late outcomes can we keep?

If a particular pair occurs arbitrarily late, so does one complete
segmentation into blocks. At a limit with finite replies the very same
cuts can be retained by an interpreter covering every input there.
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

include joint in
/-- Each pair of finite proof histories has only finitely many
segmentations. Some one segmentation of a recurring pair must itself
recur, even when the policy allows infinitely many different replies. -/
theorem witness {p q} (h : recurring D f p q) :
    ∃ rs : List (Row f), Segments p q rs ∧
      Often D (fun i => Licensed (admitted (D i) f) rs) := by
  let P := fun i (rs : List (Row f)) => Licensed (admitted (D i) f) rs
  have somePlan : Often D (fun i => ∃ rs ∈ plans f p q, P i rs) := by
    intro i
    obtain ⟨j,later,yes⟩ := h i
    obtain ⟨rs,allowed,ok⟩ := past (D j) f p q yes
    exact ⟨j,later,rs,(Prefixes.plan_iff ..).mpr ok,allowed⟩
  obtain ⟨rs,plan,again⟩ := one_recurs joint _ P somePlan
  exact ⟨rs,(Prefixes.plan_iff ..).mp plan,again⟩

include joint in
theorem lawful : Segmented (recurring D f) f := by
  intro p q h
  obtain ⟨rs,ok,recurs⟩ := witness joint h
  refine ⟨rs,?_,ok⟩
  intro piece smaller x y matchAt i
  obtain ⟨j,ij,stays⟩ := recurs i
  exact ⟨j,ij,stays _ smaller x y matchAt⟩

include joint finite

/-- Under finite response at the limit, an arbitrarily late certified
choice can be realized there with the same cuts. -/
theorem transport {p q} (h : recurring D f p q) :
    ∃ rs : List (Row f), Often D (fun i => Licensed (admitted (D i) f) rs) ∧
      Segments p q rs ∧
      ∃ u : Controller A B f, Selects (limit D) u ∧ u.image p = some q ∧
        ∃ m, Follows u u.initial rs m := by
  obtain ⟨rs,valid,again⟩ := witness joint h
  have licensed : Licensed (recurring D f) rs := by
    intro us pre a b parts i
    obtain ⟨j,ij,stays⟩ := again i
    exact ⟨j,ij,stays _ pre a b parts⟩
  have service : Often D (fun i => ∃ u : Controller A B f, Selects (D i) u) := by
    intro i
    obtain ⟨j,ij,u,ok,_⟩ := h i
    exact ⟨j,ij,u,ok⟩
  have h₀ := start joint finite service
  have choice := general f (recurring D f)
  exact ⟨rs,again,valid,_,choice.implements rs (closed joint finite) h₀,
    choice.exact valid licensed,rs,choice.follows valid licensed⟩

theorem included {p q} (h : recurring D f p q) : admitted (limit D) f p q := by
  obtain ⟨_,_,_,u,ok,hit,_⟩ := transport joint finite h
  exact ⟨u,ok,hit⟩

/-- The selected recurring pairs give an exact online presentation
of themselves. This keeps all recurring alternatives available. -/
theorem self : admitted (recurring D f) f = recurring D f := by
  apply (exact_past_future ..).mpr
  refine ⟨lawful joint,fun _ _ => id,?_⟩
  intro p q mem e d
  obtain ⟨a,b,ok,pre⟩ := d
  have big := recurring_allowed D f ok
  exact (closed joint finite).forward _ _ mem e ⟨a,b,big,pre⟩

end Directed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
