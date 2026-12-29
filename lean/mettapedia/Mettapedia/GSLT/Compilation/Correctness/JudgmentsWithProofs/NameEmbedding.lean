module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesAsVariables

/-!
# Changing the set of available declaration names

A local library can be embedded in a larger name space without
replacing binders by global symbols. Reading a closed term after that
embedding is reading it once with the composite assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NameEmbedding

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act act_act)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Local unit empty)
open ParametricSource (ParameterTerms)

variable {H : Sorts} {cs : Schemes H Constructor} {V K L : Type} {name : ClosedSort H}

abbrev Names (cs : Schemes H Constructor) (name : ClosedSort H) (K V : Type) :=
  constants cs (fun _ : K => name) V

abbrev image (f : K → L) :
    OpenAssignment (Names cs name K V).arity (Names cs name L V).arity [] :=
  fun i => constant (f i)

variable {s : Ty H V} {Ω : List (Ty H V)} {B : Frame (Constructor.signature cs V)}

abbrev change (f : K → L) (t : Term (ParameterTerms cs (Names cs name K V)) [] s) :
    Term (ParameterTerms cs (Names cs name L V)) [] s :=
  termIn (image f) t

theorem composite (f : K → L) (θ : OpenAssignment (Names cs name L V).arity B.arity Ω)
    (κ : Local B [] Ω) (t : Term (ParameterTerms cs (Names cs name K V)) [] s) :
    act θ (unit B) κ (change f t) =
      termIn (F := Names cs name K V) (G := B) (fun i => θ (f i)) t := by
  refine (act_act θ (unit B) κ (image f) (δ := unit _) (empty _) (μ := unit B)
    (bind_unit _) (bind_unit _) t).trans ?_
  refine congrArg₂ (fun (η : OpenAssignment (Names cs name K V).arity B.arity Ω) κ' =>
    act η (unit B) κ' t) ?_ (funext fun _ => funext fun v => nomatch v)
  funext i
  refine (congrArg (fun ρ => act θ ρ κ (image f i)) (weakenSub_nil (unit B))).trans ?_
  rw [image,act_constant]
  exact bind_id _

variable [DecidableEq K] [DecidableEq L]

/-- Every variable absent from the source stays absent. Names outside
the image are fresh independently of the size of the original set. -/
theorem fresh (f : K → L) (one : Function.Injective f)
    (t : Term (ParameterTerms cs (Names cs name K V)) [] s) {d : L}
    (unused : ∀ i, f i = d → New i t) : New d (change f t) := by
  let G := Names cs name L V
  change act (asVariable d) (unit G) (empty G) (change f t) = weaken (change f t)
  rw [composite,weaken_eq_act (unit G),composite]
  by_cases hit : ∃ i, f i = d
  · obtain ⟨i,rfl⟩ := hit
    exact (unused i rfl).read_eq fun j ne => asVariable_other (fun eq => ne (one eq))
  · exact congrArg (fun (θ : OpenAssignment (Names cs name K V).arity G.arity [name.at V]) =>
      termIn (G := G) θ t) (funext fun i => asVariable_other (fun eq => hit ⟨i,eq⟩))

theorem scoped_map (f : K → L) (one : Function.Injective f)
    (t : Term (ParameterTerms cs (Names cs name K V)) [] s) {past : List K}
    (scopedTo : ∀ i, i ∉ past → New i t) :
    ∀ j, j ∉ past.map f → New j (change f t) := by
  intro j missed
  exact fresh f one t fun i eq => scopedTo i (fun used => missed (List.mem_map.mpr ⟨i,used,eq⟩))

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NameEmbedding
