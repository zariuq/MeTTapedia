module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionReading

/-!
# Ordinary declarations in the joint reader

Every ordinary reading appears at the same selection, registry, ordered
inference positions and hypotheses. Each firing opens exactly the earlier
typing checks and judgment calls. With no computed premises the extra
operational goals add no new proofs of a predicate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open JudgmentTelescopes (Rule inferences headers)
open ModuleGrammar (Files Reader)
open DependentJudgments
open Guards (known known_at selected selected_at)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {files : Files Atom}

private theorem ordinary_rows {e : Entry} {ds : Signature} {rs : List Rule}
    {instructions : List (Inference ds)}
    (found : rs.mapM (inference e ds) = some instructions) :
    rs.filterMap (inference e ds) = instructions ∧
      rs.mapM (scheme e ds) = some (instructions.map Motion.ofInference) := by
  have paired := List.mapM_eq_some_iff_forall₂.mp found
  clear found
  induction paired with
  | nil => exact ⟨rfl,rfl⟩
  | cons ok _ ih =>
    simp only [List.filterMap_cons,List.mapM_cons,ok,ordinary_scheme ok,List.map_cons,
      ih.1,ih.2,bind,pure,Option.bind_some,and_self]

def ordinary (s : SharedJudgments.Selection files) (L : Language) : Program :=
  ⟨L,L.instructions.map Motion.ofInference,s.entry.literals⟩

/-- The selected graph and the installed declarations belong to a
single successful elaboration, including its locations at joins. -/
theorem included (s : SharedJudgments.Selection files) {L : Language}
    (ok : Shared.compile s.layout.target s.resolved = .ok L) :
    ∃ r : Reading files, r.toSelection = s ∧ r.program = ordinary s L := by
  unfold Shared.compile at ok
  obtain ⟨state,entered,remaining⟩ := bind_ok ok
  obtain ⟨e,installed,compiled⟩ := bind_ok remaining
  unfold atEntry at compiled
  split at compiled
  · rename_i ds declared
    split at compiled
    · rename_i instructions built
      obtain rfl := Except.ok.inj compiled
      let a : Assembly files := ⟨s,state,entered,e,installed,ds,declared⟩
      let views : List (Notation.ChoiceAt s.entry.literals) := a.rules.map fun r => (r,[])
      have src : views.map Prod.fst = inferences state.sections := by
        simp [views,a,Assembly.rules,Function.comp_def]
      obtain ⟨same,used⟩ := ordinary_rows built
      let r : Reading files :=
        ⟨a,views,Notation.written _ _ _,instructions.map Motion.ofInference,by rw [src]; exact used⟩
      refine ⟨r,rfl,?_⟩
      change Program.mk ⟨_,e,ds,views.map Prod.fst |>.filterMap (inference e ds)⟩ _ _ = _
      rw [src,same]
      rfl
    · contradiction
  · contradiction

variable (r : SharedJudgments.Reading files)

theorem shared : ∃ t : Reading files, t.toSelection = r.toSelection ∧
    t.program = ordinary r.toSelection r.language :=
  included r.toSelection r.typed

theorem unchanged (host : LanguageDef.Source) (env : Engine.RelationEnv)
    (q : Request r.language.judgments) :
    let P := ordinary r.toSelection r.language
    (∃ h n, P.search host env h n (.claim q)) ↔ Formed r.language ∧ Derives r.language q := by
  let P := ordinary r.toSelection r.language
  exact (P.search_judgment host env q).trans
    (and_congr (P.formation_iff rfl) (P.ordinary_iff host env rfl q))

#print axioms included
#print axioms shared
#print axioms unchanged

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
