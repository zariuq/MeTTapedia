module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionViews

/-!
# Common inference positions of the two operational readings

An authored inference supplies the endpoint sorts of every computed
premise. Native movement can additionally use advice for unannotated
endpoints, but this advice has no effect on an inference. Filter at
the original positions, keeping their object scopes. At the same
signature and chosen operands it suffices to agree on the lexical
names seen at each position. The result identifies all the ordered
inference schemes, including repeated hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes (Rule)
open ModuleGrammar (Files)
open DependentJudgments

namespace Native

variable {files : Files Atom} (T : Motion.Theory)

variable (e f : Entry) (ds : Signature)

/-- Each declaration may have a different position in the two
registries. Its operands and the meanings of their names agree. -/
structure Aligned (r s : Rule) : Prop where
  name : r.name = s.name
  arguments : r.arguments = s.arguments
  conditions : r.premises = s.premises
  localSorts : r.localSorts = s.localSorts
  conclusion : r.conclusion = s.conclusion
  scopes : ∃ x y, e.atPosition r.afterObjects = some x ∧ f.atPosition s.afterObjects = some y ∧
    Visible x y

private theorem read_fields {A B : Type} {x y : Option A} {l r : A → Option B}
    (same : x = y) (next : ∀ a, l a = r a) : (x >>= l) = (y >>= r) :=
  congrArg₂ (fun m f => m >>= f) same (funext next)

theorem scheme_eq {r s : Rule} (ok : Aligned e f r s) : scheme e ds r = scheme f ds s := by
  obtain ⟨x,y,left,right,same⟩ := ok.scopes
  unfold scheme
  rw [left,right]
  have clause : Motion.Clause.ofInference r = Motion.Clause.ofInference s := by
    simp only [Motion.Clause.ofInference,ok.arguments,ok.conditions,ok.conclusion,ok.localSorts]
  simp only [bind,Option.bind_some,clause]
  refine read_fields (same.params s.arguments) fun p => ?_
  let scope := (Motion.Clause.ofInference s).scope p
  refine read_fields (Visible.premises x y ds (Motion.synthesize e (Motion.allowance e))
    (Motion.synthesize f (Motion.allowance f)) same s.premises scope) fun ps => ?_
  refine read_fields ?_ (fun _ => rfl)
  simp only [Motion.Clause.ofInference,Motion.result,same.call]

private theorem map_readings {A B : Type} {xs ys : List A} {rel : A → A → Prop}
    (l r : A → Option B) (paired : List.Forall₂ rel xs ys)
    (same : ∀ a b, rel a b → l a = r b) :
    xs.mapM l = ys.mapM r := by
  induction paired with
  | nil => rfl
  | cons first _ ih => rw [List.mapM_cons,List.mapM_cons,same _ _ first,ih]

theorem schemes_eq {xs ys : List Rule} (paired : List.Forall₂ (Aligned e f) xs ys) :
    xs.mapM (scheme e ds) = ys.mapM (scheme f ds) :=
  map_readings _ _ paired (fun _ _ => scheme_eq e f ds)

private theorem issued_eq {xs : List Rule} {a b : Signature} {rs : List (Motion.Scheme a)}
    {ss : List (Motion.Scheme b)} (same : a = b)
    (left : xs.mapM (scheme e a) = some rs)
    (right : xs.mapM (scheme e b) = some ss) : HEq rs ss := by
  subst b
  exact heq_of_eq (Option.some.inj (left.symm.trans right))

theorem agreement (r : Reading files)
    (declarations : r.judgments = T.judgments)
    (operands : List.Forall₂ (Aligned r.registry T.entry) r.selectedRules
      (T.source.sites.filterMap located)) :
    HEq r.schemes (projection T.judgments T.source.sites T.sites) := by
  have first := schemes_eq r.registry T.entry r.judgments operands
  exact issued_eq T.entry declarations (first.symm.trans r.issued) (ordered T)

end Native
end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
