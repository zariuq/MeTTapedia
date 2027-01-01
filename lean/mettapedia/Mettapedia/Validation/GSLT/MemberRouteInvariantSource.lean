module

public import Mettapedia.Validation.GSLT.MemberRouteInvariant
public import Mettapedia.Validation.GSLT.MovementReceiptJudgments

/-!
# Exclusion across the whole MemberRoutes forest

An unfinished chart, an empty forest or any uncertified selection fails
the audit. Success supplies a well-formed closed request on a real parse.
Every parse of the same text and every native reading selected there
satisfy the exclusion, independently of any proof search allowance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MemberRouteInvariant

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open LbnfDecode (Decode)
open DependentJudgments
open ModuleGrammar (Files Reader)
open ModuleGrammar.Notation (moduleReader)

def source : Files String := ⟨[],AuthoredMotion.memberRoutes⟩

def audit : Decode (List (Files Atom)) := do
  let docs ← AuthoredMotion.chart source.main
  unless docs.all (fun file => (read file).isOk) do
    throw "uncertified member route reading"
  return docs

private theorem parsed {text : String} {docs : List (Files Atom)}
    (done : AuthoredMotion.chart text = .ok docs) :
    docs ≠ [] ∧ ∃ R : Reader, moduleReader = some R ∧
      ∀ file, file ∈ docs ↔ R.Parses ⟨[],text⟩ file := by
  unfold AuthoredMotion.chart at done
  generalize which : moduleReader = plan at done
  cases plan with
  | none => contradiction
  | some R =>
    cases seen : R.packed ⟨[],text⟩ 8192 some with
    | none => simp [seen] at done
    | some results =>
      simp only [seen] at done
      split at done
      · contradiction
      · rename_i present
        obtain rfl := Except.ok.inj done
        refine ⟨by simpa using present,R,rfl,?_⟩
        intro file
        have listed : file ∈ results.map Prod.snd ↔ ∃ p, (p,file) ∈ results := by
          constructor
          · intro m
            obtain ⟨⟨p,f⟩,used,same⟩ := List.mem_map.mp m
            cases same
            exact ⟨p,used⟩
          · rintro ⟨p,h⟩
            exact List.mem_map.mpr ⟨(p,file),h,rfl⟩
        rw [listed,R.packed_iff _ _ seen]
        simp

variable {docs : List (Files Atom)}

theorem coverage (ok : audit = .ok docs) :
    ∃ R : Reader, moduleReader = some R ∧
      (∃ file, R.Parses source file) ∧
      ∀ file, R.Parses source file → Nonempty (Certificate file) := by
  unfold audit at ok
  obtain ⟨xs,ready,checked⟩ := SortReadback.bind_ok ok
  obtain ⟨ne,R,grammar,all⟩ := parsed ready
  obtain ⟨exampleFile,appears⟩ := List.exists_mem_of_ne_nil xs ne
  refine ⟨R,grammar,⟨exampleFile,(all _).mp appears⟩,?_⟩
  intro file parses
  split at checked
  · rename_i approved
    have hit := List.all_eq_true.mp approved file ((all file).mpr parses)
    cases result : read file with
    | ok c => exact ⟨c⟩
    | error err => rw [result] at hit; cases hit
  · cases checked

def Selected (R : Reader) (p : Reader.Parse) (T : Motion.Theory) (j : Call T.judgments 0) :=
  R.interpret source (Motion.load none Motion.infer) p = some T ∧ lookup T = some j

/-- The selected program has a typed request and a genuine first step.
It has no closed proof of the judgment and no accepted record for it. -/
theorem exclusion (ok : audit = .ok docs) :
    ∃ R : Reader, moduleReader = some R ∧
      (∃ p T j, Selected R p T j) ∧
      ∀ p T j, Selected R p T j →
        T.Formed ∧ Motion.Typed T (Motion.ask (closed T j)) ∧
        Motion.Derives T (step T (probe item) middle) ∧
        (¬ Motion.Derives T (Motion.ask (closed T j))) ∧
        ¬ ∃ h log, Motion.accept T (Motion.ask (closed T j)) h log := by
  obtain ⟨R,grammar,⟨files,recognized⟩,all⟩ := coverage ok
  refine ⟨R,grammar,?_,?_⟩
  · obtain ⟨c⟩ := all files recognized
    obtain ⟨p,seen⟩ := (R.fileTrees_iff _ _).mpr recognized
    exact ⟨p,c.theory,c.predicate,(c.from_source R p seen).1,c.named⟩
  · rintro p T j ⟨issued,named⟩
    obtain ⟨file,seen,_⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨c⟩ := all file ((R.fileTrees_iff _ _).mp ⟨p,seen⟩)
    obtain ⟨same,formed,typed,first,excluded⟩ := c.from_source R p seen
    obtain rfl := Option.some.inj (issued.symm.trans same)
    obtain rfl := Option.some.inj (named.symm.trans c.named)
    exact ⟨formed,typed,first,excluded,c.no_completion⟩

namespace Certificate

variable {files : Files Atom} (c : Certificate files)

theorem no_joint_tree (host : OSLF.MeTTaIL.Syntax.LanguageDef.Source) (env : OSLF.MeTTaIL.Engine.RelationEnv) :
    let G := AuthoredMotion.Native.joint c.theory host env
    ¬ ∃ tree, JudgmentCalls.returns G.layout (.claim (Motion.ask c.request)) tree := by
  let G := AuthoredMotion.Native.joint c.theory host env
  exact fun found => c.no_bad ((AuthoredMotion.Native.claim_iff c.theory host env _).mp
    ((G.answers_iff _).mp found))

/-- The structural receipt reader cannot accept any positive graph
for the closed request, whatever the number of submitted rows. -/
theorem no_answer :
    ¬ ∃ trace reply, MovementReceipt.derive c.theory "bad" trace = .ok (some reply) := by
  rintro ⟨trace,reply,claimed⟩
  obtain ⟨issued,_,proof⟩ := MovementReceipt.derive_sound c.theory claimed
  have expected : MovementReceipt.judgment c.theory "bad" = .ok (Motion.ask c.request) := by
    have same := c.named
    unfold lookup at same
    unfold MovementReceipt.judgment
    rw [same]
    rfl
  rw [Except.ok.inj (issued.symm.trans expected)] at proof
  exact c.no_bad ((Motion.typed_iff ..).mp proof).2

end Certificate

#print axioms Certificate.no_joint_tree
#print axioms Certificate.no_answer
#print axioms coverage
#print axioms exclusion

end Mettapedia.Validation.GSLT.MemberRouteInvariant
