module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionShared
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionReplies

/-!
# Joint execution from a parse of the authored theory

Retain every reading of each parse. Each computation uses a single
translation of the selected movement clauses. A finite list of actual
returned proofs in the caller's scope supplies all the conditional
observations of a finite path, including conversions within its edges.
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

open JointDerivation (Reply)

namespace Program

variable (P : Program) (host : LanguageDef.Source) (env : Engine.RelationEnv)
  (focus : Nat → Bool)

abbrev Replies (γ : P.Caller) := List (Reply (P.joint host env) γ)

def install {γ : P.Caller} (rs : P.Replies host env γ) :=
  Reply.supply host (ResidualQueries.Scoped.program env host) rs

private theorem finite (γ : P.Caller) (test : ∀ {k}, PathsModulo.Library k → Prop) :
    let G := P.joint host env
    (∃ b : (G.supply G.established γ).Batch, test (ResidualQueries.Scoped.program b.provider host)) ↔
      ∃ rs : P.Replies host env γ, test (P.install host env rs) := by
  simp only [install,Reply.compile]
  exact (JointDerivation.System.batches (G := P.joint host env) (γ := γ)
    (fun b => test (ResidualQueries.Scoped.program b.provider host))).symm

def Executed : P.Question → Prop
  | .claim j => P.Derives host env j
  | .equal γ s t => ∃ rs : P.Replies host env γ,
    ConditionalExecution.conversion (P.install host env rs) s t
  | .contract γ s w t => ∃ rs : P.Replies host env γ,
    ConditionalExecution.contraction (P.install host env rs) focus s w t
  | .step γ s t => ∃ rs : P.Replies host env γ,
    ConditionalExecution.step (P.install host env rs) focus s t
  | .path γ s t => ∃ rs : P.Replies host env γ,
    Relation.ReflTransGen (ConditionalExecution.step (P.install host env rs) focus) s t

theorem executed_iff (q : P.Question) :
    P.Executed host env focus q ↔ (P.joint host env).Valid q := by
  let G := P.joint host env
  cases q with
  | claim j => exact (P.claim_valid host env j).symm
  | equal γ s t =>
    refine (P.finite host env γ (fun lib => ConditionalExecution.conversion lib s t)).symm.trans ?_
    simp only [ResidualQueries.Scoped.conversion_eq]
    exact Iff.trans (exists_congr fun b =>
      ConditionalExecution.conversion_iff b.provider host .schematic s t) (G.valid_at (.equal γ s t)).symm
  | contract γ s w t =>
    refine (P.finite host env γ
      (fun lib => ConditionalExecution.contraction lib focus s w t)).symm.trans ?_
    simp only [ResidualQueries.Scoped.contraction_eq]
    exact Iff.trans (exists_congr fun b =>
      ConditionalExecution.contraction_iff b.provider host .schematic focus s w t)
      (G.valid_at (.contract γ s w t)).symm
  | step γ s t =>
    refine (P.finite host env γ (fun lib => ConditionalExecution.step lib focus s t)).symm.trans ?_
    simp only [ResidualQueries.Scoped.step_eq]
    exact Iff.trans (exists_congr fun b =>
      ConditionalExecution.declared_step b.provider host focus s t) (G.valid_at (.step γ s t)).symm
  | path γ s t =>
    refine (P.finite host env γ (fun lib =>
      Relation.ReflTransGen (ConditionalExecution.step lib focus) s t)).symm.trans ?_
    refine Iff.trans ?_ ((G.batch_path γ s t).symm.trans (G.answers_iff _))
    apply exists_congr
    intro b
    have same := funext fun x => funext fun y => propext
      (ConditionalExecution.declared_step b.provider host focus x y)
    rw [ResidualQueries.Scoped.step_eq,same]
    rfl

end Program

/-- Attaching the interpretation to its own syntax tree keeps both
grammar ambiguity and independent readings of collection notation. -/
def expand (xs : List (Reader.Parse × Files Atom)) :=
  xs.flatMap fun (p,f) => ((read f).toOption.toList.flatten).map fun r =>
    (p,Sigma.mk (β := Reading) f r)

theorem at_parse (xs : List (Reader.Parse × Files Atom)) (p : Reader.Parse) (r : Reading files) :
    (p,⟨files,r⟩) ∈ expand xs ↔ (p,files) ∈ xs := by
  constructor
  · intro hit
    obtain ⟨⟨_,_⟩,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,_,eq⟩ := List.mem_map.mp here
    cases eq
    exact mem
  · intro h
    obtain ⟨rs,parsed,mem⟩ := r.read_at
    exact List.mem_flatMap.mpr ⟨(p,files),h,
      List.mem_map.mpr ⟨r,by simp [parsed,Except.toOption,mem],rfl⟩⟩

variable (R : Reader) (input : Files String) (r : Reading files)
  (env : Engine.RelationEnv) (focus : Nat → Bool) (q : r.program.Question)

theorem from_source :
    (∃ h p i n, (p,⟨files,r⟩) ∈ expand (R.enumerate input some h) ∧
      r.program.search r.entry.language env i n q) ↔
      R.Parses input files ∧ r.program.Formed ∧ Valid r.registry (r.program.guards q) ∧
        r.program.Executed r.entry.language env focus q := by
  simp only [at_parse,exists_and_left,exists_and_right,Program.search_iff,Reader.enumerate_iff,
    Option.some.injEq,exists_eq_right,Program.executed_iff]
  rfl

theorem packed {rounds : Nat} {xs : List (Reader.Parse × Files Atom)}
    (done : R.packed input rounds some = some xs) :
    (∃ p i n, (p,⟨files,r⟩) ∈ expand xs ∧ r.program.search r.entry.language env i n q) ↔
      R.Parses input files ∧ r.program.Formed ∧ Valid r.registry (r.program.guards q) ∧
        r.program.Executed r.entry.language env focus q := by
  rw [← from_source]
  simp only [at_parse,exists_and_left,exists_and_right,R.packed_iff input rounds done,
    Reader.enumerate_iff]

#print axioms Program.executed_iff
#print axioms at_parse
#print axioms from_source
#print axioms packed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
