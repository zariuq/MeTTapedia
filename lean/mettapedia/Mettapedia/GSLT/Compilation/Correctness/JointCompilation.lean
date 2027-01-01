module

public import Mettapedia.GSLT.Compilation.Correctness.JointSearch
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

/-!
# One translation and its scoped replies

A compiled declaration can read later replies without changing a rule,
an equation or a structural law. Each reply to a particular request
carries a returned derivation in the requesting context. The same
finite list suffices for a whole finite computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JointDerivation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ModuleGrammar ModuleGrammar.Notation
open AuthoredCompilation
open RelationReads (Use extend)
open PathsModulo (Library)
open ResidualQueries.Scoped (program)

variable {Context Judgment Instance Label : Type}
variable {G : System Context Judgment Instance Label} {γ : Context}

/-- The judgment, its precise input and the actual child proof travel
together. Two children of the same judgment can be different trees. -/
structure Reply (G : System Context Judgment Instance Label) (γ : Context) extends Search.Offer G γ where
  tree : JudgmentCalls.Tree G.signature
  returned : JudgmentCalls.returns G.layout (.claim goal) tree

namespace Reply

theorem unique (r : Reply G γ) :
    ∃! d : TypeTheory.JudgmentDerivation.Derivation G.signature (.claim r.goal),
      JudgmentCalls.emit G.layout d = r.tree :=
  (G.replay_iff _ _).mp r.returned

def rows (rs : List (Reply G γ)) := rs.map fun r => r.use

def batch (rs : List (Reply G γ)) : (G.supply G.established γ).Batch where
  rows := rows rs
  approved := by
    intro u m
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp m
    exact ⟨r.goal, r.issued, (G.answers_iff _).mp ⟨_, r.returned⟩⟩

theorem obtain_replies (b : (G.supply G.established γ).Batch) :
    ∃ rs : List (Reply G γ), rows rs = b.rows := by
  obtain ⟨us, ok⟩ := b
  change ∃ rs : List (Reply G γ), rows rs = us
  induction us with
  | nil => exact ⟨[], rfl⟩
  | cons u us ih =>
    obtain ⟨j, req, valid⟩ := ok u (by simp)
    obtain ⟨proof, accepted⟩ := (G.answers_iff _).mpr valid
    obtain ⟨tail, ht⟩ := ih (fun v m => ok v (List.mem_cons_of_mem u m))
    exact ⟨⟨⟨u, j, req⟩, proof, accepted⟩ :: tail, congrArg (u :: ·) ht⟩

/-- The private relation table is immutable under all later answers,
including a tuple supplied under the exact spelling of a test. -/
def provide (l : LanguageDef.Source) (query : ScopedPremiseCorrespondence.ToTransform.Provider)
    (us : List Use) : ScopedPremiseCorrespondence.ToTransform.Provider := fun name args =>
  if (OrderedQueries.read? (OrderedQueries.width l) name).isSome then query name args
  else (extend ⟨query⟩ us).tuples name args

theorem private_unchanged (l : LanguageDef.Source) (q : ScopedPremiseCorrespondence.ToTransform.Provider)
    (us : List Use) (x : String) :
    provide l q us (OrderedQueries.key (OrderedQueries.width l) x) =
      q (OrderedQueries.key (OrderedQueries.width l) x) := by
  funext args
  simp [provide,OrderedQueries.read_key]

def load (l : LanguageDef.Source) (lib : Library l.rewrites.length) (us : List Use) : Library l.rewrites.length :=
  {lib with image := {lib.image with query := provide l lib.image.query us}}

def supply (l : LanguageDef.Source) (lib : Library l.rewrites.length) (rs : List (Reply G γ)) :=
  load l lib (rows rs)

theorem load_compile (env : Engine.RelationEnv) (lang : LanguageDef.Source) (us : List Use) :
    load lang (program env lang) us = program (extend env us) lang := by
  have eq : provide lang (program env lang).image.query us = (program (extend env us) lang).image.query := by
    funext label args
    simp only [provide,program,ResidualQueries.Scoped.translate,ResidualQueries.Scoped.table,
      ResidualQueries.Scoped.provider]
    cases h : OrderedQueries.read? (OrderedQueries.width lang) label <;>
      simp [extend,ResidualQueries.Scoped.table,ResidualQueries.Scoped.provider,h,List.append_assoc]
  unfold load
  rw [eq]
  rfl

theorem compile (env : Engine.RelationEnv) (lang : LanguageDef.Source) (rs : List (Reply G γ)) :
    supply lang (program env lang) rs = program (extend env (rows rs)) lang :=
  load_compile env lang _

theorem append (l : LanguageDef.Source) (lib : Library l.rewrites.length) (rs more : List (Reply G γ)) :
    supply l (supply l lib rs) more = supply l lib (rs ++ more) := by
  have eq : provide l (provide l lib.image.query (rows rs)) (rows more) =
      provide l lib.image.query (rows (rs ++ more)) := by
    funext label args
    by_cases privateName : (OrderedQueries.read? (OrderedQueries.width l) label).isSome <;>
      simp [provide,privateName,rows,extend,List.filterMap_append,List.append_assoc]
  simp only [supply,load,eq]

variable {text : String} {files : Files String} {pick : ApplicationPolicy} {t : Translation}

theorem supplied (base : Issued (G.ambient γ) text files pick t) (rs : List (Reply G γ)) :
    Issued (batch rs).provider text files pick {t with program := supply t.entry.language t.program rs} := by
  refine (issued_iff _ _ _ _ _).mpr ⟨((issued_iff _ _ _ _ _).mp base).1,?_⟩
  change supply t.entry.language t.program rs = t.entry.named.compile _
  rw [program_of_issued _ _ _ _ base, compile,
    Mettapedia.GSLT.LanguageDef.NamedPresentation.compile_eq]
  rfl

/-- Any observation uses the same translation at every finite
extension by proved answers. No second choice of parse is needed. -/
theorem finite (base : Issued (G.ambient γ) text files pick t)
    (lang : t.entry.language = G.language γ) (P : ∀ {n}, Library n → Prop) :
    (∃ rs : List (Reply G γ), P (supply t.entry.language t.program rs)) ↔
      ∃ b : (G.supply G.established γ).Batch, P (program b.provider (G.language γ)) := by
  rw [program_of_issued _ _ _ _ base]
  simp only [compile]
  rw [← lang]
  constructor
  · exact fun ⟨rs, ok⟩ => ⟨batch rs, ok⟩
  · rintro ⟨b, ok⟩
    obtain ⟨rs, eq⟩ := obtain_replies b
    exact ⟨rs, by rw [eq]; exact ok⟩

variable (base : Issued (G.ambient γ) text files pick t)
  (lang : t.entry.language = G.language γ)
include base lang

theorem equality (s u : Pattern) :
    (∃ rs : List (Reply G γ), ConditionalExecution.conversion (supply t.entry.language t.program rs) s u) ↔
      G.Valid (.equal γ s u) := by
  rw [finite base lang (fun lib => ConditionalExecution.conversion lib s u), G.valid_at]
  simp only [ResidualQueries.Scoped.conversion_eq]
  exact exists_congr fun b => ConditionalExecution.conversion_iff b.provider (G.language γ) .schematic s u

theorem contraction (select : Nat → Bool) (s : Pattern) (w : Witness) (u : Pattern) :
    (∃ rs : List (Reply G γ), ConditionalExecution.contraction (supply t.entry.language t.program rs) select s w u) ↔
      G.Valid (.contract γ s w u) := by
  rw [finite base lang (fun lib => ConditionalExecution.contraction lib select s w u), G.valid_at]
  simp only [ResidualQueries.Scoped.contraction_eq]
  exact exists_congr fun b => ConditionalExecution.contraction_iff b.provider (G.language γ) .schematic select s w u

theorem step (select : Nat → Bool) (s u : Pattern) :
    (∃ rs : List (Reply G γ), ConditionalExecution.step (supply t.entry.language t.program rs) select s u) ↔
      G.Valid (.step γ s u) := by
  rw [finite base lang (fun lib => ConditionalExecution.step lib select s u), G.valid_at]
  simp only [ResidualQueries.Scoped.step_eq]
  exact exists_congr fun b => ConditionalExecution.declared_step b.provider (G.language γ) select s u

theorem path (select : Nat → Bool) (s u : Pattern) :
    (∃ rs : List (Reply G γ), Relation.ReflTransGen (ConditionalExecution.step (supply t.entry.language t.program rs) select) s u) ↔
      G.Valid (.path γ s u) := by
  rw [finite base lang (fun lib => Relation.ReflTransGen (ConditionalExecution.step lib select) s u),
    ← G.answers_iff, G.batch_path]
  refine exists_congr fun b => ?_
  have edges := funext fun a => funext fun z => propext
    (ConditionalExecution.declared_step b.provider (G.language γ) select a z)
  rw [ResidualQueries.Scoped.step_eq,edges]

#print axioms private_unchanged
#print axioms load_compile
#print axioms supplied
#print axioms path

end Reply

end Mettapedia.GSLT.Compilation.Correctness.JointDerivation
