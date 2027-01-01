module

public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentCalls
public import Mettapedia.GSLT.Compilation.Correctness.GuardedDiscovery
public import Mettapedia.GSLT.Compilation.Correctness.EntryPresentation

/-!
# A movement supplied by the unified dependent judgment endpoint

The same firing can require an inference over a collection and another
with dependent indices. The caller supplies one dependent context. Every
answer is checked at its own predicate, operands and scope. An ordered
supply may repeat uses. These facts apply before resolving the object
rules and also to theories consisting entirely of inferences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax
open ModuleGrammar (Files Reader)
open RelationReads (Use)
open ConversionReads (Supply)

def choose (files : Files Atom) : Option ((input : Files Atom) × Reading input) :=
  (read files).toOption.map (fun r => ⟨files,r⟩)

namespace Reading

variable {files : Files Atom} (r : Reading files)

theorem issued (R : Reader) (input : Files String) :
    (∃ n p, (p,⟨files,r⟩) ∈ R.enumerate input choose n) ↔ R.Parses input files := by
  rw [R.enumerate_iff]
  constructor
  · rintro ⟨trees,parsed,selected⟩
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp selected
    have same := congrArg Sigma.fst eq
    exact (show trees = files from same) ▸ parsed
  · intro yes
    exact ⟨files,yes,by simp [choose,r.found,Except.toOption]⟩

variable (γ : r.Caller) (env : Engine.RelationEnv)

abbrev Ready := γ.ValidAt

abbrev ScopeEvidence := DependentJudgments.Receipts γ.requirements

def submitted (e : r.ScopeEvidence γ) : Bool :=
  DependentJudgments.replay r.language.entry γ.requirements e

theorem submitted_iff : (∃ e, r.submitted γ e) ↔ r.Ready γ :=
  ((DependentJudgments.Listing.receipts γ.requirements).search_iff
    (DependentJudgments.replay r.language.entry γ.requirements)).symm.trans γ.ready_iff

/-- A proof of a predicate belongs to its caller, independently of
which object rules request it. -/
def grant (u : Use) := ∃ q, r.request γ u = some q ∧ r.Derives q

def supply (language : LanguageDef.Source) : Supply where
  language := language
  ambient := env
  grant := r.grant γ

theorem granted (u : Use) :
    (∃ a : r.Reply, a.use = u ∧ r.approved γ a) ↔ r.grant γ u := by
  constructor
  · rintro ⟨⟨used,log⟩,rfl,ok⟩
    exact r.derives_of_approved ok
  · intro established
    obtain ⟨proof,ok⟩ := (r.approved_iff γ u).mpr established
    exact ⟨⟨u,proof⟩,rfl,ok⟩

theorem batch (xs : List Use) :
    (∃ ps : List r.Reply, ps.map (·.use) = xs ∧ ps.all (r.approved γ)) ↔
      ∀ u ∈ xs, r.grant γ u := by
  constructor
  · rintro ⟨ps,rfl,good⟩ u inside
    obtain ⟨a,placed,rfl⟩ := List.mem_map.mp inside
    exact (r.granted γ _).mp ⟨a,rfl,List.all_eq_true.mp good _ placed⟩
  · intro authorized
    induction xs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨a,rfl,ok⟩ := (r.granted γ x).mpr (authorized _ List.mem_cons_self)
      obtain ⟨ps,same,good⟩ := ih (fun y mem => authorized _ (List.mem_cons_of_mem _ mem))
      exact ⟨a :: ps,by simp [same],by simp [ok,good]⟩

def issue (e : r.ScopeEvidence γ) (ps : List r.Reply) : Option Engine.RelationEnv :=
  if r.submitted γ e && ps.all (r.approved γ) then
    some (RelationReads.extend env (ps.map (·.use)))
  else none

theorem providers (l : LanguageDef.Source) (table : Engine.RelationEnv) :
    (∃ e ps, r.issue γ env e ps = some table) ↔
      r.Ready γ ∧ ∃ f : (r.supply γ env l).Batch, f.provider = table := by
  constructor
  · rintro ⟨e,ps,found⟩
    unfold issue at found
    split at found
    · rename_i ok
      obtain ⟨typed,good⟩ := Bool.and_eq_true_iff.mp ok
      let f : (r.supply γ env l).Batch :=
        ⟨_,(r.batch γ _).mp ⟨ps,rfl,good⟩⟩
      exact ⟨(r.submitted_iff γ).mp ⟨e,typed⟩,f,Option.some.inj found⟩
    · contradiction
  · rintro ⟨ready,f,rfl⟩
    obtain ⟨e,typed⟩ := (r.submitted_iff γ).mpr ready
    obtain ⟨ps,ordered,checked⟩ := (r.batch γ _).mpr f.approved
    exact ⟨e,ps,by simp [issue,typed,checked,ordered,ConversionReads.Supply.Batch.provider,supply]⟩

#print axioms issued
#print axioms submitted_iff
#print axioms granted
#print axioms providers

end Reading
end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments
