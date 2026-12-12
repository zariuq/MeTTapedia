module

public import Mettapedia.GSLT.Compilation.DemandNameTransport
public import Mettapedia.GSLT.Compilation.ResolvedCommits

/-! # Installing a profiled module next to another demand program

Pair each relation identifier with its component's namespace. The installed
provider dispatches using that namespace. Object rows are left intact. A
controller can therefore read the same committed rows as in the authored
language even when another program uses all the same local relation names.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.InstalledDemandProfile
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation DemandNameTransport
open CompiledMoveObservations.Language (row)
open ComputationQuotient (Split)

def names (tag : Nat) : Names := ⟨Nat.pair tag,Nat.pair tag⟩

def providers (family : Nat → Relations) : Relations := fun code => family code.unpair.1 code.unpair.2

theorem provider_agreement (tag : Nat) (family : Nat → Relations) :
    Agrees (names tag) (family tag) (providers family) := by
  intro relation args v
  simp [names,providers]

theorem disjoint {mine other : Nat} (apart : mine ≠ other) (extra : List Clause) :
    Fresh (names mine) (extra.map (names other).clause) := by
  intro c mem localId same
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp mem
  exact apart (Nat.pair_eq_pair.mp same).1.symm

def install (tag : Nat) (p : List Clause) (other : Nat) (q : List Clause) :=
  p.map (names tag).clause ++ q.map (names other).clause

theorem installed_mode {P Q : List Clause} (tag other : Nat)
    (pm : ∀ c ∈ P, Moded c) (qm : ∀ c ∈ Q, Moded c) : ∀ c ∈ install tag P other Q, Moded c := by
  apply program_moded _ _ _ pm
  rintro c hc
  obtain ⟨original,inside,rfl⟩ := List.mem_map.mp hc
  exact moded_map _ _ (qm original inside)

variable {library : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module}
  {policy : LanguageDef.ModuleSource.ApplicationPolicy} {type : TypeExpr} {supply : List String}
  {output : ModuleProgram.Output type}

/-- Run the public compiler's output together with any other moded program.
A stateful controller over committed rows keeps its observation
of the source word, final object and controller state. -/
theorem emitted_control {M O : Type} [DecidableEq O] [Infinite O]
    (emitted : ModuleProgram.compileAt library source type supply policy = .ok output)
    (env : RelationEnv) (sorted : output.entry.SortedRows env)
    (data : QueryPremises.DataRows env output.entry.language)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (start : ObjectTerm output.entry.language.eraseBinderMetadata bound type)
    (s : SState O) (loaded : ReadsBag s {current (row _ _ _ start)})
    {tag other : Nat} (apart : tag ≠ other) (otherProgram : List Clause)
    (wellModed : ∀ c ∈ otherProgram, Moded c) (otherProviders : Nat → Relations)
    (control : Expr → M → M → Prop) (before after : M) (word : List Expr) (out : Expr) :
    let lang := output.entry.language.eraseBinderMetadata
    let guest := DemandRules.premiseRelations env lang
    let R := providers (Function.update otherProviders tag guest)
    let program := install tag output.clauses other otherProgram
    let moves := EquationRules.moves.map (names tag).defined
    (∃ (finish : SState O) (bag : Multiset Expr) (tags : List (Option Expr)),
      Split.Trace (ControlledCommitTraces.gated (DemandCommitTraces.Occurrences.Occurs R program moves) control)
        (s,before) tags (finish,after) ∧ tags.filterMap id = word ∧ ReadsBag finish bag ∧ AtRow R program out bag) ↔
      ResolvedCommits.SourceWord env lang bound type start word out ∧ Split.Trace control before word after := by
  dsimp only
  have verified := (ModuleProgram.correct emitted env sorted data).1
  obtain ⟨program,compiled,_,words⟩ := CompiledMoveObservations.Language.compiled_words verified
  have stored := ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2
  obtain rfl : program = output.clauses := Except.ok.inj (compiled.symm.trans stored)
  have moded := (EquationRules.clausesOf_spec compiled).2.2.2
  rw [ControlledCommitTraces.physical_word (installed_mode tag other moded wellModed)
    loaded (CommittedStopping.initialized _ _ _)]
  apply and_congr _ Iff.rfl
  refine (rowPath_iff (names tag) _ _ (fun _ _ h => (Nat.pair_eq_pair.mp h).2)
    (disjoint apart otherProgram) ?_ _ _ _ _).trans (words bound legal start word out)
  simpa only [Function.update_self] using provider_agreement tag
    (Function.update otherProviders tag (DemandRules.premiseRelations env output.entry.language.eraseBinderMetadata))

namespace Controls

def transition (a b : Nat) : Clause := ⟨0,.const (.sym a),.const (.sym b),[]⟩
def absent : Relations := fun _ _ _ => False
def joined := install 0 [transition 0 1] 1 [transition 1 2]
def a := (names 0).defined 0
def b := (names 1).defined 0

/-- Distinct local namespaces still share one current object. Authorizing
both move sets permits a mixed word; selecting only the first guest excludes it. -/
theorem changing_scheduler_changes_word :
    DemandCommitTraces.RowPath absent joined [a,b] (.sym 0) [.sym 1,.sym 2] (.sym 2) ∧
    ¬ DemandCommitTraces.RowPath absent joined [a] (.sym 0) [.sym 1,.sym 2] (.sym 2) := by
  have one : DerivesAt absent joined 1 a (.sym 0) (.sym 1) :=
    ⟨_,List.mem_cons_self,rfl,fun _ => .sym 0,rfl,rfl,by simp [Names.clause,transition]⟩
  have two : DerivesAt absent joined 1 b (.sym 1) (.sym 2) :=
    ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,fun _ => .sym 0,rfl,rfl,by simp [Names.clause,transition]⟩
  refine ⟨.cons (y := .sym 1) ⟨⟨a,by simp,1,one⟩,rfl⟩ (.cons (y := .sym 2) ⟨⟨b,by simp,1,two⟩,rfl⟩ (.nil _)),?_⟩
  intro path
  cases path with
  | cons first tail =>
    rcases first with ⟨_,rfl⟩
    cases tail with
    | cons second _ =>
      obtain ⟨⟨r,mem,n,ans⟩,rfl⟩ := second
      obtain rfl := List.mem_singleton.mp mem
      cases n with
      | zero => exact ans
      | succ _ =>
        obtain ⟨cl,inside,rel,assignment,input,_,_⟩ := ans
        change cl ∈ [_,_] at inside
        rcases List.mem_cons.mp inside with rfl | last
        · exact (by decide : (Expr.sym 0) ≠ .sym 1) input
        · obtain rfl := List.mem_singleton.mp last
          exact (by decide : b ≠ a) rel

end Controls
end Mettapedia.GSLT.Compilation.InstalledDemandProfile
