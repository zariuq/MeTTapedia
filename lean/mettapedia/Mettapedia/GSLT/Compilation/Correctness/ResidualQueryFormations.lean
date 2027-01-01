module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormationSites
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionIdentity

/-!
# Formations at issued declaration sites

The chosen source occurrence fixes the sorts that the verifier needs.
An input-only relation discharges the corresponding check by reading
its actual table. Such a read adds no relation columns to the caller's
typing obligations. A specialized collection visit uses a namespace
chosen from its own arguments, so no additional name restriction on
that visit is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax Engine OrderedQueries
open ReferenceStep (Witness Inputs Frame)
open Match (Bindings)
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open TypedOccurrenceReader (Reading)
open TypedFirings (typing)
open ScopedPremiseCorrespondence
open ToTransform (Test Code Provider queryResults)

namespace ResidualQueries.Scoped

/-- Only the result environment of an input query is a local premise
witness. A public relation retains its actual typed fields. -/
def observe (k : Nat) (q : Provider) : Test → TypedConversion.Port
  | .relation label cols =>
    if (read? k label).isSome then
      .fresh (fun bs => (queryResults q label bs cols).filterMap fun
        | (_, .related _ out) => some out
        | _ => none)
    else TypedConversion.test q (.relation label cols)
  | .each d xs x p => .each d xs x (observe k q p)
  | p => TypedConversion.test q p

theorem observed_port (k : Nat) (q : Provider) (f : Frame) (p : Premise) (safe : avoids k p) :
    observe k (table k q) (port k f (lower k p)) =
      TypedConversion.test q (RequestInputs.port .schematic f p) := by
  induction p generalizing f with
  | freshness c =>
    simp only [lower,port,read_key,RequestInputs.port,Test.ofCall,Inputs.scope,← expression_correct,
      ScopedPatterns.nameOperand,observe,Option.isSome_some,ite_true,TypedConversion.test]
    apply congrArg TypedConversion.Port.fresh
    funext bs
    rw [show key k c.varName = key k (operand f c.varName).name from rfl,generated,List.filterMap_map]
    simp
    rfl
  | relationQuery label args =>
    have plain : read? k label = none := safe (label,args.length) List.mem_cons_self
    have same : table k q label = q label := by funext input; simp [table,plain]
    simp only [lower,port,plain,RequestInputs.port,Test.ofCall,Inputs.scope,observe,Option.isSome_none,
      Bool.false_eq_true,ite_false,TypedConversion.test,same]
  | forAll xs x p ih =>
    simp only [lower,port,nested k (p := p) safe,observe,RequestInputs.port,TypedConversion.test,ih _ safe]
  | _ => rfl

theorem observed_ports (k : Nat) (q : Provider) (f : Frame) (ps : List Premise)
    (safe : ∀ p ∈ ps, avoids k p) :
    (ports k f (ps.map (lower k))).map (observe k (table k q)) =
      (RequestInputs.tests .schematic f ps).map (TypedConversion.test q) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,ports,RequestInputs.tests,observed_port k q _ p (safe _ List.mem_cons_self),
      ih _ (fun x hx => safe x (List.mem_cons_of_mem _ hx))]

end ResidualQueries.Scoped

namespace AuthoredCompilation

open ModuleGrammar ContextualReduction
open ResidualQueries

variable {env : RelationEnv} {specification : String} {input : Files String}
  {pick : ApplicationPolicy} {t : Translation}

/-- A specialized visit recompiles only its own row. An unchanged
visit reuses the already issued code and provider. -/
def selectCode (env : RelationEnv) (t : Translation) (r : Reading t.entry.language)
    (i : ResolvedCollections.Visit t.entry.source.literals r) : Nat × Provider × Code :=
  let S := ResolvedCollections.sites t.entry.source.literals r
  let l := t.entry.language
  if S.rule i = l.rewrites.get (S.index i) then
    (width l,t.program.image.query,t.program.image.rules.get (S.index i))
  else
    let k := width {l with «rewrites» := [S.rule i]}
    (k,Scoped.table k (Scoped.provider env l),Scoped.compile k (S.rule i))

theorem selected_code (issued : Issued env specification input pick t)
    (r : Reading t.entry.language) (i : ResolvedCollections.Visit t.entry.source.literals r) :
    let S := ResolvedCollections.sites t.entry.source.literals r
    ∃ k, (∀ p ∈ (S.rule i).premises, avoids k p) ∧ selectCode env t r i =
      (k,Scoped.table k (Scoped.provider env t.entry.language),
        Scoped.compile k (S.rule i)) := by
  intro S
  unfold selectCode
  dsimp only
  split
  · rename_i same
    rw [(sites _ _ _ _ issued).1,program_of_issued _ _ _ _ issued]
    refine ⟨width t.entry.language,?_,?_⟩
    · intro p hp
      change p ∈ (S.rule i).premises at hp
      rw [same] at hp
      exact separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.get_mem _ _,hp⟩))
    · rw [show S.rule i = _ from same]
      rfl
  · refine ⟨width {t.entry.language with «rewrites» := [S.rule i]},?_,rfl⟩
    intro p hp
    exact separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,hp⟩))

theorem selected_guard_free (issued : Issued env specification input pick t)
    (r : Reading t.entry.language) (i : ResolvedCollections.Visit t.entry.source.literals r) :
    (selectCode env t r i).2.2.tests.all Scoped.noGuard := by
  obtain ⟨_,_,eq⟩ := selected_code issued r i
  rw [eq]
  exact Scoped.noGuard_ports _ _ _

def formed (env : RelationEnv) (t : Translation) (r : Reading t.entry.language) :
    TypedConversion.Operations (ResolvedCollections.Visit t.entry.source.literals r) where
  formation := (ResolvedCollections.sites t.entry.source.literals r).formation
  enter i := ScopedPatterns.run (selectCode env t r i).2.2.left
  tests i :=
    let (k,q,code) := selectCode env t r i
    code.tests.map (Scoped.observe k q)
  emit i := ScopedPatterns.emit (selectCode env t r i).2.2.right

theorem formed_eq (issued : Issued env specification input pick t) (r : Reading t.entry.language) :
    formed env t r = TypedConversion.source env (ResolvedCollections.sites t.entry.source.literals r) := by
  rw [← TypedConversion.operations_exact]
  unfold formed TypedConversion.machine
  congr 1
  · funext i
    obtain ⟨_,_,eq⟩ := selected_code issued r i
    rw [eq]
    rfl
  · funext i
    obtain ⟨k,safe,eq⟩ := selected_code issued r i
    rw [eq]
    exact Scoped.observed_ports k _ _ _ safe
  · funext i
    obtain ⟨_,_,eq⟩ := selected_code issued r i
    rw [eq]
    rfl

theorem formed_iff (issued : Issued env specification input pick t)
    (r : Reading t.entry.language) (j : Judgment) (s : Pattern) (w : Witness) (u : Pattern)
    (data : List (ResolvedCollections.Offer t.entry.source.literals r)) :
    (∃ x, TypedConversion.Step (formed env t r) .instantiated (typing t.entry.language j.free) ⊥
        j.ambient j.input j.output s u x ∧
      TypedConversion.Tree.witness (fun i => i.offer.position.val) x = w ∧
      x.visits.map ResolvedCollections.Visit.offer = data) ↔
    ∃ k, (ResolvedCollections.verify t.entry.source.literals r env
      (OpenTypingSearch.typed t.entry.language j.free) j.ambient j.input j.output s w u data).run k = true := by
  rw [formed_eq issued,ResolvedCollections.verify_iff]
  let S := ResolvedCollections.sites t.entry.source.literals r
  have eq := TypedConversion.identity_step env S (typing t.entry.language j.free)
    j.ambient j.input j.output s w u
  constructor
  · rintro ⟨x,ok,proof,rfl⟩
    exact ⟨x.visits,TypedFirings.exact_trace.mpr ((eq _).mp ⟨x,ok,proof,rfl⟩),rfl⟩
  · rintro ⟨ys,ok,rfl⟩
    obtain ⟨x,good,proof,visits⟩ := (eq ys).mpr (TypedFirings.exact_trace.mp ok)
    exact ⟨x,good,proof,congrArg (List.map ResolvedCollections.Visit.offer) visits⟩

#print axioms selected_guard_free
#print axioms formed_eq
#print axioms formed_iff

end AuthoredCompilation

end Mettapedia.GSLT.Compilation.Correctness
