module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationCitations
public import Mettapedia.GSLT.Compilation.Correctness.PathSources

/-!
# The rule occurrences used by a typed path

A path can use an ordinary step directly or convert its endpoints.
A converted step cites the central inference at its declared position.
The equations appear at their own calls in the same trace. A path
decomposition introduces no new source rule. A provider for a relation
can supply a signature while leaving every rule ordinal unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.PathSources

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Scope
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open DeclarationComposition (Reference Address)
open DeclarationComposition
open FamilyFormation (Request Position)
open FamilyFormation hiding Scope Context Entry
open FamilyFormation.Replay (Ticket)
open ParametricDecode (Context)
open ParametricJoins (Scope)

variable {V : Type} {c : Context} {B : Frame (ParametricSource.objects c.signature V)}

def entries (moves : Paths.Record c.signature B) : List (Ticket c.signature B) :=
  moves.filterMap fun
    | .enter (.inl (.inl t)) => some t
    | .enter (.inl (.inr (_,t))) => some t
    | _ => none

def citations (scope : Scope) (moves : Paths.Record c.signature B) : Option (List Reference) :=
  (entries moves).mapM (Citations.identify scope)

def declarations (deps : Polymorphic.Dependencies) :=
  ParametricAssembly.provide (fun file => (deps.lookup file).map Except.ok)
    ParametricAssembly.syntaxBlocks

/-- External relation declarations add no inference positions. -/
theorem source_position {e out} {deps : Polymorphic.Dependencies}
    (read : ParametricAssembly.assembleWith (fun file => (deps.lookup file).map Except.ok)
      ParametricAssembly.syntaxBlocks e = .ok out)
    (supply : ParametricRelations.supply out.declarations = .ok c)
    (i : Position c.signature) :
    Nonempty (Address (declarations deps) e i.val
      (SortReadback.quoteScheme ParametricImports.moveRule (c.signature.rules.get i))) := by
  unfold ParametricRelations.supply at supply
  obtain ⟨_,_,inferred⟩ := SortReadback.bind_ok supply
  obtain ⟨_,_,provided⟩ := SortReadback.bind_ok inferred
  obtain ⟨_,_,rfl⟩ := ParametricDeclarations.provider_rules provided
  exact DeclarationComposition.origin read i

variable (typed : String → Bool) (target : Target)
  (docs : Files Atom) (c : Context) (B : Frame (ParametricSource.objects c.signature V))

theorem named (selected : Selected typed target docs c) :
    ∃ deps e scope,
      Citations.layout typed docs (fun src => choose src target) = some (deps,e,scope) ∧
      ∀ moves : Paths.Record c.signature B,
      (∃ refs, citations scope moves = some refs) ∧
      ∀ refs, citations scope moves = some refs ↔
        List.Forall₂ (Citations.Names (declarations deps) e c B) (entries moves) refs := by
  obtain ⟨_,src,parsed,deps,imports,e,plan,out,read,supply⟩ := selected
  obtain ⟨_,_,scope,used,merged,_⟩ := DeclarationComposition.linked read
  refine ⟨deps,e,scope,?_,?_⟩
  · simp [Citations.layout,parsed,imports,plan,used,merged,Except.toOption]
  · intro moves
    exact Citations.ordered_iff used merged (source_position read supply) (entries moves)

variable [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)
  (q : Request c.signature B)

attribute [local instance] Paths.pointEq

theorem explained (R : Reader) (input : Files String) {n p deps e scope moves refs}
    (listed : (p,c) ∈ R.enumerate input (read typed target) n)
    (same : R.fileTrees input p = some docs)
    (joined : Citations.layout typed docs (fun src => choose src target) = some (deps,e,scope))
    (checked : Paths.replay c.signature B C q moves)
    (seen : citations scope moves = some refs) :
    R.Parses input docs ∧ Selected typed target docs c ∧
      PathConversion.AnswersTo (Paths.observe c.signature B) (FamilyFormation.program c.signature B C) q ∧
      List.Forall₂ (Citations.Names (declarations deps) e c B) (entries moves) refs := by
  have parsed := (R.fileTrees_iff ..).mp ⟨p,same⟩
  have actual := (R.enumerate_at ..).mp ⟨n,listed⟩
  rw [Reader.interpret,same,Option.bind_some] at actual
  have selected := (read_iff ..).mp actual
  obtain ⟨deps',e',scope',eq,all⟩ := named typed target docs c B selected
  obtain ⟨rfl,rfl,rfl⟩ := (show deps' = deps ∧ e' = e ∧ scope' = scope by
    simpa only [Prod.mk.injEq] using Option.some.inj (eq.symm.trans joined))
  exact ⟨parsed,selected,(Paths.executable ..).mp ⟨moves,checked⟩,((all moves).2 refs).mp seen⟩

theorem addressed_replay (R : Reader) (input : Files String) :
    (∃ n p docs deps e scope moves refs,
      (p,c) ∈ R.enumerate input (read typed target) n ∧
      R.fileTrees input p = some docs ∧
      Citations.layout typed docs (fun src => choose src target) = some (deps,e,scope) ∧
      Paths.replay c.signature B C q moves ∧ citations scope moves = some refs) ↔
    (∃ docs, R.Parses input docs ∧ Selected typed target docs c) ∧
      PathConversion.AnswersTo (Paths.observe c.signature B) (FamilyFormation.program c.signature B C) q := by
  constructor
  · rintro ⟨n,p,d,_,_,_,_,_,listed,same,joined,checked,seen⟩
    obtain ⟨parsed,selected,proof,_⟩ :=
      explained typed target d c B C q R input listed same joined checked seen
    exact ⟨⟨d,parsed,selected⟩,proof⟩
  · intro proved
    obtain ⟨n,p,moves,listed,checked⟩ := (replay typed target R input c B C q).mpr proved
    have actual := (R.enumerate_at ..).mp ⟨n,listed⟩
    obtain ⟨d,same,accepted⟩ := Option.bind_eq_some_iff.mp actual
    have selected := (read_iff ..).mp accepted
    obtain ⟨deps,e,scope,joined,all⟩ := named typed target d c B selected
    obtain ⟨refs,seen⟩ := (all moves).1
    exact ⟨n,p,d,deps,e,scope,moves,refs,listed,same,joined,checked,seen⟩

#print axioms source_position
#print axioms explained
#print axioms addressed_replay

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.PathSources
