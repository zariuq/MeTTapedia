module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationOrigins
public import Mettapedia.GSLT.Compilation.Correctness.GuardedSources
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnRestrictions

/-!
# The origin of each call in an authored derivation

Observe entry into a clause at the point where its scoped arguments
have been supplied. A local hypothesis is identified by its position
in the current context. A rule is identified by the application that
issued it and its position in that application. The observation keeps
the order and multiplicity of calls, including repeated uses of one
rule at different instantiations.

The same successful parse determines the signature, the addresses and
the replay. No separate reading of the text chooses a path through a join.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

open Mettapedia.GSLT.LanguageDef
open ModuleSource hiding Block Scope Origin Item
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FamilyFormation (Site Request Derives)
open FamilyFormation.Replay (Ticket Instruction)
open ParametricDecode (Context)
open ParametricJoins (Scope Origin)
open ParametricAssembly (Layer Entry)
open SortReadback (quoteScheme)
open ModuleGrammar (Files Reader)

inductive Reference where
  | rule (origin : Origin)
  | hypothesis (index : Nat)
  deriving DecidableEq, Repr

namespace Citations

variable {V : Type} {c : Context} {B : Frame (ParametricSource.objects c.signature V)}

/-- Entry events alone name an inference or assumption. The other
instructions retain their meaning in the underlying replay. -/
def entries (moves : List (Instruction c.signature B)) : List (Ticket c.signature B) :=
  moves.filterMap Hosting.Premises.ReturnReplay.Move.entry?

def identify (scope : Scope) : Ticket c.signature B → Option Reference
  | .hypothesis i => some (.hypothesis i)
  | .rule site _ _ _ =>
    scope.rules[site.position.val]?.map fun item => .rule item.origin

def collect (scope : Scope) (moves : List (Instruction c.signature B)) : Option (List Reference) :=
  (entries moves).mapM (identify scope)

variable {A : Type}
  (provide : Layer A → LbnfDecode.Decode ParametricAssembly.Contribution)
  (e : Entry A) (c : Context) (B : Frame (ParametricSource.objects c.signature V))

/-- The selected position and its exact exposed scheme are both
indices of the declaration evidence. The ticket also retains its
instantiation, caller telescope and all supplied terms. -/
inductive Names : Ticket c.signature B → Reference → Prop where
  | hypothesis (i) : Names (.hypothesis i) (.hypothesis i)
  | rule (s : Site c.signature) (Ω σ values)
      (a : Address provide e s.position.val
        (quoteScheme ParametricImports.moveRule (c.signature.rules.get s.position))) :
      Names (.rule s Ω σ values) (.rule a.occurrence.origin)

variable {provide e c B}

theorem agrees {scope : Scope} {bs}
    (used : e.inputs.mapM provide = .ok bs)
    (merged : ParametricAssembly.assemble e.checks [] e.links bs = .ok scope)
    {t : Ticket c.signature B} {ref : Reference} (h : Names provide e c B t ref) :
    identify scope t = some ref := by
  cases h with
  | hypothesis => rfl
  | rule s Ω σ values a =>
    have eq := Except.ok.inj (a.all.symm.trans used)
    subst bs
    have same := Except.ok.inj (a.joined.symm.trans merged)
    subst scope
    rw [identify,a.located]; rfl

/-- Recover the exact entries for any supplied ticket stream. The
argument is the source-position theorem of the module reader. -/
theorem ordered_iff {scope : Scope} {bs}
    (used : e.inputs.mapM provide = .ok bs)
    (merged : ParametricAssembly.assemble e.checks [] e.links bs = .ok scope)
    (atSite : ∀ i : FamilyFormation.Position c.signature,
      Nonempty (Address provide e i.val
        (quoteScheme ParametricImports.moveRule (c.signature.rules.get i))))
    (tickets : List (Ticket c.signature B)) :
    (∃ refs, tickets.mapM (identify scope) = some refs) ∧
    ∀ refs, tickets.mapM (identify scope) = some refs ↔
      List.Forall₂ (Names provide e c B) tickets refs := by
  have identified : ∀ {xs}, List.Forall₂ (Names provide e c B) tickets xs →
      tickets.mapM (identify scope) = some xs := by
    intro xs seen
    apply List.mapM_eq_some_iff_forall₂.mpr
    exact seen.imp (fun _ _ h => agrees used merged h)
  have covers (t : Ticket c.signature B) : ∃ ref, Names provide e c B t ref := by
    cases t with
    | hypothesis i => exact ⟨_,.hypothesis i⟩
    | rule s Ω σ values =>
      obtain ⟨a⟩ := atSite s.position
      exact ⟨_,.rule s Ω σ values a⟩
  have all : ∃ xs, List.Forall₂ (Names provide e c B) tickets xs := by
    clear identified
    induction tickets with
    | nil => exact ⟨[],.nil⟩
    | cons t ts ih =>
      obtain ⟨ref,h⟩ := covers t
      obtain ⟨refs,hs⟩ := ih
      exact ⟨ref :: refs,.cons h hs⟩
  obtain ⟨xs,seen⟩ := all
  refine ⟨⟨xs,identified seen⟩,fun refs => ⟨fun h => ?_, identified⟩⟩
  obtain rfl := Option.some.inj (h.symm.trans (identified seen))
  exact seen

/-- Retrieve the declarations used for the chosen tree. The selected
name, imports and application order come from that tree. -/
def layout (typed : String → Bool) (docs : Files Atom)
    (select : ParametricAssembly.Source Atom → ParametricAssembly.Source Atom := id) :
    Option (ModuleGrammar.Polymorphic.Dependencies × Entry Atom × Scope) := do
  let src ← (ParametricAssembly.decompose docs.main).toOption
  let deps ← (ModuleGrammar.Polymorphic.dependencies typed docs.library
    docs.library.length src.spine.imports).toOption
  let chosen ← (ParametricAssembly.plan (select src)).toOption
  let parts ← (chosen.inputs.mapM (ParametricAssembly.provide
    (fun f => (deps.lookup f).map Except.ok) ParametricAssembly.syntaxBlocks)).toOption
  let scope ← (ParametricAssembly.assemble chosen.checks [] chosen.links parts).toOption
  return (deps,chosen,scope)

variable (typed : String → Bool) (docs : Files Atom) (c : Context)
  (B : Frame (ParametricSource.objects c.signature V))

/-- The order of names is forced by the actual sequence of entered
tickets in the certificate. No name is supplied by the verifier. -/
theorem source (read : (ModuleGrammar.Declarations.polymorphic typed).Provides docs c) :
    ∃ deps chosen scope, layout typed docs = some (deps,chosen,scope) ∧
      ∀ moves : List (Instruction c.signature B),
      (∃ refs, collect scope moves = some refs) ∧
      ∀ refs, collect scope moves = some refs ↔
        List.Forall₂ (Names (ParametricAssembly.provide (fun f => (deps.lookup f).map Except.ok)
          ParametricAssembly.syntaxBlocks) chosen c B) (entries moves) refs := by
  obtain ⟨selected,⟨_,src,parsed,deps,imports,read⟩,rfl⟩ := read
  unfold ParametricAssembly.read at read
  obtain ⟨base,declared,read⟩ := SortReadback.bind_ok read
  obtain rfl := Except.ok.inj (declared.symm.trans parsed)
  obtain ⟨chosen,hc,linked⟩ := SortReadback.bind_ok read
  obtain ⟨_,parts,scope,used,merged,_⟩ := DeclarationComposition.linked linked
  refine ⟨deps,chosen,scope,?_,?_⟩
  · simp [layout,parsed,imports,hc,used,merged,Except.toOption]
  · intro moves
    exact ordered_iff used merged (origin linked) (entries moves)

variable [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)
  (q : Request c.signature B)

/-- Every checked replay comes from its own chosen parse. Each entry
in the observation has an address there, with the exposed rule body
and the actual application route from the original occurrence. -/
theorem explained (R : Reader) (input : Files String) {n p deps chosen scope moves refs}
    (listed : (p,c) ∈ R.enumerate input (ModuleGrammar.Declarations.polymorphic typed).read n)
    (same : R.fileTrees input p = some docs)
    (joined : layout typed docs = some (deps,chosen,scope))
    (checked : FamilyFormation.Replay.check c.signature B C q moves)
    (seen : collect scope moves = some refs) :
    R.Parses input docs ∧ (ModuleGrammar.Declarations.polymorphic typed).Provides docs c ∧
    Derives c.signature B C q ∧
    List.Forall₂ (Names (ParametricAssembly.provide (fun f => (deps.lookup f).map Except.ok)
      ParametricAssembly.syntaxBlocks) chosen c B) (entries moves) refs := by
  have parsed := (R.fileTrees_iff ..).mp ⟨p,same⟩
  have actual := (R.enumerate_at ..).mp ⟨n,listed⟩
  rw [ModuleGrammar.Reader.interpret,same,Option.bind_some] at actual
  have read := (ModuleGrammar.Declarations.read_iff ..).mp actual
  obtain ⟨deps',chosen',scope',eq,all⟩ := source typed docs c B read
  obtain ⟨rfl,rfl,rfl⟩ := (show deps' = deps ∧ chosen' = chosen ∧ scope' = scope by
    simpa only [Prod.mk.injEq] using Option.some.inj (eq.symm.trans joined))
  exact ⟨parsed,read,FamilyFormation.Replay.checked c.signature B C q moves checked,
    ((all moves).2 refs).mp seen⟩

/-- A finite replay and its ordered references are available on one
specific parse exactly when the source has a guarded derivation. -/
theorem replay_iff (R : Reader) (input : Files String) :
    (∃ n p docs deps chosen scope moves refs,
      (p,c) ∈ R.enumerate input (ModuleGrammar.Declarations.polymorphic typed).read n ∧
      R.fileTrees input p = some docs ∧ layout typed docs = some (deps,chosen,scope) ∧
      FamilyFormation.Replay.check c.signature B C q moves ∧
      collect scope moves = some refs) ↔
    ∃ docs, R.Parses input docs ∧
      (ModuleGrammar.Declarations.polymorphic typed).Provides docs c ∧
      Derives c.signature B C q := by
  constructor
  · rintro ⟨n,p,docs,_,_,_,moves,_,listed,same,joined,checked,seen⟩
    obtain ⟨parsed,read,proof,_⟩ :=
      explained typed docs c B C q R input listed same joined checked seen
    exact ⟨docs,parsed,read,proof⟩
  · rintro ⟨docs,parsed,read,proof⟩
    obtain ⟨p,hp⟩ := (R.fileTrees_iff ..).mpr parsed
    have actual := (ModuleGrammar.Declarations.read_iff ..).mpr read
    have agrees : R.interpret input (ModuleGrammar.Declarations.polymorphic typed).read p = some c := by
      rw [ModuleGrammar.Reader.interpret,hp]; exact actual
    obtain ⟨n,listed⟩ := (R.enumerate_at ..).mpr agrees
    obtain ⟨moves,checked⟩ := (FamilyFormation.Replay.check_iff _ _ _ _).mpr proof
    obtain ⟨deps,chosen,scope,trace,all⟩ := source typed docs c B read
    obtain ⟨refs,recorded⟩ := (all moves).1
    exact ⟨n,p,docs,deps,chosen,scope,moves,refs,listed,hp,trace,checked,recorded⟩

#print axioms source
#print axioms explained
#print axioms replay_iff

#print axioms ordered_iff

end Citations
end Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition
