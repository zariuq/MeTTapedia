module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyPaths
public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations

/-!
# A path premise at an authored declaration position

A selected theory can include ordinary inferences, conditional equations
and reductions between different sorts. Each occurrence of a rule cites
its position in the linked signature. Its operands are checked at the
binding sites of that declaration. Even when both endpoints have been
converted, the citation must still match that same central rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.PathSources

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open ParametricDecode (Context)

/-- No override selects the written entry. An explicit application can
instead ask for another exported closure and its parameters. -/
abbrev Target := Option (Path × List Expr)

def choose (src : ParametricAssembly.Source Atom) : Target → ParametricAssembly.Source Atom
  | none => src
  | some target => {src with spine := {src.spine with entry := some target}}

variable (typed : String → Bool) (target : Target)

def read (files : Files Atom) : Option Context := do
  guard (files.library.map Prod.fst).Nodup
  let src ← (ParametricAssembly.decompose files.main).toOption
  let deps ← (Polymorphic.dependencies typed files.library files.library.length
    src.spine.imports).toOption
  let root ← (ParametricAssembly.plan (choose src target)).toOption
  let out ← (ParametricAssembly.assembleWith (fun file => (deps.lookup file).map Except.ok)
    ParametricAssembly.syntaxBlocks root).toOption
  (ParametricRelations.supply out.declarations).toOption

def Selected (files : Files Atom) (c : Context) : Prop :=
  (files.library.map Prod.fst).Nodup ∧ ∃ src,
    ParametricAssembly.decompose files.main = .ok src ∧ ∃ deps,
    Polymorphic.dependencies typed files.library files.library.length src.spine.imports = .ok deps ∧
    ∃ root, ParametricAssembly.plan (choose src target) = .ok root ∧ ∃ out,
    ParametricAssembly.assembleWith (fun file => (deps.lookup file).map Except.ok)
      ParametricAssembly.syntaxBlocks root = .ok out ∧
    ParametricRelations.supply out.declarations = .ok c

theorem read_iff (files : Files Atom) (c : Context) :
    read typed target files = some c ↔ Selected typed target files c := by
  by_cases unique : (files.library.map Prod.fst).Nodup
  · simp [read,Selected,unique,guard,Option.bind_eq_some_iff,option_iff]
  · simp [read,Selected,unique,guard]

variable (R : Reader) (input : Files String) (c : Context)
  {V : Type} [DecidableEq V] (B : Frame (ParametricSource.objects c.signature V))
  [DecidableEq B.Names] (C : GuardedPremises.Interpretation B) (q : Request c.signature B)

attribute [local instance] Paths.pointEq

theorem replay :
    (∃ h p moves, (p,c) ∈ R.enumerate input (read typed target) h ∧
      Paths.replay c.signature B C q moves) ↔
      (∃ docs, R.Parses input docs ∧ Selected typed target docs c) ∧
        PathConversion.AnswersTo (Paths.observe c.signature B) (program c.signature B C) q := by
  rw [← Paths.executable]
  have source := R.enumerate_iff input (read typed target) c
  simp only [read_iff] at source
  rw [← source]
  constructor
  · rintro ⟨h,p,moves,parsed,valid⟩
    exact ⟨⟨h,p,parsed⟩,moves,valid⟩
  · rintro ⟨⟨h,p,parsed⟩,moves,valid⟩
    exact ⟨h,p,moves,parsed,valid⟩

/-- Every checked root citation reconstructs the original values and
the typed body at exactly the selected source ordinal. -/
theorem ordinal {p : Reader.Parse} (seen : R.interpret input (read typed target) p = some c)
    {s : Site c.signature} {Ω : List (Mettapedia.GSLT.LanguageDef.Parametric.Ty (ParametricDecode.heads c.families) V)}
    {σ : ArgumentsAt c.signature (V := V) s.position}
    {values : SourceBindings.Candidate s σ B Ω}
    {rest : Paths.Record c.signature B}
    (accepted : Paths.replay c.signature B C q (.enter (.inl (.inl (.rule s Ω σ values))) :: rest)) :
    (∃ docs, R.Parses input docs ∧ Selected typed target docs c) ∧
      Formed c.signature s.position s.arguments s.body ∧
      Paths.Used c.signature B C q s Ω σ values := by
  obtain ⟨docs,parsed,selected⟩ :=
    (R.interpret_iff input (read typed target) c).mp ⟨p,seen⟩
  exact ⟨⟨docs,parsed,(read_iff ..).mp selected⟩,
    (validate_iff ..).mp s.checked,Paths.direct c.signature B C accepted⟩

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.PathSources

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.PathSources.replay
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.PathSources.ordinal
