module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationCitations

/-!
# Following a rule through a library of typed declarations

A typed import supplies a closed signature; a citation at that import
has a particular position in the supplying signature. Follow that
position to its own declaration, carrying the exact written body
through every intervening export. The number of imported files bounds
the depth of this reconstruction for an accepted library.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.Dependencies

open Mettapedia.GSLT.LanguageDef
open ModuleSource hiding Scope Block
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar.Polymorphic (plain dependencies)
open ParametricDecode (Rule Context)
open ParametricDeclarations (Written)
open ParametricAssembly (Link Layer Entry Source Plan Dependency)
open SortReadback (bind_ok quoteScheme)
open ParametricImports (moveRule)
open Mettapedia.Data.List (mapM_success_origin)

variable {typed : String → Bool} {lib : ModuleGrammar.Polymorphic.Library} {n : Nat}
  {imports : List Import} {deps : ModuleGrammar.Polymorphic.Dependencies}

private theorem dependency {file : String} {d : Dependency}
    (read : dependencies typed lib n imports = .ok deps) (supplied : deps.lookup file = some d) :
    ∃ tree, lib.lookup file = some tree ∧ match d with
      | .ordinary m others =>
        typed file = false ∧ LbnfDecode.decode tree = .ok m ∧ others = plain typed lib
      | .typed signature => typed file = true ∧
        ∃ k < n, ∃ src nested, ParametricAssembly.decompose tree = .ok src ∧
          dependencies typed lib k src.spine.imports = .ok nested ∧
          ParametricAssembly.read nested tree = .ok signature := by
  obtain ⟨before,after,entries,_⟩ := List.lookup_eq_some_iff.mp supplied
  have present : (file,d) ∈ deps := by rw [entries]; simp
  cases n with
  | zero =>
    cases imports with
    | nil => cases read; cases present
    | cons => cases read
  | succ k =>
    rw [dependencies] at read
    obtain ⟨item,_,offered⟩ := mapM_success_origin _ _ _ read _ present
    cases found : lib.lookup item.file with
    | none => simp [found] at offered
    | some tree =>
      simp only [found] at offered
      split at offered
      · rename_i active
        obtain ⟨src,first,h⟩ := bind_ok offered
        obtain ⟨nested,hs,h⟩ := bind_ok h
        obtain ⟨child,hc,eq⟩ := bind_ok h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
        exact ⟨tree,found,active,k,Nat.lt_succ_self k,src,nested,first,hs,hc⟩
      · rename_i inactive
        obtain ⟨m,parsed,eq⟩ := bind_ok offered
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
        exact ⟨tree,found,Bool.eq_false_iff.mpr inactive,parsed,rfl⟩

private theorem component {A : Type} {src : Source A} {e : Entry A} {site : Link} {layer : Layer A}
    (selected : ParametricAssembly.plan src = .ok e) (present : (site,layer) ∈ e.nodes) :
    ∃ target p, ParametricAssembly.applications src.spine = .ok (target,p) ∧
      ∃ occurrence ∈ p.parts, src.component occurrence = .ok (site,layer) := by
  unfold ParametricAssembly.plan at selected
  obtain ⟨⟨target,p⟩,hp,h⟩ := bind_ok selected
  obtain ⟨nodes,hc,eq⟩ := bind_ok h
  obtain rfl := Except.ok.inj eq
  exact ⟨target,p,hp,mapM_success_origin _ _ _ hc _ present⟩

theorem declared {A : Type} {src : Source A} {e : Entry A} {site : Link} {bs : List A}
    (selected : ParametricAssembly.plan src = .ok e) (present : (site,.own bs) ∈ e.nodes) :
    ∃ name target p, ParametricAssembly.applications src.spine = .ok (target,p) ∧
      ⟨site.id,[name],site.parents⟩ ∈ p.parts ∧ src.blocks.lookup name = some bs := by
  obtain ⟨target,p,graph,⟨i,key,parents⟩,issued,body⟩ := component selected present
  unfold Source.component at body
  dsimp only at body
  split at body
  · split at body <;> cases body
  · rename_i name
    split at body
    · rename_i found
      obtain ⟨rfl,own⟩ := Prod.mk.inj (Except.ok.inj body)
      obtain rfl := Layer.own.inj own
      exact ⟨name,target,p,graph,issued,found⟩
    · contradiction
  · contradiction

def provide (deps : ModuleGrammar.Polymorphic.Dependencies) :=
  ParametricAssembly.provide (fun file => (deps.lookup file).map Except.ok)
    ParametricAssembly.syntaxBlocks

structure Reading (typed : String → Bool) (lib : ModuleGrammar.Polymorphic.Library)
    (n : Nat) (tree : Atom) (i : Nat) (r : Written Rule) where
  src : Source Atom
  parsed : ParametricAssembly.decompose tree = .ok src
  deps : ModuleGrammar.Polymorphic.Dependencies
  resolved : dependencies typed lib n src.spine.imports = .ok deps
  e : Entry Atom
  selected : ParametricAssembly.plan src = .ok e
  address : Address (provide deps) e i r

variable {tree : Atom} {i : Nat} {r : Written Rule}

/-- The declaration at the selected ordinal is in the signature that
the named import actually supplied. -/
private theorem importedAt {e : Entry Atom} (a : Address (provide deps) e i r)
    {file name : String} (fromFile : a.layer = .imported file name) :
    ∃ d c, deps.lookup file = some d ∧ ParametricAssembly.select d name = .ok c ∧
      ∃ j : FamilyFormation.Position c.signature,
        j.val = a.occurrence.origin.position ∧
        quoteScheme moveRule (c.signature.rules.get j) = a.source ∧ a.later = [] := by
  have read := a.provision
  unfold provide at read
  rw [fromFile,ParametricAssembly.provide] at read
  cases found : deps.lookup file with
  | none => simp [found] at read
  | some d =>
    simp only [found,Option.map_some,bind,Except.bind] at read
    cases chosen : ParametricAssembly.select d name with
    | error msg => simp [chosen] at read
    | ok c =>
      simp only [chosen,pure,Except.pure,Except.ok.injEq] at read
      have here := a.introducedAt
      rw [← read] at here
      simp only [origins,ParametricJoins.contents,ParametricJoins.block,
        List.getElem?_map,Option.map_eq_some_iff,Prod.mk.injEq] at here
      obtain ⟨_,⟨row,pos,rfl⟩,same,empty⟩ := here
      obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp pos
      exact ⟨d,c,rfl,chosen,⟨_,bound⟩,rfl,same,empty.symm⟩

/-- An imported ordinary presentation supplies its actual elaboration.
A typed dependency contributes the declaration at the same ordinal in
its own selected entry. A local declaration ends at its named theory. -/
inductive Lineage (typed : String → Bool) (lib : ModuleGrammar.Polymorphic.Library) :
    Nat → Atom → Nat → Written Rule → Prop where
  | declared {n : Nat} {tree : Atom} {i : Nat} {r : Written Rule} (a : Reading typed lib n tree i r)
      {body : List Atom} {owner : String}
      (own : a.address.layer = .own body) (inTheory : a.src.blocks.lookup owner = some body) :
      Lineage typed lib n tree i r
  | ordinary {n : Nat} {tree : Atom} {i : Nat} {r : Written Rule} (a : Reading typed lib n tree i r)
      {file name : String} {child : Atom}
      {m : ModuleData} {lang : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source} {c : Context}
      {j : FamilyFormation.Position c.signature}
      (layer : a.address.layer = .imported file name)
      (lookup : lib.lookup file = some child) (ordinary : typed file = false)
      (decoded : LbnfDecode.decode child = .ok m)
      (selected : elaborateTheoryAuthored (plain typed lib) m [name] = .ok lang)
      (read : ParametricImports.ordinary lang = .ok c)
      (atPosition : j.val = a.address.occurrence.origin.position)
      (exactRule : quoteScheme moveRule (c.signature.rules.get j) = a.address.source) :
      Lineage typed lib n tree i r
  | imported {n : Nat} {tree : Atom} {i : Nat} {r : Written Rule} (a : Reading typed lib n tree i r)
      {file name : String} {child : Atom} {out : ParametricAssembly.Export} {k : Nat}
      (layer : a.address.layer = .imported file name)
      (lookup : lib.lookup file = some child) (family : typed file = true)
      (source : a.deps.lookup file = some (.typed out))
      (chosen : out.target = [name]) (earlier : k < n)
      (origin : Lineage typed lib k child a.address.occurrence.origin.position a.address.source) :
      Lineage typed lib n tree i r

theorem lineage {n : Nat} {tree : Atom} {deps : ModuleGrammar.Polymorphic.Dependencies} {src out}
    (parsed : ParametricAssembly.decompose tree = .ok src)
    (resolved : dependencies typed lib n src.spine.imports = .ok deps)
    (formed : ParametricAssembly.read deps tree = .ok out)
    (j : FamilyFormation.Position out.declarations.signature) :
    Lineage typed lib n tree j.val (quoteScheme moveRule (out.declarations.signature.rules.get j)) := by
  obtain ⟨base,e,issued,selected,all⟩ := grammar_origin formed
  obtain rfl := Except.ok.inj (parsed.symm.trans issued)
  obtain ⟨address⟩ := all j
  let a : Reading typed lib n tree j.val _ := ⟨_,issued,deps,resolved,e,selected,address⟩
  cases layer : address.layer with
  | own body =>
    have here := address.selected
    rw [layer] at here
    obtain ⟨name,_,_,_,_,label⟩ := declared selected here
    exact .declared a layer label
  | imported file name =>
    obtain ⟨d,c,lookup,read,position,same,body,_⟩ := importedAt address layer
    obtain ⟨child,seen,origin⟩ := dependency resolved lookup
    cases d with
    | ordinary m others =>
      obtain ⟨plainHead,decoded,rfl⟩ := origin
      obtain ⟨lang,chosen,read⟩ := (selects_iff ..).mp read
      exact .ordinary a (j := position) layer seen plainHead decoded chosen read same body
    | typed signature =>
      obtain ⟨head,k,lt,src',nested,decoded,imports,read'⟩ := origin
      obtain ⟨target,rfl⟩ := (selects_iff ..).mp read
      have previous := lineage decoded imports read' position
      refine .imported a layer seen head lookup target lt ?_
      change Lineage _ _ _ _ address.occurrence.origin.position address.source
      rw [← same,← body]
      exact previous
termination_by n

theorem from_files {docs : ModuleGrammar.Files Atom} {out}
    (selected : ModuleGrammar.Polymorphic.Selected typed docs out)
    (j : FamilyFormation.Position out.declarations.signature) :
    Lineage typed docs.library docs.library.length docs.main j.val
      (quoteScheme moveRule (out.declarations.signature.rules.get j)) := by
  obtain ⟨_,_,parsed,_,linked,ok⟩ := selected
  exact lineage parsed linked ok j

/-- One successful parse accounts for every rule in this particular
reading, including rules that were not needed by a chosen proof. -/
theorem from_source {R : ModuleGrammar.Reader} {input : ModuleGrammar.Files String}
    {p : ModuleGrammar.Reader.Parse} {stage : Nat} {c : Context}
    (seen : (p,c) ∈ R.enumerate input (ModuleGrammar.Declarations.polymorphic typed).read stage) :
    ∃ docs, R.fileTrees input p = some docs ∧
      ∀ i : FamilyFormation.Position c.signature,
        Lineage typed docs.library docs.library.length docs.main i.val
          (quoteScheme moveRule (c.signature.rules.get i)) := by
  obtain ⟨docs,parsed,read⟩ := Option.bind_eq_some_iff.mp
    ((R.enumerate_at ..).mp ⟨stage,seen⟩)
  obtain ⟨selected,issued,rfl⟩ := (ModuleGrammar.Declarations.read_iff ..).mp read
  exact ⟨docs,parsed,from_files issued⟩

#print axioms from_source
#print axioms declared
#print axioms lineage
#print axioms from_files

end Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.Dependencies
