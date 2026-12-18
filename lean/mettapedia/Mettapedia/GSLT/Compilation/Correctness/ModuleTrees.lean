module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleSearch

/-!
# Shared syntactic alternatives before the declaration reader

An ordinary source, a library with judgment blocks and a library of
parametric signatures all start with the same grammar. Keep the parse
certificates until the selected reading has checked the whole input.
This allows the language of a declaration to depend on its imports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

variable (R : Reader)

def Generates (text : String) (tree : Atom) : Prop :=
  ∃ xs, R.scan text = some xs ∧ ∃ t,
    Nonempty (R.plan.Recognizes xs t) ∧ project R.grammar.action xs t = some tree

def syntaxTree (text : String) (c : Certificate) : Option Atom := do
  let xs ← R.scan text
  project R.grammar.action xs (← R.plan.replay xs c)

theorem generates_iff (text : String) (tree : Atom) :
    R.Generates text tree ↔ ∃ c, R.syntaxTree text c = some tree := by
  constructor
  · rintro ⟨xs,scan,t,parsed,ok⟩
    obtain ⟨c,h⟩ := (R.plan.recognizes_iff xs t).mp parsed
    exact ⟨c,by simp [syntaxTree,scan,h,ok]⟩
  · rintro ⟨c,h⟩
    simp only [syntaxTree,bind,Option.bind_eq_some_iff] at h
    obtain ⟨xs,scan,t,parsed,ok⟩ := h
    exact ⟨xs,scan,t,(R.plan.recognizes_iff xs t).mpr ⟨c,parsed⟩,ok⟩

/-- Specializing the tree projection to the ordinary decoder recovers
the existing document reader, even on failed declarations. -/
theorem plain (text : String) (c : Certificate) :
    R.check text c = (R.syntaxTree text c).bind (fun t => (LbnfDecode.decodeDocument t).toOption) := by
  cases scan : R.scan text with
  | none => simp [check,syntaxTree,scan]
  | some xs =>
    cases replayed : R.plan.replay xs c <;> simp [check,syntaxTree,decode,scan,replayed]

def trees : Texts → List Certificate → Option (List (String × Atom))
  | [], [] => some []
  | (key,text) :: tail,c :: cs => do
    let tree ← R.syntaxTree text c
    return (key,tree) :: (← trees tail cs)
  | _,_ => none

def Parses (input : Files String) (docs : Files Atom) : Prop :=
  List.Forall₂ (fun f a => f.1 = a.1 ∧ R.Generates f.2 a.2) input.library docs.library ∧
  R.Generates input.main docs.main

def fileTrees (input : Files String) (p : Parse) : Option (Files Atom) := do
  return ⟨← R.trees input.library p.imports, ← R.syntaxTree input.main p.main⟩

theorem trees_iff (files : Texts) (docs : List (String × Atom)) :
    (∃ cs, R.trees files cs = some docs) ↔
      List.Forall₂ (fun f a => f.1 = a.1 ∧ R.Generates f.2 a.2) files docs := by
  induction files generalizing docs with
  | nil =>
    constructor
    · rintro ⟨_|⟨c,cs⟩,h⟩
      · obtain rfl := Option.some.inj h
        exact .nil
      · contradiction
    · intro h
      cases h
      exact ⟨[],rfl⟩
  | cons file tail ih =>
    obtain ⟨k,s⟩ := file
    constructor
    · rintro ⟨_|⟨c,cs⟩,h⟩
      · contradiction
      simp only [trees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨x,seen,more,rest,rfl⟩ := h
      exact .cons ⟨rfl,(R.generates_iff _ _).mpr ⟨c,seen⟩⟩ ((ih more).mp ⟨cs,rest⟩)
    · intro h
      cases h with
      | @cons _ head _ more matched rest =>
        obtain ⟨k',x⟩ := head
        obtain ⟨eq,hx⟩ := matched
        change k = k' at eq
        subst k'
        obtain ⟨c,seen⟩ := (R.generates_iff s x).mp hx
        obtain ⟨cs,ok⟩ := (ih more).mpr rest
        exact ⟨c :: cs, by simp [trees,seen,ok]⟩

theorem fileTrees_iff (input : Files String) (docs : Files Atom) :
    (∃ p, R.fileTrees input p = some docs) ↔ R.Parses input docs := by
  rw [Parses,← R.trees_iff,R.generates_iff]
  obtain ⟨lib,root⟩ := docs
  constructor
  · rintro ⟨⟨cs,c⟩,h⟩
    simp only [fileTrees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Files.mk.injEq] at h
    obtain ⟨_,u,_,v,rfl,rfl⟩ := h
    exact ⟨⟨cs,u⟩,⟨c,v⟩⟩
  · rintro ⟨⟨cs,u⟩,⟨c,v⟩⟩
    exact ⟨⟨cs,c⟩,by simp [fileTrees,u,v]⟩

theorem syntax_eventually {text : String} {c : Certificate} {tree : Atom}
    (seen : R.syntaxTree text c = some tree) : ∃ n, ∀ m ≥ n, c ∈ R.parses text m := by
  simp only [syntaxTree,bind,Option.bind_eq_some_iff] at seen
  obtain ⟨_,scan,_,parsed,_⟩ := seen
  exact R.certificate_eventually scan parsed

theorem trees_eventually {source : Texts} {cs : List Certificate} {docs : List (String × Atom)}
    (seen : R.trees source cs = some docs) : ∃ n, ∀ m ≥ n, cs ∈ R.choices source m := by
  induction source generalizing cs docs with
  | nil =>
    cases cs with
    | nil => exact ⟨0,fun _ _ => by simp [choices]⟩
    | cons => contradiction
  | cons file rest ih =>
    obtain ⟨key,text⟩ := file
    cases cs with
    | nil => contradiction
    | cons c tail =>
      simp only [trees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
      obtain ⟨_,first,_,more,_⟩ := seen
      obtain ⟨i,u⟩ := R.syntax_eventually first
      obtain ⟨j,v⟩ := ih more
      refine ⟨max i j,fun m le => ?_⟩
      rw [choices,List.mapM_cons]
      exact List.mem_flatMap.mpr ⟨c,u m (by omega),
        List.mem_flatMap.mpr ⟨tail,v m (by omega),List.mem_singleton_self _⟩⟩

variable (input : Files String) {A : Type}

/-- Check each tuple of certificates on the original documents.
A rejected interpretation removes just that tuple. -/
def interpret (read : Files Atom → Option A) (p : Parse) : Option A :=
  (R.fileTrees input p).bind read

def enumerate (read : Files Atom → Option A) (n : Nat) : List (Parse × A) :=
  (R.choices input.library n).flatMap fun lib =>
    (R.parses input.main n).filterMap fun c =>
      let p : Parse := ⟨lib,c⟩
      (R.interpret input read p).map (fun a => (p,a))

theorem interpret_iff (read : Files Atom → Option A) (a : A) :
    (∃ p, R.interpret input read p = some a) ↔
      ∃ docs, R.Parses input docs ∧ read docs = some a := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨docs,seen,ok⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨docs,(R.fileTrees_iff _ _).mp ⟨p,seen⟩,ok⟩
  · rintro ⟨docs,seen,ok⟩
    obtain ⟨p,h⟩ := (R.fileTrees_iff _ _).mpr seen
    exact ⟨p,Option.bind_eq_some_iff.mpr ⟨docs,h,ok⟩⟩

theorem enumerate_at (read : Files Atom → Option A) (p : Parse) (a : A) :
    (∃ n, (p,a) ∈ R.enumerate input read n) ↔ R.interpret input read p = some a := by
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨_,_,main⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,recorded⟩ := List.mem_filterMap.mp main
    obtain ⟨_,hit,same⟩ := Option.map_eq_some_iff.mp recorded
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact hit
  · intro h
    obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp h
    simp only [fileTrees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
    obtain ⟨_,files,_,main,_⟩ := seen
    obtain ⟨i,u⟩ := R.trees_eventually files
    obtain ⟨j,v⟩ := R.syntax_eventually main
    exact ⟨max i j,List.mem_flatMap.mpr ⟨p.imports,u _ (le_max_left _ _),
      List.mem_filterMap.mpr ⟨p.main,v _ (le_max_right _ _),
        Option.map_eq_some_iff.mpr ⟨a,h,rfl⟩⟩⟩⟩

theorem enumerate_iff (read : Files Atom → Option A) (a : A) :
    (∃ n p, (p,a) ∈ R.enumerate input read n) ↔
      ∃ docs, R.Parses input docs ∧ read docs = some a := by
  rw [exists_comm,← interpret_iff]
  exact exists_congr fun p => R.enumerate_at input read p a


variable (rounds : Nat)

def tags (text : String) : Option (List Certificate) :=
  match R.scan text with
  | none => some []
  | some xs => R.plan.candidates xs rounds

theorem tags_contain {text : String} {cs : List Certificate} {c : Certificate} {tree : Atom}
    (finished : R.tags rounds text = some cs) (h : R.syntaxTree text c = some tree) : c ∈ cs := by
  simp only [syntaxTree,bind,Option.bind_eq_some_iff] at h
  obtain ⟨xs,scan,_,parsed,_⟩ := h
  rw [tags,scan] at finished
  exact R.plan.candidates_complete finished parsed

def importTags : Texts → Option (List (List Certificate))
  | [] => some [[]]
  | (_,text) :: tail =>
    (R.tags rounds text).bind fun heads =>
    (importTags tail).map fun rest =>
      heads.flatMap fun head => rest.map (head :: ·)

theorem importTags_contain {source : Texts} {options : List (List Certificate)}
    {cs : List Certificate} {docs : List (String × Atom)}
    (finished : R.importTags rounds source = some options) (h : R.trees source cs = some docs) :
    cs ∈ options := by
  induction source generalizing options cs docs with
  | nil =>
    obtain rfl := Option.some.inj finished
    cases cs with
    | nil => exact List.mem_singleton_self _
    | cons => contradiction
  | cons file rest ih =>
    obtain ⟨_,text⟩ := file
    cases cs with
    | nil => contradiction
    | cons c tail =>
      obtain ⟨heads,ok,more⟩ := Option.bind_eq_some_iff.mp finished
      obtain ⟨further,ready,rfl⟩ := Option.map_eq_some_iff.mp more
      simp only [trees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨_,first,_,rest,_⟩ := h
      exact List.mem_flatMap.mpr ⟨c,R.tags_contain rounds ok first,
        List.mem_map.mpr ⟨tail,ih ready rest,rfl⟩⟩

def packed (read : Files Atom → Option A) : Option (List (Parse × A)) :=
  (R.importTags rounds input.library).bind fun libs =>
  (R.tags rounds input.main).map fun roots =>
    libs.flatMap fun lib => roots.filterMap fun c =>
      let p : Parse := ⟨lib,c⟩
      (R.interpret input read p).map (fun a => (p,a))

theorem packed_at {read : Files Atom → Option A} {answers : List (Parse × A)}
    (done : R.packed input rounds read = some answers) (p : Parse) (a : A) :
    (p,a) ∈ answers ↔ R.interpret input read p = some a := by
  obtain ⟨libs,lib,more⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨roots,main,rfl⟩ := Option.map_eq_some_iff.mp more
  constructor
  · intro m
    obtain ⟨_,_,root⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,recorded⟩ := List.mem_filterMap.mp root
    obtain ⟨_,hit,same⟩ := Option.map_eq_some_iff.mp recorded
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact hit
  · intro h
    obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp h
    simp only [fileTrees,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
    obtain ⟨_,files,_,root,_⟩ := seen
    exact List.mem_flatMap.mpr ⟨p.imports,R.importTags_contain rounds lib files,
      List.mem_filterMap.mpr ⟨p.main,R.tags_contain rounds main root,
        Option.map_eq_some_iff.mpr ⟨a,h,rfl⟩⟩⟩

theorem packed_iff {read : Files Atom → Option A} {answers : List (Parse × A)}
    (done : R.packed input rounds read = some answers) (a : A) :
    (∃ p, (p,a) ∈ answers) ↔ ∃ docs, R.Parses input docs ∧ read docs = some a := by
  rw [← interpret_iff]
  exact exists_congr fun p => R.packed_at input rounds done p a


/-- The ordinary module evaluator is a specialization of the shared
tree traversal. This includes failed lexical choices and bad imports. -/
def documents (docs : List (String × Atom)) : Option Library :=
  docs.mapM fun pair => (LbnfDecode.decodeDocument pair.2).toOption.map (pair.1,·)

theorem read_library (files : Texts) (cs : List Certificate) :
    (R.trees files cs).bind documents = R.library files cs := by
  induction files generalizing cs with
  | nil => cases cs <;> rfl
  | cons file rest ih =>
    obtain ⟨name,text⟩ := file
    cases cs with
    | nil => rfl
    | cons c tail =>
      rw [trees,library,R.plain,← ih tail]
      cases first : R.syntaxTree text c <;> cases rest : R.trees rest tail <;>
        simp [documents,List.mapM_cons]
      rename_i a xs
      cases (LbnfDecode.decodeDocument a).toOption <;> simp
      generalize (List.mapM _ xs : Option Library) = lib
      cases lib <;> rfl

def readFiles (docs : Files Atom) : Option (Files Document) := do
  return ⟨← documents docs.library, ← (LbnfDecode.decodeDocument docs.main).toOption⟩

theorem read_files (p : Parse) :
    (R.fileTrees input p).bind readFiles = R.load input p.imports p.main := by
  rw [load,← R.read_library,R.plain]
  cases u : R.trees input.library p.imports <;> cases v : R.syntaxTree input.main p.main <;>
    simp [fileTrees,readFiles,u,v]
  rename_i xs a
  cases (LbnfDecode.decodeDocument a).toOption <;> rfl

def ordinary (policy : ApplicationPolicy) (docs : Files Atom) : Option Entry :=
  (readFiles docs).bind fun ds => Entry.choose ds policy

theorem interpret_ordinary (policy : ApplicationPolicy) (p : Parse) :
    R.interpret input (ordinary policy) p = R.entry input policy p := by
  rw [entry,← R.read_files,Option.bind_assoc]
  rfl

theorem ordinary_enumeration (policy : ApplicationPolicy) (n : Nat) :
    R.enumerate input (ordinary policy) n = R.entriesAt input policy n := by
  simp only [enumerate,entriesAt,R.interpret_ordinary]

theorem ordinary_chart (policy : ApplicationPolicy)
    {out candidate : List (Parse × Entry)}
    (typed : R.packed input rounds (ordinary policy) = some candidate)
    (bare : R.entries rounds input policy = some out)
    (p : Parse) (e : Entry) : (p,e) ∈ candidate ↔ (p,e) ∈ out := by
  rw [R.packed_at input rounds typed,R.interpret_ordinary,R.entry_mem rounds bare]

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader
