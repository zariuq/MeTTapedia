module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedDiscovery

/-!
# Reading a movement theory joined to dependent inference

A parse selects the movement and inference components together. One
finite bound covers the parse, the typing of the declarations and local
context, the ordered table of calls and the actual computation. Every
successful answer admits separate replay of the cited judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar ModuleGrammar.Notation
open IndexedOperational.OperationalColimits (Test)
open JointDerivation.Search (through later)
open RelationReads (Use)

structure Selection where
  files : Files Atom
  reading : Reading files

abbrev Scope := (a : Selection) → Caller a.reading.conditions

def closedScope : Scope := fun a => Caller.empty a.reading.conditions

namespace Selection

variable (R : Reader) (input : Files String)

/-- Keep the certificate for the selected parse and both applications. -/
def choices (n : Nat) : List (Reader.Parse × Selection) :=
  (through (R.enumerate input some) n).flatMap fun p =>
    (read p.2).toOption.toList.map fun r => (p.1, ⟨p.2,r⟩)

theorem choices_at (p : Reader.Parse) (a : Selection) (n : Nat) :
    (p,a) ∈ choices R input n ↔
      (p,a.files) ∈ through (R.enumerate input some) n := by
  constructor
  · intro present
    obtain ⟨⟨parse,f⟩,atLevel,found⟩ := List.mem_flatMap.mp present
    obtain ⟨_,_,h⟩ := List.mem_map.mp found
    cases h
    exact atLevel
  · intro atLevel
    exact List.mem_flatMap.mpr ⟨(p,a.files),atLevel,
      List.mem_map.mpr ⟨a.reading,by simp [a.reading.found,Except.toOption],rfl⟩⟩

theorem eventual (a : Selection) :
    (∃ p k, ∀ n ≥ k, (p,a) ∈ choices R input n) ↔
      R.Parses input a.files := by
  constructor
  · rintro ⟨p,k,found⟩
    have parsed := (choices_at _ _ _ _ _).mp (found k le_rfl)
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp parsed
    obtain ⟨docs,ok,same⟩ := (R.enumerate_iff input some a.files).mp ⟨i,p,hit⟩
    exact Option.some.inj same ▸ ok
  · intro parse
    obtain ⟨k,p,hit⟩ := (R.enumerate_iff input some a.files).mpr ⟨_,parse,rfl⟩
    exact ⟨p,k,fun n le => (choices_at _ _ _ _ _).mpr (later hit n le)⟩

end Selection

namespace ModuleRun

variable (text : String) (input : Files String) (env : Engine.RelationEnv)
  (scope : Scope) (s : Pattern) (what : Test)

def answers (n : Nat) : Option (List (Reader.Parse × Selection × Nat × List Use × Pattern)) :=
  (readGrammar text).map fun R =>
    (Selection.choices R input n).flatMap fun c =>
      let γ := scope c.2
      ((List.range (n+1)).filter γ.ready).flatMap fun h =>
        (c.2.reading.results env γ s what n).map fun result => (c.1,c.2,h,result)

def Seen (p : Reader.Parse) (a : Selection) (h : Nat) (us : List Use) (z : Pattern) (n : Nat) :=
  ∃ result, answers text input env scope s what n = some result ∧ (p,a,h,us,z) ∈ result

theorem seen_at (p : Reader.Parse) (a : Selection) (h : Nat) (us : List Use) (z : Pattern) (n : Nat) :
    Seen text input env scope s what p a h us z n ↔
      (∃ R, readGrammar text = some R ∧ (p,a) ∈ Selection.choices R input n) ∧
        h ≤ n ∧ (scope a).ready h ∧ (us,z) ∈ a.reading.results env (scope a) s what n := by
  constructor
  · rintro ⟨out,done,present⟩
    obtain ⟨R,read,rfl⟩ := Option.map_eq_some_iff.mp done
    obtain ⟨⟨parse,theory⟩,selected,m⟩ := List.mem_flatMap.mp present
    obtain ⟨k,formed,b⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨v,u⟩,hit,same⟩ := List.mem_map.mp b
    cases same
    obtain ⟨le,ok⟩ := List.mem_filter.mp formed
    exact ⟨⟨R,read,selected⟩,Nat.le_of_lt_succ (List.mem_range.mp le),ok,hit⟩
  · rintro ⟨⟨R,grammar,parse⟩,le,ok,hit⟩
    refine ⟨_,Option.map_eq_some_iff.mpr ⟨R,grammar,rfl⟩, List.mem_flatMap.mpr ⟨(p,a),parse,?_⟩⟩
    exact List.mem_flatMap.mpr ⟨h,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le le),ok⟩,
      List.mem_map.mpr ⟨(us,z),hit,rfl⟩⟩

def Allows (a : Selection) (z : Pattern) :=
  (∃ fmt, readFormat text = some fmt ∧ fmt.parser.Parses input a.files) ∧
    (scope a).ValidAt ∧
    what.holds ((a.reading.calculus env).source (scope a)) s z

theorem sound {p a h us z n} (seen : Seen text input env scope s what p a h us z n) :
    Allows text input env scope s what a z ∧
      ∃ cs : List (CitationFor a.reading.conditions),
        cs.map (·.use) = us ∧ cs.all (verified (scope a)) := by
  obtain ⟨⟨R,reader,parse⟩,_,formed,hit⟩ := (seen_at _ _ _ _ _ _ _ _ _ _ _ _).mp seen
  have ready := (scope a).ready_iff.mp ⟨h,formed⟩
  obtain ⟨fmt,source,rfl⟩ := (readGrammar_iff _ _).mp reader
  have parsed := (Selection.choices_at _ _ _ _ _).mp parse
  obtain ⟨i,_,found⟩ := List.mem_flatMap.mp parsed
  obtain ⟨docs,ok,same⟩ := (fmt.parser.enumerate_iff input some a.files).mp ⟨i,p,found⟩
  exact ⟨⟨⟨fmt,source,Option.some.inj same ▸ ok⟩, ready,
    (a.reading.results_iff env (scope a) s what z).mp ⟨n,us,hit⟩⟩,
    a.reading.citations env (scope a) s what ready hit⟩

theorem eventually {a z} (ok : Allows text input env scope s what a z) :
    ∃ p h us k, ∀ n ≥ k, Seen text input env scope s what p a h us z n := by
  obtain ⟨⟨fmt,source,parsed⟩,formed,answer⟩ := ok
  have reader := (readGrammar_iff text fmt.parser).mpr ⟨fmt,source,rfl⟩
  obtain ⟨p,i,parse⟩ := (Selection.eventual fmt.parser input a).mpr parsed
  obtain ⟨h,ready⟩ := (scope a).ready_iff.mpr formed
  obtain ⟨us,j,answers⟩ := a.reading.eventual env (scope a) s what answer
  refine ⟨p,h,us,max (max i h) j,fun n le => (seen_at _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_⟩
  exact ⟨⟨_,reader,parse n (by omega)⟩, by omega, ready,answers n (by omega)⟩

theorem source_iff (a : Selection) (z : Pattern) :
    (∃ p h us n, Seen text input env scope s what p a h us z n) ↔ Allows text input env scope s what a z := by
  constructor
  · rintro ⟨p,h,us,n,seen⟩
    exact (sound _ _ _ _ _ _ seen).1
  · intro valid
    obtain ⟨p,h,us,k,seen⟩ := eventually _ _ _ _ _ _ valid
    exact ⟨p,h,us,k,seen k le_rfl⟩

/-- The parameter of a parse is the source document itself. There
is no additional assumption that the search found the reading. -/
theorem observation (z : Pattern) :
    (∃ p a h us n, Seen text input env scope s what p a h us z n) ↔
      ∃ fmt files, ∃ r : Reading files, readFormat text = some fmt ∧
        fmt.parser.Parses input files ∧ (scope ⟨files,r⟩).ValidAt ∧
          what.holds ((r.calculus env).source (scope ⟨files,r⟩)) s z := by
  constructor
  · rintro ⟨p,⟨files,r⟩,h,us,n,yes⟩
    obtain ⟨⟨fmt,reading,parsed⟩,valid,holds⟩ := (sound _ _ _ _ _ _ yes).1
    exact ⟨fmt,files,r,reading,parsed,valid,holds⟩
  · rintro ⟨fmt,files,r,reading,parsed,valid,holds⟩
    obtain ⟨p,h,us,n,yes⟩ := (source_iff text input env scope s what ⟨files,r⟩ z).mpr
      ⟨⟨fmt,reading,parsed⟩,valid,holds⟩
    exact ⟨p,⟨files,r⟩,h,us,n,yes⟩

#print axioms observation
#print axioms source_iff

end ModuleRun
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards
