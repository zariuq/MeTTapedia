module

public import Mettapedia.GSLT.Compilation.EvaluationFlatSourceRows
public import Mettapedia.GSLT.Compilation.EvaluationEmissionHygiene
public import Mettapedia.GSLT.LanguageDef.ModuleSource.FreshJoinCertificate
import all Init.Data.Repr

/-! # The real module insertion of a closed evaluator presentation

The ordinary evaluator builds its theory from an empty scope and instantiates
it once. Fresh declaration keys license concatenation at each block. The
result records every declared type and constructor, and exactly the authored
rewrite list after scope-aware resolution of nullary constructors.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace BlockProvenance
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource
open FreshJoinCertificate (origins keys sortName termName rewriteName withTypes withTerms withRewrites)
open LanguageDef.ModuleSource.StaticInterface.Blocks (empty tag)

def program (name th : String) (ds : List TypeDecl) (gs : List GrammarRule) (rs : List RewriteRule) : Module :=
  LanguageDef.ModuleSource.Module.mk [] name [⟨th,[],.extend none [.types ds,.terms gs,.equations [],.rewrites rs]⟩] (some ([th],[]))

def stored (ds : List TypeDecl) (gs : List GrammarRule) (rs : List RewriteRule) :=
  withRewrites 0 (withTerms 0 (withTypes 0 empty ds) gs) rs

def uniqueHeaders (ds : List TypeDecl) (gs : List GrammarRule) (rs : List RewriteRule) : Prop :=
  ((ds.map sortName ++ gs.map termName) ++ (rs.map RewriteRule.name).map rewriteName).Nodup

private theorem prefix_unique (prefix_ : String) {xs : List String} (ok : xs.Nodup) :
    (xs.map (prefix_ ++ ·)).Nodup := ok.map (fun _ _ h => (String.append_right_inj _).mp h)

private theorem separate {x y : String} (a b : Char) (diff : a ≠ b) :
    String.singleton a ++ ":" ++ x ≠ String.singleton b ++ ":" ++ y := by
  intro eq
  have hh := congrArg (fun s : String => s.toList.head?) eq
  exact diff (by simpa using hh)

/-- The three row kinds use distinct namespaces, even when a sort, constructor
and rewrite share a display name. -/
theorem uniqueHeaders_of_names {ds : List TypeDecl} {gs : List GrammarRule} {rs : List RewriteRule}
    (types : (ds.map TypeDecl.name).Nodup) (terms : (gs.map GrammarRule.label).Nodup)
    (rules : (rs.map RewriteRule.name).Nodup) : uniqueHeaders ds gs rs := by
  let d := ds.map TypeDecl.name
  let g := gs.map GrammarRule.label
  let r := rs.map RewriteRule.name
  change ((ds.map (fun x => toString (0 : Nat) ++ ":" ++ x.name) ++ gs.map (fun x => toString (1 : Nat) ++ ":" ++ x.label)) ++ r.map ((toString (3 : Nat) ++ ":") ++ ·)).Nodup
  rw [show toString (0 : Nat) ++ ":" = "0:" by decide,show toString (1 : Nat) ++ ":" = "1:" by decide,
    show toString (3 : Nat) ++ ":" = "3:" by decide]
  have rewriteKeys : ((d.map ("0:" ++ ·) ++ g.map ("1:" ++ ·)) ++ r.map ("3:" ++ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨prefix_unique _ types,prefix_unique _ terms,?_⟩,prefix_unique _ rules,?_⟩
    · rintro a ha b hb rfl
      obtain ⟨x,_,e⟩ := List.mem_map.mp ha
      obtain ⟨y,_,f⟩ := List.mem_map.mp hb
      exact separate '0' '1' (by decide) (e.trans f.symm)
    · rintro a ha b hb rfl
      obtain ⟨z,_,e⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨x,_,f⟩ := List.mem_map.mp h; exact separate '0' '3' (by decide) (f.trans e.symm)
      · obtain ⟨x,_,f⟩ := List.mem_map.mp h; exact separate '1' '3' (by decide) (f.trans e.symm)
  simpa only [d,g,List.map_map,Function.comp_def] using rewriteKeys

private theorem eqs_empty (inst : Nat) (v : Value) (fresh : FreshJoinCertificate.freshRewrites inst v [] = true) :
    applyBlock inst v (.equations []) = .ok v := by
  change applyBlock inst v (.rewrites []) = .ok v
  simpa [withRewrites,Lexical.Collections.scopes] using FreshJoinCertificate.apply_rewrites fresh

private theorem applied_blocks (ds : List TypeDecl) (gs : List GrammarRule) (rs : List RewriteRule)
    (fresh : uniqueHeaders ds gs rs) :
    [Block.types ds,.terms gs,.equations [],.rewrites rs].foldlM (applyBlock 0) empty = .ok (stored ds gs rs) := by
  have hs := FreshJoinCertificate.three_blocks 0 empty ds gs (rs.map RewriteRule.name) rfl
    (by simpa only [keys,empty,List.map_nil,List.nil_append,uniqueHeaders] using fresh)
  have noLast := (FreshJoinCertificate.three_blocks 0 empty ds gs [] rfl (by
    simp only [keys,empty,List.map_nil,List.nil_append,List.append_nil]
    exact fresh.of_append_left)).2.2
  simp [List.foldlM_cons,FreshJoinCertificate.apply_types hs.1,FreshJoinCertificate.apply_terms hs.2.1,eqs_empty _ _ noLast,
    FreshJoinCertificate.apply_rewrites hs.2.2,stored,bind,Except.bind,pure,Except.pure]

/-- Successful insertion of these source blocks gives the exact value of
the ordinary theory application, including its source name and tag. -/
theorem application (name th : String) (ds : List TypeDecl) (gs : List GrammarRule) (rs : List RewriteRule)
    (fresh : uniqueHeaders ds gs rs) :
    applyTheory [] (program name th ds gs rs) [th] [] = .ok (name ++ "." ++ th,tag (name ++ "." ++ th) (stored ds gs rs)) := by
  let owner := name ++ "." ++ th
  let bs : List Block := [.types ds,.terms gs,.equations [],.rewrites rs]
  let theory : Theory := ⟨th,[],.extend none bs⟩
  let m := program name th ds gs rs
  obtain ⟨c,made⟩ : ∃ c, LanguageDef.ModuleSource.closure [] owner theory = .ok c := by exact ⟨_,rfl⟩
  have scope : theoriesOf [] 1 m = .ok [([th],c)] := by
    change theoriesOf [] 1 ⟨[],name,[theory],some ([th],[])⟩ = _
    simp [theoriesOf,owner,theory,bs] at made ⊢
    grind [bind,Except.bind,pure,Except.pure]
  have found : lookupTheory {theories := [([th],c)]} [th] = .ok c := by simp [lookupTheory]
  have body : evalExpr ⟨[],[]⟩ 0 theory.body 1 = .ok (stored ds gs rs,1) := by
    have blocks := applied_blocks ds gs rs fresh
    change evalExpr ⟨[],[]⟩ 0 (.extend none [Block.types ds,.terms gs,.equations [],.rewrites rs]) 1 = _
    unfold empty at blocks
    simp only [evalExpr,bind,StateT.bind,pure,StateT.pure,Except.bind,Except.pure,blocks]
    rfl
  have call := StaticInterface.Blocks.closed_call (inst := 0) (ts := []) rfl made body
  have run := StaticInterface.Blocks.empty_arguments (scope := {theories := [([th],c)]}) (inst := 0) found call
  have cname : c.name = owner := by
    unfold LanguageDef.ModuleSource.closure at made
    simp only [theory,List.mapM_nil,pure,Except.pure,bind,Except.bind,Except.ok.injEq] at made
    cases made; rfl
  change applyTheory [] m [th] [] = _
  unfold applyTheory
  simp [scope,found,StateT.run',run,bind,Except.bind,pure,Except.pure,cname,owner]

def labels (gs : List GrammarRule) := gs.filterMap fun g => if g.params.isEmpty && Pattern.literalHead g.label == g.label then some g.label else none

private theorem stored_rows (owner : String) (ds : List TypeDecl) (gs : List GrammarRule) (rs : List RewriteRule) :
    flattenRaw owner (tag owner (stored ds gs rs)) =
      { name := owner, types := ds, terms := gs, equations := [], rewrites := rs.map (Lexical.readRule (labels gs)) } := by
  simp [flattenRaw,stored,tag,withRewrites,withTerms,withTypes,empty,FreshJoinCertificate.typeItems,
    FreshJoinCertificate.termItems,newItem,Lexical.rewrite,nullaries,labels,List.filterMap_append,List.filterMap_map,
    List.filterMap_eq_map']

/-- Raw source keys suffice to identify all original declaration bodies at
the ordinary public entry. Variable resolution is displayed explicitly. -/
theorem read_rows (name th : String) (ds : List TypeDecl) (gs : List GrammarRule) (rs : List RewriteRule)
    (fresh : uniqueHeaders ds gs rs) :
    withEntry [] (program name th ds gs rs) (fun key value => .ok (flattenRaw key value)) =
      .ok { name := name ++ "." ++ th, types := ds, terms := gs, equations := [], rewrites := rs.map (Lexical.readRule (labels gs)) } := by
  have start := application name th ds gs rs fresh
  unfold withEntry
  change (do let pair ← applyTheory [] (program name th ds gs rs) [th] []; pure (flattenRaw pair.1 pair.2)) = _
  rw [start]
  exact congrArg Except.ok (stored_rows _ ds gs rs)

end BlockProvenance
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
