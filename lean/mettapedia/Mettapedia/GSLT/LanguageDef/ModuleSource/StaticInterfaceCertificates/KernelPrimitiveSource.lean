module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodonData
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews

public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodonData
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodonData
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
public section

/-! # The primitive interface and the kernel passed to LeanExport.AST

The two closed theories build their declaration blocks in a fresh instance.
The numeric origin can vary with the enclosing call. The extracted syntax
and the interface's expected lexical closure are independent of that choice.
-/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 32768
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive
open Mettapedia.OSLF.MeTTaIL.Syntax
open Blocks FreshJoinCertificate

def primRow : Theory := KernelPrim.module.theories.head?.getD ⟨"",[],.extend none []⟩
def primName := "KernelPrim.Prim"
def kernelName := "MegalodonTerms.Syntax"

private def package (n : Nat) (row : Theory) :=
  withRewrites n (withTerms n (withTypes n empty (typeRows row)) (constructors row)) (finalRules row)

def required := tag primName (package 0 primRow)
def supplied (n : Nat) := tag kernelName (package n Certificate.row)

/-- The two relevant lexical environments, as built by the positive application policy. -/
def bridgeScope := (theoriesOf Source.library (Source.library.length+1) Source.module
  .positiveInclusion).toOption.getD []
def exportScope := (theoriesOf Source.library Source.library.length
  {LeanExport.module with theories := LeanExport.module.theories.take 1} .positiveInclusion).toOption.getD []
def expected := (lookupTheory ⟨exportScope,[]⟩ ["prim","Prim"]).toOption.getD fallback
def kernel := (lookupTheory ⟨bridgeScope,[]⟩ ["mgk","Syntax"]).toOption.getD fallback

theorem bridge_scope : theoriesOf Source.library (Source.library.length+1) Source.module
    .positiveInclusion = .ok bridgeScope := by rfl

theorem ast_scope : theoriesOf Source.library Source.library.length
    {LeanExport.module with theories := LeanExport.module.theories.take 1} .positiveInclusion =
      .ok exportScope := by rfl

theorem formal :
    (LeanExport.module.theories[1]?).map (fun row => (row.name,row.params.map (fun p => (p.name,p.theory)))) =
      some ("AST",[("p",["prim","Prim"])]) ∧
    lookupTheory ⟨exportScope,[]⟩ ["prim","Prim"] = .ok expected ∧ expected.name = primName ∧
      expected.params = [] := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem offered : lookupTheory ⟨bridgeScope,[]⟩ ["mgk","Syntax"] = .ok kernel := by rfl

private theorem close {ts : List (Path × Closure)} {row : Theory} {owner : String} {c : Closure}
    (params : row.params = []) (made : closure ts owner row .positiveInclusion = .ok c)
    (shape : row.body = .extend (some (.extend none []))
      [Block.types (typeRows row),Block.terms (constructors row) [],Block.rewrites (finalRules row)])
    (keysDistinct : (((keys empty ++ (typeRows row).map sortName) ++
      (constructors row).map termName) ++ ((finalRules row).map (·.name)).map rewriteName).Nodup)
    (n : Nat) : c.run [] n = .ok (tag owner (package n row),n+1) := by
  obtain ⟨ds,ts',rs⟩ := three_blocks n empty (typeRows row) (constructors row)
    ((finalRules row).map (·.name)) rfl keysDistinct
  have body : evalExpr ⟨ts,[]⟩ n row.body (n+1) = .ok (package n row,n+1) := by
    rw [shape]
    exact empty_body (after_blocks (first_blocks ds ts') rs)
  unfold closure at made
  simp only [params,List.mapM_nil,pure,Except.pure,bind,Except.bind,Except.ok.injEq] at made
  subst c
  simp [liftExcept,bind,StateT.bind,pure,StateT.pure,fresh,modifyGet,MonadStateOf.modifyGet,
    StateT.modifyGet,body,Except.bind,Except.pure,tag]

theorem formal_value : expected.run [] 0 = .ok (required,1) := by
  apply close (ts := []) (row := primRow) (by rfl) (by rfl) (by rfl) _ 0
  decide +kernel

theorem offered_value (n : Nat) : kernel.run [] n = .ok (supplied n,n+1) := by
  apply close (ts := []) (row := Certificate.row) (by rfl) (by rfl) (by rfl) _ n
  rw [Certificate.sortsKnown,Certificate.constructorsKnown]
  change (((keys empty ++ Certificate.written.types.map sortName) ++ Certificate.written.terms.map termName) ++
    (Certificate.rs.map (·.name)).map rewriteName).Nodup
  rw [Certificate.namesKnown]
  exact Certificate.distinct

def ast := LeanExport.module.theories[1]?.getD ⟨"",[],.extend none []⟩

theorem lexical_call : ∃ c,
    lookupTheory ⟨bridgeScope,[]⟩ ["le","AST"] = .ok c ∧
    closure exportScope "LeanExport.AST" ast .positiveInclusion = .ok c := by
  exact ⟨(lookupTheory ⟨bridgeScope,[]⟩ ["le","AST"]).toOption.getD fallback,rfl,rfl⟩

theorem reading_calls :
    (Source.module.theories[2]?).map (·.body) = some (.apply ["ReadingOver"] [.apply ["mgk","Syntax"] []]) ∧
    ((Source.module.theories[1]?).bind fun row => match row.body with
      | .extend base _ => base | _ => none) = some (.apply ["le","AST"] [.ref "base"]) := by
  exact ⟨rfl,rfl⟩

private theorem unpack (n : Nat) (row : Theory) (owner : String) :
    flattenRaw owner (tag owner (package n row)) =
      ({ LanguageDef.Source.empty owner with
         «types» := typeRows row, terms := constructors row, «rewrites» := (finalRules row).map
           (Lexical.readRule (nullaries (withTerms n (withTypes n empty (typeRows row)) (constructors row)))) } :
           LanguageDef.Source) := by
  simp [flattenRaw,tag,package,withRewrites,withTerms,withTypes,termItems,typeItems,empty,newItem,
    List.filterMap_map,LanguageDef.Source.empty,Lexical.rewrite]

private theorem nullaries_independent (n : Nat) (row : Theory) :
    nullaries (withTerms n (withTypes n empty (typeRows row)) (constructors row)) =
      nullaries (withTerms 0 (withTypes 0 empty (typeRows row)) (constructors row)) := by
  simp [nullaries,withTerms,withTypes,empty,termItems,typeItems,newItem,List.filterMap_map]

theorem raw_independent (n : Nat) : flattenRaw kernelName (supplied n) = flattenRaw kernelName (supplied 0) := by
  simp only [supplied,unpack,nullaries_independent n]

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive

end
