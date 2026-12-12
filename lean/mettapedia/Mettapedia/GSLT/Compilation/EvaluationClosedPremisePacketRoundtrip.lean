module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseSerialization
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseSerialization
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseWire
import all Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable

/-! # The generated CEK packet reads back exactly

The writer's domain records the shapes accepted by the wire format. On
that domain the reader recovers the complete ordered table, its original
premises, the guarded links and every private service rule occurrence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Wire
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LanguageDef.ModuleSource.LbnfDecode (items)
open Mettapedia.Data.List (option_mapM_forall₂)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (localType)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (patternsWire)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (patternWire)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (patterns)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (pattern)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (tyWire)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (ty)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (scalar)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (list)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (str)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (parse)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (nativeRule)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (rowWire)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (row)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (premiseWire)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (premise)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (sym)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (form)
open private items_list from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseSerialization

private theorem list_read {α β : Type} (write : α → Option β) (read : β → Except String α)
    (inverse : ∀ x a, write x = some a → read a = .ok x)
    {xs : List α} {as : List β} (emitted : xs.mapM write = some as) : as.mapM read = .ok xs := by
  have pairs := option_mapM_forall₂ write xs as emitted
  clear emitted
  induction pairs with
  | nil => rfl
  | cons head _ ih => simp [List.mapM_cons,inverse _ _ head,ih,bind,Except.bind,pure,Except.pure]

theorem type_read (t : TypeExpr) {a : Atom} (emitted : tyWire t = some a) : ty a = .ok t := by
  induction t generalizing a with
  | base name =>
    obtain rfl : Atom.expression [.symbol "tbase",str name] = a := Option.some.inj emitted
    rfl
  | arrow src dst hs ht =>
    unfold tyWire at emitted
    obtain ⟨s,writes,result⟩ := Option.bind_eq_some_iff.mp emitted
    obtain ⟨t,uses,same⟩ := Option.bind_eq_some_iff.mp result
    obtain rfl : Atom.expression [.symbol "tarrow",s,t] = a := Option.some.inj same
    simp [ty,hs writes,ht uses,bind,Except.bind,pure,Except.pure]
  | _ => cases emitted

mutual
theorem pattern_read (p : Pattern) {a : Atom} (emitted : patternWire p = some a) : pattern a = .ok p := by
  cases p with
  | fvar x =>
    obtain rfl : Atom.expression [.symbol "fvar",str x] = a := Option.some.inj emitted
    rfl
  | bvar i =>
    obtain rfl : Atom.expression [.symbol "bvar",.grounded (.int (.ofNat i))] = a := Option.some.inj emitted
    rfl
  | apply h ps =>
    unfold patternWire at emitted
    obtain ⟨args,code,same⟩ := Option.bind_eq_some_iff.mp emitted
    obtain rfl : Atom.expression [.symbol "apply",str h,args] = a := Option.some.inj same
    simp [pattern,scalar,str,patterns_read ps code,bind,Except.bind,pure,Except.pure]
  | lambda name body =>
    unfold patternWire at emitted
    obtain ⟨b,bodyCode,same⟩ := Option.bind_eq_some_iff.mp emitted
    have reads := pattern_read body bodyCode
    cases name with
    | none =>
      obtain rfl : Atom.expression [.symbol "lambda",.symbol "none",b] = a := Option.some.inj same
      simp [pattern,reads,bind,Except.bind,pure,Except.pure]
    | some x =>
      obtain rfl : Atom.expression [.symbol "lambda",.expression [.symbol "some",str x],b] = a := Option.some.inj same
      simp [pattern,reads,str,scalar,bind,Except.bind,pure,Except.pure]
  | subst body arg =>
    unfold patternWire at emitted
    obtain ⟨b,bodyCode,later⟩ := Option.bind_eq_some_iff.mp emitted
    obtain ⟨t,argCode,same⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl : Atom.expression [.symbol "subst",b,t] = a := Option.some.inj same
    simp [pattern,pattern_read body bodyCode,pattern_read arg argCode,bind,Except.bind,pure,Except.pure]
  | _ => cases emitted
termination_by sizeOf p

theorem patterns_read (ps : List Pattern) {a : Atom} (emitted : patternsWire ps = some a) : patterns a = .ok ps := by
  cases ps with
  | nil => obtain rfl : Atom.symbol "LNil" = a := Option.some.inj emitted; rfl
  | cons p ps =>
    unfold patternsWire at emitted
    obtain ⟨x,code,later⟩ := Option.bind_eq_some_iff.mp emitted
    obtain ⟨xs,tail,same⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl : Atom.expression [.symbol "LCons",x,xs] = a := Option.some.inj same
    simp [patterns,pattern_read p code,patterns_read ps tail,bind,Except.bind,pure,Except.pure]
termination_by sizeOf ps
end

private theorem premise_read (p : Premise) {a : Atom} (emitted : premiseWire p = some a) : premise a = .ok p := by
  cases p with
  | congruence s t =>
    unfold premiseWire at emitted
    obtain ⟨src,first,later⟩ := Option.bind_eq_some_iff.mp emitted
    obtain ⟨dst,second,same⟩ := Option.bind_eq_some_iff.mp later
    obtain rfl : form "step" [src,dst] = a := Option.some.inj same
    simp [form,sym,premise,pattern_read s first,pattern_read t second,bind,Except.bind,pure,Except.pure]
  | relationQuery rel args =>
    unfold premiseWire at emitted
    obtain ⟨ps,ordered,same⟩ := Option.bind_eq_some_iff.mp emitted
    obtain rfl : form "query" [str rel,ps] = a := Option.some.inj same
    simp [form,sym,premise,scalar,str,patterns_read args ordered,bind,Except.bind,pure,Except.pure]
  | _ => cases emitted

theorem local_read (entry : String × TypeExpr) {a : Atom}
    (emitted : (do return Atom.expression [str entry.1,← tyWire entry.2]) = some a) : localType a = .ok entry := by
  obtain ⟨x,t⟩ := entry
  obtain ⟨typ,code,same⟩ := Option.bind_eq_some_iff.mp emitted
  obtain rfl : Atom.expression [str x,typ] = a := Option.some.inj same
  simp [localType,scalar,str,type_read t code,bind,Except.bind,pure,Except.pure]

private theorem row_read (r : RewriteRule) {a : Atom} (emitted : rowWire r = some a) : row a = .ok r := by
  cases declared : r.bindings with
  | some spec => simp [rowWire,declared,guard] at emitted
  | none =>
    have written : (do
      let variables_ ← r.typeContext.mapM fun (x,t) => do return Atom.expression [str x,← tyWire t]
      return form "rewrite" [str r.name,list variables_,list (←r.premises.mapM premiseWire),
        ←patternWire r.left,←patternWire r.right,sym "none"]) = some a := by
      simpa [rowWire,declared,guard] using emitted
    obtain ⟨vars,ctx,next⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨ps,conditions,more⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨lhs,left,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rhs,right,same⟩ := Option.bind_eq_some_iff.mp last
    obtain rfl : form "rewrite" [str r.name,list vars,list ps,lhs,rhs,sym "none"] = a := Option.some.inj same
    have types := list_read (fun (x,t) => do return Atom.expression [str x,← tyWire t]) localType
      (fun x a read => local_read x read) ctx
    simp [form,sym,row,str,scalar,items_list,types,list_read premiseWire premise (fun p a h => premise_read p h) conditions,
      pattern_read r.left left,pattern_read r.right right,bind,Except.bind,pure,Except.pure,←declared]

/-- Every packet produced by the writer is read back as that same packet. -/
theorem read_written {packet : Packet} {a : Atom} (written : packet.wire = some a) : read a = .ok packet := by
  have original := written
  unfold Packet.wire at written
  obtain ⟨rows,exported,same⟩ := Option.bind_eq_some_iff.mp written
  obtain rfl : form "closed-cek" [str packet.table.name,sym "LNil",list rows,
      form "closed-step-table" [sym "set",sym "every",list (packet.guards.map str),
        list (packet.service.map fun r => form "tcrule" [sym r.name,r.body])]] = a := Option.some.inj same
  have names (gs : List String) : (gs.map str).mapM scalar = .ok gs := by
    induction gs with
    | nil => rfl
    | cons h t ih => simp [str,scalar,List.mapM_cons,ih,bind,Except.bind,pure,Except.pure]
  have service (rs : List NativeRule) : (rs.map (fun r => form "tcrule" [sym r.name,r.body])).mapM nativeRule = .ok rs := by
    induction rs with
    | nil => rfl
    | cons h t ih =>
      have parsed : nativeRule (form "tcrule" [sym h.name,h.body]) = .ok h := by cases h; rfl
      simp only [List.map_cons,List.mapM_cons,parsed,ih,bind,Except.bind,pure,Except.pure]
  have recovered : parse (form "closed-cek" [str packet.table.name,sym "LNil",list rows,
      form "closed-step-table" [sym "set",sym "every",list (packet.guards.map str),
        list (packet.service.map fun r => form "tcrule" [sym r.name,r.body])]]) = .ok packet := by
    have decodedService := service packet.service
    simp only [form,sym] at decodedService
    simp only [parse,form,sym,str,scalar,items_list,list_read rowWire row (fun r a h => row_read r h) exported,
      names,decodedService,bind,Except.bind,pure,Except.pure]
  simp [read,recovered,original,bind,Except.bind,pure,Except.pure]

end Mettapedia.GSLT.Compilation.ClosedPremises.Wire
