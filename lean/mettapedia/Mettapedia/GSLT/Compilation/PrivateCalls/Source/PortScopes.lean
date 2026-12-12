module

public import Mettapedia.GSLT.LanguageDef.BindingSignature

/-! # Binding layouts of constructor ports

A port's scope is a telescope described by its declaration. For a variadic
binding field, the syntax supplies the actual width. The port describes its
scope independently of the indexing or allocation used by a backend.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.PortScopes

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.BindingSyntax (ParameterScope ParameterScopes)
open LanguageDef.WellSorted (parameterType?)

inductive Binders where
  | fixed : List TypeExpr → Binders
  | variadic : TypeExpr → Binders
  deriving Repr, DecidableEq

def Binders.atWidth : Binders → Nat → Option (List TypeExpr)
  | .fixed sorts, width => if sorts.length = width then some sorts else none
  | .variadic sort, width => some (List.replicate width sort)

structure Port where
  binders : Binders
  result : TypeExpr
  deriving Repr, DecidableEq

def Port.parameterType (port : Port) : TypeExpr :=
  match port.binders with
  | .fixed sorts => sorts.foldr TypeExpr.arrow port.result
  | .variadic sort => .arrow (.multiBinder sort) port.result

def read? : TermParam → Option Port
  | .simple _ sort => some ⟨.fixed [],sort⟩
  | .abstractionNamed _ _ (.base sort) => some ⟨.fixed [.base sort],.base sort⟩
  | .abstractionNamed _ _ (.arrow domain codomain) => some ⟨.fixed [domain],codomain⟩
  | .multiAbstractionNamed _ _ (.base sort) => some ⟨.variadic (.base sort),.base sort⟩
  | .multiAbstractionNamed _ _ (.arrow (.multiBinder domain) codomain) => some ⟨.variadic domain,codomain⟩
  | _ => none

theorem read_parameter_type {param : TermParam} {port : Port} (read : read? param = some port) :
    parameterType? param = some port.parameterType := by
  unfold read? at read
  split at read <;> cases read <;> rfl

theorem read_scope {param : TermParam} {bound : List TypeExpr} {result : TypeExpr}
    (scope : ParameterScope param bound result) :
    ∃ port, read? param = some port ∧ port.binders.atWidth bound.length = some bound ∧
      port.result = result := by
  cases scope <;> refine ⟨_,rfl,?_,rfl⟩ <;> simp [Binders.atWidth]

theorem read_scope_list {params : List TermParam} {source : List (List TypeExpr × TypeExpr)}
    (scopes : ParameterScopes params source) :
    ∃ ports, params.mapM read? = some ports ∧
      List.Forall₂ (fun (telescope,result) port =>
        port.binders.atWidth telescope.length = some telescope ∧ port.result = result) source ports := by
  induction scopes with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons first later ih =>
    obtain ⟨port,read,scope,sort⟩ := read_scope first
    obtain ⟨ports,compiled,agree⟩ := ih
    exact ⟨port :: ports,by simp [List.mapM_cons,read,compiled], .cons ⟨scope,sort⟩ agree⟩

example : (Binders.variadic (.base "Tp")).atWidth 2 = some [.base "Tp",.base "Tp"] := rfl
example : (Binders.fixed [.base "Tp"]).atWidth 2 = none := rfl

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.PortScopes
