module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicSites

/-!
# Position-preserving formation of a family of judgment uses

Specialize the declared family at the widths reachable from the
written calls and any supplied queries. The selection retains the
original source sections. In particular every occurrence retains its
own name, origin and ordered argument patterns.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextualOperationDeclarations (Argument)
open JudgmentTelescopes (Header Library)
open LbnfDecode (Decode node list)
open ParametricDecode (Hypothesis)
open MovementTelescopes (Statement Site Declarations Origin)

namespace Support
variable (s : Support)

def aligned : List Site → List Site → Bool
  | [],[] => true
  | x :: xs,y :: ys => s.checkSite x y && aligned xs ys
  | _,_ => false

theorem call_order {xs ys : List Judgments.Call}
    (h : (xs.mapM s.call).toOption = some ys) :
    List.Forall₂ (fun x y => s.call x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at h
    cases h
    exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases left : s.call x with
    | error err => rw [left] at h;cases h
    | ok y =>
      rw [left] at h
      cases right : xs.mapM s.call with
      | error err => rw [right] at h;cases h
      | ok zs =>
        rw [right] at h
        change some (y::zs) = some ys at h
        cases h
        exact .cons left (ih (by rw [right];rfl))

def Preserved (x y : Site) :=
  x.origin = y.origin ∧ x.statement.name = y.statement.name ∧
  List.Forall₂ (fun a b => s.call a = .ok b ∧ b.args = a.args)
    (mentioned x.statement) (mentioned y.statement)

theorem aligned_sites {xs ys : List Site} (h : s.aligned xs ys) :
    List.Forall₂ s.Preserved xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [aligned]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨origin,name,ok⟩ := s.at_site x y hit
      have calls := s.call_order ok
      exact .cons ⟨origin,name,calls.imp (fun a b k => ⟨k,(s.retains k).1⟩)⟩ (ih rest)

end Support

variable (library : Library) (root : Atom) (name : Option String) (extra : List Judgments.Call)

/-- The source evidence, the finite support and the use of each actual
position are all retained at the interface to the formation checker. -/
structure Reading where
  syntaxParts : List Part
  slots : Support
  selection : MovementTelescopes.Selection
  original : parts library root name = .ok (selection.target,syntaxParts)
  computed : support (syntaxParts.flatMap Part.names) (users syntaxParts ++ extra) = .ok slots
  blocks : List Declarations
  projected : syntaxParts.mapM slots.elaborate = .ok blocks
  headers : selection.parts = JudgmentTelescopes.locate 0 (MovementTelescopes.combine blocks).parts
  sites : selection.sites = (MovementTelescopes.combine blocks).sites
  same : slots.aligned (syntaxParts.flatMap Part.sites) selection.sites
  requested : extra.all (fun c => (slots.locate c).isSome)

def select : Decode (Reading library root name extra) := do
  match viewed : parts library root name with
  | .error msg => throw msg
  | .ok (target,ps) =>
    match planned : support (ps.flatMap Part.names) (users ps ++ extra) with
    | .error msg => throw msg
    | .ok slots =>
      match active : ps.mapM slots.elaborate with
      | .error msg => throw msg
      | .ok blocks =>
        let ds := MovementTelescopes.combine blocks
        let _ ← MovementTelescopes.distinctSites ds.sites
        if distinct : (ds.sites.map Site.origin).Nodup then
          let selection : MovementTelescopes.Selection :=
            ⟨{ds with parts := JudgmentTelescopes.locate 0 ds.parts},target,distinct⟩
          if same : slots.aligned (ps.flatMap Part.sites) selection.sites then
            if requested : extra.all (fun c => (slots.locate c).isSome) then
              return ⟨ps,slots,selection,viewed,planned,blocks,active,rfl,rfl,same,requested⟩
            else throw "external query without an arity instance"
          else throw "a judgment use changed or was lost"
        else throw "repeated declaration position"

variable {library root name extra}

theorem preserved (s : Reading library root name extra) :
    List.Forall₂ s.slots.Preserved (s.syntaxParts.flatMap Part.sites) s.selection.sites :=
  s.slots.aligned_sites s.same

theorem query (s : Reading library root name extra) {c : Judgments.Call} (m : c ∈ extra) :
    ∃ k ∈ s.slots.keys, k.1 = c.head ∧ s.slots.locate c = some k := by
  obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp s.requested c m)
  exact ⟨k,(s.slots.located h).1,(s.slots.located h).2,h⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic
