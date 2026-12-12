module

public import Mettapedia.Languages.Lean.KernelModule.Row

/-!
# The host's relations

The module asks its host for what it cannot compute itself: the record of a name in the host's
environment (`env-const`), whether the host's environment has the quotient (`quot-init`), the
equality of two texts (`text-eq`), the codes of a text's characters (`text-codes`), the names the
logic refers to by keys (`lean-name`), the names of recursors (`rec-name`) and the host's
equations of a head constant (`eqns-for`). Each relation has its specification at the host
(`Host`); a derivation is sound relative to the host's facts satisfying them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace HostRel

/-- `text-eq A B BOOL`: `BOOL` says whether the texts of `A` and `B` are equal. -/
def textEq (h : Host) : List KVal → Prop
  | [a, b, r] =>
    ∀ A B, Read.text h a = some A → Read.text h b = some B → Read.bool r = some (decide (A = B))
  | _ => False

/-- `env-const NAME OPT`: `OPT` is the record of the name in the host's environment. -/
def envConst (h : Host) : List KVal → Prop
  | [n, o] => ∀ N, Read.name h n = some N → Read.opt (Read.ci h) o = some (h.env.lookup N)
  | _ => False

/-- `quot-init BOOL`: `BOOL` says whether the host's environment has the quotient. -/
def quotInit (h : Host) : List KVal → Prop
  | [b] => Read.bool b = some h.env.quotInit
  | _ => False

/-- `lean-name KEY OPT`: `OPT` is the name the logic refers to by `KEY`. The specification refers
to these names whatever the environment (literals, arithmetic, the quotient), so the host names
each of them.

The runner's host does: it gives each key the code of the export's name when the export has that
name, and otherwise a fresh code that no name of the export uses. Reading a fresh code as the
key's name keeps the table of codes injective, and since the fresh code occurs nowhere in the
environment, a lookup of it fails exactly as the specification's lookup of that name fails. -/
def leanName (h : Host) : List KVal → Prop
  | [k, o] => ∀ K, Read.leanKey k = some K → Read.opt (Read.name h) o = some (some K)
  | _ => False

/-- `text-codes TEXT CODES`: `CODES` are the codes of the characters of `TEXT`, in order. -/
def textCodes (h : Host) : List KVal → Prop
  | [t, cs] => ∀ T, Read.text h t = some T → Read.nums cs = some (T.toList.map Char.toNat)
  | _ => False

/-- `rec-name TYPE K NAME`: `NAME` is the name of the recursor of the type former `TYPE`:
`TYPE.rec` at `K = 0`, `TYPE.rec_K` above. -/
def recName (h : Host) : List KVal → Prop
  | [t, k, r] => ∀ T K, Read.name h t = some T → Read.nat k = some K →
      Read.name h r = some (if K = 0 then Lean4Lean.recName T else .str T s!"rec_{K}")
  | _ => False

/-- `eqns-for NAME EQNS`: `EQNS` are the host's equations whose left side, under its
abstractions, has the head constant `NAME`, in their order (`eqsFor`).

The runner's host does: after each admission it appends each new equation to the list it keeps
under the equation's head constant (the module's `eqn.head`), so each list holds the equations of
that head in their order of admission, and an equation without a head constant is in no list, as
in `eqsFor`. -/
def eqnsFor (h : Host) : List KVal → Prop
  | [c, ds] => ∀ C, Read.name h c = some C → Read.eqns h ds = some (eqsFor C h.eqns)
  | _ => False

/-- The host's relations have their specifications. -/
class Rels (H : HostRels) (h : Host) : Prop where
  textEq : H "text-eq" = HostRel.textEq h
  envConst : H "env-const" = HostRel.envConst h
  quotInit : H "quot-init" = HostRel.quotInit h
  leanName : H "lean-name" = HostRel.leanName h
  textCodes : H "text-codes" = HostRel.textCodes h
  recName : H "rec-name" = HostRel.recName h
  eqnsFor : H "eqns-for" = HostRel.eqnsFor h

end HostRel

set_option hygiene false in
/-- Rewrite the host's relations to their specifications, and unfold those. -/
macro "host_rels" : tactic => `(tactic| try simp only [
  HostRel.Rels.textEq (H := H) (h := h), HostRel.Rels.envConst (H := H) (h := h),
  HostRel.Rels.quotInit (H := H) (h := h), HostRel.Rels.leanName (H := H) (h := h),
  HostRel.Rels.textCodes (H := H) (h := h), HostRel.Rels.recName (H := H) (h := h),
  HostRel.Rels.eqnsFor (H := H) (h := h), HostRel.textEq, HostRel.envConst, HostRel.quotInit,
  HostRel.leanName, HostRel.textCodes, HostRel.recName, HostRel.eqnsFor] at hp ⊢)

end Mettapedia.Languages.Lean.KernelModule
