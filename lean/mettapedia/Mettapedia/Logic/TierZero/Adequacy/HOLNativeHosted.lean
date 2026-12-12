module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession

/-! Public live HOL graph API. All theorem-producing operations use the same
incrementally checked session, including calls from a pending frame. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
open HOLNativeTermGraph HOLNativeSignature
open HOLNativeInference (Primitive Instruction Frame Command FlatOp)

abbrev Session := HOLNativeSession.Session
abbrev start := HOLNativeSession.start
theorem start_iff (w : World) : (start w).isSome = true ↔ licensedGraph w.registry w.initial = true ∧
    (admitSyntax w.initial).isSome = true ∧ w.grants.all (HOLNativeInference.isBoolean w.initial) = true :=
  HOLNativeSession.start_iff w

theorem starting_declarations (world : World) (ok : (start world).isSome = true)
    (authority : Interprets world.registry sig ops consts τ) (model : TypeModel world.initial ops τ) :
    (∀ (i : Id) (row : TyKey), world.initial.types[i]? = some row →
      Mettapedia.Languages.OpenTheory.SignatureFormation.TypeFormed sig (τ i)) ∧
    (∀ (i : Id) (v : TermNode) (c a : Id), world.initial.terms[i]? = some v → v.key = .const c a →
      Mettapedia.Languages.OpenTheory.SignatureFormation.ConstantInstance sig (consts c) (τ a)) := by
  obtain ⟨licensed,syntaxOK,_⟩ := (start_iff world).mp ok
  have registration := (Bool.and_eq_true_iff.mp licensed).2
  obtain ⟨summaries,checked⟩ := Option.isSome_iff_exists.mp syntaxOK
  obtain ⟨cache,metadata,_⟩ := Option.bind_eq_some_iff.mp checked
  have older := (checkTerms_spec metadata).2.1
  constructor
  · intro i row found
    apply licensed_types authority model older _ found
    intro j key seen
    have allowed := ((segment_iff ..).mp (Bool.and_eq_true_iff.mp registration).1).2 j
      (Nat.zero_le j) (Array.getElem?_eq_some_iff.mp seen).1
    simpa [seen] using allowed
  · intro i v c a seen isConst
    exact new_constant_licensed authority model registration (Nat.zero_le i) seen isConst

theorem flat_dag (s : Session w) (keys : Array Primitive) (i : FlatOp) (op : Primitive)
    (found : keys[i.key]? = some op) : s.flat keys i = s.dag ⟨op,i.parents,i.origin⟩ :=
  HOLNativeSession.flat_dag s keys i op found

theorem issued_constant (s : Session w) (i : Instruction) {out : Session w}
    (h : s.dag i = some out) (authority : Interprets w.registry sig ops consts τ)
    (model : TypeModel out.store.graph ops τ)
    {id : HOLNativeTermGraph.Id} {v : TermNode} (newRow : s.store.graph.terms.size ≤ id)
    (found : out.store.graph.terms[id]? = some v) (constant : v.key = .const c a) :
    Mettapedia.Languages.OpenTheory.SignatureFormation.ConstantInstance sig (consts c) (τ a) :=
  new_constant_licensed authority model (HOLNativeSession.issue_licensed s i h) newRow found constant

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
