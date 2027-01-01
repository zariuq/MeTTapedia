module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReplyNaturality

/-!
# Recovering proof tags at an actual native query slot

The ordinary premise comparison is supplied by the operational
interpreter. For a rule with exactly one relation query the query
slot is forced by the installed declaration and the rule witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages.Derived.Ordered

def Query.Single (q : Query) (l : LanguageDef.Source) (c : Call) : Prop :=
  ∃ (i : Nat) (r : RewriteRule), c.proof = .rule i q.input [.base q.result] ∧
    l.rewrites[i]? = some r ∧ r.premises = [.relationQuery q.name q.arguments] ∧
    q.frame = Inputs.schematic.start r

namespace Catalog

variable (a : Catalog) (ps : List (Record a.mode)) (q : Query)

def mark (t : List Pattern) :=
  Native.Mark.query q.frame.depth q.name t q.result (a.plain ps q)

def Occurs (c : Call) (i : Nat) : Prop :=
  ∃ t, q.offer = some t ∧
    (Native.read .rows (a.provider ps) a.source.language c).bind (·[i]?) = some (a.mark ps q t)

theorem single {c : Call} (rule : q.Single a.source.language c)
    {ms : List Native.Mark} (read : Native.read .rows (a.provider ps) a.source.language c = some ms) :
    a.Occurs ps q c 0 := by
  obtain ⟨i,r,proof,found,shape,frame⟩ := rule
  unfold Occurs
  rw [read,Option.bind_some]
  simp only [Native.read,proof,found,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨_,rfl,_,_,_,seq,_,_,rfl⟩ := read
  simp only [shape,← frame,Native.sequence,Native.one,Native.base,Native.query,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Option.map_eq_some_iff] at seq
  obtain ⟨_,⟨_,⟨t,offered,_,_,rfl⟩,rfl⟩,_,rfl,rfl⟩ := seq
  exact ⟨t,offered,rfl⟩

end Catalog

variable {A B : Catalog} {f : Image A.mode B.mode}
    {ps : List (Record A.mode)} {q r : Query} {c : Call} {i : Nat}

theorem Acts.at_slot (ok : Acts .rows A B f ps c)
    (source : A.Occurs ps q c i)
    (target : B.Occurs (ps.map f.send) r (f.change.image.plan.send c) i) :
    Ordinary A B f ps q r := by
  obtain ⟨u,_,read⟩ := source
  obtain ⟨v,_,hit⟩ := target
  obtain ⟨ms,seen,atIndex⟩ := Option.bind_eq_some_iff.mp read
  have same := Option.some.inj ((ok.2.at_index seen atIndex).symm.trans hit)
  exact (Native.Mark.query.inj same).2.2.2.2

theorem Acts.ordinary (ok : Acts .rows A B f ps c)
    (source : q.Single A.source.language c)
    (target : r.Single B.source.language (f.change.image.plan.send c)) :
    Ordinary A B f ps q r := by
  have run := ok.2
  cases run with
  | rule read matched _ =>
    exact ok.at_slot (A.single ps _ source read) (B.single _ _ target matched)

theorem Acts.proofs_iff (ok : Acts .rows A B f ps c)
    (source : q.Single A.source.language c)
    (target : r.Single B.source.language (f.change.image.plan.send c))
    (slots : Aligned A B f ps q r) :
    Preserved A B f ps q r ↔ Uniform A B f ps q :=
  slots.exact.trans (and_iff_right (ok.ordinary source target))

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
