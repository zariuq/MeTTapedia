module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningPermission

/-! # Exchange can forget two transient formal names, but not their reads
The two fresh names are used to construct genuine named firings. Disjoint
destination/capture addresses preserve freshness on the opposite edge.
No independence of arbitrary guards or writers is assumed. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening
open Mettapedia.OSLF.Binding
open ContextualFamily (support supportArgs)
open ScopedEncoding (Scope)
open Publication (separated)
open ScopedTransfers (independent)
open ScopedTransfers.Live (safeReads compatible)
variable {S : Signature} {V O : Type} {d : V → MetaArity S} {ar br : MetaArity S}
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] {outer : O → Scope (Ext S d)}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer

def apart (p : Schema d O ar) (q : Schema d O br) (a : Receipt d O ar) (b : Receipt d O br) :=
  ((separated p.dest q.dest && separated p.dest q.source && separated q.dest p.source) &&
    safeReads p.dest (b.demandReads ++ b.writerReads)) &&
    safeReads q.dest (a.demandReads ++ a.writerReads)

theorem mentions_after {r next : R} {x : V} {p : Schema d O (d x)}
    {e : ScopedTransfers.Live.Entry S d O} (moved : ScopedTransfers.Live.Admitted r next (openRule x p) e)
    (q : Schema d O br) (away : separated p.dest q.source = true) :
    mentions next q = mentions r q := by
  obtain ⟨_,placed⟩ := (ScopedTransfers.fire_iff ..).mp moved.original
  unfold ScopedTransfers.install at placed
  change ScopedOccurrences.write r p.dest (p.useCtx,(d x).2) _ = some next at placed
  unfold mentions parts
  rw [ScopedOccurrences.read_after (S:=Ext S d) (r:=r) (k:=(q.captureCtx,br.2)) away placed]

theorem direct_square {r left right : R} (x y : V) (p : Schema d O (d x)) (q : Schema d O (d y))
    {a : Receipt d O (d x)} {b : Receipt d O (d y)}
    (xfree : x ∉ mentions r p) (yfree : y ∉ mentions r q)
    (l : direct r p = some (a,left)) (rr : direct r q = some (b,right))
    (ok : apart p q a b = true) :
    ∃ common, direct left q = some (b,common) ∧ direct right p = some (a,common) := by
  rw [← private_exact r x p xfree] at l
  rw [← private_exact r y q yfree] at rr
  obtain ⟨⟨ea,ra⟩,one,h1⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨⟨eb,rb⟩,two,h2⟩ := Option.map_eq_some_iff.mp rr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
  have la := (ScopedTransfers.Live.attempt_exact ..).mp one
  have lb := (ScopedTransfers.Live.attempt_exact ..).mp two
  obtain ⟨common,laterB,laterA⟩ := ScopedTransfers.Live.guarded_square la lb ok
  simp only [apart,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨_,ab⟩,ba⟩,_⟩,_⟩ := ok
  rw [← private_exact ra y q (by rwa [mentions_after la q ab]),
      ← private_exact rb x p (by rwa [mentions_after lb p ba])]
  refine ⟨common,?_,?_⟩
  · simp [named,(ScopedTransfers.Live.attempt_exact ..).mpr laterB]
  · simp [named,(ScopedTransfers.Live.attempt_exact ..).mpr laterA]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening
