module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Live
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Reads

/-!
# An installed group after publication of another equation

A reader of a growing function probes the relevant concrete and
generic postings. Reading an empty posting matters too. If all the
probed revisions still match, the very same word table implements the
current definition. There is no equality test on closure values.

This conclusion needs the reader's actual footprint. An analysis
that reads the entire function, or inspects an additional property
not determined by the recorded postings, has different dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

namespace Live

open Mettapedia.GSLT.Compilation.BottomUp.Growing
open Stack (Env Memory)

variable {K P R : Type} [DecidableEq K] {F : Type} [DecidableEq F] {sig : Signature F}
    (key : R → Option K) (build : R → P) (query : Reads.Query K P (Option (Definitions sig)))
    {rows : Book R} {edits : List (Edit R)} {source : Definitions sig} {code : Family sig}
    (clock : Clock K)
    (issued : (read (index key build rows) query).answer = some source)
    (linked : ∀ f, link sig f (source f) = some (code f))
    {table : Table code} {limit : Nat} {grants : List Nat} {c : Call sig}
    {unused : Env (width sig)} {scratch : Memory}
    (space : run table limit grants c unused scratch ≠ .full)

include issued linked space in
theorem postings_iff (ordered : Ordered rows) (history : History rows edits)
    (same : Reads.check (Reads.record query (index key build rows) clock)
      (revisions key clock edits)) (v : Word) :
    run table limit grants c unused scratch = .answer v ↔
      Answers (index key build (applyAll rows edits)) query c grants.sum v := by
  have observed := Reads.replay key build query clock ordered history same
  have current := (congrArg (fun r => r.answer) observed).trans issued
  exact current_iff query current linked space v

include issued linked space in
theorem other_key_iff (ordered : Ordered rows) {new : Row R}
    (appended : Before new.1 rows) {k : K} (rigid : key new.2 = some k)
    (separate : ∀ p ∈ (read (index key build rows) query).reads, p.1 ≠ some k) (v : Word) :
    run table limit grants c unused scratch = .answer v ↔
      Answers (index key build (new::rows)) query c grants.sum v := by
  have path : History rows [.put new] := .cons appended .nil
  let initial : Clock K := fun _ => 0
  have ok := Reads.apart key query (index key build rows) initial rigid separate
  exact postings_iff key build query initial issued linked space ordered path ok v

end Live

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
