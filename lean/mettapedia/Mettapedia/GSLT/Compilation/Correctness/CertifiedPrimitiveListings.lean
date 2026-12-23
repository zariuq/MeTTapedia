module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveAuditCodes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTrialCodes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveProviders

/-!
# Effective generation of complete proof records

The interpreter lists assignment receipts in order, then reads the
primitive choices at each site and takes the product of those menus.
A successful record persists with the same primitive proofs and offer
indices. Its full tuple of data is enumerable on codes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL Syntax
open EngineCoded (stringBEq)
open EngineCoded.Schematic (TuplesComputable)
open EngineCoded.Schematic.Uniform
open Paths (Mode)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

theorem listing (s : Steps) (q : s.system.Judgment) (r : Record s.mode) :
    (∃ k, ((Catalog.atBound s k).replay q r).isSome) ↔ ∃ k, r ∈ records s k q := by
  constructor
  · rintro ⟨k,read⟩
    obtain ⟨d,seen⟩ := Option.isSome_iff_exists.mp read
    unfold Catalog.replay at seen
    split at seen
    · rename_i h
      have stable := s.stable (n := k) (p := r.receipt) (q := q) (d := d) seen
      exact ⟨_,(records_iff s _ r).mpr ⟨(stable _ le_rfl).1,
        Catalog.audit_mono s (le_max_left ..) h⟩⟩
    · contradiction
  · rintro ⟨k,mem⟩
    exact ⟨k,records_valid s mem⟩

namespace Codes

variable {ι β : Type} [Coded ι] [Coded β] {family : ι → Steps}
    (env : TuplesComputable fun i => (family i).env)
    (object : CodeComputable fun i => Conversion.dataOf (family i).language)
    (rules : CodeComputable fun i => Numeric.table ((family i).atBound 0))

abbrev setting (m : Mode) (s : Steps) := {s with mode := m}

variable {m : Mode} {q : ∀ i, β → (setting m (family i)).system.Judgment}
    (target : CodeComputable fun z : ι × β =>
      Numeric.goal ((setting m (family z.1)).atBound 0) (q z.1 z.2))

include env object rules target in
theorem records_computable :
    CodeComputable fun z : Nat × ι × β => show List (Record m) from
      records (setting m (family z.2.1)) z.1 (q z.2.1 z.2.2) := by
  have trial := Numeric.trials_computable (family := fun i => setting m (family i))
    (question := q) env object (const (Numeric.policy m)) rules target
  have byIndex : TuplesComputable (fun z : ι × Nat => (family z.1).env) :=
    env.comp (pair (fst.comp fst) snd)
  have detail := annotate_computable (family := fun z : ι × Nat => family z.1)
    (m := m) byIndex (object.comp fst) (m.generate_computable.comp snd) (rules.comp fst)
  exact (list_flatMap (image := fun (z : Nat × ι × β) p =>
    show List (Record m) from (configured m (family z.2.1) (m.generate z.1)).annotate p)
    trial (detail.comp (pair (pair (fst.comp (snd.comp fst)) (fst.comp fst)) snd))).of_eq fun _ => rfl

include env object rules target in
theorem enumerable :
    EnumerableOnCodes fun (z : ι × β) (r : Record m) =>
      ∃ k, ((Catalog.atBound (setting m (family z.1)) k).replay (q z.1 z.2) r).isSome :=
  enumerableOnCodes_of_bounded (listing := fun n z =>
    show List (Record m) from records (setting m (family z.1)) n (q z.1 z.2))
    (record m).injective (records_computable env object rules target)
    (fun z r => Primitive.listing (setting m (family z.1)) (q z.1 z.2) r)

variable {offers : ι → m.Offers} (supply : CodeComputable offers)
    (names : CodeComputable fun i => Numeric.labels ((family i).atBound 0))

include env object rules supply names

theorem rows_computable :
    CodeComputable fun z : ι × List (Record m) => show List (Row m) from
      (configured m (family z.1) (offers z.1)).rows z.2 := by
  let Input := (ι × List (Record m)) × Record m × Nat
  have read : CodeComputable fun z : Input =>
      (configured m (family z.1.1) (offers z.1.1)).issue z.2.1 :=
    ((issue_computable env object supply rules names).comp
      (pair (fst.comp fst) (fst.comp snd))).of_eq fun _ => rfl
  have indexedProofs : CodeComputable fun z : ι × List (Record m) => z.2.zipIdx :=
    (indexed ((record m).read 0)).comp snd
  have lift := EngineCoded.Schematic.mapOf
    (fun (z : Input) a => ((a,z.2.1),z.2.2)) read
    (pair (pair snd (fst.comp (snd.comp fst))) (snd.comp (snd.comp fst)))
  exact (list_filterMap (image := fun (z : ι × List (Record m)) (p : Record m × Nat) =>
    ((configured m (family z.1) (offers z.1)).issue p.1).map (fun a => ((a,p.1),p.2)))
    indexedProofs (lift.of_eq fun _ => rfl)).of_eq fun _ => rfl

theorem provider_computable :
    TuplesComputable fun z : ι × List (Record m) =>
      (configured m (family z.1) (offers z.1)).provider z.2 := by
  let Input := (ι × List (Record m)) × String × List Pattern
  have answer : CodeComputable fun a : Answer => (a.head,a.tuple) :=
    ⟨_root_.id,Computable.id,fun _ => rfl⟩
  have selected : CodeComputable fun x : Input × Row m => x.2.1.1 :=
    fst.comp (fst.comp snd)
  have matchName := stringBEq.comp (pair (fst.comp (answer.comp selected)) (fst.comp (snd.comp fst)))
  exact (list_map (image := fun _ (x : Row m) => x.1.1.tuple)
    (list_filter (test := fun (z : Input) (x : Row m) => x.1.1.head == z.2.1)
      ((rows_computable env object rules supply names).comp fst) matchName)
    (snd.comp (answer.comp selected))).of_eq fun _ => rfl

end Codes

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
