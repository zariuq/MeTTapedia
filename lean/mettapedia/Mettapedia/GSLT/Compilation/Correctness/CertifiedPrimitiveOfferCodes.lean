module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveSiteCodes

/-!
# Computable menus of primitive proofs

The supplied lists are numbered before they are filtered. A failed
candidate leaves a gap in the indices of the returned proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL
open EngineCoded.Schematic (TuplesComputable Decoder)
open EngineCoded.Schematic.Uniform
open Paths (Mode)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

/-- Hold the type of evidence fixed while varying the rest of the
presentation and the supplied certificates. -/
abbrev configured (m : Mode) (s : Steps) (os : m.Offers) : Catalog :=
  ⟨{s with mode := m},os⟩

namespace Codes

variable {ι β : Type} [Coded ι] [Coded β] {m : Mode}

private theorem pick {xs : ι → List β} (decoder : Decoder β)
    {ok : ι → β → Bool} {put : Nat → β → Choice m}
    (list : CodeComputable xs) (decide : CodeComputable₂ ok) (mk : CodeComputable₂ put) :
    CodeComputable fun z => ((xs z).zipIdx.filter (fun p => ok z p.1)).map fun p => put p.2 p.1 :=
  list_map (image := fun _ p => put p.2 p.1)
    (list_filter (test := fun z p => ok z p.1) ((indexed (decoder.read 0)).comp list)
      (decide.comp (pair fst (fst.comp snd)))) (mk.comp (pair (snd.comp snd) (fst.comp snd)))

variable {family : ι → Steps} (env : TuplesComputable fun i => (family i).env)
    (object : CodeComputable fun i => Conversion.dataOf (family i).language)
    {offers : ι → m.Offers} (supply : CodeComputable offers)

include env object supply

theorem choices_computable :
    CodeComputable fun z : ι × Numeric.Test =>
      show List (Choice m) from (configured m (family z.1) (offers z.1)).choices z.2 := by
  let Input := ι × Numeric.Test
  have kind : CodeComputable fun z : Input => Paths.kind z.2.1 :=
    Paths.kind_computable.comp (fst.comp snd)
  have x : CodeComputable fun z : Input => z.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have y : CodeComputable fun z : Input => z.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  have stepOffer := pick m.certificate
    (ok := fun (z : Input) p => m.step (family z.1).env (family z.1).language z.2.2.2.1 p z.2.2.2.2)
    ((fst.comp supply).comp fst)
    (((Paths.step_computable env object m).comp
      (pair (fst.comp fst) (pair (x.comp fst) (pair snd (y.comp fst))))).of_eq fun _ => rfl)
    (step (m := m))
  have lawOffer := pick Conversion.Decode.lines
    (ok := fun (z : Input) p => Paths.equation (family z.1).env (family z.1).language z.2.2.2.1 p z.2.2.2.2)
    ((fst.comp (snd.comp supply)).comp fst)
    (((Paths.equation_computable env object).comp
      (pair (fst.comp fst) (pair (x.comp fst) (pair snd (y.comp fst))))).of_eq fun _ => rfl)
    (equation (m := m))
  have pathOffer := pick (Paths.chain m.certificate)
    (ok := fun (z : Input) p => Paths.replay (m.step (family z.1).env (family z.1).language)
      z.2.2.2.1 p z.2.2.2.2)
    ((snd.comp (snd.comp supply)).comp fst)
    (((Paths.path_computable env object m).comp
      (pair (fst.comp fst) (pair (x.comp fst) (pair snd (y.comp fst))))).of_eq fun _ => rfl)
    (path (m := m))
  have apart : CodeComputable (fun z : Input =>
      if Paths.apart z.2.2.1 z.2.2.2.1 z.2.2.2.2 then [Choice.apart (m := m)] else []) :=
    CodeComputable.ite (Paths.apart_computable.comp (snd.comp snd))
      (const [Choice.apart (m := m)]) list_nil
  refine (CodeComputable.ite (nat_eq kind (const 0)) stepOffer
    (CodeComputable.ite (nat_eq kind (const 1)) lawOffer
      (CodeComputable.ite (nat_eq kind (const 2)) pathOffer apart))).of_eq ?_
  rintro ⟨i,k,d,x,y⟩
  cases k with
  | holds r => cases r <;> rfl
  | path | apart => rfl

theorem menu_computable :
    CodeComputable fun z : ι × Request =>
      show List (Item m) from (configured m (family z.1) (offers z.1)).menu z.2 :=
  list_map (image := fun z x => (z.2,x))
    ((choices_computable env object supply).comp (pair fst (snd.comp (snd.comp (snd.comp snd)))))
    (pair (snd.comp fst) snd)

end Codes

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
