module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericReplay
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedActivationCodes

/-!
# Uniform computability of proof replay

The same numerical checker takes a varying inference table, scoped
sequent and proof receipt. The object language and relation environment
can also vary with the argument to the primitive checker.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL
open EngineCoded.Schematic (mapOf bindOf Decoder)
open EngineCoded.Schematic.Uniform.Conversion (decide_eq_computable)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

theorem align_computable : CodeComputable₂ align := by
  refine (CodeComputable.ite (nat_eq (list_length snd) (list_length fst))
    (option_some (list_zipWith (combine := fun _ q d => (q,d))
      (0,[],0,[]) (.hyp 0) snd fst snd)) option_none).of_eq ?_
  intro z
  simp only [align,decide_eq_true_eq]
  rfl

theorem finish_computable : CodeComputable₂ finish :=
  CodeComputable.and (option_isSome fst) (list_all (test := fun _ b => b) snd snd)

abbrev Job (ι : Type) := ι × Table × Task

variable {ι : Type} [Coded ι] {g : ι → Gate} (guards : GateComputable g)

include guards

theorem next_computable :
    CodeComputable fun z : Job ι => next (g z.1) z.2.1 z.2.2 := by
  have q : CodeComputable fun z : Job ι => z.2.2.1 := fst.comp (snd.comp snd)
  have p : CodeComputable fun z : Job ι => packet z.2.2.2 :=
    packet_computable.comp (snd.comp (snd.comp snd))
  have idx := fst.comp (snd.comp p)
  have localMatch := decide_eq_computable (Decoder.option facts)
    (element (fst.comp (snd.comp q)) idx) (option_some (snd.comp (snd.comp q)))
  have read := element (fst.comp snd) idx
  let expand := fun (z : Job ι) r =>
    (instantiate (g z.1) z.2.2.1 (packet z.2.2.2).2.2.1 r).bind
      (align (packet z.2.2.2).2.2.2)
  have activated := (instantiate_computable guards).comp
    (pair (fst.comp fst) (pair (q.comp fst) (pair ((fst.comp (snd.comp (snd.comp p))).comp fst) snd)))
  have rule := bindOf expand read
    (bindOf (fun z => align (packet z.1.2.2.2).2.2.2) activated
      (align_computable.comp (pair ((snd.comp (snd.comp (snd.comp p))).comp (fst.comp fst)) snd)))
  refine (CodeComputable.ite (nat_eq (fst.comp p) (const 0))
    (CodeComputable.ite localMatch (option_some list_nil) option_none) rule).of_eq ?_
  intro z
  simp only [next,expand,decide_eq_true_eq]

theorem run_computable :
    CodeComputable fun z : Nat × Job ι => run (g z.2.1) z.2.2.1 z.1 z.2.2.2 := by
  let calls := fun (z : Job ι) =>
    ((next (g z.1) z.2.1 z.2.2).getD []).map (fun t => (z.1,z.2.1,t))
  have children : CodeComputable calls :=
    list_map (image := fun z t => (z.1,z.2.1,t))
      (option_getD (next_computable guards) list_nil)
      (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) snd))
  refine fuel (run := fun k (z : Job ι) => run (g z.1) z.2.1 k z.2.2)
    (base := fun _ => false) (calls := fun _ => calls)
    (combine := fun _ z => finish (next (g z.1) z.2.1 z.2.2))
    (fun _ => rfl) ?_ (const _) (children.comp snd)
    (finish_computable.comp (pair ((next_computable guards).comp (fst.comp snd)) (snd.comp snd)))
  intro k z
  simp only [calls,run,List.map_map]
  rfl

theorem verify_computable :
    CodeComputable fun z : Job ι => verify (g z.1) z.2.1 z.2.2 :=
  (run_computable guards).comp (pair
    (nat_add (code'.comp (snd.comp (snd.comp snd))) (const 1)) CodeComputable.id)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
