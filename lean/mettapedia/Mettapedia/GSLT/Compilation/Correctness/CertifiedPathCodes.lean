module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveGate
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Checker

/-!
# Numerical computability of path replay

The tracking program is uniform in the object language and relation
index. Each link supplies its certificate. No bound on valid path
lengths or on the number of intermediate sorts is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep PatternCode
open Engine (RelationEnv)
open EngineCoded (isWellScopedAt_computable substitute_computable)
open EngineCoded.Schematic (Decoder TuplesComputable pattern)
open EngineCoded.Schematic.Uniform
open Conversion (decide_eq_computable)
open Mettapedia.Computability CodeComputable

variable {ι : Type} [Coded ι]

theorem replay_computable {E : Type} [Coded E] {test : ι → Check E}
    (step : CodeComputable fun z : ι × Link E => test z.1 z.2.1 z.2.2.1 z.2.2.2) :
    CodeComputable fun z : ι × State × Chain E × State =>
      replay (test z.1) z.2.1 z.2.2.1 z.2.2.2 := by
  let Input := ι × State × Chain E × State
  have move : CodeComputable fun t : Input × (Bool × State) × Link E =>
      advance (test t.1.1) t.2.1 t.2.2 :=
    pair (CodeComputable.and
      (CodeComputable.and (fst.comp (fst.comp snd))
        (decide_eq_computable state (snd.comp (fst.comp snd)) (fst.comp (snd.comp snd))))
      (step.comp (pair (fst.comp fst) (snd.comp snd)))) (snd.comp (snd.comp (snd.comp snd)))
  have run := list_foldl (members := fun z : Input => z.2.2.1)
    (start := fun z => (true,z.2.1)) (step := fun z => advance (test z.1))
    (fst.comp (snd.comp snd)) (pair (const true) (fst.comp snd)) move
  exact CodeComputable.and (fst.comp run)
    (decide_eq_computable state (snd.comp run) (snd.comp (snd.comp snd)))

theorem collapse_computable :
    CodeComputable₂ fun (d : Nat) (x : Pattern) => FormationLaws.Patterns.ren (collapse d) x := by
  have cap : Computable₂ collapse := by
    have test : Computable₂ (fun d i : ℕ => decide (i < d)) :=
      Primrec.nat_lt.decide.to_comp.comp Computable.snd Computable.fst
    exact (Computable.cond test Computable.snd Computable.fst).of_eq fun p => by
      simp [collapse,Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK]
  exact substitute_computable (assignment := fun d i => .bvar (collapse d i))
    (Primrec₂.natPair.to_comp.comp (Computable.const 0) cap)

theorem apart_computable :
    CodeComputable fun z : Nat × State × State => apart z.1 z.2.1 z.2.2 := by
  refine (CodeComputable.and (decide_eq_computable Decode.typeExpr
    (fst.comp (fst.comp snd)) (fst.comp (snd.comp snd)))
    (CodeComputable.not (decide_eq_computable pattern
      (collapse_computable.comp (pair fst (snd.comp (fst.comp snd))))
      (collapse_computable.comp (pair fst (snd.comp (snd.comp snd))))))).of_eq ?_
  intro z
  simp [apart]

set_option maxHeartbeats 1500000

variable {env : ι → RelationEnv} {language : ι → LanguageDef.Source}
  (relations : TuplesComputable env) (data : CodeComputable fun i => Conversion.dataOf (language i))

include relations data

theorem certificate_computable :
    CodeComputable fun z : ι × Lines × Conversion.Claim =>
      certified (env z.1) (language z.1) z.2.1 z.2.2 :=
  ((Conversion.certifies_computable' relations).comp
    (pair (pair fst (data.comp fst)) snd)).of_eq fun _ => rfl

theorem equation_computable :
    CodeComputable fun z : ι × Link Lines =>
      equation (env z.1) (language z.1) z.2.1 z.2.2.1 z.2.2.2 := by
  have x : CodeComputable fun z : ι × Link Lines => z.2.1 := fst.comp snd
  have y : CodeComputable fun z : ι × Link Lines => z.2.2.2 := snd.comp (snd.comp snd)
  exact (CodeComputable.and
    (CodeComputable.and
      (CodeComputable.and
        (isWellScopedAt_computable.comp (pair (const 0) (snd.comp x)))
        (isWellScopedAt_computable.comp (pair (const 0) (snd.comp y))))
      (decide_eq_computable Decode.typeExpr (fst.comp x) (fst.comp y)))
    ((certificate_computable relations data).comp (pair fst (pair (fst.comp (snd.comp snd))
      (Conversion.convClaim_mk.comp (pair (snd.comp x) (snd.comp y))))))).of_eq fun _ => rfl

theorem verification_computable (m : Mode) :
    CodeComputable fun z : ι × Pattern × m.Proof × Pattern =>
      Mode.verify (env z.1) (language z.1) m z.2.1 z.2.2.1 z.2.2.2 := by
  cases m with
  | presentation =>
    have rules : CodeComputable fun i => (language i).rewrites := fst.comp data
    exact decide_eq_computable (Decoder.option pattern)
      ((checkStep_uniform relations rules).comp (pair fst (pair (fst.comp snd) (fst.comp (snd.comp snd)))))
      (option_some (snd.comp (snd.comp snd)))
  | declared =>
    exact ((certificate_computable relations data).comp
      (pair fst (pair (snd.comp (fst.comp (snd.comp snd)))
        (Conversion.stepClaim_mk.comp (pair (fst.comp snd)
          (pair (fst.comp (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd)))))))).of_eq fun _ => rfl
  | modulo =>
    exact ((certificate_computable relations data).comp
      (pair fst (pair (fst.comp (snd.comp snd))
        (Conversion.moduloClaim_mk.comp (pair (fst.comp snd) (snd.comp (snd.comp snd))))))).of_eq fun _ => rfl

theorem step_computable (m : Mode) :
    CodeComputable fun z : ι × Link m.Proof =>
      m.step (env z.1) (language z.1) z.2.1 z.2.2.1 z.2.2.2 :=
  CodeComputable.and
    (CodeComputable.and (isWellScopedAt_computable.comp (pair (const 0) (snd.comp (fst.comp snd))))
      (isWellScopedAt_computable.comp (pair (const 0) (snd.comp (snd.comp (snd.comp snd))))))
    ((verification_computable relations data m).comp
      (pair fst (pair (snd.comp (fst.comp snd))
        (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp (snd.comp snd)))))))

theorem path_computable (m : Mode) :
    CodeComputable fun z : ι × State × Chain m.Proof × State =>
      replay (m.step (env z.1) (language z.1)) z.2.1 z.2.2.1 z.2.2.2 :=
  replay_computable (test := fun i => m.step (env i) (language i)) (step_computable relations data m)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
