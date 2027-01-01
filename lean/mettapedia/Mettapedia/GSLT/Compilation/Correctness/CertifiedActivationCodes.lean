module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericActivation

/-!
# Uniform numerical activation for arbitrary telescope tables
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL Syntax
open EngineCoded (isWellScopedAt_computable)
open EngineCoded.Schematic (mapOf bindOf Decoder pattern string TuplesComputable)
open EngineCoded.Schematic.Uniform
open Conversion (decide_eq_computable)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

def facts : Decoder Fact := Decoder.pair Decoder.nat (Decoder.list pattern)

theorem shift_computable : CodeComputable₂ shift :=
  pair (fst.comp snd) (list_map
    (image := fun z p => FormationLaws.Patterns.ren (· + z.1) p) (snd.comp snd)
    (weaken.comp (pair (fst.comp fst) snd)))

theorem invoke_computable : CodeComputable fun z : Values × Nat × Invocation =>
    invoke z.1 z.2.1 z.2.2 := by
  refine (bindOf (fun z t => (t.2.mapM (read (z.2.1,z.1))).map (fun xs => (t.1,xs)))
    (snd.comp snd) (mapOf (fun z xs => (z.2.1,xs))
      (traverse (fun z : (Values × Nat × Invocation) × Fact => read (z.1.2.1,z.1.1)) (snd.comp snd)
        (read_computable.comp
          (pair (pair (fst.comp (snd.comp (fst.comp fst))) (fst.comp (fst.comp fst))) snd)))
      (pair (fst.comp (snd.comp fst)) snd))).of_eq ?_
  rintro ⟨vs,n,_ | ⟨i,ps⟩⟩
  · rfl
  · simp only [invoke,bind,Option.bind_some,pure]
    cases ps.mapM (read (n,vs)) <;> rfl

theorem assume_computable : CodeComputable fun z : Values × Nat × Assumption =>
    assume z.1 z.2.1 z.2.2 :=
  mapOf (fun z => shift (z.2.1-z.2.2.1)) (invoke_computable.comp (pair fst (snd.comp snd)))
    (shift_computable.comp (pair (nat_sub (fst.comp (snd.comp fst))
      (fst.comp (snd.comp (snd.comp fst)))) snd))

theorem premise_computable : CodeComputable fun z : Goal × Values × Slot =>
    premise z.1 z.2.1 z.2.2 := by
  let k := fun z : Goal × Values × Slot => z.2.2.1
  have depth : CodeComputable k := fst.comp (snd.comp snd)
  have vs : CodeComputable fun z : Goal × Values × Slot => z.2.1 := fst.comp snd
  have localFacts := traverse (fun z => assume z.2.1 (k z)) (fst.comp (snd.comp (snd.comp snd)))
    (assume_computable.comp (pair (vs.comp fst) (pair (depth.comp fst) snd)))
  have inherited := list_map (image := fun z => shift (k z)) (fst.comp (snd.comp fst))
    (shift_computable.comp (pair (depth.comp fst) snd))
  have concl := invoke_computable.comp (pair vs (pair depth (snd.comp (snd.comp (snd.comp snd)))))
  have scope := nat_add (fst.comp fst) depth
  exact bindOf (fun z hs => (invoke z.2.1 (k z) z.2.2.2.2).bind fun j =>
      some (z.1.1+k z,hs ++ z.1.2.1.map (shift (k z)),j)) localFacts
    (bindOf (fun z j => some (z.1.1.1+k z.1,z.2 ++ z.1.1.2.1.map (shift (k z.1)),j))
      (concl.comp fst) (option_some (pair (scope.comp (fst.comp fst))
        (pair (list_append (snd.comp fst) (inherited.comp (fst.comp fst))) snd))))

variable {ι : Type} [Coded ι]

abbrev GateComputable (g : ι → Gate) :=
  CodeComputable fun z : ι × Test =>
    (g z.1).check z.2.1 z.2.2.2.1.1 z.2.2.2.2.1 z.2.2.2.1.2 z.2.2.2.2.2 z.2.2.1

theorem supplied {env : ι → Engine.RelationEnv} {language : ι → LanguageDef.Source}
    (relations : TuplesComputable env) (data : CodeComputable fun i => Conversion.dataOf (language i))
    (m : Paths.Mode) : GateComputable (fun z : ι × m.Offers =>
      m.gate (env z.1) (language z.1) z.2) :=
  (Paths.test_computable relations data m).comp (pair (fst.comp fst) (pair (snd.comp fst) snd))

theorem generated {env : ι → Engine.RelationEnv} {language : ι → LanguageDef.Source}
    (relations : TuplesComputable env) (data : CodeComputable fun i => Conversion.dataOf (language i))
    (m : Paths.Mode) : GateComputable (fun z : ι × Nat =>
      m.gate (env z.1) (language z.1) (m.generate z.2)) :=
  (Paths.bounded_computable relations data m).comp (pair (fst.comp fst) (pair (snd.comp fst) snd))

variable {g : ι → Gate} (guards : GateComputable g)
include guards

theorem permit_computable :
    CodeComputable fun z : ι × Values × Test => permit (g z.1) z.2.1 z.2.2 := by
  let Input := ι × Values × Test
  have ctx : CodeComputable fun z : Input => (z.2.2.2.1,z.2.1) :=
    pair (fst.comp (snd.comp (snd.comp snd))) (fst.comp snd)
  have states : CodeComputable fun z : Input => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have lhs := read_computable.comp (pair ctx (snd.comp (fst.comp states)))
  have rhs := read_computable.comp (pair ctx (snd.comp (snd.comp states)))
  have check : CodeComputable fun t : (Input × Pattern) × Pattern =>
      (g t.1.1.1).check t.1.1.2.2.1 t.1.1.2.2.2.2.1.1 t.1.1.2.2.2.2.2.1 t.1.2 t.2 t.1.1.2.2.2.1 :=
    guards.comp (pair (fst.comp (fst.comp fst))
      (pair ((fst.comp (snd.comp snd)).comp (fst.comp fst))
      (pair ((fst.comp ctx).comp (fst.comp fst))
      (pair (pair ((fst.comp (fst.comp states)).comp (fst.comp fst)) (snd.comp fst))
       (pair ((fst.comp (snd.comp states)).comp (fst.comp fst)) snd)))))
  let final := fun (t : Input × Pattern) w => (g t.1.1).check t.1.2.2.1
    t.1.2.2.2.2.1.1 t.1.2.2.2.2.2.1 t.2 w t.1.2.2.2.1
  let next := fun (z : Input) x => Option.casesOn (motive := fun _ => Bool)
    (read (z.2.2.2.1,z.2.1) z.2.2.2.2.2.2) false (final (z,x))
  refine (option_casesOn (onSome := next) lhs (const false)
    (option_casesOn (onSome := final) (rhs.comp fst) (const false) check)).of_eq ?_
  intro z
  unfold permit next final
  cases read (z.2.2.2.1,z.2.1) z.2.2.2.2.1.2 <;>
    cases read (z.2.2.2.1,z.2.1) z.2.2.2.2.2.2 <;> rfl

set_option maxHeartbeats 450000

theorem instantiate_computable :
    CodeComputable fun z : ι × Goal × Values × Schema =>
      instantiate (g z.1) z.2.1 z.2.2.1 z.2.2.2 := by
  let Input := ι × Goal × Values × Schema
  have vs : CodeComputable fun z : Input => z.2.2.1 := fst.comp (snd.comp snd)
  have rule : CodeComputable fun z : Input => z.2.2.2 := snd.comp (snd.comp snd)
  have q : CodeComputable fun z : Input => z.2.1 := fst.comp snd
  have names := decide_eq_computable (Decoder.list string)
    (list_map (image := fun _ p => p.1) vs (fst.comp snd)) (fst.comp rule)
  have scopes := list_all
    (test := fun z t => t.2.2.isWellScopedAt (z.2.1.1 + t.2.1)) vs
    (isWellScopedAt_computable.comp (pair
      (nat_add ((fst.comp q).comp fst) (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd))))
  have target := decide_eq_computable (Decoder.option facts)
    (invoke_computable.comp (pair vs (pair (const 0) (fst.comp (snd.comp rule)))))
    (option_some (snd.comp (snd.comp q)))
  have tests := list_all (test := fun z => permit (g z.1) z.2.2.1)
    (snd.comp (snd.comp (snd.comp rule)))
    ((permit_computable guards).comp (pair (fst.comp fst) (pair (vs.comp fst) snd)))
  have premises := traverse (fun z => premise z.2.1 z.2.2.1) (fst.comp (snd.comp (snd.comp rule)))
    (premise_computable.comp (pair (q.comp fst) (pair (vs.comp fst) snd)))
  refine (CodeComputable.ite (CodeComputable.and names (CodeComputable.and scopes
    (CodeComputable.and target tests))) premises option_none).of_eq ?_
  intro z
  simp only [instantiate,Bool.and_eq_true,decide_eq_true_eq]

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
