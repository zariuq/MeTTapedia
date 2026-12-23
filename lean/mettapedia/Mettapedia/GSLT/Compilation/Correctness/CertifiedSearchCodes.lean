module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedOrderedSearch
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericEnumeration

/-!
# Computability of the ordered generator

This tracks the list actually computed by the judgment interpreter,
including every repeated proposal and every combination of replies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric.Search

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL
open EngineCoded.Schematic (mapOf bindOf Decoder)
open EngineCoded.Schematic.Uniform.Conversion (decide_eq_computable)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

theorem hyp_computable : CodeComputable Receipt.hyp :=
  pack (pair (const 0) (pair CodeComputable.id (pair list_nil list_nil)))

theorem rule_computable : CodeComputable fun z : Nat × Values × List Receipt =>
    Receipt.rule z.1 z.2.1 z.2.2 :=
  pack (pair (const 1) CodeComputable.id)

theorem locals_computable : CodeComputable locals :=
  list_map (image := fun _ => Receipt.hyp)
    (list_filter (test := fun (q : Goal) i => decide (q.2.1[i]? = some q.2.2))
      (list_range (list_length (fst.comp snd)))
      (decide_eq_computable (Decoder.option facts) (element (fst.comp (snd.comp fst)) snd)
        (option_some (snd.comp (snd.comp fst)))))
    (hyp_computable.comp snd)

theorem add_computable : CodeComputable₂ add :=
  list_flatMap (image := fun (z : List Receipt × Replies) x => z.2.map (x :: ·)) fst
    (list_map (image := fun z xs => z.2 :: xs) (snd.comp fst) (list_cons (snd.comp fst) snd))

theorem product_computable : CodeComputable product :=
  list_foldr (step := fun _ => add) CodeComputable.id (const [[]]) (add_computable.comp snd)

theorem consume_computable : CodeComputable₂ consume := by
  have count : CodeComputable fun z : State × Plan => z.2.2.2.length :=
    list_length (snd.comp (snd.comp snd))
  have prefixAnswers := product_computable.comp (list_take count (fst.comp fst))
  exact pair (list_drop count (fst.comp fst)) (list_append (snd.comp fst)
    (list_map (image := fun z => Receipt.rule z.2.1 z.2.2.1) prefixAnswers
      (rule_computable.comp (pair (fst.comp (snd.comp fst))
        (pair (fst.comp (snd.comp (snd.comp fst))) snd)))))

theorem ask_computable : CodeComputable ask :=
  list_flatMap (image := fun _ (p : Plan) => p.2.2) CodeComputable.id (snd.comp (snd.comp snd))

theorem collect_computable : CodeComputable₂ collect :=
  snd.comp (list_foldl (step := fun _ => consume) fst (pair snd list_nil)
    (consume_computable.comp snd))

private theorem singleton_list {α : Type} [Coded α] :
    CodeComputable fun x : Option α => x.toList := by
  refine (option_casesOn (onSome := fun _ v => [v]) CodeComputable.id
    list_nil (list_cons snd list_nil)).of_eq ?_
  intro x
  cases x <;> rfl

variable {ι : Type} [Coded ι] {g : ι → Gate} (guards : GateComputable g)

abbrev Input (ι : Type) := ι × Table × Goal

include guards in
theorem attempt_computable :
    CodeComputable fun z : (Input ι × Nat) × Values =>
      attempt (g z.1.1.1) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2 := by
  let Job := (Input ι × Nat) × Values
  have data : CodeComputable fun z : Job => z.1.1 := fst.comp fst
  have i : CodeComputable fun z : Job => z.1.2 := snd.comp fst
  have rs := fst.comp (snd.comp data)
  have read := element rs i
  have instantiated := (instantiate_computable guards).comp (pair
    ((fst.comp data).comp fst) (pair ((snd.comp (snd.comp data)).comp fst)
      (pair (snd.comp fst) snd)))
  exact bindOf (fun z r => (instantiate (g z.1.1.1) z.1.1.2.2 z.2 r).map
      (fun qs => (z.1.2,z.2,qs))) read
    (mapOf (fun z qs => (z.1.1.2,z.1.2,qs)) instantiated
      (pair (i.comp (fst.comp fst)) (pair (snd.comp (fst.comp fst)) snd)))

variable {offers : ι → Family.Offers} (propose : CodeComputable₂ offers)

include guards propose

theorem round_computable : CodeComputable fun z : Input ι =>
    round (g z.1) z.2.1 (offers z.1) z.2.2 := by
  have tryOne := singleton_list.comp (attempt_computable guards)
  have atRule := list_flatMap
    (image := fun (z : Input ι × Nat) vs => (attempt (g z.1.1) z.1.2.1 z.1.2.2 z.2 vs).toList)
    (propose.comp (pair (fst.comp fst) snd)) tryOne
  exact list_flatMap
    (image := fun (z : Input ι) i => (offers z.1 i).flatMap fun vs =>
      (attempt (g z.1) z.2.1 z.2.2 i vs).toList)
    (list_range (list_length (fst.comp snd))) atRule

theorem solve_computable : CodeComputable fun z : Nat × Input ι =>
    solve (g z.2.1) z.2.2.1 (offers z.2.1) z.1 z.2.2.2 := by
  let plans := fun z : Input ι => round (g z.1) z.2.1 (offers z.1) z.2.2
  let children := fun z : Input ι => (ask (plans z)).map (fun q => (z.1,z.2.1,q))
  have step : CodeComputable plans := round_computable guards propose
  have calls : CodeComputable children :=
    list_map (image := fun z q => (z.1,z.2.1,q)) (ask_computable.comp step)
      (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) snd))
  refine fuel (run := fun k (z : Input ι) => solve (g z.1) z.2.1 (offers z.1) k z.2.2)
    (base := fun _ => []) (calls := fun _ => children)
    (combine := fun _ z rs => locals z.2.2 ++ collect (plans z) rs)
    (fun _ => rfl) ?_ list_nil (calls.comp snd)
    (list_append (locals_computable.comp (snd.comp (snd.comp (fst.comp snd))))
      (collect_computable.comp (pair (step.comp (fst.comp snd)) (snd.comp snd))))
  intro n z
  simp only [children,List.map_map,Function.comp_def,collect_eq,solve]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric.Search
