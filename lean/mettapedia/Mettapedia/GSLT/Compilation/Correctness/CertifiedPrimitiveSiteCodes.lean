module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveCoding

/-!
# Request locations and instantiation are computable on codes
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Codes

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (mapOf bindOf)
open Numeric (packet packet_computable)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

theorem indexed {α : Type} [Coded α] (fallback : α) :
    CodeComputable fun ps : List α => ps.zipIdx := by
  refine (list_zipWith (combine := fun _ p n => (p,n)) fallback 0 CodeComputable.id
    (list_range (list_length CodeComputable.id)) snd).of_eq ?_
  intro ps
  rw [List.zipIdx_eq_zip_range',List.range_eq_range']
  rfl

abbrev Node := List Nat × Receipt

def children (n : Node) : List Node :=
  (packet n.2).2.2.2.zipIdx.map fun p => (n.1 ++ [p.2],p.1)

def join (n : Node) (rs : List (List Site)) : List Site :=
  if (packet n.2).1 = 0 then []
  else (n.1,(packet n.2).2.1,(packet n.2).2.2.1) :: rs.flatten

def walk : Nat → Node → List Site
  | 0,_ => []
  | k+1,n => join n ((children n).map (walk k))

theorem children_computable : CodeComputable children :=
  list_map (image := fun n p => (n.1 ++ [p.2],p.1))
    ((indexed (.hyp 0 : Receipt)).comp
      (snd.comp (snd.comp (snd.comp (packet_computable.comp snd)))))
    (pair (list_append (fst.comp fst) (list_cons (snd.comp snd) list_nil)) (fst.comp snd))

theorem join_computable : CodeComputable₂ join := by
  have p : CodeComputable fun z : Node × List (List Site) => packet z.1.2 :=
    packet_computable.comp (snd.comp fst)
  refine (CodeComputable.ite (nat_eq (fst.comp p) (const 0)) list_nil
    (list_cons (pair (fst.comp fst)
      (pair (fst.comp (snd.comp p)) (fst.comp (snd.comp (snd.comp p)))))
      (list_flatten snd))).of_eq ?_
  intro z
  simp only [join,decide_eq_true_eq]

theorem walk_computable : CodeComputable₂ walk :=
  fuel (base := fun _ => []) (calls := fun _ => children) (combine := fun _ => join)
    (fun _ => rfl) (fun _ _ => rfl) list_nil (children_computable.comp snd) (join_computable.comp snd)

theorem below_eq (u : List Nat) (ds : List Receipt) (i : Nat) :
    below u i ds = (ds.zipIdx i).flatMap fun p => sites (u ++ [p.2]) p.1 := by
  induction ds generalizing i with
  | nil => rfl
  | cons p ds ih => rw [below,List.zipIdx_cons,List.flatMap_cons,ih]

theorem walk_eq (k : Nat) (p : Receipt) (u : List Nat) (enough : code p < k) :
    walk k (u,p) = sites u p := by
  induction k generalizing p u with
  | zero => omega
  | succ k ih =>
    cases p with
    | hyp => rfl
    | rule i vs ds =>
      simp only [walk,join,children,packet,Nat.one_ne_zero,↓reduceIte,List.map_map,sites,below_eq]
      apply congrArg (List.cons _)
      rw [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro pair hit
      exact ih _ _ ((Numeric.child_lt i vs (List.fst_mem_of_mem_zipIdx hit)).trans_le
        (Nat.le_of_lt_succ enough))

theorem sites_computable : CodeComputable₂ sites :=
  (walk_computable.comp (pair (nat_add (code'.comp snd) (const 1)) CodeComputable.id)).of_eq
    fun _ => walk_eq _ _ _ (Nat.lt_succ_self _)

theorem instantiate_computable : CodeComputable₂ instantiate := by
  let Input := Values × Numeric.Test
  have d : CodeComputable fun z : Input => z.2.2.1 := fst.comp (snd.comp snd)
  have read := pair d (fst (α := Values) (β := Numeric.Test))
  have lhs := fst.comp (snd.comp (snd.comp (snd (α := Values) (β := Numeric.Test))))
  have rhs := snd.comp (snd.comp (snd.comp (snd (α := Values) (β := Numeric.Test))))
  have x := Numeric.read_computable.comp (pair read (snd.comp lhs))
  have y := Numeric.read_computable.comp (pair read (snd.comp rhs))
  exact bindOf (fun z v => (Numeric.read (z.2.2.1,z.1) z.2.2.2.2.2).bind fun w =>
    some (z.2.1,z.2.2.1,(z.2.2.2.1.1,v),(z.2.2.2.2.1,w))) x
    (bindOf (fun z w =>
      some (z.1.2.1,z.1.2.2.1,(z.1.2.2.2.1.1,z.2),(z.1.2.2.2.2.1,w)))
      (y.comp fst) (option_some
        (pair ((fst.comp snd).comp (fst.comp fst)) (pair (d.comp (fst.comp fst))
          (pair (pair ((fst.comp lhs).comp (fst.comp fst)) (snd.comp fst))
            (pair ((fst.comp rhs).comp (fst.comp fst)) snd))))))

private def emptyTest : Numeric.Test :=
  (.apart,0,(.base "",.bvar 0),(.base "",.bvar 0))

theorem atSite_computable : CodeComputable₂ atSite := by
  let Input := Numeric.Table × Site
  have rule : CodeComputable fun z : Input => z.1[z.2.2.1]? :=
    Numeric.element fst (fst.comp (snd.comp snd))
  have tests := Numeric.traverse (fun (z : Input × Numeric.Schema) => instantiate z.1.2.2.2)
    (snd.comp (snd.comp (snd.comp snd)))
    (instantiate_computable.comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst)))) snd))
  exact bindOf (fun z r =>
      (r.2.2.2.mapM (instantiate z.2.2.2)).bind fun xs =>
        some (xs.zipIdx.map fun e => (z.2.1,z.2.2.1,e.2,e.1))) rule
    (bindOf (fun z xs => some (xs.zipIdx.map fun e => (z.1.2.1,z.1.2.2.1,e.2,e.1)))
      tests (option_some (list_map
        (image := fun (z : (Input × Numeric.Schema) × List Numeric.Test) (e : Numeric.Test × Nat) =>
          (z.1.1.2.1,z.1.1.2.2.1,e.2,e.1))
        ((indexed emptyTest).comp snd)
        (pair (fst.comp (snd.comp (fst.comp (fst.comp fst))))
          (pair (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))
            (pair (snd.comp snd) (fst.comp snd)))))))

theorem requests_computable : CodeComputable₂ Primitive.requests :=
  mapOf (fun _ => List.flatten)
    (Numeric.traverse (fun z => atSite z.1) (sites_computable.comp (pair list_nil snd))
      (atSite_computable.comp (pair (fst.comp fst) snd))) (list_flatten snd)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Codes
