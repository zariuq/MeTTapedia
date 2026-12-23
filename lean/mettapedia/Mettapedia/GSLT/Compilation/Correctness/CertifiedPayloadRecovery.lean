module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedProvider

/-!
# Resolving an installed local rank to the submitted payload

A local index first finds a global ordinal in the verified image.
At that ordinal recover both proof scripts, the original primitive
selection, and the receiving tuple. All of these associations are
computed from the checked batch and its order. They do not require
injectivity of the tuple transformation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

namespace Catalog

theorem active_order {a : Catalog} {ps : List (Record a.mode)} (ok : a.Active ps) :
    (a.rows ps).map (fun r => (r.1.2,r.2)) = ps.zipIdx := by
  rw [rows,List.map_filterMap]
  have seen : ∀ p ∈ ps.zipIdx, (a.issue p.1).isSome :=
    fun p h => ok _ (List.fst_mem_of_mem_zipIdx h)
  generalize ps.zipIdx = xs at seen ⊢
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp (seen p List.mem_cons_self)
    have rest := ih (fun x mem => seen x (List.mem_cons_of_mem _ mem))
    simp only [List.filterMap_cons,read,Option.map_some,rest]

end Catalog

namespace TypedRows

open Paths (Mode)
open DependentJudgments (Language Context Call Term Receipts Direct)
open RowPartitions (select indexed lookup)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {m : Mode} {L K : Language} {n : Nat}

structure Payload (m : Mode) (L K : Language) (n : Nat) where
  index : Nat
  source : Fact m L n
  target : Fact m K n

def resolve (x : Publication m L K n) (k : Key n) (rank : Nat) : Option (Payload m L K n) := do
  let (target,i) ← lookup key k x.after rank
  let source ← x.before[i]?
  return ⟨i,source,target⟩

theorem resolve_iff {x : Publication m L K n} {k : Key n} {j : Nat} {z : Payload m L K n} :
    resolve x k j = some z ↔ x.before[z.index]? = some z.source ∧
      x.after[z.index]? = some z.target ∧ key z.target = k ∧
      (select key k (x.after.take z.index)).length = j := by
  simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨⟨target,i⟩,picked,source,hit,rfl⟩
    exact ⟨hit,(RowPartitions.lookup_iff ..).mp picked⟩
  · rintro ⟨hit,picked⟩
    exact ⟨(z.target,z.index),(RowPartitions.lookup_iff ..).mpr picked,z.source,hit,rfl⟩

variable {a : Catalog} {ps : List (Record a.mode)} {s : Input L n} {d : Direct L K}
    {fuel : Nat} {Γ : Context n} {src : Receipts L.declarations}
    {dst : Receipts K.declarations} {logs : List (DependentJudgments.Record L)}
    {available : List (Table n)} {x : Publication a.mode L K n}
    (ok : publish a ps s d fuel Γ src dst logs available = some x)

include ok

theorem locate {k : Key n} (ours : k ∈ x.proposed.map Prod.fst) {vs : List (List (Term n))}
    (read : RowPartitions.find x.installed k = some vs) (rank : Nat) (v : List (Term n)) :
    vs[rank]? = some v ↔ ∃ z, resolve x k rank = some z ∧ tuple z.target = v := by
  obtain ⟨⟨name,rows⟩,inside,rfl⟩ := List.mem_map.mp ours
  obtain rfl := Option.some.inj (read.symm.trans (offered ok inside))
  obtain ⟨_,_,_,_,_,transferred,proposal, _⟩ := publish_iff.mp ok
  have lengths := (List.mapM_eq_some_iff_forall₂.mp transferred).length_eq
  unfold TypedRows.proposal at proposal
  split at proposal
  · rename_i empty
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp proposal
    rw [← eq,List.mem_singleton] at inside
    obtain ⟨_,rfl⟩ := Prod.mk.inj inside
    have none := List.isEmpty_iff.mp empty
    simp [resolve,lookup,indexed,select,none]
  · rw [← Option.some.inj proposal] at inside
    rw [RowPartitions.table_row key tuple inside]
    constructor
    · rintro ⟨t,i,hit,rfl⟩
      obtain ⟨here,tag,ordinal⟩ := (RowPartitions.lookup_iff ..).mp hit
      have prior : i < x.before.length := lengths.symm ▸ (List.getElem?_eq_some_iff.mp here).choose
      exact ⟨⟨i,x.before[i],t⟩,resolve_iff.mpr ⟨List.getElem?_eq_getElem prior,here,tag,ordinal⟩,rfl⟩
    · rintro ⟨z,hit,rfl⟩
      exact ⟨z.target,z.index,(RowPartitions.lookup_iff ..).mpr (resolve_iff.mp hit).2,rfl⟩

theorem verified {k : Key n} {j : Nat} {z : Payload a.mode L K n}
    (read : resolve x k j = some z) :
    let r := z.source.origin.1.2
    z.source.origin.2 = z.index ∧ ps[z.index]? = some r ∧
    a.issue r = some z.source.origin.1.1 ∧ z.target.origin = z.source.origin ∧
    key z.source = s.header ∧ key z.target = k ∧
    logs[z.index]? = some z.source.proof ∧
    DependentJudgments.accept L (request (L := L) Γ z.source.goal) src z.source.proof ∧
    z.target.goal = d.templates.call z.source.goal ∧
    d.transfer fuel (request (L := L) Γ z.source.goal) src dst z.source.proof = some z.target.proof ∧
    DependentJudgments.accept K (request (L := K) (Γ.mapConst d.templates.names) z.target.goal)
      dst z.target.proof := by
  obtain ⟨active,_,_,checked,aligned,done,_⟩ := publish_iff.mp ok
  obtain ⟨before,after,targetKey,_⟩ := resolve_iff.mp read
  obtain ⟨row,log,pos,issued,_,fields,_⟩ := source checked before
  have old := (s.agrees_iff _).mp aligned |>.2 _ (List.mem_of_getElem? before)
  obtain ⟨left,rflLeft⟩ := List.getElem?_eq_some_iff.mp before
  obtain ⟨right,rflRight⟩ := List.getElem?_eq_some_iff.mp after
  have transfer := (List.forall₂_iff_get.mp
    (List.mapM_eq_some_iff_forall₂.mp done)).2 z.index left right
  simp only [List.get_eq_getElem,rflLeft,rflRight] at transfer
  obtain ⟨origin,goal,_,translated,typed,_⟩ := moved transfer
  have indexed : ps.zipIdx[z.index]? = some (z.source.origin.1.2,z.source.origin.2) := by
    rw [← Catalog.active_order active,List.getElem?_map,row]
    rfl
  rw [List.getElem?_zipIdx] at indexed
  obtain ⟨_,entry,proof⟩ := Option.map_eq_some_iff.mp indexed
  obtain ⟨rfl,same⟩ := Prod.mk.inj proof
  rw [Nat.zero_add] at same
  exact ⟨same.symm,entry,issued,origin,old,targetKey,log,
    Bool.and_eq_true_iff.mpr ⟨(build_iff.mp checked).1,fields.2⟩,goal,translated,typed⟩

theorem primitive {k : Key n} {j : Nat} {z : Payload a.mode L K n}
    (read : resolve x k j = some z) {r : Primitive.Request} {c : Choice a.mode}
    (seen : (r,c) ∈ z.source.origin.1.2.trace) :
    let t := r.2.2.2
    a.check t c ∧
      a.family.object.claim t.1 t.2.2.1.1 t.2.2.2.1 t.2.2.1.2 t.2.2.2.2 t.2.1 :=
  a.at_choice (verified ok read).2.2.1 seen

end TypedRows

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
