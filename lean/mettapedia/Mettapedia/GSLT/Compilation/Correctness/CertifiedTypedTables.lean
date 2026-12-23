module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedRows

/-!
# Verifying and partitioning a whole provider

Each published row is read and checked once against its own log.
A missing proof, surplus proof, unreadable tuple, or failed check
rejects the batch. Grouping happens after verification. A successful
family-local lookup recovers the submitted primitive record, its
original position, the instantiated terms and the dependent proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows

open Paths (Mode)
open DependentJudgments (Language Context Call Term Receipts Formed Derives)
open RowPartitions (select indexed positions lookup tables)

variable {m : Mode} {L : Language} {n : Nat}

def pairRows (L : Language) (Γ : Context n) :
    List (Row m) → List (DependentJudgments.Record L) → Option (List (Fact m L n))
  | [],[] => some []
  | x :: xs,p :: ps => do
    let row ← readOne L Γ x p
    let rest ← pairRows L Γ xs ps
    return row :: rest
  | _,_ => none

theorem pairRows_iff (Γ : Context n) (xs : List (Row m)) (ps : List (DependentJudgments.Record L))
    (ys : List (Fact m L n)) :
    pairRows L Γ xs ps = some ys ↔
      ys.map Fact.origin = xs ∧ ys.map Fact.proof = ps ∧ ∀ y ∈ ys, Reads Γ y := by
  induction xs generalizing ps ys with
  | nil => cases ps <;> cases ys <;> simp [pairRows]
  | cons x xs ih =>
    cases ps with
    | nil => cases ys <;> simp [pairRows]
    | cons p ps =>
      simp only [pairRows,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,readOne_iff,ih]
      constructor
      · rintro ⟨y,⟨rfl,rfl,read⟩,ys,⟨rfl,rfl,all⟩,rfl⟩
        exact ⟨rfl,rfl,List.forall_mem_cons.mpr ⟨read,all⟩⟩
      · cases ys with
        | nil => simp
        | cons y ys =>
          simp only [List.map_cons,List.cons.injEq,List.forall_mem_cons]
          rintro ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,head,tail⟩
          exact ⟨y,⟨rfl,rfl,head⟩,ys,⟨rfl,rfl,tail⟩,rfl,rfl⟩

def build (a : Catalog) (ps : List (Record a.mode)) (L : Language) (Γ : Context n)
    (formation : Receipts L.declarations) (logs : List (DependentJudgments.Record L)) :=
  if DependentJudgments.replay L.entry L.declarations formation then
    pairRows L Γ (a.rows ps) logs
  else none

variable {a : Catalog} {ps : List (Record a.mode)} {Γ : Context n}
    {formation : Receipts L.declarations} {logs : List (DependentJudgments.Record L)}
    {ys : List (Fact a.mode L n)}

theorem build_iff :
    build a ps L Γ formation logs = some ys ↔
      DependentJudgments.replay L.entry L.declarations formation ∧
      ys.map Fact.origin = a.rows ps ∧ ys.map Fact.proof = logs ∧ ∀ y ∈ ys, Reads Γ y := by
  unfold build
  split <;> simp_all [pairRows_iff]

theorem complete (a : Catalog) (ps : List (Record a.mode)) (L : Language) (Γ : Context n) :
    (∃ formation logs ys, build a ps L Γ formation logs = some ys) ↔
      Formed L ∧ ∀ x ∈ a.rows ps, ∃ q, parse L n x = some q ∧
        Derives L (request (L := L) Γ q) := by
  constructor
  · rintro ⟨formation,logs,ys,hit⟩
    obtain ⟨formed,same,_,all⟩ := build_iff.mp hit
    refine ⟨(DependentJudgments.verified L).mp ⟨_,formed⟩,?_⟩
    rw [← same,List.forall_mem_map]
    exact fun y mem => ⟨y.goal,(all y mem).1,(all y mem).2.derived⟩
  · rintro ⟨formed,all⟩
    obtain ⟨formation,checked⟩ := (DependentJudgments.verified L).mpr formed
    have rows : ∃ ys : List (Fact a.mode L n), ys.map Fact.origin = a.rows ps ∧ ∀ y ∈ ys, Reads Γ y := by
      generalize a.rows ps = xs at *
      induction xs with
      | nil => exact ⟨[],rfl,by simp⟩
      | cons x xs ih =>
        obtain ⟨q,read,valid⟩ := all x List.mem_cons_self
        obtain ⟨_,log,replayed⟩ := (DependentJudgments.accept_iff L _).mpr ⟨formed,valid⟩
        obtain ⟨ys,rfl,rest⟩ := ih (fun y mem => all y (List.mem_cons_of_mem _ mem))
        exact ⟨⟨x,q,log⟩ :: ys,rfl,List.forall_mem_cons.mpr
          ⟨⟨read,(Bool.and_eq_true_iff.mp replayed).2⟩,rest⟩⟩
    obtain ⟨ys,order,valid⟩ := rows
    exact ⟨formation,_,ys,build_iff.mpr ⟨checked,order,rfl,valid⟩⟩

def declarations (ys : List (Fact m L n)) : List (Key n × List (List (Term n))) :=
  tables key tuple ys

theorem selected (k : Key n) (rows : List (List (Term n))) (xs : List (Fact m L n)) :
    (k,rows) ∈ declarations xs ↔
      (∃ x ∈ xs, key x = k) ∧ rows = (select key k xs).map tuple :=
  RowPartitions.tables_iff ..

theorem no_duplicate_keys (xs : List (Fact m L n)) :
    ((declarations xs).map Prod.fst).Nodup := RowPartitions.nodup ..

theorem source (ok : build a ps L Γ formation logs = some ys)
    {x : Fact a.mode L n} {i : Nat} (seen : ys[i]? = some x) :
    (a.rows ps)[i]? = some x.origin ∧ logs[i]? = some x.proof ∧
    ps[x.origin.2]? = some x.origin.1.2 ∧ a.issue x.origin.1.2 = some x.origin.1.1 ∧
    (key x).1 = x.origin.1.1.head ∧ Reads Γ x ∧ Derives L (request (L := L) Γ x.goal) := by
  obtain ⟨_,rows,proofs,all⟩ := build_iff.mp ok
  have raw : (a.rows ps)[i]? = some x.origin := by rw [← rows,List.getElem?_map,seen]; rfl
  have proof : logs[i]? = some x.proof := by rw [← proofs,List.getElem?_map,seen]; rfl
  obtain ⟨pos,issued⟩ := (a.rows_iff _).mp (List.mem_of_getElem? raw)
  have read := all x (List.mem_of_getElem? seen)
  exact ⟨raw,proof,pos,issued,(declared read.1).1,read,read.2.derived⟩

theorem recover (ok : build a ps L Γ formation logs = some ys)
    {k : Key n} {vs : List (List (Term n))} (table : (k,vs) ∈ declarations ys)
    {j : Nat} {t : List (Term n)} (atRank : vs[j]? = some t) :
    ∃ (x : Fact a.mode L n) (i : Nat),
      ys[i]? = some x ∧ key x = k ∧ (select key k (ys.take i)).length = j ∧
      tuple x = t ∧ (a.rows ps)[i]? = some x.origin ∧ logs[i]? = some x.proof ∧
      ps[x.origin.2]? = some x.origin.1.2 ∧ a.issue x.origin.1.2 = some x.origin.1.1 ∧
      DependentJudgments.accept L (request (L := L) Γ x.goal) formation x.proof ∧
      (∀ a ∈ x.origin.1.1.tuple, a.isGroundAt n) ∧
      DependentJudgments.readTelescope L.entry (fun _ => none)
        (L.judgments.get x.goal.index).telescope Fin.elim0 x.origin.1.1.tuple = some t := by
  obtain ⟨x,i,mem,rfl⟩ := (RowPartitions.table_row key tuple table j t).mp atRank
  obtain ⟨seen,tag,pos⟩ := (RowPartitions.lookup_iff ..).mp mem
  obtain ⟨old,log,sub,issued,_,read,_⟩ := source ok seen
  exact ⟨x,i,seen,tag,pos,rfl,old,log,sub,issued,
    Bool.and_eq_true_iff.mpr ⟨(build_iff.mp ok).1,read.2⟩,
    ((parse_iff ..).mp read.1).1,(declared read.1).2⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows
