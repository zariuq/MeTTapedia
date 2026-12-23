module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedTransport
public import Mettapedia.GSLT.Compilation.Correctness.DependentMapReplay

/-!
# An executable direct image of the typed provider

After reading the source, transfer each particular dependent proof
script through the checked interpretation. A single failure prevents
publication of the image. No search for proofs of the same receiving
tuple is involved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows

open Paths (Mode)
open DependentJudgments (Language Context Call Term Receipts Formed Derives Direct)
open RowPartitions (select indexed positions lookup tables)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {m : Mode} {L K : Language} {n : Nat}

def move (d : Direct L K) (fuel : Nat) (Γ : Context n)
    (src : Receipts L.declarations) (dst : Receipts K.declarations)
    (x : Fact m L n) : Option (Fact m K n) :=
  (d.transfer fuel (request (L := L) Γ x.goal) src dst x.proof).map
    fun out => ⟨x.origin,d.templates.call x.goal,out⟩

def project (a : Catalog) (ps : List (Record a.mode)) (d : Direct L K) (fuel : Nat)
    (Γ : Context n) (src : Receipts L.declarations) (dst : Receipts K.declarations)
    (logs : List (DependentJudgments.Record L)) := do
  let xs ← build a ps L Γ src logs
  xs.mapM (move d fuel Γ src dst)

variable {a : Catalog} {ps : List (Record a.mode)} {d : Direct L K} {fuel : Nat} {Γ : Context n}
    {src : Receipts L.declarations} {dst : Receipts K.declarations}
    {logs : List (DependentJudgments.Record L)}

theorem moved {x : Fact m L n} {y : Fact m K n}
    (ok : move d fuel Γ src dst x = some y) :
    y.origin = x.origin ∧ y.goal = d.templates.call x.goal ∧
    x.proof.length = y.proof.length ∧
    d.transfer fuel (request (L := L) Γ x.goal) src dst x.proof = some y.proof ∧
    DependentJudgments.accept K (request (L := K) (Γ.mapConst d.templates.names) y.goal) dst y.proof ∧
    DependentJudgments.Realizes (L := L) (K := K) d.templates := by
  obtain ⟨o,seen,rfl⟩ := Option.map_eq_some_iff.mp ok
  have good := d.transferred seen
  refine ⟨rfl,rfl,good.2.2.2,seen,?_,good.1⟩
  simp only [Direct.transfer,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at seen
  obtain ⟨_,_,_,_,_,_,_,accepted,rfl⟩ := seen
  exact AuthoredStages.Derived.Ordered.passed accepted

private theorem matching {X Y : Type} {fn : X → Option Y} {xs : List X} {ys : List Y}
    (done : xs.mapM fn = some ys) {i : Nat} {y : Y} (seen : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ fn x = some y := by
  obtain ⟨len,all⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp done)
  obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp seen
  have before : i < xs.length := len.symm ▸ h
  exact ⟨xs[i],List.getElem?_eq_getElem before,(all i before h).trans (congrArg some eq)⟩

theorem order {ys : List (Fact a.mode K n)}
    (ok : project a ps d fuel Γ src dst logs = some ys) :
    ys.map Fact.origin = a.rows ps := by
  obtain ⟨xs,input,done⟩ := Option.bind_eq_some_iff.mp ok
  rw [← (build_iff.mp input).2.1]
  have rel := List.mapM_eq_some_iff_forall₂.mp done
  clear ok input done
  induction rel with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,(moved h).1,ih]

theorem projected {ys : List (Fact a.mode K n)}
    (ok : project a ps d fuel Γ src dst logs = some ys)
    {k : Key n} {vs : List (List (Term n))} (table : (k,vs) ∈ declarations ys)
    {j : Nat} {t : List (Term n)} (atRank : vs[j]? = some t) :
    ∃ (x : Fact a.mode L n) (y : Fact a.mode K n) (i : Nat),
      ys[i]? = some y ∧ key y = k ∧ tuple y = t ∧ (select key k (ys.take i)).length = j ∧
      y.origin = x.origin ∧ ps[x.origin.2]? = some x.origin.1.2 ∧
      a.issue x.origin.1.2 = some x.origin.1.1 ∧ logs[i]? = some x.proof ∧
      Reads Γ x ∧ y.goal = d.templates.call x.goal ∧
      d.transfer fuel (request (L := L) Γ x.goal) src dst x.proof = some y.proof ∧
      DependentJudgments.accept K (request (L := K) (Γ.mapConst d.templates.names) y.goal) dst y.proof ∧
      DependentJudgments.Realizes (L := L) (K := K) d.templates := by
  obtain ⟨xs,incoming,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,i,mem,rfl⟩ := (RowPartitions.table_row key tuple table j t).mp atRank
  obtain ⟨seen,tag,pos⟩ := (RowPartitions.lookup_iff ..).mp mem
  obtain ⟨x,hit,transferred⟩ := matching done seen
  obtain ⟨_,proof,sub,issued,_,read,_⟩ := source incoming hit
  obtain ⟨same,goal,_,moved,accepted,realized⟩ := moved transferred
  exact ⟨x,y,i,seen,tag,rfl,pos,same,sub,issued,proof,read,goal,moved,accepted,realized⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows
