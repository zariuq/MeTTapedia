module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedTables

/-!
# Transporting row images and their proof receipts

A dependent template may change the arity and split a table into
several instantiated signatures. Each image keeps its source record
and its translated dependent proof. If a separate receiver catalog
is supplied, agreement reduces to parsing the translated tuple at
that receiver. The dependent proof is carried through the chosen
plan in either case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows

open Paths (Mode)
open DependentJudgments (Language Context Call Term Receipts Formed Valid Templates)
open DependentJudgments.Graft (Plan)
open RowPartitions (select indexed positions lookup tables)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {m o : Mode} {L K J : Language} {n : Nat}
    {f : Templates L.judgments K.judgments} {g : Templates K.judgments J.judgments}

def send (d : Plan L K f) (x : Fact m L n) : Fact m K n :=
  ⟨x.origin,f.call x.goal,d.result x.proof⟩

def retag (u : Image m o) (x : Fact m L n) : Fact o L n :=
  ⟨u.row x.origin,x.goal,x.proof⟩

theorem sent {Γ : Context n} {x : Fact m L n} (d : Plan L K f) (ok : Verified Γ x) :
    Verified (Γ.mapConst f.names) (send d x) := by
  have seen := d.accepted (book := #[]) (q := request (L := L) Γ x.goal) ok
  have empty : DependentJudgments.Graft.transportBook f #[] = #[] := by
    apply Array.toList_inj.mp
    simp [DependentJudgments.Graft.transportBook]
  rw [empty] at seen
  exact seen

theorem typed {Γ : Context n} {x : Fact m L n} (d : Plan L K f) (ok : Verified Γ x) :
    ∀ i : Fin (K.judgments.get (f.call x.goal).index).count,
      FormationSensitive.Typing (DependentJudgments.rules K.entry) (Γ.mapConst f.names)
        ((f.call x.goal).values i.rev)
        ((key (send d x)).2.get ⟨i.val,by simp [send,key,DependentJudgments.Headers.key,
          DependentJudgments.Headers.sorts]⟩) :=
  (sent d ok).typed.2

theorem compose {Γ : Context n} {x : Fact m L n} (d : Plan L K f) (e : Plan K J g)
    (ok : Verified Γ x) :
    send (d.compose e) x = send e (send d x) := by
  have eq := d.fusion e (book := #[]) (q := request (L := L) Γ x.goal) (xs := x.proof) ok
  simp only [send,Templates.composite,eq]

theorem compose_rows {Γ : Context n} {xs : List (Fact m L n)} (d : Plan L K f) (e : Plan K J g)
    (ok : ∀ x ∈ xs, Verified Γ x) :
    xs.map (send (d.compose e)) = (xs.map (send d)).map (send e) := by
  rw [List.map_map]
  exact List.map_congr_left fun x mem => compose d e (ok x mem)

theorem agree (u : Image m o) (d : Plan L K f) (x : Fact m L n) :
    retag u (send d x) = send d (retag u x) := rfl

theorem grouped (d : Plan L K f) (k : Key n) (xs : List (Fact m L n)) :
    indexed key k (xs.map (send d)) =
      (indexed (fun x => DependentJudgments.Headers.key (f.call x.goal)) k xs).map
        (fun p => (send d p.1,p.2)) :=
  RowPartitions.indexed_map _ _ _ _

theorem source_rank (d : Plan L K f) (xs : List (Fact m L n))
    {i : Nat} {x : Fact m L n} (seen : xs[i]? = some x) :
    let k := key (send d x)
    let j := (select (key ∘ send d) k (xs.take i)).length
    lookup key k (xs.map (send d)) j = some (send d x,i) := by
  intro k j
  have hit := RowPartitions.recover (key ∘ send d) xs seen
  change (indexed (key ∘ send d) k xs)[j]? = some (x,i) at hit
  rw [lookup,RowPartitions.indexed_map,List.getElem?_map,hit]
  rfl

variable {a b : Catalog} {ps : List (Record a.mode)} {Γ : Context n}
    {formation : Receipts L.declarations} {logs : List (DependentJudgments.Record L)}
    {ys : List (Fact a.mode L n)}

theorem recover_image (ok : build a ps L Γ formation logs = some ys) (d : Plan L K f)
    {k : Key n} {vs : List (List (Term n))} (table : (k,vs) ∈ declarations (ys.map (send d)))
    {j : Nat} {t : List (Term n)} (atRank : vs[j]? = some t) :
    ∃ (x : Fact a.mode L n) (i : Nat),
      ys[i]? = some x ∧ key (send d x) = k ∧
      (select (key ∘ send d) k (ys.take i)).length = j ∧
      tuple (send d x) = t ∧
      ps[x.origin.2]? = some x.origin.1.2 ∧ a.issue x.origin.1.2 = some x.origin.1.1 ∧
      logs[i]? = some x.proof ∧
      DependentJudgments.review K #[] (f.request (request (L := L) Γ x.goal))
        (d.result x.proof) := by
  obtain ⟨z,i,mem,rfl⟩ := (RowPartitions.table_row key tuple table j t).mp atRank
  rw [lookup,RowPartitions.indexed_map,List.getElem?_map] at mem
  obtain ⟨⟨x,l⟩,found,eq⟩ := Option.map_eq_some_iff.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨seen,tag,pos⟩ := (RowPartitions.lookup_iff (key ∘ send d) k ys j l x).mp found
  obtain ⟨_,proof,sub,hit,_,read,_⟩ := source ok seen
  exact ⟨x,l,seen,tag,pos,rfl,sub,hit,proof,sent d read.2⟩

def fits (u : Image m o) (d : Plan L K f) (xs : List (Fact m L n)) :=
  xs.all fun x => decide (parse K n (u.row x.origin) = some (send d x).goal)

theorem rechecked_iff (ok : build a ps L Γ formation logs = some ys)
    {u : Image a.mode b.mode} (moves : Carries a b u ps) (d : Plan L K f)
    {target : Receipts K.declarations}
    (checked : DependentJudgments.replay K.entry K.declarations target) :
    build b (ps.map u.send) K (Γ.mapConst f.names) target (logs.map d.result) =
      some ((ys.map (send d)).map (retag u)) ↔ fits u d ys := by
  obtain ⟨_,raw,traces,each⟩ := build_iff.mp ok
  rw [build_iff,and_iff_right checked,moves.rows,← raw,← traces]
  simp only [List.map_map,List.forall_mem_map,fits,List.all_eq_true,decide_eq_true_eq]
  refine and_iff_right rfl |>.trans ((and_iff_right rfl).trans ?_)
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  exact and_iff_left (sent d (each _ hx).2)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows
