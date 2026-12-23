module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedDirect
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedHeaderAlignment
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedRowRegistration

/-!
# Publishing dependent provider images

One source declaration is identified by its occurrence and supplied
sort vector. Every submitted proof must issue a row. Every row must
match that declaration at the supplied vector. Nonempty images are
partitioned by the actual target call headers. For an empty source,
projection requires a determined target header and adds no answers.

Registration examines all declarations including ones the current
query will never use. Local lookup recovers the originating row and
the two verified proof logs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows

open Paths (Mode)
open DependentJudgments (Language Context Call Term Receipts Direct Templates)
open RowPartitions (select tables load)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

abbrev Table (n : Nat) := Key n × List (List (Term n))

structure Input (L : Language) (n : Nat) where
  index : Fin L.judgments.length
  sorts : List (Term n)

structure Publication (m : Mode) (L K : Language) (n : Nat) where
  before : List (Fact m L n)
  after : List (Fact m K n)
  proposed : List (Table n)
  installed : List (Table n)

variable {m : Mode} {L K : Language} {n : Nat}

def Input.header (s : Input L n) : Key n := ((L.judgments.get s.index).header.name,s.sorts)

def Input.agrees (s : Input L n) (xs : List (Fact m L n)) : Bool :=
  xs.all (fun x => decide (x.goal.index = s.index)) &&
    (mismatch s.header (xs.map Fact.goal)).isNone

theorem Input.agrees_iff (s : Input L n) (xs : List (Fact m L n)) :
    s.agrees xs ↔ (∀ x ∈ xs, x.goal.index = s.index) ∧ ∀ x ∈ xs, key x = s.header := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none,aligned_iff,List.forall_mem_map,key]

def proposal (s : Input L n) (d : Direct L K) (ys : List (Fact m K n)) :
    Option (List (Table n)) :=
  if ys.isEmpty then
    (DependentJudgments.Headers.empty d.templates s.index s.sorts).map (fun h => [(h,[])])
  else some (declarations ys)

def publish (a : Catalog) (ps : List (Record a.mode)) (s : Input L n)
    (d : Direct L K) (fuel : Nat) (Γ : Context n)
    (src : Receipts L.declarations) (dst : Receipts K.declarations)
    (logs : List (DependentJudgments.Record L)) (available : List (Table n)) :
    Option (Publication a.mode L K n) := do
  guard (ps.all (fun p => (a.issue p).isSome))
  guard (DependentJudgments.replay K.entry K.declarations dst)
  guard (d.check fuel)
  let xs ← build a ps L Γ src logs
  guard (s.agrees xs)
  let ys ← xs.mapM (move d fuel Γ src dst)
  let tables ← proposal s d ys
  let stored ← load (available ++ tables)
  return ⟨xs,ys,tables,stored⟩

variable {a : Catalog} {ps : List (Record a.mode)} {s : Input L n} {d : Direct L K}
    {fuel : Nat} {Γ : Context n} {src : Receipts L.declarations}
    {dst : Receipts K.declarations} {logs : List (DependentJudgments.Record L)}
    {available : List (Table n)} {x : Publication a.mode L K n}

theorem publish_iff :
    publish a ps s d fuel Γ src dst logs available = some x ↔
      a.Active ps ∧ DependentJudgments.replay K.entry K.declarations dst ∧ d.check fuel ∧
      build a ps L Γ src logs = some x.before ∧ s.agrees x.before ∧
      x.before.mapM (move d fuel Γ src dst) = some x.after ∧
      proposal s d x.after = some x.proposed ∧ load (available ++ x.proposed) = some x.installed := by
  obtain ⟨before,after,tables,stored⟩ := x
  simp only [publish,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Publication.mk.injEq]
  constructor
  · rintro ⟨_,active,_,target,_,map,_,source,_,same,_,run,_,read,_,loaded,rfl,rfl,rfl,rfl⟩
    exact ⟨List.all_eq_true.mp (AuthoredStages.Derived.Ordered.passed active),
      AuthoredStages.Derived.Ordered.passed target,AuthoredStages.Derived.Ordered.passed map,
      source,AuthoredStages.Derived.Ordered.passed same,run,read,loaded⟩
  · rintro ⟨active,target,map,source,same,run,read,loaded⟩
    exact ⟨(),by simp [guard,List.all_eq_true.mpr active],(),by simp [guard,target],
      (),by simp [guard,map],_,source,(),by simp [guard,same],_,run,_,read,_,loaded,rfl,rfl,rfl,rfl⟩

theorem publication (ok : publish a ps s d fuel Γ src dst logs available = some x) :
    project a ps d fuel Γ src dst logs = some x.after ∧
    DependentJudgments.Realizes (L := L) (K := K) d.templates ∧
    x.after.map Fact.origin = a.rows ps ∧ RowPartitions.Consistent (available ++ x.proposed) := by
  obtain ⟨_,_,comparison,built,_,run,_,loaded⟩ := publish_iff.mp ok
  have sent : project a ps d fuel Γ src dst logs = some x.after :=
    Option.bind_eq_some_iff.mpr ⟨_,built,run⟩
  have formed := (DependentJudgments.verified L).mp ⟨_,(build_iff.mp built).1⟩
  exact ⟨sent,d.checked formed comparison,order sent,
    (RowPartitions.load_exact _).mp (Option.isSome_of_eq_some loaded)⟩

theorem offered (ok : publish a ps s d fuel Γ src dst logs available = some x)
    {k : Key n} {vs : List (List (Term n))} (submitted : (k,vs) ∈ x.proposed) :
    RowPartitions.find x.installed k = some vs :=
  (RowPartitions.loaded (publish_iff.mp ok).2.2.2.2.2.2.2 k vs).mpr
    (List.mem_append_right _ submitted)

theorem at_rank (ok : publish a ps s d fuel Γ src dst logs available = some x)
    {k : Key n} (ours : k ∈ x.proposed.map Prod.fst) {vs : List (List (Term n))}
    (read : RowPartitions.find x.installed k = some vs) {j : Nat} {t : List (Term n)}
    (hit : vs[j]? = some t) :
    ∃ (old : Fact a.mode L n) (new : Fact a.mode K n) (i : Nat),
      x.after[i]? = some new ∧ key new = k ∧ tuple new = t ∧
      (select key k (x.after.take i)).length = j ∧
      new.origin = old.origin ∧ ps[old.origin.2]? = some old.origin.1.2 ∧
      a.issue old.origin.1.2 = some old.origin.1.1 ∧ logs[i]? = some old.proof ∧
      Reads Γ old ∧ new.goal = d.templates.call old.goal ∧
      d.transfer fuel (request (L := L) Γ old.goal) src dst old.proof = some new.proof ∧
      DependentJudgments.accept K (request (L := K) (Γ.mapConst d.templates.names) new.goal) dst new.proof ∧
      DependentJudgments.Realizes (L := L) (K := K) d.templates := by
  obtain ⟨⟨name,rows⟩,inside,rfl⟩ := List.mem_map.mp ours
  obtain rfl := Option.some.inj (read.symm.trans (offered ok inside))
  have proposed := (publish_iff.mp ok).2.2.2.2.2.2.1
  unfold proposal at proposed
  split at proposed
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp proposed
    rw [← eq,List.mem_singleton] at inside
    obtain ⟨_,rfl⟩ := Prod.mk.inj inside
    simp at hit
  · rw [← Option.some.inj proposed] at inside
    exact projected (publication ok).1 inside hit

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows
