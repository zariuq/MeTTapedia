module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Revisions
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Validating a reader of postings

A reader can follow a helper's body, probe another key or stop on a
negative lookup. Record exactly the postings read, with one counter
per distinct location. The reader need not compare compiled bodies.
An empty posting contributes to this footprint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Reads

open Mettapedia.Machines.ReadOnlyQuery (Program run run_eq_of_agrees)
open Mettapedia.Machines.VersionedValidation (classes mem_classes)

variable {K R P A : Type*}

abbrev Query (K P A : Type*) := Program (Option K) (Book P) A

/-- Two probes recover the ordered candidate list. -/
def lookup (k : K) : Query K P (Book P) :=
  .read none fun general => .read (some k) fun specific =>
    .pure (List.merge general specific newest).reverse

theorem lookup_result (db : Index K P) (k : K) :
    (run db (lookup k)).answer = candidates db k ∧
    (run db (lookup k)).reads = [(none,db none),(some k,db (some k))] :=
  ⟨rfl,rfl⟩

variable [DecidableEq K] (key : R → Option K) (build : R → P)

/-- Store the previous version of every observed location exactly once. -/
def record (q : Query K P A) (db : Index K P) (clock : Clock K) :=
  (classes id (run db q).reads).map fun place => (place,clock place)

def check (saved : List (Option K × Nat)) (clock : Clock K) : Bool :=
  saved.all fun pair => decide (clock pair.1 = pair.2)

theorem at_reads (q : Query K P A) (db : Index K P) (initial now : Clock K) :
    check (record q db initial) now = true ↔
      ∀ pair ∈ (run db q).reads, now pair.1 = initial pair.1 := by
  simp only [check,record,List.all_eq_true,List.mem_map,decide_eq_true_eq]
  constructor
  · intro test pair member
    exact test (pair.1,initial pair.1) ⟨_,mem_classes.mpr ⟨_,member,rfl⟩,rfl⟩
  · rintro pass _ ⟨p,hp,rfl⟩
    obtain ⟨pair,inReads,eq⟩ := mem_classes.mp hp
    subst p
    exact pass pair inReads

theorem two (k : K) (db : Index K P) (clock : Clock K) :
    record (lookup k) db clock = [(none,clock none),(some k,clock (some k))] := by
  simp [record,classes,(lookup_result db k).2]

theorem test_iff (q : Query K P A) (db : Index K P) (initial : Clock K)
    (edits : List (Edit R)) :
    check (record q db initial) (revisions key initial edits) = true ↔
      ∀ pair ∈ (run db q).reads, ∀ e ∈ edits, key e.item.2 ≠ pair.1 := by
  simp only [at_reads,clean]

theorem valid (q : Query K P A) (db : Index K P) (initial : Clock K)
    {edits : List (Edit R)}
    (ok : check (record q db initial) (revisions key initial edits)) :
    run ((update key edits db).run (fun e => build e.2)) q = run db q := by
  apply run_eq_of_agrees
  intro pair seen
  have observed := Mettapedia.Machines.ReadOnlyQuery.run_agrees db q pair seen
  exact (untouched key edits db _ pair.1 ((test_iff ..).mp ok pair seen)).trans observed

theorem replay (q : Query K P A) (initial : Clock K) {rows : Book R} {edits : List (Edit R)}
    (ord : Ordered rows) (history : History rows edits)
    (ok : check (record q (index key build rows) initial) (revisions key initial edits)) :
    run (index key build (applyAll rows edits)) q = run (index key build rows) q := by
  rw [← updated key build ord history]
  exact valid key build q _ _ ok

/-- A new equation at a fresh argument leaves the certificate valid,
provided no captured helper or negative lookup touched its bucket. -/
theorem apart (q : Query K P A) (db : Index K P) (initial : Clock K)
    {e : Row R} {k : K} (rigid : key e.2 = some k)
    (outside : ∀ pair ∈ (run db q).reads, pair.1 ≠ some k) :
    check (record q db initial) (revisions key initial [.put e]) := by
  rw [test_iff]
  intro pair seen change which
  obtain rfl := List.mem_singleton.mp which
  exact rigid.trans_ne (Ne.symm (outside pair seen))

end Reads

end Mettapedia.GSLT.Compilation.BottomUp.Growing
