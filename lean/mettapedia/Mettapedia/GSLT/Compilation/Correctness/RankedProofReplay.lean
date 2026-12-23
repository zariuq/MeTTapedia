module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRanks
public import Mettapedia.Machines.Cursor.RankedTransport

/-!
# Replaying ordered catalogs of checked inference proofs

The menu is produced by the actual inference and primitive checks.
An entry carries both the complete checked key and its original
submission position. A lookup can therefore recover the position in
the current catalog without repeating a search for a different proof.

At a change of key, the old ranks commute with the image exactly
when the image reflects the keys used in this submission. Reissuing
after a merge counts every request, even if several have one image.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Paths (Mode)
open Mettapedia.Machines.Cursor.RankedReplies
open Mettapedia.Machines.Cursor

variable {m : Mode}

/-- The full proof, independently of its position in a submitted list. -/
def proofKey (x : Row m) := x.1

theorem fiber_positions (a : Catalog) (ps : List (Record a.mode)) (k : Key a.mode) :
    (fiber proofKey (a.rows ps) k).map Prod.snd = a.positions ps k := by
  unfold Catalog.positions fiber proofKey
  generalize a.rows ps = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y.1 = k <;> simp [h,ih]

theorem lookup (a : Catalog) (ps : List (Record a.mode)) (t : Ticket a.mode) :
    (RankedReplies.fetch proofKey (a.rows ps) t).map Prod.snd = a.fetch ps t := by
  rw [RankedReplies.fetch, Catalog.fetch, ← fiber_positions,List.getElem?_map]

theorem issued (a : Catalog) (ps : List (Record a.mode)) :
    (RankedReplies.issue proofKey (a.rows ps)).map (a.fetch ps) = (a.rows ps).map (fun r => some r.2) := by
  have eq := congrArg (List.map (Option.map Prod.snd)) (unchanged proofKey (a.rows ps))
  simpa only [List.map_map,Function.comp_def,lookup,Option.map_some] using eq

theorem at_ticket (a : Catalog) (ps : List (Record a.mode)) (t : Ticket a.mode) (r : Row a.mode) :
    RankedReplies.fetch proofKey (a.rows ps) t = some r ↔
      a.fetch ps t = some r.2 ∧ r.1 = t.1 := by
  rw [← lookup]
  constructor
  · intro eq
    exact ⟨by rw [eq];rfl,(fetch_sound eq).2⟩
  · rintro ⟨h,eq⟩
    obtain ⟨s,w,e⟩ := Option.map_eq_some_iff.mp h
    have same := Prod.ext (show s.1 = r.1 from (fetch_sound w).2.trans eq.symm) e
    exact same ▸ w

variable {A B C : Catalog} {f : Image A.mode B.mode}
  {ps : List (Record A.mode)} {qs : List (Record B.mode)}

/-- An increasing positional embedding need not preserve a rank
after another proof has been identified with the selected one. -/
theorem Carries.all_ranks (ok : Carries A B f ps) :
    RankedReplies.issue proofKey (B.rows (ps.map f.send)) =
      (RankedReplies.issue proofKey (A.rows ps)).map f.ticket ↔
      ∀ x ∈ A.rows ps, A.Reflects ps x.1 f.key := by
  rw [ok.rows,issue_map]
  change RankedReplies.issue (f.key ∘ proofKey) (A.rows ps) = _ ↔ _
  erw [issue_change_iff f.key proofKey (A.rows ps)]
  constructor
  · intro h x hx y hy
    exact h y hy x hx
  · intro h x hx y hy
    exact h y hy x hx

theorem Carries.fetch_record (ok : Carries A B f ps) (t : Ticket A.mode)
    (reflect : A.Reflects ps t.1 f.key) :
    RankedReplies.fetch proofKey (B.rows (ps.map f.send)) (f.ticket t) =
      (RankedReplies.fetch proofKey (A.rows ps) t).map f.row := by
  rw [ok.rows,fetch_map]
  exact congrArg (Option.map f.row) (reflect_fetch f.key proofKey (A.rows ps) t reflect)

/-- The target entries are checked independently. The proposed key map
alone supplies no proof of admissibility of a target entry. -/
def relocateRows (A B : Catalog) (f : Image A.mode B.mode)
    (ps : List (Record A.mode)) (qs : List (Record B.mode)) :=
  transfer (f.key ∘ proofKey) proofKey (A.rows ps) (B.rows qs)

theorem arrived {r : Row B.mode} (seen : r ∈ relocateRows A B f ps qs) :
    qs[r.2]? = some r.1.2 ∧ B.issue r.1.2 = some r.1.1 ∧
    ∃ p ∈ A.rows ps, f.key p.1 = r.1 := by
  obtain ⟨t,issued,answer⟩ := List.mem_filterMap.mp seen
  have sound := fetch_sound answer
  obtain ⟨here,active⟩ := (B.rows_iff r).mp sound.1
  obtain ⟨_,lt⟩ := (ticket_iff (f.key ∘ proofKey) (fun _ => 0) (A.rows ps) t).mp issued
  rw [Nat.zero_add] at lt
  obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  obtain ⟨mem,same⟩ := List.mem_filter.mp hp
  exact ⟨here,active,p,mem,(of_decide_eq_true same).trans sound.2.symm⟩

theorem Carries.exact_relocation (ok : Carries A B f ps) :
    relocateRows A B f ps (ps.map f.send) = (A.rows ps).map f.row := by
  rw [relocateRows,ok.rows]
  have same := unchanged_replay proofKey ((A.rows ps).map f.row)
  rw [replay,issue_map] at same
  exact same

theorem ordered_positions (A B : Catalog) (f : Image A.mode B.mode)
    (ps : List (Record A.mode)) (qs : List (Record B.mode)) (k : Key B.mode) :
    (fiber proofKey (relocateRows A B f ps qs) k).map Prod.snd =
      (B.positions qs k).take (counts (f.key ∘ proofKey) (A.rows ps) k) := by
  rw [relocateRows,transfer_prefix, List.map_take,fiber_positions]


theorem Carries.arrival (ok : Carries A B f ps) {r : Row B.mode}
    (seen : r ∈ relocateRows A B f ps qs) :
    ∃ (i : Nat) (p : Record A.mode), ps[i]? = some p ∧ Linked A B f p ∧
      qs[r.2]? = some (f.send p) ∧ r.1.2 = f.send p ∧ B.issue (f.send p) = some r.1.1 := by
  obtain ⟨there,valid,t,mem,hit⟩ := arrived seen
  have here := ((A.rows_iff t).mp mem).1
  have eq : r.1.2 = f.send t.1.2 := (congrArg Prod.snd hit).symm
  exact ⟨t.2,t.1.2,here,ok _ (List.mem_of_getElem? here),eq ▸ there,eq,eq ▸ valid⟩

/-- Two submitted lists may lose inactive copies. Records used in the
second lookup are the survivors of the first, in their original order. -/
def along (A B C : Catalog) (f : Image A.mode B.mode) (g : Image B.mode C.mode)
    (ps : List (Record A.mode)) (qs : List (Record B.mode)) (rs : List (Record C.mode)) :=
  transfer (g.key ∘ proofKey) proofKey (relocateRows A B f ps qs) (C.rows rs)

theorem arrived_twice {g : Image B.mode C.mode} {rs : List (Record C.mode)}
    (ab : Carries A B f ps) (bc : Carries B C g qs) {r : Row C.mode}
    (seen : r ∈ along A B C f g ps qs rs) :
    ∃ (i j : Nat) (p : Record A.mode), ps[i]? = some p ∧ qs[j]? = some (f.send p) ∧
      rs[r.2]? = some ((f.comp g).send p) ∧ Linked A C (f.comp g) p ∧
      r.1.2 = (f.comp g).send p := by
  obtain ⟨t,issued,answer⟩ := List.mem_filterMap.mp seen
  obtain ⟨here,eq⟩ := fetch_sound answer
  obtain ⟨_,lt⟩ := (ticket_iff (g.key ∘ proofKey) (fun _ => 0)
    (relocateRows A B f ps qs) t).mp issued
  rw [Nat.zero_add] at lt
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  obtain ⟨mem,same⟩ := List.mem_filter.mp hx
  obtain ⟨i,p,one,first,two,old,_⟩ := ab.arrival mem
  have new : r.1.2 = g.send x.1.2 :=
    congrArg Prod.snd (eq.trans (of_decide_eq_true same).symm)
  rw [old,← Image.send_comp] at new
  exact ⟨i,x.2,p,one,two,new ▸ ((C.rows_iff r).mp here).1,
    first.compose (bc _ (List.mem_of_getElem? two)),new⟩

/-- A direct lookup agrees with a path of lookups precisely on two tests
of the surviving requests. Neither test runs the destination proofs again. -/
theorem along_iff (A B C : Catalog) (f : Image A.mode B.mode) (g : Image B.mode C.mode)
    (ps : List (Record A.mode)) (qs : List (Record B.mode)) (rs : List (Record C.mode)) :
    let via := relocateRows A B f ps qs
    let dest := C.rows rs
    let next := g.key ∘ proofKey
    let direct := (f.comp g).key ∘ proofKey
    along A B C f g ps qs rs = relocateRows A C (f.comp g) ps rs ↔
      (∀ k, min (counts next via k) (counts proofKey dest k) =
        min (counts direct (A.rows ps) k) (counts proofKey dest k)) ∧
      SameOrder (live next proofKey via dest) (live direct proofKey (A.rows ps) dest) :=
  compare_iff _ _ _ _ _ _

theorem Carries.along_image (ok : Carries A B f ps) (g : Image B.mode C.mode)
    (rs : List (Record C.mode)) :
    along A B C f g ps (ps.map f.send) rs = relocateRows A C (f.comp g) ps rs := by
  rw [along,ok.exact_relocation,transfer,issue_map]
  have commute : (g.key ∘ proofKey) ∘ f.row = (f.comp g).key ∘ proofKey := by
    funext p
    exact (congrArg Prod.fst (Image.ticket_comp f g (p.1,0))).symm
  rw [commute]
  rfl

theorem Carries.composed (ok : Carries A B f ps) {g : Image B.mode C.mode}
    (next : Carries B C g (ps.map f.send)) :
    along A B C f g ps (ps.map f.send) (ps.map (f.comp g).send) =
      (A.rows ps).map (f.comp g).row := by
  rw [ok.along_image, (ok.factor.mpr next).exact_relocation]

theorem same_catalog (a : Catalog) (ps : List (Record a.mode)) :
    relocateRows a a .identity ps ps = a.rows ps := by
  have hit : Image.identity.key ∘ proofKey (m := a.mode) = proofKey := by
    funext p
    exact congrArg Prod.fst (Image.ticket_id (p.1,0))
  rw [relocateRows,hit]
  exact unchanged_replay proofKey _

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
