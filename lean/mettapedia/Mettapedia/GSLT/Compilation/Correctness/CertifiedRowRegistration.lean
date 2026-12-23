module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedRowTables

/-!
# Registering declarations and looking up local rows

Conflict checking ranges over the full declaration list.
Once that check succeeds, permuting whole tables cannot change
any individual query or its local row positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RowPartitions

variable {A K V : Type} [DecidableEq K] [DecidableEq V]

theorem fresh (ds : List (K × V)) (d : K × V) (new : d.1 ∉ ds.map Prod.fst) :
    declare ds d = some (ds ++ [d]) := by
  have unseen : ¬ ds.any (fun e => decide (e.1 = d.1 ∧ e.2 ≠ d.2)) := by
    intro hit
    obtain ⟨e,mem,eq⟩ := List.any_eq_true.mp hit
    exact new (List.mem_map.mpr ⟨e,mem,(of_decide_eq_true eq).1⟩)
  have miss : d ∉ ds := fun h => new (List.mem_map_of_mem h)
  rw [declare,ite_eq_right unseen,ite_eq_right miss]

theorem distinct {ds : List (K × V)} (ok : (ds.map Prod.fst).Nodup) : load ds = some ds := by
  suffices ∀ before, ((before ++ ds).map Prod.fst).Nodup →
      ds.foldlM declare before = some (before ++ ds) by
    exact this [] ok
  clear ok
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro before h
    have unseen : d.1 ∉ before.map Prod.fst := by
      rw [List.map_append,List.map_cons,List.nodup_append] at h
      exact fun yes => h.2.2 d.1 yes d.1 List.mem_cons_self rfl
    rw [List.foldlM_cons,fresh before d unseen,Option.bind_eq_bind,Option.bind_some]
    simpa only [List.append_assoc,List.singleton_append] using
      ih (before ++ [d]) (by simpa only [List.append_assoc,List.singleton_append] using h)

theorem load_tables (key : A → K) (value : A → V) (xs : List A) :
    load (tables key value xs) = some (tables key value xs) :=
  distinct (nodup ..)

def find (ds : List (K × V)) (k : K) :=
  (ds.find? fun d => decide (d.1 = k)).map Prod.snd

omit [DecidableEq V] in
theorem find_iff {ds : List (K × V)} (ok : Consistent ds) (k : K) (v : V) :
    find ds k = some v ↔ (k,v) ∈ ds := by
  induction ds with
  | nil => simp [find]
  | cons d ds ih =>
    have rest : Consistent ds := fun x hx y hy => ok x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy)
    obtain ⟨l,w⟩ := d
    by_cases same : l = k
    · subst l
      have unique (h : (k,v) ∈ ds) : w = v :=
        ok _ List.mem_cons_self (k,v) (List.mem_cons_of_mem _ h) rfl
      simp [find]
      exact ⟨fun h => Or.inl h.symm,fun h => h.elim Eq.symm unique⟩
    · simp only [find,List.find?_cons,decide_eq_false same]
      rw [List.mem_cons,Prod.mk.injEq]
      exact (ih rest).trans (or_iff_right (fun h => same h.1.symm)).symm

theorem loaded {ds out : List (K × V)} (ok : load ds = some out) (k : K) (v : V) :
    find out k = some v ↔ (k,v) ∈ ds := by
  have all := (load_exact ds).mp (Option.isSome_of_eq_some ok)
  have valid : Consistent out :=
    fun x hx y hy => all _ ((contents ok _).mp hx) _ ((contents ok _).mp hy)
  exact (find_iff valid k v).trans (contents ok _)

theorem same_queries {ds es out next : List (K × V)}
    (left : load ds = some out) (right : load es = some next)
    (same : ∀ t, t ∈ ds ↔ t ∈ es) : find out = find next := by
  funext k
  apply Option.ext
  intro v
  exact (loaded left k v).trans ((same _).trans (loaded right k v).symm)

theorem reorder {ds es out : List (K × V)}
    (ok : load ds = some out) (permute : ds.Perm es) :
    ∃ next, load es = some next ∧ find out = find next := by
  have all := (load_exact ds).mp (Option.isSome_of_eq_some ok)
  have fresh := (load_exact es).mpr (fun x hx y hy => all _
    (permute.mem_iff.mpr hx) _ (permute.mem_iff.mpr hy))
  obtain ⟨next,h⟩ := Option.isSome_iff_exists.mp fresh
  exact ⟨next,h,same_queries ok h (fun _ => permute.mem_iff)⟩

end Mettapedia.GSLT.Compilation.Correctness.RowPartitions
