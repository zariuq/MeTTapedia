module

public import Mettapedia.Languages.Lean.Spec.Versions.PublicationTest

/-!
# Installing a checked file above a growing library

New names are the only possible obstruction when the policy stays
fixed and the earlier library only grows. The statement covers files
in source order, including internal dependencies and simultaneous
blocks. Each header is looked up against precisely the prefix at
which the file originally introduced it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Theory
open _root_.Lean (Name)

variable {p : AxiomPolicy} {t u : Theory} {b : Publication} {bs : List Publication}

private theorem lookup_insert_both {E F : Env} (more : E.LE F) (cs : List ConstInfo) :
    (cs.foldl Env.extend E).LE (cs.foldl Env.extend F) := by
  induction cs generalizing E F with
  | nil => exact more
  | cons c cs rest =>
    apply rest
    refine ⟨?_, more.quotInit⟩
    intro n ci read
    rw [Env.lookup_extend] at read ⊢
    by_cases same : n = c.name
    · rw [ite_eq_left same] at read ⊢
      exact read
    · rw [ite_eq_right same] at read ⊢
      exact more.lookup read

theorem Grows.same_records (more : Grows t u) (cs : List ConstInfo) :
    Grows (t.append cs) (u.append cs) :=
  ⟨more.revision, more.projection, lookup_insert_both more.names cs, more.features, more.equations⟩

namespace Publication

def writes (bs : List Publication) : List Name :=
  bs.flatMap fun b => b.records.map ConstInfo.name

theorem Checked.clear (yes : Checked p t b) {n : Name} (m : n ∈ b.records.map ConstInfo.name) :
    t.env.lookup n = none ∧ isQuotFamily n = false := by
  obtain ⟨c, mem, rfl⟩ := List.mem_map.mp m
  refine ⟨yes.available.fresh c mem, ?_⟩
  cases b with
  | one => obtain rfl := List.mem_singleton.mp mem; exact yes.2.1
  | block => exact Mutual.reserved yes _ mem

theorem Checked.transport (yes : Checked p t b) (ok : Valid t) (more : Grows t u)
    (fresh : ∀ n ∈ b.records.map ConstInfo.name, u.env.lookup n = none) :
    Checked p u b := by
  obtain ⟨facts, seen, again⟩ := yes.support ok
  apply (again u (Independent.profile more) (Evidence.preserved more seen) p).mpr
  cases b with
  | one c =>
    exact ⟨fresh c.name List.mem_cons_self,
      Independent.allowed_grows more (Independent.allowed_of_single yes.2.2 yes.2.1)⟩
  | block =>
    exact ⟨Mutual.allowUnsafe yes, Mutual.allowPartial yes,
      fun c m => fresh _ (List.mem_map_of_mem m)⟩

private theorem outside (yes : Checked p t b) {n : Name}
    (free : (t.append b.records).env.lookup n = none) :
    n ∉ b.records.map ConstInfo.name ∧ t.env.lookup n = none := by
  change (b.records.foldl Env.extend t.env).lookup n = none at free
  have away : n ∉ b.records.map ConstInfo.name := by
    intro hit
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hit
    rw [Env.lookup_foldl_extend_of_mem yes.distinct mem] at free
    contradiction
  exact ⟨away, (Env.lookup_foldl_extend_of_not_mem away).symm.trans free⟩

theorem Across.clear (done : Across (Checked p) t bs) :
    ∀ n ∈ writes bs, t.env.lookup n = none ∧ isQuotFamily n = false := by
  induction done with
  | empty => intro _ h; cases h
  | next yes _ ih =>
    intro n m
    rw [writes, List.flatMap_cons, List.mem_append] at m
    rcases m with here | later
    · exact yes.clear here
    · exact ⟨(outside yes (ih _ later).1).2, (ih _ later).2⟩

theorem Across.unique (done : Across (Checked p) t bs) : (writes bs).Nodup := by
  induction done with
  | empty => exact .nil
  | next yes later ih =>
    rw [writes, List.flatMap_cons, List.nodup_append]
    refine ⟨yes.distinct, ih, ?_⟩
    rintro n mem _ tail rfl
    exact (outside yes (later.clear _ tail).1).1 mem

theorem Across.extend (done : Across (Checked p) t bs) (ok : Valid t) (more : Grows t u)
    (free : ∀ n ∈ writes bs, u.env.lookup n = none) : Across (Checked p) u bs := by
  induction done generalizing u with
  | empty => exact .empty _
  | @next t b rest yes later ih =>
    rw [writes, List.flatMap_cons, List.forall_mem_append] at free
    refine .next (yes.transport ok more free.1)
      (ih (yes.step.preserves ok).2 (more.same_records b.records) ?_)
    intro n mem
    have away := (outside yes (later.clear n mem).1).1
    exact (Env.lookup_foldl_extend_of_not_mem away).trans (free.2 n mem)

theorem Across.extend_iff (done : Across (Checked p) t bs) (ok : Valid t) (more : Grows t u) :
    Across (Checked p) u bs ↔ ∀ n ∈ writes bs, u.env.lookup n = none :=
  ⟨fun installed n mem => (installed.clear n mem).1, done.extend ok more⟩

end Publication

end Mettapedia.Languages.Lean.Spec.Revision
