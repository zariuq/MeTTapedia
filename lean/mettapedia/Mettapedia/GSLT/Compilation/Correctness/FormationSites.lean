module

public import Mettapedia.GSLT.Compilation.Correctness.TypedFirings

/-!
# Changing the index of a family of checked formations

A site chooses an occurrence and a typing of that occurrence. The
machine can work directly with the subtype of admissible choices.
The projection preserves the whole firing, including the witness and
the order of the visits to nested premises and collection members.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax Engine
open TypedOccurrences (Sites)

namespace TypedOccurrences.Sites

variable {l : LanguageDef.Source} (S T : Sites l)

def restrict (allowed : S.Site → Prop) : Sites l where
  Site := {i : S.Site // allowed i}
  index i := S.index i.val
  formation i := S.formation i.val
  rule i := S.rule i.val

def agrees (i : S.Site) (j : T.Site) : Prop :=
  S.index i = T.index j ∧ S.formation i = T.formation j ∧ S.rule i = T.rule j

end TypedOccurrences.Sites

namespace TypedFirings

private theorem pieces {α β : Type} {R : α → β → Prop} {as bs : List α} {ys : List β}
    (h : List.Forall₂ R (as ++ bs) ys) :
    ∃ us vs, ys = us ++ vs ∧ List.Forall₂ R as us ∧ List.Forall₂ R bs vs := by
  refine ⟨_,_,(List.take_append_drop as.length ys).symm,?_,?_⟩
  · simpa only [List.take_left] using List.forall₂_take as.length h
  · simpa only [List.drop_left] using List.forall₂_drop as.length h

variable {l : LanguageDef.Source} {S T : Sites l} {env : RelationEnv} {typed : Typing}

/-- Moving to new sites requires no global bijection. Each of the
actual visits must retain the declaration, its formation and its resolved body. -/
theorem Fires.reindex {Γ a b s w t xs}
    (fired : Fires (compile env S) typed Γ a b s w t xs) :
    ∀ {ys}, List.Forall₂ (S.agrees T) xs ys → Fires (compile env T) typed Γ a b s w t ys := by
  refine Fires.rec (P := compile env S) (typed := typed)
    (motive_1 := fun Γ a b s w t xs _ =>
      ∀ {ys}, List.Forall₂ (S.agrees T) xs ys → Fires (compile env T) typed Γ a b s w t ys)
    (motive_2 := fun Γ Ω bs p d w after visits _ =>
      ∀ {ys}, List.Forall₂ (S.agrees T) visits ys →
        Performs (compile env T) typed Γ Ω bs p d w after ys)
    (motive_3 := fun Γ Ω Λ before x a p d elems ws visits _ =>
      ∀ {ys}, List.Forall₂ (S.agrees T) visits ys →
        Traverse (compile env T) typed Γ Ω Λ before x a p d elems ws ys)
    (motive_4 := fun Γ locals bs ps ds ws after visits _ =>
      ∀ {ys}, List.Forall₂ (S.agrees T) visits ys →
        Sequence (compile env T) typed Γ locals bs ps ds ws after ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fired
  · intro i Γ s t initial final proofs visits src m init _ endStep dst ih ys slots
    cases slots with
    | cons h tail =>
      rename_i j rest
      have sub := ih tail
      have code : (compile env S).code i = (compile env T).code j :=
        congrArg (ScopedPremiseCorrespondence.RequestInputs.encode .schematic) h.2.2
      have index : (compile env S).index i = (compile env T).index j := h.1
      have form : (compile env S).formation i = (compile env T).formation j := h.2.1
      rw [code] at m endStep sub
      rw [form] at src init sub dst
      rw [form,index]
      exact Fires.rule (P := compile env T) (typed := typed) j src m init sub endStep dst
  · intros
    rename_i h ys slots
    cases slots
    exact .fresh h
  · intros
    rename_i found ok ys slots
    cases slots
    exact .relation found ok
  · intros
    rename_i h sent _ received merged ih ys slots
    exact .call h sent (ih slots) received merged
  · intros
    rename_i lookup ok _ ih ys slots
    exact .each lookup ok (ih slots)
  · intros
    rename_i slots
    cases slots
    exact .nil
  · intros
    rename_i ok _ _ first rest ys slots
    obtain ⟨_,_,rfl,u,v⟩ := pieces slots
    exact .cons ok (first u) (rest v)
  · intros
    rename_i filled ys slots
    cases slots
    exact .nil filled
  · intros
    rename_i mid _ first rest ys slots
    obtain ⟨_,_,rfl,u,v⟩ := pieces slots
    exact .cons (first u) mid (rest v)

variable (allowed : S.Site → Prop)

/-- A list of admissible choices can be checked in either index.
In particular the machine has exactly the same rules in both runs. -/
theorem restrict_iff {Γ a b s w t} (xs : List {i : S.Site // allowed i}) :
    Fires (compile env (S.restrict allowed)) typed Γ a b s w t xs ↔
      Fires (compile env S) typed Γ a b s w t (xs.map Subtype.val) := by
  have pair : List.Forall₂ ((S.restrict allowed).agrees S) xs (xs.map Subtype.val) := by
    induction xs with
    | nil => exact .nil
    | cons x _ ih => exact .cons ⟨rfl,rfl,rfl⟩ ih
  refine ⟨fun h => h.reindex pair,fun h => h.reindex ?_⟩
  apply List.Forall₂.flip
  exact pair.imp fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem restrict_exact {Γ a b s w t} (xs : List S.Site) :
    (∃ ys : List {i : S.Site // allowed i}, ys.map Subtype.val = xs ∧
      Fires (compile env (S.restrict allowed)) typed Γ a b s w t ys) ↔
      (∀ i ∈ xs, allowed i) ∧ Fires (compile env S) typed Γ a b s w t xs := by
  constructor
  · rintro ⟨ys,rfl,fired⟩
    refine ⟨?_,(restrict_iff allowed ys).mp fired⟩
    intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact j.property
  · rintro ⟨valid,run⟩
    refine ⟨xs.attachWith allowed valid,by simp,?_⟩
    rw [restrict_iff]
    simpa using run

/-- Repeated uses keep their positions. The off-table case is never
consulted by a checked witness and leaves its number unchanged. -/
def origin (S : Sites l) (xs : List S.Site) (n : Nat) : Nat :=
  match xs[n]? with
  | none => n
  | some i => (S.index i).val

open ReferenceStep (Witness checkStep checkStep_eq_some_iff)

open AuthoredStages.RuleObservations (positions)

/-- Every table containing the visited formations can present the same
proof. Reading the table in proof order returns the exact visits, even
if two entries share a source ordinal or a complete instruction. -/
theorem Fires.in_table {Γ a b s w t xs}
    (fired : Fires (compile env S) typed Γ a b s w t xs)
    (table : List S.Site) (covers : ∀ i ∈ xs, i ∈ table) :
    ∃ v, checkStep env {l with rewrites := table.map S.rule} s v = some t ∧
      v.mapRules (origin S table) = w ∧ (positions v).mapM (fun i => table[i]?) = some xs := by
  obtain ⟨ys,mapped,run⟩ := (restrict_exact (S := S) (fun i => i ∈ table) xs).mpr ⟨covers,fired⟩
  obtain ⟨trace,where_⟩ := exact_trace.mp run
  have represents : (S.restrict (· ∈ table)).represented (table.map S.rule) (origin S table)
      (fun i => table[i]?) Subtype.val := by
    intro i
    obtain ⟨n,h⟩ := List.mem_iff_getElem?.mp i.property
    refine ⟨n,?_,?_,h⟩
    · rw [List.getElem?_map,h]; rfl
    · rw [origin,h]; rfl
  obtain ⟨v,valid,same,kept⟩ := trace.projects represents
  erw [where_,mapped] at kept
  exact ⟨v,(checkStep_eq_some_iff ..).mpr valid,same,kept⟩

/-- A finite firing can be replayed by the ordinary schematic checker
using only the instructions visited. This holds even for an infinite
family of formations or two different readings at the same ordinal. -/
theorem Fires.replays {Γ a b s w t xs}
    (fired : Fires (compile env S) typed Γ a b s w t xs) :
    ∃ v, checkStep env {l with rewrites := xs.map S.rule} s v = some t ∧
      v.mapRules (origin S xs) = w ∧ (positions v).mapM (fun i => xs[i]?) = some xs :=
  fired.in_table xs (fun _ h => h)

#print axioms Fires.in_table
#print axioms Fires.replays
#print axioms Fires.reindex
#print axioms restrict_exact

end TypedFirings

end Mettapedia.GSLT.Compilation.Correctness
