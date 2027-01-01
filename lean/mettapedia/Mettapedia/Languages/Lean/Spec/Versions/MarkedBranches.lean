module

public import Mettapedia.Languages.Lean.Spec.SourceGrowth
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedVisibility

/-!
# The rule retained by a source declaration and rollback of its branch

The same stored constant can have two different checking obligations.
The source constructor chooses the rule. A branch can be cut at any
declaration boundary and old lookups reconstructed without inspecting
a definition body. A simultaneous block is one such boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Marked

open Source Check Publication
open _root_.Lean (Name DefinitionSafety)

variable {t : Theory} {p : AxiomPolicy} {d : Decl} {xs ys : List Decl}
    {U : Nat} {s : DefinitionSafety} {n : Name} {A v : Expr} {ci : ConstInfo}

theorem cons_iff :
    Admissible p t (d :: xs) ↔
      Issued p t (grouped d) d.infos ∧ Admissible p (t.append d.infos) xs := by
  constructor
  · rintro ⟨_,rel,done⟩
    cases rel with
    | @cons b _ bs _ h rest =>
      obtain ⟨now,later⟩ := (across_iff ..).mp done
      exact ⟨⟨b,h.1,h.2,now⟩,bs,rest,h.2 ▸ later⟩
  · rintro ⟨⟨b,route,records,now⟩,bs,agree,later⟩
    exact ⟨b::bs,.cons ⟨route,records⟩ agree,.next now (by rw [records]; exact later)⟩

theorem single_iff :
    Admissible p t [d] ↔ Issued p t (grouped d) d.infos :=
  cons_iff.trans (and_iff_left ⟨[],.nil,.empty _⟩)

theorem ordinary_iff (mode : grouped d = false) (facts : d.infos = [ci]) :
    Admissible p t [d] ↔
      t.env.lookup ci.name = none ∧ isQuotFamily ci.name = false ∧ Single p t ci := by
  rw [single_iff,mode,facts]
  constructor
  · rintro ⟨b,route,records,checked⟩
    cases b with
    | block => cases route
    | one c =>
      obtain rfl : c = ci := (List.cons.inj records).1
      exact checked
  · exact fun h => ⟨.one ci,rfl,rfl,h⟩

theorem individual (mode : s ≠ .unsafe) :
    Admissible p t [.defnDecl n U A v s] ↔
      t.env.lookup n = none ∧ isQuotFamily n = false ∧ Single p t (.defnInfo n U A v s) :=
  ordinary_iff (d := .defnDecl n U A v s) (by simp [grouped,mode]) rfl

theorem simultaneous :
    Admissible p t [.mutualDecl U s [(n,A,v)]] ↔
      ∃ level, Mutual p t U s [⟨n,A,v,level⟩] := by
  rw [single_iff]
  constructor
  · rintro ⟨b,route,records,checked⟩
    cases b with
    | one => cases route
    | block arity mark ds =>
      cases ds with
      | nil => cases records
      | cons head more =>
        rcases head with ⟨key,ty,value,level⟩
        simp only [Publication.records,mutualInfos,Decl.infos,mutualRecords,List.map_cons,
          List.map_nil,List.cons.injEq,ConstInfo.defnInfo.injEq,List.map_eq_nil_iff] at records
        obtain ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩ := records
        exact ⟨level,checked⟩
  · rintro ⟨level,checked⟩
    exact ⟨.block U s [⟨n,A,v,level⟩],rfl,rfl,checked⟩

theorem unsafe_singleton :
    Admissible p t [.defnDecl n U A v .unsafe] ↔
      Admissible p t [.mutualDecl U .unsafe [(n,A,v)]] := by
  rw [single_iff,single_iff]
  rfl

/-- The suffix sees exactly the surviving prefix. Admission of a
replacement suffix has no premise about a discarded sibling. -/
theorem split :
    Admissible p t (xs ++ ys) ↔
      Admissible p t xs ∧ Admissible p (installValues t xs) ys := by
  induction xs generalizing t with
  | nil => exact (and_iff_right ⟨[],.nil,.empty _⟩).symm
  | cons d xs ih =>
    rw [List.cons_append,cons_iff,ih,cons_iff,and_assoc]
    simp only [installValues,List.foldl_cons,Core.insert_eq]

theorem installed (t : Theory) (xs : List Decl) :
    installValues t xs = t.append (xs.flatMap Decl.infos) := by
  induction xs generalizing t with
  | nil => rfl
  | cons d xs ih =>
    change installValues (Core.insert t d.infos) xs = _
    rw [ih,Core.insert_eq,List.flatMap_cons]
    simp only [Theory.append,List.foldl_append]

/-- Every discarded destination is absent in the old environment.
All other constants, including their safety tags, are recovered exactly. -/
theorem rollback (done : Admissible p t xs) (n : Name) :
    t.env.lookup n =
      if n ∈ destinations xs then none else (installValues t xs).env.lookup n := by
  split
  · rename_i hit
    exact (done.clear hit).1
  · rename_i away
    rw [installed]
    have outside : n ∉ (xs.flatMap Decl.infos).map ConstInfo.name := by
      simpa only [List.map_flatMap,destinations] using away
    exact (Env.lookup_foldl_extend_of_not_mem outside).symm

theorem visible_rollback (done : Admissible p t xs) (n : Name) :
    t.visible.lookup n =
      if n ∈ destinations xs then none else (installValues t xs).visible.lookup n := by
  have same := rollback done n
  rw [installed] at same ⊢
  cases version : t.revision <;>
    simp only [Theory.visible,Theory.append,version,Revision.visible,Env.hideProofs] at same ⊢
  · exact same
  · rw [same]
    split <;> rfl

/-- A direct reference from a singleton simultaneous body must be
provided by the branch selected for that submission or by the member
itself. Losing the prior permission rules out every inferred sort. -/
theorem inaccessible {other : Name} (diff : other ≠ n)
    (used : other ∈ Source.Permission.names v)
    (blocked : Source.Permission.rank s < Source.Permission.lookup t.visible other) :
    ¬ Admissible p t [.mutualDecl U s [(n,A,v)]] := by
  rw [simultaneous]
  rintro ⟨level,ok⟩
  exact branch_loss (d := ⟨n,A,v,level⟩) List.mem_cons_self used (by simpa using diff) blocked ok

end Mettapedia.Languages.Lean.Spec.Revision.Marked
