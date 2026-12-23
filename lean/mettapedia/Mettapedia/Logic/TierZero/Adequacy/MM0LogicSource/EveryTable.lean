module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Existence

/-!
# The page of an arbitrary table

`table_agreement`: every table that has a sort and satisfies the conditions of the agreement theorem (`Admitted`) has a
page for which this theorem holds. The page has one sort for each sort of the table and one operation for each term. An
operation has the regular arguments of its term, each below the bound arguments on which it may depend (`operationOf`),
as the header of the page describes it for `term al {x: nat} (p: wff x): wff;`.

The names of the sorts and terms are arbitrary, but different sorts have different names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open FamilyFormation (EqualityLaw DerivesWith)

/-! ## Names for sorts -/

/-- **Names for the sorts of a table**: different ones for different sorts, and at least one of them is declared. -/
structure Naming (H : Sorts) where
  name : Nat → String
  apart : ∀ {s s'}, name s = name s' → s = s'
  base : Nat
  declared : H (name base) = some 0

namespace Naming
variable {H : Sorts} {U V W : Type} (N : Naming H)

/-- Sorts that no page of a table uses. -/
def unused : Nat → Ty H U
  | 0 => .con (N.name N.base) [] N.declared
  | n + 1 => (unused n).multiBinder

/-- The sort with the name of `s`, if it is declared. -/
def sort (s : Nat) : Ty H U := if h : H (N.name s) = some 0 then .con (N.name s) [] h else N.unused (s + 1)

theorem subst_con (σ : U → Ty H W) {x : String} (h : H x = some 0) :
    (Ty.con x [] h).subst σ = Ty.con x [] h := Ty.ext (by simp [Ty.subst, Ty.con, SortExpr.subst])

theorem unused_subst (σ : U → Ty H W) : ∀ n, (N.unused n).subst σ = N.unused n
  | 0 => subst_con σ _
  | n + 1 => (Ty.subst_multiBinder σ _).trans (congrArg Ty.multiBinder (unused_subst σ n))

theorem unused_injective : ∀ {n m : Nat}, (N.unused n : Ty H U) = N.unused m → n = m
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg (· + 1) (unused_injective (Ty.ext (SortExpr.multiBinder.inj (congrArg Ty.expr h))))
  | 0, _ + 1, h | _ + 1, 0, h => nomatch congrArg Ty.expr h

theorem sort_cases (s : Nat) : (∃ h : H (N.name s) = some 0, (N.sort s : Ty H U) = .con (N.name s) [] h) ∨
    (N.sort s : Ty H U) = N.unused (s + 1) := by
  unfold sort
  split
  · next h => exact .inl ⟨h, rfl⟩
  · exact .inr rfl

theorem sort_shape (s : Nat) : (∃ x, (N.sort s : Ty H U).expr = .con x []) ∨ ∃ a, (N.sort s : Ty H U).expr = .multiBinder a := by
  rcases N.sort_cases (U := U) s with ⟨h, e⟩ | e <;> rw [e]
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- The sorts of the page for the sorts of the table. -/
def sortNames : SortNames H where
  sort := N.sort
  subst σ s := by
    unfold sort
    split
    · exact subst_con σ _
    · exact N.unused_subst σ _
  injective {U s s'} same := by
    rcases N.sort_cases (U := U) s with ⟨h, e⟩ | e <;> rcases N.sort_cases (U := U) s' with ⟨h', e'⟩ | e' <;>
      rw [e, e'] at same
    · exact N.apart (SortExpr.con.inj (congrArg Ty.expr same)).1
    · exact nomatch congrArg Ty.expr same
    · exact nomatch congrArg Ty.expr same
    · exact Nat.succ.inj (N.unused_injective same)
  not_arrow {U} s a b h := by
    rcases N.sort_shape (U := U) s with ⟨_, e⟩ | ⟨_, e⟩ <;> exact nomatch e.symm.trans (congrArg Ty.expr h)
  not_collection {U} s k a h := by
    rcases N.sort_shape (U := U) s with ⟨_, e⟩ | ⟨_, e⟩ <;> exact nomatch e.symm.trans (congrArg Ty.expr h)

/-! ## The operations of the page -/

/-- **The operation for a term.** Its arguments are the regular arguments of the term, each below the bound arguments
on which it may depend. -/
def operationOf (label : String) (d : TermDecl) : Scheme H Constructor :=
  ⟨[], List.nodup_nil, ⟨label, (regularPositions d.arguments).map fun u => ⟨s!"a{u}",
    (scopeOf d.arguments u).map fun y => (some s!"x{y}", N.sort (sortAt d.arguments y)), N.sort (sortAt d.arguments u)⟩,
    N.sort d.resultSort, []⟩⟩

theorem result_operationOf {c : Scheme H Constructor} {label : String} {d : TermDecl} (same : c = N.operationOf label d)
    (plain : 0 = c.names.length) : c.body.result.subst (noSorts (H := H) (U := Parameter []) plain) = N.sort d.resultSort := by
  subst same
  exact N.sortNames.subst _ _

theorem arity_operationOf {c : Scheme H Constructor} {label : String} {d : TermDecl} (same : c = N.operationOf label d)
    (plain : 0 = c.names.length) :
    (c.body.fields.map (Field.map (Ty.subst (noSorts (H := H) (U := Parameter []) plain)))).map Field.arity =
      mapArities N.sort ((regularPositions d.arguments).map (argumentArity d.arguments)) := by
  subst same
  simp only [operationOf, mapArities, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp, Field.map, Field.arity, mapArity, argumentArity, List.map_map]
  exact congrArg₂ Prod.mk (List.map_congr_left fun y _ => N.sortNames.subst _ _) (N.sortNames.subst _ _)

variable (label : Nat → String) (signature : TermSignature) (fs : List Nat)

/-- **The operations of the page**, one for each term. -/
def operations : List (Scheme H Constructor) :=
  fs.map fun f => N.operationOf (label f) ((signature f).getD ⟨[], 0, ∅⟩)

variable {label signature fs}

theorem operations_at {f : Nat} {d : TermDecl} (known : signature f = some d) (h : fs.idxOf f < (N.operations label signature fs).length) :
    (N.operations label signature fs).get ⟨fs.idxOf f, h⟩ = N.operationOf (label f) d := by
  have inside : fs.idxOf f < fs.length := by simpa [operations] using h
  simp [operations, List.getElem_idxOf inside, known]

theorem operations_plain (i : Fin (N.operations label signature fs).length) :
    0 = ((N.operations label signature fs).get i).names.length := by
  have each : ∀ c ∈ N.operations label signature fs, 0 = c.names.length := fun c mem => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  exact each _ (List.get_mem _ _)

/-- The operations are the terms of the table, if each term is listed once. -/
theorem listed (nodup : fs.Nodup) (all : ∀ f, f ∈ fs ↔ ∃ d, signature f = some d) :
    Listed N.sortNames signature (N.operations label signature fs) fs.idxOf where
  plain := N.operations_plain
  inside {f d} known := by
    simpa [operations] using List.idxOf_lt_length_of_mem ((all f).mpr ⟨d, known⟩)
  apart known known' same := (List.idxOf_inj ((all _).mpr ⟨_, known⟩)).mp same
  onto i := by
    have inside : i.val < fs.length := by simpa [operations] using i.isLt
    obtain ⟨d, known⟩ := (all fs[i.val]).mp (List.getElem_mem inside)
    exact ⟨_, d, known, nodup.idxOf_getElem _ inside⟩
  result known := N.result_operationOf (N.operations_at known _) (N.operations_plain _)
  arity known := N.arity_operationOf (N.operations_at known _) (N.operations_plain _)

end Naming

/-! ## The agreement for every table -/

/-- The sorts of a table on its page, by their names. -/
def sortFamilies (T : Kernel.Theory) (name : Nat → String) : List ParametricDecode.Family :=
  T.sorts.map fun p => ⟨.plain (name p.1), []⟩

theorem sortFamilies_declared {T : Kernel.Theory} (name : Nat → String) {p : Nat × SortInfo} (mem : p ∈ T.sorts) :
    ParametricDecode.heads (sortFamilies T name) (name p.1) = some 0 := by
  unfold ParametricDecode.heads
  have some : ((sortFamilies T name).find? fun f => f.head.name == name p.1).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, List.mem_map_of_mem mem, by simp [Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl.plain]⟩
  obtain ⟨f, found⟩ := Option.isSome_iff_exists.mp some
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  rw [found]
  rfl

/-- The terms of a table by number, each once. -/
def termNumbers (T : Kernel.Theory) : List Nat := (T.terms.map Prod.fst).dedup

theorem mem_termNumbers {T : Kernel.Theory} (f : Nat) : f ∈ termNumbers T ↔ ∃ d, T.termSignature f = some d := by
  rw [termNumbers, List.mem_dedup]
  refine ⟨fun mem => ?_, fun ⟨d, known⟩ => List.mem_map_of_mem (lookup_mem known)⟩
  cases found : T.terms.lookup f with
  | some d => exact ⟨d, found⟩
  | none =>
    obtain ⟨p, entry, rfl⟩ := List.mem_map.mp mem
    exact absurd (List.lookup_eq_none_iff.mp found p entry) (by simp)

/-- **Every table that has a sort can be laid out on a page**, with the given names for its sorts and terms. -/
theorem layout_exists {V : Type} {T : Kernel.Theory} (nonempty : T.sorts ≠ []) {name : Nat → String}
    (apart : ∀ {s s'}, name s = name s' → s = s') (label : Nat → String) :
    ∃ N : Naming (ParametricDecode.heads (sortFamilies T name)), N.name = name ∧
      Nonempty (Layout T.termSignature (N.operations label T.termSignature (termNumbers T)) V) := by
  obtain ⟨p, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  let N : Naming (ParametricDecode.heads (sortFamilies T name)) := ⟨name, apart, p.1, sortFamilies_declared name mem⟩
  exact ⟨N, rfl, ⟨Layout.ofList (N.listed (List.nodup_dedup _) mem_termNumbers) fun _ => N.sort 0⟩⟩

/-- **Every table has a page that is MM0 for it.** Take a table that has a sort and satisfies the conditions `Admitted`,
names for its sorts, different ones for different sorts, and names for its terms. There are a layout `L` of the table on the page with these
sorts and operations, and clauses `P` that state its definitions and axioms, such that for every typed theorem in a
context without dependencies, with hypotheses without free variables, there is a sequent `t` that states it and that is
derived exactly when the theorem is provable. -/
theorem table_agreement {V : Type} [DecidableEq V] {T : Kernel.Theory} (admitted : Admitted T) (nonempty : T.sorts ≠ [])
    {name : Nat → String} (apart : ∀ {s s'}, name s = name s' → s = s') (label : Nat → String) :
    ∃ (N : Naming (ParametricDecode.heads (sortFamilies T name)))
      (L : Layout T.termSignature (N.operations label T.termSignature (termNumbers T)) V)
      (P : Specification T.termSignature), N.name = name ∧ P.States T ∧
        ∀ {ctx : Context} {hyps : List Preterm} {e : Preterm} (C : GuardedPremises.Interpretation (contextNames L ctx)),
          Context.WellFormed T.sortSignature ctx → GroundRegular ctx →
          (∀ h ∈ hyps, (∃ s, HasType T.termSignature ctx h [] s) ∧ FreeVars T.termSignature ctx h ∅) →
          (∃ s, HasType T.termSignature ctx e [] s) →
            ∃ t : Statement T.termSignature ctx, t.States T.definitions hyps e ∧
              (DerivesWith (FamilyFormation.reconstructed (page _)) (contextNames L ctx) C (EqualityLaw ⊔ P.Added L _)
                (t.sequent L) ↔ Provable T ctx hyps e) := by
  obtain ⟨N, named, ⟨L⟩⟩ := layout_exists (V := V) nonempty apart label
  obtain ⟨P, states⟩ := specification_exists admitted
  refine ⟨N, L, P, named, states, fun C wellFormed ground hypotheses conclusion => ?_⟩
  obtain ⟨t, said⟩ := statement_exists admitted.sound.defined (inside_of_wellFormed wellFormed)
    (fun h mem => (hypotheses h mem).1) conclusion
  exact ⟨t, said, agreement L P admitted states wellFormed ground said fun h mem => (hypotheses h mem).2⟩

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
