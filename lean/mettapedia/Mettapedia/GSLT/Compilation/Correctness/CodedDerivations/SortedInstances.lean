module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Derivations
public import Mettapedia.GSLT.LanguageDef.SchemeSubstitution

/-!
# Instances of schemes with sorts

`Term.sorted` says whether a tree is a term of a given sort. This file shows that the operations on trees respect it.

* A renaming and a substitution of terms for variables keep the sort (`Term.sorted_renaming`,
  `Term.sorted_substitute`).
* A scheme is a tree over operations and unknowns. Its heads have the fields `schemeArity`: an unknown takes a term for
  each variable of its values. An instance of a scheme has the sort of the scheme, if the values of the unknowns have
  theirs (`Scheme.sorted_fill`).
* A tree with a sort conforms to the signature and has no other variables than those of its context. So the laws of
  instances hold for schemes with sorts (`Scheme.instance_moved`, `Scheme.instance_twice`, `Scheme.instance_supplied`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

/-! ## The sort of a tree -/

section Sorted
variable {Q K K' : Type} [DecidableEq Q] {arity : K → Option (List (List Q × Q) × Q)}
  {arity' : K' → Option (List (List Q × Q) × Q)}

theorem Term.sorted_idx {Γ : List Q} {i : Nat} {q : Q} :
    (Term.idx i : Term K).sorted arity Γ q = true ↔ Γ[i]? = some q := by
  unfold Term.sorted
  split
  · rename_i q' found
    rw [found, decide_eq_true_iff, Option.some.injEq]
  · rename_i none
    simp [none]

theorem Term.sorted_node {Γ : List Q} {k : K} {fields : Fields K} {q : Q} :
    (Term.node k fields).sorted arity Γ q = true ↔
      ∃ as, arity k = some (as, q) ∧ fields.sorted arity Γ as = true := by
  unfold Term.sorted
  split
  · rename_i as q' found
    rw [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨rfl, inner⟩
      exact ⟨as, found, inner⟩
    · rintro ⟨as', found', inner⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans found'))
      exact ⟨rfl, inner⟩
  · rename_i none
    simp [none]

theorem Fields.sorted_nil {Γ : List Q} {as : List (List Q × Q)} :
    (Fields.nil : Fields K).sorted arity Γ as = true ↔ as = [] := by
  cases as <;> simp [Fields.sorted]

theorem Fields.sorted_cons {Γ : List Q} {n : Nat} {t : Term K} {rest : Fields K} {as : List (List Q × Q)} :
    (Fields.cons n t rest).sorted arity Γ as = true ↔ ∃ bs q others, as = (bs, q) :: others ∧ n = bs.length ∧
      t.sorted arity (bs ++ Γ) q = true ∧ rest.sorted arity Γ others = true := by
  cases as with
  | nil => simp [Fields.sorted]
  | cons a as =>
      obtain ⟨bs, q⟩ := a
      constructor
      · intro passes
        obtain ⟨count, both⟩ := Bool.and_eq_true_iff.mp passes
        obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp both
        exact ⟨bs, q, as, rfl, of_decide_eq_true count, first, others⟩
      · rintro ⟨bs', q', others, same, rfl, first, rest⟩
        obtain ⟨here, rfl⟩ := List.cons.inj same
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj here
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, Bool.and_eq_true_iff.mpr ⟨first, rest⟩⟩

mutual
/-- A tree keeps its sort when its operations are renamed, or when there are more of them. -/
theorem Term.sorted_mapHeads {change : K → K'} (known : ∀ k x, arity k = some x → arity' (change k) = some x)
    (t : Term K) (Γ : List Q) (q : Q) :
    t.sorted arity Γ q = true → (mapHeads change t).sorted arity' Γ q = true := by
  match t with
  | .idx i => exact fun passes => Term.sorted_idx.mpr (Term.sorted_idx.mp passes)
  | .node k fields =>
      intro passes
      obtain ⟨as, found, inner⟩ := Term.sorted_node.mp passes
      exact Term.sorted_node.mpr ⟨as, known _ _ found, Fields.sorted_mapHeads known fields Γ as inner⟩

theorem Fields.sorted_mapHeads {change : K → K'} (known : ∀ k x, arity k = some x → arity' (change k) = some x)
    (fields : Fields K) (Γ : List Q) (as : List (List Q × Q)) :
    fields.sorted arity Γ as = true → (mapFieldHeads change fields).sorted arity' Γ as = true := by
  match fields with
  | .nil => exact fun passes => Fields.sorted_nil.mpr (Fields.sorted_nil.mp passes)
  | .cons n t rest =>
      intro passes
      obtain ⟨bs, q, others, same, count, first, inner⟩ := Fields.sorted_cons.mp passes
      exact Fields.sorted_cons.mpr ⟨bs, q, others, same, count, Term.sorted_mapHeads known t _ q first,
        Fields.sorted_mapHeads known rest Γ others inner⟩
end

mutual
theorem mapHeads_id : ∀ t : Term K, mapHeads id t = t
  | .idx _ => rfl
  | .node k fields => congrArg (Term.node k) (mapFieldHeads_id fields)

theorem mapFieldHeads_id : ∀ fields : Fields K, mapFieldHeads id fields = fields
  | .nil => rfl
  | .cons _ t rest => by rw [mapFieldHeads, mapHeads_id t, mapFieldHeads_id rest]
end

/-- A tree keeps its sort when there are more operations. -/
theorem Term.sorted_mono {more : K → Option (List (List Q × Q) × Q)}
    (known : ∀ k x, arity k = some x → more k = some x) {t : Term K} {Γ : List Q} {q : Q}
    (passes : t.sorted arity Γ q = true) : t.sorted more Γ q = true :=
  mapHeads_id t ▸ t.sorted_mapHeads (change := id) known Γ q passes

/-- How many variables each field of an operation binds. -/
def boundBy (arity : K → Option (List (List Q × Q) × Q)) (k : K) : List Nat :=
  match arity k with
  | some a => a.1.map (·.1.length)
  | none => []

mutual
/-- A tree with a sort conforms to the signature. -/
theorem Term.conforms_of_sorted (t : Term K) (Γ : List Q) (q : Q) :
    t.sorted arity Γ q = true → Term.conforms (boundBy arity) t = true := by
  match t with
  | .idx i => exact fun _ => rfl
  | .node k fields =>
      intro passes
      obtain ⟨as, found, inner⟩ := Term.sorted_node.mp passes
      have same : boundBy arity k = as.map (·.1.length) := by rw [boundBy, found]
      rw [Term.conforms, same]
      exact Fields.conforms_of_sorted fields Γ as inner

theorem Fields.conforms_of_sorted (fields : Fields K) (Γ : List Q) (as : List (List Q × Q)) :
    fields.sorted arity Γ as = true →
      Term.Fields.conforms (boundBy arity) (as.map (·.1.length)) fields = true := by
  match fields with
  | .nil =>
      intro passes
      obtain rfl := Fields.sorted_nil.mp passes
      rfl
  | .cons n t rest =>
      intro passes
      obtain ⟨bs, q, others, rfl, rfl, first, inner⟩ := Fields.sorted_cons.mp passes
      rw [List.map_cons, Term.Fields.conforms, decide_eq_true rfl, Term.conforms_of_sorted t _ q first,
        Fields.conforms_of_sorted rest Γ others inner]
      rfl
end

mutual
/-- A tree with a sort has no variables outside its context. -/
theorem Term.supported_of_sorted (t : Term K) (Γ : List Q) (q : Q) :
    t.sorted arity Γ q = true → Term.supportedAt Γ.length t = true := by
  match t with
  | .idx i => exact fun passes => decide_eq_true (List.getElem?_eq_some_iff.mp (Term.sorted_idx.mp passes)).1
  | .node k fields =>
      intro passes
      obtain ⟨as, _, inner⟩ := Term.sorted_node.mp passes
      exact Fields.supported_of_sorted fields Γ as inner

theorem Fields.supported_of_sorted (fields : Fields K) (Γ : List Q) (as : List (List Q × Q)) :
    fields.sorted arity Γ as = true → Term.Fields.supportedAt Γ.length fields = true := by
  match fields with
  | .nil => exact fun _ => rfl
  | .cons n t rest =>
      intro passes
      obtain ⟨bs, q, others, rfl, rfl, first, inner⟩ := Fields.sorted_cons.mp passes
      have here := Term.supported_of_sorted t (bs ++ Γ) q first
      rw [List.length_append, Nat.add_comm] at here
      rw [Term.Fields.supportedAt, here, Fields.supported_of_sorted rest Γ others inner]
      rfl
end
end Sorted

namespace Scheme

section Substitution
variable {Q K : Type} [DecidableEq Q] {arity : K → Option (List (List Q × Q) × Q)}

/-! ## Terms for the variables -/

theorem underBinders_renaming (b : Nat) (ρ : Nat → Nat) :
    underBinders b (fun i => (.idx (ρ i) : Term K)) = fun i => .idx (if i < b then i else ρ (i - b) + b) := by
  funext i
  by_cases below : i < b
  · rw [underBinders_below _ below, ite_eq_left below]
  · rw [underBinders_above _ (by omega), lift_idx, ite_eq_right below]

theorem underBinders_idx (b : Nat) : underBinders b (.idx : Nat → Term K) = .idx := by
  refine (underBinders_renaming b id).trans (funext fun i => ?_)
  by_cases below : i < b
  · rw [ite_eq_left below]
  · rw [ite_eq_right below, id_eq, Nat.sub_add_cancel (by omega)]

/-- Two substitutions in succession, below binders. -/
theorem substitute_underBinders (b : Nat) (δ ε : Nat → Term K) :
    (fun i => Term.substituteMany (underBinders b ε) (underBinders b δ i)) =
      underBinders b fun i => Term.substituteMany ε (δ i) := by
  funext i
  by_cases below : i < b
  · rw [underBinders_below _ below, underBinders_below _ below, Term.substituteMany_idx, underBinders_below _ below]
  · rw [underBinders_above _ (by omega), underBinders_above _ (by omega), substitute_lift]

omit [DecidableEq Q] in
theorem getElem?_binders {bs Γ Δ : List Q} {ρ : Nat → Nat} (keeps : ∀ i p, Γ[i]? = some p → Δ[ρ i]? = some p) :
    ∀ i p, (bs ++ Γ)[i]? = some p →
      (bs ++ Δ)[if i < bs.length then i else ρ (i - bs.length) + bs.length]? = some p := by
  intro i p found
  by_cases below : i < bs.length
  · rw [ite_eq_left below, List.getElem?_append_left below]
    rwa [List.getElem?_append_left below] at found
  · rw [ite_eq_right below, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
    rw [List.getElem?_append_right (by omega)] at found
    exact keeps _ _ found

mutual
/-- **A renaming keeps the sort of a tree.** -/
theorem _root_.Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.sorted_renaming (t : Term K) (Γ Δ : List Q)
    (ρ : Nat → Nat) (q : Q) (keeps : ∀ i p, Γ[i]? = some p → Δ[ρ i]? = some p) :
    t.sorted arity Γ q = true → (t.substituteMany fun i => .idx (ρ i)).sorted arity Δ q = true := by
  match t with
  | .idx i =>
      intro passes
      rw [Term.substituteMany_idx]
      exact Term.sorted_idx.mpr (keeps i q (Term.sorted_idx.mp passes))
  | .node k fields =>
      intro passes
      obtain ⟨as, found, inner⟩ := Term.sorted_node.mp passes
      rw [substitute_node]
      exact Term.sorted_node.mpr ⟨as, found, sorted_renamingFields fields Γ Δ ρ as keeps inner⟩

theorem sorted_renamingFields (fields : Fields K) (Γ Δ : List Q) (ρ : Nat → Nat) (as : List (List Q × Q))
    (keeps : ∀ i p, Γ[i]? = some p → Δ[ρ i]? = some p) :
    fields.sorted arity Γ as = true → (substituteFields (fun i => .idx (ρ i)) fields).sorted arity Δ as = true := by
  match fields with
  | .nil => exact fun passes => Fields.sorted_nil.mpr (Fields.sorted_nil.mp passes)
  | .cons n t rest =>
      intro passes
      obtain ⟨bs, q, others, rfl, rfl, first, inner⟩ := Fields.sorted_cons.mp passes
      rw [substitute_fields_cons, underBinders_renaming]
      exact Fields.sorted_cons.mpr ⟨bs, q, others, rfl, rfl,
        Term.sorted_renaming t (bs ++ Γ) (bs ++ Δ) _ q (getElem?_binders keeps) first,
        sorted_renamingFields rest Γ Δ ρ others keeps inner⟩
end

theorem _root_.Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.sorted_lift (t : Term K) (Ξ Γ : List Q) (q : Q)
    (passes : t.sorted arity Γ q = true) : (t.lift 0 Ξ.length).sorted arity (Ξ ++ Γ) q = true := by
  rw [lift_zero_eq_renameMany, ← Term.substituteMany_renaming]
  refine t.sorted_renaming Γ (Ξ ++ Γ) _ q (fun i p found => ?_) passes
  rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem sorted_underBinders {σ : Nat → Term K} {Γ Δ : List Q}
    (terms : ∀ i p, Γ[i]? = some p → (σ i).sorted arity Δ p = true) (bs : List Q) :
    ∀ i p, (bs ++ Γ)[i]? = some p → (underBinders bs.length σ i).sorted arity (bs ++ Δ) p = true := by
  intro i p found
  by_cases below : i < bs.length
  · rw [underBinders_below _ below]
    rw [List.getElem?_append_left below] at found
    exact Term.sorted_idx.mpr (by rwa [List.getElem?_append_left below])
  · rw [underBinders_above _ (by omega)]
    rw [List.getElem?_append_right (by omega)] at found
    exact Term.sorted_lift _ bs Δ p (terms _ _ found)

mutual
/-- **Terms of the right sorts for the variables keep the sort of a tree.** -/
theorem _root_.Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.sorted_substitute (t : Term K) (Γ Δ : List Q)
    (σ : Nat → Term K) (q : Q) (terms : ∀ i p, Γ[i]? = some p → (σ i).sorted arity Δ p = true) :
    t.sorted arity Γ q = true → (t.substituteMany σ).sorted arity Δ q = true := by
  match t with
  | .idx i =>
      intro passes
      rw [Term.substituteMany_idx]
      exact terms i q (Term.sorted_idx.mp passes)
  | .node k fields =>
      intro passes
      obtain ⟨as, found, inner⟩ := Term.sorted_node.mp passes
      rw [substitute_node]
      exact Term.sorted_node.mpr ⟨as, found, sorted_substituteFields fields Γ Δ σ as terms inner⟩

theorem sorted_substituteFields (fields : Fields K) (Γ Δ : List Q) (σ : Nat → Term K) (as : List (List Q × Q))
    (terms : ∀ i p, Γ[i]? = some p → (σ i).sorted arity Δ p = true) :
    fields.sorted arity Γ as = true → (substituteFields σ fields).sorted arity Δ as = true := by
  match fields with
  | .nil => exact fun passes => Fields.sorted_nil.mpr (Fields.sorted_nil.mp passes)
  | .cons n t rest =>
      intro passes
      obtain ⟨bs, q, others, rfl, rfl, first, inner⟩ := Fields.sorted_cons.mp passes
      rw [substitute_fields_cons]
      exact Fields.sorted_cons.mpr ⟨bs, q, others, rfl, rfl,
        Term.sorted_substitute t (bs ++ Γ) (bs ++ Δ) _ q (sorted_underBinders terms bs) first,
        sorted_substituteFields rest Γ Δ σ others terms inner⟩
end

/-- Fields without binders are terms of the sorts that are listed. -/
theorem children_sorted : ∀ {fields : Fields K} {Γ : List Q} {qs : List Q},
    fields.sorted arity Γ (qs.map fun q => ([], q)) = true → (children fields).length = qs.length ∧
      ∀ (i : Nat) (p : Q), qs[i]? = some p → ∃ u : Term K, (children fields)[i]? = some u ∧ u.sorted arity Γ p = true
  | .nil, _, [], _ => ⟨rfl, fun _ _ no => by simp at no⟩
  | .nil, _, _ :: _, passes => nomatch Fields.sorted_nil.mp passes
  | .cons .., _, [], passes => by
      obtain ⟨_, _, _, no, _⟩ := Fields.sorted_cons.mp passes
      cases no
  | .cons n t rest, Γ, q :: qs, passes => by
      obtain ⟨bs, q', others, same, _, first, inner⟩ := Fields.sorted_cons.mp passes
      obtain ⟨here, rfl⟩ := List.cons.inj same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj here
      obtain ⟨count, all⟩ := children_sorted inner
      refine ⟨congrArg (· + 1) count, fun i p found => ?_⟩
      match i with
      | 0 => exact ⟨t, rfl, Option.some.inj found ▸ first⟩
      | i + 1 => exact all i p found

/-- Terms for the first variables, and the others moved below `depth` variables. -/
theorem sorted_supplied {arguments : List (Term K)} {qs Δ Γ : List Q} (count : arguments.length = qs.length)
    (sorts : ∀ (i : Nat) (p : Q), qs[i]? = some p →
      ∃ u : Term K, arguments[i]? = some u ∧ u.sorted arity (Δ ++ Γ) p = true) :
    ∀ i p, (qs ++ Γ)[i]? = some p → (supplied Δ.length arguments i).sorted arity (Δ ++ Γ) p = true := by
  intro i p found
  by_cases below : i < qs.length
  · rw [List.getElem?_append_left below] at found
    obtain ⟨u, there, passes⟩ := sorts i p found
    rwa [supplied, there, Option.getD_some]
  · rw [List.getElem?_append_right (by omega)] at found
    rw [supplied_above (by omega), count]
    exact Term.sorted_idx.mpr (by rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel])
end Substitution

/-! ## Schemes with sorts -/

section Schemes
variable {Q P K : Type} [DecidableEq Q]

/-- **The fields and the result of the heads of a scheme**: an unknown takes a term for each variable of its values. -/
def schemeArity (arity : P → Option (List (List Q × Q) × Q)) (unknowns : List (List Q × Q)) :
    P ⊕ Nat → Option (List (List Q × Q) × Q)
  | .inl p => arity p
  | .inr n => match unknowns[n]? with
    | some a => some (a.1.map fun q => ([], q), a.2)
    | none => none

/-- How many arguments an unknown takes. -/
def argumentsOf (unknowns : List (List Q × Q)) (n : Nat) : Nat :=
  match unknowns[n]? with
  | some a => a.1.length
  | none => 0

omit [DecidableEq Q] in
theorem argumentsOf_eq {unknowns : List (List Q × Q)} {n : Nat} {a : List Q × Q} (found : unknowns[n]? = some a) :
    argumentsOf unknowns n = a.1.length := by rw [argumentsOf, found]

variable {arity : P → Option (List (List Q × Q) × Q)} {unknowns : List (List Q × Q)}

omit [DecidableEq Q] in
theorem schemeArity_unknown {n : Nat} {x : List (List Q × Q) × Q}
    (found : schemeArity arity unknowns (.inr n) = some x) :
    ∃ a, unknowns[n]? = some a ∧ x = (a.1.map fun q => ([], q), a.2) := by
  unfold schemeArity at found
  split at found
  · cases ‹P ⊕ Nat› <;> simp_all
  · rename_i m heads
    cases heads
    split at found
    · rename_i a there
      exact ⟨a, there, (Option.some.inj found).symm⟩
    · cases found

omit [DecidableEq Q] in
/-- What the heads of a scheme bind. -/
theorem boundBy_schemeArity : boundBy (schemeArity arity unknowns) =
    bindings (boundBy arity) (argumentsOf unknowns) := by
  funext h
  match h with
  | .inl p => rfl
  | .inr n =>
      change boundBy (schemeArity arity unknowns) (.inr n) = List.replicate (argumentsOf unknowns n) 0
      cases found : unknowns[n]? with
      | none =>
          have none : schemeArity arity unknowns (.inr n) = none := by simp only [schemeArity, found]
          rw [boundBy, none, argumentsOf, found]
          rfl
      | some a =>
          have some : schemeArity arity unknowns (.inr n) = some (a.1.map fun q => ([], q), a.2) := by
            simp only [schemeArity, found]
          rw [boundBy, some, argumentsOf, found]
          change ((a.1.map fun q => (([] : List Q), q)).map fun x => x.1.length) = List.replicate a.1.length 0
          rw [List.map_map]
          exact List.map_const'

/-- So a scheme with a sort conforms. -/
theorem conforms_of_sorted {t : Term (P ⊕ Nat)} {Γ : List Q} {q : Q}
    (passes : t.sorted (schemeArity arity unknowns) Γ q = true) :
    Term.conforms (bindings (boundBy arity) (argumentsOf unknowns)) t = true :=
  boundBy_schemeArity (arity := arity) (unknowns := unknowns) ▸ t.conforms_of_sorted Γ q passes

mutual
/-- **The unknowns of a scheme with a sort are among those that are listed.** -/
theorem unknown_listed (t : Term (P ⊕ Nat)) (Γ : List Q) (q : Q) :
    t.sorted (schemeArity arity unknowns) Γ q = true → ∀ n, .inr n ∈ heads t → n < unknowns.length := by
  match t with
  | .idx i => exact fun _ _ no => nomatch no
  | .node h fields =>
      intro passes n mem
      obtain ⟨as, found, inner⟩ := Term.sorted_node.mp passes
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨a, there, _⟩ := schemeArity_unknown found
        exact (List.getElem?_eq_some_iff.mp there).1
      · exact unknown_listedFields fields Γ as inner n mem

theorem unknown_listedFields (fields : Fields (P ⊕ Nat)) (Γ : List Q) (as : List (List Q × Q)) :
    fields.sorted (schemeArity arity unknowns) Γ as = true →
      ∀ n, .inr n ∈ headsFields fields → n < unknowns.length := by
  match fields with
  | .nil => exact fun _ _ no => nomatch no
  | .cons b t rest =>
      intro passes n mem
      obtain ⟨bs, q, others, rfl, rfl, first, inner⟩ := Fields.sorted_cons.mp passes
      rcases List.mem_append.mp mem with mem | mem
      · exact unknown_listed t _ q first n mem
      · exact unknown_listedFields rest Γ others inner n mem
end

variable {operation : P → K} {arity' : K → Option (List (List Q × Q) × Q)}

mutual
/-- **An instance has the sort of the scheme.** The values of the unknowns stand below the variables `Γ`. -/
theorem sorted_fill (known : ∀ p x, arity p = some x → arity' (operation p) = some x) {value : Nat → Term K}
    {Γ : List Q} (values : ∀ n a, unknowns[n]? = some a → (value n).sorted arity' (a.1 ++ Γ) a.2 = true)
    (t : Term (P ⊕ Nat)) (Δ : List Q) (q : Q) :
    t.sorted (schemeArity arity unknowns) Δ q = true →
      (fill operation value Δ.length t).sorted arity' (Δ ++ Γ) q = true := by
  match t with
  | .idx i =>
      intro passes
      have found := Term.sorted_idx.mp passes
      exact Term.sorted_idx.mpr (by
        rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1])
  | .node (.inl p) fields =>
      intro passes
      obtain ⟨as, found, inner⟩ := Term.sorted_node.mp passes
      rw [fill]
      exact Term.sorted_node.mpr ⟨as, known _ _ found, sorted_fillFields known values fields Δ as inner⟩
  | .node (.inr n) fields =>
      intro passes
      obtain ⟨as, found, inner⟩ := Term.sorted_node.mp passes
      obtain ⟨a, there, same⟩ := schemeArity_unknown found
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain ⟨count, sorts⟩ := children_sorted (sorted_fillFields known values fields Δ _ inner)
      rw [fill]
      exact Term.sorted_substitute _ _ _ _ _ (sorted_supplied count sorts) (values n a there)

theorem sorted_fillFields (known : ∀ p x, arity p = some x → arity' (operation p) = some x) {value : Nat → Term K}
    {Γ : List Q} (values : ∀ n a, unknowns[n]? = some a → (value n).sorted arity' (a.1 ++ Γ) a.2 = true)
    (fields : Fields (P ⊕ Nat)) (Δ : List Q) (as : List (List Q × Q)) :
    fields.sorted (schemeArity arity unknowns) Δ as = true →
      (fillFields operation value Δ.length fields).sorted arity' (Δ ++ Γ) as = true := by
  match fields with
  | .nil => exact fun passes => Fields.sorted_nil.mpr (Fields.sorted_nil.mp passes)
  | .cons b t rest =>
      intro passes
      obtain ⟨bs, q, others, rfl, rfl, first, inner⟩ := Fields.sorted_cons.mp passes
      have here := sorted_fill known values t (bs ++ Δ) q first
      rw [List.length_append, Nat.add_comm, List.append_assoc] at here
      rw [fillFields]
      exact Fields.sorted_cons.mpr ⟨bs, q, others, rfl, rfl, here, sorted_fillFields known values rest Δ others inner⟩
end

/-! ## The laws of instances -/

/-- **An instance is moved by moving the values of the unknowns.** -/
theorem instance_moved (value : Nat → Term K) (σ : Nat → Term K) {t : Term (P ⊕ Nat)} {Δ : List Q} {q : Q}
    (passes : t.sorted (schemeArity arity unknowns) Δ q = true) :
    Term.substituteMany (underBinders Δ.length σ) (fill operation value Δ.length t) =
      fill operation (fun n => Term.substituteMany (underBinders (argumentsOf unknowns n) σ) (value n)) Δ.length t :=
  substitute_fill operation value σ Δ.length t (conforms_of_sorted passes) (t.supported_of_sorted Δ q passes)

/-- Two instances of a scheme are the same if the values of its unknowns are. -/
theorem instance_congr {value value' : Nat → Term K} (same : ∀ n < unknowns.length, value n = value' n)
    {t : Term (P ⊕ Nat)} {Δ : List Q} {q : Q} (passes : t.sorted (schemeArity arity unknowns) Δ q = true) :
    fill operation value Δ.length t = fill operation value' Δ.length t :=
  fill_congr Δ.length t ⟨fun _ _ => rfl, fun n mem => same n (unknown_listed t Δ q passes n mem)⟩

/-- **An instance of an instance is one instance.** The schemes in the place of the unknowns have no variables but
those that the unknowns take. -/
theorem instance_twice {arity₀ : P → Option (List (List Q × Q) × Q)} {others : List (List Q × Q)}
    (value : Nat → Term K) {schemes : Nat → Term (P ⊕ Nat)}
    (conform : ∀ n, Term.conforms (bindings (boundBy arity₀) (argumentsOf others)) (schemes n) = true)
    (same : boundBy arity₀ = boundBy arity) {t : Term (P ⊕ Nat)} {Δ : List Q} {q : Q}
    (passes : t.sorted (schemeArity arity unknowns) Δ q = true) :
    fill operation value Δ.length (fill Sum.inl schemes Δ.length t) =
      fill operation (fun n => fill operation value (argumentsOf unknowns n) (schemes n)) Δ.length t := by
  have law := fill_fill (id : P → P) operation schemes value 0 Δ.length conform (fun p => congrFun same p) t
    (conforms_of_sorted passes)
  simp only [Nat.zero_add] at law
  exact law

omit [DecidableEq Q] in
/-- **The instance of a scheme with terms for its variables.** -/
theorem instance_supplied (value : Nat → Term K) {arguments : List (Term (P ⊕ Nat))}
    (conforms : ∀ t ∈ arguments, Term.conforms (bindings (boundBy arity) (argumentsOf unknowns)) t = true)
    {t : Term (P ⊕ Nat)} (conform : Term.conforms (bindings (boundBy arity) (argumentsOf unknowns)) t = true) :
    fill operation value 0 (Term.substituteMany (supplied 0 arguments) t) =
      Term.substituteMany (supplied 0 (arguments.map (fill operation value 0)))
        (fill operation value arguments.length t) := by
  have law := fill_supplied operation value 0 0 conforms t conform
  simp only [Nat.zero_add] at law
  exact law
end Schemes

end Scheme

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
