module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Agreement
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.TableLayout

/-!
# Every table has a page

The agreement theorem speaks of a specification that states a table, of a theorem as a sequent, and of a layout
of the table on a page. The first two exist by the theorems here, and a layout exists by `layout_exists` (`EveryTable`).

* `specification_exists`: for every table that satisfies the conditions of the agreement theorem (`Admitted`), clauses
  that state its definitions and axioms. All bound variables of an axiom are parameters.
* `statement_exists`: for every typed theorem, terms of the table that say what it says.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.OSLF.Binding

/-! ## Terms over primitive terms as terms of the table -/

section
variable {W : Type} {e : W → List Nat × Nat} {signature : TermSignature} {defs : List (Nat × Definition.Body)}

mutual
/-- A term over the primitive terms of a table is a term over the table. -/
def asTable : {Γ : List Nat} → {s : Nat} → TableTerm (primitives signature defs) e Γ s → TableTerm signature e Γ s
  | _, _, .var v => .var v
  | _, _, .op (.inl o) xs => .op (S := ContextualFamily.signature (tableSignature signature) e) (.inl (toTable o))
      (asTableArguments xs)
  | _, _, .op (.inr (.mk i)) xs => .op (S := ContextualFamily.signature (tableSignature signature) e) (.inr (.mk i))
      (asTableArguments xs)

def asTableArguments : {as : List (List Nat × Nat)} → {Γ : List Nat} →
    Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e) as Γ →
      Args (ContextualFamily.signature (tableSignature signature) e) as Γ
  | _, _, .nil => .nil
  | _, _, .cons x xs => .cons (asTable x) (asTableArguments xs)
end

mutual
theorem value_asTable (S : Nat → (Nat → Closure) → Value) (names : Names W) : ∀ {Γ : List Nat} {s : Nat}
    (t : TableTerm (primitives signature defs) e Γ s) (ν : Valuation Γ),
      value (withNames (tableAlgebra S) names) (asTable t) ν = value (withNames (tableAlgebra S) names) t ν
  | _, _, .var _, _ => rfl
  | _, _, .op (.inl o) xs, ν => congrArg (tableAlgebra S (toTable o)) (values_asTable S names xs ν)
  | _, _, .op (.inr (.mk i)) xs, ν => by
    rw [asTable]
    exact congrArg (fun gs => names i (List.map (fun g => g fun _ => junk) gs)) (values_asTable S names xs ν)

theorem values_asTable (S : Nat → (Nat → Closure) → Value) (names : Names W) : ∀ {as : List (List Nat × Nat)}
    {Γ : List Nat} (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e) as Γ)
    (ν : Valuation Γ),
      values (withNames (tableAlgebra S) names) (asTableArguments xs) ν = values (withNames (tableAlgebra S) names) xs ν
  | _, _, .nil, _ => rfl
  | _, _, .cons x xs, ν => congrArg₂ List.cons (funext fun _ => value_asTable S names x _) (values_asTable S names xs ν)
end

mutual
theorem usesOnly_asTable {P : Nat → Prop} (primitive : ∀ g, defs.lookup g = none → P g) : ∀ {Γ : List Nat} {s : Nat}
    (t : TableTerm (primitives signature defs) e Γ s), UsesOnly P (asTable t)
  | _, _, .var _ => trivial
  | _, _, .op (.inl o) xs => ⟨primitive _ (primitives_iff.mp o.known).1, argumentsUseOnly_asTable primitive xs⟩
  | _, _, .op (.inr (.mk _)) xs => by
    rw [asTable]
    exact argumentsUseOnly_asTable primitive xs

theorem argumentsUseOnly_asTable {P : Nat → Prop} (primitive : ∀ g, defs.lookup g = none → P g) :
    ∀ {as : List (List Nat × Nat)} {Γ : List Nat}
      (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e) as Γ),
      ArgumentsUseOnly P (asTableArguments xs)
  | _, _, .nil => trivial
  | _, _, .cons x xs => ⟨usesOnly_asTable primitive x, argumentsUseOnly_asTable primitive xs⟩
end
end

/-! ## Clauses for the declarations of a table -/

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)}

/-- **A typed expression as a term of the table** over the bound variables of its context. -/
theorem expression_exists {ctx : Context} (defined : Defined signature defs) (inside : Inside ctx) {g : Preterm} {s : Nat}
    (typed : HasType signature ctx g [] s) :
    ∃ t : TableTerm signature (unknowns ctx) (sorts ctx (boundPositions ctx) ++ []) s,
      Writes signature defs ctx (positioned ctx (boundPositions ctx) noPosition) t g := by
  obtain ⟨t, ht⟩ := written_exists (allowed := fun _ => True) defined (Extended.refl ctx) inside
    (boundPositions_nodup ctx) (fun y hy => by
      obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp hy
      rw [sortAt_of known]
      exact known) typed
    (scoped_of_occurs typed _ fun y s known _ => (mem_boundPositions_iff _ _).mpr ⟨s, known⟩)
  exact ⟨asTable t, fun names M => (ht names M).trans (value_asTable _ names t _).symm⟩

/-- **Every definition has a clause.** -/
theorem definition_exists (defined : Defined signature defs) {f : Nat} {body : Definition.Body}
    (found : defs.lookup f = some body) : ∃ c : DefinitionClause signature, c.symbol = f ∧ c.States defs := by
  obtain ⟨d, known, typed, scope⟩ := defined.body found
  obtain ⟨t, ht⟩ := written_exists (allowed := fun _ => True) (ctx := d.arguments) defined
    ⟨body.dummies, fun _ _ => trivial, rfl⟩ (fun _ _ _ at_x => defined.below known at_x) List.nodup_nil
    (fun _ h => nomatch h) typed scope
  exact ⟨⟨f, d, known, asTable t⟩, rfl, body, found, fun names M => (ht names M).trans (value_asTable _ names t _).symm,
    fun P primitive _ => usesOnly_asTable primitive t⟩

/-- **Every axiom has a clause** whose parameters are its bound variables. -/
theorem axiom_exists (defined : Defined signature defs) {decl : TheoremDecl} (inside : Inside decl.arguments)
    (hypotheses : ∀ h ∈ decl.hypotheses, ∃ s, HasType signature decl.arguments h [] s)
    (conclusion : ∃ s, HasType signature decl.arguments decl.conclusion [] s) :
    ∃ c : AxiomClause signature, c.States defs decl ∧ c.parameters = boundPositions c.arguments := by
  have premises : ∀ hs : List Preterm, (∀ h ∈ hs, ∃ s, HasType signature decl.arguments h [] s) →
      ∃ ps : List (Premise signature decl.arguments (boundPositions decl.arguments)),
        List.Forall₂ (fun p h => p.States defs h) ps hs := by
    intro hs
    induction hs with
    | nil => exact fun _ => ⟨[], .nil⟩
    | cons h hs ih =>
      intro all
      obtain ⟨s, typed⟩ := all h (by simp)
      obtain ⟨t, writes⟩ := expression_exists defined inside typed
      obtain ⟨ps, states⟩ := ih fun h' mem => all h' (by simp [mem])
      exact ⟨⟨[], s, t⟩ :: ps, .cons ⟨boundPositions_nodup _, fun _ h => (nomatch h), typed, writes⟩ states⟩
  obtain ⟨ps, states⟩ := premises _ hypotheses
  obtain ⟨s, typed⟩ := conclusion
  obtain ⟨t, writes⟩ := expression_exists defined inside typed
  exact ⟨⟨decl.arguments, boundPositions decl.arguments, ps, s, t⟩,
    ⟨rfl, boundPositions_nodup _, fun _ h => h, states, typed, writes⟩, rfl⟩

/-- **Every typed theorem is stated by terms of the table.** -/
theorem statement_exists {ctx : Context} (defined : Defined signature defs) (inside : Inside ctx) {hyps : List Preterm}
    {e : Preterm} (hypotheses : ∀ h ∈ hyps, ∃ s, HasType signature ctx h [] s) (conclusion : ∃ s, HasType signature ctx e [] s) :
    ∃ t : Statement signature ctx, t.States defs hyps e := by
  have each : ∀ hs : List Preterm, (∀ h ∈ hs, ∃ s, HasType signature ctx h [] s) →
      ∃ ts : List ((s : Nat) × TableTerm signature (unknowns ctx) (sorts ctx (boundPositions ctx) ++ []) s),
        List.Forall₂ (fun t h => HasType signature ctx h [] t.1 ∧
          Writes signature defs ctx (positioned ctx (boundPositions ctx) noPosition) t.2 h) ts hs := by
    intro hs
    induction hs with
    | nil => exact fun _ => ⟨[], .nil⟩
    | cons h hs ih =>
      intro all
      obtain ⟨s, typed⟩ := all h (by simp)
      obtain ⟨t, writes⟩ := expression_exists defined inside typed
      obtain ⟨ts, states⟩ := ih fun h' mem => all h' (by simp [mem])
      exact ⟨⟨s, t⟩ :: ts, .cons ⟨typed, writes⟩ states⟩
  obtain ⟨ts, states⟩ := each _ hypotheses
  obtain ⟨s, typed⟩ := conclusion
  obtain ⟨t, writes⟩ := expression_exists defined inside typed
  exact ⟨⟨ts, s, t⟩, states, typed, writes⟩
end

/-! ## A specification for every table -/

/-- One object for each of some numbers that has one. -/
theorem collected {α : Type} (P : Nat → α → Prop) : ∀ fs : List Nat, ∃ cs : List α, (∀ c ∈ cs, ∃ f, P f c) ∧
    ∀ f ∈ fs, (∃ c, P f c) → ∃ c ∈ cs, P f c
  | [] => ⟨[], by simp, by simp⟩
  | f :: fs => by
    obtain ⟨cs, sound, all⟩ := collected P fs
    by_cases here : ∃ c, P f c
    · obtain ⟨c, hc⟩ := here
      refine ⟨c :: cs, fun c' mem => ?_, fun f' mem has => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨f, hc⟩
        · exact sound c' mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨c, by simp, hc⟩
        · obtain ⟨c', mem', hc'⟩ := all f' mem has
          exact ⟨c', by simp [mem'], hc'⟩
    · refine ⟨cs, sound, fun f' mem has => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd has here
      · exact all f' mem has

/-- **Every table that satisfies the conditions has a specification that states it.** -/
theorem specification_exists {T : Kernel.Theory} (admitted : Admitted T) :
    ∃ P : Specification T.termSignature, P.States T := by
  have defined := admitted.sound.defined
  obtain ⟨ds, definitions, every_definition⟩ := collected
    (fun f (c : DefinitionClause T.termSignature) => c.symbol = f ∧ c.States T.definitions) (T.definitions.map Prod.fst)
  obtain ⟨as, axioms, every_axiom⟩ := collected
    (fun k (c : AxiomClause T.termSignature) => ∃ decl, T.theoremSignature k = some decl ∧ c.States T.definitions decl ∧
      c.parameters = boundPositions c.arguments) (T.theorems.map Prod.fst)
  refine ⟨⟨ds, as⟩, fun c mem => (definitions c mem).elim fun _ h => h.2, fun f body found => ?_, fun c mem => ?_,
    fun k decl found => ?_, fun c mem x bound free => ?_⟩
  · obtain ⟨c, mem, same, _⟩ := every_definition f (List.mem_map_of_mem (lookup_mem found)) (definition_exists defined found)
    exact ⟨c, mem, same⟩
  · obtain ⟨k, decl, known, states, _⟩ := axioms c mem
    exact ⟨k, decl, known, states⟩
  · have typed := admitted.wellFormed.theorems k decl found
    obtain ⟨here, stated, all⟩ := axiom_exists defined (inside_of_wellFormed typed.context)
      (fun h mem => (typed.hypotheses h mem).imp fun _ h => h.elim fun _ h => h.1)
      (typed.conclusion.imp fun _ h => h.elim fun _ h => h.1)
    obtain ⟨c, mem, decl', known, states, _⟩ := every_axiom k (List.mem_map_of_mem (lookup_mem found))
      ⟨here, decl, found, stated, all⟩
    obtain rfl := Option.some.inj (known.symm.trans found)
    exact ⟨c, mem, states⟩
  · obtain ⟨_, _, _, _, all⟩ := axioms c mem
    exact absurd (all ▸ bound) free

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
