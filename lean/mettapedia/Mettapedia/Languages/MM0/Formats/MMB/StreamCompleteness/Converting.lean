module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Applying

/-!
# Conversions by single unfoldings

From a proof of `old` and the expression `new` the command `conv` makes a proof of `new` and leaves the goal that `new`
and `old` are equal. If a definition is unfolded at one place of one of them to get the other, forwards or backwards, this
goal is closed without a new entry in the store (`close_step`): `cong` leads down to the place, `refl` closes the goals of
the other arguments, `unfold` matches the body of the definition, and `symm` exchanges the sides where the definition is
on the right.

A dummy of the body may be renamed to any bound variable of its sort that occurs in none of the arguments and differs from
the images of the dummies before it. These are the conditions of the kernel (`Definition.FreshDummies`), and
`introduces_fresh` shows that they are enough for the machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (arityOf decodeExpr)
open MeTTa.StreamReading (typeAt terms termDeclaration)
open MeTTa.FileSoundness (definitions)

variable {tables : Tables} {args : List ExprType} {dummies : List Nat} {stage : Stage}

/-! ## The body of a definition -/

/-- The stream of an entry with a body is read to the end. -/
theorem body_read {listed : List TermEntry} {entry : TermEntry} {declaration : TermDecl} {body : Definition.Body}
    (read : Statements.termDecl listed entry = some (declaration, some body)) :
    ∃ value state, entry.value = some value ∧
      decodeExpr (arityOf listed) entry.args.length (2 * value.length + 2) (Statements.initial entry.args.length)
        value = some (body.expression, state, []) ∧ state.dummies = body.dummies := by
  cases defined : entry.value with
  | none => simp [Statements.termDecl, defined] at read
  | some value =>
    simp only [Statements.termDecl, defined] at read
    obtain ⟨⟨expression, state, others⟩, decoded, read⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at read
    split at read
    · cases read
    · next closed =>
      cases read
      obtain rfl := not_not.mp closed
      exact ⟨value, state, rfl, decoded, rfl⟩

/-- A definition of the tables is an entry with a body. -/
theorem definition_read {t : Nat} {body : Definition.Body} (known : definitions tables t = some body) :
    ∃ entry value state, tables.terms[t]? = some entry ∧ entry.value = some value ∧
      decodeExpr (arityOf tables.terms) entry.args.length (2 * value.length + 2) (Statements.initial entry.args.length)
        value = some (body.expression, state, []) ∧ state.dummies = body.dummies := by
  obtain ⟨⟨declaration, body'⟩, first, same⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨entry, found, read⟩ := Option.bind_eq_some_iff.mp first
  cases same
  obtain ⟨value, state, defined, decoded, introduced⟩ := body_read read
  exact ⟨entry, value, state, found, defined, decoded, introduced⟩

/-- The image of each dummy is a bound variable of its sort, on which no value before it depends. -/
theorem fresh_image {target : Context} {arguments : List Preterm} {sorts images : List Nat}
    (fresh : Definition.FreshDummies target arguments sorts images) : ∀ {k sort : Nat}, sorts[k]? = some sort →
    ∃ image, images[k]? = some image ∧ target[image]? = some (.bound sort) ∧
      ∀ (i : Nat) (e : Preterm), i < arguments.length + k → (arguments ++ images.map Preterm.var)[i]? = some e →
        ¬ Preterm.HasVar target image e := by
  induction fresh with
  | nil => intro _ _ found; simp at found
  | @cons arguments sort image sorts images declared apart _ ih =>
    intro k sort' found
    cases k with
    | zero =>
      cases found
      refine ⟨image, rfl, declared, fun i e early there => ?_⟩
      rw [List.getElem?_append_left (by simpa using early)] at there
      exact (apart e (List.mem_of_getElem? there)).2
    | succ k =>
      obtain ⟨image', there, declared', apart'⟩ := ih (by simpa using found)
      exact ⟨image', by simpa using there, declared', fun i e early inside =>
        apart' i e (by simp; omega) (by simpa [List.append_assoc] using inside)⟩

/-- **Dummies that are fresh for the kernel are fresh for the machine.** -/
theorem introduces_fresh (shared : Shared tables .assertion args dummies stage) {arguments : List Preterm}
    {sorts images : List Nat} (fresh : Definition.FreshDummies (scope args dummies) arguments sorts images) :
    Introduces stage arguments.length (arguments ++ images.map Preterm.var) sorts := by
  intro k sort p e listed value held
  obtain ⟨image, imaged, declared, apart⟩ := fresh_image fresh listed
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map, imaged] at value
  cases value
  obtain ⟨v, type, found, described⟩ := shared.variable held
  refine ⟨v, type, found, described.bound.mpr ⟨sort, declared⟩, ?_, fun i q e' early there held' => ?_⟩
  · obtain ⟨binder, known, sorted⟩ := described.known
    rw [declared] at known
    cases known
    exact sorted.symm
  · obtain ⟨node, type', found', _⟩ := shared.node held'
    exact ⟨_, found', shared.disjoint declared held held' (by simp [typeAt, found]) (by simp [typeAt, found'])
      (apart i e' early there)⟩

/-! ## Closing goals -/

/-- The state with another stack. -/
def Stage.on (stage : Stage) (stack : List Elem) : State := { stage.state with stack := stack }

/-- The commands remove these goals from the stack and change nothing else. -/
def Closes (tables : Tables) (stage : Stage) (commands : List ProofCmd) (goals : List Elem) : Prop :=
  ∀ rest, run tables .assertion (stage.on (goals ++ rest)) commands = some (stage.on rest)

theorem Closes.append {first second : List ProofCmd} {goals goals' : List Elem} (closes : Closes tables stage first goals)
    (closes' : Closes tables stage second goals') : Closes tables stage (first ++ second) (goals ++ goals') := by
  intro rest
  rw [List.append_assoc, run_append, closes]
  exact closes' rest

/-- Equal sides are closed by `refl`. -/
theorem closes_equal (ps : List Nat) :
    Closes tables stage (List.replicate ps.length .refl) (ps.map fun p => .goal p p) := by
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    refine Closes.append (first := [.refl]) (goals := [.goal p p]) (fun rest => ?_) ih
    simp [run, step, Stage.on]

theorem goals_self (ps : List Nat) :
    (ps.zip ps).map (fun pair => Elem.goal pair.1 pair.2) = ps.map fun p => .goal p p := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem forall₂_around {α β : Type} {R : α → β → Prop} {b : β} {last : List β} : ∀ {first : List β} {as : List α},
    List.Forall₂ R as (first ++ b :: last) →
      ∃ as' a as'', as = as' ++ a :: as'' ∧ List.Forall₂ R as' first ∧ R a b ∧ List.Forall₂ R as'' last
  | [], _, .cons here rest => ⟨[], _, _, rfl, .nil, here, rest⟩
  | _ :: _, _, .cons here rest => by
    obtain ⟨as', a, as'', rfl, before, middle, after⟩ := forall₂_around rest
    exact ⟨_ :: as', a, as'', rfl, .cons here before, middle, after⟩

/-- **The goal that an expression equals the one in which a definition is unfolded at one place is closed.** -/
theorem close_unfolding (shared : Shared tables .assertion args dummies stage) {left right : Preterm} {sort : Nat}
    (unfolds : UnfoldsAt (terms tables) (definitions tables) (scope args dummies) left right sort) :
    ∀ {p q : Nat}, stage.held[p]? = some left → stage.held[q]? = some right →
      ∃ commands, Closes tables stage commands [.goal p q] := by
  induction unfolds with
  | @top symbol declaration arguments images result known unfolded _ =>
    intro p q held held'
    cases unfolded with
    | @intro _ body _ known' defined fits fresh substituted =>
      obtain ⟨entry, value, state, found, valued, read, introduced⟩ := definition_read defined
      obtain rfl : termDeclaration entry = declaration := by simpa [terms, found] using known
      obtain rfl := Option.some.inj (known'.symm.trans known)
      obtain ⟨children, type, stored, argued⟩ := shared.application held
      have count : arguments.length = entry.args.length := by
        rw [fits.length_eq]
        simp [termDeclaration, Statements.context]
      rw [← count] at read
      obtain ⟨i, there⟩ := shared.slot held'
      refine ⟨[.ref i, .unfold, .refl], fun rest => ?_⟩
      obtain ⟨heap, matched⟩ := match_body shared read (introduced ▸ introduces_fresh shared fresh) argued substituted held'
        rest stage.state.hyps
      simp [run, step, Stage.on, there, State.push, stored, found, valued, matched]
  | @argument symbol sort declaration dependencies before after binders binders' left right known split first last _ ih =>
    intro p q held held'
    obtain ⟨ps, type, stored, argued⟩ := shared.application held
    obtain ⟨qs, type', stored', argued'⟩ := shared.application held'
    obtain ⟨pb, pl, pa, rfl, early, here, late⟩ := forall₂_around argued
    obtain ⟨qb, pr, qa, rfl, early', here', late'⟩ := forall₂_around argued'
    obtain rfl := shared.same_each early early'
    obtain rfl := shared.same_each late late'
    obtain ⟨commands, closes⟩ := ih here here'
    refine ⟨.cong :: (List.replicate pb.length .refl ++ (commands ++ List.replicate pa.length .refl)), fun rest => ?_⟩
    have all := ((closes_equal (tables := tables) (stage := stage) pb).append
      (closes.append (closes_equal pa))) rest
    rw [← all]
    simp [run, step, Stage.on, stored, stored', List.zip_append, goals_self]

/-- **The goal of one step of a conversion is closed**, whichever of its sides has the definition. -/
theorem close_step (shared : Shared tables .assertion args dummies stage) {left right : Preterm} {sort : Nat}
    (step : ConversionStep (terms tables) (definitions tables) (scope args dummies) sort left right) {p q : Nat}
    (held : stage.held[p]? = some left) (held' : stage.held[q]? = some right) :
    ∃ commands, Closes tables stage commands [.goal p q] := by
  rcases step with unfolds | unfolds
  · exact close_unfolding shared unfolds held held'
  · obtain ⟨commands, closes⟩ := close_unfolding shared unfolds held' held
    refine ⟨.symm :: commands, fun rest => ?_⟩
    rw [← closes rest]
    simp [run, Formats.MMB.step, Stage.on]

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
