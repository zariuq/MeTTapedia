module

public import Mettapedia.OSLF.Syntax.ScopedPartTransfer

/-!
# Simultaneous positions of an intrinsically scoped term

A cut selects nonoverlapping positions of one existing term. It is not a
second syntax of terms. Each selected site has the telescope obtained by
crossing the declared arguments on its path. New values at the sites are
given simultaneously, rather than by re-reading an already edited term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ScopedMultiPosition

open ScopedEncoding (Scope argumentsAt assembleArguments)

variable {S : Signature} {Γ Δ : Ctx S} {s : S.Srt}

/-- Selecting a whole position ends the descent. A branch can select
positions in any number of its actual arguments. -/
inductive Cut (S : Signature) : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Type where
  | keep {Γ : Ctx S} {s : S.Srt} (term : Term S Γ s) : Cut S term
  | site {Γ : Ctx S} {s : S.Srt} (term : Term S Γ s) : Cut S term
  | branch {Γ : Ctx S} {s : S.Srt} (op : S.Op s) (args : Args S (S.arity op) Γ)
      (branches : (i : Fin (S.arity op).length) → Cut S (argumentsAt args i)) :
      Cut S (.op op args)

/-- A selected position remembers its particular path, not just its sort
and telescope. Two equal payloads can have different sites. -/
inductive Site (S : Signature) : {Γ : Ctx S} → {s : S.Srt} →
    {t : Term S Γ s} → Cut S t → Type where
  | here {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : Site S (.site t)
  | child {Γ : Ctx S} {s : S.Srt} {op : S.Op s} {args : Args S (S.arity op) Γ}
      {cs : (i : Fin (S.arity op).length) → Cut S (argumentsAt args i)}
      (i : Fin (S.arity op).length) (p : Site S (cs i)) :
      Site S (.branch op args cs)

namespace Site

def path : {Γ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    {cut : Cut S t} → Site S cut → List Nat
  | _, _, _, _, .here _ => []
  | _, _, _, _, .child i p => i.val :: path p

/-- The context of a site after changing the ambient context. This counts
declarations, not tree edges. -/
def contextAt : {Γ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    {cut : Cut S t} → Site S cut → Ctx S → Ctx S
  | _, _, _, _, .here _, ambient => ambient
  | _, _, _, _, .child (op := op) i p, ambient =>
      contextAt p (((S.arity op).get i).1 ++ ambient)

def sortAt : {Γ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    {cut : Cut S t} → Site S cut → S.Srt
  | _, s, _, _, .here _ => s
  | _, _, _, _, .child _ p => sortAt p

def entry : {Γ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    {cut : Cut S t} → (p : Site S cut) → Term S (contextAt p Γ) (sortAt p)
  | _, _, _, _, .here t => t
  | _, _, _, _, .child _ p => entry p

def liftAt : {Γ Δ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    {cut : Cut S t} → (p : Site S cut) → Sub S Γ Δ →
      Sub S (contextAt p Γ) (contextAt p Δ)
  | _, _, _, _, _, .here _, sigma => sigma
  | _, _, _, _, _, .child (op := op) i p, sigma =>
      liftAt p (liftSub sigma ((S.arity op).get i).1)

/-- No selected path is strictly inside another selected path. In
particular, path equality identifies the selected occurrence even when the
values at several sites are identical. -/
theorem path_prefix {t : Term S Γ s} {cut : Cut S t} (p : Site S cut) :
    ∀ (q : Site S cut) (suffix : List Nat), p.path ++ suffix = q.path →
      p = q ∧ suffix = [] := by
  induction p with
  | here value =>
      intro q suffix same
      cases q
      exact ⟨rfl, by simpa only [path, List.nil_append] using same⟩
  | child i p ih =>
      intro q suffix same
      cases q with
      | child j q =>
          change i.val :: (p.path ++ suffix) = j.val :: q.path at same
          have eq : i = j := Fin.ext (List.cons.inj same).1
          subst j
          obtain ⟨rfl, rfl⟩ := ih q suffix (List.cons.inj same).2
          exact ⟨rfl, rfl⟩

theorem path_injective {t : Term S Γ s} {cut : Cut S t} :
    Function.Injective (path : Site S cut → List Nat) := by
  intro p q eq
  exact (path_prefix p q [] (by simpa only [List.append_nil] using eq)).1

/-- A site family is finite because every constructor has finite arity.
Decide the obligation by walking the chosen cut, not the untouched subtrees. -/
def decideAll : ∀ {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    (cut : Cut S t) (test : Site S cut → Prop),
    (∀ p, Decidable (test p)) → Decidable (∀ p, test p)
  | _, _, _, .keep _, _, _ => isTrue (fun p => nomatch p)
  | _, _, _, .site t, test, check => by
      letI := check (.here t)
      exact decidable_of_iff (test (.here t))
        ⟨fun h p => by cases p; exact h, fun h => h (.here t)⟩
  | _, _, _, .branch op _ cs, test, check => by
      letI : ∀ i : Fin (S.arity op).length, Decidable (∀ p, test (.child i p)) :=
        fun i => decideAll (cs i) (fun p => test (.child i p)) (fun p => check (.child i p))
      exact decidable_of_iff (∀ (i : Fin (S.arity op).length) p, test (.child i p))
        ⟨fun h p => by cases p with | child i p => exact h i p, fun h i p => h (.child i p)⟩
termination_by structural _ _ _ cut _ _ => cut

end Site

namespace Cut

abbrev Values {t : Term S Γ s} (cut : Cut S t) (ambient : Ctx S) :=
  (p : Site S cut) → Term S (p.contextAt ambient) p.sortAt

def fill : {Γ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    (cut : Cut S t) → Values cut Γ → Term S Γ s
  | _, _, _, .keep t, _ => t
  | _, _, _, .site t, replacements => replacements (.here t)
  | Γ, _, _, .branch op _ cs, replacements =>
      .op op (assembleArguments Γ (S.arity op)
        (fun i => fill (cs i) (fun p => replacements (.child i p))))
termination_by structural _ _ _ cut _ => cut

/-- Fill the same cut after an ambient substitution, working directly
under each argument's binder block. Only untouched subterms are bound
with the ambient substitution. The supplied images belong to the new
local contexts. -/
def fillUnder : {Γ Δ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    (cut : Cut S t) → Sub S Γ Δ → Values cut Δ → Term S Δ s
  | _, _, _, _, .keep t, sigma, _ => bind sigma t
  | _, _, _, _, .site t, _, replacements => replacements (.here t)
  | _, Δ, _, _, .branch op _ cs, sigma, replacements =>
      .op op (assembleArguments Δ (S.arity op)
        (fun i => fillUnder (cs i) (liftSub sigma ((S.arity op).get i).1)
          (fun p => replacements (.child i p))))
termination_by structural _ _ _ _ cut _ _ => cut

/-- Filling with the original selected values reconstructs the original
term, including untouched siblings. -/
theorem fill_entry : ∀ {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    (cut : Cut S t), fill cut Site.entry = t
  | _, _, _, .keep _ => rfl
  | _, _, _, .site _ => rfl
  | Γ, _, _, .branch op args cs => by
      change Term.op op (assembleArguments Γ (S.arity op)
        (fun i => fill (cs i) Site.entry)) = Term.op op args
      refine congrArg (Term.op op) (?_ : assembleArguments Γ (S.arity op)
        (fun i => fill (cs i) Site.entry) = args)
      calc
        _ = assembleArguments Γ (S.arity op) (argumentsAt args) := by
          apply congrArg (assembleArguments Γ (S.arity op))
          funext i
          exact fill_entry (cs i)
        _ = args := ScopedEncoding.assemble_argumentsAt args
termination_by structural _ _ _ cut => cut

/-- The naturality square is for a whole family of sites and arbitrary
substitution of the ambient variables. Each site receives its own lift. -/
theorem bind_fill : ∀ {Γ Δ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    (cut : Cut S t) (sigma : Sub S Γ Δ) (v : Values cut Γ),
    bind sigma (fill cut v) =
      fillUnder cut sigma (fun p => bind (p.liftAt sigma) (v p))
  | _, _, _, _, .keep _, _, _ => rfl
  | _, _, _, _, .site _, _, _ => rfl
  | Γ, Δ, _, _, .branch op _ cs, sigma, v => by
      change Term.op op (bindArgs sigma (assembleArguments Γ (S.arity op)
        (fun i => fill (cs i) (fun p => v (.child i p))))) =
        Term.op op (assembleArguments Δ (S.arity op)
          (fun i => fillUnder (cs i) (liftSub sigma ((S.arity op).get i).1)
            (fun p => bind (p.liftAt (liftSub sigma ((S.arity op).get i).1))
              (v (.child i p)))))
      rw [ScopedEncoding.bindArgs_assemble]
      apply congrArg (Term.op op)
      apply congrArg (assembleArguments Δ (S.arity op))
      funext i
      exact bind_fill (cs i) (liftSub sigma ((S.arity op).get i).1) (fun p => v (.child i p))
termination_by structural _ _ _ _ cut _ _ => cut

abbrev ScopedValue (S : Signature) := (scope : Scope S) × Term S scope.1 scope.2

/-- This observer independently follows a path through an ordinary term. -/
def atPath? (term : Term S Γ s) (path : List Nat) : Option (ScopedValue S) :=
  (PartTransfer.locate term path).map (fun located => ⟨located.focus, located.value⟩)

private theorem atPath_child (op : S.Op s) (args : Args S (S.arity op) Γ)
    (i : Fin (S.arity op).length) (path : List Nat) :
    atPath? (.op op args) (i.val :: path) = atPath? (argumentsAt args i) path := by
  simp only [atPath?, PartTransfer.locate, dite_eq_left i.isLt]
  cases PartTransfer.locate (argumentsAt args i) path <;> rfl

/-- Every chosen occurrence reads at the original address, in the context
and sort derived from that address. -/
theorem entry_at {t : Term S Γ s} {cut : Cut S t} (p : Site S cut) :
    atPath? t p.path = some ⟨(p.contextAt Γ, p.sortAt), p.entry⟩ := by
  induction p with
  | here value => rfl
  | child i p ih =>
      rw [Site.path, atPath_child]
      exact ih

/-- Reading a published site via the ordinary locator gives exactly the
supplied value, without allowing a sibling replacement to hide it. -/
theorem fill_at : ∀ {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    (cut : Cut S t) (v : Values cut Γ) (p : Site S cut),
    atPath? (fill cut v) p.path = some ⟨(p.contextAt Γ, p.sortAt), v p⟩
  | _, _, _, .keep _, _, p => nomatch p
  | _, _, _, .site _, _, p => by cases p; rfl
  | Γ, _, _, .branch op _ cs, v, p => by
      cases p with
      | child i p =>
          change atPath? (.op op (assembleArguments Γ (S.arity op)
            (fun j => fill (cs j) (fun q => v (.child j q))))) (i.val :: p.path) = _
          rw [atPath_child, ScopedEncoding.argumentsAt_assemble]
          exact fill_at (cs i) (fun q => v (.child i q)) p
termination_by structural _ _ _ cut _ _ => cut

/-- In the same single observation, the edited value is transported by
precisely its own lifted substitution and is still at its selected address. -/
theorem substituted_fill_at : ∀ {Γ Δ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    (cut : Cut S t) (sigma : Sub S Γ Δ) (v : Values cut Δ) (p : Site S cut),
    atPath? (fillUnder cut sigma v) p.path = some ⟨(p.contextAt Δ, p.sortAt), v p⟩
  | _, _, _, _, .keep _, _, _, p => nomatch p
  | _, _, _, _, .site _, _, _, p => by cases p; rfl
  | _, Δ, _, _, .branch op _ cs, sigma, v, p => by
      cases p with
      | child i p =>
          change atPath? (.op op (assembleArguments Δ (S.arity op)
            (fun j => fillUnder (cs j) (liftSub sigma ((S.arity op).get j).1)
              (fun q => v (.child j q))))) (i.val :: p.path) = _
          rw [atPath_child, ScopedEncoding.argumentsAt_assemble]
          exact substituted_fill_at (cs i) (liftSub sigma ((S.arity op).get i).1)
            (fun q => v (.child i q)) p
termination_by structural _ _ _ _ cut _ _ _ => cut

/-- Assemble nothing unless every proposed replacement has succeeded. -/
def fillChecked {t : Term S Γ s} (cut : Cut S t)
    (propose : (p : Site S cut) → Option (Term S (p.contextAt Γ) p.sortAt)) :
    Option (Term S Γ s) :=
  letI := Site.decideAll cut (fun p => (propose p).isSome) (fun _ => inferInstance)
  if all : ∀ p, (propose p).isSome then some (fill cut (fun p => (propose p).get (all p)))
  else none

theorem fillChecked_exact {t : Term S Γ s} (cut : Cut S t)
    (propose : (p : Site S cut) → Option (Term S (p.contextAt Γ) p.sortAt))
    (out : Term S Γ s) :
    fillChecked cut propose = some out ↔
      ∃ replacements : Values cut Γ,
        (∀ p, propose p = some (replacements p)) ∧ fill cut replacements = out := by
  unfold fillChecked
  split <;> rename_i check
  · let picked : Values cut Γ := fun p => (propose p).get (check p)
    constructor
    · intro result
      exact ⟨picked, fun p => (Option.some_get (check p)).symm, Option.some.inj result⟩
    · rintro ⟨proposed, positive, rfl⟩
      have same : picked = proposed := by
        funext p
        exact Option.some.inj ((Option.some_get (check p)).trans (positive p))
      exact congrArg (fun values => some (fill cut values)) same
  · constructor
    · intro impossible
      cases impossible
    · rintro ⟨proposed, positive, _⟩
      exact False.elim (check fun p => Option.isSome_iff_exists.mpr ⟨proposed p, positive p⟩)

end Cut
end Mettapedia.OSLF.Binding.ScopedMultiPosition
