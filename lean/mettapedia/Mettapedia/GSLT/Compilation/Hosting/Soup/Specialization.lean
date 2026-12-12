module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Compiler

/-!
# Specializing a taken unknown at the formers of members

A reaction may take a bare unknown of the soup sort: `{p, ...rest} ~> …`. In the soup semantics the unknown ranges
over members only, since a soup holds members; the compiled rule would match any occurrence, an unheated bag or the
unit included. Specialization makes the rule range over members only: the unknown is replaced, in every taken and
made member, by each former of a member applied to fresh unknowns, one reaction for each former (`specializeAll`).

* `bareOf` reads the unknown a term is; an instance of a bare taken member is the value of its unknown
  (`instantiate_bare`).
* `specializing` replaces one unknown by a former applied to fresh unknowns (`freshApplied`), at the frame that adds
  the fresh unknowns (`freshArity`); `specializing_self`, `specializing_ne` give its values.
* `specializeAll` specializes the first bare taken unknown at each former of a list, again and again, as many times
  as the fuel allows. Every specialization is an instance of the reaction (`specializeAll_instance`).

What specializing keeps (the same reactions of soups, every taken member headed) is in `SpecializationLaws`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {S : Signature}

/-! ## Arguments position by position -/

section Positions

variable {T : Signature}

/-- **Arguments from a term at each position.** -/
def argsOfFn {Γ : Ctx T} : (as : List (List T.Srt × T.Srt)) →
    ((j : Fin as.length) → Term T ((as.get j).1 ++ Γ) (as.get j).2) → Args T as Γ
  | [], _ => .nil
  | _ :: as, f => .cons (f 0) (argsOfFn as fun j => f j.succ)

/-- **The argument at a position.** -/
def argsGet {Γ : Ctx T} : {as : List (List T.Srt × T.Srt)} → Args T as Γ →
    (j : Fin as.length) → Term T ((as.get j).1 ++ Γ) (as.get j).2
  | _ :: _, .cons head _, ⟨0, _⟩ => head
  | _ :: _, .cons _ tail, ⟨j + 1, lt⟩ => argsGet tail ⟨j, Nat.lt_of_succ_lt_succ lt⟩

/-- Arguments are their arguments position by position. -/
theorem argsOfFn_argsGet {Γ : Ctx T} : ∀ {as : List (List T.Srt × T.Srt)} (args : Args T as Γ),
    argsOfFn as (argsGet args) = args
  | [], .nil => rfl
  | _ :: _, .cons head tail => congrArg (Args.cons head) (argsOfFn_argsGet tail)

end Positions

theorem instantiateArgs_argsOfFn {V W : Type} {D : V → MetaArity S} {D' : W → MetaArity S} (h : Assignment D D')
    {Γ : Ctx S} : ∀ (as : List (List S.Srt × S.Srt))
      (f : (j : Fin as.length) → Term (signature S D) ((as.get j).1 ++ Γ) (as.get j).2),
      instantiateArgs h (argsOfFn (T := signature S D) as f) =
        argsOfFn (T := signature S D') as fun j => instantiate h (f j)
  | [], _ => rfl
  | _ :: as, f => congrArg (Args.cons _) (instantiateArgs_argsOfFn h as fun j => f j.succ)

/-! ## Terms at an arity of no parameters -/

section Arity

variable {T : Signature} {s : T.Srt}

/-- A term at an arity that is `([], s)`, at the empty context. -/
def fromArity : (a : List T.Srt × T.Srt) → a = ([], s) → Term T a.1 a.2 → Term T [] s
  | _, rfl, t => t

/-- A term at the empty context, at an arity that is `([], s)`. -/
def toArity : (a : List T.Srt × T.Srt) → a = ([], s) → Term T [] s → Term T a.1 a.2
  | _, rfl, t => t

theorem fromArity_toArity (a : List T.Srt × T.Srt) (e : a = ([], s)) (t : Term T [] s) :
    fromArity a e (toArity a e t) = t := by
  cases e
  rfl

theorem toArity_fromArity (a : List T.Srt × T.Srt) (e : a = ([], s)) (t : Term T a.1 a.2) :
    toArity a e (fromArity a e t) = t := by
  cases e
  rfl

/-- A substitution into the empty context, at no parameters, changes nothing. -/
theorem bind_fromArity : ∀ (a : List T.Srt × T.Srt) (e : a = ([], a.2)) (σ : Sub T a.1 []) (u : Term T a.1 a.2),
    bind σ u = fromArity a e u
  | (_, _), rfl, σ, u => by
      have identity : σ = fun _ v => Term.var v := funext fun _ => funext fun v => nomatch v
      rw [identity, bind_id]
      rfl

end Arity

section ArityInstances

variable {V W : Type} {D : V → MetaArity S} {D' : W → MetaArity S} {s : S.Srt}

theorem instantiate_fromArity (h : Assignment D D') (a : MetaArity S) (e : a = ([], s))
    (t : Term (signature S D) a.1 a.2) :
    instantiate h (fromArity (T := signature S D) a e t) = fromArity (T := signature S D') a e (instantiate h t) := by
  cases e
  rfl

theorem instantiate_toArity (h : Assignment D D') (a : MetaArity S) (e : a = ([], s))
    (t : Term (signature S D) [] s) :
    instantiate h (toArity (T := signature S D) a e t) = toArity (T := signature S D') a e (instantiate h t) := by
  cases e
  rfl

end ArityInstances

/-! ## Bare unknowns -/

section Bare

variable {V : Type} {D : V → MetaArity S}

/-- **The unknown a term is**, when its head is an unknown. -/
def bareOf : {Γ : Ctx S} → {s : S.Srt} → Term (signature S D) Γ s → Option V
  | _, _, .op (.inr (.mk i)) _ => some i
  | _, _, _ => none

/-- **An instance of a bare unknown of no parameters is the value of the unknown.** -/
theorem instantiate_bare {proc : S.Srt} (t : Term (signature S D) [] proc) {i : V} (e : D i = ([], proc))
    (bare : bareOf t = some i) {W : Type} {D' : W → MetaArity S} (h : Assignment D D') :
    instantiate h t = fromArity (T := signature S D') (D i) e (h i) := by
  cases t with
  | var v => nomatch v
  | op o args =>
      cases o with
      | inl o => cases bare
      | inr x =>
          cases x with
          | mk j =>
              cases bare
              exact bind_fromArity (T := signature S D') (D _) e _ _

/-- Moving a term to the empty context keeps the unknown it is. -/
theorem bareOf_fromArity {s : S.Srt} (a : MetaArity S) (e : a = ([], s)) (x : Term (signature S D) a.1 a.2) :
    bareOf (fromArity (T := signature S D) a e x) = bareOf x := by
  cases e
  rfl

/-- A term headed by a former is no bare unknown. -/
theorem bareOf_inl {Γ : Ctx S} {s : S.Srt} (o : S.Op s) (args : Args (signature S D) (S.arity o) Γ) :
    bareOf (Term.op (S := signature S D) (.inl o) args) = none := rfl

end Bare

/-! ## Specializing one unknown -/

section One

variable {V : Type} [DecidableEq V] {proc : S.Srt}

/-- **The frame with the fresh unknowns of a former's arguments**, each at the binders and sort of its position. -/
abbrev freshArity (D : V → MetaArity S) (o : S.Op proc) : V ⊕ Fin (S.arity o).length → MetaArity S :=
  Sum.elim D fun j => (((S.arity o).get j).1 ++ [], ((S.arity o).get j).2)

/-- **The former applied to its fresh unknowns.** -/
def freshApplied (D : V → MetaArity S) (o : S.Op proc) : Term (signature S (freshArity D o)) [] proc :=
  .op (.inl o) (argsOfFn (T := signature S (freshArity D o)) (S.arity o) fun j =>
    generator (freshArity D o) (.inr j))

omit [DecidableEq V] in
/-- **An instance of the former applied to its fresh unknowns** is the former applied to their values. -/
theorem instantiate_freshApplied (D : V → MetaArity S) (o : S.Op proc) {W : Type} {D' : W → MetaArity S}
    (h : Assignment (freshArity D o) D') :
    instantiate h (freshApplied D o) =
      Term.op (S := signature S D') (.inl o) (argsOfFn (T := signature S D') (S.arity o) fun j => h (.inr j)) := by
  simp only [freshApplied, instantiate]
  exact congrArg _ ((instantiateArgs_argsOfFn h (S.arity o) _).trans
    (congrArg _ (funext fun j => instantiate_generator h (.inr j))))

/-- **The specializing assignment**: the unknown `i` is the former applied to its fresh unknowns; every other
unknown is itself. -/
def specializing (D : V → MetaArity S) (i : V) (e : D i = ([], proc)) (o : S.Op proc) :
    Assignment D (freshArity D o) := fun v =>
  if same : v = i then same ▸ toArity (T := signature S (freshArity D o)) (D i) e (freshApplied D o)
  else generator (freshArity D o) (.inl v)

variable (D : V → MetaArity S) (i : V) (e : D i = ([], proc)) (o : S.Op proc)

theorem specializing_self :
    specializing D i e o i = toArity (T := signature S (freshArity D o)) (D i) e (freshApplied D o) := by
  simp [specializing]

theorem specializing_ne {v : V} (other : v ≠ i) :
    specializing D i e o v = generator (freshArity D o) (.inl v) := by
  unfold specializing
  exact dite_eq_right other

/-- **The taken unknown becomes the former applied to fresh unknowns.** -/
theorem instantiate_specializing_bare (t : Term (signature S D) [] proc) (bare : bareOf t = some i) :
    instantiate (specializing D i e o) t = freshApplied D o := by
  rw [instantiate_bare t e bare, specializing_self, fromArity_toArity]

/-- Another bare unknown stays a bare unknown. -/
theorem bareOf_specializing_ne {v : V} (other : v ≠ i) (t : Term (signature S D) [] proc) (e' : D v = ([], proc))
    (bare : bareOf t = some v) : bareOf (instantiate (specializing D i e o) t) = some (.inl v) := by
  rw [instantiate_bare t e' bare, specializing_ne D i e o other]
  exact (bareOf_fromArity (D v) e' _).trans rfl

end One

/-! ## Specializing every bare taken unknown -/

section All

variable [DecidableEq S.Srt] {proc : S.Srt}

/-- **The first bare taken unknown of the soup sort.** -/
def firstBare {V : Type} (D : V → MetaArity S) (take : List (Term (signature S D) [] proc)) :
    Option {i : V // D i = ([], proc)} :=
  take.findSome? fun t => (bareOf t).bind fun i => if e : D i = ([], proc) then some ⟨i, e⟩ else none

/-- What `firstBare` finds is a bare taken unknown. -/
theorem firstBare_some {V : Type} {D : V → MetaArity S} {take : List (Term (signature S D) [] proc)}
    {i : {i : V // D i = ([], proc)}} (found : firstBare D take = some i) : ∃ t ∈ take, bareOf t = some i.1 := by
  obtain ⟨t, inside, bound⟩ := List.exists_of_findSome?_eq_some found
  refine ⟨t, inside, ?_⟩
  cases h : bareOf t with
  | none => rw [h] at bound; cases bound
  | some j =>
      rw [h, Option.bind_some] at bound
      split at bound
      · cases bound
        rfl
      · cases bound

/-- When `firstBare` finds nothing, no taken member is a bare unknown of the soup sort. -/
theorem firstBare_none {V : Type} {D : V → MetaArity S} {take : List (Term (signature S D) [] proc)}
    (none : firstBare D take = none) : ∀ t ∈ take, ∀ j, bareOf t = some j → D j ≠ ([], proc) := by
  intro t inside j bare e
  have nothing := List.findSome?_eq_none_iff.mp none t inside
  simp [bare, e] at nothing

variable (heads : List (S.Op proc))

/-- **The specializations of a reaction**, by fuel: at its first bare taken unknown of the soup sort, one reaction
for each former of `heads`, each specialized again; the reaction itself when it takes no bare unknown. -/
def specializeAll : ℕ → {V : Type} → [DecidableEq V] → (D : V → MetaArity S) →
    List (Term (signature S D) [] proc) → List (Term (signature S D) [] proc) → (V → String) →
      List (Reaction S proc)
  | 0, V, _, D, take, make, spelling => [⟨⟨V, D⟩, take, make, spelling⟩]
  | fuel + 1, V, _, D, take, make, spelling =>
      match firstBare D take with
      | none => [⟨⟨V, D⟩, take, make, spelling⟩]
      | some ⟨i, e⟩ => heads.flatMap fun o =>
          specializeAll fuel (freshArity D o) (take.map (instantiate (specializing D i e o)))
            (make.map (instantiate (specializing D i e o)))
            (Sum.elim spelling fun j => spelling i ++ "." ++ toString j.val)

/-! ### Every specialization is an instance -/

/-- **Every specialization is an instance of the reaction**: its members are the reaction's members at one
assignment. -/
theorem specializeAll_instance : ∀ (fuel : ℕ) {V : Type} [DecidableEq V] (D : V → MetaArity S)
    (take make : List (Term (signature S D) [] proc)) (spelling : V → String),
    ∀ x ∈ specializeAll heads fuel D take make spelling, ∃ σ : Assignment D x.frame.arity,
      x.take = take.map (instantiate σ) ∧ x.make = make.map (instantiate σ)
  | 0, V, _, D, take, make, spelling, x, inside => by
      rw [specializeAll, List.mem_singleton] at inside
      subst inside
      exact ⟨generator D, (List.map_congr_left fun t _ => instantiate_identity t).trans (List.map_id _) |>.symm,
        (List.map_congr_left fun t _ => instantiate_identity t).trans (List.map_id _) |>.symm⟩
  | fuel + 1, V, _, D, take, make, spelling, x, inside => by
      rw [specializeAll] at inside
      split at inside
      · rw [List.mem_singleton] at inside
        subst inside
        exact ⟨generator D, (List.map_congr_left fun t _ => instantiate_identity t).trans (List.map_id _) |>.symm,
          (List.map_congr_left fun t _ => instantiate_identity t).trans (List.map_id _) |>.symm⟩
      · rename_i i e _
        obtain ⟨o, -, inner⟩ := List.mem_flatMap.mp inside
        obtain ⟨σ, onTake, onMake⟩ := specializeAll_instance fuel _ _ _ _ x inner
        refine ⟨fun v => instantiate σ (specializing D i e o v), ?_, ?_⟩
        · rw [onTake, List.map_map]
          exact List.map_congr_left fun t _ => instantiate_comp _ σ t
        · rw [onMake, List.map_map]
          exact List.map_congr_left fun t _ => instantiate_comp _ σ t

/-! ## Reactions read at a frame of `Fin` unknowns -/

/-- **A reaction read at its frame**: its unknowns are `Fin size`, each with its arity. -/
structure ReadReaction (S : Signature) (proc : S.Srt) where
  size : ℕ
  arity : Fin size → MetaArity S
  take : List (Term (signature S arity) [] proc)
  make : List (Term (signature S arity) [] proc)
  spelling : Fin size → String

namespace ReadReaction

/-- **The reaction as read.** -/
def reaction (r : ReadReaction S proc) : Reaction S proc :=
  ⟨⟨Fin r.size, r.arity⟩, r.take, r.make, r.spelling⟩

/-- **Its specializations** at the formers of `heads`: one round for each taken member. -/
def specializations (heads : List (S.Op proc)) (r : ReadReaction S proc) : List (Reaction S proc) :=
  specializeAll heads r.take.length r.arity r.take r.make r.spelling

end ReadReaction

end All

#print axioms argsOfFn_argsGet
#print axioms instantiate_bare
#print axioms instantiate_specializing_bare
#print axioms instantiate_freshApplied
#print axioms bareOf_specializing_ne
#print axioms firstBare_some
#print axioms firstBare_none
#print axioms specializeAll_instance

end Mettapedia.GSLT.Compilation.Hosting.Soup
