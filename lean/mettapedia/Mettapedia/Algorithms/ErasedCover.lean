module

public import Mettapedia.Algorithms.ExhaustiveSearch

/-! Equality of executable cover outputs while changing the judgment
their certificates prove. An unfinished computation is still distinct
from a completed empty cover. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.ExhaustiveSearch

universe u

theorem project_bind {A B C D X Y : Type*} (view : A → X) (view' : B → X)
    (out : C → Y) (out' : D → Y) {before : Option A} {before' : Option B}
    {next : A → Option C} {next' : B → Option D}
    (same : before.map view = before'.map view')
    (continues : ∀ a b, view a = view' b → (next a).map out = (next' b).map out') :
    (before.bind next).map out = (before'.bind next').map out' := by
  cases before <;> cases before' <;> simp only [Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq] at same
  · rfl
  · exact continues _ _ same

namespace Cover

abbrev Erases {A : Type*} {P Q : A → Prop} (first : Option (Cover P)) (second : Option (Cover Q)) : Prop :=
  first.map Cover.values = second.map Cover.values

theorem Erases.bind {A B : Type*} {P Q : A → Prop} {R S : B → Prop}
    {first : Option (Cover P)} {second : Option (Cover Q)} (same : Erases first second)
    {next : Cover P → Option (Cover R)} {next' : Cover Q → Option (Cover S)}
    (continues : ∀ a b, a.values = b.values → Erases (next a) (next' b)) :
    Erases (first.bind next) (second.bind next') :=
  project_bind Cover.values Cover.values Cover.values Cover.values same continues

theorem Erases.project {A B : Type u} {P Q : A → Prop} {R S : B → Prop}
    {first : Option (Cover P)} {second : Option (Cover Q)} (same : Erases first second)
    {f : Cover P → Cover R} {g : Cover Q → Cover S}
    (view : ∀ a b, a.values = b.values → (f a).values = (g b).values) :
    Erases (do let a ← first; return f a) (do let b ← second; return g b) := by
  apply project_bind Cover.values Cover.values Cover.values Cover.values same
  intro a b equal
  exact congrArg some (view a b equal)

theorem Erases.transport {A : Type*} {P Q R S : A → Prop} {first : Option (Cover P)} {second : Option (Cover Q)}
    (same : Erases first second) (firstLaw : ∀ a, P a ↔ R a) (secondLaw : ∀ a, Q a ↔ S a) :
    Erases (first.map (fun cover => cover.transport firstLaw)) (second.map (fun cover => cover.transport secondLaw)) := by
  simp only [Erases, Option.map_map, Function.comp_def, Cover.transport]
  exact same

theorem Erases.map {A B : Type*} {P Q : A → Prop} {first : Option (Cover P)} {second : Option (Cover Q)}
    (same : Erases first second) (f : A → B) : Erases (first.map (fun cover => cover.map f)) (second.map (fun cover => cover.map f)) := by
  simpa only [Erases, Option.map_map, Function.comp_def, Cover.map] using congrArg (Option.map (List.map f)) same

theorem collect_erases {A B : Type*} {P Q : A → B → Prop}
    {next : ∀ a, Option (Cover (P a))} {next' : ∀ a, Option (Cover (Q a))}
    (each : ∀ a, Erases (next a) (next' a)) (inputs : List A) :
    Erases (collect next inputs) (collect next' inputs) := by
  induction inputs with
  | nil => rfl
  | cons item rest ih =>
    have heads := each item
    cases a : next item <;> cases b : next' item <;> simp only [Erases, a, b, Option.map_some,
      Option.map_none, Option.some.injEq, reduceCtorEq] at heads
    · simp only [collect, a, b, Erases, Option.map_none]
    · rename_i first second
      cases c : collect next rest <;> cases d : collect next' rest <;> simp only [Erases, c, d, Option.map_some,
        Option.map_none, Option.some.injEq, reduceCtorEq] at ih
      · simp only [collect, a, b, c, d, Erases, Option.map_none]
      · simp only [collect, a, b, c, d, Erases, Option.map_some, heads, ih]

theorem bindChecked_erases {A B : Type*} {P Q : A → Prop} {R S : A → B → Prop}
    (first : Cover P) (second : Cover Q) (same : first.values = second.values)
    {next : ∀ a, Option (Cover (R a))} {next' : ∀ a, Option (Cover (S a))}
    (each : ∀ a, Erases (next a) (next' a)) :
    Erases (first.bindChecked next) (second.bindChecked next') := by
  unfold bindChecked
  apply Erases.transport
  rw [same]
  exact collect_erases each second.values

end Cover

end Mettapedia.Algorithms.ExhaustiveSearch
