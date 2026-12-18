module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference

/-!
# Explicit sort arguments are rigid

An occurrence can have explicit arguments even when the ordinary
constructor and its result would leave a parameter undetermined. Every
solution assigns those arguments to the indicated use, in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference

open Parametric Parametric.Unification
open ParametricDecode (Declarations Rule InstanceAt)

variable {H : Sorts} {V : Type}

/-- The written application is satisfied in this interpretation. -/
def Respects (σ : Assignment H V) (p : Problem H V) (a : InstanceAt (Ty H V)) : Prop :=
  ∃ op, (p.operations.reverse.filter (·.label == a.head))[a.occurrence]? = some op ∧
    op.arguments.map (fun x => apply σ x.2) = a.arguments.map rigid

private def pairs (xs : List (String × Open H V)) (ts : List (Ty H V)) : Check H V Unit := do
  for x in xs, t in ts do require x.2 (rigid t)

private theorem pairs_solved {xs : List (String × Open H V)} {ts : List (Ty H V)}
    {p q : Problem H V} {σ : Assignment H V} (same : xs.length = ts.length)
    (run : (pairs xs ts).run p = .ok ((),q)) (ok : Solves σ q.constraints) :
    q.operations = p.operations ∧ Solves σ p.constraints ∧
      xs.map (fun x => apply σ x.2) = ts.map rigid := by
  induction xs generalizing ts p with
  | nil =>
    cases ts with
    | nil =>
      change Except.ok ((),p) = _ at run
      cases run
      exact ⟨rfl,ok,rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      let next := {p with constraints := (x.2,rigid t) :: p.constraints}
      rw [pairs,List.forIn_cons] at run
      change (pairs xs ts).run next = _ at run
      obtain ⟨unchanged, solved, remaining⟩ := ih (Nat.succ.inj same) run
      have head : apply σ x.2 = apply σ (rigid t) := solved _ (.head _)
      refine ⟨unchanged,fun i hi => solved i (.tail _ hi),?_⟩
      simp only [List.map_cons,remaining,head,apply_rigid]

private theorem specialize_solved {a : InstanceAt (Ty H V)}
    {p q : Problem H V} {σ : Assignment H V}
    (run : (specialize a).run p = .ok ((),q)) (ok : Solves σ q.constraints) :
    q.operations = p.operations ∧ Solves σ p.constraints ∧ Respects σ q a := by
  rw [specialize,StateT.run_bind,StateT.run_get,pure_bind] at run
  simp only at run
  cases h : (p.operations.reverse.filter (·.label == a.head))[a.occurrence]? with
  | none => rw [h] at run; contradiction
  | some op =>
    rw [h] at run
    simp only at run
    split at run
    · rename_i same
      obtain ⟨unchanged,solved,args⟩ := pairs_solved same run ok
      refine ⟨unchanged,solved,op,?_,args⟩
      rw [unchanged]
      exact h
    · contradiction

private def written (xs : List (InstanceAt (Ty H V))) : Check H V Unit := do
  for a in xs do specialize a

private theorem written_solved {xs : List (InstanceAt (Ty H V))}
    {p q : Problem H V} {σ : Assignment H V}
    (run : (written xs).run p = .ok ((),q)) (ok : Solves σ q.constraints) :
    q.operations = p.operations ∧ Solves σ p.constraints ∧ ∀ a ∈ xs, Respects σ q a := by
  induction xs generalizing p with
  | nil =>
    change Except.ok ((),p) = _ at run
    cases run
    exact ⟨rfl,ok,by simp⟩
  | cons a xs ih =>
    simp only [written,List.forIn_cons,bind_assoc,pure_bind] at run
    rw [StateT.run_bind] at run
    cases h : (specialize a).run p with
    | error msg => rw [h] at run; contradiction
    | ok pair =>
      obtain ⟨⟨⟩,s⟩ := pair
      rw [h] at run
      have tail : (written xs).run s = .ok ((),q) := run
      obtain ⟨u,v,w⟩ := ih tail
      obtain ⟨left,solved,head⟩ := specialize_solved h v
      refine ⟨u.trans left,solved,?_⟩
      intro b member
      rcases List.mem_cons.mp member with rfl | rest
      · unfold Respects
        rw [u]
        exact head
      · exact w _ rest

private theorem separate (d : Declarations H) (r : Rule (Ty H V)) :
    collect d r =
      (do
        let action := (do initial d r; written r.instances : Check H V Unit)
        let (_,p) ← action.run {tails := r.tails}
        unless p.tails.consumed do throw "unused collection remainder"
        return {p with constraints := p.openingEquations ++ p.constraints}) := by
  rfl

theorem collect_explicit {d : Declarations H} {r : Rule (Ty H V)} {p : Problem H V}
    {σ : Assignment H V} (read : collect d r = .ok p) (ok : Solves σ p.constraints) :
    ∀ a ∈ r.instances, Respects σ p a := by
  rw [separate] at read
  simp only [StateT.run_bind] at read
  cases hi : (initial d r).run {tails := r.tails} with
  | error msg => rw [hi] at read; contradiction
  | ok pair =>
    obtain ⟨⟨⟩,s⟩ := pair
    rw [hi] at read
    simp only [bind,Except.bind] at read
    cases hw : (written r.instances).run s with
    | error msg => rw [hw] at read; contradiction
    | ok pair =>
      obtain ⟨⟨⟩,q⟩ := pair
      rw [hw] at read
      simp only at read
      split at read
      · obtain rfl := Except.ok.inj read
        have before : Solves σ q.constraints := fun x hx => ok x (List.mem_append_right _ hx)
        exact (written_solved hw before).2.2
      · contradiction

theorem opened_sorts [DecidableEq V] {d : Declarations H} {r : Rule (Ty H V)}
    {where_ : Position} {p : Problem H V} {σ : Assignment H V}
    (read : constraints d r where_ = .ok p) (ok : Solves σ p.constraints) :
    Solves σ p.openingEquations := by
  unfold constraints at read
  cases h : collect d r with
  | error msg => rw [h] at read; contradiction
  | ok q =>
    rw [h] at read
    have same : q.atPosition where_ = p := Except.ok.inj read
    subst p
    have restricted : Solves σ q.constraints :=
      fun x hx => ok x (List.mem_append_right _ hx)
    rw [separate] at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · split at h
      · obtain rfl := Except.ok.inj h
        exact fun x hx => restricted x (List.mem_append_left _ hx)
      · contradiction

/-- A supplied argument checks against the corresponding source
binder in every solution, including under an ambient telescope. -/
theorem opening_at [DecidableEq V] {d : Declarations H} {r : Rule (Ty H V)}
    {where_ : Position} {p : Problem H V} {σ : Assignment H V}
    (read : constraints d r where_ = .ok p) (ok : Solves σ p.constraints)
    {x : String} {actual declared : List (Open H V)}
    (arg : (x,actual) ∈ p.openings) (site : (x,declared) ∈ p.objectScopes)
    (long : actual.length ≤ declared.length) :
    Solves σ (actual.reverse.zip declared.reverse) :=
  fun pair mem => opened_sorts read ok pair (Problem.opening_at arg site long mem)

/-- Rigidity holds for every solution, including an independently
supplied one. It does not depend on the proposal or on uniqueness. -/
theorem explicit_sorts [DecidableEq V] {d : Declarations H} {r : Rule (Ty H V)}
    {where_ : Position} {p : Problem H V} {σ : Assignment H V}
    (read : constraints d r where_ = .ok p) (ok : Solves σ p.constraints) :
    ∀ a ∈ r.instances, Respects σ p a := by
  unfold constraints at read
  cases h : collect d r with
  | error msg => rw [h] at read; contradiction
  | ok q =>
    rw [h] at read
    have same : q.atPosition where_ = p := Except.ok.inj read
    subst p
    have restricted : Solves σ q.constraints :=
      fun x hx => ok x (List.mem_append_right _ hx)
    have all := collect_explicit h restricted
    exact all

/-- An annotation can be read straight back from a solution. The
arguments are the original sort trees, including their free parameters. -/
theorem Respects.readback {p : Problem H V} {σ : Assignment H V}
    {a : InstanceAt (Ty H V)} (ok : Respects σ p a) :
    ∃ op, (p.operations.reverse.filter (·.label == a.head))[a.occurrence]? = some op ∧
      op.arguments.mapM (fun x => close? (apply σ x.2)) = some a.arguments := by
  obtain ⟨op,atSite,eq⟩ := ok
  refine ⟨op,atSite,?_⟩
  generalize op.arguments = xs, a.arguments = ts at eq ⊢
  induction xs generalizing ts with
  | nil => cases ts <;> simp_all
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨same,tail⟩ := List.cons.inj eq
      have head := (close?_iff _ _).mpr same
      simp [List.mapM_cons,head,ih ts tail]

/-- Conflicting arguments on one occurrence force an inconsistent
problem. Different occurrences of the same symbol remain independent. -/
theorem conflicting_arguments [DecidableEq V] {d : Declarations H} {r : Rule (Ty H V)}
    {where_ : Position} {p : Problem H V} (read : constraints d r where_ = .ok p)
    {a b} (one : a ∈ r.instances) (two : b ∈ r.instances)
    (label : a.head = b.head) (same : a.occurrence = b.occurrence)
    (different : a.arguments ≠ b.arguments) : p.resolve = .inconsistent := by
  apply (inconsistent_iff _).mpr
  rintro ⟨σ,solution⟩
  obtain ⟨x,orig,h⟩ := (explicit_sorts read solution a one).readback
  obtain ⟨y,other,k⟩ := (explicit_sorts read solution b two).readback
  rw [label,same] at orig
  obtain rfl := Option.some.inj (orig.symm.trans other)
  exact different (Option.some.inj (h.symm.trans k))

end Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference.opening_at
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference.explicit_sorts

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference.conflicting_arguments
