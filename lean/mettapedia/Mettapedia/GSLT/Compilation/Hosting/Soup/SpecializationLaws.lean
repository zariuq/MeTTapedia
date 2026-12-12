module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Criteria
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Specialization

/-!
# What specializing a taken unknown keeps

Specializing every bare taken unknown at the formers of members (`specializeAll`) keeps a reaction's soup reactions
and makes every taken member headed.

* **Every instance whose taken members are members is an instance of a specialization**
  (`specializeAll_covers`), when every member is headed by a former of the list.
* **Every specialization is an instance of the reaction** (`specializeAll_instance`), so a reaction of soups by the
  specializations is one by the reactions (`Presentation.reacts_of_instances`), and a specialization of a determined
  reaction is determined (`Presentation.determines_of_instance`).
* **After as many rounds as bare taken members every taken member is headed** (`specializeAll_headed`), when every
  taken member is headed or a bare unknown of the soup sort and no former of the list is the bag or the unit.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {S : Signature}

/-- A count that drops at one element and rises at none. -/
theorem countP_lt_of_drop {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ a ∈ l, q a = true → p a = true) →
    (∃ a ∈ l, p a = true ∧ q a = false) → l.countP q < l.countP p
  | [], _, ⟨_, inside, _⟩ => absurd inside List.not_mem_nil
  | a :: l, below, ⟨b, inside, drops⟩ => by
      have tail : l.countP q ≤ l.countP p :=
        List.countP_mono_left fun c member => below c (List.mem_cons_of_mem _ member)
      have here := below a List.mem_cons_self
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp inside with rfl | later
      · have e₁ : (if p b = true then 1 else 0) = 1 := ite_eq_left drops.1
        have e₂ : (if q b = true then 1 else 0) = 0 := ite_eq_right (by simp [drops.2])
        omega
      · have rest := countP_lt_of_drop p q l (fun c member => below c (List.mem_cons_of_mem _ member))
          ⟨b, later, drops⟩
        by_cases hp : p a = true
        · have e₁ : (if p a = true then 1 else 0) = 1 := ite_eq_left hp
          by_cases hq : q a = true
          · have e₂ : (if q a = true then 1 else 0) = 1 := ite_eq_left hq
            omega
          · have e₂ : (if q a = true then 1 else 0) = 0 := ite_eq_right hq
            omega
        · have e₁ : (if p a = true then 1 else 0) = 0 := ite_eq_right hp
          have e₂ : (if q a = true then 1 else 0) = 0 := ite_eq_right fun hq => hp (here hq)
          omega

/-- An instance of a headed member is headed. -/
theorem BagFormer.Headed.instantiate {B : BagFormer S} {V W : Type} {D : V → MetaArity S} {D' : W → MetaArity S}
    {t : Term (signature S D) [] B.proc} (headed : B.Headed t) (σ : Assignment D D') :
    B.Headed (ContextualFamily.instantiate σ t) := by
  obtain ⟨o, args, rfl, notBag, notUnit⟩ := headed
  exact ⟨o, instantiateArgs σ args, by simp only [ContextualFamily.instantiate], notBag, notUnit⟩

section All

variable [DecidableEq S.Srt]

/-! ### Every instance whose taken members are members is an instance of a specialization -/

/-- **An instance whose taken members are members is an instance of a specialization**, when every member is headed
by a former of `heads`. -/
theorem specializeAll_covers (B : BagFormer S) (heads : List (S.Op B.proc))
    (complete : ∀ v : ClosedTerm S B.proc, B.IsMember v →
      ∃ o ∈ heads, ∃ args, v = Term.op (S := signature S (noUnknowns S)) (.inl o) args) :
    ∀ (fuel : ℕ) {V : Type} [DecidableEq V] (D : V → MetaArity S)
      (take make : List (Term (signature S D) [] B.proc)) (spelling : V → String)
      (h : Assignment D (noUnknowns S)), (∀ t ∈ take, B.IsMember (instantiate h t)) →
      ∃ x ∈ specializeAll heads fuel D take make spelling, ∃ h' : Grounding S x.frame,
        x.take.map (instantiate h') = take.map (instantiate h) ∧
          x.make.map (instantiate h') = make.map (instantiate h)
  | 0, V, _, D, take, make, spelling, h, _ => ⟨_, List.mem_singleton_self _, h, rfl, rfl⟩
  | fuel + 1, V, _, D, take, make, spelling, h, members => by
      rw [specializeAll]
      split
      · exact ⟨_, List.mem_singleton_self _, h, rfl, rfl⟩
      · rename_i i e found
        obtain ⟨t, inside, bare⟩ := firstBare_some found
        have member := members t inside
        rw [instantiate_bare t e bare] at member
        obtain ⟨o, headed, args, value⟩ := complete _ member
        let h₁ : Assignment (freshArity D o) (noUnknowns S) := fun
          | .inl v => h v
          | .inr j => argsGet args j
        have composed : (fun v => instantiate h₁ (specializing D i e o v)) = h := by
          funext v
          by_cases same : v = i
          · subst same
            rw [specializing_self, instantiate_toArity]
            have applied : instantiate h₁ (freshApplied D o) =
                fromArity (T := signature S (noUnknowns S)) (D v) e (h v) := by
              rw [instantiate_freshApplied, value]
              exact congrArg _ (argsOfFn_argsGet args)
            rw [applied, toArity_fromArity]
          · rw [specializing_ne D i e o same]
            exact instantiate_generator h₁ (.inl v)
        have members' : ∀ t' ∈ take.map (instantiate (specializing D i e o)), B.IsMember (instantiate h₁ t') := by
          intro t' inside'
          obtain ⟨t₀, inside₀, rfl⟩ := List.mem_map.mp inside'
          rw [instantiate_comp, composed]
          exact members t₀ inside₀
        obtain ⟨x, inner, h', onTake, onMake⟩ := specializeAll_covers B heads complete fuel _ _ _ _ h₁ members'
        refine ⟨x, List.mem_flatMap.mpr ⟨o, headed, inner⟩, h', ?_, ?_⟩
        · rw [onTake, List.map_map]
          refine List.map_congr_left fun t₀ _ => ?_
          simp only [Function.comp_apply]
          rw [instantiate_comp, composed]
        · rw [onMake, List.map_map]
          refine List.map_congr_left fun t₀ _ => ?_
          simp only [Function.comp_apply]
          rw [instantiate_comp, composed]

/-! ### After enough rounds every taken member is headed -/

/-- **After as many rounds as bare taken members, every taken member is headed**, when every taken member is headed
or a bare unknown of the soup sort, and no former of `heads` is the bag or the unit. -/
theorem specializeAll_headed (B : BagFormer S) (heads : List (S.Op B.proc))
    (notBagUnit : ∀ o ∈ heads, o ≠ B.bag ∧ o ≠ B.unit) :
    ∀ (fuel : ℕ) {V : Type} [DecidableEq V] (D : V → MetaArity S)
      (take make : List (Term (signature S D) [] B.proc)) (spelling : V → String),
      (∀ t ∈ take, B.Headed t ∨ ∃ i, bareOf t = some i ∧ D i = ([], B.proc)) →
      take.countP (fun t => (bareOf t).isSome) ≤ fuel →
      ∀ x ∈ specializeAll heads fuel D take make spelling, ∀ t ∈ x.take, B.Headed t
  | 0, V, _, D, take, make, spelling, shaped, counted, x, inside, t, taken => by
      rw [specializeAll, List.mem_singleton] at inside
      subst inside
      rcases shaped t taken with headed | ⟨i, bare, -⟩
      · exact headed
      · have none := List.countP_eq_zero.mp (Nat.le_zero.mp counted) t taken
        simp [bare] at none
  | fuel + 1, V, _, D, take, make, spelling, shaped, counted, x, inside, t, taken => by
      rw [specializeAll] at inside
      split at inside
      · rename_i nothing
        rw [List.mem_singleton] at inside
        subst inside
        rcases shaped t taken with headed | ⟨i, bare, e⟩
        · exact headed
        · exact absurd e (firstBare_none nothing t taken i bare)
      · rename_i i e found
        obtain ⟨o, headed, inner⟩ := List.mem_flatMap.mp inside
        have fresh : B.Headed (freshApplied D o) :=
          ⟨o, _, rfl, (notBagUnit o headed).1, (notBagUnit o headed).2⟩
        have shaped' : ∀ t' ∈ take.map (instantiate (specializing D i e o)),
            B.Headed t' ∨ ∃ v, bareOf t' = some v ∧ freshArity D o v = ([], B.proc) := by
          intro t' inside'
          obtain ⟨t₀, inside₀, rfl⟩ := List.mem_map.mp inside'
          rcases shaped t₀ inside₀ with headed₀ | ⟨v, bare, e'⟩
          · exact .inl (headed₀.instantiate _)
          · by_cases same : v = i
            · subst same
              rw [instantiate_specializing_bare D v e o t₀ bare]
              exact .inl fresh
            · exact .inr ⟨.inl v, bareOf_specializing_ne D i e o same t₀ e' bare, e'⟩
        have fewer : (take.map (instantiate (specializing D i e o))).countP (fun t => (bareOf t).isSome) ≤ fuel := by
          rw [List.countP_map]
          obtain ⟨t₀, inside₀, bare₀⟩ := firstBare_some found
          have drop := countP_lt_of_drop (fun t => (bareOf t).isSome)
            ((fun t => (bareOf t).isSome) ∘ instantiate (specializing D i e o)) take
            (fun t₁ inside₁ after => by
              rcases shaped t₁ inside₁ with ⟨o₁, args₁, rfl, -, -⟩ | ⟨v, bare, -⟩
              · simp [bareOf, ContextualFamily.instantiate] at after
              · simp [bare])
            ⟨t₀, inside₀, by simp [bare₀], by
              simp only [Function.comp_apply, instantiate_specializing_bare D i e o t₀ bare₀]
              rfl⟩
          omega
        exact specializeAll_headed B heads notBagUnit fuel _ _ _ _ shaped' fewer x inner t taken

end All

/-! ## Presentations whose reactions are instances -/

namespace Presentation

variable (P : Presentation S)

/-- **A reaction is determined when it is an instance of a determined reaction.** -/
theorem determines_of_instance {x y : Reaction S P.former.proc} (σ : Assignment x.frame.arity y.frame.arity)
    (onTake : y.take = x.take.map (instantiate σ)) (onMake : y.make = x.make.map (instantiate σ))
    (determined : P.Determines x) : P.Determines y := by
  intro h h' alike u inside
  rw [onMake] at inside
  obtain ⟨u₀, inside₀, rfl⟩ := List.mem_map.mp inside
  rw [instantiate_comp, instantiate_comp]
  refine determined (fun v => instantiate h (σ v)) (fun v => instantiate h' (σ v)) (fun t inTake => ?_) u₀ inside₀
  have similar := alike (instantiate σ t) (by rw [onTake]; exact List.mem_map_of_mem inTake)
  rwa [instantiate_comp, instantiate_comp] at similar

/-- **Instances react no more**: when every reaction of `ys` is an instance of a reaction of `P`, a reaction of soups
by `ys` is one by `P`. -/
theorem reacts_of_instances (ys : List (Reaction S P.former.proc))
    (instances : ∀ y ∈ ys, ∃ x ∈ P.reactions, ∃ σ : Assignment x.frame.arity y.frame.arity,
      y.take = x.take.map (instantiate σ) ∧ y.make = x.make.map (instantiate σ))
    {A A' : Multiset P.MemberClass} (reacts : (⟨P.former, ys, P.similarity⟩ : Presentation S).Reacts A A') :
    P.Reacts A A' := by
  obtain ⟨y, member, h, rest⟩ := reacts
  obtain ⟨x, inside, σ, onTake, onMake⟩ := instances y member
  have taken : (⟨P.former, ys, P.similarity⟩ : Presentation S).takenClasses y h =
      P.takenClasses x (fun v => instantiate h (σ v)) := by
    simp only [takenClasses, onTake, List.map_map]
    congr 1
    exact List.map_congr_left fun t _ => congrArg P.classOf (instantiate_comp σ h t)
  have made : (⟨P.former, ys, P.similarity⟩ : Presentation S).madeSoup y h =
      P.madeSoup x (fun v => instantiate h (σ v)) := by
    simp only [madeSoup, onMake, List.map_map]
    congr 1
    exact List.map_congr_left fun t _ => congrArg P.soup (instantiate_comp σ h t)
  rw [taken, made]
  exact .mk x inside _ rest

end Presentation

#print axioms specializeAll_covers
#print axioms specializeAll_headed
#print axioms Presentation.determines_of_instance
#print axioms Presentation.reacts_of_instances

end Mettapedia.GSLT.Compilation.Hosting.Soup
