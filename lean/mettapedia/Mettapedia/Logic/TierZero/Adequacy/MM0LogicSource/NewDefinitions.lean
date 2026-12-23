module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Agreement
public import Mettapedia.Languages.MM0.Kernel.ConversionSteps

/-!
# Expressions without a newly defined term

Let `T` be a table, and `T'` the table with a definition `def f (x₁ …): s = t` that MM0 admits after it
(`Definitional`).

* `Definitional.said_without`: every expression over `T'` converts to one over `T`, in a context with further dummy
  variables. Of the variables that were there before, the new expression mentions only those that the old one mentions.
* `ArgsSaidWithout.instances`: the instances of an expression with two lists of arguments, where the second says
  without `f` what the first says, convert into each other.
* `Definitional.admissible`: if the first list is admissible for a theorem of `T`, so is the second.

`Developments` concludes from this that the definition adds nothing.

A term of MM0 has arguments below binders, and its definition may have dummy variables. The general theorem on
definitions of a page (`JudgmentsWithProofs/Definitions.lean`) is about names whose arguments are not below binders.
So it does not apply here, and the proof is about the expressions of the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal)

/-! ## Lemmas on expressions and conversion -/

section
variable {signature : TermSignature} {definitions : Definition.Signature} {c : Context}

/-- Conversion of arguments, by their places. -/
theorem convertsArgs_iff {as as' : List Preterm} {bs : Context} : ConvertsArgs signature definitions c as as' bs ↔
    as.length = bs.length ∧ as'.length = bs.length ∧ ∀ (u : Nat) (a a' : Preterm) (b : Binder), as[u]? = some a →
      as'[u]? = some a' → bs[u]? = some b →
        FitsBinder signature c a b ∧ FitsBinder signature c a' b ∧ Converts signature definitions c a a' b.sort := by
  induction bs generalizing as as' with
  | nil => exact ⟨fun h => by cases h; simp, fun h => by
      obtain ⟨len, len', _⟩ := h
      rw [List.length_eq_zero_iff.mp len, List.length_eq_zero_iff.mp len']
      exact .nil⟩
  | cons b bs ih =>
    constructor
    · intro h
      cases h with
      | cons fit fit' same rest =>
        obtain ⟨len, len', each⟩ := ih.mp rest
        refine ⟨by simp [len], by simp [len'], fun u a a' b ha ha' hb => ?_⟩
        cases u with
        | zero => cases ha; cases ha'; cases hb; exact ⟨fit, fit', same⟩
        | succ u => exact each u a a' b ha ha' hb
    · rintro ⟨len, len', each⟩
      match as, as', len, len' with
      | a :: as, a' :: as', len, len' =>
        obtain ⟨fit, fit', same⟩ := each 0 a a' b rfl rfl rfl
        exact .cons fit fit' same (ih.mpr ⟨by simpa using len, by simpa using len', fun u => each (u + 1)⟩)

/-- A variable of a substituted expression is a variable of what is substituted. -/
theorem hasVar_of_substitutes {σ : Substitution} {z : Nat} {e e' : Preterm} (h : Substitutes σ e e')
    (occurs : HasVar c z e') : ∃ u v, σ u = some v ∧ HasVar c z v := by
  induction h with
  | var found => exact ⟨_, _, found, occurs⟩
  | term => cases occurs
  | app _ _ hg ha => cases occurs with
    | function occurs => exact hg occurs
    | argument occurs => exact ha occurs

/-- New variables at the end of the context are fresh for arguments that are typed without them. -/
theorem fresh_for (inside : Inside c) {as : List Preterm} {bs : Context}
    (fits : List.Forall₂ (FitsBinder signature c) as bs)
    (ds : List Nat) : Definition.FreshDummies (c ++ ds.map .bound) as ds (List.range' c.length ds.length) := by
  have ext : Extended (fun _ => True) c (c ++ ds.map .bound) := .of_sorts fun _ _ => trivial
  refine fresh_dummies inside _ _ _ _ (fun j hj => ?_) fun a ha => ?_
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem hj]
    rfl
  · obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨b, _, fit⟩ := forall₂_left fits hu
    have typed := FitsBinder.typed fit
    exact ⟨(ext.typed typed).support_exists, fun z hz occurs =>
      not_hasVar_outside inside typed hz ((ext.hasVar_iff typed z).mp occurs)⟩

/-- The value of a term does not depend on the declaration of a term that no definition mentions. -/
theorem symbolValue_older {signature' : TermSignature} {f : Nat} (same : ∀ g, g ≠ f → signature' g = signature g) :
    ∀ {defs : List (Nat × Definition.Body)}, (∀ p ∈ defs, SymbolsWithin (· ≠ f) p.2.expression) → ∀ g, g ≠ f →
      symbolValue signature' defs g = symbolValue signature defs g
  | [], _, g, ne => funext fun cs => by simp only [symbolValue, argumentsOf, same g ne]
  | (h, b) :: older, without, g, ne => funext fun cs => by
    have ih := symbolValue_older same fun p hp => without p (List.mem_cons_of_mem _ hp)
    simp only [symbolValue]
    split
    · rw [eval_symbols ih (without _ (List.mem_cons_self ..)), argumentsOf, argumentsOf, same g ne]
    · exact congrFun (ih g ne) cs
end

/-! ## Two tables -/

/-- **The table `T'` is `T` with a definition that MM0 admits.** Both satisfy what is used of a table. -/
structure Definitional (T T' : Kernel.Theory) (f : Nat) (d : TermDecl) (body : Definition.Body) : Prop where
  step : Theory.Step T (.definition f d body) T'
  wellFormed : T.WellFormed
  sound : Sound T
  sound' : Sound T'

namespace Definitional
variable {T T' : Kernel.Theory} {f : Nat} {d : TermDecl} {body : Definition.Body} (new : Definitional T T' f d body)
  {c : Context} {e : Preterm} {s : Nat}
include new

theorem fresh : T.termSignature f = none := by
  cases new.step with
  | intro authorized => cases authorized with
    | definition h _ _ _ => exact h

theorem known : T'.termSignature f = some d := by
  cases new.step
  simp [Theory.termSignature, Admission.insert]

theorem defined : T'.definitions.lookup f = some body := by
  cases new.step
  simp [Admission.insert]

theorem same (g : Nat) (ne : g ≠ f) : T'.termSignature g = T.termSignature g := by
  cases new.step
  simp [Theory.termSignature, Admission.insert, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]

theorem without : ∀ p ∈ T'.definitions, SymbolsWithin (· ≠ f) p.2.expression := by
  have layered := new.sound'.defined.layered
  cases new.step
  cases layered with
  | cons _ h => exact h

/-- An expression over the old table is one over the new table without the new term. -/
theorem typed_iff : HasType T.termSignature c e [] s ↔ HasType T'.termSignature c e [] s ∧ SymbolsWithin (· ≠ f) e :=
  ⟨fun h => ⟨h.extendSignature new.step.extends.terms, h.symbols_ne new.fresh⟩,
    fun h => h.1.restrictSignature (fun g ne => (new.same g ne).symm) h.2⟩

/-- An expression without the new term has the same value over both tables. -/
theorem value (κ : Nat → Closure) (h : SymbolsWithin (· ≠ f) e) :
    eval (symbolValue T'.termSignature T'.definitions) κ e [] =
      eval (symbolValue T.termSignature T.definitions) κ e [] := by
  have without := new.without
  have same := new.same
  cases new.step
  refine eval_symbols (fun g ne => ?_) h []
  refine (funext fun cs => ?_ : _ = symbolValue _ T.definitions g).trans
    (symbolValue_older same (fun p hp => without p (List.mem_cons_of_mem _ hp)) g ne)
  exact ite_eq_right ne
end Definitional

/-! ## Expressions without the new term -/

/-- **The expression `e₀` says without the term `f` what `e` says**: `e` converts to `e₀`, the term `f` does not occur
in `e₀`, and of the first `n` variables only those occur in `e₀` that occur in `e`. -/
structure SaidWithout (T' : Kernel.Theory) (f n : Nat) (c : Context) (e e₀ : Preterm) (s : Nat) : Prop where
  converts : Converts T'.termSignature T'.definitionSignature c e e₀ s
  without : SymbolsWithin (· ≠ f) e₀
  uses : ∀ z < n, HasVar c z e₀ → HasVar c z e

/-- The arguments `as₀` say without the term `f` what the arguments `as` say, and at the bound places they are the
same. -/
structure ArgsSaidWithout (T' : Kernel.Theory) (f n : Nat) (c : Context) (as as₀ : List Preterm) (bs : Context) :
    Prop where
  length : as.length = bs.length
  length' : as₀.length = bs.length
  each : ∀ (u : Nat) (a a₀ : Preterm) (b : Binder), as[u]? = some a → as₀[u]? = some a₀ → bs[u]? = some b →
    FitsBinder T'.termSignature c a b ∧ FitsBinder T'.termSignature c a₀ b ∧ SaidWithout T' f n c a a₀ b.sort
  bound : ∀ (u s : Nat) (a a₀ : Preterm), as[u]? = some a → as₀[u]? = some a₀ → bs[u]? = some (.bound s) → a₀ = a

section
variable {T' : Kernel.Theory} {f n : Nat} {c c' : Context} {allowed : Nat → Prop} {e e₀ : Preterm} {s : Nat}
  {as as₀ : List Preterm} {bs : Context}

theorem SaidWithout.extended (more : Extended allowed c c') (h : SaidWithout T' f n c e e₀ s) :
    SaidWithout T' f n c' e e₀ s where
  converts := more.converts h.converts
  without := h.without
  uses z hz occurs := (more.hasVar_iff h.converts.typed.1 z).mpr
    (h.uses z hz ((more.hasVar_iff h.converts.typed.2 z).mp occurs))

theorem ArgsSaidWithout.converts (h : ArgsSaidWithout T' f n c as as₀ bs) :
    ConvertsArgs T'.termSignature T'.definitionSignature c as as₀ bs :=
  convertsArgs_iff.mpr ⟨h.length, h.length', fun u a a₀ b ha ha₀ hb =>
    (h.each u a a₀ b ha ha₀ hb).imp_right fun h => h.imp_right SaidWithout.converts⟩

theorem ArgsSaidWithout.at (h : ArgsSaidWithout T' f n c as as₀ bs) {a₀ : Preterm} (member : a₀ ∈ as₀) :
    ∃ a ∈ as, ∃ s, SaidWithout T' f n c a a₀ s := by
  obtain ⟨u, ha₀⟩ := List.mem_iff_getElem?.mp member
  have inside := (List.getElem?_eq_some_iff.mp ha₀).1
  have ha : as[u]? = some (as[u]'(by rw [h.length, ← h.length']; exact inside)) := List.getElem?_eq_getElem _
  have hb : bs[u]? = some (bs[u]'(by rw [← h.length']; exact inside)) := List.getElem?_eq_getElem _
  exact ⟨_, List.mem_of_getElem? ha, _, (h.each u _ a₀ _ ha ha₀ hb).2.2⟩

/-- Arguments are unfolded one after the other. -/
theorem args_said_without {c₀ c₁ : Context} (ext : Extended allowed c₀ c₁)
    (fits : List.Forall₂ (FitsBinder T'.termSignature c₀) as bs)
    (given : ∀ (u : Nat) (a : Preterm) (s : Nat) (deps : Finset Nat), as[u]? = some a →
      bs[u]? = some (.regular s deps) →
      ∀ c, Extended allowed c₀ c → ∃ c', Extended allowed c c' ∧ ∃ a₀, SaidWithout T' f n c' a a₀ s) :
    ∃ c₂, Extended allowed c₁ c₂ ∧ ∃ as₀, ArgsSaidWithout T' f n c₂ as as₀ bs := by
  obtain ⟨c₂, more, E, each⟩ := extend_all (allowed := allowed)
    (P := fun u c g => ∀ a b, as[u]? = some a → bs[u]? = some b → FitsBinder T'.termSignature c a b ∧
      FitsBinder T'.termSignature c g b ∧ SaidWithout T' f n c a g b.sort ∧ ∀ s, b = .bound s → g = a)
    (fun u c c' g more h a b ha hb => (h a b ha hb).imp more.fits fun h => h.imp more.fits fun h =>
      h.imp_left (SaidWithout.extended more))
    (List.range as.length) c₁ fun u hu c more => by
      obtain ⟨b, hb, fit⟩ := forall₂_left fits (List.getElem?_eq_getElem (List.mem_range.mp hu))
      have ha := List.getElem?_eq_getElem (List.mem_range.mp hu)
      generalize as[u]'(List.mem_range.mp hu) = a at ha fit
      have known : ∀ a' b', as[u]? = some a' → bs[u]? = some b' → a' = a ∧ b' = b := fun a' b' ha' hb' =>
        ⟨Option.some.inj (ha'.symm.trans ha), Option.some.inj (hb'.symm.trans hb)⟩
      cases fit with
      | @bound x s found =>
        refine ⟨c, .refl c, .var x, fun a' b' ha' hb' => ?_⟩
        obtain ⟨rfl, rfl⟩ := known a' b' ha' hb'
        have found := (ext.trans more).at found
        exact ⟨.bound found, .bound found, ⟨.refl (.var found), trivial, fun _ _ h => h⟩, fun _ _ => rfl⟩
      | @regular _ s deps typed =>
        obtain ⟨c', more', a₀, unfolds⟩ := given u a s deps ha hb c (ext.trans more)
        refine ⟨c', more', a₀, fun a' b' ha' hb' => ?_⟩
        obtain ⟨rfl, rfl⟩ := known a' b' ha' hb'
        exact ⟨.regular (((ext.trans more).trans more').typed typed), .regular unfolds.converts.typed.2, unfolds,
          fun _ impossible => nomatch impossible⟩
  have at_u : ∀ u a₀, ((List.range as.length).map E)[u]? = some a₀ → u ∈ List.range as.length ∧ E u = a₀ :=
      fun u a₀ h => by
    obtain ⟨v, hv, eq⟩ := List.getElem?_map .. ▸ h |> Option.map_eq_some_iff.mp
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    simp only [List.getElem_range] at eq
    exact ⟨List.mem_range.mpr (by simpa using inside), eq⟩
  refine ⟨c₂, more, (List.range as.length).map E, fits.length_eq, by simp [fits.length_eq],
    fun u a a₀ b ha ha₀ hb => ?_,
    fun u s a a₀ ha ha₀ hb => ?_⟩
  · obtain ⟨hu, rfl⟩ := at_u u a₀ ha₀
    have ⟨fit, fit', unfolds, _⟩ := each u hu a b ha hb
    exact ⟨fit, fit', unfolds⟩
  · obtain ⟨hu, rfl⟩ := at_u u a₀ ha₀
    exact (each u hu a _ ha hb).2.2.2 s rfl
end

section
variable {T T' : Kernel.Theory} {f : Nat} {d : TermDecl} {body : Definition.Body} (new : Definitional T T' f d body)
include new

/-- An application of the new term to arguments without it is unfolded, with new dummy variables. -/
theorem Definitional.application_said_without {n : Nat} {c : Context} (inside : Inside c) (le : n ≤ c.length)
    {as : List Preterm}
    (fits : List.Forall₂ (FitsBinder T'.termSignature c) as d.arguments) (without : ∀ a ∈ as, SymbolsWithin (· ≠ f) a) :
    ∃ c', Extended (DummyAllowedVal T) c c' ∧ ∃ e, SaidWithout T' f n c' (applyArgs (.term f) as) e d.resultSort := by
  have ext : Extended (DummyAllowedVal T) c (c ++ body.dummies.map .bound) := .of_sorts fun s hs => by
    have allowed := new.sound'.dummies f body new.defined s hs
    cases new.step
    exact allowed
  obtain ⟨d', known, typed, _⟩ := new.sound'.defined.body new.defined
  obtain rfl := Option.some.inj (new.known.symm.trans known)
  obtain ⟨result, unfolded, typed'⟩ := Definition.unfold_typed_total (definitions := fun i => T'.definitions.lookup i)
    known new.defined (ext.allFit fits) (fresh_for inside fits body.dummies) typed
  have unfolded := (Definition.unfold_eq_some_iff _ _ _ _ _ _ _).mp unfolded
  refine ⟨_, ext, result, .unfold known unfolded typed', ?_, fun z hz occurs => ?_⟩ <;>
    obtain ⟨_, found, _, _, substituted⟩ := unfolded <;> obtain rfl := Option.some.inj (new.defined.symm.trans found)
  · exact symbolsWithin_substitutes substituted (new.without _ (lookup_mem new.defined))
      (symbolsWithin_images without _)
  · obtain ⟨u, v, image, occurs⟩ := hasVar_of_substitutes substituted occurs
    rcases List.mem_append.mp (List.mem_of_getElem? image) with member | member
    · exact (hasVar_applyArgs_iff _ _ _ _).mpr (.inr ⟨v, member, occurs⟩)
    · obtain ⟨i, place, rfl⟩ := List.mem_map.mp member
      have outside := (List.mem_range'_1.mp place).1
      cases occurs with
      | bound _ => omega
      | regular other _ =>
        obtain ⟨_, impossible, _⟩ := ext.new other outside
        cases impossible

/-- **Every expression can be said without the new term**, in a context with further dummy variables. -/
theorem Definitional.said_without {c : Context} (inside : Inside c) {e : Preterm} {s : Nat}
    (typed : HasType T'.termSignature c e [] s) : ∀ c₁, Extended (DummyAllowedVal T) c c₁ →
      ∃ c₂, Extended (DummyAllowedVal T) c₁ c₂ ∧ ∃ e₀, SaidWithout T' f c.length c₂ e e₀ s := by
  refine typed_induction (motive := fun e s => ∀ c₁, Extended (DummyAllowedVal T) c c₁ →
      ∃ c₂, Extended (DummyAllowedVal T) c₁ c₂ ∧ ∃ e₀, SaidWithout T' f c.length c₂ e e₀ s)
    (fun x b known c₁ ext => ⟨c₁, .refl _, .var x, .refl (.var (ext.at known)), trivial, fun _ _ h => h⟩)
    (fun g dg as known fits given c₁ ext => ?_) typed
  obtain ⟨c₂, more, as₀, h⟩ := args_said_without ext fits given
  have without : ∀ a ∈ as₀, SymbolsWithin (· ≠ f) a := fun a ha =>
    (h.at ha).elim fun _ h => h.2.elim fun _ h => h.without
  have uses : ∀ z < c.length, HasVar c₂ z (applyArgs (.term g) as₀) → HasVar c₂ z (applyArgs (.term g) as) := by
    intro z hz occurs
    rcases (hasVar_applyArgs_iff _ _ _ _).mp occurs with impossible | ⟨a₀, ha₀, occurs⟩
    · cases impossible
    · obtain ⟨a, ha, _, unfolds⟩ := h.at ha₀
      exact (hasVar_applyArgs_iff _ _ _ _).mpr (.inr ⟨a, ha, unfolds.uses z hz occurs⟩)
  have same := Converts.congruence known h.converts
  by_cases this : g = f
  · subst this
    obtain rfl := Option.some.inj (new.known.symm.trans known)
    obtain ⟨c₃, more', e, unfolds⟩ := new.application_said_without (n := c.length) ((ext.trans more).inside inside)
      (ext.trans more).length_le h.converts.fits.2 without
    exact ⟨c₃, more.trans more', e, .trans (more'.converts same) unfolds.converts, unfolds.without, fun z hz occurs =>
      (more'.hasVar_iff same.typed.1 z).mpr
        (uses z hz ((more'.hasVar_iff same.typed.2 z).mp (unfolds.uses z hz occurs)))⟩
  · exact ⟨c₂, more, _, same, (symbolsWithin_applyArgs _ _ _).mpr ⟨this, without⟩, uses⟩
end

/-! ## Instances of a theorem -/

section
variable {T T' : Kernel.Theory} {f n : Nat} {d : TermDecl} {body : Definition.Body} {c c' formal : Context}
  {allowed : Nat → Prop} {as as₀ : List Preterm}

theorem ArgsSaidWithout.without (h : ArgsSaidWithout T' f n c as as₀ formal) : ∀ a ∈ as₀, SymbolsWithin (· ≠ f) a :=
  fun _ member => (h.at member).elim fun _ h => h.2.elim fun _ h => h.without

/-- Instances of an expression with arguments that say the same convert into each other. -/
theorem ArgsSaidWithout.instances (h : ArgsSaidWithout T' f n c as as₀ formal) {e : Preterm} {s : Nat}
    (typed : HasType T'.termSignature formal e [] s) {e' e₀ : Preterm} (sub : Substitutes (Substitution.ofList as) e e')
    (sub₀ : Substitutes (Substitution.ofList as₀) e e₀) :
    Converts T'.termSignature T'.definitionSignature c e' e₀ s := by
  refine typed_induction (motive := fun e s => ∀ e' e₀, Substitutes (Substitution.ofList as) e e' →
      Substitutes (Substitution.ofList as₀) e e₀ → Converts T'.termSignature T'.definitionSignature c e' e₀ s)
    (fun x b known e' e₀ sub sub₀ => ?_) (fun g dg xs known fits ih e' e₀ sub sub₀ => ?_) typed e' e₀ sub sub₀
  · cases sub with
    | var found => cases sub₀ with
      | var found₀ => exact (h.each x _ _ b found found₀ known).2.2.converts
  · obtain ⟨_, ys, rfl, head, images⟩ := (substitutes_applyArgs_iff _ _ _ _).mp sub
    obtain ⟨_, ys₀, rfl, head₀, images₀⟩ := (substitutes_applyArgs_iff _ _ _ _).mp sub₀
    cases head
    cases head₀
    refine .congruence known (convertsArgs_iff.mpr ⟨images.length_eq.symm.trans fits.length_eq,
      images₀.length_eq.symm.trans fits.length_eq, fun u a a₀ b ha ha₀ hb => ?_⟩)
    obtain ⟨x, hx, fit⟩ := forall₂_right fits hb
    obtain ⟨_, same, sub⟩ := forall₂_left images hx
    obtain rfl := Option.some.inj (same.symm.trans ha)
    obtain ⟨_, same, sub₀⟩ := forall₂_left images₀ hx
    obtain rfl := Option.some.inj (same.symm.trans ha₀)
    cases fit with
    | bound found => cases sub with
      | var at_y => cases sub₀ with
        | var at_y₀ => exact (h.each _ _ _ _ at_y at_y₀ found).imp_right fun h => h.imp_right SaidWithout.converts
    | regular typed => exact ⟨.regular (typed.substitute h.converts.fits.1 sub),
        .regular (typed.substitute h.converts.fits.2 sub₀), ih u x _ _ hx hb _ _ sub sub₀⟩

/-- **What is admissible as arguments with the new term is admissible without it.** -/
theorem Definitional.admissible (new : Definitional T T' f d body) (ext : Extended allowed c c')
    (h : ArgsSaidWithout T' f c.length c' as as₀ formal)
    (admissible : Substitution.Admissible T'.termSignature formal c as) :
    Substitution.Admissible T.termSignature formal c' as₀ where
  typed := by
    refine List.forall₂_iff_get.mpr ⟨h.length', fun u hu hb => ?_⟩
    have fit := (List.forall₂_iff_get.mp h.converts.fits.2).2 u hu hb
    have without := h.without _ (List.get_mem as₀ ⟨u, hu⟩)
    generalize as₀.get ⟨u, hu⟩ = a at fit without
    generalize formal.get ⟨u, hb⟩ = b at fit
    cases fit with
    | bound known => exact .bound known
    | regular typed => exact .regular (new.typed_iff.mpr ⟨typed, without⟩)
  independent := by
    rintro ⟨⟨b, a₀⟩, u⟩ mem s image same ⟨⟨b', a₀'⟩, v⟩ mem' free occurs
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    have here := List.mem_zipIdx_iff_getElem?.mp mem
    have there := List.mem_zipIdx_iff_getElem?.mp mem'
    rw [List.getElem?_zip_eq_some] at here there
    simp only at here there free occurs
    have at_place : ∀ {w : Nat} {b : Binder}, formal[w]? = some b →
        ∃ a, as[w]? = some a ∧ FitsBinder T'.termSignature c a b :=
      fun hw => forall₂_right admissible.typed hw
    obtain ⟨a, ha, fit⟩ := at_place here.1
    obtain rfl := h.bound u s a _ ha here.2 here.1
    obtain ⟨a', ha', fit'⟩ := at_place there.1
    have inside : image < c.length := by
      cases fit with
      | bound known => exact (List.getElem?_eq_some_iff.mp known).1
    refine admissible.preserves_independence here.1 there.1 (fun depends =>
      free ((Binder.dependsOn_iff_hasVar there.1).mpr depends)) ha ha' ?_
    exact (ext.hasVar_iff (FitsBinder.typed fit') image).mp
      ((h.each v a' a₀' b' ha' there.2 there.1).2.2.uses image inside occurs)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
