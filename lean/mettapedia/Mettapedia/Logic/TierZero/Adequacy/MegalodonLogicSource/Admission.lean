module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Statements
public import Mettapedia.Languages.Megalodon.NativeAdmission

/-!
# Environments that the kernel builds

`Admitted environment` says that the environment was built with the checks of the kernel: it starts from primitives
with closed types, and every declaration, definition, known proposition and theorem was accepted when it was added.
The kernel asks for a new name each time and types a definition in the environment before it, so no definition depends
on itself. From these checks follow all the conditions of `Checked` (`Admitted.checked`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open NativeAdmission (Authority Item Admits AdmitsAll addTerm)
open FuelledConversionProfile (delta_mono_succ)

/-- An environment that was built with the kernel's checks. -/
def Admitted (environment : Environment) : Prop :=
  ∃ (authority : Authority) (fuel : Nat) (primitives : List Tp) (items : List Item),
    (∀ a ∈ primitives, a.polyWellFormed 0 = true) ∧
      AdmitsAll authority fuel { primitives := primitives } items environment

/-! ## The names in a term -/

/-- Every name in the term satisfies `P`. -/
def Names (P : Name → Prop) : Tm → Prop
  | .named n => P n
  | .db _ | .prim _ => True
  | .app f u | .imp f u => Names P f ∧ Names P u
  | .lam _ b | .all _ b | .typeApp b _ | .typeLam b | .typeAll b => Names P b

theorem Names.imp {P Q : Name → Prop} (h : ∀ n, P n → Q n) {t : Tm} (holds : Names P t) : Names Q t := by
  induction t with
  | named n => exact h n holds
  | db | prim => trivial
  | app _ _ one two | imp _ _ one two => exact ⟨one holds.1, two holds.2⟩
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih => exact ih holds

theorem Names.of_forall {P : Name → Prop} (h : ∀ n, P n) : ∀ t : Tm, Names P t
  | .named _ => h _
  | .db _ | .prim _ => trivial
  | .app f u | .imp f u => ⟨Names.of_forall h f, Names.of_forall h u⟩
  | .lam _ b | .all _ b | .typeApp b _ | .typeLam b | .typeAll b => Names.of_forall h b

/-- A name that the environment declares. -/
def Known (environment : Environment) (n : Name) : Prop := ∃ declaration, environment.lookupTerm? n = some declaration

/-- A term with a type contains declared names only. -/
theorem names_of_infer {environment : Environment} {t : Tm} : ∀ {n : Nat} {Θ : List Tp} {τ : Tp},
    inferTerm environment n Θ t = some τ → Names (Known environment) t := by
  induction t with
  | db | prim => exact fun _ => trivial
  | named h =>
      intro n Θ τ typed
      obtain ⟨declaration, found, -⟩ := Option.map_eq_some_iff.mp typed
      exact ⟨declaration, found⟩
  | app f u ihf ihu =>
      intro n Θ τ typed
      simp only [inferTerm] at typed
      obtain ⟨type, first, typed⟩ := Option.bind_eq_some_iff.mp typed
      cases type with
      | arr c b =>
          obtain ⟨actual, second, -⟩ := Option.bind_eq_some_iff.mp typed
          exact ⟨ihf first, ihu second⟩
      | _ => cases typed
  | imp p q ihp ihq =>
      intro n Θ τ typed
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      exact ⟨ihp typed.1, ihq typed.2.1⟩
  | lam c b ih =>
      intro n Θ τ typed
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      obtain ⟨-, _, inner, -⟩ := typed
      exact ih inner
  | all c p ih =>
      intro n Θ τ typed
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      exact ih typed.2.1
  | typeApp f c ih =>
      intro n Θ τ typed
      simp only [inferTerm] at typed
      split at typed
      · cases typed
      · obtain ⟨type, inner, -⟩ := Option.bind_eq_some_iff.mp typed
        exact ih inner
  | typeLam b ih =>
      intro n Θ τ typed
      simp [inferTerm, Option.bind_eq_some_iff] at typed
      obtain ⟨_, inner, -⟩ := typed
      exact ih inner
  | typeAll => intro _ _ _ typed; cases typed

theorem names_of_check {environment : Environment} {p : Tm} : ∀ {n : Nat} {Θ : List Tp},
    checkProposition environment n Θ p = true → Names (Known environment) p := by
  induction p with
  | typeAll p ih => intro n Θ h; exact ih (n := n + 1) (Θ := []) h
  | _ => intro n Θ h; exact names_of_infer (by simpa [checkProposition] using h)

/-! ## Environments that agree on the names of a term -/

section Agreement

variable {small large : Environment}

/-- The two environments say the same about a name. -/
def Unchanged (small large : Environment) (n : Name) : Prop := large.lookupTerm? n = small.lookupTerm? n

theorem infer_same (primitives : large.primitives = small.primitives) {t : Tm}
    (same : Names (Unchanged small large) t) :
    ∀ (n : Nat) (Θ : List Tp), inferTerm large n Θ t = inferTerm small n Θ t := by
  induction t with
  | db => exact fun _ _ => rfl
  | prim => intro _ _; simp only [inferTerm, primitives]
  | named h => intro _ _; simp only [inferTerm]; rw [show large.lookupTerm? h = small.lookupTerm? h from same]
  | app _ _ one two | imp _ _ one two => intro _ _; simp only [inferTerm, one same.1, two same.2]
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih => intro _ _; simp only [inferTerm, ih same]
  | typeAll => exact fun _ _ => rfl

theorem check_same (primitives : large.primitives = small.primitives) {p : Tm}
    (same : Names (Unchanged small large) p) :
    ∀ (n : Nat) (Θ : List Tp), checkProposition large n Θ p = checkProposition small n Θ p := by
  induction p with
  | typeAll p ih => intro n Θ; exact ih same (n + 1) []
  | _ => intro n Θ; simp only [checkProposition, infer_same primitives same]

theorem delta_same (closed : ∀ n declaration b, Unchanged small large n → small.lookupTerm? n = some declaration →
      declaration.definition = some b → Names (Unchanged small large) b) : ∀ (k : Nat) {t : Tm},
    Names (Unchanged small large) t → deltaNormalize large k t = deltaNormalize small k t := by
  have terms : ∀ k, (∀ n, Unchanged small large n →
        deltaNormalize large k (.named n) = deltaNormalize small k (.named n)) →
      ∀ {t : Tm}, Names (Unchanged small large) t → deltaNormalize large k t = deltaNormalize small k t := by
    intro k names t
    induction t with
    | db | prim => intro _; simp only [deltaNormalize]
    | named n => exact fun same => names n same
    | app _ _ one two | imp _ _ one two => intro same; simp only [deltaNormalize, one same.1, two same.2]
    | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih =>
        intro same; simp only [deltaNormalize, ih same]
  intro k
  induction k with
  | zero =>
      refine fun {t} => terms 0 (fun n same => ?_)
      simp only [deltaNormalize]
      rw [show large.lookupTerm? n = small.lookupTerm? n from same]
  | succ k ih =>
      refine fun {t} => terms (k + 1) (fun n same => ?_)
      simp only [deltaNormalize]
      rw [show large.lookupTerm? n = small.lookupTerm? n from same]
      cases found : small.lookupTerm? n with
      | none => rfl
      | some declaration =>
          obtain ⟨name, type, definition⟩ := declaration
          cases definition with
          | none => rfl
          | some b => exact ih (closed n _ b same found rfl)

end Agreement

/-! ## What the checks leave true -/

theorem unfolds_of_names {environment : Environment} {k : Nat}
    (names : ∀ n, ∃ t', deltaNormalize environment k (.named n) = some t') :
    ∀ t, ∃ t', deltaNormalize environment k t = some t' := by
  intro t
  induction t with
  | db i => exact ⟨.db i, by simp only [deltaNormalize]⟩
  | prim i => exact ⟨.prim i, by simp only [deltaNormalize]⟩
  | named n => exact names n
  | app f u one two =>
      obtain ⟨f', hf⟩ := one
      obtain ⟨u', hu⟩ := two
      exact ⟨.app f' u', by simp [deltaNormalize, hf, hu]⟩
  | imp f u one two =>
      obtain ⟨f', hf⟩ := one
      obtain ⟨u', hu⟩ := two
      exact ⟨.imp f' u', by simp [deltaNormalize, hf, hu]⟩
  | lam τ b ih => obtain ⟨b', h⟩ := ih; exact ⟨.lam τ b', by simp [deltaNormalize, h]⟩
  | all τ b ih => obtain ⟨b', h⟩ := ih; exact ⟨.all τ b', by simp [deltaNormalize, h]⟩
  | typeApp b τ ih => obtain ⟨b', h⟩ := ih; exact ⟨.typeApp b' τ, by simp [deltaNormalize, h]⟩
  | typeLam b ih => obtain ⟨b', h⟩ := ih; exact ⟨.typeLam b', by simp [deltaNormalize, h]⟩
  | typeAll b ih => obtain ⟨b', h⟩ := ih; exact ⟨.typeAll b', by simp [deltaNormalize, h]⟩

theorem Checked.primitives {primitives : List Tp} (closed : ∀ a ∈ primitives, a.polyWellFormed 0 = true) :
    Checked { primitives := primitives } where
  types h τ declared := by
    cases h with
    | named n => cases declared
    | prim i => exact closed τ (List.mem_of_getElem? declared)
  bodies h τ b _ body := by cases h <;> cases body
  known h p found := by cases found
  unfolds t := ⟨t, deltaNormalize_of_primitive _ (fun _ _ found => by cases found) _ _⟩

private theorem lookup_new (environment : Environment) (new : TermDecl) (n : Name) :
    (addTerm environment new).lookupTerm? n = if new.name = n then some new else environment.lookupTerm? n := by
  simp only [Environment.lookupTerm?, addTerm, lookupTermList?, beq_iff_eq]

theorem Checked.addTerm {environment : Environment} (checked : Checked environment) {new : TermDecl}
    (fresh : environment.lookupTerm? new.name = none) (closed : new.type.polyWellFormed 0 = true)
    (typed : ∀ b, new.definition = some b → inferTerm environment 0 [] b = some new.type) :
    Checked (NativeAdmission.addTerm environment new) := by
  have old : ∀ n, Known environment n → Unchanged environment (NativeAdmission.addTerm environment new) n := by
    rintro n ⟨declaration, found⟩
    rw [Unchanged, lookup_new, ite_eq_right]
    rintro rfl
    rw [fresh] at found
    cases found
  have inner : ∀ n declaration b, environment.lookupTerm? n = some declaration → declaration.definition = some b →
      Names (Unchanged environment (NativeAdmission.addTerm environment new)) b := fun n declaration b found defined =>
    (names_of_infer (checked.bodies (.named n) declaration.type b (by simp [Head.type?, found])
      (by simp [Head.body?, found, defined]))).imp old
  have delta := fun k {t} same => delta_same (small := environment)
    (large := NativeAdmission.addTerm environment new) (fun n declaration b _ => inner n declaration b) k (t := t) same
  refine ⟨fun h τ declared => ?_, fun h τ b declared body => ?_, fun h p found => ?_, unfolds_of_names fun n => ?_⟩
  · cases h with
    | prim i => exact checked.types (.prim i) τ declared
    | named n =>
        simp only [Head.type?, lookup_new] at declared
        split at declared
        · cases declared; exact closed
        · exact checked.types (.named n) τ declared
  · cases h with
    | prim i => cases body
    | named n =>
        simp only [Head.type?, Head.body?, lookup_new] at declared body
        have before : inferTerm environment 0 [] b = some τ := by
          split at declared
          · rename_i same
            simp only [same, ite_true] at body
            cases declared
            exact typed b body
          · rename_i other
            simp only [other, ite_false] at body
            exact checked.bodies (.named n) τ b declared body
        rw [infer_same (small := environment) (large := NativeAdmission.addTerm environment new) rfl
          ((names_of_infer before).imp old)]
        exact before
  · have before := checked.known h p found
    rw [check_same (small := environment) (large := NativeAdmission.addTerm environment new) rfl
      ((names_of_check before).imp old)]
    exact before
  · change ∃ t', deltaNormalize _ (environment.terms.length + 1) _ = some t'
    cases found : environment.lookupTerm? n with
    | some declaration =>
        obtain ⟨t', e⟩ := checked.unfolds (.named n)
        exact ⟨t', (delta _ (t := .named n) (old n ⟨declaration, found⟩)).trans (delta_mono_succ _ _ _ _ e)⟩
    | none =>
        have added := lookup_new environment new n
        by_cases same : new.name = n
        · rw [ite_eq_left same] at added
          obtain ⟨name, type, definition⟩ := new
          cases definition with
          | none => exact ⟨.named n, by simp only [deltaNormalize, added]⟩
          | some b =>
              obtain ⟨t', e⟩ := checked.unfolds b
              refine ⟨t', ?_⟩
              simp only [deltaNormalize, added]
              exact (delta _ ((names_of_infer (typed b rfl)).imp old)).trans e
        · rw [ite_eq_right same, found] at added
          exact ⟨.named n, by simp only [deltaNormalize, added]⟩

theorem Checked.addKnown {environment : Environment} (checked : Checked environment) {h : Name} {p : Tm}
    (proposition : checkProposition environment 0 [] p = true) :
    Checked (NativeAdmission.addKnown environment h p) := by
  have same : ∀ t, Names (Unchanged environment (NativeAdmission.addKnown environment h p)) t :=
    Names.of_forall fun _ => rfl
  refine ⟨fun h τ declared => ?_, fun h τ b declared body => ?_, fun k q found => ?_, fun t => ?_⟩
  · cases h with
    | named n => exact checked.types (.named n) τ declared
    | prim i => exact checked.types (.prim i) τ declared
  · rw [infer_same (small := environment) (large := NativeAdmission.addKnown environment _ p) rfl (same b)]
    cases h with
    | named n => exact checked.bodies (.named n) τ b declared body
    | prim i => cases body
  · rw [check_same (small := environment) (large := NativeAdmission.addKnown environment _ p) rfl (same q)]
    simp only [Environment.lookupKnown?, NativeAdmission.addKnown, lookupKnownList?] at found
    split at found
    · cases found; exact proposition
    · exact checked.known k q found
  · obtain ⟨t', e⟩ := checked.unfolds t
    exact ⟨t', by rw [delta_same (small := environment) (fun _ _ b _ _ _ => same b) _ (same t)]; exact e⟩

theorem Checked.admits {authority : Authority} {fuel : Nat} {initial final : Environment} {item : Item}
    (admitted : Admits authority fuel initial item final) (checked : Checked initial) : Checked final := by
  cases admitted with
  | parameter fresh closed => exact checked.addTerm fresh closed (fun _ h => by cases h)
  | definition fresh closed _ typed => exact checked.addTerm fresh closed (fun _ h => by cases h; exact typed)
  | known _ proposition | theorem_ _ proposition => exact checked.addKnown proposition
  | conjecture => exact checked

/-- **The conditions hold in every environment that the kernel builds.** -/
theorem Admitted.checked {environment : Environment} (admitted : Admitted environment) : Checked environment := by
  obtain ⟨authority, fuel, primitives, items, closed, all⟩ := admitted
  have start := Checked.primitives closed
  generalize ({ primitives := primitives } : Environment) = initial at all start
  induction all with
  | nil => exact start
  | cons one _ ih => exact ih (start.admits one)

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
