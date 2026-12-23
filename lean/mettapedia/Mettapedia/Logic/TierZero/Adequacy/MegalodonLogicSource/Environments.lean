module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Presentations

/-!
# The core over an environment

The page's core `HOL()` knows no constants, definitions and theorems. An environment extends it as the header of the
page says. A constant, at simple types for its type variables, is an expression: here a name of `frame`. `Stored` adds
the rest as inferences: a defined constant is equal to its definition, at every choice of types for its type variables,
and a known theorem holds at every choice of types for its type quantifiers.

The kernel uses the same. It replaces defined constants before it compares, and a proof cites a known theorem and
applies it to types one by one. So what the core derives with these inferences (`PageDerives`) is the logic of the
environment (`presents`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx ClosedTerm weakenCtx weakenCtx_const rename_weakenCtx)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open GuardedPremises (Facts Query)
open FamilyFormation (equation Equality Instances EqualityLaw DerivesWith)

variable {d : Nat} {environment : Environment}

/-! ## Constants -/

/-- The constants of the environment, each at simple types for its type variables, as names. -/
abbrev frame (environment : Environment) (d : Nat) : Frame (Constructor.signature (Terms []) (Params d)) :=
  ⟨Σ a : Simple d, Constant environment a, fun c => ([], sort c.1)⟩

/-- A constant on the page, in any context. -/
def constant {Γ : List (Srt d)} {a : Simple d} (c : Constant environment a) : T (frame environment d) Γ (sort a) :=
  (Symbol.name (B := frame environment d) ⟨a, c⟩).use .nil

/-- The constants on the page. -/
def constants : Written (frame environment d) environment := fun _ c => constant c

/-- The kernel's term for a constant: the constant applied to its types. -/
def constantTerms : Heads (frame environment d)
  | .name ⟨_, c⟩ => typeApps c.head.term (c.types.map reify)
  | .operation k _ => k.elim0

/-- **The kernel's term for a term of the page.** -/
abbrev code {Γ : List (Srt d)} {s : Srt d} (t : T (frame environment d) Γ s) : Tm := write constantTerms t

theorem returns_constants : Returns (constantTerms (environment := environment) (d := d)) constants := fun _ _ c =>
  ⟨⟨[], rfl, by simp⟩, .const c, ⟨trivial, rfl⟩, .refl _⟩

theorem shown_constants {D : Query Judged (frame environment d) → Prop} (equality : Equality (js := judgments) D) :
    ShownSymbols D constants constantTerms
  | .operation k _, _ => k.elim0
  | .name ⟨a, c⟩, _ => ⟨⟨a, rfl⟩, fun Γ Δ context => by
    subst context
    exact ⟨a, .const c, constant c, rfl, .rfl, ⟨trivial, rfl⟩, .refl equality _⟩⟩

/-! ### Their meaning -/

/-- A constant as one of an equal type. -/
def Constant.at {a b : Simple d} (c : Constant environment a) (same : a = b) : Constant environment b :=
  ⟨c.head, c.type, c.declared, c.types, same ▸ c.typed⟩

/-- A constant means itself. -/
def constantMeanings : Meanings (frame environment d) environment
  | .name ⟨a, c⟩ => (.const (c.at (kind_sort a).symm) : ClosedTerm (Constant environment) (kind (sort a)))
  | .operation k _ => k.elim0

theorem codes_constants : ∀ y : Symbol (frame environment d), Codes (constantMeanings y) (constantTerms y)
  | .name _ => ⟨trivial, rfl⟩
  | .operation k _ => k.elim0

theorem mean_constant (Γ : List (Srt d)) {a : Simple d} (c : Constant environment a) :
    mean constantMeanings (constant c : T (frame environment d) Γ (sort a)) = .const (c.at (kind_sort a).symm) :=
  weakenCtx_const (Γ.map kind) (c.at (kind_sort a).symm)

/-! ## Definitions and known theorems -/

/-- **What an environment adds to the page.** The types of a defined constant and those for the type quantifiers of a
known theorem are arbitrary simple types. -/
inductive Stored (environment : Environment) (d : Nat) : Instances Judged (frame environment d)
  | definition {Γ : List (Srt d)} (hs : Facts Judged (frame environment d) Γ) {a : Simple d}
      (c : Constant environment a) {b : Tm} {r : ClosedTerm (Constant environment) a} :
      c.head.body? environment = some b → Reads environment [] (c.types.map some) b r →
        Stored environment d [] ⟨Γ, hs, equation (js := judgments) (constant c) (inContext Γ (onPage constants r))⟩
  | known {Γ : List (Srt d)} (hs : Facts Judged (frame environment d) Γ) {h : Name} {q : Tm} {σ : List (Simple d)}
      {s : ClosedTerm (Constant environment) .prop} :
      environment.lookupKnown? h = some (typeAlls σ.length q) → Reads environment σ [] q s →
        Stored environment d [] ⟨Γ, hs, «theorem» (inContext Γ (onPage constants s))⟩

theorem conv_weakenCtx {a : Simple d} {s s' : ClosedTerm (Constant environment) a} (conv : BetaEtaConv s s')
    (Δ : Ctx (Fin d ⊕ Nat)) : BetaEtaConv (weakenCtx Δ s) (weakenCtx Δ s') := by
  rw [← rename_weakenCtx (Γ' := []) (Δ' := Δ) (fun {_} v => nomatch v) s,
    ← rename_weakenCtx (Γ' := []) (Δ' := Δ) (fun {_} v => nomatch v) s']
  exact HOL.BetaEtaSubstitution.rename _ conv

/-- What a closed term means that is written on the page is convertible to it. -/
theorem conv_written {a b : Simple d} (same : a = b) {s : ClosedTerm (Constant environment) a} (pure : Pure s)
    {m : ClosedTerm (Constant environment) b} (codes : Codes m (code (onPage constants s))) :
    BetaEtaConv m (same ▸ s) := by
  subst same
  obtain ⟨n, codes', conv⟩ := write_onPage returns_constants s pure
  exact erase_injective codes.1 codes'.1 (codes.2.trans codes'.2.symm) ▸ conv

theorem definition_alike (checked : Checked environment) {a b : Simple d} (same : a = b) (c : Constant environment a)
    {t : Tm} {r : ClosedTerm (Constant environment) a} (body : c.head.body? environment = some t)
    (reads : Reads environment [] (c.types.map some) t r) {m : ClosedTerm (Constant environment) b}
    (codes : Codes m (code (onPage constants r))) (Δ : Ctx (Fin d ⊕ Nat)) :
    Alike (.const (c.at same)) (weakenCtx Δ m) := by
  have conv := conv_written same reads.pure codes
  subst same
  exact (congrArg (BetaEtaConv · _) (expand_definition checked body reads Δ)).mpr
    (expand_conv (conv_weakenCtx conv Δ).symm)

/-- **What an environment adds holds in every simply typed logic of the environment.** -/
theorem stored_valid (checked : Checked environment) {E : Sequents environment d} (theory : Theory environment E) :
    (Stored environment d).Holds (Valid E constantMeanings) := by
  rintro _ _ (@⟨Γ, hs, a, c, _, r, body, reads⟩ | @⟨Γ, hs, _, _, _, s, found, reads⟩) _
  · refine .of_equation fun _ _ =>
      (congrArg₂ Alike (mean_constant Γ c) (mean_inContext _ Γ (onPage constants r))).mpr ?_
    exact definition_alike checked (kind_sort a).symm c body reads (codes_write codes_constants (onPage constants r)) _
  · refine .of_theorem fun _ _ => (congrArg (E (Γ.map kind) _) (mean_inContext _ Γ (onPage constants s))).mpr ?_
    have codes : Codes (a := .prop) (mean constantMeanings (onPage constants s)) (code (onPage constants s)) :=
      codes_write codes_constants (onPage constants s)
    exact theory.conversion (codes_closed codes _).1 (theory.known found reads)
      (expand_conv (conv_weakenCtx (conv_written (a := .prop) rfl reads.pure codes) _)).symm

/-! ## What the core derives over an environment -/

/-- **The page derives a sequent** over the constants of an environment. The definitions and the known theorems of the
environment are further inferences, and `==` is the equality that the equations generate. -/
abbrev PageDerives (environment : Environment) (C : GuardedPremises.Interpretation (frame environment d))
    (q : Query Judged (frame environment d)) : Prop :=
  DerivesWith (FamilyFormation.reconstructed signature) (frame environment d) C (EqualityLaw ⊔ Stored environment d) q

theorem core_read : FamilyFormation.readings signature = .ok (inferences ++ []) :=
  inferences_read.trans (congrArg Except.ok (List.append_nil _).symm)

/-- A set of sequents with the page's equations and inferences, those of equality, and what the environment adds. -/
structure PageTheory (environment : Environment) (D : Query Judged (frame environment d) → Prop) : Prop where
  closed : Closed D
  equality : Equality (js := judgments) D
  stored : (Stored environment d).Holds D

theorem pageTheory (C : GuardedPremises.Interpretation (frame environment d)) :
    PageTheory environment (PageDerives environment C) := by
  obtain ⟨closed, -, further⟩ := derives_closed (C := C) core_read (EqualityLaw ⊔ Stored environment d)
  obtain ⟨equality, stored⟩ := (Instances.holds_sup _ _ _).mp further
  exact ⟨closed, (FamilyFormation.equality_iff _).mp equality, stored⟩

section
variable {D : Query Judged (frame environment d) → Prop}

theorem stored_stable (holds : (Stored environment d).Holds D) : (Stored environment d).Holds (Stable D) := by
  rintro _ _ (@⟨Γ, _, _, c, _, r, body, reads⟩ | @⟨Γ, _, _, _, _, s, found, reads⟩) _ Δ κ hs _
  · exact (congrArg (fun t => D ⟨Δ, hs, equation (js := judgments) (constant c) t⟩)
      (bind_inContext κ (onPage constants r))).mpr (holds _ _ (.definition hs c body reads) (by simp))
  · exact (congrArg (fun p => D ⟨Δ, hs, «theorem» p⟩) (bind_inContext κ (onPage constants s))).mpr
      (holds _ _ (.known hs found reads) (by simp))

theorem PageTheory.stores (page : PageTheory environment D) : Stores environment D constants where
  closed := page.closed
  equality := page.equality
  definition c _ r Δ body reads hs :=
    (congrArg (fun t => D ⟨Δ.map sort, hs, equation (js := judgments) (constant c) t⟩)
      (onPage_weakenCtx constants Δ r)).mpr (page.stored _ _ (.definition hs c body reads) (by simp))
  known {_ _ _ s} Δ hs found reads := (congrArg (fun p => D ⟨Δ.map sort, hs, «theorem» p⟩)
    (onPage_weakenCtx constants Δ s)).mpr (page.stored _ _ (.known hs found reads) (by simp))
end

/-- **What the page derives over an environment is the logic of the environment.** -/
theorem presents (checked : Checked environment) (C : GuardedPremises.Interpretation (frame environment d)) :
    Presents environment (PageDerives environment C) constantTerms constants :=
  presents_of_lines core_read (fun _ mem => nomatch mem)
    (fun further => by
      obtain ⟨equality, stored⟩ := (Instances.holds_sup _ _ _).mp further
      exact (Instances.holds_sup _ _ _).mpr ⟨stable_equalityLaw equality, stored_stable stored⟩)
    checked codes_constants
    (fun theory => ⟨fun _ mem => (nomatch mem), (Instances.holds_sup _ _ _).mpr
      ⟨(FamilyFormation.equality_iff _).mpr valid_equality, stored_valid checked theory⟩⟩)
    (fun closed _ further => by
      obtain ⟨equality, stored⟩ := (Instances.holds_sup _ _ _).mp further
      exact PageTheory.stores ⟨closed, (FamilyFormation.equality_iff _).mp equality, stored⟩)
    shown_constants

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
