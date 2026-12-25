module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Articles
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut
import all Init.Data.Repr

/-!
# A page with articles

`Articles.module` is a small page with articles. An entry is `free`, or it is `uses c` for a name `c`. The entry `free`
may always be published, and `uses c` may be published when `c` is the name of an entry.

* `closed_iff`: what the five inferences of the page say, stated for terms.
* `publishing` and `exact`: the general theorems about articles apply to this page.
* `article_right`: an article with two entries, of which the second uses the first, is derivable. It comes from three
  steps of a session (`steps_accepted`), in which each entry is published after the ones that it uses.
* `unknown_name_refused`: an article that uses a name which nobody gave is not derivable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.Articles

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image

/-! ## The page -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#joined_theory "Articles.module" Entries
end

#assembled_block Entries

/-- The sort formers. -/
def families : List ParametricDecode.Family := read_page% Entries.block

/-- The sort formers of the page. None has parameters. -/
abbrev H : Sorts := ParametricDecode.heads families

/-- The operations, judgments and inferences of the page. -/
def signature : ParametricDecode.Declarations H := read_page% Entries.block

/-- They are what the loader reads for `Entries()`. -/
theorem language_eq : Entries.language = .ok ⟨families, signature⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Entries.module = .ok Entries.block) (by kernel_reflexivity)

theorem fits_page : fits signature = true := by kernel_reflexivity

theorem name_arity : H "Name" = some 0 := by decide +kernel
theorem entry_arity : H "Entry" = some 0 := by decide +kernel
theorem article_arity : H "Article" = some 0 := by decide +kernel

variable {U : Type}

abbrev name : Ty H U := .con "Name" [] name_arity
abbrev entry : Ty H U := .con "Entry" [] entry_arity
abbrev article : Ty H U := .con "Article" [] article_arity

abbrev Terms : Schemes H Constructor := FamilyFormation.WrittenOut.Terms signature.constructors
abbrev Judged : Schemes H Relation := ParametricSource.relationTable signature.judgments

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The judgments and claims in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  FamilyFormation.WrittenOut.J signature.judgments F Γ

/-! ## Operations and judgments -/

section
variable (τ : Parameter [] → Ty H U)

def freeAt : T F Γ entry := .op (.inl ⟨.declared ⟨.inl (0 : Fin 5), τ⟩, rfl⟩) .nil
def usesAt (c : T F Γ name) : T F Γ entry := .op (.inl ⟨.declared ⟨.inl (1 : Fin 5), τ⟩, rfl⟩) (.cons c .nil)
def stopAt : T F Γ article := .op (.inl ⟨.declared ⟨.inl (2 : Fin 5), τ⟩, rfl⟩) .nil
def publishAt (S : T F Γ entry) (rest : T F (name :: Γ) article) : T F Γ article :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 5), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], entry), ([name], article)] Γ from
      .cons (bs := []) S (.cons rest .nil))
def alsoAt (S : T F Γ entry) (rest : T F Γ article) : T F Γ article :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 5), τ⟩, rfl⟩) (.cons S (.cons rest .nil))
def admittedAt (S : T F Γ entry) : J F Γ := ⟨⟨.inl (0 : Fin 3), τ⟩, .cons S .nil⟩
def issuedAt (c : T F Γ name) (S : T F Γ entry) : J F Γ := ⟨⟨.inl (1 : Fin 3), τ⟩, .cons c (.cons S .nil)⟩
def checkedAt (t : T F Γ article) : J F Γ := ⟨⟨.inl (2 : Fin 3), τ⟩, .cons t .nil⟩
end

/-- An entry that needs nothing. -/
abbrev free : T F Γ entry := freeAt noSorts
/-- An entry that uses the entry with the name `c`. -/
abbrev uses (c : T F Γ name) : T F Γ entry := usesAt noSorts c
/-- The empty article. -/
abbrev stop : T F Γ article := stopAt noSorts
/-- The article that publishes `S` and goes on with a new name for it. -/
abbrev publish (S : T F Γ entry) (rest : T F (name :: Γ) article) : T F Γ article := publishAt noSorts S rest
/-- The article that only asks for `S` and goes on. -/
abbrev also (S : T F Γ entry) (rest : T F Γ article) : T F Γ article := alsoAt noSorts S rest
/-- The entry `S` may be published. -/
abbrev admitted (S : T F Γ entry) : J F Γ := admittedAt noSorts S
/-- `c` is the name of the entry `S`. -/
abbrev issued (c : T F Γ name) (S : T F Γ entry) : J F Γ := issuedAt noSorts c S
/-- The article `t` is right. -/
abbrev checked (t : T F Γ article) : J F Γ := checkedAt noSorts t

/-! ## The inferences -/

/-- `free` may be published. -/
def freeReading : Reading signature := .mk [] (scope (names := []) []) ([], admitted free)

/-- `uses c` may be published, if `c` is the name of an entry. -/
def usesReading : Reading signature :=
  let E := scope (names := []) [("c", name), ("S", entry)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 2))) .nil
  let S : T (unknowns E) [] entry := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (issued c S)], admitted (uses c))

/-- The empty article is right. -/
def stopReading : Reading signature := .mk [] (scope (names := []) []) ([], checked stop)

/-- `publish S rest` is right, if `S` may be published and `rest` is right for a new name of `S`. -/
def publishReading : Reading signature :=
  let E := scope (names := []) [("S", entry), ("rest", .arrow name article)]
    [("rest", 1), ("rest", 1), ("S", 0), ("rest", 0)]
  let S {Γ} : T (unknowns E) Γ entry := .op (.inr (.mk (0 : Fin 2))) .nil
  let rest {Γ} (x : T (unknowns E) Γ name) : T (unknowns E) Γ article := .op (.inr (.mk (1 : Fin 2))) (.cons x .nil)
  .mk [] E ([premise [] (admitted S), .claim ⟨[name], [issued (.var .zero) S], checked (rest (.var .zero))⟩],
    checked (publish S (rest (.var .zero))))

/-- `also S rest` is right, if `S` may be published and `rest` is right. -/
def alsoReading : Reading signature :=
  let E := scope (names := []) [("S", entry), ("rest", article)]
  let S : T (unknowns E) [] entry := .op (.inr (.mk (0 : Fin 2))) .nil
  let rest : T (unknowns E) [] article := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (admitted S), premise [] (checked rest)], checked (also S rest))

/-- **They are the inferences of the page.** -/
theorem inferences_read : readings signature =
    .ok [freeReading, usesReading, stopReading, publishReading, alsoReading] := by kernel_reflexivity

/-! ## What they say -/

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

/-- The hypothesis that a new name is the name of `S`, in front of the others. -/
def naming (S : T B Ω entry) (hs : Facts Judged B Ω) : Facts Judged B (name :: Ω) :=
  issued (.var .zero) (weaken (S := ParametricSource.ParameterTerms Terms B) S) :: FamilyFormation.below name hs

/-- A set of sequents that contains the hypotheses and is closed under the inferences of the page. -/
structure ClosedSet (D : Query Judged B → Prop) : Prop where
  hypothesis : ∀ {Ω} {hs : Facts Judged B Ω} {j}, j ∈ hs → D ⟨Ω, hs, j⟩
  free : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, admitted free⟩
  uses : ∀ {Ω} (hs : Facts Judged B Ω) (c S), D ⟨Ω, hs, issued c S⟩ → D ⟨Ω, hs, admitted (uses c)⟩
  stop : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, checked stop⟩
  publish : ∀ {Ω} (hs : Facts Judged B Ω) (S rest), D ⟨Ω, hs, admitted S⟩ →
    D ⟨name :: Ω, naming S hs, checked rest⟩ → D ⟨Ω, hs, checked (publish S rest)⟩
  also : ∀ {Ω} (hs : Facts Judged B Ω) (S rest), D ⟨Ω, hs, admitted S⟩ → D ⟨Ω, hs, checked rest⟩ →
    D ⟨Ω, hs, checked (also S rest)⟩

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading signature) (σ : Parameter r.names → Ty H V) (B : Frame (Constructor.signature Terms V))
    (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns r.scope)).arity B.arity Ω

variable (C D) in
/-- The set `D` passes from the premises of an inference to its conclusion, at the chosen sorts and terms. -/
abbrev Passes (hs : Facts Judged B Ω) (r : Reading signature) (σ : Parameter r.names → Ty H V) (θ : Supplied r σ B Ω) :
    Prop :=
  (∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
    D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

/-- The sort arguments of an operation after a change of sorts. -/
abbrev image : Parameter [] → Ty H V := FamilyFormation.WrittenOut.image σ [] [] rfl

theorem free_use (θ : Supplied freeReading σ B Ω) :
    Passes C D hs freeReading σ θ ↔ D ⟨Ω, hs, admitted free⟩ := by
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := admittedAt (image σ) (freeAt (image σ))) (by kernel_rfl) (by rw [sorts_none (image σ)])

theorem uses_use (θ : Supplied usesReading σ B Ω) :
    let c : T B Ω name := kernel! θ (0 : Fin 2)
    let S : T B Ω entry := kernel! θ (1 : Fin 2)
    Passes C D hs usesReading σ θ ↔ (D ⟨Ω, hs, issued c S⟩ → D ⟨Ω, hs, admitted (uses c)⟩) := by
  intro c S
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, issuedAt (image σ) (written c) (written S)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := admittedAt (image σ) (usesAt (image σ) (written c))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq])

theorem stop_use (θ : Supplied stopReading σ B Ω) :
    Passes C D hs stopReading σ θ ↔ D ⟨Ω, hs, checked stop⟩ := by
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := checkedAt (image σ) (stopAt (image σ))) (by kernel_rfl) (by rw [sorts_none (image σ)])

theorem publish_use (θ : Supplied publishReading σ B Ω) :
    let S : T B Ω entry := kernel! θ (0 : Fin 2)
    let rest : T B (name :: Ω) article := kernel! θ (1 : Fin 2)
    Passes C D hs publishReading σ θ ↔ (D ⟨Ω, hs, admitted S⟩ ∧ D ⟨name :: Ω, naming S hs, checked rest⟩ →
      D ⟨Ω, hs, checked (publish S rest)⟩) := by
  intro S rest
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, admittedAt (image σ) (written S)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := ⟨name :: Ω, issuedAt (image σ) (.var .zero) (writtenBelow name S) ::
      FamilyFormation.below name hs, checkedAt (image σ) (writtenAtVar rest)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenBelow_eq, writtenAtVar_eq]; rfl)
  · exact .trans (b := checkedAt (image σ) (publishAt (image σ) (written S) (writtenAtVar rest))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, writtenAtVar_eq])

theorem also_use (θ : Supplied alsoReading σ B Ω) :
    let S : T B Ω entry := kernel! θ (0 : Fin 2)
    let rest : T B Ω article := kernel! θ (1 : Fin 2)
    Passes C D hs alsoReading σ θ ↔
      (D ⟨Ω, hs, admitted S⟩ ∧ D ⟨Ω, hs, checked rest⟩ → D ⟨Ω, hs, checked (also S rest)⟩) := by
  intro S rest
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, admittedAt (image σ) (written S)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, checkedAt (image σ) (written rest)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := checkedAt (image σ) (alsoAt (image σ) (written S) (written rest))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq])
end

set_option smartUnfolding false in
/-- **To be closed under the page is to be closed under its five inferences**, stated for terms. -/
theorem closed_iff : (pageOf signature).Closed B D ↔ ClosedSet D := by
  obtain ⟨C⟩ := exists_interpretation B
  refine ((pageOf signature).closed_logic B C D).symm.trans ((closedOf_split _ C (ofClaims_of_fits fits_page) D).trans
    ((closed_iff_readings inferences_read B C D).trans ⟨?_, ?_⟩))
  · rintro ⟨hypothesis, holds⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at holds
    obtain ⟨h1, h2, h3, h4, h5⟩ := holds
    exact {
      hypothesis
      free := fun hs => (free_use hs noSorts nofun).mp (h1 _ _ _ hs)
      uses := fun hs c S => (uses_use hs noSorts (two (kernel! c) (kernel! S))).mp (h2 _ _ _ hs)
      stop := fun hs => (stop_use hs noSorts nofun).mp (h3 _ _ _ hs)
      publish := fun hs S rest first right =>
        (publish_use hs noSorts (two (kernel! S) (kernel! rest))).mp (h4 _ _ _ hs) ⟨first, right⟩
      also := fun hs S rest first right =>
        (also_use hs noSorts (two (kernel! S) (kernel! rest))).mp (h5 _ _ _ hs) ⟨first, right⟩ }
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ σ θ hs => (free_use hs σ θ).mpr (closed.free hs),
      fun _ σ θ hs => (uses_use hs σ θ).mpr (closed.uses hs _ _),
      fun _ σ θ hs => (stop_use hs σ θ).mpr (closed.stop hs),
      fun _ σ θ hs => (publish_use hs σ θ).mpr fun known => closed.publish hs _ _ known.1 known.2,
      fun _ σ θ hs => (also_use hs σ θ).mpr fun known => closed.also hs _ _ known.1 known.2⟩

/-! ## The page publishes -/

section Publishing
variable (K : Type)

set_option smartUnfolding false in
/-- **The page has a judgment that publishes under a new name.** -/
def publishing : (pageOf signature).Publishing K where
  name := ⟨"Name", name_arity⟩
  entry := ⟨"Entry", entry_arity⟩
  article := ⟨"Article", article_arity⟩
  stop := stop
  publish S rest := publish S rest
  require S rest := also S rest
  admitted S := admitted S
  issued c S := issued c S
  checked t := checked t
  stop_read _ _ _ := rfl
  publish_read η ρ κ S rest := congrArg (fun ρ' => publish (act η ρ' κ S) (act η (underName ρ) (pastName κ) rest))
    (weakenSub_nil ρ)
  require_read η ρ κ S rest := congrArg (fun ρ' => also (act η ρ' κ S) (act η ρ' κ rest)) (weakenSub_nil ρ)
  issued_read η ρ κ c S := congrArg (fun ρ' => issued (act η ρ' κ c) (act η ρ' κ S)) (weakenSub_nil ρ)
  checked_read η ρ κ t := congrArg (fun ρ' => checked (act η ρ' κ t)) (weakenSub_nil ρ)
  stops closed := (closed_iff.mp closed).stop []
  publishes closed S rest := (closed_iff.mp closed).publish [] S rest
  requires closed S rest := (closed_iff.mp closed).also [] S rest

set_option smartUnfolding false in
/-- **It has no other inference for articles.** -/
theorem exact : (publishing K).Exact where
  publish_injective same := by cases same; exact ⟨rfl, rfl⟩
  require_injective same := by cases same; exact ⟨rfl, rfl⟩
  publish_size S rest := show rest.size < S.size + (rest.size + 0 + 1) + 1 by omega
  require_size S rest := show rest.size < S.size + (rest.size + 0 + 1) + 1 by omega
  declared _ := rfl
  issued_ne _ _ _ := nofun
  unfolds closed := by
    have known := closed_iff.mp closed
    refine closed_iff.mpr ⟨fun mem => ⟨known.hypothesis mem, fun t same => ?_⟩,
      fun hs => ⟨known.free hs, fun t same => ?_⟩, fun hs c S first => ⟨known.uses hs c S first.1, fun t same => ?_⟩,
      fun hs => ⟨known.stop hs, fun t same => ?_⟩,
      fun hs S rest first right => ⟨known.publish hs S rest first.1 right.1, fun t same => ?_⟩,
      fun hs S rest first right => ⟨known.also hs S rest first.1 right.1, fun t same => ?_⟩⟩
    · cases same
      exact (List.not_mem_nil mem).elim
    · cases same
    · cases same
    · cases same
      exact .inl rfl
    · cases same
      exact .inr (.inl ⟨S, rest, rfl, first.1, right.1⟩)
    · cases same
      exact .inr (.inr ⟨S, rest, rfl, first.1, right.1⟩)
end Publishing

/-! ## A run, and one that is refused -/

/-- The constants of the examples are numbers. -/
abbrev Named : Frame (Constructor.signature Terms Empty) := constants Terms (fun _ : Nat => ⟨"Name", name_arity⟩) Empty

abbrev common : CommonLaws (.ofList signature.constructors) (declared signature.judgments) (claims H) := .none _ _ _

/-- Three steps: `free` is published as `0`, then `uses 0` as `1`, and `uses 1` is only asked for. -/
def steps : List ((publishing Nat).Step) :=
  [.publish 0 free, .publish 1 (uses (constant 0)), .require (uses (constant 1))]

/-- In their article the constants are bound names. -/
theorem article_of_steps : (publishing Nat).articleOf steps =
    publish free (publish (uses (.var .zero)) (also (uses (.var .zero)) stop)) := by kernel_rfl

theorem new_uses {c d : Nat} (other : c ≠ d) : New d (uses (constant c) : T Named [] entry) :=
  congrArg uses ((act_constant _ _ _ c).trans ((bind_id _).trans (asVariable_other other)))

set_option smartUnfolding false in
/-- **The session accepts them.** Each entry may be published, given what was said of those before it. -/
theorem steps_accepted : (publishing Nat).Accepts common [] [] steps := by
  have known (A : List (Page.Line (.ofList signature.constructors) (declared signature.judgments) (claims H)
      fun _ : Nat => ⟨"Name", name_arity⟩)) :=
    closed_iff.mp ((pageOf signature).derivesBy_closed (B := Named)
      (I := (common.laws Named).instances (declared signature.judgments) ⊔ Page.Cited A))
  refine ⟨⟨List.not_mem_nil, fun _ _ => rfl⟩, (known _).free [], ⟨by decide, fun d out => new_uses ?_⟩,
    (known _).uses [] (constant 0) free (Page.cites_line common _
      (a := .closed (issued (constant 0) free : J Named [])) List.mem_cons_self), fun d out => new_uses ?_,
    (known _).uses [] (constant 1) (uses (constant 0)) (Page.cites_line common _
      (a := .closed (issued (constant 1) (uses (constant 0)) : J Named [])) List.mem_cons_self), trivial⟩
  · rintro rfl
    exact out List.mem_cons_self
  · rintro rfl
    exact out List.mem_cons_self

/-- What the page derives, with nothing given. -/
def Derivable (q : Query Judged Named) : Prop := ∀ D, ClosedSet D → D q

set_option smartUnfolding false in
/-- **So the article is right**, and nothing was taken from outside. -/
theorem article_right :
    Derivable ⟨[], [], checked (publish free (publish (uses (.var .zero)) (also (uses (.var .zero)) stop)))⟩ := by
  obtain ⟨C⟩ := exists_interpretation Named
  intro D closed
  refine article_of_steps ▸ ((publishing Nat).run_derivable C steps_accepted).2 D
    (((pageOf signature).closed_logic _ C D).mpr (closed_iff.mpr closed)) ?_
  rintro _ _ ⟨_, law⟩
  exact law.elim

theorem asked_injective {S S' : T F Γ entry} {rest rest' : T F Γ article}
    (same : checked (also S rest) = checked (also S' rest')) : S = S' := by
  cases same
  rfl

/-- **An entry that uses a name which nobody gave is refused.** The page does not derive an article that asks for it. -/
theorem unknown_name_refused (c : Nat) : ¬ Derivable ⟨[], [], checked (also (uses (constant c)) stop)⟩ := by
  intro derived
  refine (derived (fun q => q.hypotheses = [] → (∀ c S, q.conclusion ≠ issued c S) ∧
    (∀ c, q.conclusion ≠ admitted (uses c)) ∧ ∀ c rest, q.conclusion ≠ checked (also (uses c) rest)) ?_ rfl).2.2 _ _ rfl
  exact {
    hypothesis := fun {_ hs j} mem (none : hs = []) => by
      subst none
      exact (List.not_mem_nil mem).elim
    free := fun hs _ => ⟨fun _ _ => nofun, fun _ => nofun, fun _ _ => nofun⟩
    uses := fun hs c S first none => ((first none).1 c S rfl).elim
    stop := fun hs _ => ⟨fun _ _ => nofun, fun _ => nofun, fun _ _ => nofun⟩
    publish := fun hs S rest _ _ _ => ⟨fun _ _ => nofun, fun _ => nofun, fun _ _ => nofun⟩
    also := fun hs S rest first _ none => ⟨fun _ _ => nofun, fun _ => nofun, fun c _ same =>
      (first none).2.1 c (congrArg admitted (asked_injective same))⟩ }

end Mettapedia.Validation.GSLT.Articles
