module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Terms
public import Mettapedia.GSLT.Dedukti.SumRules
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# What a file may tell Dedukti's kernel

The kernel is told what a file declares, and `Tells Θ` says what may be told of a signature `Θ`. Everything is told for
all hypotheses and all expressions of the kernel's page.

* A constant has its type, and a defined constant is its definition.
* A symbol is associative and commutative, or has a unit, if `Θ` has the equations that say so.
* A rewrite rule is told as an inference with premises. The premises compute parts of the left side, compare the places
  of a variable that stands there twice, or say that a part does not mention a bound variable. They can speak about
  terms below binders. The inference may be told if the premises say enough: from them it has to follow, without the
  signature, that the left side is equal to the left side of the rule, and the right side to its right side, for the
  same values of the variables.
* About the judgments without a claim anything may be told.

`follows_told`: everything that may be told follows from the signature, if its premises do. `tells_stable`: it can be
used at every place.

Whether an inference may be told for a rule does not depend on other rules, and not on the way in which a program finds
the premises. The section on equations has the steps with which it is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory RewriteRule)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit)
open CodedDerivations (Concerns numberOf part withRules)
open FamilyFormation (Instances forall_nil forall_two written writtenAt writtenAtVar writtenAt_eq writtenHyps_eq)
open SuppliedJudgments (moved moved_unit)
open FamilyFormation.WrittenOut (T noSorts)
open DeduktiLogicSource (variableAt encode)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Equations between larger terms -/

theorem part_fits : fits (withRules kernel (part kernel.rules places)) = true := own_part.part_fits

/-- The inference with this name, among those with a claim. -/
scoped macro "inference% " name:str : term =>
  `((⟨evaluated% (places.idxOf (inferenceNames.idxOf $name)), by decide +kernel⟩ :
    Fin (withRules kernel (part kernel.rules places)).rules.length))

section
set_option smartUnfolding false

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty K V)}
  {S : Lines B} {D : Query Judged B → Prop} (hold : logic.DefinitionsHold meanings S D) {hs : Facts Judged B Γ}
include hold

/-- Where the definitions hold with some lines, they hold with fewer lines. -/
theorem holds_fewer {S' : Lines B} (fewer : ∀ j, S' j → S j) : logic.DefinitionsHold meanings S' D where
  logic := hold.logic
  defined := hold.defined
  unfolded := hold.unfolded
  cuts := hold.cuts
  further := by
    obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ _).mp hold.further
    refine (Instances.holds_sup _ _ _).mpr ⟨laws, ?_⟩
    rintro _ _ ⟨hs, i, given, rfl⟩
    exact lines _ _ (.line hs ⟨i, fewer i given, rfl⟩)

theorem equal_refl (t : T B Γ expr) : D ⟨Γ, hs, equals t t⟩ := (CodedDerivations.definitions_equality hold).refl hs t

theorem equal_symm {l r : T B Γ expr} (h : D ⟨Γ, hs, equals l r⟩) : D ⟨Γ, hs, equals r l⟩ :=
  (CodedDerivations.definitions_equality hold).symm h

theorem equal_trans {l m r : T B Γ expr} (h : D ⟨Γ, hs, equals l m⟩) (k : D ⟨Γ, hs, equals m r⟩) :
    D ⟨Γ, hs, equals l r⟩ :=
  (CodedDerivations.definitions_equality hold).trans h k

omit hold in
/-- Hypotheses moved below no binder are the same. -/
theorem unweakened {j : J B Γ} (h : D ⟨Γ, hs, j⟩) : D ⟨Γ, hs.map (·.weaken []), j⟩ :=
  (congrArg (fun hs => D ⟨Γ, hs, j⟩) (writtenHyps_eq hs)).mpr h

/-- Products of equal parts are equal. -/
theorem equal_Pi {A A' : T B Γ expr} {P P' : T B (expr :: Γ) expr} (h : D ⟨Γ, hs, equals A A'⟩)
    (k : D ⟨expr :: Γ, raisedAll [expr] hs, equals P P'⟩) : D ⟨Γ, hs, equals (Pi A P) (Pi A' P')⟩ :=
  (CodedDerivations.definitions_equality hold).congr (.inl ⟨.declared ⟨.inl (operation% "Pi"), noSorts⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened h, k⟩)

/-- Abstractions of equal parts are equal. -/
theorem equal_Lam {A A' : T B Γ expr} {t t' : T B (expr :: Γ) expr} (h : D ⟨Γ, hs, equals A A'⟩)
    (k : D ⟨expr :: Γ, raisedAll [expr] hs, equals t t'⟩) : D ⟨Γ, hs, equals (Lam A t) (Lam A' t')⟩ :=
  (CodedDerivations.definitions_equality hold).congr (.inl ⟨.declared ⟨.inl (operation% "Lam"), noSorts⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened h, k⟩)

/-- Applications of equal parts are equal. -/
theorem equal_App {f f' a a' : T B Γ expr} (h : D ⟨Γ, hs, equals f f'⟩) (k : D ⟨Γ, hs, equals a a'⟩) :
    D ⟨Γ, hs, equals (App f a) (App f' a')⟩ :=
  (CodedDerivations.definitions_equality hold).congr (.inl ⟨.declared ⟨.inl (operation% "App"), noSorts⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened h, unweakened k⟩)

/-- β at any expressions: `(λx:A. t[x]) a == t[a]`. -/
theorem equal_beta [DecidableEq V] (A : T B Γ expr) (t : T B (expr :: Γ) expr) (a : T B Γ expr) :
    D ⟨Γ, hs, equals (App (Lam A t) a) (inst (S := ParametricSource.ParameterTerms Terms B) t a)⟩ :=
  kernel_sound.use hold part_fits (inference% "Beta") hs
    (kernel! (noSorts : Parameter [] → Ty K V)) (kernel! (A, t, a, ()))
    (.trans (b := equationSupplied (AppAt supplied (LamAt supplied (written A) (writtenAtVar t)) (written a))
        (writtenAt (written a) t)) (by kernel_rfl)
      (by simp only [supplied_eq, equationSupplied_eq, writtenAt_eq, FamilyFormation.written_eq,
        FamilyFormation.writtenAtVar_eq]))
    (asks := []) (by kernel_rfl) (forall_nil.mpr trivial)
end

/-! ## The declarations of a signature, for any expressions -/

variable {V : Type} {Γ : List (Ty K V)} {hs : Facts Judged (names (V := V)) Γ}

section
variable {Θ : Theory} (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) [DecidableEq V]
include bodies types

set_option smartUnfolding false

/-- **A constant has its type.** -/
theorem follows_constant {c : String} {A : LF.Term} (found : Θ.constType c = some A) (κ : Choice Γ) :
    Follows Θ ⟨Γ, hs, declares (constant c) (instanceAt κ A)⟩ := by
  obtain ⟨C₀⟩ := exists_interpretation (DeduktiLogicSource.names (V := V))
  have follows := follows_typed (Γ := []) (hs := []) bodies types C₀ ((DeduktiLogicSource.derives_all C₀ Θ).2.2 _ _
    (.constant [] (variableAt []) found) fun _ mem => (List.not_mem_nil mem).elim)
  have moved := follows_cut (atChoice [] κ) (hs' := hs) follows fun _ mem => (List.not_mem_nil mem).elim
  refine (declares_iff (follows_holds Θ)).mpr ?_
  exact cast (congrArg₂ (fun t A => Follows Θ ⟨Γ, hs, typed t A⟩) (bind_closed (P := .con c) .con κ)
    (bind_closed (types c A found) κ)) moved

/-- **A defined constant is its definition.** -/
theorem follows_definition {c : String} {t : LF.Term} (found : Θ.body c = some t) (κ : Choice Γ) :
    Follows Θ ⟨Γ, hs, equals (constant c) (instanceAt κ t)⟩ := by
  obtain ⟨C₀⟩ := exists_interpretation (DeduktiLogicSource.names (V := V))
  have follows := follows_equation (Γ := []) (hs := []) bodies types C₀ ((DeduktiLogicSource.derives_all C₀ Θ).2.2 _ _
    (.definition [] (variableAt []) found) fun _ mem => (List.not_mem_nil mem).elim)
  have moved := follows_cut (atChoice [] κ) (hs' := hs) follows fun _ mem => (List.not_mem_nil mem).elim
  exact cast (congrArg₂ (fun t A => Follows Θ ⟨Γ, hs, equals t A⟩) (bind_closed (P := .con c) .con κ)
    (bind_closed (bodies c t found) κ)) moved

/-- **A rewrite rule, where its variables stand for any expressions of the kernel's page.** -/
theorem follows_instance {r : RewriteRule} (member : Θ.rule r) (κ : Choice Γ) :
    Follows Θ ⟨Γ, hs, equals (instanceAt κ r.lhs) (instanceAt κ r.rhs)⟩ := by
  obtain ⟨C₀⟩ := exists_interpretation (DeduktiLogicSource.names (V := V))
  obtain ⟨n, left⟩ := DeduktiLogicSource.exists_scope r.lhs
  obtain ⟨m, right⟩ := DeduktiLogicSource.exists_scope r.rhs
  let Δ : Ctx := List.replicate (max n m) (.srt .type)
  have long : Δ.length = max n m := List.length_replicate
  have follows := follows_equation bodies types C₀ ((DeduktiLogicSource.derives_all C₀ Θ).2.2 _ _
    (.rule [] (variableAt Δ) member) fun _ mem => (List.not_mem_nil mem).elim)
  have moved := follows_cut (atChoice Δ κ) (hs' := hs) follows fun _ mem => (List.not_mem_nil mem).elim
  have side {P : LF.Term} (inScope : LF.WellScoped (max n m) P) :
      bind (atChoice Δ κ) (read (encode (variableAt Δ) P)) = instanceAt κ P :=
    (bind_read_encode P _ _).trans (instanceAt_congr inScope fun i short => bind_atChoice Δ κ i (long ▸ short))
  exact cast (congrArg₂ (fun l r => Follows Θ ⟨Γ, hs, equals l r⟩)
    (side (left.mono (Nat.le_max_left n m))) (side (right.mono (Nat.le_max_right n m)))) moved
end

/-! ## Symbols that are associative and commutative -/

section
variable {Θ : Theory} (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) [DecidableEq V]
include bodies types

set_option smartUnfolding false

/-- What the file says of a symbol that is associative and commutative. -/
theorem follows_ac {c : String} (declared : Θ.IsSum c) : Follows Θ ⟨Γ, hs, ac (constant c)⟩ := by
  refine (ac_iff (follows_holds Θ)).mpr ⟨?_, ?_⟩
  · let κ : Choice ([expr, expr] ++ Γ) := fun | 0 => .var .zero | _ => .var (.succ .zero)
    exact kernel! follows_instance (hs := raisedAll [expr, expr] hs) bodies types declared.commutes κ
  · let κ : Choice ([expr, expr, expr] ++ Γ) := fun
      | 0 => .var .zero | 1 => .var (.succ .zero) | _ => .var (.succ (.succ .zero))
    exact kernel! follows_instance (hs := raisedAll [expr, expr, expr] hs) bodies types declared.associates κ

/-- What it says of a unit. -/
theorem follows_unit {c : String} {u : LF.Term} (declared : Θ.HasUnit c u) (κ : Choice Γ) :
    Follows Θ ⟨Γ, hs, unitOf (constant c) (instanceAt κ u)⟩ := by
  refine (unit_iff (follows_holds Θ)).mpr ?_
  have follows := follows_instance (hs := raisedAll [expr] hs) bodies types declared.absorbs κ.bound
  have moved : instanceAt κ.bound u = weaken (S := ParametricSource.ParameterTerms Terms names) (instanceAt κ u) :=
    instanceAt_weaken declared.closed κ
  exact cast (congrArg (fun u => Follows Θ ⟨expr :: Γ, raisedAll [expr] hs,
    equals (App (App (constant c) (.var .zero)) u) (.var .zero)⟩) moved) follows
end

/-! ## Steps

What follows from the premises of an inference, without the signature, is proved with these steps. -/

section
variable {Θ : Theory}

set_option smartUnfolding false

/-- What follows without the signature follows from every signature. -/
theorem Follows.of_empty {q : Query Judged (names (V := V))} (follows : Follows .empty q) : Follows Θ q := by
  refine fun D hold => follows D (holds_fewer hold ?_)
  rintro _ ⟨_, line, -⟩
  cases line with
  | constant found => cases found
  | definition found => cases found
  | rule member => exact member.elim

theorem Follows.refl (t : T (names (V := V)) Γ expr) : Follows Θ ⟨Γ, hs, equals t t⟩ :=
  equal_refl (follows_holds Θ) t

theorem Follows.symm {l r : T (names (V := V)) Γ expr} (h : Follows Θ ⟨Γ, hs, equals l r⟩) :
    Follows Θ ⟨Γ, hs, equals r l⟩ := equal_symm (follows_holds Θ) h

theorem Follows.trans {l m r : T (names (V := V)) Γ expr} (h : Follows Θ ⟨Γ, hs, equals l m⟩)
    (k : Follows Θ ⟨Γ, hs, equals m r⟩) : Follows Θ ⟨Γ, hs, equals l r⟩ := equal_trans (follows_holds Θ) h k

theorem Follows.pi {A A' : T (names (V := V)) Γ expr} {P P' : T names (expr :: Γ) expr}
    (h : Follows Θ ⟨Γ, hs, equals A A'⟩) (k : Follows Θ ⟨expr :: Γ, raisedAll [expr] hs, equals P P'⟩) :
    Follows Θ ⟨Γ, hs, equals (Pi A P) (Pi A' P')⟩ := equal_Pi (follows_holds Θ) h k

theorem Follows.lam {A A' : T (names (V := V)) Γ expr} {t t' : T names (expr :: Γ) expr}
    (h : Follows Θ ⟨Γ, hs, equals A A'⟩) (k : Follows Θ ⟨expr :: Γ, raisedAll [expr] hs, equals t t'⟩) :
    Follows Θ ⟨Γ, hs, equals (Lam A t) (Lam A' t')⟩ := equal_Lam (follows_holds Θ) h k

theorem Follows.app {f f' a a' : T (names (V := V)) Γ expr} (h : Follows Θ ⟨Γ, hs, equals f f'⟩)
    (k : Follows Θ ⟨Γ, hs, equals a a'⟩) : Follows Θ ⟨Γ, hs, equals (App f a) (App f' a')⟩ :=
  equal_App (follows_holds Θ) h k

section
variable [DecidableEq V]

theorem Follows.beta (A : T (names (V := V)) Γ expr) (t : T names (expr :: Γ) expr) (a : T names Γ expr) :
    Follows Θ ⟨Γ, hs, equals (App (Lam A t) a) (inst (S := ParametricSource.ParameterTerms Terms names) t a)⟩ :=
  equal_beta (follows_holds Θ) A t a

/-- A part has been computed. -/
theorem Follows.head {e w : T (names (V := V)) Γ expr} (h : Follows Θ ⟨Γ, hs, head e w⟩) :
    Follows Θ ⟨Γ, hs, equals e w⟩ := (head_iff (follows_holds Θ)).mp h

/-- A part has been computed below some binders. -/
theorem Follows.inside {k : T (names (V := V)) Γ depth} {e w : T names Γ expr}
    (h : Follows Θ ⟨Γ, hs, inside k e w⟩) : Follows Θ ⟨Γ, hs, equals e w⟩ := (inside_iff (follows_holds Θ)).mp h

/-- Two places have been compared. -/
theorem Follows.same {a b : T (names (V := V)) Γ expr} (h : Follows Θ ⟨Γ, hs, same a b⟩) :
    Follows Θ ⟨Γ, hs, equals a b⟩ := (same_iff (follows_holds Θ)).mp h

/-- A part has been computed to one that does not mention the variable of the binder above it. -/
theorem Follows.without {t : T (names (V := V)) (expr :: Γ) expr} {u : T names Γ expr}
    (h : Follows Θ ⟨Γ, hs, without t u⟩) : Follows Θ
      ⟨expr :: Γ, raisedAll [expr] hs, equals t (weaken (S := ParametricSource.ParameterTerms Terms names) u)⟩ :=
  (without_iff (follows_holds Θ)).mp h

/-- A part has been computed to a sum. -/
theorem Follows.flat {c e : T (names (V := V)) Γ expr} {k : T names Γ size} {w : T names Γ expr}
    (h : Follows Θ ⟨Γ, hs, flat c e k w⟩) : Follows Θ ⟨Γ, hs, equals e w⟩ := (flat_iff (follows_holds Θ)).mp h

/-- One part of a sum has been taken. -/
theorem Follows.taken {c : T (names (V := V)) Γ expr} {k : T names Γ size} {e x : T names Γ expr} {m : T names Γ size}
    {r : T names Γ expr} (h : Follows Θ ⟨Γ, hs, taken c k e x m r⟩) :
    Follows Θ ⟨Γ, hs, equals e (App (App c x) r)⟩ := (taken_iff (follows_holds Θ)).mp h
end
end

/-! ## What a file may tell -/

set_option smartUnfolding false in
/-- **What a file may tell the kernel of a signature.** -/
inductive Tells (Θ : Theory) : Instances Judged (names (V := V))
  /-- A constant has its type. -/
  | constant {c : String} {A : LF.Term} (found : Θ.constType c = some A) {Γ : List (Ty K V)}
      (hs : Facts Judged (names (V := V)) Γ) (κ : Choice Γ) : Tells Θ [] ⟨Γ, hs, declares (constant c) (instanceAt κ A)⟩
  /-- A defined constant can be replaced by its definition. -/
  | definition {c : String} {t : LF.Term} (found : Θ.body c = some t) {Γ : List (Ty K V)}
      (hs : Facts Judged (names (V := V)) Γ) (κ : Choice Γ) : Tells Θ [] ⟨Γ, hs, fires (constant c) (instanceAt κ t)⟩
  /-- `left` can be replaced by `right` where the premises hold. They have to say enough: from them it follows, without
  the signature, that `left` is the left side of a rewrite rule and `right` its right side, where the variables of the
  rule stand for `κ`. -/
  | rewrite {r : RewriteRule} (member : Θ.rule r) {Γ : List (Ty K V)} (hs : Facts Judged (names (V := V)) Γ)
      {premises : Facts Judged (names (V := V)) Γ} {left right : T names Γ expr} (κ : Choice Γ)
      (claims : ∀ j ∈ premises, claimed (numberOf formers j) = true)
      (first : Follows .empty ⟨Γ, premises, equals left (instanceAt κ r.lhs)⟩)
      (second : Follows .empty ⟨Γ, premises, equals (instanceAt κ r.rhs) right⟩) :
      Tells Θ (premises.map fun j => ⟨Γ, hs, j⟩) ⟨Γ, hs, fires left right⟩
  /-- A symbol is associative and commutative. -/
  | sum {c : String} (declared : Θ.IsSum c) {Γ : List (Ty K V)} (hs : Facts Judged (names (V := V)) Γ) :
      Tells Θ [] ⟨Γ, hs, ac (constant c)⟩
  /-- It has a unit. -/
  | unit {c : String} {u : LF.Term} (declared : Θ.HasUnit c u) {Γ : List (Ty K V)}
      (hs : Facts Judged (names (V := V)) Γ) (κ : Choice Γ) : Tells Θ [] ⟨Γ, hs, unitOf (constant c) (instanceAt κ u)⟩
  /-- Anything can be told about a judgment without a claim. -/
  | claimless {ps : List (Query Judged (names (V := V)))} {q : Query Judged (names (V := V))}
      (nothing : ¬ Concerns formers claimed q) : Tells Θ ps q

section
variable {Θ : Theory}

set_option smartUnfolding false

/-- What is told about a judgment with a claim asks only for such judgments. -/
theorem tells_asked {ps : List (Query Judged (names (V := V)))} {q : Query Judged (names (V := V))}
    (told : Tells Θ ps q) (here : Concerns formers claimed q) : ∀ p ∈ ps, Concerns formers claimed p := by
  cases told with
  | rewrite _ _ _ claims _ _ =>
    intro p mem
    obtain ⟨j, there, rfl⟩ := List.mem_map.mp mem
    exact claims j there
  | claimless nothing => exact absurd here nothing
  | _ => exact fun _ mem => (List.not_mem_nil mem).elim

/-- **Everything that may be told follows from the signature**, if its premises do. -/
theorem follows_told (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) [DecidableEq V]
    {ps : List (Query Judged (names (V := V)))} {q : Query Judged (names (V := V))} (told : Tells Θ ps q)
    (here : Concerns formers claimed q) (given : ∀ p ∈ ps, Follows Θ p) : Follows Θ q := by
  cases told with
  | constant found hs κ => exact follows_constant bodies types found κ
  | definition found hs κ => exact (fires_iff (follows_holds Θ)).mpr (follows_definition bodies types found κ)
  | rewrite member hs κ _ first second =>
    have made {j} (follows : Follows .empty ⟨_, _, j⟩) : Follows Θ ⟨_, hs, j⟩ :=
      cast (congrArg (fun j => Follows Θ ⟨_, hs, j⟩) (moved_unit j)) (follows_cut (unit names) follows.of_empty
        fun h mem => cast (congrArg (fun j => Follows Θ ⟨_, hs, j⟩) (moved_unit h).symm)
          (given _ (List.mem_map_of_mem mem)))
    exact (fires_iff (follows_holds Θ)).mpr
      ((made first).trans ((follows_instance bodies types member κ).trans (made second)))
  | sum declared hs => exact follows_ac bodies types declared
  | unit declared hs κ => exact follows_unit bodies types declared κ
  | claimless nothing => exact absurd here nothing

/-- **What a file may tell can be used at every place**: in every context, for other expressions, and wherever its
hypotheses are known. -/
theorem tells_stable (Θ : Theory) : (Tells (V := V) Θ).Stable := by
  intro G D knows holds ps q told given Δ δ hs' known
  have nothing_asked : ∀ p ∈ ([] : List (Query Judged (names (V := V)))), D p := fun _ mem =>
    (List.not_mem_nil mem).elim
  cases told with
  | constant found hs κ =>
    refine cast (congrArg (fun j => D ⟨Δ, hs', j⟩) ?_)
      (holds _ _ (.constant found hs' fun i => bind δ (κ i)) nothing_asked)
    rw [← bind_instanceAt]
    kernel_rfl
  | definition found hs κ =>
    refine cast (congrArg (fun j => D ⟨Δ, hs', j⟩) ?_)
      (holds _ _ (.definition found hs' fun i => bind δ (κ i)) nothing_asked)
    rw [← bind_instanceAt]
    kernel_rfl
  | @rewrite r member Γ hs premises left right κ claims first second =>
    have made {l r : T names Γ expr} (follows : Follows .empty ⟨Γ, premises, equals l r⟩) :
        Follows .empty ⟨Δ, premises.map (moved δ), equals (bind δ l) (bind δ r)⟩ :=
      cast (congrArg (fun j => Follows .empty ⟨Δ, premises.map (moved δ), j⟩) (by kernel_rfl))
        (follows_cut δ follows fun h mem => follows_assumed (List.mem_map_of_mem mem))
    have instanced := holds _ _ (.rewrite member hs' (premises := premises.map (moved δ)) (left := bind δ left)
      (right := bind δ right) (fun i => bind δ (κ i)) (fun j mem => by
        obtain ⟨j, there, rfl⟩ := List.mem_map.mp mem
        exact claims j there) (bind_instanceAt δ κ r.lhs ▸ made first) (bind_instanceAt δ κ r.rhs ▸ made second))
      fun p mem => by
        obtain ⟨_, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨j, there, rfl⟩ := List.mem_map.mp inside
        exact given _ (List.mem_map_of_mem there) Δ δ hs' known
    exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (by kernel_rfl)) instanced
  | sum declared hs => exact holds _ _ (.sum declared hs') nothing_asked
  | unit declared hs κ =>
    refine cast (congrArg (fun j => D ⟨Δ, hs', j⟩) ?_)
      (holds _ _ (.unit declared hs' fun i => bind δ (κ i)) nothing_asked)
    rw [← bind_instanceAt]
    kernel_rfl
  | claimless nothing => exact holds _ _ (.claimless (ps := []) nothing) nothing_asked
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
