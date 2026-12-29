module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSyntax
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenComparison
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenEliminator
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenCalls
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithFamilies

/-!
# Replaying conversion at a declared type

Natural recursion and based identity elimination share one comparison.
The three levels describe the natural motive, path carrier and path
motive respectively. Nonacceptance includes exhausted reduction; it
does not by itself prove inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConversionArticle

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeSyntax TypedEquality TypedEquality.Normalization
open ExecutableWrittenChecking NumbersWithIdentity

abbrev Input := Raw Tower.Head

/- Literal staging compares payload types in its original, smaller
theory. It does not gain a declaration of J through conversion. -/
section Literals

open TowerNumbersModel ExecutableTowerNumbersWeakHead
open Mettapedia.TypeTheory.UniverseLevel

variable (level : LevelExpr ℕ)

def compareAt {n : ℕ} (budget : ℕ) (Γ : SourceContext Tower.Head n)
    (x y T : ATm Tower.Head n) : Bool :=
  (comparison (TowerNumbersModel.setting level (fun _ => 0))
    (TowerNumbersModel.facts level) (TowerNumbersModel.roots level)
    (TowerNumbersModel.heads level) (TowerNumbersModel.algebra level)
    (ExecutableTowerNumbers.declaredTypesFormed level) (ExecutableTowerNumbers.choices level)
    (reducer level) budget Γ x y T).isSome

theorem compareAt_sound {n budget : ℕ}
    {Γ : SourceContext Tower.Head n} {x y T : ATm Tower.Head n}
    (yes : compareAt level budget Γ x y T = true) :
    AEqual (TowerNumbersModel.rules level) Γ.erase x y T.erase := by
  obtain ⟨cert, _⟩ := Option.isSome_iff_exists.mp yes
  exact cert.down.2.2

end Literals

variable (l : Levels)

def comparePaths {n : ℕ} (budget : ℕ) (Γ : SourceContext Tower.Head n)
    (x y T : ATm Tower.Head n) : Bool :=
  (comparison (setting l) (facts l) (roots l) (heads l) (algebra l)
    (formed l) (ExecutableNumbersWithIdentity.choices l)
    (ExecutableNumbersWithIdentity.reducer l) budget Γ x y T).isSome

def accepts (budget : ℕ) (x y T : Input) : Bool :=
  match decode 0 x, decode 0 y, decode 0 T with
  | some a, some b, some A => comparePaths l budget .nil a b A
  | _,_,_ => false

theorem comparePaths_sound {n budget : ℕ}
    {Γ : SourceContext Tower.Head n} {x y T : ATm Tower.Head n}
    (yes : comparePaths l budget Γ x y T = true) : Agreement (rules l) Γ x y T := by
  obtain ⟨cert, _⟩ := Option.isSome_iff_exists.mp yes
  exact cert.down

/-- Acceptance establishes both written typings at a formed type and
typed equality, with the original input recovered exactly. -/
theorem accepts_sound {budget : ℕ} {x y T : Input}
    (yes : accepts l budget x y T = true) :
    ∃ (a b A : ATm Tower.Head 0) (u : Tower.Head),
      encode a = x ∧ encode b = y ∧ encode A = T ∧
      (rules l).isUniverse u ∧ ATyped (rules l) .nil A (.head u) ∧
      AEqual (rules l) .nil a b A.erase := by
  unfold accepts at yes
  split at yes
  next a b A hx hy ht =>
    obtain ⟨_, ⟨u, univ, typing⟩, eq⟩ := comparePaths_sound l yes
    exact ⟨a,b,A,u,encode_decode hx,encode_decode hy,encode_decode ht,univ,typing,eq⟩
  next => contradiction

/-- The actual annotated method may replace a transport in an accepted
comparison when its evidence reduces to reflexivity, also under binders. -/
theorem method_agrees {n budget : ℕ} {Γ : SourceContext Tower.Head n}
    {A x P d y p z b T : ATm Tower.Head n}
    (yes : comparePaths l budget Γ (writtenJ J A x P d y p) b T = true)
    (path : ATm.Steps (rules l).computation (rules l).headEq p (.refl z)) :
    AEqual (rules l) Γ.erase d b T.erase := by
  obtain ⟨context, _, eq⟩ := comparePaths_sound l yes
  have step := (identity l).written_compute (RulesSub.refl _) (facts l)
    context.erase (roots l) (heads l) eq.1 path
  exact step.symm.trans eq

namespace Eliminators

open Mettapedia.TypeTheory.UniverseLevel (LevelExpr)
open TowerNumbersModel (num numRec ctors zero succ)

variable {n : ℕ} {Γ : Ctx Tower.Head n}
    {x : ATm Tower.Head n} {B : Tower.Head → Tm Tower.Head n}

/-- The result universe can vary. The input domains, including their
dependence on earlier inputs, stay fixed. -/
inductive Returns (l : Levels) : {n : ℕ} → Ctx Tower.Head n →
    (Tower.Head → Tm Tower.Head n) → Prop where
  | sort {n : ℕ} {Γ : Ctx Tower.Head n} : Returns l Γ Tm.head
  | bind {n : ℕ} {Γ : Ctx Tower.Head n}
      {A : Tm Tower.Head n} {D : Tower.Head → Tm Tower.Head (n+1)} :
      IsType (rules l) Γ A → Returns l (.snoc Γ A) D →
      Returns l Γ (fun v => .pi A (D v))

variable {l} {i j : LevelExpr ℕ}

theorem Returns.formed (r : Returns l Γ B) (i : LevelExpr ℕ) :
    IsType (rules l) Γ (B (.sort i)) := by
  induction r with
  | sort => exact ⟨_, .sort _, .headType (.sort _)⟩
  | bind dom _ ih =>
    obtain ⟨u,hu,a⟩ := dom
    obtain ⟨v,hv,b⟩ := ih
    obtain ⟨_,joined⟩ := (levels l).join_exists hu hv
    exact ⟨_, ((levels l).join_level joined).1, .piForm a hu b hv joined⟩

/-- The order on the result levels is reflected as well as preserved,
even for a neutral motive that takes a whole dependent telescope. -/
theorem Returns.below_iff (r : Returns l Γ B) (wf : CtxFormed (rules l) Γ) :
    Below (rules l) Γ (B (.sort i)) (B (.sort j)) ↔
      (rules l).cumulative (.sort i) (.sort j) := by
  induction r with
  | sort =>
    exact ⟨fun h => TypeLe.cumulative_of_heads (S := setting l) (facts l) (algebra l)
      wf (.of_below h) (.sort i) (IsType.refl (Returns.sort.formed (l := l) i)) rfl,
      fun h => .subUniv h⟩
  | bind dom tail ih =>
    have shape := Returns.bind dom tail
    constructor
    · intro h
      have parts := TypeLe.pi_parts (S := setting l) (facts l) (.of_below h)
        (shape.formed j) wf
      exact (ih (.snoc wf dom)).mp parts.2
    · intro h
      obtain ⟨_,hu,a⟩ := shape.formed i
      obtain ⟨_,hv,b⟩ := shape.formed j
      obtain ⟨_,hw,d⟩ := id dom
      exact .subPi a hu b hv (.refl d) hw ((ih (.snoc wf dom)).mpr h)

/-- Read a motive by opening its lambda binders. At a neutral head
or the last body, synthesize and compare with the remaining telescope.
The principal fragment excludes synthesis of reflexivity at a
non-rigid carrier. -/
inductive Reads (l : Levels) : {n : ℕ} → Ctx Tower.Head n → ATm Tower.Head n →
    (Tower.Head → Tm Tower.Head n) → LevelExpr ℕ → Prop where
  | synth {n : ℕ} {Γ : Ctx Tower.Head n} {B : Tower.Head → Tm Tower.Head n}
      {i : LevelExpr ℕ} {t T : Tm Tower.Head n} :
      Returns l Γ B → Synth (rules l) roles Γ t T →
      Algorithm (rules l) (.types Γ T (B (.sort i))) →
      Reads l Γ (.ofTm t) B i
  | bare {n : ℕ} {Γ : Ctx Tower.Head n} {i : LevelExpr ℕ}
      {A : Tm Tower.Head n} {D : Tower.Head → Tm Tower.Head (n+1)}
      {body : ATm Tower.Head (n+1)} :
      IsType (rules l) Γ A → Reads l (.snoc Γ A) body D i →
      Reads l Γ (.lamBare body) (fun v => .pi A (D v)) i
  | written {n : ℕ} {Γ : Ctx Tower.Head n} {i : LevelExpr ℕ}
      {A : Tm Tower.Head n} {D : Tower.Head → Tm Tower.Head (n+1)}
      {body : ATm Tower.Head (n+1)} {W : ATm Tower.Head n} {u : Tower.Head} :
      IsType (rules l) Γ A → ATyped (rules l) Γ W (.head u) → (rules l).isUniverse u →
      Algorithm (rules l) (.types Γ W.erase A) → Reads l (.snoc Γ A) body D i →
      Reads l Γ (.lamTyped W body) (fun v => .pi A (D v)) i

theorem Reads.shape (r : Reads l Γ x B i) : Returns l Γ B := by
  induction r with
  | synth r _ _ => exact r
  | bare dom _ ih | written dom _ _ _ _ ih => exact .bind dom ih

theorem Reads.exact_level (r : Reads l Γ x B i) (wf : CtxFormed (rules l) Γ) :
    ATyped (rules l) Γ x (B (.sort j)) ↔ (rules l).cumulative (.sort i) (.sort j) := by
  induction r with
  | synth shape syn comparison =>
    have unique : ∀ {h u v}, (rules l).headTyping h u → (rules l).headTyping h v → u = v := by
      intro h u v a b
      cases a <;> cases b <;> rfl
    obtain ⟨typed,principal⟩ := Synth.principal (S := setting l) (facts l) (algebra l) unique syn wf
    have eq := Algorithm.typeEq (S := setting l) (facts l) (roots l) (heads l) (algebra l)
      wf comparison (Typed.isType (S := setting l) typed wf) (shape.formed _)
    rw [← shape.below_iff wf]
    constructor
    · intro accepted
      have erased := accepted.erase
      rw [ATm.erase_ofTm] at erased
      exact .subTrans eq.symm.below (TypeLe.toBelow (principal erased) (shape.formed _))
    · intro le
      exact .sub (ATyped.convTypeEq (ATyped.ofTyped typed) eq) le
  | bare dom body ih =>
    obtain ⟨_,hu,pi⟩ := (Returns.bind dom body.shape).formed j
    exact ⟨fun h => (ih (.snoc wf dom)).mp (ATyped.lamBare_inv (S := setting l) (facts l) h wf),
      fun h => .lamBare pi hu ((ih (.snoc wf dom)).mpr h)⟩
  | written dom domain hu equal body ih =>
    exact ⟨fun h => (ih (.snoc wf dom)).mp
      (ATyped.lamTyped_inv (S := setting l) (facts l) h wf).2.2,
      fun h => writtenLambda (setting l) (facts l) (roots l) (heads l) (algebra l)
        wf domain hu equal ((Returns.bind dom body.shape).formed j) ((ih (.snoc wf dom)).mpr h)⟩

variable {P z step a A d y p : ATm Tower.Head n} {T : Tm Tower.Head n}

/-- Constructor order determines the telescope, independent of the
order of the two named alternatives on the surface. -/
def fold (P z step a : ATm Tower.Head n) : ATm Tower.Head n :=
  .app (.app (.app (.app (.const numRec) P) z) step) a

def nextCase (P : Tm Tower.Head n) : Tm Tower.Head n :=
  .pi (.const num) (.pi (.app (rename wk P) (.var 0))
    (.app (rename wk (rename wk P)) (.app (.const succ) (.var 1))))

private def arguments (P z step a : ATm Tower.Head n) : ATm.ASub Tower.Head 4 n :=
  Fin.cases a (Fin.cases step (Fin.cases z (Fin.cases P Fin.elim0)))

/-- Inversion and reconstruction for the natural family. Both written
methods have to check even if the major premise is already zero. -/
theorem fold_iff (wf : CtxFormed (rules l) Γ) :
    ATyped (rules l) Γ (fold P z step a) T ↔
      ATyped (rules l) Γ P (.pi (.const num) (.head (.sort l.number))) ∧
      ATyped (rules l) Γ z (.app P.erase (.const zero)) ∧
      ATyped (rules l) Γ step (nextCase P.erase) ∧
      ATyped (rules l) Γ a (.const num) ∧
      TypeLe (rules l) Γ (.app P.erase a.erase) T := by
  let Θ := recTele num (.sort l.number) ctors
  let σ := arguments P z step a
  have decl := (natural l).toRecursor.recDeclared
  constructor
  · intro typed
    have call : ATyped (rules l) Γ (writtenCall numRec Θ σ) T := typed
    have args := ATyped.writtenCall_inv (S := setting l) (facts l) wf Θ (recBody 2) decl call
    have erased := call.erase
    rw [erase_writtenCall numRec Θ σ] at erased
    have inv := Typed.telescope_inv (S := setting l) (facts l) wf Θ (recBody 2) decl erased
    exact ⟨args 3, args 2, args 1, args 0, inv.2.2⟩
  · rintro ⟨tP,tz,ts,ta,le⟩
    have args : ASubstMor (rules l) Θ Γ σ := by
      intro k
      refine Fin.cases ta (fun k => ?_) k
      refine Fin.cases ts (fun k => ?_) k
      refine Fin.cases tz (fun k => ?_) k
      exact Fin.cases tP (fun k => Fin.elim0 k) k
    have fn := ATyped.ofTyped ((natural l).toRecursor.rec_typing (Γ := Γ))
    exact ATyped.subsume (ATyped.writtenCall_intro (C := recBody 2) args fn) le

theorem recursion_level (wf : CtxFormed (rules l) Γ)
    (read : Reads l Γ P (fun v => .pi (.const num) (.head v)) i) :
    ATyped (rules l) Γ (fold P z step a) T ↔
      (rules l).cumulative (.sort i) (.sort l.number) ∧
      ATyped (rules l) Γ z (.app P.erase (.const zero)) ∧
      ATyped (rules l) Γ step (nextCase P.erase) ∧
      ATyped (rules l) Γ a (.const num) ∧
      TypeLe (rules l) Γ (.app P.erase a.erase) T :=
  (fold_iff wf).trans (and_congr_left' (read.exact_level wf))

/-- The required carrier and motive levels are tested separately. The
method is checked at reflexivity and the result at the actual path. -/
theorem path_levels (wf : CtxFormed (rules l) Γ)
    (carrier : Reads l Γ A Tm.head i)
    (motive : Reads l Γ P (motiveType A.erase x.erase) j) :
    ATyped (rules l) Γ (writtenJ J A x P d y p) T ↔
      (rules l).cumulative (.sort i) (.sort l.carrier) ∧
      ATyped (rules l) Γ x A.erase ∧
      (rules l).cumulative (.sort j) (.sort l.motive) ∧
      ATyped (rules l) Γ d (.app (.app P.erase x.erase) (.refl x.erase)) ∧
      ATyped (rules l) Γ y A.erase ∧
      ATyped (rules l) Γ p (.id A.erase x.erase y.erase) ∧
      TypeLe (rules l) Γ (.app (.app P.erase y.erase) p.erase) T := by
  refine Iff.trans ((identity l).written_iff (S := setting l) (RulesSub.refl _) (facts l) wf) ?_
  exact and_congr (carrier.exact_level wf)
    (and_congr_right' (and_congr_left' (motive.exact_level wf)))

/-- A module may contain many uses in different contexts. A demand
keeps the input domains of its own motive, even if its value will be
hidden from a client. -/
inductive Role where
  | recursion | carrier | motive
  deriving DecidableEq

def Role.level (l : Levels) : Role → LevelExpr ℕ
  | .recursion => l.number
  | .carrier => l.carrier
  | .motive => l.motive

structure Demand where
  arity : ℕ
  context : Ctx Tower.Head arity
  subject : ATm Tower.Head arity
  result : Tower.Head → Tm Tower.Head arity
  role : Role
  required : LevelExpr ℕ

def Demand.read (l : Levels) (q : Demand) : Prop :=
  CtxFormed (rules l) q.context ∧ Reads l q.context q.subject q.result q.required

def Demand.fits (l : Levels) (q : Demand) : Prop :=
  ATyped (rules l) q.context q.subject (q.result (.sort (q.role.level l)))

def requiredAt (r : Role) : List Demand → LevelExpr ℕ
  | [] => .const 0
  | q :: qs => if q.role = r then .max q.required (requiredAt r qs) else requiredAt r qs

/-- Each column is combined by maximum. No term, context or proof
has to move between the scopes of the individual demands. -/
theorem requiredAt_iff (qs : List Demand) (r : Role) (ρ : ℕ → ℕ) (bound : ℕ) :
    (requiredAt r qs).eval ρ ≤ bound ↔
      ∀ q ∈ qs, q.role = r → q.required.eval ρ ≤ bound := by
  induction qs with
  | nil => simp [requiredAt, LevelExpr.eval]
  | cons q qs ih =>
    by_cases h : q.role = r <;> simp [requiredAt, h, LevelExpr.eval, max_le_iff, ih]

theorem joint_iff {qs : List Demand} (read : ∀ q ∈ qs, q.read l) :
    (∀ q ∈ qs, q.fits l) ↔
      ∀ (r : Role) (ρ : ℕ → ℕ), (requiredAt r qs).eval ρ ≤ (r.level l).eval ρ := by
  constructor
  · intro yes r ρ
    apply (requiredAt_iff qs r ρ _).mpr
    intro q mem eq
    subst r
    obtain ⟨wf,analysed⟩ := read q mem
    exact ((analysed.exact_level (j := q.role.level l) wf).mp (yes q mem)) ρ
  · intro bounds q mem
    obtain ⟨wf,analysed⟩ := read q mem
    apply (analysed.exact_level (j := q.role.level l) wf).mpr
    intro ρ
    exact (requiredAt_iff qs q.role ρ _).mp (bounds q.role ρ) q mem rfl

/-- A large carrier still requires its own level when the motive
ignores both binders and reduction could discard the carrier. -/
theorem sort_read (k : ℕ) :
    Reads l Γ (.head (.sort (.const k))) Tm.head (.succ (.const k)) :=
  .synth (t := .head (.sort (.const k))) .sort (.head (.sort _))
    (.heads .refl .refl (.inl rfl))

theorem carrier_iff (r k m a : ℕ) :
    ATyped (rules ⟨.const r, .const k, .const m⟩) .nil
      (.head (.sort (.const a))) (.head (.sort (.const k))) ↔ a < k := by
  have eq := (sort_read (l := ⟨.const r, .const k, .const m⟩) (Γ := .nil) a).exact_level
    (j := .const k) .nil
  exact eq.trans ⟨fun h => h (fun _ => 0), fun h _ => h⟩

theorem small_carrier (r m : ℕ) {x P d y p : ATm Tower.Head 0} {T : Tm Tower.Head 0} :
    ¬ ATyped (rules ⟨.const r, .const 0, .const m⟩) .nil
      (writtenJ J (.head (.sort (.const 0))) x P d y p) T := by
  intro h
  let l : Levels := ⟨.const r,.const 0,.const m⟩
  have args := ((identity l).written_iff (S := setting l)
    (RulesSub.refl _) (facts l) .nil).mp h
  exact (Nat.lt_irrefl 0) ((carrier_iff r 0 m 0).mp args.1)

end Eliminators

namespace Calls

open WrittenChecking
open NumbersWithFamilies (Library)

variable {v : Levels} (s : Library v) {n : ℕ} {Γ : SourceContext Tower.Head n}
    {x y A : ATm Tower.Head n} {U : Tm Tower.Head n}

/-- Mathematical reading of SameOperator, SameInput, FirstElim,
SecondElim and CompareCall for scoped terms. The graph certifies the
public equality. The neutral comparison also records the particular
intermediate result U. A graph alone does not specify that choice. -/
theorem article_iff (start : (CommonCall.root x).isSome)
    (dx : directed x .synth = true) (dy : directed y .synth = true)
    (da : directed A .synth = true) :
    (Γ.Formed (NumbersWithFamilies.rules s) ∧
      CommonCall.AtResult (NumbersWithFamilies.rules s) Γ.erase x y A U) ↔
    (∃ rows i, ExecutableNumbersWithFamilies.Articles.verify s (.equal Γ x y A) rows i = true) ∧
      Algorithm (NumbersWithFamilies.rules s) (.neutral Γ.erase x.erase y.erase U) := by
  rw [← ExecutableNumbersWithFamilies.Articles.equal_iff]
  unfold Agreement
  rw [and_assoc, and_assoc]
  apply and_congr_right
  intro wf
  exact CommonCall.result_iff (S := NumbersWithFamilies.setting s)
    (NumbersWithFamilies.facts s) (NumbersWithFamilies.roots s)
    (NumbersWithFamilies.heads s) (NumbersWithFamilies.algebra s) (NumbersWithFamilies.formed s)
    (by intro h i j a b; cases a <;> cases b <;> rfl) (NumbersWithFamilies.complete s)
    wf.erase start ((directed_iff _).mp dx) ((directed_iff _).mp dy) ((directed_iff _).mp da)

/-- From a verified graph alone, two neutral calls have a common
written derivation in a single extension by fresh variables. This also
covers comparison of functions by application at a fresh variable. -/
theorem from_article (dx : directed x .synth = true) (dy : directed y .synth = true)
    (da : directed A .synth = true)
    (nx : Neutral (NumbersWithFamilies.roles s) x.erase)
    (ny : Neutral (NumbersWithFamilies.roles s) y.erase)
    {rows i} (accepted : ExecutableNumbersWithFamilies.Articles.verify s
      (.equal Γ x y A) rows i = true) :
    ∃ (m : ℕ) (Δ : Ctx Tower.Head m) (ρ : Ren n m) (V : Tm Tower.Head m),
      CtxFormed (NumbersWithFamilies.rules s) Δ ∧ CtxRen Γ.erase Δ ρ ∧ Function.Injective ρ ∧
      CommonCall.AtResult (NumbersWithFamilies.rules s) Δ
        (ATm.rename ρ x) (ATm.rename ρ y) (ATm.rename ρ A) V := by
  obtain ⟨wf,⟨_,hu,ty⟩,eq⟩ := (ExecutableNumbersWithFamilies.Articles.equal_iff s Γ x y A).mpr
    ⟨rows,i,accepted⟩
  exact CommonCall.of_agreement (S := NumbersWithFamilies.setting s)
    (NumbersWithFamilies.facts s) (NumbersWithFamilies.roots s)
    (NumbersWithFamilies.heads s) (NumbersWithFamilies.algebra s)
    (by intro h i j a b; cases a <;> cases b <;> rfl) (NumbersWithFamilies.complete s)
    wf.erase ((directed_iff _).mp dx) ((directed_iff _).mp dy) ((directed_iff _).mp da)
    nx ny hu ty eq

#print axioms article_iff
#print axioms from_article

end Calls

end Mettapedia.Languages.MeTTa.Relay.ConversionArticle
