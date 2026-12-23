module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesInferences
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesSymbols
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesTheory

/-!
# Terms of simple type theory as expressions of the example

A term of the λΠ-calculus over the constants of `simpleTypes` is written with the operations of the page
(`encode`): the constant `Prf` is the operation `Prf`, and so for the other eight. A term may also have constants that
the signature does not declare. They are written as names of the frame (`names`), of which no inference of the page
says anything; in a frame without names there are none of them.

The core of the page writes all constants as names. `toCore` and `fromCore` are the two changes of symbols between
the example and the core, and they send what is written in the one way to what is written in the other
(`toCore_encode`, `fromCore_encode`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms)
open GuardedPremises (Query Facts)

variable {V N : Type} {Γ : List (Ty H V)}

/-! ## Writing terms -/

/-- A frame that has a name for each element of `N`, for further constants. -/
abbrev names (N : Type) : Frame (Constructor.signature Terms V) := ⟨N, fun _ => ([], expr)⟩

/-! `further` says how a constant is written that simple type theory does not have: as a name, if there is one. -/

variable (further : String → Option N)

/-- **A constant as an expression**: the nine constants of simple type theory are the operations of the page. -/
def constant (c : String) : T (names (V := V) N) Γ expr :=
  match c with
  | "Set" => set
  | "El" => el
  | "Prop" => prop
  | "Prf" => prf
  | "imp" => imp
  | "all" => all
  | "i" => i
  | "o" => o
  | "arr" => arr
  | c => match further c with
    | some n => .op (.inr (.mk n)) .nil
    | none => prop

/-- A sort of the calculus as a universe of the page. -/
def universeOf : LF.Srt → T (names (V := V) N) Γ univ
  | .type => type
  | .kind => kind

/-- An expression for each index. -/
abbrev Choice (N : Type) (Γ : List (Ty H V)) := Nat → T (names (V := V) N) Γ expr

/-- Below a binder: the new variable, and the earlier expressions weakened. -/
def Choice.bound (κ : Choice N Γ) : Choice N (expr :: Γ)
  | 0 => .var .zero
  | i + 1 => weaken (S := ParameterTerms Terms (names N)) (κ i)

/-- A term as an expression of the page. -/
def encode : {Γ : List (Ty H V)} → Choice N Γ → LF.Term → T (names (V := V) N) Γ expr
  | _, κ, .var i => κ i
  | _, _, .con c => constant further c
  | _, _, .srt s => sort (universeOf s)
  | _, κ, .pi A P => Pi (encode κ A) (encode κ.bound P)
  | _, κ, .lam A t => Lam (encode κ A) (encode κ.bound t)
  | _, κ, .app f a => App (encode κ f) (encode κ a)

/-- The variables of a context as expressions. Indices beyond the context are never used. -/
def variableAt : (Δ : Ctx) → Choice N (scopeOf (V := V) Δ)
  | [] => fun _ => sort type
  | _ :: Δ => (variableAt Δ).bound

/-- The hypothesis `x ∈ A` for every variable of the context. -/
def hypotheses : (Δ : Ctx) → Facts Judged (names (V := V) N) (scopeOf Δ)
  | [] => []
  | A :: Δ => assuming (encode further (variableAt Δ) A) (hypotheses Δ)

/-! ## The example with the symbols of the core -/

/-- The symbol of the core for a symbol of the example: the nine constants are names there. -/
def coreSymbol (spelled : N → String) : {s : Ty H V} → (ParameterTerms Terms (names N)).Op s →
    (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).Op s
  | _, .inr (.mk n) => .inr (.mk (spelled n))
  | _, .inl ⟨.lambda a b, h⟩ => .inl ⟨.lambda a b, h⟩
  | _, .inl ⟨.multiLambda a b n, h⟩ => .inl ⟨.multiLambda a b n, h⟩
  | _, .inl ⟨.substitute a b, h⟩ => .inl ⟨.substitute a b, h⟩
  | _, .inl ⟨.collection k a n, h⟩ => .inl ⟨.collection k a n, h⟩
  | _, .inl ⟨.declared ⟨.inr p, τ⟩, h⟩ => .inl ⟨.declared ⟨.inr p, τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (0 : Fin 15), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (0 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (1 : Fin 15), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (1 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (2 : Fin 15), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (2 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (3 : Fin 15), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (3 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (4 : Fin 15), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (4 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (5 : Fin 15), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (5 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (6 : Fin 15), _⟩, rfl⟩ => .inr (.mk "Prop")
  | _, .inl ⟨.declared ⟨.inl (7 : Fin 15), _⟩, rfl⟩ => .inr (.mk "Prf")
  | _, .inl ⟨.declared ⟨.inl (8 : Fin 15), _⟩, rfl⟩ => .inr (.mk "imp")
  | _, .inl ⟨.declared ⟨.inl (9 : Fin 15), _⟩, rfl⟩ => .inr (.mk "all")
  | _, .inl ⟨.declared ⟨.inl (10 : Fin 15), _⟩, rfl⟩ => .inr (.mk "Set")
  | _, .inl ⟨.declared ⟨.inl (11 : Fin 15), _⟩, rfl⟩ => .inr (.mk "El")
  | _, .inl ⟨.declared ⟨.inl (12 : Fin 15), _⟩, rfl⟩ => .inr (.mk "i")
  | _, .inl ⟨.declared ⟨.inl (13 : Fin 15), _⟩, rfl⟩ => .inr (.mk "o")
  | _, .inl ⟨.declared ⟨.inl (14 : Fin 15), _⟩, rfl⟩ => .inr (.mk "arr")

theorem coreSymbol_places (spelled : N → String) : ∀ {s : Ty H V} (o : (ParameterTerms Terms (names N)).Op s),
    ((ParameterTerms Terms (names N)).arity o : List (List (Ty H V) × Ty H V)) =
      (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).arity (coreSymbol spelled o)
  | _, .inr (.mk _) => rfl
  | _, .inl ⟨.lambda _ _, _⟩ => rfl
  | _, .inl ⟨.multiLambda _ _ _, _⟩ => rfl
  | _, .inl ⟨.substitute _ _, _⟩ => rfl
  | _, .inl ⟨.collection _ _ _, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inr _, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩ => by
    change Fin 15 at i
    fin_cases i <;> rfl

/-- **The example with the symbols of the core.** -/
def toCore (spelled : N → String) : Symbols (names (V := V) N) DeduktiLogicSource.names :=
  ⟨coreSymbol spelled, coreSymbol_places spelled⟩

/-! ## The core with the symbols of the example -/

/-- The operation of the example for a constant. -/
def symbol (c : String) : (ParameterTerms Terms (names (V := V) N)).Op expr :=
  match c with
  | "Set" => .inl ⟨.declared ⟨.inl (10 : Fin 15), noSorts⟩, rfl⟩
  | "El" => .inl ⟨.declared ⟨.inl (11 : Fin 15), noSorts⟩, rfl⟩
  | "Prop" => .inl ⟨.declared ⟨.inl (6 : Fin 15), noSorts⟩, rfl⟩
  | "Prf" => .inl ⟨.declared ⟨.inl (7 : Fin 15), noSorts⟩, rfl⟩
  | "imp" => .inl ⟨.declared ⟨.inl (8 : Fin 15), noSorts⟩, rfl⟩
  | "all" => .inl ⟨.declared ⟨.inl (9 : Fin 15), noSorts⟩, rfl⟩
  | "i" => .inl ⟨.declared ⟨.inl (12 : Fin 15), noSorts⟩, rfl⟩
  | "o" => .inl ⟨.declared ⟨.inl (13 : Fin 15), noSorts⟩, rfl⟩
  | "arr" => .inl ⟨.declared ⟨.inl (14 : Fin 15), noSorts⟩, rfl⟩
  | c => match further c with
    | some n => .inr (.mk n)
    | none => .inl ⟨.declared ⟨.inl (6 : Fin 15), noSorts⟩, rfl⟩

/-- It is an expression without arguments. -/
theorem symbol_places (c : String) :
    ([] : List (List (Ty H V) × Ty H V)) = (ParameterTerms Terms (names N)).arity (symbol further c) := by
  unfold symbol
  split <;> try rfl
  split <;> rfl

/-- The symbol of the example for a symbol of the core. -/
def exampleSymbol : {s : Ty H V} → (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).Op s →
    (ParameterTerms Terms (names N)).Op s
  | _, .inr (.mk c) => symbol further c
  | _, .inl ⟨.lambda a b, h⟩ => .inl ⟨.lambda a b, h⟩
  | _, .inl ⟨.multiLambda a b n, h⟩ => .inl ⟨.multiLambda a b n, h⟩
  | _, .inl ⟨.substitute a b, h⟩ => .inl ⟨.substitute a b, h⟩
  | _, .inl ⟨.collection k a n, h⟩ => .inl ⟨.collection k a n, h⟩
  | _, .inl ⟨.declared ⟨.inr p, τ⟩, h⟩ => .inl ⟨.declared ⟨.inr p, τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (0 : Fin 6), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (0 : Fin 15), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (1 : Fin 6), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (1 : Fin 15), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (2 : Fin 6), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (2 : Fin 15), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (3 : Fin 6), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (3 : Fin 15), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (4 : Fin 6), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (4 : Fin 15), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl (5 : Fin 6), τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (5 : Fin 15), τ⟩, h⟩

theorem exampleSymbol_places : ∀ {s : Ty H V}
    (o : (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).Op s),
      ((ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).arity o :
        List (List (Ty H V) × Ty H V)) =
        (ParameterTerms Terms (names N)).arity (exampleSymbol further o)
  | _, .inr (.mk c) => symbol_places further c
  | _, .inl ⟨.lambda _ _, _⟩ => rfl
  | _, .inl ⟨.multiLambda _ _ _, _⟩ => rfl
  | _, .inl ⟨.substitute _ _, _⟩ => rfl
  | _, .inl ⟨.collection _ _ _, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inr _, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩ => by
    change Fin 6 at i
    fin_cases i <;> rfl

/-- **The core with the symbols of the example.** -/
def fromCore : Symbols (DeduktiLogicSource.names (V := V)) (names N) :=
  ⟨exampleSymbol further, exampleSymbol_places further⟩

/-! ## What is written goes over into what is written -/

/-- The constants of simple type theory. -/
def constants : List String := ["Set", "El", "Prop", "Prf", "imp", "all", "i", "o", "arr"]

/-- Every constant that occurs in the term satisfies `P`. -/
def Over (P : String → Prop) : LF.Term → Prop
  | .var _ => True
  | .con c => P c
  | .srt _ => True
  | .pi A B => Over P A ∧ Over P B
  | .lam A t => Over P A ∧ Over P t
  | .app f a => Over P f ∧ Over P a

theorem Over.mono {P Q : String → Prop} (h : ∀ c, P c → Q c) : ∀ {t : LF.Term}, Over P t → Over Q t
  | .var _, _ => trivial
  | .con c, p => h c p
  | .srt _, _ => trivial
  | .pi _ _, p => ⟨p.1.mono h, p.2.mono h⟩
  | .lam _ _, p => ⟨p.1.mono h, p.2.mono h⟩
  | .app _ _, p => ⟨p.1.mono h, p.2.mono h⟩

variable (spelled : N → String)

/-- The constant is one of simple type theory, or it is written as a name that is spelled like it. -/
def Written (c : String) : Prop := c ∈ constants ∨ (further c).map spelled = some c

section
variable {further spelled}

theorem toCore_constant {c : String} (h : Written further spelled c) :
    (toCore spelled).term (constant (V := V) (Γ := Γ) further c) = DeduktiLogicSource.constant c := by
  unfold constant
  split <;> try rfl
  have other : (further c).map spelled = some c := by
    refine h.resolve_left ?_
    simp_all [constants]
  split
  · next n found =>
    rw [found] at other
    exact congrArg DeduktiLogicSource.constant (Option.some.inj other)
  · next missing =>
    rw [missing] at other
    cases other

theorem toCore_universeOf (s : LF.Srt) :
    (toCore spelled).term (universeOf (V := V) (Γ := Γ) s) = DeduktiLogicSource.universeOf s := by cases s <;> rfl

theorem toCore_bound (κ : Choice (V := V) N Γ) :
    (fun i => (toCore spelled).term (κ.bound i)) =
      DeduktiLogicSource.Choice.bound fun i => (toCore spelled).term (κ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (toCore spelled).term_weaken (κ i)

/-- **A term of the calculus, written for the example, is the term written for the core.** -/
theorem toCore_encode : {t : LF.Term} → Over (Written further spelled) t → {Γ : List (Ty H V)} → (κ : Choice N Γ) →
    (toCore spelled).term (encode further κ t) =
      DeduktiLogicSource.encode (fun i => (toCore spelled).term (κ i)) t
  | .var _, _, _, _ => rfl
  | .con _, h, _, _ => toCore_constant h
  | .srt s, _, _, _ => congrArg DeduktiLogicSource.sort (toCore_universeOf s)
  | .pi _ P, h, _, κ => congrArg₂ DeduktiLogicSource.Pi (toCore_encode h.1 κ)
      ((toCore_encode h.2 κ.bound).trans (congrArg (DeduktiLogicSource.encode · P) (toCore_bound κ)))
  | .lam _ t, h, _, κ => congrArg₂ DeduktiLogicSource.Lam (toCore_encode h.1 κ)
      ((toCore_encode h.2 κ.bound).trans (congrArg (DeduktiLogicSource.encode · t) (toCore_bound κ)))
  | .app _ _, h, _, κ => congrArg₂ DeduktiLogicSource.App (toCore_encode h.1 κ) (toCore_encode h.2 κ)

theorem toCore_assuming (A : T (names (V := V) N) Γ expr) (hs : Facts Judged (names N) Γ) :
    (toCore spelled).facts (assuming A hs) =
      DeduktiLogicSource.assuming ((toCore spelled).term A) ((toCore spelled).facts hs) :=
  congrArg₂ List.cons (congrArg (DeduktiLogicSource.typed (.var .zero)) ((toCore spelled).term_weaken A))
    ((toCore spelled).facts_weaken [expr] hs)

theorem toCore_variableAt : ∀ (Δ : Ctx) (i : Nat),
    (toCore spelled).term (variableAt (V := V) Δ i) = DeduktiLogicSource.variableAt Δ i
  | [], _ => rfl
  | _ :: Δ, i => (congrFun (toCore_bound (variableAt Δ)) i).trans
      (congrArg (fun κ : DeduktiLogicSource.Choice (scopeOf Δ) => κ.bound i) (funext (toCore_variableAt Δ)))

theorem toCore_written {Δ : Ctx} {t : LF.Term} (h : Over (Written further spelled) t) :
    (toCore spelled).term (encode (V := V) further (variableAt Δ) t) =
      DeduktiLogicSource.encode (DeduktiLogicSource.variableAt Δ) t :=
  (toCore_encode h _).trans
    (congrArg (DeduktiLogicSource.encode · t) (funext (toCore_variableAt Δ)))

theorem toCore_hypotheses : ∀ {Δ : Ctx}, (∀ A ∈ Δ, Over (Written further spelled) A) →
    (toCore spelled).facts (hypotheses (V := V) further Δ) = DeduktiLogicSource.hypotheses Δ
  | [], _ => rfl
  | A :: _, h => (toCore_assuming _ _).trans (congrArg₂ DeduktiLogicSource.assuming
      (toCore_written (h A List.mem_cons_self))
      (toCore_hypotheses fun B mem => h B (List.mem_cons_of_mem _ mem)))
end

section
variable {further}

theorem op_nil {o o' : (ParameterTerms Terms (names (V := V) N)).Op expr} (same : o = o')
    (h : ([] : List (List (Ty H V) × Ty H V)) = (ParameterTerms Terms (names N)).arity o)
    (h' : ([] : List (List (Ty H V) × Ty H V)) = (ParameterTerms Terms (names N)).arity o') :
    (.op o (castArgsArity (T := ParameterTerms Terms (names N)) h .nil) : T (names N) Γ expr) =
      .op o' (castArgsArity (T := ParameterTerms Terms (names N)) h' .nil) := by
  subst same
  rfl

theorem fromCore_constant (c : String) :
    (fromCore further).term (DeduktiLogicSource.constant (V := V) (Γ := Γ) c) = constant further c := by
  unfold constant
  split <;> try rfl
  next notSet notEl notProp notPrf notImp notAll notI notO notArr =>
    have other : symbol (V := V) further c = match further c with
        | some n => .inr (.mk n)
        | none => .inl ⟨.declared ⟨.inl (6 : Fin 15), noSorts⟩, rfl⟩ := by
      simp only [symbol]
    split
    · next n found =>
      rw [found] at other
      exact op_nil other (symbol_places further c) rfl
    · next missing =>
      rw [missing] at other
      exact op_nil other (symbol_places further c) rfl

theorem fromCore_universeOf (s : LF.Srt) :
    (fromCore further).term (DeduktiLogicSource.universeOf (V := V) (Γ := Γ) s) = universeOf s := by
  cases s <;> rfl

theorem fromCore_bound (κ : DeduktiLogicSource.Choice Γ) :
    (fun i => (fromCore (V := V) further).term (DeduktiLogicSource.Choice.bound κ i)) =
      Choice.bound fun i => (fromCore further).term (κ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (fromCore further).term_weaken (κ i)

/-- **A term of the calculus, written for the core, is the term written for the example.** -/
theorem fromCore_encode : (t : LF.Term) → {Γ : List (Ty H V)} → (κ : DeduktiLogicSource.Choice Γ) →
    (fromCore further).term (DeduktiLogicSource.encode κ t) =
      encode further (fun i => (fromCore further).term (κ i)) t
  | .var _, _, _ => rfl
  | .con c, _, _ => fromCore_constant c
  | .srt s, _, _ => congrArg sort (fromCore_universeOf s)
  | .pi A P, _, κ => congrArg₂ Pi (fromCore_encode A κ)
      ((fromCore_encode P κ.bound).trans (congrArg (encode further · P) (fromCore_bound κ)))
  | .lam A t, _, κ => congrArg₂ Lam (fromCore_encode A κ)
      ((fromCore_encode t κ.bound).trans (congrArg (encode further · t) (fromCore_bound κ)))
  | .app f a, _, κ => congrArg₂ App (fromCore_encode f κ) (fromCore_encode a κ)

theorem fromCore_assuming (A : DeduktiLogicSource.T (DeduktiLogicSource.names (V := V)) Γ expr)
    (hs : Facts DeduktiLogicSource.Judged DeduktiLogicSource.names Γ) :
    (fromCore further).facts (DeduktiLogicSource.assuming A hs) =
      assuming ((fromCore further).term A) ((fromCore further).facts hs) :=
  congrArg₂ List.cons (congrArg (typed (.var .zero)) ((fromCore further).term_weaken A))
    ((fromCore further).facts_weaken [expr] hs)

theorem fromCore_variableAt : ∀ (Δ : Ctx) (i : Nat),
    (fromCore further).term (DeduktiLogicSource.variableAt (V := V) Δ i) = variableAt Δ i
  | [], _ => rfl
  | _ :: Δ, i => (congrFun (fromCore_bound (DeduktiLogicSource.variableAt Δ)) i).trans
      (congrArg (fun κ : Choice N (scopeOf Δ) => κ.bound i) (funext (fromCore_variableAt Δ)))

theorem fromCore_written (Δ : Ctx) (t : LF.Term) :
    (fromCore further).term (DeduktiLogicSource.encode (V := V) (DeduktiLogicSource.variableAt Δ) t) =
      encode further (variableAt Δ) t :=
  (fromCore_encode t _).trans (congrArg (encode further · t) (funext (fromCore_variableAt Δ)))

theorem fromCore_hypotheses : ∀ Δ : Ctx,
    (fromCore further).facts (DeduktiLogicSource.hypotheses (V := V) Δ) = hypotheses further Δ
  | [] => rfl
  | A :: Δ => (fromCore_assuming _ _).trans
      (congrArg₂ assuming (fromCore_written Δ A) (fromCore_hypotheses Δ))
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
