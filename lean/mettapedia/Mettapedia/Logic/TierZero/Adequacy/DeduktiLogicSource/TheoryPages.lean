module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.InferencesInSymbols

/-!
# The constants of a theory on Dedukti's page

A theory adds to the logic of Dedukti constants, each with its type, and equations between terms. On the page a
constant is an operation without arguments, with an inference for its type, and an equation has unknowns:

    max . |- "max" : Expr;
    max_commutative . a:Expr, b:Expr |- (App (App (max) a) b) = (App (App (max) b) a);
    max_type . |- (max) ∈ (Pi (Level) ^a.(Pi (Level) ^b.(Level)));

The logic itself has no such operations. There the constants are names, and a signature gives their types and the
equations. `toLogic` writes a term of the page with the symbols of the logic, and `fromLogic` goes the other way. Each
undoes the other (`toLogic_undoes`, `fromLogic_undoes`), because the only names on the page are those of the constants
that the theory does not have.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Theories
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory RewriteRule)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.OSLF.MeTTaIL.Syntax (SyntaxItem)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms frame)
open FamilyFormation (Reading)
open ParametricDecode (Declarations)
open SimpleTypes (Symbols Operations otherPage Over)

/-! ## Constants as operations -/

/-- The declaration of a constant: an expression without arguments, written by its name. -/
def constantScheme (c : String) : Scheme H Constructor := ⟨[], by decide, ⟨c, [], expr, [.terminal c]⟩⟩

section
variable {U : Type} {e : Scheme H Constructor} {c : String} (same : e = constantScheme c)
include same

theorem result_constant (τ : Parameter e.names → Ty H U) : e.body.result.subst τ = expr := by
  subst same
  rfl

theorem places_constant (τ : Parameter e.names → Ty H U) :
    ((Constructor.fields e.body).map (Field.map (Ty.subst τ))).map Field.arity = [] := by
  subst same
  rfl

theorem sorts_constant (τ τ' : Parameter e.names → Ty H U) : τ = τ' := by
  subst same
  exact funext fun ⟨_, mem⟩ => absurd mem List.not_mem_nil

theorem no_sorts (x : Parameter e.names) : False := by
  subst same
  exact List.not_mem_nil x.property
end

variable (cs : List String)

/-- The operations of the logic, and the constants. -/
def constructors : List (Scheme H Constructor) := DeduktiLogicSource.constructors ++ cs.map constantScheme

/-- The operations of the page together with those of the framework. -/
abbrev Terms : Schemes H Constructor := CollectionSplices.extend (.ofList (constructors cs))

theorem constructors_length : (constructors cs).length = cs.length + 6 := by
  rw [constructors, List.length_append, List.length_map, Nat.add_comm]
  rfl

theorem inside {n : Nat} (small : n < 6) : n < (constructors cs).length := by
  rw [constructors_length]
  exact Nat.lt_of_lt_of_le small (Nat.le_add_left 6 _)

/-- The operation of a constant, by its place in the list. The six operations of the logic come first. -/
def place (j : Fin cs.length) : (Terms cs).Site :=
  .inl ⟨j.val + 6, by rw [constructors_length]; exact Nat.add_lt_add_right j.isLt 6⟩

theorem entry_place (j : Fin cs.length) : (Terms cs).entry (place cs j) = constantScheme (cs.get j) :=
  (show (Terms cs).entry (place cs j) = (cs.map constantScheme).get ⟨j.val, by rw [List.length_map]; exact j.isLt⟩
    from rfl).trans (by simp)

variable {cs} {U V : Type}

/-- The sort arguments of a constant, as the reader supplies them. There are none. -/
def noArguments (j : Fin cs.length) : Parameter ((Terms cs).entry (place cs j)).names → Ty H U :=
  fun x => ([] : List (Ty H U)).get ⟨((Terms cs).entry (place cs j)).names.idxOf x.val,
    (no_sorts (entry_place cs j) x).elim⟩

/-- **The operation of a constant.** -/
def symbol (j : Fin cs.length) : (Constructor.signature (Terms cs) U).Op expr :=
  ⟨.declared ⟨place cs j, noArguments j⟩, result_constant (entry_place cs j) _⟩

theorem symbol_places (j : Fin cs.length) :
    ([] : List (List (Ty H U) × Ty H U)) = (Constructor.signature (Terms cs) U).arity (symbol j) :=
  (places_constant (entry_place cs j) _).symm

/-- However its sort arguments are given, it is the same operation. -/
theorem symbol_eq (j : Fin cs.length) (τ : Parameter ((Terms cs).entry (place cs j)).names → Ty H U)
    (h : (Constructor.Operator.declared ⟨place cs j, τ⟩ : Constructor.Operator (Terms cs) U).result = expr) :
    symbol j = ⟨.declared ⟨place cs j, τ⟩, h⟩ :=
  Subtype.ext (congrArg (fun τ => Constructor.Operator.declared ⟨place cs j, τ⟩)
    (sorts_constant (entry_place cs j) _ _))

/-! ## The operations of the logic -/

/-- An operation of the logic on the page of the theory. -/
def operation : {s : Ty H U} → (Constructor.signature DeduktiLogicSource.Terms U).Op s →
    (Constructor.signature (Terms cs) U).Op s
  | _, ⟨.lambda a b, h⟩ => ⟨.lambda a b, h⟩
  | _, ⟨.multiLambda a b n, h⟩ => ⟨.multiLambda a b n, h⟩
  | _, ⟨.substitute a b, h⟩ => ⟨.substitute a b, h⟩
  | _, ⟨.collection k a n, h⟩ => ⟨.collection k a n, h⟩
  | _, ⟨.declared ⟨.inr p, τ⟩, h⟩ => ⟨.declared ⟨.inr p, τ⟩, h⟩
  | _, ⟨.declared ⟨.inl (0 : Fin 6), τ⟩, h⟩ => ⟨.declared ⟨.inl ⟨0, inside cs (by decide)⟩, τ⟩, h⟩
  | _, ⟨.declared ⟨.inl (1 : Fin 6), τ⟩, h⟩ => ⟨.declared ⟨.inl ⟨1, inside cs (by decide)⟩, τ⟩, h⟩
  | _, ⟨.declared ⟨.inl (2 : Fin 6), τ⟩, h⟩ => ⟨.declared ⟨.inl ⟨2, inside cs (by decide)⟩, τ⟩, h⟩
  | _, ⟨.declared ⟨.inl (3 : Fin 6), τ⟩, h⟩ => ⟨.declared ⟨.inl ⟨3, inside cs (by decide)⟩, τ⟩, h⟩
  | _, ⟨.declared ⟨.inl (4 : Fin 6), τ⟩, h⟩ => ⟨.declared ⟨.inl ⟨4, inside cs (by decide)⟩, τ⟩, h⟩
  | _, ⟨.declared ⟨.inl (5 : Fin 6), τ⟩, h⟩ => ⟨.declared ⟨.inl ⟨5, inside cs (by decide)⟩, τ⟩, h⟩

theorem operation_places : ∀ {s : Ty H U} (o : (Constructor.signature DeduktiLogicSource.Terms U).Op s),
    ((Constructor.signature DeduktiLogicSource.Terms U).arity o : List (List (Ty H U) × Ty H U)) =
      (Constructor.signature (Terms cs) U).arity (operation o)
  | _, ⟨.lambda _ _, _⟩ => rfl
  | _, ⟨.multiLambda _ _ _, _⟩ => rfl
  | _, ⟨.substitute _ _, _⟩ => rfl
  | _, ⟨.collection _ _ _, _⟩ => rfl
  | _, ⟨.declared ⟨.inr _, _⟩, _⟩ => rfl
  | _, ⟨.declared ⟨.inl i, τ⟩, rfl⟩ => by
    change Fin 6 at i
    fin_cases i <;> rfl

/-- A change of sorts does not change which operation it is. -/
theorem operation_change (σ : U → Ty H V) : ∀ {s : Ty H U}
    (o : (Constructor.signature DeduktiLogicSource.Terms U).Op s),
      (Constructor.change (Terms cs) σ).opMap (operation o) =
        operation ((Constructor.change DeduktiLogicSource.Terms σ).opMap o)
  | _, ⟨.lambda _ _, _⟩ => rfl
  | _, ⟨.multiLambda _ _ _, _⟩ => rfl
  | _, ⟨.substitute _ _, _⟩ => rfl
  | _, ⟨.collection _ _ _, _⟩ => rfl
  | _, ⟨.declared ⟨.inr _, _⟩, _⟩ => rfl
  | _, ⟨.declared ⟨.inl i, τ⟩, rfl⟩ => by
    change Fin 6 at i
    fin_cases i <;> rfl

/-- **The operations of the logic are operations of the page.** -/
def operations (U : Type) : Operations DeduktiLogicSource.Terms (Terms cs) U := ⟨operation, operation_places⟩

/-! ## Between the page and the logic -/

variable (cs) in
/-- On the page a constant that the theory does not have is a name. -/
abbrev names : Frame (Constructor.signature (Terms cs) V) := ⟨{c : String // c ∉ cs}, fun _ => ([], expr)⟩

theorem expr_of_place (j : Fin cs.length) {τ : Parameter ((Terms cs).entry (place cs j)).names → Ty H U} {s : Ty H U}
    (h : (Constructor.Operator.declared ⟨place cs j, τ⟩ : Constructor.Operator (Terms cs) U).result = s) : expr = s :=
  (result_constant (entry_place cs j) τ).symm.trans h

/-- A symbol of the page in the logic: a constant is a name there. -/
def logicSymbol : {s : Ty H V} → (ParameterTerms (Terms cs) (names cs)).Op s →
    (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).Op s
  | _, .inr (.mk c) => .inr (.mk c.val)
  | _, .inl ⟨.lambda a b, h⟩ => .inl ⟨.lambda a b, h⟩
  | _, .inl ⟨.multiLambda a b n, h⟩ => .inl ⟨.multiLambda a b n, h⟩
  | _, .inl ⟨.substitute a b, h⟩ => .inl ⟨.substitute a b, h⟩
  | _, .inl ⟨.collection k a n, h⟩ => .inl ⟨.collection k a n, h⟩
  | _, .inl ⟨.declared ⟨.inr p, τ⟩, h⟩ => .inl ⟨.declared ⟨.inr p, τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (0 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (1 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (2 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (3 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl ⟨4, _⟩, τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (4 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl ⟨5, _⟩, τ⟩, h⟩ => .inl ⟨.declared ⟨.inl (5 : Fin 6), τ⟩, h⟩
  | _, .inl ⟨.declared ⟨.inl ⟨n + 6, lt⟩, τ⟩, h⟩ =>
    have small : n < cs.length := Nat.lt_of_add_lt_add_right (lt_of_lt_of_eq lt (constructors_length cs))
    expr_of_place ⟨n, small⟩ (τ := τ) h ▸ .inr (.mk (cs.get ⟨n, small⟩))

/-- A symbol of the logic on the page: the constants of the theory are its operations. -/
def pageSymbol : {s : Ty H V} → (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).Op s →
    (ParameterTerms (Terms cs) (names cs)).Op s
  | _, .inr (.mk c) => if h : c ∈ cs then .inl (symbol ⟨cs.idxOf c, List.idxOf_lt_length_of_mem h⟩)
    else .inr (.mk ⟨c, h⟩)
  | _, .inl o => .inl (operation o)

theorem pageSymbol_mem {c : String} (h : c ∈ cs) :
    pageSymbol (V := V) (.inr (.mk c)) = .inl (symbol ⟨cs.idxOf c, List.idxOf_lt_length_of_mem h⟩) := dite_eq_left h

theorem pageSymbol_other {c : String} (h : c ∉ cs) :
    pageSymbol (V := V) (.inr (.mk c)) = .inr (.mk ⟨c, h⟩) := dite_eq_right h

theorem pageSymbol_get (distinct : cs.Nodup) (j : Fin cs.length) :
    pageSymbol (V := V) (.inr (.mk (cs.get j))) = .inl (symbol j) := by
  have here : cs.idxOf (cs.get j) = j.val := distinct.idxOf_getElem j.val j.isLt
  have same : (⟨cs.idxOf (cs.get j), List.idxOf_lt_length_of_mem (List.get_mem cs j)⟩ : Fin cs.length) = j :=
    Fin.ext here
  exact (pageSymbol_mem (List.get_mem cs j)).trans (congrArg (fun j => Sum.inl (symbol j)) same)

theorem logicSymbol_symbol (j : Fin cs.length) :
    logicSymbol (V := V) (.inl (symbol j)) = .inr (.mk (cs.get j)) := rfl

/-- **Every symbol of the logic comes back.** -/
theorem logicSymbol_pageSymbol : ∀ {s : Ty H V}
    (o : (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).Op s),
      logicSymbol (cs := cs) (pageSymbol o) = o
  | _, .inr (.mk c) => by
    by_cases h : c ∈ cs
    · exact (congrArg logicSymbol (pageSymbol_mem h)).trans ((logicSymbol_symbol _).trans
        (congrArg (fun c : String => (.inr (.mk c) :
          (ParameterTerms DeduktiLogicSource.Terms (DeduktiLogicSource.names (V := V))).Op expr))
          (List.getElem_idxOf (List.idxOf_lt_length_of_mem h))))
    · exact congrArg logicSymbol (pageSymbol_other h)
  | _, .inl ⟨.lambda _ _, _⟩ => rfl
  | _, .inl ⟨.multiLambda _ _ _, _⟩ => rfl
  | _, .inl ⟨.substitute _ _, _⟩ => rfl
  | _, .inl ⟨.collection _ _ _, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inr _, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩ => by
    change Fin 6 at i
    fin_cases i <;> rfl

/-- A constant of the theory comes back as well. -/
theorem pageSymbol_place (distinct : cs.Nodup) (j : Fin cs.length)
    {τ : Parameter ((Terms cs).entry (place cs j)).names → Ty H V} {s : Ty H V} (same : expr = s)
    (h : (Constructor.Operator.declared ⟨place cs j, τ⟩ : Constructor.Operator (Terms cs) V).result = s) :
    pageSymbol (same ▸ .inr (.mk (cs.get j))) = .inl ⟨.declared ⟨place cs j, τ⟩, h⟩ := by
  subst same
  exact (pageSymbol_get distinct j).trans (congrArg Sum.inl (symbol_eq j τ h))

/-- **Every symbol of the page comes back.** -/
theorem pageSymbol_logicSymbol (distinct : cs.Nodup) : ∀ {s : Ty H V} (o : (ParameterTerms (Terms cs) (names cs)).Op s),
    pageSymbol (logicSymbol o) = o
  | _, .inr (.mk c) => pageSymbol_other c.property
  | _, .inl ⟨.lambda _ _, _⟩ => rfl
  | _, .inl ⟨.multiLambda _ _ _, _⟩ => rfl
  | _, .inl ⟨.substitute _ _, _⟩ => rfl
  | _, .inl ⟨.collection _ _ _, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inr _, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl ⟨4, _⟩, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl ⟨5, _⟩, _⟩, _⟩ => rfl
  | _, .inl ⟨.declared ⟨.inl ⟨n + 6, lt⟩, _⟩, h⟩ => pageSymbol_place distinct
      ⟨n, Nat.lt_of_add_lt_add_right (lt_of_lt_of_eq lt (constructors_length cs))⟩ _ h

theorem name_places (n : (names (V := V) cs).Names) :
    ([] : List (List (Ty H V) × Ty H V)) = (ParameterTerms (Terms cs) (names cs)).arity (.inr (.mk n)) := rfl

theorem pageSymbol_places : ∀ {s : Ty H V}
    (o : (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).Op s),
      ((ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).arity o : List (List (Ty H V) × Ty H V)) =
        (ParameterTerms (Terms cs) (names cs)).arity (pageSymbol o)
  | _, .inr (.mk c) => by
    by_cases h : c ∈ cs
    · exact (symbol_places _).trans (congrArg (ParameterTerms (Terms cs) (names cs)).arity (pageSymbol_mem h)).symm
    · exact (name_places ⟨c, h⟩).trans
        (congrArg (ParameterTerms (Terms cs) (names cs)).arity (pageSymbol_other h).symm)
  | _, .inl o => operation_places o

/-- A constant of the logic has no arguments on the page either. -/
theorem constant_places (c : String) : ([] : List (List (Ty H V) × Ty H V)) =
    (ParameterTerms (Terms cs) (names cs)).arity (pageSymbol (.inr (.mk c))) :=
  Eq.trans (b := (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).arity (.inr (.mk c))) rfl
    (pageSymbol_places (cs := cs) (.inr (.mk c)))

theorem logicSymbol_places (distinct : cs.Nodup) {s : Ty H V} (o : (ParameterTerms (Terms cs) (names cs)).Op s) :
    ((ParameterTerms (Terms cs) (names cs)).arity o : List (List (Ty H V) × Ty H V)) =
      (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).arity (logicSymbol o) :=
  (congrArg (ParameterTerms (Terms cs) (names cs)).arity (pageSymbol_logicSymbol distinct o)).symm.trans
    (pageSymbol_places (logicSymbol o)).symm

/-- **The page with the symbols of the logic.** -/
def toLogic (distinct : cs.Nodup) : Symbols (names (V := V) cs) DeduktiLogicSource.names :=
  ⟨logicSymbol, logicSymbol_places distinct⟩

variable (cs) in
/-- **The logic with the symbols of the page.** -/
def fromLogic : Symbols (DeduktiLogicSource.names (V := V)) (names cs) := ⟨pageSymbol, pageSymbol_places⟩

theorem toLogic_undoes (distinct : cs.Nodup) : Symbols.Undoes (fromLogic (V := V) cs) (toLogic distinct) :=
  fun o => logicSymbol_pageSymbol o

theorem fromLogic_undoes (distinct : cs.Nodup) : Symbols.Undoes (toLogic (V := V) distinct) (fromLogic cs) :=
  fun o => pageSymbol_logicSymbol distinct o

/-- An operation of the logic goes over into the same operation, at any sorts. -/
theorem fromLogic_agrees (σ : U → Ty H V) :
    SimpleTypes.Agree (Operations.same _ U) (operations U) (fromLogic (V := V) cs) σ :=
  fun o => congrArg Sum.inl (operation_change σ o).symm

theorem toLogic_agrees (distinct : cs.Nodup) (σ : U → Ty H V) :
    SimpleTypes.Agree (operations U) (Operations.same _ U) (toLogic (V := V) distinct) σ :=
  fun o => (congrArg (fun o => logicSymbol (cs := cs) (.inl o)) (operation_change σ o)).trans
    (logicSymbol_pageSymbol (.inl ((Constructor.change DeduktiLogicSource.Terms σ).opMap o)))

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Theories
