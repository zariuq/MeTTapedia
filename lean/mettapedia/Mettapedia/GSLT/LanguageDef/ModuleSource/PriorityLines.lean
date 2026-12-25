module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The lines which order the operators do not touch the language

A line such as `priorities left Mul > left Add;` says how a text is grouped and nothing about the
language itself. `Module.withoutPriorities` removes the lines of a module.

* `elaborateWithLogic_withoutPriorities`: a module and the module without its lines elaborate to the
  same language with the same logic layer, over libraries with and without their lines. The one
  difference is that a module can be refused for its lines.
* `elaborate_withoutPriorities`: whenever a module elaborates, it does so without its lines too, to the
  same language.
* `elaboratePriorities_withoutPriorities`: without lines no operator is ordered.

`PriorityOrder.reading_not_determined` is the other half: the language does not say how a text is
grouped, so the lines cannot be found again from it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource

/-! ## Removing the lines -/

/-- A block without the lines which order the operators. -/
def Block.withoutPriorities : Block → Block
  | .terms rules bare _ => .terms rules bare []
  | .presentation rows => .presentation (rows.filter fun row => row.priorities?.isNone)
  | block => block

mutual
  /-- A theory expression without the lines of its blocks. -/
  def Expr.withoutPriorities : Expr → Expr
    | .ref name => .ref name
    | .apply theory args => .apply theory (Expr.argumentsWithoutPriorities args)
    | .join left right => .join left.withoutPriorities right.withoutPriorities
    | .extend none blocks => .extend none (blocks.map Block.withoutPriorities)
    | .extend (some base) blocks =>
        .extend (some base.withoutPriorities) (blocks.map Block.withoutPriorities)
    | .letIn name value body => .letIn name value.withoutPriorities body.withoutPriorities

  /-- The arguments of an application without the lines of their blocks. -/
  def Expr.argumentsWithoutPriorities : List Expr → List Expr
    | [] => []
    | first :: rest => first.withoutPriorities :: Expr.argumentsWithoutPriorities rest
end

def Theory.withoutPriorities (theory : Theory) : Theory :=
  { theory with body := theory.body.withoutPriorities }

/-- A module without the lines which order its operators. -/
def Module.withoutPriorities (module : Module) : Module :=
  { module with
    theories := module.theories.map Theory.withoutPriorities
    entry := module.entry.map fun entry => (entry.1, Expr.argumentsWithoutPriorities entry.2) }

/-- The files of a library without the lines which order their operators. -/
def libraryWithoutPriorities (library : List (String × Module)) : List (String × Module) :=
  library.map fun entry => (entry.1, entry.2.withoutPriorities)

/-- A theory value without the order of its operators. -/
def Value.withoutPriorities (value : Value) : Value := { value with priorities := [] }

/-- The refusals which concern the lines: an unknown constructor, a cycle, or two sides at one level. -/
def Error.aboutPriorities : Error → Bool
  | .priorityUnknown _ | .priorityFault _ => true
  | _ => false

/-- Adding lines changes nothing else in a value. -/
theorem order_ok {value result : Value} {lines : List (PriorityOrder.Line String)}
    (ok : applyBlock.order lines value = .ok result) : ∃ priorities, result = { value with priorities } := by
  cases lines with
  | nil => exact ⟨_, (Except.ok.inj ok).symm⟩
  | cons line lines =>
    simp only [applyBlock.order, addPriorities, bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok
    · split at ok <;> cases ok
      exact ⟨_, rfl⟩

theorem Block.withoutPriorities_idem (block : Block) :
    block.withoutPriorities.withoutPriorities = block.withoutPriorities := by
  cases block <;> simp [Block.withoutPriorities]

mutual
  theorem Expr.withoutPriorities_idem :
      ∀ e : Expr, e.withoutPriorities.withoutPriorities = e.withoutPriorities
    | .ref _ => by simp only [Expr.withoutPriorities]
    | .apply _ args => by
        simp only [Expr.withoutPriorities, Expr.argumentsWithoutPriorities_idem args]
    | .join left right => by
        simp only [Expr.withoutPriorities, left.withoutPriorities_idem, right.withoutPriorities_idem]
    | .extend none blocks => by
        simp only [Expr.withoutPriorities, List.map_map, Function.comp_def, Block.withoutPriorities_idem]
    | .extend (some base) blocks => by
        simp only [Expr.withoutPriorities, List.map_map, Function.comp_def,
          Block.withoutPriorities_idem, base.withoutPriorities_idem]
    | .letIn _ value body => by
        simp only [Expr.withoutPriorities, value.withoutPriorities_idem, body.withoutPriorities_idem]

  theorem Expr.argumentsWithoutPriorities_idem : ∀ args : List Expr,
      Expr.argumentsWithoutPriorities (Expr.argumentsWithoutPriorities args) =
        Expr.argumentsWithoutPriorities args
    | [] => by simp only [Expr.argumentsWithoutPriorities]
    | first :: rest => by
        simp only [Expr.argumentsWithoutPriorities, first.withoutPriorities_idem,
          Expr.argumentsWithoutPriorities_idem rest]
end

theorem Module.withoutPriorities_idem (module : Module) :
    module.withoutPriorities.withoutPriorities = module.withoutPriorities := by
  simp [Module.withoutPriorities, Theory.withoutPriorities, Function.comp_def, Expr.withoutPriorities_idem,
    Expr.argumentsWithoutPriorities_idem]

theorem libraryWithoutPriorities_idem (library : List (String × Module)) :
    libraryWithoutPriorities (libraryWithoutPriorities library) = libraryWithoutPriorities library := by
  simp [libraryWithoutPriorities, Module.withoutPriorities_idem]

/-! ## Elaboration step by step

Two computations agree when both give results in a relation, or both the same refusal, or the first
is refused for its lines. -/

namespace PriorityLines

private inductive Agrees {α β : Type} (R : α → β → Prop) : Except Error α → Except Error β → Prop
  | ok {a : α} {b : β} (h : R a b) : Agrees R (.ok a) (.ok b)
  | error (e : Error) : Agrees R (.error e) (.error e)
  | lines {e : Error} (h : e.aboutPriorities = true) (y : Except Error β) : Agrees R (.error e) y

variable {α β γ δ ι κ : Type}

private theorem Agrees.bind {R : α → β → Prop} {S : γ → δ → Prop} {x : Except Error α}
    {y : Except Error β} {k : α → Except Error γ} {k' : β → Except Error δ} (h : Agrees R x y)
    (hk : ∀ a b, R a b → Agrees S (k a) (k' b)) : Agrees S (x >>= k) (y >>= k') := by
  cases h with
  | ok h => exact hk _ _ h
  | error e => exact .error e
  | lines h y => exact .lines h _

private theorem Agrees.refl (x : Except Error α) : Agrees Eq x x := by
  cases x with
  | ok => exact .ok rfl
  | error e => exact .error e

private theorem Agrees.map (f : α → β) (x : Except Error α) : Agrees (fun a b => b = f a) x (x.map f) := by
  cases x with
  | ok => exact .ok rfl
  | error e => exact .error e

private theorem Agrees.mono {R S : α → β → Prop} {x : Except Error α} {y : Except Error β}
    (h : Agrees R x y) (sub : ∀ a b, R a b → S a b) : Agrees S x y := by
  cases h with
  | ok h => exact .ok (sub _ _ h)
  | error e => exact .error e
  | lines h y => exact .lines h y

private theorem foldlM_agrees {R : β → γ → Prop} {step : β → ι → Except Error β}
    {step' : γ → κ → Except Error γ} (f : ι → κ)
    (each : ∀ i b c, R b c → Agrees R (step b i) (step' c (f i))) :
    ∀ (xs : List ι) (b : β) (c : γ), R b c → Agrees R (xs.foldlM step b) ((xs.map f).foldlM step' c)
  | [], _, _, h => .ok h
  | x :: xs, b, c, h => by
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons]
    exact (each x b c h).bind fun _ _ => foldlM_agrees f each xs _ _

/-- Two values which differ in their lines only: the second has none. -/
private def Bare (v w : Value) : Prop := w = v.withoutPriorities

/-- Every refusal of the computation concerns the lines. -/
private def LinesOnly (x : Except Error α) : Prop := ∀ e, x = .error e → e.aboutPriorities = true

private theorem LinesOnly.bind {x : Except Error α} {k : α → Except Error β} (h : LinesOnly x)
    (hk : ∀ a, LinesOnly (k a)) : LinesOnly (x >>= k) := by
  cases x with
  | ok a => exact hk a
  | error e =>
    intro _ same
    cases same
    exact h e rfl

private theorem LinesOnly.mapM {f : α → Except Error β} (h : ∀ a, LinesOnly (f a)) :
    ∀ xs : List α, LinesOnly (xs.mapM f)
  | [] => by
    rw [List.mapM_nil]
    exact fun _ same => nomatch same
  | x :: xs => by
    rw [List.mapM_cons]
    exact (h x).bind fun _ => (LinesOnly.mapM h xs).bind fun _ => fun _ same => nomatch same

private theorem LinesOnly.agrees {R : β → γ → Prop} {x : Except Error α} {k : α → Except Error β}
    {y : Except Error γ} (h : LinesOnly x) (hk : ∀ a, Agrees R (k a) y) : Agrees R (x >>= k) y := by
  cases x with
  | ok a => exact hk a
  | error e => exact .lines (h e rfl) y

private theorem check_only (entries : List Item) (lines : PriorityOrder.Declaration Origin) :
    LinesOnly (checkPriorities entries lines) := by
  unfold checkPriorities
  split
  · exact fun _ same => nomatch same
  · intro _ same
    cases same
    rfl

private theorem resolve_only (entries : List Item) (line : PriorityOrder.Line String) :
    LinesOnly (resolveLine entries line) := by
  refine LinesOnly.mapM (fun group => (LinesOnly.mapM (fun label => ?_) _).bind fun _ => ?_) line
  · split
    · exact fun _ same => nomatch same
    · intro _ same
      cases same
      rfl
  · exact fun _ same => nomatch same

private theorem order_agrees (v : Value) (lines : List (PriorityOrder.Line String)) :
    Agrees Bare (applyBlock.order lines v) (.ok v.withoutPriorities) := by
  cases lines with
  | nil => exact .ok rfl
  | cons line lines =>
    exact (LinesOnly.mapM (resolve_only v.entries) (line :: lines)).agrees fun fresh =>
      (check_only v.entries _).agrees fun _ => .ok rfl

private theorem export_agrees (inst : Nat) (v : Value) (row : Export) :
    Agrees Bare (elaborateExport inst v row) (elaborateExport inst v.withoutPriorities row) := by
  unfold elaborateExport
  cases row.renamed with
  | none =>
    by_cases known : (v.entries.any (·.label == (.sort, row.sort))) = true
    · simp only [Value.withoutPriorities, known, ite_true]
      exact .ok rfl
    · simp only [Value.withoutPriorities, known]
      exact (Agrees.refl _).bind fun _ _ same => same ▸ .ok rfl
  | some target =>
    by_cases known : (v.entries.any (·.label == (.sort, row.sort))) = true
    · simp only [Value.withoutPriorities, known, ite_true]
      exact (Agrees.refl _).bind fun _ _ same => same ▸
        (Agrees.refl _).bind fun _ _ same => same ▸ .ok rfl
    · simp only [Value.withoutPriorities, known]
      exact .error _

private theorem faithful_bare (v : Value) (old new : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule) :
    checkFaithful v.withoutPriorities old new = checkFaithful v old new := rfl

private theorem replacement_agrees (v : Value) (row : Replacement) :
    Agrees Bare (elaborateReplacement v row) (elaborateReplacement v.withoutPriorities row) := by
  have same : elaborateReplacement v.withoutPriorities row =
      (elaborateReplacement v row).map Value.withoutPriorities := by
    unfold elaborateReplacement
    simp only [faithful_bare]
    dsimp +instances only [Value.withoutPriorities]
    repeat' split
    all_goals first
      | rfl
      | grind [Except.map, Value.withoutPriorities]
  exact same ▸ Agrees.map _ _

/-- The rows which are no lines are the same in a block and in the block without its lines. -/
private theorem remaining (rows : List PresentationRows.Row) (part : PresentationRows.Row → Option α)
    (line : ∀ groups, part (.priorities groups) = none) :
    (rows.filter fun row => row.priorities?.isNone).filterMap part = rows.filterMap part := by
  rw [List.filterMap_filter]
  refine List.filterMap_congr fun row _ => ?_
  cases row with
  | priorities groups => exact (line groups).symm
  | _ => rfl

private theorem no_lines (rows : List PresentationRows.Row) :
    (rows.filter fun row => row.priorities?.isNone).filterMap PresentationRows.Row.priorities? = [] := by
  simp only [List.filterMap_eq_nil_iff, List.mem_filter, Option.isNone_iff_eq_none]
  exact fun _ inside => inside.2

private theorem block_agrees (inst : Nat) (v : Value) (b : Block) :
    Agrees Bare (applyBlock inst v b) (applyBlock inst v.withoutPriorities b.withoutPriorities) := by
  have add (items : List Item) : Agrees Bare (applyBlock.add v items) (applyBlock.add v.withoutPriorities items) :=
    (Agrees.refl (joinEntries v.entries items)).bind fun _ _ same => same ▸ .ok rfl
  have declare (items : List Item) :
      Agrees Bare (applyBlock.declare v items) (applyBlock.declare v.withoutPriorities items) :=
    (Agrees.refl (joinEntries v.entries items)).bind fun _ _ same => same ▸ .ok rfl
  cases b with
  | types declarations => exact add _
  | terms rules bare lines =>
    refine (add _).bind fun _ _ same => ?_
    subst same
    exact order_agrees _ _
  | presentation rows =>
    rw [Block.withoutPriorities, applyBlock, applyBlock]
    simp only [remaining rows PresentationRows.Row.rule? fun _ => rfl,
      remaining rows PresentationRows.Row.directive? fun _ => rfl,
      remaining rows PresentationRows.Row.bare? fun _ => rfl, no_lines rows]
    refine (add _).bind fun _ _ same => ?_
    subst same
    exact order_agrees _ _
  | equations rows => exact declare _
  | rewrites rows => exact declare _
  | exports rows =>
    have := foldlM_agrees id (fun row v w (same : Bare v w) => by
      subst same; exact export_agrees inst v row) rows v _ rfl
    rw [List.map_id] at this
    exact this
  | replacements rows =>
    have := foldlM_agrees id (fun row v w (same : Bare v w) => by
      subst same; exact replacement_agrees v row) rows v _ rfl
    rw [List.map_id] at this
    exact this
  | inductives _ => exact .error _
  | operations rows => exact .ok rfl

/-! ### Computations with a counter -/

/-- Two computations with a counter agree when they do from every counter, leaving equal counters. -/
private def AgreesFrom (R : α → β → Prop) (m : M α) (m' : M β) : Prop :=
  ∀ n, Agrees (fun x y => R x.1 y.1 ∧ x.2 = y.2) (m n) (m' n)

private theorem AgreesFrom.pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    AgreesFrom R (pure a) (pure b) := fun _ => .ok ⟨h, rfl⟩

private theorem AgreesFrom.throw {R : α → β → Prop} (e : Error) :
    AgreesFrom R (throw e) (throw e) := fun _ => .error e

private theorem AgreesFrom.bind {R : α → β → Prop} {S : γ → δ → Prop} {m : M α} {m' : M β}
    {k : α → M γ} {k' : β → M δ} (h : AgreesFrom R m m')
    (hk : ∀ a b, R a b → AgreesFrom S (k a) (k' b)) : AgreesFrom S (m >>= k) (m' >>= k') := by
  refine fun n => (h n).bind ?_
  rintro ⟨a, i⟩ ⟨b, j⟩ ⟨here, same⟩
  cases same
  exact hk a b here i

private theorem AgreesFrom.lift {R : α → β → Prop} {x : Except Error α} {y : Except Error β}
    (h : Agrees R x y) : AgreesFrom R (liftExcept x) (liftExcept y) :=
  fun _ => h.bind fun _ _ here => .ok ⟨here, rfl⟩

private theorem fresh_agrees : AgreesFrom Eq fresh fresh := fun _ => .ok ⟨rfl, rfl⟩

private theorem mapM_agrees {R : α → β → Prop} {f : ι → M α} {g : κ → M β}
    {xs : List ι} {ys : List κ} (h : List.Forall₂ (fun x y => AgreesFrom R (f x) (g y)) xs ys) :
    AgreesFrom (List.Forall₂ R) (xs.mapM f) (ys.mapM g) := by
  induction h with
  | nil =>
    rw [List.mapM_nil, List.mapM_nil]
    exact .pure .nil
  | cons first _ ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact first.bind fun _ _ here => ih.bind fun _ _ rest => .pure (.cons here rest)

/-- One round of a loop: both go on or both stop, in related states. -/
private inductive Round (R : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | yield {a : α} {b : β} (h : R a b) : Round R (.yield a) (.yield b)
  | done {a : α} {b : β} (h : R a b) : Round R (.done a) (.done b)

private theorem loop_agrees {I : ι → κ → Prop} {R : α → β → Prop}
    {step : ι → α → Except Error (ForInStep α)} {step' : κ → β → Except Error (ForInStep β)}
    (each : ∀ i j a b, I i j → R a b → Agrees (Round R) (step i a) (step' j b))
    {xs : List ι} {ys : List κ} (h : List.Forall₂ I xs ys) :
    ∀ a b, R a b → Agrees R (forIn xs a step) (forIn ys b step') := by
  induction h with
  | nil => exact fun _ _ here => .ok here
  | cons first _ ih =>
    intro a b here
    rw [List.forIn_cons, List.forIn_cons]
    refine (each _ _ a b first here).bind fun _ _ round => ?_
    cases round with
    | yield next => exact ih _ _ next
    | done last => exact .ok last

private theorem loop_agreesFrom {I : ι → κ → Prop} {R : α → β → Prop}
    {step : ι → α → M (ForInStep α)} {step' : κ → β → M (ForInStep β)}
    (each : ∀ i j a b, I i j → R a b → AgreesFrom (Round R) (step i a) (step' j b))
    {xs : List ι} {ys : List κ} (h : List.Forall₂ I xs ys) :
    ∀ a b, R a b → AgreesFrom R (forIn xs a step) (forIn ys b step') := by
  induction h with
  | nil => exact fun _ _ here => .pure here
  | cons first _ ih =>
    intro a b here
    rw [List.forIn_cons, List.forIn_cons]
    refine (each _ _ a b first here).bind fun _ _ round => ?_
    cases round with
    | yield next => exact ih _ _ next
    | done last => exact .pure last

/-! ### Theories -/

/-- Two closures agree when their generic instances do, and their instances at arguments which differ
in their lines only. -/
private structure Alike (c d : Closure) : Prop where
  name : d.name = c.name
  generic : AgreesFrom Bare c.generic d.generic
  run : ∀ args args', List.Forall₂ Bare args args' → AgreesFrom Bare (c.run args) (d.run args')

private theorem Alike.of_run {c d : Closure} (name : d.name = c.name)
    (formals : List.Forall₂ (fun p q => AgreesFrom Bare p.instantiate q.instantiate) c.formals d.formals)
    (run : ∀ args args', List.Forall₂ Bare args args' → AgreesFrom Bare (c.run args) (d.run args')) :
    Alike c d :=
  ⟨name, (mapM_agrees formals).bind run, run⟩

/-- Two lists of named things, related name by name. -/
private abbrev Named (R : α → β → Prop) : List (κ × α) → List (κ × β) → Prop :=
  List.Forall₂ fun x y => y.1 = x.1 ∧ R x.2 y.2

private theorem find_agrees [BEq κ] {R : α → β → Prop} {xs : List (κ × α)}
    {ys : List (κ × β)} (h : Named R xs ys) (key : κ) :
    (xs.find? (·.1 == key) = none ∧ ys.find? (·.1 == key) = none) ∨
      ∃ x y, xs.find? (·.1 == key) = some x ∧ ys.find? (·.1 == key) = some y ∧ R x.2 y.2 := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons x y xs ys first _ ih =>
    have other : (y.1 == key) = (x.1 == key) := by rw [first.1]
    cases here : x.1 == key with
    | true => exact .inr ⟨x, y, by simp [here], by simp [other, here], first.2⟩
    | false => simpa [List.find?_cons, other, here] using ih

private theorem lookup_agrees {s s' : Scope} (h : Named Alike s.theories s'.theories) (path : Path) :
    Agrees Alike (lookupTheory s path) (lookupTheory s' path) := by
  unfold lookupTheory
  rcases find_agrees h path with ⟨left, right⟩ | ⟨x, y, left, right, here⟩
  · rw [left, right]
    exact .error _
  · rw [left, right]
    exact .ok here

private theorem join_agrees {v v' w w' : Value} (left : Bare v v') (right : Bare w w') :
    Agrees Bare (joinValues v w) (joinValues v' w') := by
  subst left right
  unfold joinValues
  refine (Agrees.refl (joinEntries v.entries w.entries)).bind fun entries _ same => ?_
  subst same
  have none : checkPriorities entries (v.withoutPriorities.priorities ++
      w.withoutPriorities.priorities).eraseDups = .ok () :=
    (checkPriorities_iff _ _).mpr PriorityOrder.consistent_nil
  dsimp only
  rw [none]
  exact (check_only entries _).agrees fun _ => .ok rfl

mutual
  private theorem expr_agrees {s s' : Scope} (theories : Named Alike s.theories s'.theories)
      (values : Named Bare s.values s'.values) (inst : Nat) (e : Expr) :
      AgreesFrom Bare (evalExpr s inst e) (evalExpr s' inst e.withoutPriorities) := by
    cases e with
    | ref name =>
      rw [Expr.withoutPriorities, evalExpr, evalExpr]
      rcases find_agrees values name with ⟨left, right⟩ | ⟨x, y, left, right, here⟩
      · rw [left, right]
        exact .throw _
      · rw [left, right]
        exact .pure here
    | apply path args =>
      rw [Expr.withoutPriorities, evalExpr, evalExpr]
      exact (AgreesFrom.lift (lookup_agrees theories path)).bind fun _ _ made =>
        (arguments_agree theories values inst args).bind fun _ _ given => made.run _ _ given
    | join left right =>
      rw [Expr.withoutPriorities, evalExpr, evalExpr]
      exact (expr_agrees theories values inst left).bind fun _ _ first =>
        (expr_agrees theories values inst right).bind fun _ _ second =>
          .lift (join_agrees first second)
    | extend base blocks =>
      have go (v w : Value) (same : Bare v w) :
          AgreesFrom Bare (liftExcept (blocks.foldlM (applyBlock inst) v))
            (liftExcept ((blocks.map Block.withoutPriorities).foldlM (applyBlock inst) w)) :=
        .lift (foldlM_agrees Block.withoutPriorities (fun b v w same => by
          subst same
          exact block_agrees inst v b) blocks v w same)
      cases base with
      | none =>
        rw [Expr.withoutPriorities, evalExpr, evalExpr]
        exact (AgreesFrom.pure (R := Bare) rfl).bind go
      | some base =>
        rw [Expr.withoutPriorities, evalExpr, evalExpr]
        exact (expr_agrees theories values inst base).bind go
    | letIn name value body =>
      rw [Expr.withoutPriorities, evalExpr, evalExpr]
      refine (expr_agrees theories values inst value).bind fun v w same => ?_
      exact expr_agrees (s := { s with values := (name, v) :: s.values })
        (s' := { s' with values := (name, w) :: s'.values }) theories (.cons ⟨rfl, same⟩ values) inst body
  termination_by sizeOf e

  private theorem arguments_agree {s s' : Scope} (theories : Named Alike s.theories s'.theories)
      (values : Named Bare s.values s'.values) (inst : Nat) (args : List Expr) :
      AgreesFrom (List.Forall₂ Bare) (evalList s inst args)
        (evalList s' inst (Expr.argumentsWithoutPriorities args)) := by
    cases args with
    | nil =>
      rw [Expr.argumentsWithoutPriorities, evalList, evalList]
      exact .pure .nil
    | cons first rest =>
      rw [Expr.argumentsWithoutPriorities, evalList, evalList]
      exact (expr_agrees theories values inst first).bind fun _ _ here =>
        (arguments_agree theories values inst rest).bind fun _ _ later => .pure (.cons here later)
  termination_by sizeOf args
end

/-! ### The language does not read the lines -/

private theorem represent_bare (name : String) (v : Value) :
    represent name v.withoutPriorities = represent name v := rfl

private theorem elaborateValue_bare (name : String) (v : Value) :
    elaborateValue name v.withoutPriorities = elaborateValue name v := by
  unfold elaborateValue
  rw [represent_bare]
  rfl

private theorem realizes_bare (policy : ApplicationPolicy) (formal : String) (required supplied : Value) :
    policy.realizes formal required.withoutPriorities supplied.withoutPriorities =
      policy.realizes formal required supplied := by
  cases policy with
  | nominal => rfl
  | staticInclusion =>
    simp only [ApplicationPolicy.realizes, staticRealizes, represent_bare]
    rfl
  | positiveInclusion =>
    simp only [ApplicationPolicy.realizes, positiveRealizes, elaborateValue_bare]
    rfl

private theorem admit_agrees (policy : ApplicationPolicy) (owner param : String) {c d : Closure}
    (alike : Alike c d) {v w : Value} (same : Bare v w) :
    Agrees (fun _ _ => True) (admitArgument policy owner param c v) (admitArgument policy owner param d w) := by
  subst same
  unfold admitArgument
  rw [alike.name, show v.withoutPriorities.instanceOf = v.instanceOf from rfl]
  have required : Agrees Bare (c.generic.run' 0) (d.generic.run' 0) :=
    (alike.generic 0).bind fun _ _ here => .ok here.1
  split
  · exact .ok trivial
  · split
    · refine required.bind fun left right same => ?_
      subst same
      rw [realizes_bare]
      refine (Agrees.refl _).bind fun _ _ same => ?_
      subst same
      split
      · exact .ok trivial
      · exact .error _
    · exact .error _

private theorem zip_related {I : α → β → Prop} {J : ι → κ → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ I xs ys) : ∀ {is : List ι} {js : List κ}, List.Forall₂ J is js →
      List.Forall₂ (fun x y => I x.1 y.1 ∧ J x.2 y.2) (xs.zip is) (ys.zip js) := by
  induction h with
  | nil => exact fun _ => .nil
  | cons first _ ih =>
    intro is js given
    cases given with
    | nil => exact .nil
    | cons here rest => exact .cons ⟨first, here⟩ (ih rest)

private theorem closure_agrees {policy : ApplicationPolicy} {ts ts' : List (Path × Closure)}
    (theories : Named Alike ts ts') (canonical : String) (t : Theory) :
    Agrees Alike (closure ts canonical t policy) (closure ts' canonical t.withoutPriorities policy) := by
  unfold closure
  refine Agrees.bind (R := Named Alike) ?_ fun ps qs related => ?_
  · change Agrees _ _ (t.params.mapM _)
    induction t.params with
    | nil => exact .ok .nil
    | cons param params ih =>
      rw [List.mapM_cons, List.mapM_cons]
      exact ((lookup_agrees (s := { theories := ts }) (s' := { theories := ts' }) theories param.theory).bind
        fun _ _ here => .ok ⟨rfl, here⟩).bind fun _ _ first => ih.bind fun _ _ rest => .ok (.cons first rest)
  · have names : qs.map Prod.fst = ps.map Prod.fst := by
      induction related with
      | nil => rfl
      | cons first _ ih => rw [List.map_cons, List.map_cons, ih, first.1]
    refine .ok (.of_run rfl ?_ fun args args' given => ?_)
    · exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (related.imp fun _ _ here => here.2.generic))
    · dsimp only
      rw [given.length_eq, related.length_eq]
      split
      · exact .throw _
      · refine (loop_agreesFrom (R := fun _ _ => True) ?_ (zip_related related given) _ _ trivial).bind
          fun _ _ _ => fresh_agrees.bind fun inst _ same => ?_
        · intro x y _ _ here _
          rw [here.1.1]
          exact (AgreesFrom.lift (admit_agrees policy canonical _ here.1.2 here.2)).bind
            fun _ _ _ => .pure (.yield trivial)
        · subst same
          rw [names]
          refine (expr_agrees (s := { theories := ts, values := (ps.map Prod.fst).zip args })
            (s' := { theories := ts', values := (ps.map Prod.fst).zip args' }) theories
            (zip_related (I := fun x y => y = x) (List.forall₂_same.mpr fun _ _ => rfl) given) inst t.body).bind ?_
          intro v w same
          subst same
          exact .pure rfl

private theorem find_library (library : List (String × Module)) (file : String) :
    (libraryWithoutPriorities library).find? (·.1 == file) =
      (library.find? (·.1 == file)).map fun entry => (entry.1, entry.2.withoutPriorities) := by
  rw [libraryWithoutPriorities, List.find?_map]
  rfl

private theorem imported_agree (qualifier : String) {ts ts' : List (Path × Closure)}
    (h : Named Alike ts ts') :
    Named Alike ((ts.filter (·.1.length == 1)).map fun entry => (qualifier :: entry.1, entry.2))
      ((ts'.filter (·.1.length == 1)).map fun entry => (qualifier :: entry.1, entry.2)) := by
  refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
  induction h with
  | nil => exact .nil
  | cons first _ ih =>
    rw [List.filter_cons, List.filter_cons, first.1]
    split
    · exact .cons ⟨by rw [first.1], first.2⟩ ih
    · exact ih

private theorem theories_agree {policy : ApplicationPolicy} (library : List (String × Module)) :
    ∀ (fuel : Nat) (m : Module), Agrees (Named Alike) (theoriesOf library fuel m policy)
      (theoriesOf (libraryWithoutPriorities library) fuel m.withoutPriorities policy)
  | 0, _ => .error _
  | fuel + 1, m => by
    rw [theoriesOf, theoriesOf]
    refine Agrees.bind (R := Named Alike) ?_ fun _ _ imported => ?_
    · refine loop_agrees (I := Eq) ?_ (List.forall₂_same.mpr fun _ _ => rfl) _ _ .nil
      rintro entry _ scope scope' rfl before
      rw [find_library]
      cases found : library.find? (·.1 == entry.file) with
      | none => exact .error _
      | some dependency =>
        refine (theories_agree library fuel dependency.2).bind fun theirs theirs' related => ?_
        exact .ok (.yield (List.rel_append before (imported_agree entry.qualifier related)))
    · refine Agrees.bind (R := Named Alike) ?_ fun _ _ all => .ok all
      refine loop_agrees (I := fun t t' => t' = t.withoutPriorities) ?_
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl)) _ _ imported
      rintro t _ scope scope' rfl before
      exact (closure_agrees before _ t).bind fun _ _ made =>
        .ok (.yield (List.rel_append before (.cons ⟨rfl, made⟩ .nil)))

private theorem apply_agrees {policy : ApplicationPolicy} (library : List (String × Module)) (m : Module)
    (path : Path) (args : List Expr) :
    Agrees (fun x y => y.1 = x.1 ∧ Bare x.2 y.2) (applyTheory library m path args policy)
      (applyTheory (libraryWithoutPriorities library) m.withoutPriorities path
        (Expr.argumentsWithoutPriorities args) policy) := by
  unfold applyTheory
  rw [show (libraryWithoutPriorities library).length = library.length from List.length_map _]
  refine (theories_agree library _ m).bind fun ts ts' theories => ?_
  refine (lookup_agrees (s := { theories := ts }) (s' := { theories := ts' }) theories path).bind
    fun c d made => ?_
  have value := expr_agrees (s := { theories := ts }) (s' := { theories := ts' }) theories .nil 0
    (.apply path args) 0
  rw [Expr.withoutPriorities] at value
  exact (value.bind fun _ _ here => .ok here.1 : Agrees Bare _ _).bind fun _ _ same =>
    .ok ⟨made.name, same⟩

private theorem entry_agrees {policy : ApplicationPolicy} (library : List (String × Module)) (m : Module)
    {R : α → β → Prop} {read : String → Value → Except Error α} {read' : String → Value → Except Error β}
    (reads : ∀ name value, Agrees R (read name value) (read' name value.withoutPriorities)) :
    Agrees R (withEntry library m read policy)
      (withEntry (libraryWithoutPriorities library) m.withoutPriorities read' policy) := by
  unfold withEntry
  rw [show m.withoutPriorities.entry =
    m.entry.map fun entry => (entry.1, Expr.argumentsWithoutPriorities entry.2) from rfl]
  cases m.entry with
  | none => exact .error _
  | some entry =>
    refine (apply_agrees library m entry.1 entry.2).bind ?_
    rintro ⟨name, value⟩ ⟨name', value'⟩ ⟨same, bare⟩
    dsimp only at same bare
    subst same bare
    exact reads _ value

end PriorityLines

open PriorityLines

variable (library : List (String × Module)) (module : Module) (policy : ApplicationPolicy)

/-- **The lines which order the operators do not touch the language.** A module and the module without
its lines elaborate alike, to one language with one logic layer or with one refusal. The only
difference is that a module can be refused for its lines. -/
theorem elaborateWithLogic_withoutPriorities :
    elaborateWithLogic library module policy =
        elaborateWithLogic (libraryWithoutPriorities library) module.withoutPriorities policy ∨
      ∃ refusal, elaborateWithLogic library module policy = .error refusal ∧
        refusal.aboutPriorities = true := by
  have alike : Agrees Eq (elaborateWithLogic library module policy)
      (elaborateWithLogic (libraryWithoutPriorities library) module.withoutPriorities policy) :=
    entry_agrees library module fun name value => elaborateValue_bare name value ▸ .refl _
  generalize elaborateWithLogic library module policy = x at *
  generalize elaborateWithLogic _ _ policy = y at *
  cases alike with
  | ok same => exact .inl (congrArg _ same)
  | error _ => exact .inl rfl
  | lines about _ => exact .inr ⟨_, rfl, about⟩

variable {library module policy}

/-- Whenever a module elaborates, it does so without its lines, to the same language and logic layer. -/
theorem elaborate_withoutPriorities {total : LogicExtension.layer.Total}
    (ok : elaborateWithLogic library module policy = .ok total) :
    elaborateWithLogic (libraryWithoutPriorities library) module.withoutPriorities policy = .ok total := by
  rcases elaborateWithLogic_withoutPriorities library module policy with same | ⟨_, refused, _⟩
  · rw [← same, ok]
  · rw [ok] at refused
    cases refused

/-- Two modules which differ in their lines only have the same language whenever both elaborate. -/
theorem elaborate_eq_of_withoutPriorities {library' : List (String × Module)} {module' : Module}
    {total total' : LogicExtension.layer.Total}
    (sameLibrary : libraryWithoutPriorities library = libraryWithoutPriorities library')
    (same : module.withoutPriorities = module'.withoutPriorities)
    (ok : elaborateWithLogic library module policy = .ok total)
    (ok' : elaborateWithLogic library' module' policy = .ok total') : total = total' := by
  have left := elaborate_withoutPriorities ok
  have right := elaborate_withoutPriorities ok'
  rw [sameLibrary, same, right] at left
  exact (Except.ok.inj left).symm

/-- Without lines no operator is ordered. -/
theorem elaboratePriorities_withoutPriorities {lines : PriorityOrder.Declaration String}
    (ok : elaboratePriorities (libraryWithoutPriorities library) module.withoutPriorities policy = .ok lines) :
    lines = [] := by
  have alike : Agrees (fun _ y => y = [])
      (elaboratePriorities (libraryWithoutPriorities library) module.withoutPriorities policy)
      (elaboratePriorities (libraryWithoutPriorities (libraryWithoutPriorities library))
        module.withoutPriorities.withoutPriorities policy) :=
    entry_agrees _ _ fun _ _ => .ok rfl
  rw [libraryWithoutPriorities_idem, Module.withoutPriorities_idem, ok] at alike
  cases alike with
  | ok none => exact none

end Mettapedia.GSLT.LanguageDef.ModuleSource
