module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Closure
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Terms

/-!
# What an inference says about values

An instance of an inference is an assignment of its formals under which its patterns are read. An assignment may also
give a formal nothing, or a value of another sort; then some pattern is not read. So an inference says something about
the values of its formals at their sorts only: for a term in place of each `x : Expr`, a level in place of each
`l : Level` and a term over one more variable in place of each `b : Expr -> Expr` (`every`), the conclusion holds when
the premises do (`Says`).

`obeys_iff_says` proves this for every inference that uses each formal at the sort at which it declares it and has no
side conditions (`proper`), which is decided by computation. The proof replaces an assignment by the one that gives each
formal a value of its sort (`total`): whatever the first one reads, the second reads too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean4Lean (VLevel)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open LeanHypothetical (E L EE)
open Terms

variable {T : Type} [Terms T]

/-! ## Values for all formals -/

/-- An assignment with one more formal. -/
def extend (x : String) (v : ℕ × Val T) (a : Assign (Val T)) : Assign (Val T) := fun y => if y = x then some v else a y

/-- **A statement for all values of the formals** of an inference, each at its sort. -/
def every : List (String × TypeExpr) → (Assign (Val T) → Prop) → Prop
  | [], P => P fun _ => none
  | (x, A) :: ctx, P =>
    if A = E then ∀ t : T, every ctx fun a => P (extend x (0, .term t) a)
    else if A = L then ∀ l : VLevel, every ctx fun a => P (extend x (0, .level l) a)
    else ∀ b : T, every ctx fun a => P (extend x (1, .term b) a)

omit [Terms T] in
theorem every_of_forall : ∀ (ctx : List (String × TypeExpr)) {P : Assign (Val T) → Prop}, (∀ a, P a) → every ctx P
  | [], _, h => h _
  | (x, A) :: ctx, P, h => by
    unfold every
    split
    · exact fun _ => every_of_forall ctx fun _ => h _
    · split <;> exact fun _ => every_of_forall ctx fun _ => h _

/-- The value that an assignment gives to a formal at a sort, or some value of this sort. -/
def valueAt (A : TypeExpr) (a : Assign (Val T)) (x : String) : ℕ × Val T :=
  if A = E then (0, .term ((formalTerm a x).getD (bvar 0)))
  else if A = L then (0, .level ((formalLevel a x).getD .zero))
  else (1, .term ((formalBody a x).getD (bvar 0)))

/-- An assignment that gives each formal a value of its sort. -/
def total : List (String × TypeExpr) → Assign (Val T) → Assign (Val T)
  | [], _ => fun _ => none
  | (x, A) :: ctx, a => extend x (valueAt A a x) (total ctx a)

theorem every_total : ∀ (ctx : List (String × TypeExpr)) {P : Assign (Val T) → Prop} (a : Assign (Val T)),
    every ctx P → P (total ctx a)
  | [], _, _, h => h
  | (x, A) :: ctx, P, a, h => by
    unfold every at h
    unfold total valueAt
    split at h
    next same => rw [ite_eq_left same]; exact every_total ctx (P := fun a' => P (extend x _ a')) a (h _)
    next other =>
      rw [ite_eq_right other]
      split at h
      next same => rw [ite_eq_left same]; exact every_total ctx (P := fun a' => P (extend x _ a')) a (h _)
      next other => rw [ite_eq_right other]; exact every_total ctx (P := fun a' => P (extend x _ a')) a (h _)

theorem total_of_lookup {x : String} {A : TypeExpr} (a : Assign (Val T)) :
    ∀ {ctx : List (String × TypeExpr)}, ctx.lookup x = some A → total ctx a x = some (valueAt A a x)
  | (y, B) :: ctx, h => by
    rw [List.lookup_cons] at h
    unfold total extend
    split at h
    next same =>
      obtain rfl := beq_iff_eq.mp same
      obtain rfl := Option.some.inj h
      rw [ite_eq_left rfl]
    next other => rw [ite_eq_right (by simpa using other), total_of_lookup a h]

/-! ## Formals at their sorts -/

/-- Each formal of a level pattern is declared as a level. -/
def sortedLevel (ctx : List (String × TypeExpr)) : Pattern → Bool
  | .fvar x => ctx.lookup x == some L
  | .apply label args => match con label, args with
    | some .succ, [l] => sortedLevel ctx l
    | some .max, [l, m] => sortedLevel ctx l && sortedLevel ctx m
    | some .imax, [l, m] => sortedLevel ctx l && sortedLevel ctx m
    | _, _ => true
  | _ => true

/-- Each formal of a term pattern is declared at the sort at which it is used. -/
def sortedTerm (ctx : List (String × TypeExpr)) (scope : List String) : Pattern → Bool
  | .fvar x => (scope.idxOf? x).isSome || ctx.lookup x == some E
  | .apply label args => match con label, args with
    | some .sort, [l] => sortedLevel ctx l
    | some .app, [f, x] => sortedTerm ctx scope f && sortedTerm ctx scope x
    | some .lam, [A, .lambda (some x) b] => sortedTerm ctx scope A && sortedTerm ctx (x :: scope) b
    | some .pi, [A, .lambda (some x) b] => sortedTerm ctx scope A && sortedTerm ctx (x :: scope) b
    | some .letE, [v, A, .lambda (some x) b] =>
      sortedTerm ctx scope v && sortedTerm ctx scope A && sortedTerm ctx (x :: scope) b
    | some .eval, [.fvar b, t] => ctx.lookup b == some EE && sortedTerm ctx scope t
    | _, _ => true
  | _ => true

section Total

variable {ctx : List (String × TypeExpr)} {a : Assign (Val T)}

theorem formalTerm_total {x : String} {t : T} (sorted : ctx.lookup x = some E) (h : formalTerm a x = some t) :
    formalTerm (total ctx a) x = some t := by
  have value : valueAt E a x = (0, .term t) := by simp [valueAt, h]
  rw [formalTerm, total_of_lookup a sorted, value]
  rfl

theorem formalLevel_total {x : String} {l : VLevel} (sorted : ctx.lookup x = some L) (h : formalLevel a x = some l) :
    formalLevel (total ctx a) x = some l := by
  have value : valueAt L a x = (0, .level l) := by simp [valueAt, show L ≠ E by decide, h]
  rw [formalLevel, total_of_lookup a sorted, value]
  rfl

theorem formalBody_total {x : String} {t : T} (sorted : ctx.lookup x = some EE) (h : formalBody a x = some t) :
    formalBody (total ctx a) x = some t := by
  have value : valueAt EE a x = (1, .term t) := by
    simp [valueAt, show EE ≠ E by decide, show EE ≠ L by decide, h]
  rw [formalBody, total_of_lookup a sorted, value]
  rfl

theorem readLevel_total (p : Pattern) {l : VLevel} (sorted : sortedLevel ctx p = true) (h : readLevel a p = some l) :
    readLevel (total ctx a) p = some l := by
  fun_induction readLevel a p generalizing l with
  | case1 x => exact formalLevel_total (by simpa [sortedLevel] using sorted) h
  | case2 label found => simpa [readLevel, found] using h
  | case3 label l found ih =>
    simp only [sortedLevel, found] at sorted
    obtain ⟨m, read, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [readLevel, found, ih sorted read]
  | case4 label l m found ih1 ih2 | case5 label l m found ih1 ih2 =>
    simp only [sortedLevel, found, Bool.and_eq_true] at sorted
    obtain ⟨l', first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m', second, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [readLevel, found, ih1 sorted.1 first, ih2 sorted.2 second]
  | case6 => cases h
  | case7 => cases h

/-- **A pattern reads the same when the other formals are given values too.** -/
theorem readTerm_total (scope : List String) (p : Pattern) {t : T} (sorted : sortedTerm ctx scope p = true)
    (h : readTerm a scope p = some t) : readTerm (total ctx a) scope p = some t := by
  fun_induction readTerm a scope p generalizing t with
  | case1 scope x i found => simpa [readTerm, found] using h
  | case2 scope x found =>
    obtain ⟨u, read, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [sortedTerm, found, Option.isSome_none, Bool.false_or, beq_iff_eq] at sorted
    simp [readTerm, found, formalTerm_total sorted read]
  | case3 scope label l found =>
    simp only [sortedTerm, found] at sorted
    obtain ⟨u, read, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [readTerm, found, readLevel_total l sorted read]
  | case4 scope label g x found ih1 ih2 | case5 scope label A x b found ih1 ih2
  | case6 scope label A x b found ih1 ih2 =>
    simp only [sortedTerm, found, Bool.and_eq_true] at sorted
    obtain ⟨_, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, second, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [readTerm, found, ih1 sorted.1 first, ih2 sorted.2 second]
  | case7 scope label v A x b found ih1 ih2 ih3 =>
    simp only [sortedTerm, found, Bool.and_eq_true] at sorted
    obtain ⟨make, has, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, second, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, third, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [readTerm, found, has, ih1 sorted.1.1 first, ih2 sorted.1.2 second, ih3 sorted.2 third]
  | case8 scope label b t found ih =>
    simp only [sortedTerm, found, Bool.and_eq_true, beq_iff_eq] at sorted
    obtain ⟨_, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, second, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [readTerm, found, formalBody_total sorted.1 first, ih sorted.2 second]
  | case9 => cases h
  | case10 => cases h

end Total

/-- Each formal of a pattern is declared at the sort at which it is used, for a pattern read at a sort. -/
def sortedAt (ctx : List (String × TypeExpr)) (scope : List String) (A : TypeExpr) (p : Pattern) : Bool :=
  if A = .base "Expr" then sortedTerm ctx scope p else if A = .base "Level" then sortedLevel ctx p else true

def sortedArgs (ctx : List (String × TypeExpr)) (scope : List String) : List TypeExpr → List Pattern → Bool
  | A :: As, p :: ps => sortedAt ctx scope A p && sortedArgs ctx scope As ps
  | _, _ => true

def sortedCall (decls : List Declaration) (ctx : List (String × TypeExpr)) (scope : List String) (c : Call) : Bool :=
  match declIndex decls c.head with
  | some d => sortedArgs ctx scope (places decls[d]) c.args
  | none => true

/-- **An inference uses each formal at the sort at which it declares it**, and has no side conditions. -/
def proper (decls : List Declaration) (r : Inference) : Bool :=
  (conditionsList [] r.premises).isEmpty && sortedCall decls r.context [] r.conclusion &&
    (slots r).all fun l => sortedCall decls r.context (names l.scope) l.call &&
      l.facts.all fun fact => sortedCall decls r.context (names fact.1) fact.2

section TotalCall

variable {decls : List Declaration} {ctx : List (String × TypeExpr)} {a : Assign (Val T)} {scope : List String}

theorem read_total {A : TypeExpr} {p : Pattern} {v : Val T} (sorted : sortedAt ctx scope A p = true)
    (h : read A scope a p = some v) : read A scope (total ctx a) p = some v := by
  unfold sortedAt at sorted
  unfold read at h ⊢
  split at h
  next same =>
    rw [ite_eq_left same] at sorted ⊢
    obtain ⟨t, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [readTerm_total scope p sorted found]
    rfl
  next other =>
    rw [ite_eq_right other] at sorted ⊢
    split at h
    next same =>
      rw [ite_eq_left same] at sorted ⊢
      obtain ⟨l, found, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [readLevel_total p sorted found]
      rfl
    next => cases h

theorem readArgs_total : ∀ {As : List TypeExpr} {ps : List Pattern} {vs : List (Val T)},
    sortedArgs ctx scope As ps = true → readArgs (model T) scope a As ps = some vs →
      readArgs (model T) scope (total ctx a) As ps = some vs
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | A :: As, p :: ps, vs, sorted, h => by
    simp only [sortedArgs, Bool.and_eq_true] at sorted
    obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, second, rfl⟩ := Option.map_eq_some_iff.mp h
    have first : (model T).read A scope (total ctx a) p = some v := read_total sorted.1 first
    show (((model T).read A scope (total ctx a) p).bind fun v =>
      (readArgs (model T) scope (total ctx a) As ps).map (v :: ·)) = _
    rw [first, readArgs_total sorted.2 second]
    rfl

theorem readCall_total {c : Call} {j : Judgment (model T) decls} (sorted : sortedCall decls ctx scope c = true)
    (h : readCall (model T) decls scope a c = some j) : readCall (model T) decls scope (total ctx a) c = some j := by
  unfold sortedCall at sorted
  unfold readCall at h ⊢
  cases found : declIndex decls c.head with
  | none => rw [found] at h; cases h
  | some d =>
    rw [found] at h sorted
    obtain ⟨vs, args, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Option.bind_some, readArgs_total sorted args]
    rfl

theorem readFacts_total (depth : ℕ) : ∀ {fs : List (List (String × TypeExpr) × Call)}
    {F : List (Judgment (model T) decls)}, (fs.all fun fact => sortedCall decls ctx (names fact.1) fact.2) = true →
      readFacts (model T) decls depth a fs = some F → readFacts (model T) decls depth (total ctx a) fs = some F
  | [], _, _, h => h
  | (sc, c) :: fs, F, sorted, h => by
    simp only [List.all_cons, Bool.and_eq_true] at sorted
    obtain ⟨j, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, second, rfl⟩ := Option.map_eq_some_iff.mp h
    show ((readCall (model T) decls (names sc) (total ctx a) c).bind fun j =>
      (readFacts (model T) decls depth (total ctx a) fs).map
        (actJ (model T) decls (· + (depth - sc.length)) j :: ·)) = _
    rw [readCall_total sorted.1 first, readFacts_total depth sorted.2 second]
    rfl

end TotalCall

/-! ## What an inference says -/

section Says

variable {decls : List Declaration} {D : Sequents (model T) decls} {r : Inference}

/-- **What an inference says of a set of sequents**: for all values of its formals at their sorts, in every number of
variables and under all hypotheses, it has the conclusion when the premises hold. -/
def Says (D : Sequents (model T) decls) (r : Inference) : Prop :=
  every r.context fun a => ∀ (n : ℕ) (H : List (Judgment (model T) decls)), (∀ l ∈ slots r, Holds D n H a l) →
    ∀ j, readCall (model T) decls [] a r.conclusion = some j → D n H j

/-- **An inference is obeyed exactly when what it says about values holds.** -/
theorem obeys_iff_says (checked : proper decls r = true) : Obeys D r ↔ Says D r := by
  simp only [proper, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at checked
  obtain ⟨⟨plain, conclusion⟩, premises⟩ := checked
  constructor
  · exact fun h => every_of_forall _ fun a n H holds j read =>
      h n H a j read (by simp [plain]) holds
  · intro h n H a j read _ holds
    refine every_total r.context a h n H (fun l member => ?_) j (readCall_total conclusion read)
    obtain ⟨j', F, call, facts, has⟩ := holds l member
    exact ⟨j', F, readCall_total (premises l member).1 call,
      readFacts_total _ (List.all_eq_true.mpr (premises l member).2) facts, has⟩

end Says

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
