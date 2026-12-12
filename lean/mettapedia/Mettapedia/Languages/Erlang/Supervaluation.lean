module

public import Mettapedia.Languages.Erlang.PatternProperties
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.Languages.Erlang.Primitives

/-!
# Data equality, the term order and matching answer what every completion of the identity profile answers

Erlang leaves the order of distinct pids, and the equality and order of closures, to the implementation. A
**completion** of the identity profile decides them: a total preorder on closures, in which an identical closure is
equal, and a total order on pids. Everything else is compared as the term order decides it. Data equality (`sameData`),
the term order (`compareData`) and matching (`matchPattern`, `matchFields`) are the supervaluation over completions:

* `sameData_decided`, `compareData_decided`, `matchPattern_decided`, `matchFields_decided`: a decided answer is the
  answer under every completion;
* `sameData_required`, `compareData_required`, `matchPattern_required`, `matchFields_required`: where they report that
  the profile is required, two completions disagree. For the term order they order the first undecided pair both ways,
  so every comparison operator disagrees (`compareTest_required`).

Equality and matching combine their parts in no order (strong Kleene conjunction); the term order is lexicographic, so
its first position that is not decided equal decides, or leaves the order to the profile.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang


/-- **A completion of the identity profile**: a total preorder on closures and a total order on pids. -/
structure Completion where
  closures : Value → Value → Ordering
  closures_refl : ∀ v, closures v v = .eq
  closures_swap : ∀ v w, closures w v = (closures v w).swap
  closures_trans : ∀ u v w, closures u v ≠ .gt → closures v w ≠ .gt → closures u w ≠ .gt
  pids : Nat → Nat → Ordering
  pids_eq : ∀ a b, pids a b = .eq ↔ a = b
  pids_swap : ∀ a b, pids b a = (pids a b).swap
  pids_trans : ∀ a b c, pids a b ≠ .gt → pids b c ≠ .gt → pids a c ≠ .gt

theorem compare_swap_nat (a b : Nat) : compare b a = (compare a b).swap := (Nat.compare_swap a b).symm

namespace Completion

/-- Closures ordered by a key, ties equal; pids in their order, or its reverse. -/
def byKey (key : Value → Nat) (reversed : Bool) : Completion where
  closures v w := compare (key v) (key w)
  closures_refl v := Nat.compare_eq_eq.mpr rfl
  closures_swap v w := compare_swap_nat _ _
  closures_trans u v w first second :=
    Nat.compare_ne_gt.mpr (Nat.le_trans (Nat.compare_ne_gt.mp first) (Nat.compare_ne_gt.mp second))
  pids a b := if reversed then compare b a else compare a b
  pids_eq a b := by
    cases reversed
    · exact Nat.compare_eq_eq
    · show compare b a = .eq ↔ a = b
      rw [Nat.compare_eq_eq]
      exact eq_comm
  pids_swap a b := by
    cases reversed
    · exact compare_swap_nat _ _
    · exact compare_swap_nat _ _
  pids_trans a b c first second := by
    cases reversed
    · exact Nat.compare_ne_gt.mpr (Nat.le_trans (Nat.compare_ne_gt.mp first) (Nat.compare_ne_gt.mp second))
    · show compare c a ≠ .gt
      exact Nat.compare_ne_gt.mpr (Nat.le_trans (Nat.compare_ne_gt.mp second) (Nat.compare_ne_gt.mp first))

/-- All closures are equal. -/
def total : Completion := byKey (fun _ => 0) false

/-- A closure below every other. -/
def first (v : Value) : Completion := byKey (fun w => if w.sameTerm v then 0 else 1) false

/-- A closure above every other. -/
def last (v : Value) : Completion := byKey (fun w => if w.sameTerm v then 1 else 0) false

end Completion

theorem sameTerm_symm (v w : Value) : v.sameTerm w = w.sameTerm v :=
  Bool.eq_iff_iff.mpr
    ⟨fun same => (Value.sameTerm_eq_true_iff w v).mpr ((Value.sameTerm_eq_true_iff v w).mp same).symm,
     fun same => (Value.sameTerm_eq_true_iff v w).mpr ((Value.sameTerm_eq_true_iff w v).mp same).symm⟩

theorem first_lt {v w : Value} (different : v.sameTerm w = false) : (Completion.first v).closures v w = .lt := by
  have other : w.sameTerm v = false := by rw [sameTerm_symm]; exact different
  have self : v.sameTerm v = true := (Value.sameTerm_eq_true_iff v v).mpr rfl
  show compare (if v.sameTerm v = true then 0 else 1) (if w.sameTerm v = true then 0 else 1) = .lt
  rw [self, other]
  rfl

theorem last_gt {v w : Value} (different : v.sameTerm w = false) : (Completion.last v).closures v w = .gt := by
  have other : w.sameTerm v = false := by rw [sameTerm_symm]; exact different
  have self : v.sameTerm v = true := (Value.sameTerm_eq_true_iff v v).mpr rfl
  show compare (if v.sameTerm v = true then 1 else 0) (if w.sameTerm v = true then 1 else 0) = .gt
  rw [self, other]
  rfl

mutual
  /-- Data equality under a completion. -/
  def sameDataUnder (c : Completion) : Value → Value → Bool
    | .literal first, .literal second => first == second
    | .pid first, .pid second => first == second
    | .closure arity function captured, .closure otherArity other rest =>
        c.closures (.closure arity function captured) (.closure otherArity other rest) == .eq
    | .tuple left, .tuple right => sameFieldsUnder c left right
    | .cons head tail, .cons first rest => sameDataUnder c head first && sameDataUnder c tail rest
    | _, _ => false

  /-- Field-wise data equality under a completion. -/
  def sameFieldsUnder (c : Completion) : List Value → List Value → Bool
    | [], [] => true
    | head :: tail, first :: rest => sameDataUnder c head first && sameFieldsUnder c tail rest
    | _, _ => false
end

theorem sameBoth_ok {x y : Except InternalError Bool} {b : Bool} (decided : sameBoth x y = .ok b) :
    (b = true ∧ x = .ok true ∧ y = .ok true) ∨ (b = false ∧ (x = .ok false ∨ y = .ok false)) := by
  rcases x with e | (_ | _) <;> rcases y with f | (_ | _) <;> simp [sameBoth] at decided ⊢ <;> simp [decided]

theorem sameBoth_error_parts {x y : Except InternalError Bool} {e : InternalError} (failed : sameBoth x y = .error e) :
    (x = .ok true ∨ ∃ e', x = .error e') ∧ (y = .ok true ∨ ∃ e', y = .error e') := by
  rcases x with e' | (_ | _) <;> rcases y with f | (_ | _) <;> simp [sameBoth] at failed ⊢

/-- **A decided data equality is the answer under every completion.** -/
theorem sameData_decided (c : Completion) (v : Value) :
    ∀ w b, sameData v w = .ok b → sameDataUnder c v w = b := by
  refine Value.rec
    (motive_1 := fun v => ∀ w b, sameData v w = .ok b → sameDataUnder c v w = b)
    (motive_2 := fun vs => ∀ ws b, sameFields vs ws = .ok b → sameFieldsUnder c vs ws = b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro literal w b decided
    cases w <;> simp [sameData, sameDataUnder] at decided ⊢ <;> exact decided
  · intro identity w b decided
    cases w <;> simp [sameData, sameDataUnder] at decided ⊢ <;> exact decided
  · intro fields ih w b decided
    cases w with
    | tuple others =>
        simp only [sameData] at decided
        simp only [sameDataUnder]
        exact ih others b decided
    | _ => simp [sameData, sameDataUnder] at decided ⊢; exact decided
  · intro head tail headIH tailIH w b decided
    cases w with
    | cons first rest =>
        simp only [sameData] at decided
        simp only [sameDataUnder]
        rcases sameBoth_ok decided with ⟨rfl, heads, tails⟩ | ⟨rfl, heads | tails⟩
        · rw [headIH first true heads, tailIH rest true tails]; rfl
        · rw [headIH first false heads]; rfl
        · rw [tailIH rest false tails, Bool.and_false]
    | _ => simp [sameData, sameDataUnder] at decided ⊢; exact decided
  · intro arity function captured ih w b decided
    cases w with
    | closure otherArity other rest =>
        simp only [sameData] at decided
        split at decided
        · rename_i identical
          cases decided
          simp only [sameDataUnder]
          rw [← (Value.sameTerm_eq_true_iff _ _).mp identical, c.closures_refl]
          rfl
        · cases decided
    | _ => simp [sameData, sameDataUnder] at decided ⊢; exact decided
  · intro ws b decided
    cases ws <;> simp [sameFields, sameFieldsUnder] at decided ⊢ <;> exact decided
  · intro head tail headIH tailIH ws b decided
    cases ws with
    | nil => simp [sameFields, sameFieldsUnder] at decided ⊢; exact decided
    | cons first rest =>
        simp only [sameFields] at decided
        simp only [sameFieldsUnder]
        rcases sameBoth_ok decided with ⟨rfl, heads, tails⟩ | ⟨rfl, heads | tails⟩
        · rw [headIH first true heads, tailIH rest true tails]; rfl
        · rw [headIH first false heads]; rfl
        · rw [tailIH rest false tails, Bool.and_false]

theorem sameFields_decided (c : Completion) (vs ws : List Value) (b : Bool) (decided : sameFields vs ws = .ok b) :
    sameFieldsUnder c vs ws = b :=
  sameData_decided c (.tuple vs) (.tuple ws) b decided

/-- **Where data equality needs the identity profile, two completions disagree**: one separates a pair of closures it
compares, and the completion that equates all closures says yes. -/
theorem sameData_required (v : Value) :
    ∀ w e, sameData v w = .error e →
      (∃ c, sameDataUnder c v w = false) ∧ sameDataUnder Completion.total v w = true := by
  refine Value.rec
    (motive_1 := fun v => ∀ w e, sameData v w = .error e →
      (∃ c, sameDataUnder c v w = false) ∧ sameDataUnder Completion.total v w = true)
    (motive_2 := fun vs => ∀ ws e, sameFields vs ws = .error e →
      (∃ c, sameFieldsUnder c vs ws = false) ∧ sameFieldsUnder Completion.total vs ws = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro literal w e failed
    cases w <;> simp [sameData] at failed
  · intro identity w e failed
    cases w <;> simp [sameData] at failed
  · intro fields ih w e failed
    cases w <;> simp [sameData] at failed
    exact ih _ e failed
  · intro head tail headIH tailIH w e failed
    cases w with
    | cons first rest =>
        simp only [sameData] at failed
        simp only [sameDataUnder]
        obtain ⟨heads, tails⟩ := sameBoth_error_parts failed
        have totalHead : sameDataUnder Completion.total head first = true := by
          rcases heads with heads | ⟨e', heads⟩
          · exact sameData_decided _ head first true heads
          · exact (headIH first e' heads).2
        have totalTail : sameDataUnder Completion.total tail rest = true := by
          rcases tails with tails | ⟨e', tails⟩
          · exact sameData_decided _ tail rest true tails
          · exact (tailIH rest e' tails).2
        refine ⟨?_, by rw [totalHead, totalTail]; rfl⟩
        rcases heads with heads | ⟨e', heads⟩
        · rcases tails with tails | ⟨e', tails⟩
          · rw [heads, tails] at failed; cases failed
          · obtain ⟨c, separated⟩ := (tailIH rest e' tails).1
            exact ⟨c, by rw [separated, Bool.and_false]⟩
        · obtain ⟨c, separated⟩ := (headIH first e' heads).1
          exact ⟨c, by rw [separated]; rfl⟩
    | _ => simp [sameData] at failed
  · intro arity function captured ih w e failed
    cases w with
    | closure otherArity other rest =>
        simp only [sameData] at failed
        split at failed
        · cases failed
        · rename_i different
          have different' : (Value.closure arity function captured).sameTerm (.closure otherArity other rest) = false :=
            by simpa using different
          refine ⟨⟨Completion.first (.closure arity function captured), ?_⟩, rfl⟩
          simp only [sameDataUnder, first_lt different']
          rfl
    | _ => simp [sameData] at failed
  · intro ws e failed
    cases ws <;> simp [sameFields] at failed
  · intro head tail headIH tailIH ws e failed
    cases ws with
    | nil => simp [sameFields] at failed
    | cons first rest =>
        simp only [sameFields] at failed
        simp only [sameFieldsUnder]
        obtain ⟨heads, tails⟩ := sameBoth_error_parts failed
        have totalHead : sameDataUnder Completion.total head first = true := by
          rcases heads with heads | ⟨e', heads⟩
          · exact sameData_decided _ head first true heads
          · exact (headIH first e' heads).2
        have totalTail : sameFieldsUnder Completion.total tail rest = true := by
          rcases tails with tails | ⟨e', tails⟩
          · exact sameFields_decided _ tail rest true tails
          · exact (tailIH rest e' tails).2
        refine ⟨?_, by rw [totalHead, totalTail]; rfl⟩
        rcases heads with heads | ⟨e', heads⟩
        · rcases tails with tails | ⟨e', tails⟩
          · rw [heads, tails] at failed; cases failed
          · obtain ⟨c, separated⟩ := (tailIH rest e' tails).1
            exact ⟨c, by rw [separated, Bool.and_false]⟩
        · obtain ⟨c, separated⟩ := (headIH first e' heads).1
          exact ⟨c, by rw [separated]; rfl⟩

/-! ## The term order -/

mutual
  /-- The term order under a completion. -/
  def compareDataUnder (c : Completion) : Value → Value → Ordering
    | .literal (.integer first), .literal (.integer second) => compareInt first second
    | .literal (.atom first), .literal (.atom second) => compare first second
    | .pid first, .pid second => c.pids first second
    | .closure arity function captured, .closure otherArity other rest =>
        c.closures (.closure arity function captured) (.closure otherArity other rest)
    | .tuple left, .tuple right =>
        if left.length = right.length then compareFieldsUnder c left right
        else compareNat left.length right.length
    | .literal .nil, .literal .nil => .eq
    | .cons left tail, .cons right rest => match compareDataUnder c left right with
      | .eq => compareDataUnder c tail rest
      | order => order
    | left, right => compareNat (rank left) (rank right)

  /-- The field-wise term order under a completion. -/
  def compareFieldsUnder (c : Completion) : List Value → List Value → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | first :: rest, second :: tail => match compareDataUnder c first second with
      | .eq => compareFieldsUnder c rest tail
      | order => order
end

/-- **A decided order is the order under every completion.** -/
theorem compareData_decided (c : Completion) (v : Value) :
    ∀ w o, compareData v w = .ok o → compareDataUnder c v w = o := by
  refine Value.rec
    (motive_1 := fun v => ∀ w o, compareData v w = .ok o → compareDataUnder c v w = o)
    (motive_2 := fun vs => ∀ ws o, compareFields vs ws = .ok o → compareFieldsUnder c vs ws = o)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro literal w o decided
    rcases literal with name | i | _ <;>
      rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp [compareData, compareDataUnder] at decided ⊢ <;> exact decided
  · intro identity w o decided
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData, compareDataUnder] at decided ⊢ <;> try (simp at decided ⊢; exact decided)
    split at decided
    · rename_i same
      cases decided
      rw [same]
      exact (c.pids_eq _ _).mpr rfl
    · cases decided
  · intro fields ih w o decided
    rcases w with (name' | i' | _) | identity' | others | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData, compareDataUnder] at decided ⊢ <;> try (simp at decided ⊢; exact decided)
    split at decided
    · rename_i lengths
      simp only [lengths, ↓reduceIte]
      exact ih others o decided
    · rename_i lengths
      simp only [lengths, ↓reduceIte]
      cases decided
      rfl
  · intro head tail headIH tailIH w o decided
    rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData, compareDataUnder] at decided ⊢ <;> try (simp at decided ⊢; exact decided)
    cases heads : compareData head first with
    | error _ => rw [heads] at decided; cases decided
    | ok order =>
        rw [heads] at decided
        rw [headIH first order heads]
        cases order
        · cases decided; rfl
        · exact tailIH rest o decided
        · cases decided; rfl
  · intro arity function captured ih w o decided
    rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData, compareDataUnder] at decided ⊢ <;> try (simp at decided ⊢; exact decided)
    split at decided
    · rename_i identical
      cases decided
      rw [← (Value.sameTerm_eq_true_iff _ _).mp identical]
      exact c.closures_refl _
    · cases decided
  · intro ws o decided
    cases ws <;> simp [compareFields, compareFieldsUnder] at decided ⊢ <;> exact decided
  · intro head tail headIH tailIH ws o decided
    cases ws with
    | nil => simp [compareFields, compareFieldsUnder] at decided ⊢; exact decided
    | cons first rest =>
        simp only [compareFields, compareFieldsUnder] at decided ⊢
        cases heads : compareData head first with
        | error _ => rw [heads] at decided; cases decided
        | ok order =>
            rw [heads] at decided
            rw [headIH first order heads]
            cases order
            · cases decided; rfl
            · exact tailIH rest o decided
            · cases decided; rfl

/-- **Where the term order needs the identity profile, two completions order it both ways**: they order the first
pair that is not decided equal, two distinct closures or two distinct pids, one way and the other. -/
theorem compareData_required (v : Value) :
    ∀ w e, compareData v w = .error e →
      ∃ below above : Completion, compareDataUnder below v w = .lt ∧ compareDataUnder above v w = .gt := by
  refine Value.rec
    (motive_1 := fun v => ∀ w e, compareData v w = .error e →
      ∃ below above : Completion, compareDataUnder below v w = .lt ∧ compareDataUnder above v w = .gt)
    (motive_2 := fun vs => ∀ ws e, compareFields vs ws = .error e →
      ∃ below above : Completion, compareFieldsUnder below vs ws = .lt ∧ compareFieldsUnder above vs ws = .gt)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro literal w e failed
    rcases literal with name | i | _ <;>
      rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp [compareData] at failed
  · intro identity w e failed
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData] at failed <;> try simp at failed
    split at failed
    · cases failed
    · rename_i different
      rcases Nat.lt_or_gt_of_ne different with lower | higher
      · exact ⟨Completion.byKey (fun _ => 0) false, Completion.byKey (fun _ => 0) true,
          Nat.compare_eq_lt.mpr lower, Nat.compare_eq_gt.mpr lower⟩
      · exact ⟨Completion.byKey (fun _ => 0) true, Completion.byKey (fun _ => 0) false,
          Nat.compare_eq_lt.mpr higher, Nat.compare_eq_gt.mpr higher⟩
  · intro fields ih w e failed
    rcases w with (name' | i' | _) | identity' | others | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData] at failed <;> try simp at failed
    split at failed
    · rename_i lengths
      obtain ⟨below, above, lower, higher⟩ := ih others e failed
      exact ⟨below, above, by simp only [compareDataUnder, lengths, ↓reduceIte, lower],
        by simp only [compareDataUnder, lengths, ↓reduceIte, higher]⟩
    · cases failed
  · intro head tail headIH tailIH w e failed
    rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData] at failed <;> try simp at failed
    cases heads : compareData head first with
    | error e' =>
        obtain ⟨below, above, lower, higher⟩ := headIH first e' heads
        exact ⟨below, above, by simp only [compareDataUnder, lower], by simp only [compareDataUnder, higher]⟩
    | ok order =>
        rw [heads] at failed
        cases order
        · cases failed
        · obtain ⟨below, above, lower, higher⟩ := tailIH rest e failed
          exact ⟨below, above, by simp only [compareDataUnder, compareData_decided below head first .eq heads, lower],
            by simp only [compareDataUnder, compareData_decided above head first .eq heads, higher]⟩
        · cases failed
  · intro arity function captured ih w e failed
    rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData] at failed <;> try simp at failed
    split at failed
    · cases failed
    · rename_i different
      have different' : (Value.closure arity function captured).sameTerm
          (.closure arity' reference' captured') = false :=
        by simpa using different
      exact ⟨Completion.first (.closure arity function captured), Completion.last (.closure arity function captured),
        first_lt different', last_gt different'⟩
  · intro ws e failed
    cases ws <;> simp [compareFields] at failed
  · intro head tail headIH tailIH ws e failed
    cases ws with
    | nil => simp [compareFields] at failed
    | cons first rest =>
        simp only [compareFields] at failed
        cases heads : compareData head first with
        | error e' =>
            obtain ⟨below, above, lower, higher⟩ := headIH first e' heads
            exact ⟨below, above, by simp only [compareFieldsUnder, lower], by simp only [compareFieldsUnder, higher]⟩
        | ok order =>
            rw [heads] at failed
            cases order
            · cases failed
            · obtain ⟨below, above, lower, higher⟩ := tailIH rest e failed
              exact ⟨below, above,
                by simp only [compareFieldsUnder, compareData_decided below head first .eq heads, lower],
                by simp only [compareFieldsUnder, compareData_decided above head first .eq heads, higher]⟩
            · cases failed

/-- The tests of the comparison operators `<`, `=<`, `>` and `>=` on an order. -/
def compareTests : List (Ordering → Bool) :=
  [fun o => o == .lt, fun o => o != .gt, fun o => o == .gt, fun o => o != .lt]

/-- **Every comparison operator**: a decided comparison is its answer under every completion. -/
theorem compareTest_decided {v w : Value} {o : Ordering} (decided : compareData v w = .ok o) :
    ∀ test ∈ compareTests, ∀ c : Completion, test (compareDataUnder c v w) = test o := by
  intro test _ c
  rw [compareData_decided c v w o decided]

/-- **Every comparison operator**: where the comparison needs the profile, two completions answer it differently. -/
theorem compareTest_required {v w : Value} {e : InternalError} (failed : compareData v w = .error e) :
    ∀ test ∈ compareTests, ∃ c₁ c₂ : Completion, test (compareDataUnder c₁ v w) ≠ test (compareDataUnder c₂ v w) := by
  obtain ⟨below, above, lower, higher⟩ := compareData_required v w e failed
  intro test member
  refine ⟨below, above, ?_⟩
  rw [lower, higher]
  simp only [compareTests, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide

/-- Two parts of a pattern under a completion: both must bind. -/
def bothUnder : Option (List Value) → Option (List Value) → Option (List Value)
  | some first, some second => some (first ++ second)
  | _, _ => none

mutual
  /-- Matching under a completion. -/
  def matchPatternUnder (c : Completion) (environment : Environment) : MatchPattern → Value → Option (List Value)
    | .bind, value => some [value]
    | .wildcard, _ => some []
    | .literal expected, value => if sameDataUnder c (.literal expected) value then some [] else none
    | .pinned index, value => match environment[index]? with
      | none => none
      | some existing => if sameDataUnder c existing value then some [] else none
    | .alias pattern, value => (matchPatternUnder c environment pattern value).map (value :: ·)
    | .tuple patterns, .tuple values => matchFieldsUnder c environment patterns values
    | .cons head tail, .cons first rest =>
        bothUnder (matchPatternUnder c environment head first) (matchPatternUnder c environment tail rest)
    | _, _ => none

  /-- Matching position by position under a completion. -/
  def matchFieldsUnder (c : Completion) (environment : Environment) :
      List MatchPattern → List Value → Option (List Value)
    | [], [] => some []
    | pattern :: rest, value :: tail =>
        bothUnder (matchPatternUnder c environment pattern value) (matchFieldsUnder c environment rest tail)
    | _, _ => none
end

theorem both_ok {x y : Except InternalError (Option (List Value))} {r : Option (List Value)}
    (decided : both x y = .ok r) :
    (∃ a b, x = .ok (some a) ∧ y = .ok (some b) ∧ r = some (a ++ b)) ∨ (r = none ∧ (x = .ok none ∨ y = .ok none)) := by
  rcases x with e | (_ | a) <;> rcases y with f | (_ | b) <;> simp [both] at decided ⊢ <;> simp [decided]

theorem both_error_parts {x y : Except InternalError (Option (List Value))} {e : InternalError}
    (failed : both x y = .error e) :
    ((∃ a, x = .ok (some a)) ∨ ∃ e', x = .error e') ∧ ((∃ b, y = .ok (some b)) ∨ ∃ e', y = .error e') := by
  rcases x with e' | (_ | a) <;> rcases y with f | (_ | b) <;> simp [both] at failed ⊢

theorem bothUnder_decided {c₁ c₂ : Option (List Value)} {x y : Except InternalError (Option (List Value))}
    {r : Option (List Value)} (decided : both x y = .ok r)
    (first : ∀ a, x = .ok a → c₁ = a) (second : ∀ b, y = .ok b → c₂ = b) : bothUnder c₁ c₂ = r := by
  rcases both_ok decided with ⟨a, b, rfl, rfl, rfl⟩ | ⟨rfl, hx | hy⟩
  · rw [first _ rfl, second _ rfl]; rfl
  · rw [first _ hx]; rfl
  · rw [second _ hy]; cases c₁ <;> rfl

theorem matched_decided (c : Completion) {x : Value} {v : Value} {r : Option (List Value)}
    (decided : (sameData x v).map (fun same => if same then (some [] : Option (List Value)) else none) = .ok r) :
    (if sameDataUnder c x v then some [] else none) = r := by
  cases same : sameData x v with
  | error _ => rw [same] at decided; cases decided
  | ok b =>
      rw [same] at decided
      simp only [Except.map, Except.ok.injEq] at decided
      rw [sameData_decided c x v b same, decided]

/-- **A decided match is the match under every completion.** -/
theorem matchPattern_decided (c : Completion) (environment : Environment) (pattern : MatchPattern) :
    ∀ v r, matchPattern environment pattern v = .ok r → matchPatternUnder c environment pattern v = r := by
  refine MatchPattern.rec
    (motive_1 := fun pattern => ∀ v r, matchPattern environment pattern v = .ok r →
      matchPatternUnder c environment pattern v = r)
    (motive_2 := fun patterns => ∀ vs r, matchFields environment patterns vs = .ok r →
      matchFieldsUnder c environment patterns vs = r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pattern
  · intro v r decided
    simp only [matchPattern, Except.ok.injEq] at decided
    exact decided
  · intro v r decided
    simp only [matchPattern, Except.ok.injEq] at decided
    exact decided
  · intro expected v r decided
    exact matched_decided c decided
  · intro index v r decided
    simp only [matchPattern] at decided
    simp only [matchPatternUnder]
    cases found : environment[index]? with
    | none => rw [found] at decided; cases decided; rfl
    | some existing =>
        rw [found] at decided
        exact matched_decided c decided
  · intro inner ih v r decided
    simp only [matchPattern] at decided
    simp only [matchPatternUnder]
    cases inside : matchPattern environment inner v with
    | error _ => rw [inside] at decided; cases decided
    | ok found =>
        rw [inside] at decided
        simp only [Except.map, Except.ok.injEq] at decided
        rw [ih v found inside, decided]
  · intro fields ih v r decided
    cases v with
    | tuple vs => exact ih vs r decided
    | _ => simp only [matchPattern, Except.ok.injEq] at decided; exact decided
  · intro head tail headIH tailIH v r decided
    cases v with
    | cons first rest =>
        exact bothUnder_decided decided (fun a h => headIH first a h) (fun b h => tailIH rest b h)
    | _ => simp only [matchPattern, Except.ok.injEq] at decided; exact decided
  · intro vs r decided
    cases vs <;> simp only [matchFields, Except.ok.injEq] at decided <;> exact decided
  · intro pattern rest headIH tailIH vs r decided
    cases vs with
    | nil => simp only [matchFields, Except.ok.injEq] at decided; exact decided
    | cons first tail =>
        exact bothUnder_decided decided (fun a h => headIH first a h) (fun b h => tailIH tail b h)

theorem matchFields_decided (c : Completion) (environment : Environment) (patterns : List MatchPattern)
    (vs : List Value) (r : Option (List Value)) (decided : matchFields environment patterns vs = .ok r) :
    matchFieldsUnder c environment patterns vs = r :=
  matchPattern_decided c environment (.tuple patterns) (.tuple vs) r decided

theorem matched_required {x v : Value} {e : InternalError}
    (failed : (sameData x v).map (fun same => if same then (some [] : Option (List Value)) else none) = .error e) :
    (∃ c, (if sameDataUnder c x v then (some [] : Option (List Value)) else none) = none) ∧
      (if sameDataUnder Completion.total x v then (some [] : Option (List Value)) else none) = some [] := by
  cases same : sameData x v with
  | ok _ => rw [same] at failed; cases failed
  | error e' =>
      obtain ⟨⟨c, separated⟩, total⟩ := sameData_required x v e' same
      exact ⟨⟨c, by rw [separated]; rfl⟩, by rw [total]; rfl⟩

/-- **Where a match needs the identity profile, two completions disagree**: under one that separates a pair of closures
it compares nothing matches, and under the completion that equates all closures the pattern binds. -/
theorem matchPattern_required (environment : Environment) (pattern : MatchPattern) :
    ∀ v e, matchPattern environment pattern v = .error e →
      (∃ c, matchPatternUnder c environment pattern v = none) ∧
        (matchPatternUnder Completion.total environment pattern v).isSome := by
  refine MatchPattern.rec
    (motive_1 := fun pattern => ∀ v e, matchPattern environment pattern v = .error e →
      (∃ c, matchPatternUnder c environment pattern v = none) ∧
        (matchPatternUnder Completion.total environment pattern v).isSome)
    (motive_2 := fun patterns => ∀ vs e, matchFields environment patterns vs = .error e →
      (∃ c, matchFieldsUnder c environment patterns vs = none) ∧
        (matchFieldsUnder Completion.total environment patterns vs).isSome) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pattern
  · intro v e failed
    cases failed
  · intro v e failed
    cases failed
  · intro expected v e failed
    obtain ⟨⟨c, separated⟩, total⟩ := matched_required failed
    exact ⟨⟨c, separated⟩, by simp only [matchPatternUnder, total]; rfl⟩
  · intro index v e failed
    simp only [matchPattern] at failed
    simp only [matchPatternUnder]
    cases found : environment[index]? with
    | none => rw [found] at failed; cases failed
    | some existing =>
        rw [found] at failed
        obtain ⟨⟨c, separated⟩, total⟩ := matched_required failed
        exact ⟨⟨c, separated⟩, by simp only [total]; rfl⟩
  · intro inner ih v e failed
    simp only [matchPattern] at failed
    simp only [matchPatternUnder]
    cases inside : matchPattern environment inner v with
    | ok _ => rw [inside] at failed; cases failed
    | error e' =>
        obtain ⟨⟨c, separated⟩, total⟩ := ih v e' inside
        exact ⟨⟨c, by rw [separated]; rfl⟩, by simpa using total⟩
  · intro fields ih v e failed
    cases v with
    | tuple vs => exact ih vs e failed
    | _ => simp [matchPattern] at failed
  · intro head tail headIH tailIH v e failed
    cases v with
    | cons first rest =>
        simp only [matchPattern] at failed
        simp only [matchPatternUnder]
        obtain ⟨heads, tails⟩ := both_error_parts failed
        have totalHead : (matchPatternUnder Completion.total environment head first).isSome := by
          rcases heads with ⟨a, heads⟩ | ⟨e', heads⟩
          · rw [matchPattern_decided _ environment head first _ heads]; rfl
          · exact (headIH first e' heads).2
        have totalTail : (matchPatternUnder Completion.total environment tail rest).isSome := by
          rcases tails with ⟨b, tails⟩ | ⟨e', tails⟩
          · rw [matchPattern_decided _ environment tail rest _ tails]; rfl
          · exact (tailIH rest e' tails).2
        refine ⟨?_, ?_⟩
        · rcases heads with ⟨a, heads⟩ | ⟨e', heads⟩
          · rcases tails with ⟨b, tails⟩ | ⟨e', tails⟩
            · rw [heads, tails] at failed; cases failed
            · obtain ⟨c, separated⟩ := (tailIH rest e' tails).1
              exact ⟨c, by rw [separated]; cases matchPatternUnder c environment head first <;> rfl⟩
          · obtain ⟨c, separated⟩ := (headIH first e' heads).1
            exact ⟨c, by rw [separated]; rfl⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp totalHead
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp totalTail
          rw [ha, hb]; rfl
    | _ => simp [matchPattern] at failed
  · intro vs e failed
    cases vs <;> simp [matchFields] at failed
  · intro pattern rest headIH tailIH vs e failed
    cases vs with
    | nil => simp [matchFields] at failed
    | cons first tail =>
        simp only [matchFields] at failed
        simp only [matchFieldsUnder]
        obtain ⟨heads, tails⟩ := both_error_parts failed
        have totalHead : (matchPatternUnder Completion.total environment pattern first).isSome := by
          rcases heads with ⟨a, heads⟩ | ⟨e', heads⟩
          · rw [matchPattern_decided _ environment pattern first _ heads]; rfl
          · exact (headIH first e' heads).2
        have totalTail : (matchFieldsUnder Completion.total environment rest tail).isSome := by
          rcases tails with ⟨b, tails⟩ | ⟨e', tails⟩
          · rw [matchFields_decided _ environment rest tail _ tails]; rfl
          · exact (tailIH tail e' tails).2
        refine ⟨?_, ?_⟩
        · rcases heads with ⟨a, heads⟩ | ⟨e', heads⟩
          · rcases tails with ⟨b, tails⟩ | ⟨e', tails⟩
            · rw [heads, tails] at failed; cases failed
            · obtain ⟨c, separated⟩ := (tailIH tail e' tails).1
              exact ⟨c, by rw [separated]; cases matchPatternUnder c environment pattern first <;> rfl⟩
          · obtain ⟨c, separated⟩ := (headIH first e' heads).1
            exact ⟨c, by rw [separated]; rfl⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp totalHead
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp totalTail
          rw [ha, hb]; rfl

theorem matchFields_required (environment : Environment) (patterns : List MatchPattern) (vs : List Value)
    (e : InternalError) (failed : matchFields environment patterns vs = .error e) :
    (∃ c, matchFieldsUnder c environment patterns vs = none) ∧
      (matchFieldsUnder Completion.total environment patterns vs).isSome :=
  matchPattern_required environment (.tuple patterns) (.tuple vs) e failed

/-- **The bindings every completion shares**: where matching under a completion binds, the patterns with their pinned
variables erased bind the same, and matching them needs no profile. -/
theorem matchPattern_erasePins (c : Completion) (environment : Environment) (pattern : MatchPattern) :
    ∀ v bs, matchPatternUnder c environment pattern v = some bs →
      matchPattern environment pattern.erasePins v = .ok (some bs) := by
  refine MatchPattern.rec
    (motive_1 := fun pattern => ∀ v bs, matchPatternUnder c environment pattern v = some bs →
      matchPattern environment pattern.erasePins v = .ok (some bs))
    (motive_2 := fun patterns => ∀ vs bs, matchFieldsUnder c environment patterns vs = some bs →
      matchFields environment (MatchPattern.erasePinsFields patterns) vs = .ok (some bs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pattern
  · intro v bs bound
    simp only [matchPatternUnder, Option.some.injEq] at bound
    subst bound
    rfl
  · intro v bs bound
    simp only [matchPatternUnder, Option.some.injEq] at bound
    subst bound
    rfl
  · intro expected v bs bound
    simp only [matchPatternUnder] at bound
    obtain ⟨b, decided⟩ := sameData_literal expected v
    rw [sameData_decided c _ v b decided] at bound
    cases b
    · cases bound
    · simp only [↓reduceIte, Option.some.injEq] at bound
      subst bound
      simp [MatchPattern.erasePins, matchPattern, decided, Except.map]
  · intro index v bs bound
    simp only [matchPatternUnder] at bound
    split at bound
    · cases bound
    · split at bound
      · cases bound
        rfl
      · cases bound
  · intro inner ih v bs bound
    simp only [matchPatternUnder, Option.map_eq_some_iff] at bound
    obtain ⟨found, inside, rfl⟩ := bound
    simp [MatchPattern.erasePins, matchPattern, ih v found inside, Except.map]
  · intro fields ih v bs bound
    cases v with
    | tuple vs => exact ih vs bs bound
    | _ => simp [matchPatternUnder] at bound
  · intro head tail headIH tailIH v bs bound
    cases v with
    | cons first rest =>
        simp only [matchPatternUnder] at bound
        cases first' : matchPatternUnder c environment head first with
        | none => simp [first', bothUnder] at bound
        | some a =>
        cases rest' : matchPatternUnder c environment tail rest with
        | none => simp [first', rest', bothUnder] at bound
        | some b =>
        simp only [first', rest', bothUnder, Option.some.injEq] at bound
        subst bound
        simp [MatchPattern.erasePins, matchPattern, headIH first a first', tailIH rest b rest', both]
    | _ => simp [matchPatternUnder] at bound
  · intro vs bs bound
    cases vs with
    | nil =>
        simp only [matchFieldsUnder, Option.some.injEq] at bound
        subst bound
        rfl
    | cons _ _ => simp [matchFieldsUnder] at bound
  · intro pattern rest headIH tailIH vs bs bound
    cases vs with
    | nil => simp [matchFieldsUnder] at bound
    | cons first tail =>
        simp only [matchFieldsUnder] at bound
        cases first' : matchPatternUnder c environment pattern first with
        | none => simp [first', bothUnder] at bound
        | some a =>
        cases rest' : matchFieldsUnder c environment rest tail with
        | none => simp [first', rest', bothUnder] at bound
        | some b =>
        simp only [first', rest', bothUnder, Option.some.injEq] at bound
        subst bound
        simp [MatchPattern.erasePinsFields, matchFields, headIH first a first', tailIH tail b rest', both]

theorem matchFields_erasePins (c : Completion) (environment : Environment) (patterns : List MatchPattern)
    (vs : List Value) (bs : List Value) (bound : matchFieldsUnder c environment patterns vs = some bs) :
    matchFields environment (MatchPattern.erasePinsFields patterns) vs = .ok (some bs) :=
  matchPattern_erasePins c environment (.tuple patterns) (.tuple vs) bs bound

/-- **Patterns that need the profile still bind**: the erased patterns bind what every completion under which the
patterns match binds. -/
theorem matchFields_required_shared (environment : Environment) (patterns : List MatchPattern) (vs : List Value)
    (e : InternalError) (failed : matchFields environment patterns vs = .error e) :
    ∃ bs, matchFieldsUnder Completion.total environment patterns vs = some bs ∧
      matchFields environment (MatchPattern.erasePinsFields patterns) vs = .ok (some bs) := by
  obtain ⟨bs, total⟩ := Option.isSome_iff_exists.mp (matchFields_required environment patterns vs e failed).2
  exact ⟨bs, total, matchFields_erasePins _ environment patterns vs bs total⟩

/-! ## Controls -/

namespace SupervaluationControls

/-- Two closures of different functions. -/
abbrev f : Value := .closure 0 (.lambda 7) []
abbrev g : Value := .closure 0 (.lambda 8) []
abbrev ok : Literal := .atom "ok"
abbrev error : Literal := .atom "error"
abbrev one : Value := .literal (.integer 1)
abbrev two : Value := .literal (.integer 2)

/-- `[F|1] == [G|2]` is false: the tails differ under every completion. -/
example : sameData (.cons f one) (.cons g two) = .ok false := rfl

/-- `F == F` holds under every completion; `F == G` needs the profile. -/
example : sameData f f = .ok true ∧ sameData f g = .error (.comparisonProfileRequired f g) := ⟨rfl, rfl⟩

/-- A pinned closure next to a mismatched literal does not match, in either order. -/
example : matchFields [f] [.pinned 0, .literal ok] [g, .literal error] = .ok none ∧
    matchFields [f] [.literal ok, .pinned 0] [.literal error, g] = .ok none := ⟨rfl, rfl⟩

/-- A pinned closure alone needs the profile, and two completions disagree. -/
example : matchPattern [f] (.pinned 0) g = .error (.comparisonProfileRequired f g) ∧
    matchPatternUnder (Completion.first f) [f] (.pinned 0) g = none ∧
    matchPatternUnder Completion.total [f] (.pinned 0) g = some [] := ⟨rfl, rfl, rfl⟩

/-- Arity decides the order of tuples, whatever their closures. -/
example : compareData (.tuple [f]) (.tuple [g, one]) = .ok .lt := rfl

/-- `[F|1] < [F|2]` is decided: identical closures are equal, then the tails decide. -/
example : compareData (.cons f one) (.cons f two) = .ok .lt := rfl

/-- `[F|1] < [G|2]` needs the profile: the first undecided pair is ordered both ways. -/
example : compareData (.cons f one) (.cons g two) = .error (.comparisonProfileRequired f g) ∧
    compareDataUnder (Completion.first f) (.cons f one) (.cons g two) = .lt ∧
    compareDataUnder (Completion.last f) (.cons f one) (.cons g two) = .gt := ⟨rfl, rfl, rfl⟩

/-- Pids: a pid is equal to itself; distinct pids need the profile; an equal pid lets a later field decide. -/
example : compareData (.pid 1) (.pid 1) = .ok .eq ∧
    compareData (.pid 1) (.pid 2) = .error (.comparisonProfileRequired (.pid 1) (.pid 2)) ∧
    compareDataUnder (Completion.byKey (fun _ => 0) false) (.pid 1) (.pid 2) = .lt ∧
    compareDataUnder (Completion.byKey (fun _ => 0) true) (.pid 1) (.pid 2) = .gt ∧
    compareData (.tuple [.pid 1, one]) (.tuple [.pid 1, two]) = .ok .lt := ⟨rfl, rfl, rfl, rfl, rfl⟩

end SupervaluationControls

end Mettapedia.Languages.Erlang
