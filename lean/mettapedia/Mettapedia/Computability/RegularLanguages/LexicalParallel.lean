module

public import Mettapedia.Computability.RegularLanguages.LexicalLattice
public import Mettapedia.Computability.RegularLanguages.LexicalBoundary
public import Mathlib.Data.List.Basic

/-!
# Parallel tokenization and certified boundaries

A *particular* path joins across a given boundary if and only if no
longer word in the chosen group straddles the boundary, tested at every
token start on the left. Other groups can still cross. For the ordered
winner policy this reduces to absence of any crossing at those starts.
The right path may itself refuse. Its absolute offset is preserved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Paths

universe u v
variable {α : Type u} {κ : Type v}

variable {rules : List (LexerRule α)} {kind : ℕ → κ} {xs ys : List α}
    {m : LexerMatch} {p : ℕ} {r t : TokenizationResult α}

def attach (tokens : List (LexerToken α)) (result : TokenizationResult α) :
    TokenizationResult α :=
  ⟨tokens ++ result.tokens, result.remaining, result.refusedAt⟩

@[simp] theorem attach_nil (r : TokenizationResult α) : attach [] r = r := rfl

theorem attach_assoc (us vs : List (LexerToken α)) (r : TokenizationResult α) :
    attach (us ++ vs) r = attach us (attach vs r) := by
  simp [attach]

def CrossesGroup (rules : List (LexerRule α)) (kind : ℕ → κ) (xs ys : List α) (m : LexerMatch) :=
  ∃ x, LexerCandidate rules (xs ++ ys) x ∧ xs.length < x.length ∧
    kind x.ruleIndex = kind m.ruleIndex

theorem Wins.extends_iff (h : Wins rules kind xs m) :
    Wins rules kind (xs ++ ys) m ↔ ¬ CrossesGroup rules kind xs ys m := by
  constructor
  · rintro win ⟨x,yes,lt,same⟩
    exact (Nat.not_lt_of_ge ((win.2 x yes same).1.trans
      (Recognizer.exact_candidate.mp h.1).2.1)) lt
  · intro no
    refine ⟨candidate_append h.1 ys,fun x yes same => h.2 x ?_ same⟩
    exact candidate_before yes (le_of_not_gt fun lt => no ⟨x,yes,lt,same⟩)

theorem one_group_iff :
    CrossesGroup rules (fun _ => ()) xs ys m ↔ Crosses rules xs ys := by
  simp [CrossesGroup,Crosses]

theorem Path.prepend_iff (bound : m.length ≤ xs.length) :
    Path rules kind p xs (prepend xs m r) ↔
      Wins rules kind xs m ∧ Path rules kind (p+m.length) (xs.drop m.length) r := by
  refine ⟨fun h => ?_,fun h => .step h.1 h.2⟩
  generalize e : prepend xs m r = result at h
  cases h with
  | endOfText | refused => simp [prepend] at e
  | @step xs n _ s win tail =>
    have same := (List.cons.inj (congrArg TokenizationResult.tokens e)).1
    have sameLength := congrArg (fun t => t.text.length) same
    have bound' := (Recognizer.exact_candidate.mp win.1).2.1
    change (xs.take m.length).length = (xs.take n.length).length at sameLength
    rw [List.length_take_of_le bound,List.length_take_of_le bound'] at sameLength
    have equal : m = n := by
      have ind : m.ruleIndex = n.ruleIndex := congrArg LexerToken.ruleIndex same
      cases m; cases n
      cases sameLength; cases ind; rfl
    have rest : r = s := by
      cases r; cases s
      simp [prepend] at e
      simp [e]
    subst n; subst s
    exact ⟨win,tail⟩

/-- Only group-wise crossings matter for survival of the chosen path. -/
inductive Compatible (rules : List (LexerRule α)) (kind : ℕ → κ) (ys : List α) :
    ℕ → List α → TokenizationResult α → Prop
  | endOfText (p : ℕ) : Compatible rules kind ys p [] ⟨[],[],none⟩
  | step {xs : List α} {m : LexerMatch} {p : ℕ} {r : TokenizationResult α}
      (win : Wins rules kind xs m)
      (no : ¬ CrossesGroup rules kind xs ys m)
      (tail : Compatible rules kind ys (p+m.length) (xs.drop m.length) r) :
    Compatible rules kind ys p xs (prepend xs m r)

theorem Compatible.path (h : Compatible rules kind ys p xs r) :
    Path rules kind p xs r ∧ r.refusedAt = none := by
  induction h with
  | endOfText => exact ⟨.endOfText _,rfl⟩
  | step win _ _ ih => exact ⟨.step win ih.1,ih.2⟩

theorem Compatible.join (h : Compatible rules kind ys p xs r)
    (tail : Path rules kind (p+xs.length) ys t) :
    Path rules kind p (xs ++ ys) (attach r.tokens t) := by
  induction h with
  | endOfText => exact tail
  | @step xs m p s win no _ ih =>
    have bound := (Recognizer.exact_candidate.mp win.1).2.1
    have offset : p + m.length + (xs.drop m.length).length = p + xs.length := by
      rw [List.length_drop]
      omega
    rw [← offset] at tail
    have next := ih tail
    rw [← List.drop_append_of_le_length bound] at next
    have joined := Path.step (win.extends_iff.mpr no) next
    simpa [prepend,attach,token,List.take_append_of_le_length bound] using joined

theorem Path.compatible (left : Path rules kind p xs r) (whole : r.refusedAt = none)
    (joined : Path rules kind p (xs ++ ys) (attach r.tokens t)) :
    Compatible rules kind ys p xs r := by
  induction left with
  | endOfText => exact .endOfText _
  | refused => contradiction
  | @step xs m p s win _ ih =>
    have bound := (Recognizer.exact_candidate.mp win.1).2.1
    have eq : attach (prepend xs m s).tokens t =
        prepend (xs ++ ys) m (attach s.tokens t) := by
      simp [prepend,attach,token,List.take_append_of_le_length bound]
    rw [eq] at joined
    have le : m.length ≤ (xs ++ ys).length := by simp; omega
    obtain ⟨kept,next⟩ := (Path.prepend_iff le).mp joined
    rw [List.drop_append_of_le_length bound] at next
    exact .step win (win.extends_iff.mp kept) (ih whole next)

theorem Path.join_iff (left : Path rules kind p xs r) (whole : r.refusedAt = none)
    (right : Path rules kind (p+xs.length) ys t) :
    Path rules kind p (xs ++ ys) (attach r.tokens t) ↔ Compatible rules kind ys p xs r :=
  ⟨left.compatible whole,fun h => h.join right⟩

theorem ordered_path (rules : List (LexerRule α)) (p : ℕ) (xs : List α) :
    Path rules (fun _ => ()) p xs (tokenizeFrom rules p xs) :=
  Path.ordered_iff.mpr ((tokenizeFrom_eq_iff _ _ _ _).mp rfl)

/-- A cut can be used by independently run ordered scanners exactly when
the complete left result satisfies the path-wise test. -/
theorem tokenize_cut_iff (rules : List (LexerRule α)) (p : ℕ) (xs ys : List α) :
    (tokenizeFrom rules p xs).refusedAt = none ∧
      tokenizeFrom rules p (xs ++ ys) =
        attach (tokenizeFrom rules p xs).tokens (tokenizeFrom rules (p+xs.length) ys) ↔
    Compatible rules (fun _ => ()) ys p xs (tokenizeFrom rules p xs) := by
  rw [tokenizeFrom_eq_iff,← Path.ordered_iff]
  constructor
  · rintro ⟨whole,joined⟩
    exact (ordered_path _ _ _).compatible whole joined
  · intro ok
    exact ⟨ok.path.2,ok.join (ordered_path _ _ _)⟩

end Paths

/-!
## Parallel product of token lattices

The independence condition visits all reachable left token starts, not
just the last token of the primary path. Under this condition one can
enumerate right-hand paths once, independently, and take a Cartesian
product with the left lattice. The theorem preserves *list order* and
multiplicities as well as the set of paths, including refusal leaves.
-/

section Products

universe u v
variable {α : Type u} {κ : Type v}

variable {rules : List (LexerRule α)} {kind : ℕ → κ} {xs ys : List α}
    {p : ℕ} {r : TokenizationResult α}

inductive Independent (rules : List (LexerRule α)) (kind : ℕ → κ) (ys : List α) :
    List α → Prop
  | boundary : Independent rules kind ys []
  | next {xs : List α} (progress : ∃ m, LexerCandidate rules xs m)
      (no : ¬ Crosses rules xs ys)
      (children : ∀ m, Wins rules kind xs m → Independent rules kind ys (xs.drop m.length)) :
    Independent rules kind ys xs

theorem Independent.safe (h : Independent rules kind ys xs)
    (left : Path rules kind p xs r) : Compatible rules kind ys p xs r := by
  induction left with
  | endOfText => exact .endOfText _
  | refused _ ne none =>
    cases h with
    | boundary => contradiction
    | next yes =>
      obtain ⟨m,hit⟩ := yes
      exact (none m hit).elim
  | step win _ ih =>
    cases h with
    | boundary =>
      have exact := Recognizer.exact_candidate.mp win.1
      exact (Nat.not_lt_of_ge exact.2.1 exact.1).elim
    | next _ no children =>
      refine .step win ?_ (ih (children _ win))
      rintro ⟨m,hit,lt,_⟩
      exact no ⟨m,hit,lt⟩

namespace Recognizer
variable [DecidableEq κ] {R : Recognizer α} (ok : R.Recognizes rules)

include ok in
theorem paths_fuel {n k : ℕ} (a : xs.length ≤ n) (b : xs.length ≤ k) :
    R.paths kind n p xs = R.paths kind k p xs := by
  induction n generalizing xs p k with
  | zero =>
    have e : xs = [] := by simpa using a
    subst xs
    cases k <;> rfl
  | succ n ih =>
    cases xs with
    | nil => cases k <;> rfl
    | cons x xs =>
      cases k with
      | zero => simp at b
      | succ k =>
        rw [paths,paths]
        split
        · rfl
        · apply List.flatMap_congr
          intro m mem
          have pos := ((ok.decision kind _ _).mp mem).1.1
          have bound : ((x :: xs).drop m.length).length ≤ n ∧
              ((x :: xs).drop m.length).length ≤ k := by
            rw [List.length_drop]
            omega
          rw [ih bound.1 bound.2]

def enumerate (R : Recognizer α) (kind : ℕ → κ) (p : ℕ) (xs : List α) :=
  R.paths kind xs.length p xs

include ok in
theorem enumerate_step (yes : ∃ m, LexerCandidate rules xs m) :
    R.enumerate kind p xs =
      (R.choices kind xs).flatMap fun m =>
        (R.enumerate kind (p+m.length) (xs.drop m.length)).map (prepend xs m) := by
  have nonempty : (R.choices kind xs).isEmpty ≠ true := by
    obtain ⟨m,hit⟩ := yes
    exact fun empty => ok.no_choices.mp empty m hit
  cases xs with
  | nil =>
    obtain ⟨m,hit⟩ := yes
    have e := Recognizer.exact_candidate.mp hit
    exact (Nat.not_lt_of_ge e.2.1 e.1).elim
  | cons x xs =>
    unfold enumerate
    rw [List.length_cons,paths,ite_eq_right nonempty]
    apply List.flatMap_congr
    intro m mem
    have pos := ((ok.decision kind _ _).mp mem).1.1
    have bound : ((x :: xs).drop m.length).length ≤ xs.length := by
      rw [List.length_drop,List.length_cons]
      omega
    rw [paths_fuel ok bound le_rfl]

/-- The suffix enumeration has an absolute start offset and is reused
unchanged for each left path. -/
def product (left right : List (TokenizationResult α)) :=
  left.flatMap fun l => right.map (attach l.tokens)

include ok in
theorem enumerate_product (h : Independent rules kind ys xs) (p : ℕ) :
    R.enumerate kind p (xs ++ ys) =
      product (R.enumerate kind p xs) (R.enumerate kind (p+xs.length) ys) := by
  induction h generalizing p with
  | boundary =>
    have e : R.enumerate kind p [] = [⟨[],[],none⟩] := rfl
    have empty : @attach α [] = id := rfl
    simp [e,product,empty]
  | @next xs yes no _ ih =>
    have yes' : ∃ m, LexerCandidate rules (xs ++ ys) m := by
      obtain ⟨m,hit⟩ := yes
      exact ⟨m,candidate_append hit _⟩
    have same : R.choices kind (xs ++ ys) = R.choices kind xs :=
      (ok.all_stable_iff kind).mpr no
    rw [enumerate_step ok yes',same,enumerate_step ok yes,product,List.flatMap_assoc]
    apply List.flatMap_congr
    intro m mem
    have win := (ok.decision kind _ _).mp mem
    have bound := (Recognizer.exact_candidate.mp win.1).2.1
    have offset : p + m.length + (xs.drop m.length).length = p + xs.length := by
      rw [List.length_drop]
      omega
    rw [List.drop_append_of_le_length bound,ih m win,offset,product,List.map_flatMap,
      List.flatMap_map]
    apply List.flatMap_congr
    intro r _
    rw [List.map_map]
    apply List.map_congr_left
    intro t _
    simp [prepend,attach,token,List.take_append_of_le_length bound]

include ok in
theorem path_factorization (h : Independent rules kind ys xs) :
    Path rules kind p (xs ++ ys) r ↔
      ∃ l t, Path rules kind p xs l ∧ l.refusedAt = none ∧
        Path rules kind (p+xs.length) ys t ∧ r = attach l.tokens t := by
  constructor
  · intro path
    have e : r ∈ R.enumerate kind p (xs ++ ys) := (ok.paths_iff le_rfl).mpr path
    rw [enumerate_product ok h,product] at e
    obtain ⟨l,inLeft,tail⟩ := List.mem_flatMap.mp e
    obtain ⟨t,inRight,eq⟩ := List.mem_map.mp tail
    have left := (ok.paths_iff le_rfl).mp inLeft
    exact ⟨l,t,left,(h.safe left).path.2,(ok.paths_iff le_rfl).mp inRight,eq.symm⟩
  · rintro ⟨l,t,left,_,right,rfl⟩
    exact (h.safe left).join right

end Recognizer

end Products

/-!
## Certifying token boundaries by adjacent symbols

Any word crossing a cut contains the adjacent pair on that cut. A
two-step obstruction suffices even for an overapproximating automaton.
For token languages outside that automaton a separate guard excludes
partial openers and open constructs at the cut. In particular, a test
on ordinary tokens alone says nothing about a protected region.
-/

section Pairs

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
variable {R : Recognizer α} {rules : List (LexerRule α)} {a b : α}

def Forbids (R : Recognizer α) (a b : α) : Prop :=
  ∀ s, R.advance (R.advance s a) b = none

def blocked (R : Recognizer α) [Fintype R.State] (a b : α) :=
  decide (∀ s, (R.advance (R.advance s a) b).isNone)

theorem blocked_iff [Fintype R.State] :
    R.blocked a b = true ↔ R.Forbids a b := by
  simp [blocked,Forbids]

/-- Useful occurrences require both a reachable entrance and an exit
from which acceptance remains possible, including immediate acceptance. -/
def Useful (R : Recognizer α) (a b : α) :=
  ∃ left s t right, R.run R.initial left = some s ∧
    R.advance (R.advance (some s) a) b = some t ∧
    R.finalState (R.run (some t) right) = true

theorem useful_iff :
    R.Useful a b ↔ ∃ left right, R.finalState (R.run R.initial (left ++ a :: b :: right)) = true := by
  constructor
  · rintro ⟨left,s,t,right,here,through,accepted⟩
    exact ⟨left,right,by rwa [run_append,here,run_cons,run_cons,through]⟩
  · rintro ⟨left,right,accepted⟩
    rw [run_append,run_cons,run_cons] at accepted
    cases entry : R.run R.initial left with
    | none => simp [entry,advance,finalState] at accepted
    | some s =>
      rw [entry] at accepted
      cases exit : R.advance (R.advance (some s) a) b with
      | none => simp [exit,finalState] at accepted
      | some t => exact ⟨left,s,t,right,entry,exit,exit ▸ accepted⟩

theorem Forbids.unusable (no : R.Forbids a b) : ¬ R.Useful a b := by
  rintro ⟨_,s,_,_,_,through,_⟩
  simp [no s] at through

theorem Recognizes.adjacent (ok : R.Recognizes rules) :
    R.Useful a b ↔ ∃ left right i, Accepted rules (left ++ a :: b :: right) i := by
  rw [useful_iff]
  exact exists_congr fun left => exists_congr fun right =>
    (R.finalState_iff _).trans (exists_congr fun i => ok _ i)

end Recognizer

/-- Conservative condition quantified over all possible token starts on
the left. Starts in the interior of a token may be overapproximated. -/
def SafeCut (rules : List (LexerRule α)) (xs ys : List α) :=
  ∀ s, s <:+ xs → s ≠ [] → ¬ Crosses rules s ys

variable {R : Recognizer α} {rules : List (LexerRule α)} {xs ys : List α} {a b : α}

theorem SafeCut.drop (safe : SafeCut rules xs ys) (n : ℕ) :
    SafeCut rules (xs.drop n) ys :=
  fun s suffix => safe s (suffix.trans (List.drop_suffix n xs))

structure Guard (α : Type u) where
  opener : List α
  closed : List α → Prop

/-- A protected word starts with this opener. No strict prefix already
reports the closing delimiter of this word. -/
def Guard.Protects (g : Guard α) (w : List α) :=
  g.opener <+: w ∧ ∀ s c rest, w = s ++ c :: rest → ¬ g.closed s

/-- Inspect raw suffixes, including those beginning inside another word.
The first test also sees an opener split between the two blocks. -/
def Guard.AtRisk (g : Guard α) (xs ys : List α) :=
  ∃ s, s <:+ xs ∧ s ≠ [] ∧ g.opener <+: s ++ ys ∧ ¬ g.closed s

/-- Every legal word is covered by the automaton or by an explicit
delimiter condition. Additional spurious acceptances are harmless. -/
def Covered (rules : List (LexerRule α)) (R : Recognizer α) (guards : List (Guard α)) :=
  ∀ word i, Accepted rules word i →
    R.finalState (R.run R.initial word) = true ∨ ∃ g ∈ guards, g.Protects word

theorem Recognizer.Recognizes.covered (ok : R.Recognizes rules) (guards : List (Guard α)) :
    Covered rules R guards :=
  fun w i yes => .inl ((R.finalState_iff _).mpr ⟨i,(ok w i).mpr yes⟩)

theorem Covered.append {guards : List (Guard α)} (cover : Covered rules R guards)
    {extra : List (LexerRule α)} (guarded : ∀ rule ∈ extra, ∀ w ∈ rule.language,
      ∃ g ∈ guards, g.Protects w) :
    Covered (rules ++ extra) R guards := by
  rintro w _ ⟨rule,atIndex,yes⟩
  rcases List.mem_append.mp (List.mem_of_getElem? atIndex) with old | new
  · obtain ⟨j,atOld⟩ := List.getElem?_of_mem old
    exact cover w j ⟨rule,atOld,yes⟩
  · exact .inr (guarded rule new w yes)

theorem SafeCut.of_covered {guards : List (Guard α)}
    (cover : Covered rules R guards) (no : ¬ R.Useful a b)
    (clear : ∀ g ∈ guards, ¬ g.AtRisk (xs ++ [a]) (b :: ys)) :
    SafeCut rules (xs ++ [a]) (b :: ys) := by
  intro s suffix nonempty crossed
  obtain ⟨c,rest,tail,i,eq,accepted⟩ := crosses_iff.mp crossed
  rw [List.cons_append] at eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  rcases cover _ i accepted with automaton | ⟨g,inSet,opens,notClosed⟩
  · have last : s.getLast? = some a := by
      rw [List.getLast?_eq_some_getLast nonempty,suffix.getLast nonempty]
      simp
    obtain ⟨front,rfl⟩ := List.getLast?_eq_some_iff.mp last
    apply no
    apply Recognizer.useful_iff.mpr
    exact ⟨front,rest,by simpa using automaton⟩
  · apply clear g inSet
    refine ⟨s,suffix,nonempty,?_,notClosed s _ _ rfl⟩
    have e := opens.trans (List.prefix_append (s ++ b :: rest) tail)
    simpa using e

theorem SafeCut.of_forbidden (ok : R.Recognizes rules) (no : R.Forbids a b) :
    SafeCut rules (xs ++ [a]) (b :: ys) :=
  of_covered (ok.covered []) no.unusable (by simp)

theorem SafeCut.independent {xs : List α} {kind : ℕ → κ} (safe : SafeCut rules xs ys) (p : ℕ)
    (all : ∀ r, Path rules kind p xs r → r.refusedAt = none) :
    Independent rules kind ys xs := by
  by_cases empty : xs = []
  · subst xs
    exact .boundary
  have yes : ∃ m, LexerCandidate rules xs m := by
    by_contra! no
    have h := all _ (.refused p empty no)
    cases h
  refine .next yes (safe xs List.suffix_rfl empty) ?_
  intro m win
  apply (safe.drop m.length).independent (p+m.length)
  exact fun r next => all (prepend xs m r) (.step win next)
termination_by xs.length
decreasing_by
  have pos := win.1.1
  rw [List.length_drop]
  have len := List.length_pos_iff.mpr empty
  omega

/-- Independent scanning remains exact on malformed text. A failure
inside the first piece keeps its absolute position and absorbs the
whole right piece into the unmatched suffix. -/
def concatenate (ys : List α) (left right : TokenizationResult α) : TokenizationResult α :=
  match left.refusedAt with
  | none => attach left.tokens right
  | some p => ⟨left.tokens,left.remaining ++ ys,some p⟩

theorem SafeCut.tokenize (safe : SafeCut rules xs ys) (p : ℕ) :
    tokenizeFrom rules p (xs ++ ys) =
      concatenate ys (tokenizeFrom rules p xs) (tokenizeFrom rules (p+xs.length) ys) := by
  fun_induction tokenizeFrom rules p xs with
  | case1 => rfl
  | case2 p xs nonempty absent =>
    have joined := (decision_iff.mpr (safe xs List.suffix_rfl nonempty)).trans absent
    rw [tokenizeFrom_refused (by simp [nonempty]) joined]
    rfl
  | case3 p xs nonempty m found rest ih =>
    have joined := (decision_iff.mpr (safe xs List.suffix_rfl nonempty)).trans found
    have bound := lexOne_bound found
    have offset : p + m.length + (xs.drop m.length).length = p + xs.length := by
      rw [List.length_drop]
      omega
    rw [tokenizeFrom_next joined,List.take_append_of_le_length bound,
      List.drop_append_of_le_length bound,ih (safe.drop m.length),offset]
    dsimp only [rest]
    cases h : (tokenizeFrom rules (p+m.length) (xs.drop m.length)).refusedAt <;>
      simp [concatenate,attach,h]

end Pairs

end Mettapedia.Computability.RegularLanguages.Lexical
