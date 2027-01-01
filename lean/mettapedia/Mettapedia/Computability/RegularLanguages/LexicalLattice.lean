module

public import Mettapedia.Computability.RegularLanguages.LexicalFusion

/-!
# Token lattices and their ordered projection

A path keeps the original word, authored position and absolute refusal
offset. Every step consumes a positive number of symbols. The executable
unfolding therefore needs at most one round per input symbol. It
represents all paths of this policy, including failed continuations.
No claim is made about segmentations discarded by the policy itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Lattices

universe u v
variable {α : Type u} {κ : Type v}

def token (xs : List α) (m : LexerMatch) : LexerToken α :=
  ⟨m.ruleIndex,xs.take m.length⟩

def prepend (xs : List α) (m : LexerMatch) (r : TokenizationResult α) : TokenizationResult α :=
  ⟨token xs m :: r.tokens,r.remaining,r.refusedAt⟩

inductive Path (rules : List (LexerRule α)) (kind : ℕ → κ) :
    ℕ → List α → TokenizationResult α → Prop
  | endOfText (p : ℕ) : Path rules kind p [] ⟨[],[],none⟩
  | refused {xs : List α} (p : ℕ) (nonempty : xs ≠ [])
      (missing : ∀ m, ¬ LexerCandidate rules xs m) :
    Path rules kind p xs ⟨[],xs,some p⟩
  | step {xs : List α} {m : LexerMatch} {p : ℕ} {r : TokenizationResult α}
      (wins : Wins rules kind xs m)
      (later : Path rules kind (p+m.length) (xs.drop m.length) r) :
    Path rules kind p xs (prepend xs m r)

variable {rules : List (LexerRule α)} {kind : ℕ → κ} {xs : List α} {m : LexerMatch}
    {p : ℕ} {r : TokenizationResult α}

theorem Path.reconstruct (path : Path rules kind p xs r) :
    r.tokens.flatMap LexerToken.text ++ r.remaining = xs := by
  induction path with
  | endOfText | refused => rfl
  | @step xs m p r _ _ ih =>
    change (xs.take m.length ++ r.tokens.flatMap LexerToken.text) ++ r.remaining = xs
    rw [List.append_assoc,ih,List.take_append_drop]

theorem Path.ordered_iff :
    Path rules (fun _ => ()) p xs r ↔ TokenizationDerivation rules p xs r := by
  constructor
  · intro h
    induction h with
    | endOfText => exact .eof _
    | refused _ ne no => exact .refusal _ _ ne no
    | step wins _ ih =>
      exact .next _ _ _ _ ⟨wins.1,fun c h => wins.2 c h rfl⟩ ih
  · intro h
    induction h with
    | eof => exact .endOfText _
    | refusal _ _ ne no => exact .refused _ ne no
    | next _ _ m _ win _ ih =>
      exact .step (m := m) ⟨win.1,fun c h _ => win.2 c h⟩ ih

namespace Recognizer
variable [DecidableEq κ] (R : Recognizer α)

def choices (kind : ℕ → κ) (xs : List α) :=
  (R.report (code kind) singleton xs).choices

/-- At zero fuel a terminal empty suffix is still recognized. A live
nonempty suffix contributes no purported complete result. -/
def paths (kind : ℕ → κ) : ℕ → ℕ → List α → List (TokenizationResult α)
  | _,_,[] => [⟨[],[],none⟩]
  | 0,_,_ :: _ => []
  | n+1,p,a :: xs =>
    let text := a :: xs
    let edges := R.choices kind text
    if edges.isEmpty then [⟨[],text,some p⟩]
    else edges.flatMap fun m =>
      (paths kind n (p+m.length) (text.drop m.length)).map (prepend text m)

section
variable {R : Recognizer α}

theorem Recognizes.no_choices (ok : R.Recognizes rules) :
    (R.choices kind xs).isEmpty = true ↔ ∀ m, ¬ LexerCandidate rules xs m := by
  have head : (R.choices kind xs).head? = lexOne rules xs := ok.chosen _ _
  rw [← lexOne_none_iff,← head]
  cases R.choices kind xs <;> simp

theorem Recognizes.paths_iff (ok : R.Recognizes rules) {fuel : ℕ} (enough : xs.length ≤ fuel) :
    r ∈ R.paths kind fuel p xs ↔ Path rules kind p xs r := by
  induction fuel generalizing p xs r with
  | zero =>
    have e : xs = [] := by simpa using enough
    subst xs
    constructor
    · intro h
      obtain rfl := List.mem_singleton.mp h
      exact .endOfText _
    · intro h
      cases h with
      | endOfText => exact .head _
      | refused _ h => exact (h rfl).elim
      | step win =>
        have bound := Recognizer.exact_candidate.mp win.1
        exact (Nat.not_lt_of_ge bound.2.1 bound.1).elim
  | succ n ih =>
    cases xs with
    | nil =>
      constructor
      · intro h
        obtain rfl := List.mem_singleton.mp h
        exact .endOfText _
      · intro h
        cases h with
        | endOfText => exact .head _
        | refused _ h => exact (h rfl).elim
        | step win =>
          have bound := Recognizer.exact_candidate.mp win.1
          exact (Nat.not_lt_of_ge bound.2.1 bound.1).elim
    | cons a xs =>
      have smaller {m} (win : Wins rules kind (a :: xs) m) :
          ((a :: xs).drop m.length).length ≤ n := by
        have pos := win.1.1
        rw [List.length_drop]
        omega
      rw [paths]
      split
      · rename_i empty
        have no := ok.no_choices.mp empty
        constructor
        · intro h
          obtain rfl := List.mem_singleton.mp h
          exact .refused _ (by simp) no
        · intro h
          cases h with
          | refused => exact .head _
          | step win => exact (no _ win.1).elim
      · rename_i live
        constructor
        · intro h
          obtain ⟨m,kept,rest⟩ := List.mem_flatMap.mp h
          obtain ⟨t,mem,rfl⟩ := List.mem_map.mp rest
          have win := (ok.decision kind _ _).mp kept
          exact .step win ((ih (smaller win)).mp mem)
        · intro h
          cases h with
          | refused _ _ no => exact (live (ok.no_choices.mpr no)).elim
          | @step _ m _ t win tail =>
            exact List.mem_flatMap.mpr ⟨m,(ok.decision kind _ _).mpr win,
              List.mem_map.mpr ⟨t,(ih (smaller win)).mpr tail,rfl⟩⟩

theorem Recognizes.ordered_paths_iff (ok : R.Recognizes rules) :
    r ∈ R.paths (fun _ => ()) xs.length p xs ↔ tokenizeFrom rules p xs = r := by
  rw [ok.paths_iff le_rfl,Path.ordered_iff,tokenizeFrom_eq_iff]

/-- No branch is repeated. Two distinct first edges have distinct rule
indices even when their full payload text is identical. -/
theorem paths_distinct (R : Recognizer α) (kind : ℕ → κ) (fuel p : ℕ) (xs : List α) :
    (R.paths kind fuel p xs).Nodup := by
  induction fuel generalizing p xs with
  | zero => cases xs <;> simp [paths]
  | succ n ih =>
    cases xs with
    | nil => simp [paths]
    | cons a xs =>
      rw [paths]
      split
      · simp
      · refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
        · intro m _
          refine List.pairwise_map.mpr ((ih _ _).imp ?_)
          intro x y diff eq
          apply diff
          cases x; cases y
          simpa [prepend] using eq
        · have distinct := List.pairwise_map.mp
            (show List.Pairwise (· ≠ ·)
              ((R.choices kind (a :: xs)).map (code kind)) from
                R.no_duplicate_kinds (code kind) singleton _)
          refine distinct.imp ?_
          intro x y diff r hr t ht eq
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
          apply diff
          exact congrArg kind (congrArg LexerToken.ruleIndex
            (List.cons.inj (congrArg TokenizationResult.tokens eq)).1)

theorem Recognizes.ordered_singleton (ok : R.Recognizes rules) (p : ℕ) (xs : List α) :
    R.paths (fun _ => ()) xs.length p xs = [tokenizeFrom rules p xs] := by
  have eq := fun r => ok.ordered_paths_iff (xs := xs) (p := p) (r := r)
  have witness := (eq _).mpr rfl
  have unique := R.paths_distinct (fun _ => ()) xs.length p xs
  generalize he : R.paths (fun _ => ()) xs.length p xs = results at *
  cases results with
  | nil => contradiction
  | cons r rs =>
    have root := (eq r).mp (.head _)
    subst r
    have empty : rs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have tail := (eq t).mp (.tail _ ht)
      subst t
      exact (List.nodup_cons.mp unique).1 ht
    rw [empty]

end

end Recognizer

end Lattices

/-!
## Projection to ordered lexer automata

A recognizer carrying all marks supplies a scalar automaton for the
ordered word inferences without any extra recognition assumption.
The converse is false. Duplicating the only rule is unobservable by
the scalar specification and observable by full recognition as soon
as the language is inhabited.
-/

section Projection

universe u v
variable {α : Type u} {κ : Type v}

theorem Accepted.getD (rules : List (LexerRule α)) (word : List α) (i : ℕ) :
    Accepted rules word i ↔ word ∈ (rules.map LexerRule.language).getD i 0 := by
  unfold Accepted
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases rules[i]? with
  | none => simp [Language.notMem_zero]
  | some r => simp

theorem Path.tokens_valid {rules : List (LexerRule α)} {kind : ℕ → κ}
    {p : ℕ} {xs : List α} {r : TokenizationResult α} (path : Path rules kind p xs r) :
    ∀ x ∈ r.tokens, x.Valid rules := by
  induction path with
  | endOfText | refused => simp
  | @step xs m p r win _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | tail
    · obtain ⟨pos,le,yes⟩ := Recognizer.exact_candidate.mp win.1
      exact ⟨by simpa [token,List.length_take_of_le le] using pos,yes⟩
    · exact ih _ tail

namespace Recognizer
variable (R : Recognizer α)

def project : LexerAutomaton α :=
  {R.machine with first := fun s => (R.indices (some s)).head?}

private theorem first_iff {xs : List ℕ} (sorted : xs.Pairwise (· < ·)) (i : ℕ) :
    xs.head? = some i ↔ i ∈ xs ∧ ∀ j < i, j ∉ xs := by
  cases xs with
  | nil => simp
  | cons a xs =>
    have lt := (List.pairwise_cons.mp sorted).1
    constructor
    · intro h
      obtain rfl : a = i := Option.some.inj h
      refine ⟨.head _,?_⟩
      intro j lower mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact lt_irrefl _ lower
      · exact (Nat.not_lt_of_ge lower.le) (lt _ tail)
    · rintro ⟨member,least⟩
      rcases List.mem_cons.mp member with rfl | tail
      · rfl
      · exact (least _ (lt _ tail) (.head _)).elim

theorem Recognizes.project {R : Recognizer α} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules) :
    R.project.Recognizes (rules.map LexerRule.language) := by
  constructor
  · intro word s state i
    change R.machine.State at s
    have eq : R.run R.initial word = some s :=
      (R.run_eq_behind _ _).trans state
    change (R.indices (some s)).head? = some i ↔ _
    rw [← eq,first_iff (R.sorted _)]
    have member (j : ℕ) := (ok word j).trans (Accepted.getD _ _ _)
    simp only [member]
  · intro word missing L mem rest
    obtain ⟨rule,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp inside
    intro member
    exact no_extension ok ((R.run_eq_behind _ _).trans missing) rest i
      ⟨rule,atIndex,member⟩

theorem Recognizes.project_head {R : Recognizer α} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules) [DecidableEq κ] (kind : ℕ → κ) (xs : List α) :
    R.project.scan R.project.start 0 none xs = (R.choices kind xs).head? := by
  rw [R.project.scan_eq_lexOne ok.project]
  exact (ok.chosen kind xs).symm

end Recognizer

theorem scalar_duplicate {A : LexerAutomaton α} {L : Language α} (ok : A.Recognizes [L]) :
    A.Recognizes [L,L] := by
  constructor
  · intro word s here i
    rw [ok.first _ _ here]
    cases i with
    | zero => simp [List.getD_eq_getElem?_getD]
    | succ i =>
      have old : word ∉ [L].getD (i+1) 0 := by
        simp [List.getD_eq_getElem?_getD,Language.notMem_zero]
      have new : ¬ (word ∈ [L,L].getD (i+1) 0 ∧
          ∀ j < i+1, word ∉ [L,L].getD j 0) := by
        rintro ⟨hit,least⟩
        cases i with
        | zero => exact least 0 (by decide) hit
        | succ i => simp [List.getD_eq_getElem?_getD,Language.notMem_zero] at hit
      exact iff_of_false (fun h => old h.1) new
  · intro word missing K mem
    have eq : K = L := by simpa using mem
    exact ok.stop _ missing _ (by simp [eq])

theorem full_distinguishes_duplicate {R : Recognizer α} {rule : LexerRule α}
    (ok : R.Recognizes [rule]) {word : List α} (member : word ∈ rule.language) :
    ¬ R.Recognizes [rule,rule] := by
  intro both
  have two := (both word 1).mpr ⟨rule,rfl,member⟩
  have lt := ((ok _ _).mp two).bound
  exact (Nat.lt_irrefl _ lt)

end Projection

end Mettapedia.Computability.RegularLanguages.Lexical
