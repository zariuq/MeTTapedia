module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Texts

/-!
# One inference for each production

A production `Sum. Exp ::= Num "+" Exp` is the inference

    (reads "Num" $p0 $p1 $t0) (word-at "+" $p1 $p2) (reads "Exp" $p2 $p3 $t2) --- (reads "Exp" $p0 $p3 (Sum $t0 $t2))

`(reads C P E T)` says that the text between the places `P` and `E` belongs to the category `C` and has the tree `T`.

What is derived are exactly the trees of the parse trees (`reads_iff`). If a text has two trees, then both are derived.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReadingTexts

open JudgmentsWithProofs.PagesAboutTrees
open Mettapedia.GSLT.Parsing.CanonicalGrammar

/-! ## The inferences -/

section Productions
variable {S K : Type}

/-- The premise for the symbol `i` of a production. It leads from the place in front of the symbol to the one behind
it. -/
def premise (p : Pattern S K) (i : Nat) : Sym → PatternJudgment S K
  | .rule c => say .reads [quoted c, p, un (.here (i + 1)), un (.tree i)]
  | .fixed w => say .wordAt [quoted w, p, un (.here (i + 1))]
  | .token k => say .tokenAt [quoted k, p, un (.begins i), un (.text i), un (.here (i + 1))]

def premises (p : Pattern S K) (i : Nat) : List Sym → List (PatternJudgment S K)
  | [] => []
  | s :: rest => premise p i s :: premises (un (.here (i + 1))) (i + 1) rest

/-- The place behind the symbols. An empty production ends where it begins. -/
def lastPlace (p : Pattern S K) (i : Nat) : List Sym → Pattern S K
  | [] => p
  | _ :: rest => lastPlace (un (.here (i + 1))) (i + 1) rest

/-- The trees of the symbols that have one. -/
def trees (i : Nat) : List Sym → List (Pattern S K)
  | [] => []
  | .rule _ :: rest => un (.tree i) :: trees (i + 1) rest
  | .fixed _ :: rest => trees (i + 1) rest
  | .token k :: rest => make .tokenText [quoted k, un (.text i)] :: trees (i + 1) rest

/-- **The inference of a production** for texts that begin at the place `first`. If `check` is true, then the inference
asks whether the category can end at the last place. -/
def productionInference (p : Production) (first : Pattern S K) (check : Bool) : TextInference S K where
  asks := premises first 0 p.rhs ++ if check then [say .follows [quoted p.lhs, lastPlace first 0 p.rhs]] else []
  checks := []
  conclusion := say .reads [quoted p.lhs, first, lastPlace first 0 p.rhs, made p.label (trees 0 p.rhs)]

def wordAtInference : TextInference S K :=
  ⟨[], [], say .wordAt [un .w, make .word [un .w, un .b, un .r], un .r]⟩

def tokenAtInference : TextInference S K :=
  ⟨[], [], say .tokenAt [un .k, make .token [un .k, un .b, un .x, un .r], un .b, un .x, un .r]⟩
end Productions

/-- The inferences for the trees, one for each production. -/
inductive PlainSite (productions : List Production)
  | wordAt | tokenAt
  | production (p : Production) (mem : p ∈ productions)

def plainInference (S K : Type) (productions : List Production) : PlainSite productions → TextInference S K
  | .wordAt => wordAtInference
  | .tokenAt => tokenAtInference
  | .production p _ => productionInference p (un (.here 0)) false

/-- **One inference for each production.** -/
def plainInferences (S K : Type) (productions : List Production) : TextPage S K :=
  page (plainInference S K productions)

/-! ## What the premises of a production ask for -/

section Between
variable {S K : Type}

/-- What the premises of a production ask for: `rhs` is between the places `a` and `e`, and `ts` are the trees. -/
inductive Between (D : TextJudgment S K → Prop) :
    List Sym → TextTree S K → TextTree S K → List (TextTree S K) → Prop
  | nil (a : TextTree S K) : Between D [] a a []
  | rule {c : String} {rest : List Sym} {a b e t : TextTree S K} {ts : List (TextTree S K)}
      (first : D (say .reads [quoted c, a, b, t])) (others : Between D rest b e ts) :
      Between D (.rule c :: rest) a e (t :: ts)
  | fixed {w : String} {rest : List Sym} {a b e : TextTree S K} {ts : List (TextTree S K)}
      (first : D (say .wordAt [quoted w, a, b])) (others : Between D rest b e ts) :
      Between D (.fixed w :: rest) a e ts
  | token {k : String} {rest : List Sym} {a s x b e : TextTree S K} {ts : List (TextTree S K)}
      (first : D (say .tokenAt [quoted k, a, s, x, b])) (others : Between D rest b e ts) :
      Between D (.token k :: rest) a e (make .tokenText [quoted k, x] :: ts)

variable {D : TextJudgment S K → Prop}

theorem Between.mono {D' : TextJudgment S K → Prop} {rhs : List Sym} {a e : TextTree S K} {ts : List (TextTree S K)}
    (between : Between D rhs a e ts) (reads : ∀ us, D (say .reads us) → D' (say .reads us))
    (wordAt : ∀ us, D (say .wordAt us) → D' (say .wordAt us))
    (tokenAt : ∀ us, D (say .tokenAt us) → D' (say .tokenAt us)) : Between D' rhs a e ts := by
  induction between with
  | nil a => exact .nil a
  | rule first _ ih => exact .rule (reads _ first) ih
  | fixed first _ ih => exact .fixed (wordAt _ first) ih
  | token first _ ih => exact .token (tokenAt _ first) ih

theorem fill_premise (v : Unknown → TextTree S K) (p : Pattern S K) (i : Nat) (s : Sym) :
    fillIn v (premise p i s) = match s with
      | .rule c => say .reads [quoted c, fill v p, v (.here (i + 1)), v (.tree i)]
      | .fixed w => say .wordAt [quoted w, fill v p, v (.here (i + 1))]
      | .token k => say .tokenAt [quoted k, fill v p, v (.begins i), v (.text i), v (.here (i + 1))] := by
  cases s <;> simp only [premise, fillIn_say, List.map_cons, List.map_nil, fill_leaf, fill_un]

theorem Between.of_premises (v : Unknown → TextTree S K) : ∀ (rhs : List Sym) (p : Pattern S K) (i : Nat),
    (∀ j ∈ premises p i rhs, D (fillIn v j)) →
      Between D rhs (fill v p) (fill v (lastPlace p i rhs)) ((trees i rhs).map (fill v))
  | [], p, _, _ => .nil _
  | s :: rest, p, i, all => by
      have first := all _ (List.mem_cons_self ..)
      have others := of_premises v rest (un (.here (i + 1))) (i + 1) fun j mem => all j (List.mem_cons_of_mem _ mem)
      rw [fill_premise] at first
      rw [fill_un] at others
      cases s with
      | rule c =>
        rw [trees, List.map_cons, fill_un]
        exact .rule first others
      | fixed w => exact .fixed first others
      | token k =>
        have own : fill v (make .tokenText [quoted k, un (.text i)]) = make .tokenText [quoted k, v (.text i)] := by
          rw [fill_make, List.map_cons, List.map_cons, fill_leaf, fill_un, List.map_nil]
        rw [trees, List.map_cons, own]
        exact .token first others

/-- The unknown belongs to a symbol from `i` on. -/
def Unknown.From (i : Nat) : Unknown → Prop
  | .here n => i < n
  | .tree n | .begins n | .text n => i ≤ n
  | _ => False

/-- The trees for the unknowns can be chosen so that the premises ask exactly for this. The other unknowns can have any
trees. -/
theorem Between.premises {rhs : List Sym} {a e : TextTree S K} {ts : List (TextTree S K)}
    (between : Between D rhs a e ts) (i : Nat) (given : Unknown → TextTree S K) :
    ∃ v, (∀ u : Unknown, ¬ u.From i → v u = given u) ∧ ∀ p : Pattern S K, fill v p = a →
      (∀ j ∈ premises p i rhs, D (fillIn v j)) ∧ fill v (lastPlace p i rhs) = e ∧
        (trees i rhs).map (fill v) = ts := by
  induction between generalizing i given with
  | nil a => exact ⟨given, fun _ _ => rfl, fun p same => ⟨fun _ mem => (List.not_mem_nil mem).elim, same, rfl⟩⟩
  | @rule c rest a b e t ts first _ ih =>
    obtain ⟨v, same, all⟩ := ih (i + 1) (Function.update (Function.update given (.here (i + 1)) b) (.tree i) t)
    have behind : v (.here (i + 1)) = b := (same (.here (i + 1)) (Nat.lt_irrefl _)).trans (by simp)
    have tree : v (.tree i) = t := (same (.tree i) (Nat.not_succ_le_self i)).trans (by simp)
    refine ⟨v, fun u other => ?_, fun p here => ?_⟩
    · have later : ¬ u.From (i + 1) := fun from' => other (by cases u <;> simp only [Unknown.From] at * <;> omega)
      rw [same u later, Function.update_of_ne, Function.update_of_ne]
      · rintro rfl
        exact other (Nat.lt_succ_self i)
      · rintro rfl
        exact other (Nat.le_refl i)
    · obtain ⟨asks, last, others⟩ := all (un (.here (i + 1))) ((fill_un v _).trans behind)
      refine ⟨List.forall_mem_cons.mpr ⟨?_, asks⟩, last, ?_⟩
      · rw [fill_premise, here, behind, tree]
        exact first
      · rw [trees, List.map_cons, fill_un, tree, others]
  | @fixed w rest a b e ts first _ ih =>
    obtain ⟨v, same, all⟩ := ih (i + 1) (Function.update given (.here (i + 1)) b)
    have behind : v (.here (i + 1)) = b := (same (.here (i + 1)) (Nat.lt_irrefl _)).trans (by simp)
    refine ⟨v, fun u other => ?_, fun p here => ?_⟩
    · have later : ¬ u.From (i + 1) := fun from' => other (by cases u <;> simp only [Unknown.From] at * <;> omega)
      rw [same u later, Function.update_of_ne]
      rintro rfl
      exact other (Nat.lt_succ_self i)
    · obtain ⟨asks, last, others⟩ := all (un (.here (i + 1))) ((fill_un v _).trans behind)
      refine ⟨List.forall_mem_cons.mpr ⟨?_, asks⟩, last, others⟩
      rw [fill_premise, here, behind]
      exact first
  | @token k rest a s spelling b e ts first _ ih =>
    obtain ⟨v, same, all⟩ := ih (i + 1) (Function.update (Function.update (Function.update given (.here (i + 1)) b)
      (.begins i) s) (.text i) spelling)
    have behind : v (.here (i + 1)) = b := (same (.here (i + 1)) (Nat.lt_irrefl _)).trans (by simp)
    have begins : v (.begins i) = s := (same (.begins i) (Nat.not_succ_le_self i)).trans (by simp)
    have text : v (.text i) = spelling := (same (.text i) (Nat.not_succ_le_self i)).trans (by simp)
    refine ⟨v, fun u other => ?_, fun p here => ?_⟩
    · have later : ¬ u.From (i + 1) := fun from' => other (by cases u <;> simp only [Unknown.From] at * <;> omega)
      rw [same u later, Function.update_of_ne, Function.update_of_ne, Function.update_of_ne]
      · rintro rfl
        exact other (Nat.lt_succ_self i)
      · rintro rfl
        exact other (Nat.le_refl i)
      · rintro rfl
        exact other (Nat.le_refl i)
    · obtain ⟨asks, last, others⟩ := all (un (.here (i + 1))) ((fill_un v _).trans behind)
      refine ⟨List.forall_mem_cons.mpr ⟨?_, asks⟩, last, ?_⟩
      · rw [fill_premise, here, behind, begins, text]
        exact first
      · rw [trees, List.map_cons, others, fill_make, List.map_cons, List.map_cons, fill_leaf, fill_un, text,
          List.map_nil]
end Between

/-! ## The parse trees -/

/-- The word can stand in a text of the grammar. -/
def Stands (G : Grammar) : Tok → Prop
  | .fixed _ => True
  | .lexeme k s => G.lexeme k s

section Trees
variable {S K : Type} {G : Grammar}

/-- What the judgments say about texts of words with this end. -/
def TreesMean (G : Grammar) (z : Ending) : JudgmentName → List (TextTree S K) → Prop
  | .reads, [C', p, e, t] => ∀ C items, C' = quoted C → p = place z.place items → (∀ i ∈ items, Stands G i.1) →
      ∃ first rest tree, items = first ++ rest ∧ e = place z.place rest ∧ Derives G C (first.map (·.1)) tree ∧
        t = value tree
  | .wordAt, [w', p, e] => ∀ w items, w' = quoted w → p = place z.place items →
      ∃ b rest, items = (.fixed w, b) :: rest ∧ e = place z.place rest
  | .tokenAt, [k', p, b, x, e] => ∀ k items, k' = quoted k → p = place z.place items →
      ∃ s rest, items = (.lexeme k s, b) :: rest ∧ x = spelled s ∧ e = place z.place rest
  | _, _ => True

/-- A list of symbols between two places of a text is a part of a parse tree. -/
theorem Between.derives {z : Ending} {rhs : List Sym} {a e : TextTree S K} {ts : List (TextTree S K)}
    (between : Between (fun j => ∀ name ts, j = say name ts → TreesMean G z name ts) rhs a e ts)
    (items : List (Tok × TextTree S K)) (stand : ∀ i ∈ items, Stands G i.1) (here : a = place z.place items) :
    ∃ first rest kids, items = first ++ rest ∧ e = place z.place rest ∧
      DerivesItems G rhs (first.map (·.1)) kids ∧ ts = values kids := by
  induction between generalizing items with
  | nil a => exact ⟨[], items, [], rfl, here, .nil, rfl⟩
  | rule own _ ih =>
    obtain ⟨first, rest, tree, rfl, there, sound, rfl⟩ := own _ _ rfl _ items rfl here stand
    obtain ⟨second, last, kids, rfl, rfl, others, rfl⟩ :=
      ih rest (fun i mem => stand i (List.mem_append_right _ mem)) there
    refine ⟨first ++ second, last, tree :: kids, (List.append_assoc ..).symm, rfl, ?_, rfl⟩
    rw [List.map_append]
    exact .rule _ _ _ sound _ _ _ others
  | fixed own _ ih =>
    obtain ⟨b, rest, rfl, there⟩ := own _ _ rfl _ items rfl here
    obtain ⟨second, last, kids, rfl, rfl, others, rfl⟩ :=
      ih rest (fun i mem => stand i (List.mem_cons_of_mem _ mem)) there
    exact ⟨_ :: second, last, kids, rfl, rfl, .fixed _ _ _ _ others, rfl⟩
  | token own _ ih =>
    obtain ⟨s, rest, rfl, rfl, there⟩ := own _ _ rfl _ items rfl here
    obtain ⟨second, last, kids, rfl, rfl, others, rfl⟩ :=
      ih rest (fun i mem => stand i (List.mem_cons_of_mem _ mem)) there
    exact ⟨_ :: second, last, .leaf _ s :: kids, rfl, rfl,
      .token _ s (stand _ (List.mem_cons_self ..)) _ _ _ others, rfl⟩

/-- What is derived is meant. -/
theorem trees_mean (z : Ending) {j : TextJudgment S K} (derived : Derived (plainInference S K G.productions) j) :
    ∀ name ts, j = say name ts → TreesMean G z name ts := by
  induction derived with
  | infer i v _ _ ih =>
    intro name ts same
    cases i with
    | wordAt =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, TreesMean]
      intro w items word here
      rw [word] at here
      exact ⟨_, place_eq_word here.symm⟩
    | tokenAt =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, TreesMean]
      intro k items kind here
      rw [kind] at here
      exact place_eq_token here.symm
    | production p mem =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      have between := Between.of_premises (D := fun j => ∀ name ts, j = say name ts → TreesMean G z name ts) v p.rhs
        (un (.here 0)) 0 fun j inside => ih j (List.mem_append_left _ inside)
      simp only [List.map_cons, List.map_nil, fill_leaf, fill_made, TreesMean]
      intro C items category here stand
      obtain rfl := quoted_inj.mp category
      obtain ⟨first, rest, kids, rfl, last, sound, values⟩ := between.derives items stand here
      exact ⟨first, rest, .node p.label kids, rfl, last, .node p mem _ _ sound, by rw [values, value]⟩

/-- The premises of a production hold where a parse tree has its symbols. `Ok c rest` says what is known about the
words behind a text of the category `c`. -/
theorem Between.of_items {D : TextJudgment S K → Prop} {z : TextTree S K}
    (word : ∀ w b r, D (say .wordAt [quoted w, wordPlace b r (.fixed w), r]))
    (token : ∀ k s b r, D (say .tokenAt [quoted k, wordPlace b r (.lexeme k s), b, spelled s, r]))
    {Ok : String → List (Tok × TextTree S K) → Prop} {rhs : List Sym} {toks : List Tok} {kids : List Tree}
    (items : ItemsWith G (fun c toks t => ∀ first rest, first.map (·.1) = toks → Ok c rest →
      D (say .reads [quoted c, place z (first ++ rest), place z rest, value t])) rhs toks kids)
    (rest : List (Tok × TextTree S K))
    (ok : ∀ before c after first kids, rhs = before ++ .rule c :: after →
      DerivesItems G after (first.map (·.1)) kids → Ok c (first ++ rest)) :
    ∀ first, first.map (·.1) = toks → Between D rhs (place z (first ++ rest)) (place z rest) (values kids) := by
  induction items with
  | nil =>
    intro first same
    obtain rfl := List.map_eq_nil_iff.mp same
    exact .nil _
  | fixed text after toks kids _ ih =>
    intro first same
    obtain ⟨⟨_, b⟩, others, rfl, rfl, those⟩ := List.map_eq_cons_iff.mp same
    exact .fixed (word text b _) (ih (fun before c after' first kids here =>
      ok (.fixed text :: before) c after' first kids (congrArg (_ :: ·) here)) others those)
  | token cls s _ after toks kids _ ih =>
    intro first same
    obtain ⟨⟨_, b⟩, others, rfl, rfl, those⟩ := List.map_eq_cons_iff.mp same
    exact .token (token cls s b _) (ih (fun before c after' first kids here =>
      ok (.token cls :: before) c after' first kids (congrArg (_ :: ·) here)) others those)
  | rule n sub t _ own after toks kids later ih =>
    intro first same
    obtain ⟨one, two, rfl, here, there⟩ := List.map_eq_append_iff.mp same
    rw [List.append_assoc]
    refine .rule (own one (two ++ rest) here (ok [] n after two kids rfl (there ▸ later.derives))) ?_
    exact ih (fun before c after' first kids here =>
      ok (.rule n :: before) c after' first kids (congrArg (_ :: ·) here)) two there

theorem derived_wordAt {I : Type} {inference : I → TextInference S K} (i : I) (own : inference i = wordAtInference)
    (w : String) (b r : TextTree S K) :
    Derived inference (say .wordAt [quoted w, wordPlace b r (.fixed w), r]) := by
  have made := Derived.infer (inference := inference) i
    (fun | .w => quoted w | .b => b | .r => r | _ => theEnd) (by simp [own, wordAtInference])
    (by simp [own, wordAtInference])
  rw [own] at made
  simpa only [wordAtInference, wordPlace, fillIn_say, List.map_cons, List.map_nil, fill_un, fill_make] using made

theorem derived_tokenAt {I : Type} {inference : I → TextInference S K} (i : I) (own : inference i = tokenAtInference)
    (k : String) (b characters r : TextTree S K) :
    Derived inference (say .tokenAt [quoted k, make .token [quoted k, b, characters, r], b, characters, r]) := by
  have made := Derived.infer (inference := inference) i
    (fun | .k => quoted k | .b => b | .x => characters | .r => r | _ => theEnd) (by simp [own, tokenAtInference])
    (by simp [own, tokenAtInference])
  rw [own] at made
  simpa only [tokenAtInference, fillIn_say, List.map_cons, List.map_nil, fill_un, fill_make] using made

/-- **What is derived about a category**: exactly the parse trees of the texts from the place on. If a text has two
trees, then both are derived. -/
theorem reads_iff (z : Ending) (items : List (Tok × TextTree S K)) (stand : ∀ i ∈ items, Stands G i.1) (C : String)
    (E T : TextTree S K) :
    Derivable (plainInferences S K G.productions) (say .reads [quoted C, place z.place items, E, T]) ↔
      ∃ first rest t, items = first ++ rest ∧ E = place z.place rest ∧ Derives G C (first.map (·.1)) t ∧
        T = value t := by
  refine (derivable_iff _ _).trans ⟨fun derived => trees_mean z derived _ _ rfl C items rfl rfl stand, ?_⟩
  rintro ⟨first, rest, t, rfl, rfl, sound, rfl⟩
  refine Derives.induction_with (G := G) (fun c toks t => ∀ first rest : List (Tok × TextTree S K),
    first.map (·.1) = toks → True → Derived (plainInference S K G.productions)
      (say .reads [quoted c, place z.place (first ++ rest), place z.place rest, value t]))
    ?_ sound first rest rfl trivial
  intro p mem toks kids _ items first rest here _
  have between := Between.of_items (derived_wordAt .wordAt rfl)
    (fun k s b r => derived_tokenAt .tokenAt rfl k b (spelled s) r) (Ok := fun _ _ => True) items rest
    (fun _ _ _ _ _ _ _ => trivial) first here
  obtain ⟨v, given, all⟩ := between.premises 0 fun _ => place z.place (first ++ rest)
  obtain ⟨asks, last, trees⟩ := all (un (.here 0)) ((fill_un v _).trans (given (.here 0) (Nat.lt_irrefl 0)))
  have made := Derived.infer (inference := plainInference S K G.productions) (.production p mem) v
    (fun j inside => asks j (by simpa [plainInference, productionInference] using inside))
    (by simp [plainInference, productionInference])
  simpa only [plainInference, productionInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, fill_made, last,
    trees, fill_un, given (.here 0) (Nat.lt_irrefl 0), value] using made
end Trees

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
