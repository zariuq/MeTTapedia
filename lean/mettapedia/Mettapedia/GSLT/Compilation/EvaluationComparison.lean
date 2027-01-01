module

public import Mettapedia.GSLT.Control.PairedComparison
public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public import Mettapedia.OSLF.MeTTaIL.FixedInputAgreement

/-!
# The comparison an authored theory derives

A module states a theory that computes, with a strategy that says where its rewrites fire, and a theory that extends it
by equations and by rewrites that ask a table, as the unfolding of a name asks the definitions. `Theory.language` derives
from them a language to compare two terms in (`Control.Comparison.Language`):

* the evaluation visits the fields that the strategy's local words name, and fires the rewrites at the root;
* an equation `C(...) = x` reads a term as a `C` when the other end is one;
* a rewrite that asks a table waits until the two ends differ. When one waits at each of two different heads, a strategy
  for the theory that extends says which fires first (`First`).

Fields of a sort that no rewrite or equation reaches cannot compute. They belong to their constructor and are compared as
they stand.

**What the fixed-input comparison accepts is a conversion in that reading** (`Theory.accepted`), for every theory, strategy
and table. `Theory.Within n` is the congruence of the reference steps of the rewrites, the instances of the equations and
the rewrites by their tables, with at most `n` of them used. A comparison that answers yes after `n` questions is such a
derivation, with at most `2 * n` of them.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationComparison

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EvaluationLocalWords (Program)
open Control.LocalStrategy (Item Word)
open Control.Comparison

/-! ## Constructors and their parts -/

/-- How a field of a constructor takes part in a comparison. -/
inductive Field where
  /-- It cannot compute. -/
  | fixed
  /-- A term that can compute. -/
  | term
  /-- A term that can compute, under a binder. -/
  | body
  deriving DecidableEq, Repr

/-- A field of a value or of a frame. -/
inductive Slot where
  /-- What cannot compute, as it stands. -/
  | fixed (t : Pattern)
  /-- The place of a part, under the binder it is written with. -/
  | part (binder : Option (Option String))
  deriving DecidableEq

/-- The constructor of a value or of a frame. A frame has a hole among its parts, and an evaluation goes on there with
the rest of the constructor's local word. -/
structure Key where
  /-- The constructor. -/
  label : String
  /-- Its fields. -/
  slots : List Slot
  /-- The hole of a frame. -/
  hole : Option (ℕ × Word)
  deriving DecidableEq

/-- The arguments of a constructor, as its fields and its parts. -/
def split : List Field → List Pattern → List Slot × List Pattern
  | _, [] => ([], [])
  | .term :: fs, t :: ts => (.part none :: (split fs ts).1, t :: (split fs ts).2)
  | .body :: fs, .lambda x b :: ts => (.part (some x) :: (split fs ts).1, b :: (split fs ts).2)
  | fs, t :: ts => (.fixed t :: (split fs.tail ts).1, (split fs.tail ts).2)

/-- Fields with their parts, as the arguments of a constructor. -/
def join : List Slot → List Pattern → List Pattern
  | .fixed t :: ss, ps => t :: join ss ps
  | .part none :: ss, p :: ps => p :: join ss ps
  | .part (some x) :: ss, p :: ps => .lambda x p :: join ss ps
  | _, _ => []

theorem join_split (fs : List Field) (ts : List Pattern) : join (split fs ts).1 (split fs ts).2 = ts := by
  fun_induction split fs ts with
  | case1 => rfl
  | case2 fs t ts ih => simp only [join, ih]
  | case3 fs x b ts ih => simp only [join, ih]
  | case4 fs t ts _ _ ih => simp only [join, ih]

/-- The term of a constructor with its parts. -/
def Key.form (k : Key) (ps : List Pattern) : Pattern := .apply k.label (join k.slots ps)

/-- A frame around a term. -/
def fill (f : Frame Pattern Key) (t : Pattern) : Pattern :=
  f.1.form (match f.1.hole with | some (i, _) => f.2.insertIdx i t | none => f.2)

/-- A term under its frames, the innermost first. -/
def plug : Pattern → List (Frame Pattern Key) → Pattern
  | t, [] => t
  | t, f :: fs => plug (fill f t) fs

/-- What a term does next at a point of its local word. -/
inductive Next where
  /-- The evaluation goes on with a term, under new frames. -/
  | go (t : Pattern) (fs : List (Frame Pattern Key))
  /-- The word is finished. -/
  | finished
  /-- Neither: a field is missing, or the word asks for more than a plain visit. -/
  | stuck

/-! ## Which of two waiting rewrites fires first -/

/-- **The author's choice between two waiting rewrites**, by the order of the atoms they ask for: the one declared later
fires first, or the one declared earlier. -/
inductive First where
  /-- The one declared later. -/
  | later
  /-- The one declared earlier. -/
  | earlier
  deriving DecidableEq, Repr

/-- Of two places in the order of declaration, whether the first gives way to the second. -/
def First.yields : First → ℕ → ℕ → Bool
  | .later, m, n => decide (m < n)
  | .earlier, m, n => decide (n < m)

/-- The word a strategy gives a rewrite that waits: `rule: later;` or `rule: earlier;`. -/
def First.word (rows : Control.LocalStrategy.NamedRows) (rule : String) : Except String First :=
  match rows.lookup rule with
  | some [.field "later" none] => .ok .later
  | some [.field "earlier" none] => .ok .earlier
  | _ => .error s!"when {rule} waits at two heads, which fires first? A strategy of its theory says {rule}: later or {rule}: earlier"

/-- **The choice, read from the strategy for a theory**: one word for all its rewrites that wait. -/
def First.read (blocks : List Control.AuthoredEvaluation.Named.StrategyBlock) (theory : String) :
    List String → Except String First
  | [] => .ok .later
  | rule :: rules => do
      let rows := match blocks.filterMap (fun b => match b.directives with
          | .words .normalForm rows => if b.target = theory then some rows else none
          | _ => none) with
        | [rows] => rows
        | _ => []
      let first ← First.word rows rule
      for other in rules do
        unless (← First.word rows other) = first do
          throw s!"{theory}: the rewrites that wait must all fire later first, or all earlier first"
      return first

/-! ## The theory -/

/-- **A theory to compare in**: a theory that computes, one of its strategies, a theory that extends it by equations and
by rewrites that ask tables, and the tables. -/
structure Theory where
  /-- The theory that computes, with its strategies. -/
  program : Program
  /-- The strategy. -/
  mode : String
  /-- The theory that extends it. -/
  extension : LanguageDef.Source
  /-- The atoms of a relation, each with its place in the order of declaration. -/
  atoms : String → List (ℕ × List Pattern)
  /-- Which of two waiting rewrites fires first. -/
  first : First

/-- The sort a field's type ends in. -/
def endSort : TypeExpr → Option String
  | .base s => some s
  | .arrow _ t => endSort t
  | _ => none

/-- The sorts a theory computes in: those of the sides of its rewrites and equations, and every sort that has a
constructor with a field of such a sort. -/
def reached (l : LanguageDef.Source) : List String :=
  let sort : Pattern → List String
    | .apply c _ => (l.terms.filter (·.label == c)).map (·.category)
    | _ => []
  let first := l.rewrites.flatMap (fun r => sort r.left) ++ l.equations.flatMap fun e => sort e.left ++ sort e.right
  let more (known : List String) := (known ++ (l.terms.filter fun g =>
    g.params.any fun q => (endSort q.typeExpr).any known.contains).map (·.category)).eraseDups
  more^[l.terms.length] first

/-- The fields of a constructor, with their names. -/
def namedFields (l : LanguageDef.Source) (c : String) : List (String × Field) :=
  match l.terms.filter (·.label == c) with
  | g :: _ => g.params.map fun q => (q.bodyName,
      if (endSort q.typeExpr).any (reached l).contains then
        match q with
        | .simple .. => .term
        | .abstractionNamed .. => .body
        | .multiAbstractionNamed .. => .fixed
      else .fixed)
  | [] => []

/-- The conditions of an equation say only that its binders are not free in its variables. -/
def independent (e : Equation) : Bool :=
  e.premises.all fun
    | .freshness ⟨x, .fvar _⟩ => (LanguageDef.Source.patternBinderNames e.left).contains x
    | _ => false

/-- A side of an equation, its variables put for terms of the place where the equation is used. -/
def instantiate (b : Bindings) (p : Pattern) : Pattern :=
  applyBindingsScoped (.apply "" (b.map fun entry => .fvar entry.1)) b 0 p.eraseBinderMetadata

/-- A rewrite that asks a table: `c(x, ...) ~> y` when `relation(x, ..., y)`. -/
def table? (r : RewriteRule) : Option (String × String) :=
  match r.left, r.premises with
  | .apply c keys, [.relationQuery relation terms] =>
      if terms = keys ++ [r.right] ∧ terms.all (fun p => match p with | .fvar _ => true | _ => false) = true ∧
          terms.Nodup then
        some (c, relation)
      else none
  | _, _ => none

/-- The first extending rewrite that the table interpretation cannot read. -/
def unsupportedExtension (base extension : LanguageDef.Source) :=
  let names := base.rewrites.map (·.name)
  extension.rewrites.find? fun r => !names.contains r.name && (table? r).isNone

theorem unsupportedExtension_eq_none (base extension : LanguageDef.Source) :
    unsupportedExtension base extension = none ↔
      ∀ r ∈ extension.rewrites, r.name ∉ base.rewrites.map (·.name) → (table? r).isSome := by
  simp [unsupportedExtension,List.find?_eq_none,Option.isNone_iff_eq_none,Option.isSome_iff_ne_none]

/-- Attach the comparison declarations to an already selected computation.
The declaration order for definitions is read in the extending theory. -/
def Theory.attach (program : Program) (mode theory : String) (language : LanguageDef.Source)
    (blocks : List Control.AuthoredEvaluation.Named.StrategyBlock)
    (atoms : String → List (ℕ × List Pattern)) : Except String Theory := do
  if let some r := unsupportedExtension program.presentation language then
    throw s!"{theory}: {r.name} needs a table lookup with distinct key variables and a separate result variable"
  let comparisons := Control.StrategyRoles.forRole language .comparison blocks
  let first ← First.read comparisons theory ((language.rewrites.filter (table? · |>.isSome)).map (·.name))
  return ⟨program, mode, language, atoms, first⟩

/-- The theory of a module: `base` is the theory that computes by the strategy `mode`, and `extension` extends it, with a
strategy that says which of two waiting rewrites fires first. -/
def Theory.read (library : ModuleProgram.Library) (document : LanguageDef.ModuleSource.Document) (base extension mode : String)
    (atoms : String → List (ℕ × List Pattern)) : Except String Theory := do
  let program ← EvaluationLocalWords.compileLocal library document mode (some base)
  let (theory, language) ← EvaluationLocalWords.readLocal library document (some extension)
  Theory.attach program mode theory language document.strategies atoms

namespace Theory

variable (S : Theory)

/-- **Convertible in an authored theory, with at most `n` rule instances**: the congruence of the reference steps of the
theory that computes at supplied inputs, the instances of the equations, and the rewrites by their tables.
`roots_scoped_iff` gives the domain where the root scanner implements schematic calls. -/
inductive Within : ℕ → Pattern → Pattern → Prop
  /-- A term and itself. -/
  | refl (t : Pattern) : Within 0 t t
  /-- In either direction. -/
  | symm {n : ℕ} {t u : Pattern} : Within n t u → Within n u t
  /-- One after another. -/
  | trans {m n : ℕ} {t u v : Pattern} : Within m t u → Within n u v → Within (m + n) t v
  /-- More may be allowed. -/
  | more {m n : ℕ} {t u : Pattern} : m ≤ n → Within m t u → Within n t u
  /-- A rewrite fires. -/
  | rewrite {t u : Pattern} {w : Witness} : Fixed.StepValid Engine.RelationEnv.empty S.program.presentation t w u →
      Within 1 t u
  /-- An equation. -/
  | equation {e : Equation} (b : Bindings) : e ∈ S.extension.equations → independent e = true →
      Within 1 (instantiate b e.right) (instantiate b e.left)
  /-- A rewrite asks a table. -/
  | table {r : RewriteRule} {c relation : String} {i : ℕ} {key : List Pattern} {u : Pattern} :
      r ∈ S.extension.rewrites → table? r = some (c, relation) → (i, key ++ [u]) ∈ S.atoms relation →
      Within 1 (.apply c key) u
  /-- In an argument of a constructor. -/
  | argument {n : ℕ} {c : String} (before : List Pattern) {t u : Pattern} (after : List Pattern) : Within n t u →
      Within n (.apply c (before ++ t :: after)) (.apply c (before ++ u :: after))
  /-- Under a binder. -/
  | body {n : ℕ} (x : Option String) {t u : Pattern} : Within n t u → Within n (.lambda x t) (.lambda x u)

/-- **Convertible in an authored theory.** -/
def Conv (t u : Pattern) : Prop := ∃ n, S.Within n t u

/-! ## The derived comparison -/

/-- The fields of a constructor. -/
def fields (c : String) : List Field := (namedFields S.extension c).map Prod.snd

/-- The names of the fields that can compute. -/
def partNames (c : String) : List String :=
  ((namedFields S.extension c).filter fun field => field.2 ≠ .fixed).map Prod.fst

/-- The part of a term at a field, with the frame around it. -/
def focus (t : Pattern) (f : String) (rest : Word) : Option (Pattern × Frame Pattern Key) :=
  match t with
  | .apply c args =>
      let i := (S.partNames c).idxOf f
      let parts := (split (S.fields c) args).2
      parts[i]?.map fun u => (u, ⟨c, (split (S.fields c) args).1, some (i, rest)⟩, parts.eraseIdx i)
  | _ => none

/-- What a term does next at a point of its local word: it evaluates a part, or a rewrite fires at its root. A visit with
a guard or a subsidiary strategy is not followed: the term is stuck there. -/
def offer (t : Pattern) : Word → Next
  | [] => .finished
  | .field f none :: rest =>
      match S.focus t f rest with
      | some found => .go found.1 [found.2]
      | none => .stuck
  | .root :: rest =>
      match S.program.interface.roots t with
      | found :: _ => .go found.2 []
      | [] => offer t rest
  | _ => .stuck

/-- A value goes back to the frame that waits for it. -/
def back (t : Pattern) : List (Frame Pattern Key) → (Pattern × List (Frame Pattern Key)) ⊕ End Pattern Key
  | [] =>
      match t with
      | .apply c args => .inr (.value ⟨c, (split (S.fields c) args).1, none⟩ (split (S.fields c) args).2)
      | t => .inr (.stuck t [])
  | f :: fs =>
      match S.offer (fill f t) (f.1.hole.elim [] Prod.snd) with
      | .go u gs => .inl (u, gs ++ fs)
      | .finished =>
          if S.program.interface.accepts S.mode (fill f t) then back (fill f t) fs else .inr (.stuck t (f :: fs))
      | .stuck => .inr (.stuck t (f :: fs))

/-- **One move of the evaluation**, by the strategy. -/
def move (t : Pattern) (fs : List (Frame Pattern Key)) : (Pattern × List (Frame Pattern Key)) ⊕ End Pattern Key :=
  match S.offer t (S.program.interface.word S.mode t) with
  | .go u gs => .inl (u, gs ++ fs)
  | .finished => if S.program.interface.accepts S.mode t then S.back t fs else .inr (.stuck t fs)
  | .stuck => .inr (.stuck t fs)

/-- The variables of an equation that stand for what cannot compute. -/
def fixedBindings : List Pattern → List Slot → Bindings
  | .fvar x :: ps, .fixed a :: ss => (x, a) :: fixedBindings ps ss
  | _ :: ps, _ :: ss => fixedBindings ps ss
  | _, _ => []

/-- A term read as a value by an equation `C(...) = x`: the parts of the other side, when its constructor and what cannot
compute are those of the value. -/
def viewBy (k : Key) (t : Pattern) (e : Equation) : Option (List Pattern) :=
  match e.left, e.right with
  | .apply c args, .fvar x =>
      if c = k.label ∧ independent e = true then
        match instantiate ((x, t) :: fixedBindings args k.slots) (.apply c args) with
        | .apply _ us => if (split (S.fields c) us).1 = k.slots then some (split (S.fields c) us).2 else none
        | _ => none
      else none
  | _, _ => none

/-- **A term read as a value by the equations.** -/
def view (k : Key) (t : Pattern) : Option (List Pattern) := S.extension.equations.findSome? (S.viewBy k t)

/-- The value a table gives for a key, with its place in the order of declaration. -/
def entry? (key : List Pattern) (atom : ℕ × List Pattern) : Option (ℕ × Pattern) :=
  if atom.2.dropLast = key then atom.2.getLast?.map fun u => (atom.1, u) else none

/-- **The contraction that waits at a head**: a rewrite that asks a table. -/
def waiting : Pattern → Option (ℕ × Pattern)
  | .apply c key => (S.extension.rewrites.filterMap table?).findSome? fun rule =>
      if rule.1 = c then (S.atoms rule.2).findSome? (entry? key) else none
  | _ => none

/-- **The language an authored theory is compared in.** -/
def language : Language Pattern Key where
  move := S.move
  plug := plug
  view := S.view
  waiting := S.waiting
  yields := S.first.yields

/-! ## What it does is a conversion -/

variable {S}

theorem Within.arguments {n : ℕ} {c : String} {before ts us : List Pattern} (same : Language.Related S.Within n ts us) :
    S.Within n (.apply c (before ++ ts)) (.apply c (before ++ us)) := by
  induction same generalizing before with
  | nil n => exact .more (Nat.zero_le n) (.refl _)
  | @cons m n t u ts us first _ ih =>
      refine (Within.argument before ts first).trans ?_
      simpa using ih (before := before ++ [u])

theorem join_related {n : ℕ} {ss : List Slot} {ps qs : List Pattern} (same : Language.Related S.Within n ps qs) :
    Language.Related S.Within n (join ss ps) (join ss qs) := by
  induction ss generalizing n ps qs with
  | nil => cases same <;> exact .nil _
  | cons s ss ih =>
      cases s with
      | fixed t => exact Nat.zero_add n ▸ .cons (.refl t) (ih same)
      | part x =>
          cases same with
          | nil => cases x <;> exact .nil _
          | cons first rest =>
              cases x with
              | none => exact .cons first (ih rest)
              | some x => exact .cons (.body x first) (ih rest)

theorem Within.form {n : ℕ} (k : Key) {ps qs : List Pattern} (same : Language.Related S.Within n ps qs) :
    S.Within n (k.form ps) (k.form qs) :=
  Within.arguments (before := []) (join_related same)

theorem related_same (ps : List Pattern) : Language.Related S.Within 0 ps ps := by
  induction ps with
  | nil => exact .nil 0
  | cons p ps ih => exact .cons (m := 0) (n := 0) (.refl p) ih

theorem insertIdx_related {m n : ℕ} {i : ℕ} {t u : Pattern} {ps qs : List Pattern} (head : S.Within m t u)
    (same : Language.Related S.Within n ps qs) :
    Language.Related S.Within (m + n) (ps.insertIdx i t) (qs.insertIdx i u) := by
  induction same generalizing i with
  | nil n =>
      cases i with
      | zero => exact .cons head (.nil n)
      | succ i => exact .nil _
  | @cons k n _ _ _ _ first rest ih =>
      cases i with
      | zero => exact .cons head (.cons first rest)
      | succ i =>
          have := Language.Related.cons first (ih (i := i))
          rwa [show k + (m + n) = m + (k + n) by omega] at this

theorem Within.fill {m n : ℕ} (k : Key) {ps qs : List Pattern} {t u : Pattern} (head : S.Within m t u)
    (same : Language.Related S.Within n ps qs) : S.Within (m + n) (fill (k, ps) t) (fill (k, qs) u) := by
  unfold EvaluationComparison.fill
  cases k.hole with
  | none => exact .more (Nat.le_add_left n m) (.form k same)
  | some hole => exact .form k (insertIdx_related head same)

theorem Within.plug {n : ℕ} {t u : Pattern} (head : S.Within n t u) (fs : List (Frame Pattern Key)) :
    S.Within n (plug t fs) (plug u fs) := by
  induction fs generalizing t u with
  | nil => exact head
  | cons f fs ih => exact ih (.fill (n := 0) f.1 head (related_same f.2))

theorem plug_append (t : Pattern) (fs gs : List (Frame Pattern Key)) : plug t (fs ++ gs) = plug (plug t fs) gs := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih => exact ih _

/-- A part under the frame around it is the term. -/
theorem fill_focus {t u : Pattern} {f : String} {rest : Word} {frame : Frame Pattern Key}
    (found : S.focus t f rest = some (u, frame)) : fill frame u = t := by
  cases t with
  | apply c args =>
      simp only [focus, Option.map_eq_some_iff, Prod.mk.injEq] at found
      obtain ⟨_, at_, rfl, rfl⟩ := found
      obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
      simp only [fill, Key.form, List.insertIdx_eraseIdx_getElem, join_split]
  | _ => cases found

/-- A root observation in the comparison scanner agrees with the public
judgment when requests are supplied and all returned occurrences can stay
at their sites. The conditions concern this witness, including nested calls. -/
theorem roots_scoped_iff (t u : Pattern) (w : Witness)
    (aligned : Fixed.Aligned S.program.presentation w) (clean : t.hasCanonicalBinderMetadata) :
    (w, u) ∈ S.program.interface.roots t ↔ StepValid Engine.RelationEnv.empty S.program.presentation t w u :=
  (EvaluationLocalWords.root_occurrences S.program .empty t u w).trans (Fixed.valid_iff .empty aligned clean)

theorem roots_sound {t : Pattern} {found : Witness × Pattern} (fires : found ∈ S.program.interface.roots t) :
    S.Within 1 t found.2 :=
  .rewrite ((EvaluationLocalWords.root_occurrences S.program Engine.RelationEnv.empty t found.2 found.1).mp fires)

theorem offer_sound {t u : Pattern} {word : Word} {gs : List (Frame Pattern Key)}
    (offered : S.offer t word = .go u gs) : S.Within 1 t (plug u gs) := by
  induction word with
  | nil => cases offered
  | cons item word ih =>
      cases item with
      | root =>
          simp only [offer] at offered
          cases roots : S.program.interface.roots t with
          | nil => rw [roots] at offered; exact ih offered
          | cons found more =>
              rw [roots] at offered
              cases offered
              exact roots_sound (by rw [roots]; exact List.mem_cons_self)
      | guarded _ _ _ => cases offered
      | field f mode =>
          cases mode with
          | some _ => cases offered
          | none =>
              simp only [offer] at offered
              cases found : S.focus t f word with
              | none => rw [found] at offered; cases offered
              | some pair =>
                  rw [found] at offered
                  cases offered
                  rw [← fill_focus found]
                  exact .more (Nat.zero_le 1) (.refl _)

/-- What a move leaves is convertible to what it found. -/
theorem back_sound {t : Pattern} {fs : List (Frame Pattern Key)} :
    (∀ {u gs}, S.back t fs = .inl (u, gs) → S.Within 1 (plug t fs) (plug u gs)) ∧
      ∀ {v}, S.back t fs = .inr v → S.Within 1 (plug t fs) (S.language.endTerm Key.form v) := by
  induction fs generalizing t with
  | nil =>
      constructor
      · intro u gs moved
        cases t <;> cases moved
      · intro v moved
        cases t with
        | apply c args =>
            cases moved
            simp only [Language.endTerm, Key.form, join_split]
            exact .more (Nat.zero_le 1) (.refl _)
        | _ => cases moved; exact .more (Nat.zero_le 1) (.refl _)
  | cons f fs ih =>
      have stays {v : End Pattern Key} (same : End.stuck t (f :: fs) = v) :
          S.Within 1 (plug t (f :: fs)) (S.language.endTerm Key.form v) := by
        subst same
        exact .more (Nat.zero_le 1) (.refl _)
      simp only [back]
      cases offered : S.offer (fill f t) (f.1.hole.elim [] Prod.snd) with
      | go u gs =>
          constructor
          · intro u gs moved
            cases moved
            rw [plug_append]
            exact (offer_sound offered).plug fs
          · intro v moved
            cases moved
      | stuck =>
          constructor
          · intro u gs moved
            cases moved
          · exact fun moved => stays (Sum.inr.inj moved)
      | finished =>
          cases S.program.interface.accepts S.mode (fill f t) with
          | true => exact ih
          | false =>
              constructor
              · intro u gs moved
                cases moved
              · exact fun moved => stays (Sum.inr.inj moved)

theorem move_sound {t : Pattern} {fs : List (Frame Pattern Key)} :
    (∀ {u gs}, S.move t fs = .inl (u, gs) → S.Within 1 (plug t fs) (plug u gs)) ∧
      ∀ {v}, S.move t fs = .inr v → S.Within 1 (plug t fs) (S.language.endTerm Key.form v) := by
  have stays {v : End Pattern Key} (same : End.stuck t fs = v) :
      S.Within 1 (plug t fs) (S.language.endTerm Key.form v) := by
    subst same
    exact .more (Nat.zero_le 1) (.refl _)
  unfold move
  cases offered : S.offer t (S.program.interface.word S.mode t) with
  | go u gs =>
      constructor
      · intro u gs moved
        cases moved
        rw [plug_append]
        exact (offer_sound offered).plug fs
      · intro v moved
        cases moved
  | stuck =>
      constructor
      · intro u gs moved
        cases moved
      · exact fun moved => stays (Sum.inr.inj moved)
  | finished =>
      cases S.program.interface.accepts S.mode t with
      | true => exact back_sound
      | false =>
          constructor
          · intro u gs moved
            cases moved
          · exact fun moved => stays (Sum.inr.inj moved)

/-- A term read as a value by an equation is convertible to the value. -/
theorem view_sound {k : Key} {t : Pattern} {ps : List Pattern} (viewed : S.view k t = some ps) :
    S.Within 1 t (k.form ps) := by
  obtain ⟨e, member, viewed⟩ := List.exists_of_findSome?_eq_some viewed
  unfold viewBy at viewed
  split at viewed
  · next c args x left right =>
      split at viewed
      · next same =>
          split at viewed
          · next d us written =>
              split at viewed
              · next slots =>
                  cases viewed
                  have term : instantiate ((x, t) :: fixedBindings args k.slots) e.right = t := by
                    simp [right, instantiate, Pattern.eraseBinderMetadata, applyBindings]
                  have value : instantiate ((x, t) :: fixedBindings args k.slots) e.left =
                      k.form (split (S.fields c) us).2 := by
                    have label : d = c := by
                      simp only [instantiate, Pattern.eraseBinderMetadata, applyBindingsScoped_apply,
                        Pattern.apply.injEq] at written
                      exact written.1.symm
                    rw [left, written, label, Key.form, ← same.1, ← slots, join_split]
                  have := Within.equation (S := S) ((x, t) :: fixedBindings args k.slots) member same.2
                  rwa [term, value] at this
              · cases viewed
          · cases viewed
      · cases viewed
  · cases viewed

/-- A contraction that waits is a rewrite by its table. -/
theorem waiting_sound {t u : Pattern} {i : ℕ} (waits : S.waiting t = some (i, u)) : S.Within 1 t u := by
  cases t with
  | apply c key =>
      obtain ⟨⟨d, relation⟩, member, waits⟩ := List.exists_of_findSome?_eq_some waits
      obtain ⟨r, inside, read⟩ := List.mem_filterMap.mp member
      split at waits
      · next same =>
          obtain ⟨⟨j, terms⟩, atom, waits⟩ := List.exists_of_findSome?_eq_some waits
          simp only [entry?] at waits
          split at waits
          · next keyed =>
              obtain ⟨_, last, eq⟩ := Option.map_eq_some_iff.mp waits
              cases eq
              obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
              obtain rfl : front = key := by simpa using keyed
              cases same
              exact .table inside read atom
          · cases waits
      · cases waits
  | _ => cases waits

theorem plug_related {n : ℕ} {fs gs : List (Frame Pattern Key)} (same : Language.FramesRelated S.Within n fs gs) :
    ∀ {m : ℕ} {t u : Pattern}, S.Within m t u → S.Within (m + n) (plug t fs) (plug u gs) := by
  induction same with
  | nil n => exact fun head => .more (Nat.le_add_right _ n) head
  | @cons k n key _ _ _ _ parts _ ih =>
      intro m t u head
      have := ih (Within.fill key head parts)
      rwa [show m + k + n = m + (k + n) by omega] at this

/-- **The conversion of an authored theory contains what its language does.** -/
theorem respected : S.language.Respected (fun _ => True) S.Within Key.form where
  plug_nil _ := rfl
  kept_move _ _ := trivial
  kept_ended _ _ := trivial
  kept_parts _ _ _ := trivial
  kept_frames _ _ _ _ _ := trivial
  kept_view _ _ _ _ := trivial
  kept_waiting _ _ := trivial
  refl := .refl
  symm := .symm
  trans := .trans
  mono := .more
  move _ moved := move_sound.1 moved
  ended _ moved := move_sound.2 moved
  parts := .form _
  frames {n _ _ _} same := Nat.zero_add n ▸ plug_related same (.refl _)
  view _ viewed := view_sound viewed
  waiting _ waits := (waiting_sound waits).plug _

/-- **A comparison that answers yes after `n` questions is a derivation of at most `2 * n` rule instances.** -/
theorem accepted_within {n : ℕ} {a b : Pattern} (yes : S.language.comparison.Gives n (.goto (.terms a b)) true) :
    S.Within (2 * n) a b :=
  respected.accepts (q := .terms a b) ⟨trivial, trivial⟩ yes

/-- **Every acceptance yields a conversion in the supplied-input reading.** -/
theorem accepted {a b : Pattern} (yes : S.language.Decides a b true) : S.Conv a b := by
  obtain ⟨_, gives⟩ := yes
  exact ⟨_, accepted_within gives⟩

end Theory

#print axioms Theory.accepted_within
#print axioms Theory.accepted

end Mettapedia.GSLT.Compilation.EvaluationComparison
