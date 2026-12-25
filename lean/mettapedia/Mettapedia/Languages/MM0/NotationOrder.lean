module

public import Mettapedia.GSLT.LanguageDef.Coercions
public import Mettapedia.GSLT.LanguageDef.PriorityOrder.Numbers
public import Mettapedia.Languages.MM0.SpecGrammarStage2
import all Init.Data.Repr

/-!
# MM0's precedences as an order, and its coercions as a graph

An MM0 file gives the constants of its notations a precedence, and all operators of one precedence
group from the same side. Its grammar for expressions has a nonterminal for each precedence.

* A tree of this grammar groups a row of operands and operators (`Groups`), and the grouping is derived
  in a grammar with levels (`derives_levels`).
* The reader of `PriorityOrder` gives this grouping back from the row (`read_row`). It uses the
  `table` of the file: the precedences, with every application above them. By `Table.read_lines`
  finitely many lines say the same.
* The reader accepts more texts than MM0. An application has the precedence 1024, but its arguments are
  read at `max`, the highest precedence. So MM0 refuses `f x ^ y` if `^` has the precedence 2000, and
  the reader takes it as `(f x) ^ y`.
* The coercions of a file give at most one chain from one sort to another (`chains_unique`), so an
  expression without its coercions determines the term that is meant (`reading_unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.NotationOrder

open Mettapedia.GSLT.LanguageDef.PriorityOrder
open Mettapedia.GSLT.Readers
open Mettapedia.GSLT.Readers.SLR (Sym Prod)
open Mettapedia.GSLT.Readers.TreeCheck (Tree Grammar DerivesItems)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.SpecGrammarStage2

/-! ## Precedences -/

/-- A precedence as a number, with one above all others. -/
def rank : Prec → WithTop ℕ
  | .num n => n
  | .max => ⊤

theorem rank_injective : Function.Injective rank := by
  rintro (m | _) (n | _) h <;> simp_all [rank]

instance : LinearOrder Prec := LinearOrder.lift' rank rank_injective

theorem le_iff {p q : Prec} : p ≤ q ↔ p.le q = true := by
  change rank p ≤ rank q ↔ _
  cases p <;> cases q <;> simp [rank, Prec.le]

variable {env : Env}

/-! ## Operators and their levels -/

/-- The notation ends with an argument, which is read at the precedence `p`. -/
def EndsAt (n : Notation) (p : Prec) : Prop := ∃ i, n.lits.getLast? = some (.var i p)

/-- The operators of a row. The other arguments of a notation that ends with an argument, and all
arguments of an application but the last one, belong to the operator. -/
inductive Operator (env : Env) where
  | binary (op : Infix) (known : op ∈ env.infixes)
  | leading (n : Notation) (known : n ∈ env.notations) (ends : EndsAt n n.prec) (inner : List Tree)
  | application (f : TermSig) (known : f ∈ env.terms) (inner : List Tree)

/-- The operands of a row, except for those in brackets. -/
inductive Operand where
  | var (x : String)
  | constant (t : TermSig)
  | notation (n : Notation) (inner : List Tree)

/-- The levels of MM0's grammar for expressions. -/
def levels (env : Env) : Levels (Operator env) Operand Prec where
  level
    | .binary op _ => .num op.prec
    | .leading n _ _ _ => n.prec
    | .application _ _ _ => appPrec
  atom
    | .var _ | .constant _ => .max
    | .notation n _ => n.prec
  first
    | .binary op _ => Set.Ici (if op.right then .num (op.prec + 1) else .num op.prec)
    | .leading _ _ _ _ | .application _ _ _ => ∅
  last
    | .binary op _ => Set.Ici (if op.right then .num op.prec else .num (op.prec + 1))
    | .leading n _ _ _ => Set.Ici n.prec
    | .application _ _ _ => Set.Ici .max

private theorem num_le_succ (n : ℕ) : Prec.num n ≤ .num (n + 1) := by simp [le_iff, Prec.le]

theorem graded : (levels env).Graded where
  first_upper q := by cases q <;> first | exact IsUpperSet.Ici _ | exact isUpperSet_empty
  last_upper p := by cases p <;> exact IsUpperSet.Ici _
  first_le q l h := by
    cases q with
    | binary op _ =>
      refine le_trans ?_ h
      split
      · exact num_le_succ _
      · exact le_rfl
    | leading => exact h.elim
    | application => exact h.elim
  last_le p l h := by
    cases p with
    | binary op _ =>
      refine le_trans ?_ h
      split
      · exact le_rfl
      · exact num_le_succ _
    | leading => exact h
    | application => exact le_trans (le_iff.mpr rfl) h

/-- The precedence of each operator, and the side from which each precedence repeats. An application
binds tighter than every operator between two operands. -/
def table (env : Env) : Table (Operator env) Prec where
  level
    | .binary op _ => .num op.prec
    | .leading n _ _ _ => n.prec
    | .application _ _ _ => .max
  side p := if env.infixes.any fun op => !op.right && Prec.num op.prec == p then .left else .right

theorem side_binary (wf : EnvWF env) {op : Infix} (known : op ∈ env.infixes) :
    (table env).side (.num op.prec) = if op.right then .right else .left := by
  have own := (wf.infixes_wf op known).2.1
  cases right : op.right with
  | false =>
    exact ite_eq_left (List.any_eq_true.mpr ⟨op, known, by simp [right]⟩)
  | true =>
    refine ite_eq_right fun some_left => ?_
    obtain ⟨other, known', same⟩ := List.any_eq_true.mp some_left
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at same
    have := pair_eq_of_nodup wf.assoc_nodup (same.2 ▸ (wf.infixes_wf other known').2.1) own
    simp [same.1, right] at this

private theorem ends_right {p q : Prec} {i : ℕ} : ∀ {ls : List Lit}, LitsWF env p ls →
    ls.getLast? = some (.var i q) → q = p ∧ (p, true) ∈ env.assoc
  | _, .nil, h => by cases h
  | _, .const (rest := []) _ _, h => by cases h
  | _, .const (rest := l :: ls) _ rest, h => ends_right rest (by simpa using h)
  | _, .varLast right, h => by
    cases h
    exact ⟨rfl, right⟩
  | _, .varVar rest, h => ends_right rest (by simpa using h)
  | _, .varConst _ _ rest, h => ends_right rest (by simpa using h)

theorem side_leading (wf : EnvWF env) {n : Notation} (known : n ∈ env.notations)
    (ends : EndsAt n n.prec) : (table env).side n.prec = .right := by
  obtain ⟨i, last⟩ := ends
  have right := (ends_right (wf.notations_wf n known).2.2.2.2 last).2
  refine ite_eq_right fun some_left => ?_
  obtain ⟨op, known', same⟩ := List.any_eq_true.mp some_left
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at same
  have := pair_eq_of_nodup wf.assoc_nodup (same.2 ▸ (wf.infixes_wf op known').2.1) right
  simp [same.1] at this

private theorem level_le (p : Operator env) : (levels env).level p ≤ (table env).level p := by
  cases p with
  | binary | leading => exact le_rfl
  | application => exact le_iff.mpr rfl

/-- **Whenever MM0's grammar lets an operator have an operand, the order gives it to this operator.** -/
theorem takes_decision (wf : EnvWF env) (p q : Operator env) (t : Taker)
    (h : (levels env).Takes p q t) : (table env).decision p q = some t := by
  have succ {n : ℕ} {l : Prec} (h : Prec.num (n + 1) ≤ l) : Prec.num n < l :=
    lt_of_lt_of_le (lt_of_le_of_ne (num_le_succ n) (by simp)) h
  cases t with
  | first =>
    cases q with
    | leading | application => exact h.elim
    | binary op known =>
      have below : (if op.right then Prec.num (op.prec + 1) else .num op.prec) ≤ (table env).level p :=
        le_trans h (level_le p)
      have side := side_binary wf known
      split at below
      · exact ite_eq_left (succ below)
      · rename_i left
        rcases below.lt_or_eq with less | same
        · exact ite_eq_left less
        · have : (table env).side ((table env).level p) = .left := by
            rw [← same, side]; exact ite_eq_right left
          have equal : (table env).level (.binary op known) = (table env).level p := same
          simp [Table.decision, equal, this]
  | second =>
    have above {slot : Prec} (h : slot ≤ (levels env).level q) (own : slot = (table env).level p)
        (side : (table env).side slot = .right) : (table env).decision p q = some .second := by
      rcases (le_trans h (level_le q)).lt_or_eq with less | same
      · simp [Table.decision, ← own, less, less.not_gt]
      · have equal : (table env).level q = (table env).level p := same.symm.trans own
        simp [Table.decision, equal, ← own, side]
    cases p with
    | binary op known =>
      have h : (if op.right then Prec.num op.prec else .num (op.prec + 1)) ≤ (levels env).level q := h
      split at h
      · rename_i right
        exact above h rfl ((side_binary wf known).trans (ite_eq_left right))
      · have less := lt_of_lt_of_le (succ h) (level_le q)
        have : (table env).level (.binary op known) < (table env).level q := less
        simp [Table.decision, this, this.not_gt]
    | leading n known ends => exact above h rfl (side_leading wf known ends)
    | application f =>
      refine above h rfl (ite_eq_right fun some_left => ?_)
      obtain ⟨op, _, same⟩ := List.any_eq_true.mp some_left
      simp at same

/-! ## Trees as rows -/

/-- The expression that a tree stands for. A lift only says that a tighter phrase may stand in the
place of a looser one, so it is not seen in the expression. -/
inductive Groups (env : Env) : Tree → Expr (Operator env) Operand → Prop
  | lift {a b : Prec} {t : Tree} {e : Expr (Operator env) Operand} (h : Groups env t e) :
    Groups env (.node (liftLabel a b) [t]) e
  | var {x : String} : Groups env (.node "var" [.leaf "var" x]) (.atom (.var x))
  | constant {f : TermSig} (known : f ∈ env.terms) (none : f.args = []) :
    Groups env (.node (termLabel f.name) []) (.atom (.constant f))
  | closed {n : Notation} {inner : List Tree} (known : n ∈ env.notations) (closed : ∀ p, ¬ EndsAt n p) :
    Groups env (.node (notaLabel n.head) inner) (.atom (.notation n inner))
  | paren {t : Tree} {e : Expr (Operator env) Operand} (h : Groups env t e) :
    Groups env (.node "paren" [t]) (.paren e)
  | application {f : TermSig} {known : f ∈ env.terms} {inner : List Tree} {t : Tree}
      {e : Expr (Operator env) Operand} (h : Groups env t e) :
    Groups env (.node (termLabel f.name) (inner ++ [t])) (.pre (.application f known inner) e)
  | leading {n : Notation} {known : n ∈ env.notations} {ends : EndsAt n n.prec} {inner : List Tree}
      {t : Tree} {e : Expr (Operator env) Operand} (h : Groups env t e) :
    Groups env (.node (notaLabel n.head) (inner ++ [t])) (.pre (.leading n known ends inner) e)
  | binary {op : Infix} {known : op ∈ env.infixes} {l r : Tree} {e f : Expr (Operator env) Operand}
      (left : Groups env l e) (right : Groups env r f) :
    Groups env (.node (infixLabel op.tok) [l, r]) (.bin e (.binary op known) f)

private theorem Tree.node_inj {l m : String} {ks js : List Tree} (h : Tree.node l ks = .node m js) :
    l = m ∧ ks = js := by
  cases h
  exact ⟨rfl, rfl⟩

/-- The first letter of a label tells what kind of node it belongs to. -/
private theorem other_kind {l m : String} (h : l = m) (different : l.toList.head? ≠ m.toList.head?) :
    False := different (congrArg (·.toList.head?) h)

/-- **A tree stands for at most one expression.** -/
theorem Groups.unique (wf : EnvWF env) {t : Tree} {e e' : Expr (Operator env) Operand}
    (h : Groups env t e) (h' : Groups env t e') : e = e' := by
  induction h generalizing e' with
  | @lift a b t e h ih =>
    generalize same : Tree.node (liftLabel a b) [t] = u at h'
    cases h' with
    | lift k =>
      cases (Tree.node_inj same).2
      exact ih k
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim
  | @var x =>
    generalize same : Tree.node "var" [.leaf "var" x] = u at h'
    cases h' with
    | var =>
      cases (Tree.node_inj same).2
      rfl
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim
  | @constant f known none =>
    generalize same : Tree.node (termLabel f.name) [] = u at h'
    cases h' with
    | constant known' =>
      cases eq_of_map_nodup wf.terms_nodup known known'
        ((String.append_right_inj _).mp (Tree.node_inj same).1)
      rfl
    | application => simpa using (Tree.node_inj same).2
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim
  | @closed n inner known closed =>
    generalize same : Tree.node (notaLabel n.head) inner = u at h'
    cases h' with
    | closed known' =>
      obtain ⟨label, rfl⟩ := Tree.node_inj same
      cases eq_of_map_nodup wf.notations_nodup known known' ((String.append_right_inj _).mp label)
      rfl
    | @leading m known' ends =>
      cases eq_of_map_nodup wf.notations_nodup known known'
        ((String.append_right_inj _).mp (Tree.node_inj same).1)
      exact (closed _ ends).elim
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim
  | @paren t e h ih =>
    generalize same : Tree.node "paren" [t] = u at h'
    cases h' with
    | paren k =>
      cases (Tree.node_inj same).2
      rw [ih k]
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim
  | @application f known inner t e h ih =>
    generalize same : Tree.node (termLabel f.name) (inner ++ [t]) = u at h'
    cases h' with
    | constant => simpa using (Tree.node_inj same).2
    | @application _ known' _ _ _ k =>
      obtain ⟨label, kids⟩ := Tree.node_inj same
      cases eq_of_map_nodup wf.terms_nodup known known' ((String.append_right_inj _).mp label)
      obtain ⟨rfl, last⟩ := List.append_inj' kids rfl
      cases last
      rw [ih k]
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim
  | @leading n known ends inner t e h ih =>
    generalize same : Tree.node (notaLabel n.head) (inner ++ [t]) = u at h'
    cases h' with
    | closed known' closed =>
      cases eq_of_map_nodup wf.notations_nodup known known'
        ((String.append_right_inj _).mp (Tree.node_inj same).1)
      exact (closed _ ends).elim
    | @leading _ known' _ _ _ _ k =>
      obtain ⟨label, kids⟩ := Tree.node_inj same
      cases eq_of_map_nodup wf.notations_nodup known known' ((String.append_right_inj _).mp label)
      obtain ⟨rfl, last⟩ := List.append_inj' kids rfl
      cases last
      rw [ih k]
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim
  | @binary op known l r e f left right ihl ihr =>
    generalize same : Tree.node (infixLabel op.tok) [l, r] = u at h'
    cases h' with
    | @binary _ known' _ _ _ _ left' right' =>
      obtain ⟨label, kids⟩ := Tree.node_inj same
      cases eq_of_map_nodup wf.infixes_nodup known known' ((String.append_right_inj _).mp label)
      cases kids
      rw [ihl left', ihr right']
    | _ => exact (other_kind (Tree.node_inj same).1
        (by simp [liftLabel, termLabel, notaLabel, infixLabel])).elim

private theorem last_item {g : Grammar} {n : String} : ∀ {syms : List Sym} {toks : List String}
    {kids : List Tree}, DerivesItems g (syms ++ [.nt n]) toks kids →
      ∃ inner t toks', kids = inner ++ [t] ∧ TreeCheck.Derives g n toks' t
  | [], _, _, .nt _ sub .nil => ⟨[], _, _, rfl, sub⟩
  | .lit _ :: syms, _, _, .lit _ rest => last_item (syms := syms) rest
  | .tok _ :: syms, _, _, .tok c x _ _ rest =>
    have ⟨inner, t, toks, same, sub⟩ := last_item (syms := syms) rest
    ⟨.leaf c x :: inner, t, toks, congrArg (.leaf c x :: ·) same, sub⟩
  | .nt _ :: syms, _, _, .nt (t := first) _ _ rest =>
    have ⟨inner, t, toks, same, sub⟩ := last_item (syms := syms) rest
    ⟨first :: inner, t, toks, congrArg (first :: ·) same, sub⟩

private theorem mem_prods {g : Grammar} {p : Prod} (h : g.prodOf? p.label = some p) : p ∈ g.prods := by
  unfold Grammar.prodOf? at h
  split at h
  · rename_i q only
    cases h
    exact (List.mem_filter.mp (only ▸ List.mem_singleton_self _)).1
  · cases h

/-- **Every tree of MM0's grammar groups a row as the levels allow it.** -/
theorem derives_levels (wf : EnvWF env) {scope : List String} {p : Prec} {toks : List String} {t : Tree}
    (h : TreeCheck.Derives (env.grammar scope) (lvl p) toks t) :
    ∃ e, Groups env t e ∧ (levels env).Derives (Set.Ici p) e := by
  induction size : sizeOf t using Nat.strong_induction_on generalizing p toks t with
  | _ size ih =>
  generalize same : lvl p = s at h
  cases h with
  | leaf _ _ sort => exact absurd (same.trans (by simpa [Env.grammar] using sort)) (lvl_ne_var p)
  | node pr found _ kids items =>
    have part {q : Prec} {toks : List String} {t : Tree} (kid : t ∈ kids)
        (sub : TreeCheck.Derives (env.grammar scope) (lvl q) toks t) :
        ∃ e, Groups env t e ∧ (levels env).Derives (Set.Ici q) e := by
      refine ih (sizeOf t) ?_ sub rfl
      have := List.sizeOf_lt_of_mem kid
      rw [← size, Tree.node.sizeOf_spec]
      omega
    have known := mem_prods found
    simp only [Env.grammar, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
      List.mem_filter, List.not_mem_nil, or_false] at known
    rcases known with ((((rfl | rfl) | ⟨f, ⟨known, _⟩, rfl⟩) | ⟨n, known, rfl⟩) | ⟨op, known, rfl⟩) |
      ⟨a, _, b, ⟨_, less⟩, rfl⟩
    · obtain rfl := lvl_injective same
      cases items with | lit _ items => ?_
      cases items with | nt _ sub items => ?_
      cases items with | lit _ items => ?_
      cases items
      obtain ⟨e, group, fits⟩ := part (List.mem_singleton_self _) sub
      exact ⟨.paren e, .paren group, .paren (fits.mono fun _ _ => trivial)⟩
    · obtain rfl := lvl_injective same
      cases items with | tok _ x _ _ items => ?_
      cases items
      exact ⟨.atom (.var x), .var, .atom (Set.mem_Ici.mpr le_rfl)⟩
    · by_cases none : f.args = []
      · have shape : termProd f = ⟨termLabel f.name, lvl .max, [.lit f.name]⟩ := by
          simp [termProd, none]
        rw [shape] at same items ⊢
        obtain rfl := lvl_injective same
        cases items with | lit _ items => ?_
        cases items
        exact ⟨.atom (.constant f), .constant known none, .atom (Set.mem_Ici.mpr le_rfl)⟩
      · have shape : termProd f =
            ⟨termLabel f.name, lvl appPrec, .lit f.name :: f.args.map fun _ => .nt (lvl .max)⟩ := by
          simp [termProd, none]
        rw [shape] at same items ⊢
        obtain rfl := lvl_injective same
        cases items with | lit _ items => ?_
        rw [← List.dropLast_append_getLast none, List.map_append, List.map_singleton] at items
        obtain ⟨inner, t, _, rfl, sub⟩ := last_item items
        obtain ⟨e, group, fits⟩ := part (by simp) sub
        exact ⟨.pre (.application f known inner) e, .application group, .pre (Set.mem_Ici.mpr le_rfl) fits⟩
    · obtain rfl := lvl_injective same
      cases items with | lit _ items => ?_
      by_cases ends : ∃ q, EndsAt n q
      · obtain ⟨q, i, last⟩ := ends
        obtain ⟨rfl, _⟩ := ends_right (wf.notations_wf n known).2.2.2.2 last
        rw [← List.dropLast_append_getLast? _ last, List.map_append, List.map_singleton] at items
        obtain ⟨inner, t, _, rfl, sub⟩ := last_item items
        obtain ⟨e, group, fits⟩ := part (by simp) sub
        exact ⟨.pre (.leading n known ⟨i, last⟩ inner) e, .leading group,
          .pre (Set.mem_Ici.mpr le_rfl) fits⟩
      · exact ⟨.atom (.notation n kids), .closed known fun q h => ends ⟨q, h⟩,
          .atom (Set.mem_Ici.mpr le_rfl)⟩
    · obtain rfl := lvl_injective same
      have shape : (infixProd op).rhs = [.nt (lvl (if op.right then .num (op.prec + 1) else .num op.prec)),
          .lit op.tok, .nt (lvl (if op.right then .num op.prec else .num (op.prec + 1)))] := by
        cases right : op.right <;> simp [infixProd, right]
      rw [shape] at items
      cases items with | nt _ first items => ?_
      cases items with | lit _ items => ?_
      cases items with | nt _ second items => ?_
      cases items
      obtain ⟨e, left, fits⟩ := part (by simp) first
      obtain ⟨f, right, fits'⟩ := part (by simp) second
      exact ⟨.bin e (.binary op known) f, .binary left right, .bin (Set.mem_Ici.mpr le_rfl) fits fits'⟩
    · obtain rfl := lvl_injective same
      cases items with | nt _ sub items => ?_
      cases items
      obtain ⟨e, group, fits⟩ := part (List.mem_singleton_self _) sub
      exact ⟨e, .lift group, fits.mono (Set.Ici_subset_Ici.mpr (le_iff.mpr (prec_le_of_lt less)))⟩

/-- **The order of a file reads every row as MM0 groups it.** -/
theorem read_row (wf : EnvWF env) {scope : List String} {p : Prec} {toks : List String} {t : Tree}
    (h : TreeCheck.Derives (env.grammar scope) (lvl p) toks t) {e : Expr (Operator env) Operand}
    (group : Groups env t e) : read (table env).decision e.text = some e := by
  obtain ⟨_, group', fits⟩ := derives_levels wf h
  exact group.unique wf group' ▸ fits.read graded (takes_decision wf)

/-- In a file with `->` at 25 and `~` at 40, both MM0's grammar and the order take `~ a -> b` as
`(~ a) -> b`. -/
example :
    let tree : Tree := .node (liftLabel (.num 0) (.num 25)) [.node (infixLabel "->") [
      .node (liftLabel (.num 26) (.num 40)) [.node (notaLabel "~") [
        .node (liftLabel (.num 40) .max) [.node "var" [.leaf "var" "a"]]]],
      .node (liftLabel (.num 25) .max) [.node "var" [.leaf "var" "b"]]]]
    TreeCheck.Derives (ctrlEnv0.grammar ["a", "b"]) (lvl (.num 0)) ["~", "a", "->", "b"] tree ∧
      ∃ neg im : Operator ctrlEnv0,
        let grouped := .bin (.pre neg (.atom (.var "a"))) im (.atom (.var "b"))
        Groups ctrlEnv0 tree grouped ∧ read (table ctrlEnv0).decision
          [.pre neg, .atom (.var "a"), .bin im, .atom (.var "b")] = some grouped := by
  intro tree
  have derived : TreeCheck.Derives (ctrlEnv0.grammar ["a", "b"]) (lvl (.num 0))
      ["~", "a", "->", "b"] tree :=
    (TreeCheck.check_iff _ (grammar_wellFormed _ _) _ _ _).mp (by decide +kernel)
  have known : (⟨"->", 25, "im", true⟩ : Infix) ∈ ctrlEnv0.infixes := List.mem_singleton_self _
  have known' : (⟨"~", .num 40, "not", [.var 0 (.num 40)]⟩ : Notation) ∈ ctrlEnv0.notations :=
    List.mem_singleton_self _
  have group := Groups.lift (a := .num 0) (b := .num 25) (.binary (known := known)
    (.lift (a := .num 26) (b := .num 40) (.leading (known := known') (ends := ⟨0, rfl⟩) (inner := [])
      (.lift (a := .num 40) (b := .max) (.var (x := "a")))))
    (.lift (a := .num 25) (b := .max) (.var (x := "b"))))
  exact ⟨derived, _, _, group, read_row ctrl_stage2_envWF_positive derived group⟩

/-- MM0 has no place for `f x ^ y` if `^` has the precedence 2000. The order reads it as `(f x) ^ y`. -/
example {f : TermSig} (known : f ∈ env.terms) (inner : List Tree) {op : Infix} (known' : op ∈ env.infixes)
    (high : op.prec = 2000) :
    (∀ t, ¬ (levels env).Takes (.application f known inner) (.binary op known') t) ∧
      (table env).decision (.application f known inner) (.binary op known') = some .first := by
  refine ⟨fun t h => ?_, ite_eq_left (by simp [table, ← not_le, le_iff, Prec.le])⟩
  cases t with
  | first =>
    have h : (if op.right then Prec.num (op.prec + 1) else .num op.prec) ≤ appPrec := h
    split at h <;> simp [le_iff, Prec.le, appPrec, high] at h
  | second =>
    have h : Prec.max ≤ .num op.prec := h
    simp [le_iff, Prec.le] at h

/-! ## Coercions -/

open Mettapedia.GSLT.LanguageDef.Coercions (Arrow Chain Reads Written unique_iff)
open Mettapedia.OSLF.Binding (Term Ctx)

/-- The terms of a file as operators on its sorts. Arguments are names here, so none binds anything. -/
def signature (env : Env) : Mettapedia.OSLF.Binding.Signature where
  Srt := String
  Op s := {f : TermSig // f ∈ env.terms ∧ f.ret = s}
  arity f := f.1.args.map fun a => ([], a.1)

/-- The terms that the file declares as coercions. -/
def coercions (env : Env) : ∀ ⦃s : String⦄, Set ((signature env).Op s) :=
  fun _ => {f | ∃ c ∈ env.coercions, c.term = f.1.name}

private theorem declared (wf : EnvWF env) {a b : String} (f : Arrow (S := signature env) (coercions env) a b) :
    ⟨f.1.1.name, a, b⟩ ∈ env.coercions := by
  obtain ⟨⟨f, known, rfl⟩, ⟨c, listed, same⟩, one⟩ := f
  obtain ⟨g, known', name, args, ret⟩ := wf.coe_sigs c listed
  obtain rfl := eq_of_map_nodup wf.terms_nodup known' known (name.trans same)
  have source : c.src = a := by simpa [signature, args] using one
  have : c = ⟨g.name, a, g.ret⟩ := by rw [name, ret, ← source]
  exact this ▸ listed

private def names {a : String} : {b : String} → Chain (S := signature env) (coercions env) a b → List String
  | _, .nil => []
  | _, .cons p f => names p ++ [f.1.1.name]

private theorem names_injective (wf : EnvWF env) {a b : String}
    {p q : Chain (S := signature env) (coercions env) a b} (same : names p = names q) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q g => simp [names] at same
  | cons p f ih =>
    cases q with
    | nil => simp [names] at same
    | cons q g =>
      obtain ⟨before, last⟩ := List.append_inj' same rfl
      obtain ⟨⟨f, known, ret⟩, listed, one⟩ := f
      obtain ⟨⟨g, known', ret'⟩, listed', one'⟩ := g
      obtain rfl := eq_of_map_nodup wf.terms_nodup known known' (List.singleton_injective last)
      obtain rfl := (Prod.mk.inj (List.cons.inj (one.symm.trans one')).1).2
      rw [ih before]

private theorem coePath_snoc {cs : List Coercion} {a b : String} {p : List String} (h : CoePath cs a b p)
    {c : Coercion} (known : c ∈ cs) (start : c.src = b) : CoePath cs a c.tgt (p ++ [c.term]) := by
  induction h with
  | nil => exact start ▸ .cons known (.nil _)
  | cons listed _ ih => exact .cons listed (ih start)

private theorem coePath_names (wf : EnvWF env) {a : String} : ∀ {b : String}
    (p : Chain (S := signature env) (coercions env) a b), CoePath env.coercions a b (names p)
  | _, .nil => .nil _
  | _, .cons p f => coePath_snoc (coePath_names wf p) (declared wf f) rfl

/-- **An accepted file has at most one chain of coercions from one sort to another.** -/
theorem chains_unique (wf : EnvWF env) (a b : String) :
    Subsingleton (Chain (S := signature env) (coercions env) a b) :=
  ⟨fun p q => names_injective wf (coePath_unique wf.coe_forest (coePath_names wf p) (coePath_names wf q))⟩

/-- **An expression without its coercions determines the term that is meant.** -/
theorem reading_unique (wf : EnvWF env) {Γ : Ctx (signature env)} {w : Written (signature env) Γ}
    {s : String} {t u : Term (signature env) Γ s} (ht : Reads (coercions env) w t)
    (hu : Reads (coercions env) w u) : t = u :=
  unique_iff.mpr (chains_unique wf) w t u ht hu

/-- MM0 also refuses cycles of coercions that only arise if their direction is forgotten, such as the
last coercion of `Coercions.Examples.crossed`. Unique readings do not need this. -/
example :
    let env : Env :=
      { sorts := [("a", false), ("b", false), ("c", false), ("d", false)]
        terms := [⟨"ac", [("a", false)], "c"⟩, ⟨"bc", [("b", false)], "c"⟩,
          ⟨"ad", [("a", false)], "d"⟩, ⟨"bd", [("b", false)], "d"⟩] }
    let three := env.addCoercion "ac" "a" "c" >>= (·.addCoercion "bc" "b" "c") >>=
      (·.addCoercion "ad" "a" "d")
    three.toOption.isSome = true ∧ (three >>= (·.addCoercion "bd" "b" "d")).toOption.isNone = true := by
  decide +kernel

end Mettapedia.Languages.MM0.NotationOrder
