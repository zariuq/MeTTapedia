module

public import Mettapedia.GSLT.Readers.MM0.Math
public import Mettapedia.Languages.MM0.SpecGrammarStage1
public import Mettapedia.Languages.MM0.RuleModuleSpecSoundness

public meta import Mettapedia.GSLT.Readers.MM0.Math
import all Mettapedia.GSLT.Readers.MM0.Math
public meta import Mettapedia.Languages.MM0.SpecGrammarStage1
import all Mettapedia.Languages.MM0.SpecGrammarStage1
public meta import Mettapedia.Languages.MM0.RuleModuleSpecSoundness
import all Mettapedia.Languages.MM0.RuleModuleSpecSoundness
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
@[expose] public section

/-!
# Stage 2 Declarative `.mm0` Math Lexer, Expression Unambiguity, Coercion Forest, and File Meaning (Phase D.2)

This module gives the declarative Stage 2 semantics of `.mm0` specification files from `mm0.md`,
reusing `Mettapedia.GSLT.Readers.MM0.Math` (`Math.mathTokens`, `Math.Env`, `Math.Env.grammar`,
`Math.elabTree`), `SpecGrammarStage1`, and `Kernel.SpecificationEntry` without modifying any
existing reader, grammar, or kernel file:

1. **Stage 2 declarative math lexer (`MathLexesTo`)**:
   - Declarative delimiter-splitting relation `MathLexesTo left right bs toks`, proved functional
     (`mathLexesTo_unique`) and equivalent both ways to `Math.lexGo` / `Math.mathTokens`
     (`mathLexesTo_iff_lexGo`, `mathTokens_eq_iff`).

2. **`Prec` order, `lvl_injective`, coercion forest, and `EnvWF` invariant**:
   - Proves `Math.lvl` is injective (`lvl_injective`) via decimal inversion of `Nat.repr`.
   - Defines `CoeForest` (no non-empty reduced closed undirected walk) and proves unique directed
     coercion paths (`coePath_unique`), completeness of `Math.coePath` (`coePath_eq_some_iff`)
     and `Math.connected` (`connected_of_undirWalk`), and forest extension (`coeForest_add`).
   - Defines `EnvWF (env : Math.Env)` capturing every `mm0.md` notation and coercion invariant
     and proves `envWF_empty` plus preservation by `envAddSort`, `envAddTerm`,
     `Env.addDelimiters`, `Env.addPrefix`, `Env.addInfix`, `Env.addNotation`, and `Env.addCoercion`.

3. **Stage 2 expression CFG unambiguity modulo `stripLifts` (`exprDerives_unique`)**:
   - Using the Pratt `LeftSpine` (`NonInfix` + `InfixTail`) decomposition over `Math.Env.grammar`,
     proves strong prefix-uniqueness modulo `stripLifts` under `EnvWF env` and `CanFollow env p`.
   - Specializes to whole-math-string uniqueness (`mathExprDerives_unique`) and `elabTree`
     uniqueness (`elabTree_stripLifts_eq`, `elabMathExpr_unique`, `elabFormula_unique`).

4. **Whole-file declarative meaning (`SpecFileMeaning`, `specFileMeaning_unique`)**:
   - Steps `List RawStmt` sequentially from `SpecDeclEnv.empty` to `List Kernel.SpecificationEntry`
     with canonical left-to-right first-occurrence dummy normalization matching MMB's `decodeExpr`
     and explicit refusal of `input`/`output`.
   - Proves `specFileMeaning_unique : SpecFileMeaning bs e1 → SpecFileMeaning bs e2 → e1 = e2`.

5. **Positive and negative controls** (`by decide` / `by decide +kernel`).
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecGrammarStage2

open Mettapedia.GSLT.Readers.SLR (Sym Prod)
open Mettapedia.GSLT.Readers.TreeCheck (Tree Grammar Derives DerivesItems check)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness (SExpr)

/-! ## Section 1: Stage 2 Declarative Math Lexer (`MathLexesTo`) -/

/-- Adjacent bytes in a math token never cross a left-delimiter / right-delimiter boundary. -/
inductive NoInternalCut (left right : List Nat) : List Nat → Prop where
  | nil : NoInternalCut left right []
  | single (b : Nat) : NoInternalCut left right [b]
  | cons {a b : Nat} {rest : List Nat}
      (hl : left.contains a = false) (hr : right.contains b = false)
      (h : NoInternalCut left right (b :: rest)) :
      NoInternalCut left right (a :: b :: rest)

/-- A token ends at EOF, a math space (`0x20` or `0x0A`), after a left delimiter,
or before a right delimiter (`mm0.md` "Notations"). -/
def BoundaryCut (left right : List Nat) (t rest : List Nat) (hne : t ≠ []) : Prop :=
  ∀ b r, rest = b :: r →
    isMathSpace b = true ∨ left.contains (t.getLast hne) = true ∨ right.contains b = true

/-- Declarative Stage 2 secondary math lexer relation on raw byte codes. -/
inductive MathLexesTo (left right : List Nat) : List Nat → List (List Nat) → Prop where
  | nil : MathLexesTo left right [] []
  | space {b : Nat} {rest : List Nat} {toks : List (List Nat)}
      (hb : isMathSpace b = true) (h : MathLexesTo left right rest toks) :
      MathLexesTo left right (b :: rest) toks
  | tok {t rest : List Nat} {toks : List (List Nat)}
      (hne : t ≠ [])
      (hnoSp : ∀ b ∈ t, isMathSpace b = false)
      (hjoin : NoInternalCut left right t)
      (hcut : BoundaryCut left right t rest hne)
      (h : MathLexesTo left right rest toks) :
      MathLexesTo left right (t ++ rest) (t :: toks)

private theorem noInternalCut_tail {left right : List Nat} {a : Nat} {rest : List Nat}
    (h : NoInternalCut left right (a :: rest)) : NoInternalCut left right rest := by
  cases h with
  | single _ => exact .nil
  | cons _ _ hr => exact hr

private theorem noInternalCut_append_single {left right : List Nat} :
    ∀ {t : List Nat} {b : Nat} (hne : t ≠ []),
      NoInternalCut left right t →
      left.contains (t.getLast hne) = false →
      right.contains b = false →
      NoInternalCut left right (t ++ [b])
  | [], _, hne, _, _, _ => absurd rfl hne
  | [a], b, _, _, hl, hr => .cons hl hr (.single b)
  | a :: c :: rest, b, _, hjoin, hl, hr => by
      cases hjoin with
      | cons hla hrc hrest =>
          have hne' : c :: rest ≠ [] := List.cons_ne_nil _ _
          have hlast : (a :: c :: rest).getLast (List.cons_ne_nil _ _) = (c :: rest).getLast hne' := rfl
          rw [hlast] at hl
          exact .cons hla hrc (noInternalCut_append_single hne' hrest hl hr)

private theorem math_tok_split_unique {left right : List Nat} :
    ∀ {t1 r1 t2 r2 : List Nat} (hne1 : t1 ≠ []) (hne2 : t2 ≠ []),
      t1 ++ r1 = t2 ++ r2 →
      (∀ b ∈ t1, isMathSpace b = false) →
      NoInternalCut left right t1 →
      BoundaryCut left right t1 r1 hne1 →
      (∀ b ∈ t2, isMathSpace b = false) →
      NoInternalCut left right t2 →
      BoundaryCut left right t2 r2 hne2 →
      t1 = t2 ∧ r1 = r2
  | [], _, _, _, hne1, _, _, _, _, _, _, _, _ => absurd rfl hne1
  | _, _, [], _, _, hne2, _, _, _, _, _, _, _ => absurd rfl hne2
  | [a], r1, [b], r2, _, _, heq, _, _, _, _, _, _ => by
      simp only [List.singleton_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq; exact ⟨rfl, rfl⟩
  | [a], r1, b :: c :: t2, r2, _, _, heq, _, _, hcut1, hsp2, hjoin2, _ => by
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hbc := hcut1 c (t2 ++ r2) rfl
      cases hjoin2 with
      | cons hl hr _ =>
          have hnc : isMathSpace c = false := hsp2 c (by simp)
          rcases hbc with h | h | h
          · rw [hnc] at h; exact Bool.noConfusion h
          · simp only [List.getLast_singleton] at h; rw [hl] at h; exact Bool.noConfusion h
          · rw [hr] at h; exact Bool.noConfusion h
  | a :: c :: t1, r1, [b], r2, _, _, heq, hsp1, hjoin1, _, _, _, hcut2 => by
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hr2⟩ := heq
      have hbc := hcut2 c (t1 ++ r1) hr2.symm
      cases hjoin1 with
      | cons hl hr _ =>
          have hnc : isMathSpace c = false := hsp1 c (by simp)
          rcases hbc with h | h | h
          · rw [hnc] at h; exact Bool.noConfusion h
          · simp only [List.getLast_singleton] at h; rw [hl] at h; exact Bool.noConfusion h
          · rw [hr] at h; exact Bool.noConfusion h
  | a :: c :: t1, r1, b :: d :: t2, r2, _, _, heq, hsp1, hjoin1, hcut1, hsp2, hjoin2, hcut2 => by
      have hab : a = b := (List.cons.inj heq).1
      have htail : (c :: t1) ++ r1 = (d :: t2) ++ r2 := (List.cons.inj heq).2
      subst hab
      have hne1' : c :: t1 ≠ [] := List.cons_ne_nil _ _
      have hne2' : d :: t2 ≠ [] := List.cons_ne_nil _ _
      have hcut1' : BoundaryCut left right (c :: t1) r1 hne1' := fun x r hr => hcut1 x r hr
      have hcut2' : BoundaryCut left right (d :: t2) r2 hne2' := fun x r hr => hcut2 x r hr
      obtain ⟨ht, hr⟩ := math_tok_split_unique hne1' hne2' htail
        (fun x hx => hsp1 x (List.mem_cons_of_mem _ hx)) (noInternalCut_tail hjoin1) hcut1'
        (fun x hx => hsp2 x (List.mem_cons_of_mem _ hx)) (noInternalCut_tail hjoin2) hcut2'
      exact ⟨congrArg (a :: ·) ht, hr⟩

private theorem mathLexesTo_nil_inv {left right : List Nat} {toks : List (List Nat)}
    (h : MathLexesTo left right [] toks) : toks = [] := by
  generalize hbs : ([] : List Nat) = bs at h
  cases h with
  | nil => rfl
  | space => cases hbs
  | @tok t' _ _ hne _ _ _ _ =>
      cases t' with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hbs

/-- **Stage 2 Math Lexer Uniqueness:** every math byte stream has at most one `MathLexesTo` token list. -/
theorem mathLexesTo_unique {left right bs : List Nat} {t1 t2 : List (List Nat)}
    (h1 : MathLexesTo left right bs t1) (h2 : MathLexesTo left right bs t2) : t1 = t2 := by
  suffices key : ∀ n (bs : List Nat) t1 t2, bs.length ≤ n →
      MathLexesTo left right bs t1 → MathLexesTo left right bs t2 → t1 = t2 from
    key bs.length bs t1 t2 (Nat.le_refl _) h1 h2
  intro n
  induction n with
  | zero =>
      intro bs t1 t2 hlen h1 h2
      cases bs with
      | nil => exact (mathLexesTo_nil_inv h1).trans (mathLexesTo_nil_inv h2).symm
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs t1 t2 hlen h1 h2
      cases h1 with
      | nil =>
          generalize hbs : ([] : List Nat) = bs' at h2
          cases h2 with
          | nil => rfl
          | space => cases hbs
          | @tok t' _ _ hne _ _ _ _ =>
              cases t' with
              | nil => exact absurd rfl hne
              | cons _ _ => simp at hbs
      | @space b rest toks1 hb hr1 =>
          generalize hbs : b :: rest = bs' at h2
          cases h2 with
          | nil => cases hbs
          | space _ hr2 =>
              cases hbs
              exact ih rest _ _ (by simp at hlen; omega) hr1 hr2
          | @tok t' r' _ hne hsp _ _ _ =>
              cases t' with
              | nil => exact absurd rfl hne
              | cons c cs =>
                  have hc : b = c := (List.cons.inj hbs).1
                  subst hc
                  have hns := hsp b List.mem_cons_self
                  rw [hb] at hns; exact Bool.noConfusion hns
      | @tok t1' r1' toks1 hne1 hsp1 hj1 hc1 hr1 =>
          generalize hbs : t1' ++ r1' = bs' at h2
          cases h2 with
          | nil =>
              cases t1' with
              | nil => exact absurd rfl hne1
              | cons _ _ => simp at hbs
          | @space b rest _ hb _ =>
              cases t1' with
              | nil => exact absurd rfl hne1
              | cons c cs =>
                  have hc : c = b := (List.cons.inj hbs).1
                  subst hc
                  have hns := hsp1 c List.mem_cons_self
                  rw [hb] at hns; exact Bool.noConfusion hns
          | @tok t2' r2' toks2 hne2 hsp2 hj2 hc2 hr2 =>
              obtain ⟨rfl, rfl⟩ := math_tok_split_unique hne1 hne2 hbs hsp1 hj1 hc1 hsp2 hj2 hc2
              have hlt : r1'.length ≤ n := by
                cases t1' with
                | nil => exact absurd rfl hne1
                | cons _ _ => simp only [List.cons_append, List.length_cons, List.length_append] at hlen; omega
              exact congrArg (t1' :: ·) (ih r1' _ _ hlt hr1 hr2)

private theorem lexGo_acc_sound (left right : List Nat) :
    ∀ (rest cur : List Nat),
      (∀ b ∈ cur, isMathSpace b = false) →
      NoInternalCut left right cur.reverse →
      MathLexesTo left right (cur.reverse ++ rest) (lexGo left right cur rest)
  | [], cur, hsp, hjoin => by
      cases cur with
      | nil => simp [lexGo]; exact .nil
      | cons c cs =>
          simp only [lexGo, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          have hne : (c :: cs).reverse ≠ [] := by simp
          have hsp' : ∀ b ∈ (c :: cs).reverse, isMathSpace b = false := fun b hb =>
            hsp b (List.mem_reverse.mp hb)
          simpa using MathLexesTo.tok hne hsp' hjoin (fun _ _ hr => by cases hr) .nil
  | b :: rest, cur, hsp, hjoin => by
      unfold lexGo
      split
      · next hb =>
          cases cur with
          | nil =>
              simp only [List.reverse_nil, List.nil_append, List.isEmpty_nil, ↓reduceIte]
              exact .space hb (lexGo_acc_sound left right rest [] (by simp) .nil)
          | cons c cs =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
              have hne : (c :: cs).reverse ≠ [] := by simp
              have hsp' : ∀ x ∈ (c :: cs).reverse, isMathSpace x = false := fun x hx =>
                hsp x (List.mem_reverse.mp hx)
              have hcut : BoundaryCut left right (c :: cs).reverse (b :: rest) hne :=
                fun x _ hx => Or.inl (by cases hx; exact hb)
              exact .tok hne hsp' hjoin hcut
                (.space hb (lexGo_acc_sound left right rest [] (by simp) .nil))
      · next hnb =>
          have hbf : isMathSpace b = false := by cases h : isMathSpace b <;> simp_all
          cases cur with
          | nil =>
              simp only [List.reverse_nil, List.nil_append]
              have hrec := lexGo_acc_sound left right rest [b]
                (fun x hx => by simp at hx; subst hx; exact hbf) (.single b)
              simpa using hrec
          | cons last prev =>
              have hne : (last :: prev).reverse ≠ [] := by simp
              have hlast : (last :: prev).reverse.getLast hne = last := by simp
              dsimp only
              split
              · next hlr =>
                  have hsp' : ∀ x ∈ (last :: prev).reverse, isMathSpace x = false := fun x hx =>
                    hsp x (List.mem_reverse.mp hx)
                  have hcut : BoundaryCut left right (last :: prev).reverse (b :: rest) hne := by
                    intro x _ hx
                    cases hx
                    rw [hlast]
                    rcases Bool.or_eq_true_iff.mp hlr with hl | hr
                    · exact Or.inr (Or.inl hl)
                    · exact Or.inr (Or.inr hr)
                  have hrec := lexGo_acc_sound left right rest [b]
                    (fun x hx => by simp at hx; subst hx; exact hbf) (.single b)
                  exact .tok hne hsp' hjoin hcut (by simpa using hrec)
              · next hnlr =>
                  have hnl : left.contains last = false := by
                    cases hl : left.contains last <;> simp_all
                  have hnr : right.contains b = false := by
                    cases hr : right.contains b <;> simp_all
                  have hjoin' : NoInternalCut left right (b :: last :: prev).reverse := by
                    rw [List.reverse_cons]
                    exact noInternalCut_append_single hne hjoin (by rw [hlast]; exact hnl) hnr
                  have hsp' : ∀ x ∈ b :: last :: prev, isMathSpace x = false := by
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact hbf
                    · exact hsp x hx
                  have hrec := lexGo_acc_sound left right rest (b :: last :: prev) hsp' hjoin'
                  simpa [List.reverse_cons, List.append_assoc] using hrec

theorem lexGo_sound (left right bs : List Nat) :
    MathLexesTo left right bs (lexGo left right [] bs) := by
  simpa using lexGo_acc_sound left right bs [] (by simp) .nil

/-- **Stage 2 Math Lexer Soundness & Completeness:** `MathLexesTo` agrees identically with `Math.lexGo`. -/
theorem mathLexesTo_iff_lexGo (left right bs : List Nat) (toks : List (List Nat)) :
    MathLexesTo left right bs toks ↔ lexGo left right [] bs = toks := by
  constructor
  · intro h
    exact mathLexesTo_unique (lexGo_sound left right bs) h
  · intro h
    rw [← h]
    exact lexGo_sound left right bs

theorem mathTokens_eq_iff (left right : List Nat) (text : String) (toks : List String) :
    mathTokens left right text = toks ↔
      ∃ rawToks, MathLexesTo left right (bytesOf text) rawToks ∧ rawToks.map ofBytes = toks := by
  constructor
  · intro h
    exact ⟨lexGo left right [] (bytesOf text), lexGo_sound left right (bytesOf text), h⟩
  · rintro ⟨rawToks, hlex, rfl⟩
    unfold mathTokens
    rw [(mathLexesTo_iff_lexGo left right (bytesOf text) rawToks).mp hlex]

/-! ## Section 2: `Prec` Order, `lvl_injective`, Coercion Forest, and `EnvWF` -/

theorem prec_le_refl (p : Prec) : p.le p = true := by
  cases p <;> simp [Prec.le]

theorem prec_le_trans {a b c : Prec} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [Prec.le] at h1 h2 ⊢; omega

theorem prec_le_antisymm {a b : Prec} (h1 : a.le b = true) (h2 : b.le a = true) :
    a = b := by
  cases a <;> cases b <;> simp [Prec.le] at h1 h2 ⊢; omega

theorem prec_lt_iff (a b : Prec) : a.lt b = true ↔ a.le b = true ∧ a ≠ b := by
  simp [Prec.lt]

theorem prec_le_of_lt {a b : Prec} (h : a.lt b = true) : a.le b = true :=
  ((prec_lt_iff a b).mp h).1

theorem prec_lt_of_lt_of_le {a b c : Prec} (h1 : a.lt b = true) (h2 : b.le c = true) :
    a.lt c = true := by
  rw [prec_lt_iff] at h1 ⊢
  refine ⟨prec_le_trans h1.1 h2, fun heq => h1.2 (prec_le_antisymm h1.1 (heq ▸ h2))⟩

theorem prec_lt_of_le_of_lt {a b c : Prec} (h1 : a.le b = true) (h2 : b.lt c = true) :
    a.lt c = true := by
  rw [prec_lt_iff] at h2 ⊢
  refine ⟨prec_le_trans h1 h2.1, fun heq => h2.2 (prec_le_antisymm h2.1 (heq ▸ h1))⟩

theorem prec_num_lt_max (n : Nat) : Prec.lt (.num n) .max = true := by
  simp [Prec.lt, Prec.le]

theorem prec_num_le_iff (a b : Nat) : Prec.le (.num a) (.num b) = true ↔ a ≤ b := by
  simp [Prec.le]

theorem prec_num_lt_iff (a b : Nat) : Prec.lt (.num a) (.num b) = true ↔ a < b := by
  simp [Prec.lt, Prec.le]; omega

theorem prec_zero_le (p : Prec) : Prec.le (.num 0) p = true := by
  cases p <;> simp [Prec.le]

/-- Decimal inversion of `Nat.repr`, proving `Math.lvl` injective. -/
private def parseDecDigits (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => parseDecDigits (10 * acc + (c.toNat - 48)) cs

private theorem digitChar_val {d : Nat} (hd : d < 10) : (Nat.digitChar d).toNat - 48 = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

private theorem parseDecDigits_toDigitsCore :
    ∀ fuel n ds, n < fuel →
      parseDecDigits 0 (Nat.toDigitsCore 10 fuel n ds) = parseDecDigits n ds := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
      intro n ds h
      have hstep := Nat.toDigitsCore.eq_2 10 n ds fuel
      by_cases hdiv : n / 10 = 0
      · have h1 : Nat.toDigitsCore 10 (fuel + 1) n ds = (n % 10).digitChar :: ds := by
          rw [hstep]; simp only [hdiv, ↓reduceIte]
        have hlt : n < 10 := by omega
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hlt
        calc parseDecDigits 0 (Nat.toDigitsCore 10 (fuel + 1) n ds)
            = parseDecDigits 0 ((n % 10).digitChar :: ds) := congrArg (parseDecDigits 0) h1
          _ = parseDecDigits (10 * 0 + ((n % 10).digitChar.toNat - 48)) ds := rfl
          _ = parseDecDigits n ds := by rw [Nat.mul_zero, Nat.zero_add, hmod, digitChar_val hlt]
      · have h1 : Nat.toDigitsCore 10 (fuel + 1) n ds =
            Nat.toDigitsCore 10 fuel (n / 10) ((n % 10).digitChar :: ds) := by
          rw [hstep]; simp only [hdiv, ↓reduceIte]
        have hlt : n / 10 < fuel := by omega
        have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
        calc parseDecDigits 0 (Nat.toDigitsCore 10 (fuel + 1) n ds)
            = parseDecDigits 0 (Nat.toDigitsCore 10 fuel (n / 10) ((n % 10).digitChar :: ds)) :=
              congrArg (parseDecDigits 0) h1
          _ = parseDecDigits (n / 10) ((n % 10).digitChar :: ds) :=
              ih (n / 10) (Nat.digitChar (n % 10) :: ds) hlt
          _ = parseDecDigits (10 * (n / 10) + ((n % 10).digitChar.toNat - 48)) ds := rfl
          _ = parseDecDigits n ds := by rw [digitChar_val hmod, Nat.div_add_mod n 10]

theorem nat_repr_injective {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have hl : (Nat.toDigits 10 a) = (Nat.toDigits 10 b) := by
    have h' := congrArg String.toList h
    simpa [Nat.repr, String.toList_ofList] using h'
  have ha := parseDecDigits_toDigitsCore (a + 1) a [] (Nat.lt_succ_self a)
  have hb := parseDecDigits_toDigitsCore (b + 1) b [] (Nat.lt_succ_self b)
  change parseDecDigits 0 (Nat.toDigits 10 a) = a at ha
  change parseDecDigits 0 (Nat.toDigits 10 b) = b at hb
  rw [← ha, ← hb, hl]

private theorem toDigitsCore_all_digits :
    ∀ fuel n ds, (∀ c ∈ ds, c ≠ 'm') → ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, c ≠ 'm'
  | 0, _, ds, hds, c, hc => hds c hc
  | fuel + 1, n, ds, hds, c, hc => by
      have hdm : Nat.digitChar (n % 10) ≠ 'm' := by
        have hlt : n % 10 < 10 := Nat.mod_lt n (by omega)
        have hall : ∀ k < 10, Nat.digitChar k ≠ 'm' := by decide
        exact hall (n % 10) hlt
      unfold Nat.toDigitsCore at hc
      dsimp only at hc
      split at hc
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact hdm
        · exact hds c hc
      · exact toDigitsCore_all_digits fuel (n / 10) (Nat.digitChar (n % 10) :: ds)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hdm; exact hds x hx) c hc

theorem nat_repr_ne_max (n : Nat) : Nat.repr n ≠ "max" := by
  intro h
  have h' := congrArg String.toList h
  simp only [Nat.repr, String.toList_ofList] at h'
  have hm : 'm' ∈ Nat.toDigits 10 n := by rw [h']; decide
  exact toDigitsCore_all_digits (n + 1) n [] (by simp) 'm' hm rfl

theorem prec_name_injective {p1 p2 : Prec} (h : p1.name = p2.name) : p1 = p2 := by
  cases p1 with
  | max =>
      cases p2 with
      | max => rfl
      | num n => exact absurd h.symm (nat_repr_ne_max n)
  | num a =>
      cases p2 with
      | max => exact absurd h (nat_repr_ne_max a)
      | num b => exact congrArg Prec.num (nat_repr_injective h)

theorem lvl_injective {p1 p2 : Prec} (h : lvl p1 = lvl p2) : p1 = p2 := by
  unfold lvl at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  have hname : p1.name.toList = p2.name.toList := List.append_cancel_left h'
  exact prec_name_injective (String.ext hname)

/-! ### Coercion Forest (`CoePath`, `UndirWalk`, `CoeForest`, Uniqueness, Completeness) -/

/-- A directed coercion path from `a` to `b`, yielding the list of coercion term names. -/
inductive CoePath (cs : List Coercion) : String → String → List String → Prop where
  | nil (s : String) : CoePath cs s s []
  | cons {c : Coercion} {tgt : String} {rest : List String}
      (hc : c ∈ cs) (h : CoePath cs c.tgt tgt rest) :
      CoePath cs c.src tgt (c.term :: rest)

/-- One step along an indexed edge of `cs` (`fwd = true` traverses `src → tgt`, `false` `tgt → src`). -/
structure UndirStep where
  idx : Nat
  fwd : Bool
  deriving DecidableEq, Repr

def UndirStep.rev (s : UndirStep) : UndirStep := ⟨s.idx, !s.fwd⟩

def UndirStep.isBacktrack (s1 s2 : UndirStep) : Bool :=
  s1.idx == s2.idx && s1.fwd != s2.fwd

/-- An undirected walk in the indexed coercion multigraph `cs`. -/
inductive UndirWalk (cs : List Coercion) : String → String → List UndirStep → Prop where
  | nil (a : String) : UndirWalk cs a a []
  | fwd {i : Nat} {c : Coercion} {b : String} {rest : List UndirStep}
      (hi : cs[i]? = some c) (h : UndirWalk cs c.tgt b rest) :
      UndirWalk cs c.src b (⟨i, true⟩ :: rest)
  | bwd {i : Nat} {c : Coercion} {b : String} {rest : List UndirStep}
      (hi : cs[i]? = some c) (h : UndirWalk cs c.src b rest) :
      UndirWalk cs c.tgt b (⟨i, false⟩ :: rest)

/-- No immediate backtrack `(i, true)` followed by `(i, false)` or vice versa. -/
inductive ReducedWalk : List UndirStep → Prop where
  | nil : ReducedWalk []
  | single (s : UndirStep) : ReducedWalk [s]
  | cons {s1 s2 : UndirStep} {rest : List UndirStep}
      (hnb : UndirStep.isBacktrack s1 s2 = false) (h : ReducedWalk (s2 :: rest)) :
      ReducedWalk (s1 :: s2 :: rest)

/-- The coercion multigraph `cs` is an undirected forest (no non-empty reduced closed walk). -/
def CoeForest (cs : List Coercion) : Prop :=
  ∀ (a : String) (w : List UndirStep), w ≠ [] → ReducedWalk w → ¬ UndirWalk cs a a w

def UndirReach (cs : List Coercion) (a b : String) : Prop :=
  ∃ w, UndirWalk cs a b w

def DirReach (cs : List Coercion) (a b : String) : Prop :=
  ∃ p, CoePath cs a b p

theorem undirWalk_append {cs : List Coercion} {a b c : String} {w1 w2 : List UndirStep}
    (h1 : UndirWalk cs a b w1) (h2 : UndirWalk cs b c w2) : UndirWalk cs a c (w1 ++ w2) := by
  induction h1 with
  | nil _ => exact h2
  | fwd hi _ ih => exact .fwd hi (ih h2)
  | bwd hi _ ih => exact .bwd hi (ih h2)

theorem undirWalk_reverse {cs : List Coercion} {a b : String} {w : List UndirStep}
    (h : UndirWalk cs a b w) : UndirWalk cs b a (w.reverse.map UndirStep.rev) := by
  induction h with
  | nil a => exact .nil a
  | fwd hi _ ih =>
      simp only [List.reverse_cons, List.map_append, List.map_singleton, UndirStep.rev, Bool.not_true]
      exact undirWalk_append ih (.bwd hi (.nil _))
  | bwd hi _ ih =>
      simp only [List.reverse_cons, List.map_append, List.map_singleton, UndirStep.rev, Bool.not_false]
      exact undirWalk_append ih (.fwd hi (.nil _))

private theorem undirWalk_split {cs : List Coercion} {a c : String} {w1 w2 : List UndirStep}
    (h : UndirWalk cs a c (w1 ++ w2)) :
    ∃ b, UndirWalk cs a b w1 ∧ UndirWalk cs b c w2 := by
  induction w1 generalizing a with
  | nil => exact ⟨a, .nil a, h⟩
  | cons s rest ih =>
      simp only [List.cons_append] at h
      generalize hw : s :: (rest ++ w2) = w' at h
      cases h with
      | nil => cases hw
      | fwd hi hrest =>
          obtain ⟨rfl, htail⟩ := List.cons.inj hw
          subst htail
          obtain ⟨b, h1, h2⟩ := ih hrest
          exact ⟨b, .fwd hi h1, h2⟩
      | bwd hi hrest =>
          obtain ⟨rfl, htail⟩ := List.cons.inj hw
          subst htail
          obtain ⟨b, h1, h2⟩ := ih hrest
          exact ⟨b, .bwd hi h1, h2⟩

private theorem undirWalk_nil_inv {cs : List Coercion} {a b : String}
    (h : UndirWalk cs a b []) : a = b := by
  generalize hw : ([] : List UndirStep) = w at h
  cases h with
  | nil _ => rfl
  | fwd _ _ => cases hw
  | bwd _ _ => cases hw

private theorem undirWalk_fwd_inv {cs : List Coercion} {a b : String} {i : Nat} {rest : List UndirStep}
    (h : UndirWalk cs a b (⟨i, true⟩ :: rest)) :
    ∃ c, cs[i]? = some c ∧ a = c.src ∧ UndirWalk cs c.tgt b rest := by
  generalize hw : (⟨i, true⟩ :: rest) = w at h
  cases h with
  | nil _ => cases hw
  | @fwd i' c _ r' hi hrest =>
      obtain ⟨hs, hr⟩ := List.cons.inj hw
      have hi' : i' = i := (congrArg UndirStep.idx hs).symm
      subst hi'; subst hr
      exact ⟨c, hi, rfl, hrest⟩
  | @bwd _ _ _ _ _ _ =>
      have hs := (List.cons.inj hw).1
      exact Bool.noConfusion (congrArg UndirStep.fwd hs)

private theorem undirWalk_bwd_inv {cs : List Coercion} {a b : String} {i : Nat} {rest : List UndirStep}
    (h : UndirWalk cs a b (⟨i, false⟩ :: rest)) :
    ∃ c, cs[i]? = some c ∧ a = c.tgt ∧ UndirWalk cs c.src b rest := by
  generalize hw : (⟨i, false⟩ :: rest) = w at h
  cases h with
  | nil _ => cases hw
  | @fwd _ _ _ _ _ _ =>
      have hs := (List.cons.inj hw).1
      exact Bool.noConfusion (congrArg UndirStep.fwd hs)
  | @bwd i' c _ r' hi hrest =>
      obtain ⟨hs, hr⟩ := List.cons.inj hw
      have hi' : i' = i := (congrArg UndirStep.idx hs).symm
      subst hi'; subst hr
      exact ⟨c, hi, rfl, hrest⟩

private theorem undirWalk_target_unique {cs : List Coercion} {u v1 v2 : String} {p : List UndirStep}
    (hp1 : UndirWalk cs u v1 p) (hp2 : UndirWalk cs u v2 p) : v1 = v2 := by
  induction hp1 generalizing v2 with
  | nil _ => exact undirWalk_nil_inv hp2
  | @fwd i c _ _ hi1 _ ih =>
      obtain ⟨c2, hi2, _, hr2⟩ := undirWalk_fwd_inv hp2
      rw [hi1] at hi2; cases Option.some.inj hi2
      exact ih hr2
  | @bwd i c _ _ hi1 _ ih =>
      obtain ⟨c2, hi2, _, hr2⟩ := undirWalk_bwd_inv hp2
      rw [hi1] at hi2; cases Option.some.inj hi2
      exact ih hr2

private theorem undirWalk_single_src_unique {cs : List Coercion} {a1 a2 b : String} {s : UndirStep}
    (h1 : UndirWalk cs a1 b [s]) (h2 : UndirWalk cs a2 b [s]) : a1 = a2 := by
  rcases s with ⟨i, dir⟩
  cases dir with
  | true =>
      obtain ⟨c1, hi1, ha1, _⟩ := undirWalk_fwd_inv h1
      obtain ⟨c2, hi2, ha2, _⟩ := undirWalk_fwd_inv h2
      rw [hi1] at hi2; cases Option.some.inj hi2
      exact ha1.trans ha2.symm
  | false =>
      obtain ⟨c1, hi1, ha1, _⟩ := undirWalk_bwd_inv h1
      obtain ⟨c2, hi2, ha2, _⟩ := undirWalk_bwd_inv h2
      rw [hi1] at hi2; cases Option.some.inj hi2
      exact ha1.trans ha2.symm

private theorem reducedWalk_tail {s : UndirStep} {rest : List UndirStep}
    (h : ReducedWalk (s :: rest)) : ReducedWalk rest := by
  cases h with
  | single _ => exact .nil
  | cons _ hr => exact hr

private theorem reducedWalk_append_left {w1 w2 : List UndirStep}
    (h : ReducedWalk (w1 ++ w2)) : ReducedWalk w1 := by
  induction w1 with
  | nil => exact .nil
  | cons s rest ih =>
      cases rest with
      | nil => exact .single s
      | cons s2 tl =>
          simp only [List.cons_append] at h
          cases h with
          | cons hnb hr => exact .cons hnb (ih hr)

private theorem reducedWalk_append_right {w1 w2 : List UndirStep}
    (h : ReducedWalk (w1 ++ w2)) : ReducedWalk w2 := by
  induction w1 with
  | nil => exact h
  | cons _ rest ih => exact ih (reducedWalk_tail h)

private theorem reducedWalk_append {u v : List UndirStep}
    (hu : ReducedWalk u) (hv : ReducedWalk v)
    (hjoin : ∀ x y, u.getLast? = some x → v.head? = some y → UndirStep.isBacktrack x y = false) :
    ReducedWalk (u ++ v) := by
  induction hu with
  | nil => exact hv
  | single s =>
      cases hv with
      | nil => exact .single s
      | single t => exact .cons (hjoin s t rfl rfl) (.single t)
      | cons hnb hr => exact .cons (hjoin s _ rfl rfl) (.cons hnb hr)
  | cons hnb _ ih =>
      refine .cons hnb (ih (fun x y hx hy => hjoin x y ?_ hy))
      simpa using hx

private theorem reducedWalk_reverse {w : List UndirStep} (h : ReducedWalk w) :
    ReducedWalk (w.reverse.map UndirStep.rev) := by
  induction h with
  | nil => exact .nil
  | single s => exact .single s.rev
  | @cons s1 s2 rest hnb _ ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton]
      refine reducedWalk_append ih (.single s1.rev) (fun x y hx hy => ?_)
      have hlast : ((s2 :: rest).reverse.map UndirStep.rev).getLast? = some s2.rev := by simp
      rw [hlast] at hx
      cases Option.some.inj hx; cases Option.some.inj hy
      rcases s1 with ⟨i1, f1⟩; rcases s2 with ⟨i2, f2⟩
      cases f1 <;> cases f2 <;> simp [UndirStep.rev, UndirStep.isBacktrack] at hnb ⊢ <;> omega

private theorem isBacktrack_rev_false_of_ne {x y : UndirStep} (hne : x ≠ y) :
    UndirStep.isBacktrack x y.rev = false := by
  rcases x with ⟨i1, f1⟩; rcases y with ⟨i2, f2⟩
  cases h : UndirStep.isBacktrack ⟨i1, f1⟩ (UndirStep.rev ⟨i2, f2⟩) with
  | false => rfl
  | true =>
      exfalso; apply hne
      cases f1 <;> cases f2 <;> simp [UndirStep.rev, UndirStep.isBacktrack] at h
      · exact congrArg (UndirStep.mk · false) h
      · exact congrArg (UndirStep.mk · true) h

/-- **Forest Unique-Walk Theorem:** in an undirected coercion forest, there is at most one
reduced undirected walk between any two sorts `a` and `b`. -/
theorem undirWalk_unique {cs : List Coercion} (hf : CoeForest cs)
    {a b : String} {w1 w2 : List UndirStep}
    (hw1 : UndirWalk cs a b w1) (hw2 : UndirWalk cs a b w2)
    (hr1 : ReducedWalk w1) (hr2 : ReducedWalk w2) : w1 = w2 := by
  suffices key : ∀ (n : Nat) (b : String) (w1 w2 : List UndirStep),
      w1.length + w2.length ≤ n →
      UndirWalk cs a b w1 → UndirWalk cs a b w2 →
      ReducedWalk w1 → ReducedWalk w2 → w1 = w2 from
    key (w1.length + w2.length) b w1 w2 (Nat.le_refl _) hw1 hw2 hr1 hr2
  intro n
  induction n with
  | zero =>
      intro b w1 w2 hlen _ _ _ _
      have h1 : w1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : w2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact h1.trans h2.symm
  | succ n ih =>
      intro b w1 w2 hlen hw1 hw2 hr1 hr2
      cases w1 with
      | nil =>
          cases hw1
          cases w2 with
          | nil => rfl
          | cons s r => exact absurd hw2 (hf a (s :: r) (List.cons_ne_nil _ _) hr2)
      | cons s1 r1 =>
          cases w2 with
          | nil =>
              cases hw2
              exact absurd hw1 (hf a (s1 :: r1) (List.cons_ne_nil _ _) hr1)
          | cons s2 r2 =>
              have hne1 : s1 :: r1 ≠ [] := List.cons_ne_nil _ _
              have hne2 : s2 :: r2 ≠ [] := List.cons_ne_nil _ _
              have hp1 : s1 :: r1 = (s1 :: r1).dropLast ++ [(s1 :: r1).getLast hne1] :=
                (List.dropLast_append_getLast hne1).symm
              have hp2 : s2 :: r2 = (s2 :: r2).dropLast ++ [(s2 :: r2).getLast hne2] :=
                (List.dropLast_append_getLast hne2).symm
              set p1 := (s1 :: r1).dropLast
              set x1 := (s1 :: r1).getLast hne1
              set p2 := (s2 :: r2).dropLast
              set x2 := (s2 :: r2).getLast hne2
              by_cases hx : x1 = x2
              · rw [hp1] at hw1 hr1
                rw [hp2, ← hx] at hw2 hr2
                obtain ⟨m1, hm1p, hm1x⟩ := undirWalk_split hw1
                obtain ⟨m2, hm2p, hm2x⟩ := undirWalk_split hw2
                have hm : m1 = m2 := undirWalk_single_src_unique hm1x hm2x
                subst hm
                have hlt : p1.length + p2.length ≤ n := by
                  have h1 : p1.length + 1 = (s1 :: r1).length := by simp [p1]
                  have h2 : p2.length + 1 = (s2 :: r2).length := by simp [p2]
                  omega
                have hpeq := ih m1 p1 p2 hlt hm1p hm2p
                  (reducedWalk_append_left hr1) (reducedWalk_append_left hr2)
                rw [hp1, hp2, hpeq, hx]
              · have hclosed : UndirWalk cs a a ((s1 :: r1) ++ (s2 :: r2).reverse.map UndirStep.rev) :=
                  undirWalk_append hw1 (undirWalk_reverse hw2)
                have hred : ReducedWalk ((s1 :: r1) ++ (s2 :: r2).reverse.map UndirStep.rev) := by
                  refine reducedWalk_append hr1 (reducedWalk_reverse hr2) (fun u v hu hv => ?_)
                  have hu' : u = x1 := by
                    have hgl : (s1 :: r1).getLast? = some x1 := List.getLast?_eq_some_getLast hne1
                    rw [hgl] at hu; exact (Option.some.inj hu).symm
                  have hv' : v = x2.rev := by
                    have hhd : ((s2 :: r2).reverse.map UndirStep.rev).head? = some x2.rev := by
                      rw [hp2]; simp [x2]
                    rw [hhd] at hv; exact (Option.some.inj hv).symm
                  subst hu'; subst hv'
                  exact isBacktrack_rev_false_of_ne hx
                exact absurd hclosed (hf a _ (by simp) hred)

private theorem coePath_to_undirWalk {cs : List Coercion} {a b : String} {p : List String}
    (h : CoePath cs a b p) :
    ∃ w, UndirWalk cs a b w ∧ (∀ s ∈ w, s.fwd = true) ∧
      w.map (fun s => (cs[s.idx]?.map Coercion.term).getD "") = p := by
  induction h with
  | nil s => exact ⟨[], .nil s, by simp, rfl⟩
  | @cons c tgt rest hc _ ih =>
      obtain ⟨w, hw, hfwd, hmap⟩ := ih
      obtain ⟨i, hi, hic⟩ := List.getElem_of_mem hc
      have hget : cs[i]? = some c := by rw [List.getElem?_eq_getElem hi, hic]
      refine ⟨⟨i, true⟩ :: w, .fwd hget hw, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · exact hfwd s hs
      · simp [hget, hmap]

private theorem reducedWalk_of_all_fwd {w : List UndirStep} (h : ∀ s ∈ w, s.fwd = true) :
    ReducedWalk w := by
  induction w with
  | nil => exact .nil
  | cons s rest ih =>
      cases rest with
      | nil => exact .single s
      | cons s2 tl =>
          have h1 : s.fwd = true := h s List.mem_cons_self
          have h2 : s2.fwd = true := h s2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hnb : UndirStep.isBacktrack s s2 = false := by
            simp [UndirStep.isBacktrack, h1, h2]
          exact .cons hnb (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- **Coercion Forest Directed-Path Uniqueness:** in an undirected coercion forest, there is
at most one directed coercion path between any two sorts `a` and `b`. -/
theorem coePath_unique {cs : List Coercion} (hf : CoeForest cs)
    {a b : String} {p1 p2 : List String}
    (h1 : CoePath cs a b p1) (h2 : CoePath cs a b p2) : p1 = p2 := by
  obtain ⟨w1, hw1, hf1, hm1⟩ := coePath_to_undirWalk h1
  obtain ⟨w2, hw2, hf2, hm2⟩ := coePath_to_undirWalk h2
  have heq : w1 = w2 := undirWalk_unique hf hw1 hw2
    (reducedWalk_of_all_fwd hf1) (reducedWalk_of_all_fwd hf2)
  rw [← hm1, ← hm2, heq]

/-- Every edge in a reduced walk of a forest is distinct, so every reduced walk has length `≤ cs.length`. -/
private theorem undirWalk_indices_nodup_of_forest {cs : List Coercion} (hf : CoeForest cs)
    {a b : String} {w : List UndirStep}
    (hw : UndirWalk cs a b w) (hr : ReducedWalk w) : (w.map UndirStep.idx).Nodup := by
  induction hw with
  | nil _ => exact List.nodup_nil
  | @fwd i c b rest hi hrest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih (reducedWalk_tail hr)⟩
      rintro ⟨s, hs, hsi⟩
      -- Split rest at s: rest = pre ++ s :: suf
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hs
      obtain ⟨mid, hpre, hsuf⟩ := undirWalk_split hrest
      rcases s with ⟨idx, dir⟩
      simp only at hsi; subst idx
      cases dir with
      | true =>
          obtain ⟨c2, his, hmid, _⟩ := undirWalk_fwd_inv hsuf
          rw [hi] at his; cases Option.some.inj his
          subst hmid
          have hcl : UndirWalk cs c.src c.src (⟨i, true⟩ :: pre) := .fwd hi hpre
          have hred : ReducedWalk (⟨i, true⟩ :: pre) :=
            reducedWalk_append_left (w1 := ⟨i, true⟩ :: pre) (w2 := ⟨i, true⟩ :: suf) (by simpa using hr)
          exact hf c.src _ (List.cons_ne_nil _ _) hred hcl
      | false =>
          obtain ⟨c2, his, hmid, _⟩ := undirWalk_bwd_inv hsuf
          rw [hi] at his; cases Option.some.inj his
          subst hmid
          cases pre with
          | nil =>
              cases hr with
              | cons hnb _ => simp [UndirStep.isBacktrack] at hnb
          | cons t tl =>
              have hred : ReducedWalk (t :: tl) :=
                reducedWalk_append_left (w1 := t :: tl) (w2 := ⟨i, false⟩ :: suf)
                  (reducedWalk_tail (by simpa using hr))
              exact hf c.tgt _ (List.cons_ne_nil _ _) hred hpre
  | @bwd i c b rest hi hrest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih (reducedWalk_tail hr)⟩
      rintro ⟨s, hs, hsi⟩
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hs
      obtain ⟨mid, hpre, hsuf⟩ := undirWalk_split hrest
      rcases s with ⟨idx, dir⟩
      simp only at hsi; subst idx
      cases dir with
      | false =>
          obtain ⟨c2, his, hmid, _⟩ := undirWalk_bwd_inv hsuf
          rw [hi] at his; cases Option.some.inj his
          subst hmid
          have hcl : UndirWalk cs c.tgt c.tgt (⟨i, false⟩ :: pre) := .bwd hi hpre
          have hred : ReducedWalk (⟨i, false⟩ :: pre) :=
            reducedWalk_append_left (w1 := ⟨i, false⟩ :: pre) (w2 := ⟨i, false⟩ :: suf) (by simpa using hr)
          exact hf c.tgt _ (List.cons_ne_nil _ _) hred hcl
      | true =>
          obtain ⟨c2, his, hmid, _⟩ := undirWalk_fwd_inv hsuf
          rw [hi] at his; cases Option.some.inj his
          subst hmid
          cases pre with
          | nil =>
              cases hr with
              | cons hnb _ => simp [UndirStep.isBacktrack] at hnb
          | cons t tl =>
              have hred : ReducedWalk (t :: tl) :=
                reducedWalk_append_left (w1 := t :: tl) (w2 := ⟨i, true⟩ :: suf)
                  (reducedWalk_tail (by simpa using hr))
              exact hf c.src _ (List.cons_ne_nil _ _) hred hpre

private theorem undirWalk_idx_lt {cs : List Coercion} {a b : String} {w : List UndirStep}
    (hw : UndirWalk cs a b w) : ∀ s ∈ w, s.idx < cs.length := by
  induction hw with
  | nil _ => simp
  | @fwd i c b rest hi _ ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
      · exact ih s hs
  | @bwd i c b rest hi _ ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
      · exact ih s hs

private theorem nodup_lt_length_le :
    ∀ (xs : List Nat) (m : Nat), xs.Nodup → (∀ x ∈ xs, x < m) → xs.length ≤ m := by
  intro xs m hnd hlt
  have hsub : xs ⊆ List.range m := fun x hx => List.mem_range.mpr (hlt x hx)
  -- Elementary counting via Finset.card_le_card:
  have hcard : xs.toFinset.card ≤ (List.range m).toFinset.card :=
    Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
  exact hcard

theorem coePath_length_le_of_forest {cs : List Coercion} (hf : CoeForest cs)
    {a b : String} {p : List String} (h : CoePath cs a b p) : p.length ≤ cs.length := by
  obtain ⟨w, hw, hfwd, hmap⟩ := coePath_to_undirWalk h
  have hnd := undirWalk_indices_nodup_of_forest hf hw (reducedWalk_of_all_fwd hfwd)
  have hlt : ∀ i ∈ w.map UndirStep.idx, i < cs.length := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
    exact undirWalk_idx_lt hw s hs
  have hle := nodup_lt_length_le (w.map UndirStep.idx) cs.length hnd hlt
  rw [← hmap, List.length_map]
  simpa using hle

theorem coePath_sound {cs : List Coercion} :
    ∀ fuel a b p, coePath cs fuel a b = some p → CoePath cs a b p
  | 0, a, b, p, h => by
      unfold coePath at h
      split at h
      · next hab =>
          have heq : a = b := beq_iff_eq.mp hab; subst heq
          cases Option.some.inj h; exact .nil a
      · cases h
  | fuel + 1, a, b, p, h => by
      unfold coePath at h
      split at h
      · next hab =>
          have heq : a = b := beq_iff_eq.mp hab; subst heq
          cases Option.some.inj h; exact .nil a
      · next hne =>
          obtain ⟨c, hc, hsome⟩ := List.exists_of_findSome?_eq_some h
          split at hsome
          · next hsrc =>
              have ha : c.src = a := beq_iff_eq.mp hsrc; subst ha
              cases hrec : coePath cs fuel c.tgt b with
              | none => simp [hrec] at hsome
              | some rest =>
                  simp only [hrec, Option.map_some, Option.some.injEq] at hsome
                  subst hsome
                  exact .cons hc (coePath_sound fuel c.tgt b rest hrec)
          · cases hsome

private theorem isSome_findSome?_of_mem {α β : Type} {f : α → Option β} {xs : List α} {x : α}
    (hx : x ∈ xs) (hf : (f x).isSome = true) : (xs.findSome? f).isSome = true := by
  induction xs with
  | nil => cases hx
  | cons hd tl ih =>
      unfold List.findSome?
      cases hhd : f hd with
      | some _ => rfl
      | none =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [hhd] at hf
          · exact ih hx'

theorem coePath_complete {cs : List Coercion} {a b : String} {p : List String}
    (h : CoePath cs a b p) : ∀ fuel, p.length ≤ fuel → (coePath cs fuel a b).isSome = true := by
  induction h with
  | nil s =>
      intro fuel _
      cases fuel <;> simp [coePath]
  | @cons c tgt rest hc _ ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          unfold coePath
          by_cases heq : (c.src == tgt) = true
          · simp [heq]
          · simp only [heq]
            have hrec := ih fuel (by simp at hlen; omega)
            cases hsub : coePath cs fuel c.tgt tgt with
            | none => simp [hsub] at hrec
            | some q =>
                exact isSome_findSome?_of_mem hc (by simp [hsub])

/-- **Coercion Search Equivalence:** in a coercion forest, `coePath cs cs.length a b = some p`
holds if and only if `CoePath cs a b p`. -/
theorem coePath_eq_some_iff {cs : List Coercion} (hf : CoeForest cs) (a b : String) (p : List String) :
    coePath cs cs.length a b = some p ↔ CoePath cs a b p := by
  constructor
  · exact coePath_sound cs.length a b p
  · intro h
    have hsome := coePath_complete h cs.length (coePath_length_le_of_forest hf h)
    cases hres : coePath cs cs.length a b with
    | none => simp [hres] at hsome
    | some p' =>
        have hp' := coePath_sound cs.length a b p' hres
        rw [coePath_unique hf hp' h]

/-- Completeness of `connected` for undirected walks via shortest-walk vertex simplicity. -/
private inductive SimpleWalk (cs : List Coercion) : List String → String → String → Nat → Prop where
  | nil (seen : List String) (a : String) : SimpleWalk cs seen a a 0
  | step {seen : List String} {a mid b : String} {k : Nat}
      (hedge : ∃ c ∈ cs, (c.src = a ∧ c.tgt = mid) ∨ (c.tgt = a ∧ c.src = mid))
      (hnot : mid ∉ seen)
      (hrest : SimpleWalk cs (a :: seen) mid b k) :
      SimpleWalk cs seen a b (k + 1)

private theorem connected_of_simpleWalk {cs : List Coercion} {seen : List String} {a b : String} {k : Nat}
    (h : SimpleWalk cs seen a b k) : ∀ fuel, k ≤ fuel → connected cs fuel seen a b = true := by
  induction h with
  | nil seen a =>
      intro fuel _
      cases fuel <;> simp [connected]
  | @step seen a mid b k hedge hnot _ ih =>
      intro fuel hlen
      cases fuel with
      | zero => omega
      | succ fuel =>
          unfold connected
          simp only [Bool.or_eq_true, List.any_eq_true]
          right
          obtain ⟨c, hc, hdir⟩ := hedge
          refine ⟨c, hc, ?_⟩
          have hmid : (!seen.contains mid) = true := by
            cases hcontains : seen.contains mid with
            | false => rfl
            | true => exact absurd (List.mem_of_elem_eq_true hcontains) hnot
          have hrec := ih fuel (by omega)
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by simp [hnot, hrec])
          · exact Or.inr (by simp [hnot, hrec])

private theorem exists_simpleWalk_avoiding {cs : List Coercion} :
    ∀ (n : Nat) (a b : String) (w : List UndirStep),
      w.length ≤ n →
      UndirWalk cs a b w →
      ∀ (seen : List String),
        (∀ u pre suf, w = pre ++ suf → pre ≠ [] → UndirWalk cs a u pre → u ∉ seen) →
        ∃ k, k ≤ w.length ∧ SimpleWalk cs seen a b k := by
  intro n
  induction n with
  | zero =>
      intro a b w hlen hw seen _
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; cases hw
      exact ⟨0, Nat.le_refl _, .nil seen a⟩
  | succ n ih =>
      intro a b w hlen hw seen havoid
      by_cases hab : a = b
      · subst hab; exact ⟨0, Nat.zero_le _, .nil seen a⟩
      · -- Check if `a` is revisited later in `w`; if so, shortcut from the last visit to `a`!
        cases hw with
        | nil _ => exact absurd rfl hab
        | @fwd i c _ rest hi hrest =>
            -- Either `a` (`c.src`) is revisited in `hrest`, or not
            by_cases hrev : ∃ pre suf, rest = pre ++ suf ∧ UndirWalk cs c.tgt c.src pre
            · obtain ⟨pre, suf, rfl, hpre⟩ := hrev
              obtain ⟨m, hpre', hsuf⟩ := undirWalk_split hrest
              have hm : m = c.src := undirWalk_target_unique hpre' hpre
              subst hm
              have hlt : suf.length ≤ n := by simp at hlen; omega
              obtain ⟨k, hkle, hsw⟩ := ih c.src b suf hlt hsuf seen (fun u p1 p2 hp12 hne hp1 => by
                apply havoid u (⟨i, true⟩ :: pre ++ p1) p2 (by simp [hp12, List.append_assoc]) (List.cons_ne_nil _ _)
                exact .fwd hi (undirWalk_append hpre hp1))
              exact ⟨k, by simp; omega, hsw⟩
            · -- `c.src` is NEVER visited in `rest` (not even at the start `c.tgt`!)
              have hnot_tgt : c.tgt ∉ seen :=
                havoid c.tgt [⟨i, true⟩] rest rfl (List.cons_ne_nil _ _) (.fwd hi (.nil _))
              have hmem : c ∈ cs := by
                have hlt : i < cs.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
                rw [List.getElem?_eq_getElem hlt] at hi
                cases Option.some.inj hi; exact List.getElem_mem hlt
              have hlt : rest.length ≤ n := by simp at hlen; omega
              obtain ⟨k, hkle, hsw⟩ := ih c.tgt b rest hlt hrest (c.src :: seen) (fun u p1 p2 hp12 hne hp1 => by
                intro hmem'
                rcases List.mem_cons.mp hmem' with rfl | hseen
                · exact hrev ⟨p1, p2, hp12, hp1⟩
                · exact havoid u (⟨i, true⟩ :: p1) p2 (by simp [hp12]) (List.cons_ne_nil _ _) (.fwd hi hp1) hseen)
              exact ⟨k + 1, by simp; omega, .step ⟨c, hmem, Or.inl ⟨rfl, rfl⟩⟩ hnot_tgt hsw⟩
        | @bwd i c _ rest hi hrest =>
            by_cases hrev : ∃ pre suf, rest = pre ++ suf ∧ UndirWalk cs c.src c.tgt pre
            · obtain ⟨pre, suf, rfl, hpre⟩ := hrev
              obtain ⟨m, hpre', hsuf⟩ := undirWalk_split hrest
              have hm : m = c.tgt := undirWalk_target_unique hpre' hpre
              subst hm
              have hlt : suf.length ≤ n := by simp at hlen; omega
              obtain ⟨k, hkle, hsw⟩ := ih c.tgt b suf hlt hsuf seen (fun u p1 p2 hp12 hne hp1 => by
                apply havoid u (⟨i, false⟩ :: pre ++ p1) p2 (by simp [hp12, List.append_assoc]) (List.cons_ne_nil _ _)
                exact .bwd hi (undirWalk_append hpre hp1))
              exact ⟨k, by simp; omega, hsw⟩
            · have hnot_src : c.src ∉ seen :=
                havoid c.src [⟨i, false⟩] rest rfl (List.cons_ne_nil _ _) (.bwd hi (.nil _))
              have hmem : c ∈ cs := by
                have hlt : i < cs.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
                rw [List.getElem?_eq_getElem hlt] at hi
                cases Option.some.inj hi; exact List.getElem_mem hlt
              have hlt : rest.length ≤ n := by simp at hlen; omega
              obtain ⟨k, hkle, hsw⟩ := ih c.src b rest hlt hrest (c.tgt :: seen) (fun u p1 p2 hp12 hne hp1 => by
                intro hmem'
                rcases List.mem_cons.mp hmem' with rfl | hseen
                · exact hrev ⟨p1, p2, hp12, hp1⟩
                · exact havoid u (⟨i, false⟩ :: p1) p2 (by simp [hp12]) (List.cons_ne_nil _ _) (.bwd hi hp1) hseen)
              exact ⟨k + 1, by simp; omega, .step ⟨c, hmem, Or.inr ⟨rfl, rfl⟩⟩ hnot_src hsw⟩

/-- Every undirected walk can be shortened to one of length `≤ cs.length` (when `cs` is a forest,
or simply by removing any cycle on a repeated edge). -/
private theorem simple_undirWalk_of_walk {cs : List Coercion} {a b : String} {w : List UndirStep}
    (hw : UndirWalk cs a b w) : ∃ w', UndirWalk cs a b w' ∧ w'.length ≤ cs.length := by
  -- Well-founded induction on w.length: if w.length > cs.length, some edge index repeats -> shortcut!
  suffices key : ∀ n (w : List UndirStep), w.length ≤ n → UndirWalk cs a b w →
      ∃ w', UndirWalk cs a b w' ∧ w'.length ≤ cs.length from
    key w.length w (Nat.le_refl _) hw
  intro n
  induction n with
  | zero =>
      intro w hlen hw
      have h0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0; exact ⟨[], hw, Nat.zero_le _⟩
  | succ n ih =>
      intro w hlen hw
      by_cases hle : w.length ≤ cs.length
      · exact ⟨w, hw, hle⟩
      · -- Since w.length > cs.length and every index < cs.length, w.map idx is NOT nodup!
        have hnotnd : ¬ (w.map UndirStep.idx).Nodup := by
          intro hnd
          have hlt : ∀ x ∈ w.map UndirStep.idx, x < cs.length := by
            intro x hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact undirWalk_idx_lt hw s hs
          have h := nodup_lt_length_le (w.map UndirStep.idx) cs.length hnd hlt
          rw [List.length_map] at h; omega
        -- Find a repeated index in w!
        have hexDup : ∀ (l : List UndirStep), ¬ (l.map UndirStep.idx).Nodup →
            ∃ p1 s1 p2 s2 p3, l = p1 ++ s1 :: (p2 ++ s2 :: p3) ∧ s1.idx = s2.idx := by
          intro l
          induction l with
          | nil => intro h; exact absurd List.nodup_nil h
          | cons hd tl ihl =>
              intro hnd
              simp only [List.map_cons, List.nodup_cons, not_and] at hnd
              by_cases hmem : hd.idx ∈ tl.map UndirStep.idx
              · obtain ⟨s2, hs2, heq⟩ := List.mem_map.mp hmem
                obtain ⟨p2, p3, rfl⟩ := List.append_of_mem hs2
                exact ⟨[], hd, p2, s2, p3, rfl, heq.symm⟩
              · obtain ⟨p1, s1, p2, s2, p3, rfl, heq⟩ := ihl (hnd hmem)
                exact ⟨hd :: p1, s1, p2, s2, p3, rfl, heq⟩
        obtain ⟨p1, s1, p2, s2, p3, rfl, hidx⟩ := hexDup w hnotnd
        -- Split hw at p1, s1, p2, s2, p3
        obtain ⟨u1, hp1, hrest1⟩ := undirWalk_split hw
        obtain ⟨v1, hs1, hrest2⟩ := undirWalk_split (w1 := [s1]) (w2 := p2 ++ s2 :: p3) hrest1
        obtain ⟨u2, hp2, hrest3⟩ := undirWalk_split hrest2
        obtain ⟨v2, hs2, hp3⟩ := undirWalk_split (w1 := [s2]) (w2 := p3) hrest3
        rcases s1 with ⟨i1, f1⟩; rcases s2 with ⟨i2, f2⟩
        simp only at hidx; subst i2
        cases f1 <;> cases f2
        · -- both bwd: u1 = c.tgt = u2, so p1 ++ s2 :: p3 shortcuts!
          obtain ⟨c1, hi1, hu1, _⟩ := undirWalk_bwd_inv hs1
          obtain ⟨c2, hi2, _, hnil2⟩ := undirWalk_bwd_inv hs2
          rw [hi1] at hi2; cases Option.some.inj hi2
          have hv2 : c1.src = v2 := undirWalk_nil_inv hnil2
          subst hu1; subst hv2
          have hw' := undirWalk_append hp1 (.bwd hi1 hp3)
          exact ih _ (by simp at hlen ⊢; omega) hw'
        · -- bwd then fwd: u1 = c.tgt = v2, so p1 ++ p3 shortcuts!
          obtain ⟨c1, hi1, hu1, _⟩ := undirWalk_bwd_inv hs1
          obtain ⟨c2, hi2, _, hnil2⟩ := undirWalk_fwd_inv hs2
          rw [hi1] at hi2; cases Option.some.inj hi2
          have hv2 : c1.tgt = v2 := undirWalk_nil_inv hnil2
          subst hu1; subst hv2
          have hw' := undirWalk_append hp1 hp3
          exact ih _ (by simp at hlen ⊢; omega) hw'
        · -- fwd then bwd: u1 = c.src = v2, so p1 ++ p3 shortcuts!
          obtain ⟨c1, hi1, hu1, _⟩ := undirWalk_fwd_inv hs1
          obtain ⟨c2, hi2, _, hnil2⟩ := undirWalk_bwd_inv hs2
          rw [hi1] at hi2; cases Option.some.inj hi2
          have hv2 : c1.src = v2 := undirWalk_nil_inv hnil2
          subst hu1; subst hv2
          have hw' := undirWalk_append hp1 hp3
          exact ih _ (by simp at hlen ⊢; omega) hw'
        · -- both fwd: u1 = c.src = u2, so p1 ++ s2 :: p3 shortcuts!
          obtain ⟨c1, hi1, hu1, _⟩ := undirWalk_fwd_inv hs1
          obtain ⟨c2, hi2, _, hnil2⟩ := undirWalk_fwd_inv hs2
          rw [hi1] at hi2; cases Option.some.inj hi2
          have hv2 : c1.tgt = v2 := undirWalk_nil_inv hnil2
          subst hu1; subst hv2
          have hw' := undirWalk_append hp1 (.fwd hi1 hp3)
          exact ih _ (by simp at hlen ⊢; omega) hw'

/-- **Connected Completeness:** if `a` and `b` are connected by any undirected walk in `cs`,
then `connected cs (cs.length + 1) [] a b = true`. -/
theorem connected_of_undirWalk {cs : List Coercion} {a b : String} {w : List UndirStep}
    (hw : UndirWalk cs a b w) : connected cs (cs.length + 1) [] a b = true := by
  obtain ⟨w', hw', hle⟩ := simple_undirWalk_of_walk hw
  obtain ⟨k, hkle, hsw⟩ := exists_simpleWalk_avoiding w'.length a b w' (Nat.le_refl _) hw' [] (by simp)
  exact connected_of_simpleWalk hsw (cs.length + 1) (by omega)

/-- **Forest Extension Theorem:** adding edge `⟨f, a, b⟩` between two disconnected sorts of a
coercion forest yields a coercion forest. -/
theorem coeForest_add {cs : List Coercion} {f a b : String}
    (hf : CoeForest cs) (hdisj : ¬ UndirReach cs a b) :
    CoeForest (cs ++ [⟨f, a, b⟩]) := by
  have hwalk_lt : ∀ {u v : String} {w : List UndirStep},
      UndirWalk (cs ++ [⟨f, a, b⟩]) u v w → (∀ s ∈ w, s.idx < cs.length) → UndirWalk cs u v w := by
    intro u v w hw
    induction hw with
    | nil x => intro _; exact .nil x
    | @fwd i c tgt rest hi _ ih =>
        intro hall
        have hilt : i < cs.length := hall ⟨i, true⟩ List.mem_cons_self
        rw [List.getElem?_append_left hilt] at hi
        exact .fwd hi (ih (fun s hs => hall s (List.mem_cons_of_mem _ hs)))
    | @bwd i c tgt rest hi _ ih =>
        intro hall
        have hilt : i < cs.length := hall ⟨i, false⟩ List.mem_cons_self
        rw [List.getElem?_append_left hilt] at hi
        exact .bwd hi (ih (fun s hs => hall s (List.mem_cons_of_mem _ hs)))
  have hedge_eq : ∀ {s : UndirStep} {u v : String},
      UndirWalk (cs ++ [⟨f, a, b⟩]) u v [s] → s.idx = cs.length →
      (s.fwd = true ∧ u = a ∧ v = b) ∨ (s.fwd = false ∧ u = b ∧ v = a) := by
    intro s u v hw hidx
    rcases s with ⟨i, dir⟩
    simp only at hidx; subst i
    cases dir with
    | true =>
        obtain ⟨c, hi, hu, hnil⟩ := undirWalk_fwd_inv hw
        have hv := undirWalk_nil_inv hnil
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hi
        subst hi; exact Or.inl ⟨rfl, hu, hv.symm⟩
    | false =>
        obtain ⟨c, hi, hu, hnil⟩ := undirWalk_bwd_inv hw
        have hv := undirWalk_nil_inv hnil
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hi
        subst hi; exact Or.inr ⟨rfl, hu, hv.symm⟩
  intro u w hne hred hcl
  -- Split on whether w uses the new edge at index cs.length
  by_cases huses : ∃ s ∈ w, s.idx = cs.length
  · -- Find the FIRST occurrence of cs.length in w
    have hexFirst : ∀ (l : List UndirStep), (∃ s ∈ l, s.idx = cs.length) →
        ∃ pre s1 suf, l = pre ++ s1 :: suf ∧ (∀ x ∈ pre, x.idx ≠ cs.length) ∧ s1.idx = cs.length := by
      intro l
      induction l with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons hd tl ih =>
          intro hex
          by_cases hh : hd.idx = cs.length
          · exact ⟨[], hd, tl, rfl, by simp, hh⟩
          · have hex' : ∃ s ∈ tl, s.idx = cs.length := by
              obtain ⟨s, hs, hsi⟩ := hex
              rcases List.mem_cons.mp hs with rfl | hs
              · exact absurd hsi hh
              · exact ⟨s, hs, hsi⟩
            obtain ⟨pre, s1, suf, rfl, hpre, hs1⟩ := ih hex'
            exact ⟨hd :: pre, s1, suf, rfl, fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx; exact hh; exact hpre x hx, hs1⟩
    obtain ⟨w0, s1, suf, rfl, hw0_ne, hs1_idx⟩ := hexFirst w huses
    obtain ⟨u1, hw0, hrest1⟩ := undirWalk_split hcl
    obtain ⟨v1, hs1w, hsuf⟩ := undirWalk_split (w1 := [s1]) (w2 := suf) hrest1
    have hw0_lt : ∀ x ∈ w0, x.idx < cs.length := fun x hx => by
      have hle := undirWalk_idx_lt hw0 x hx
      simp only [List.length_append, List.length_singleton] at hle
      have hne' := hw0_ne x hx; omega
    have hw0_cs : UndirWalk cs u u1 w0 := hwalk_lt hw0 hw0_lt
    -- Does suf also use cs.length?
    by_cases hsuf_uses : ∃ s ∈ suf, s.idx = cs.length
    · obtain ⟨w1, s2, w2, rfl, hw1_ne, hs2_idx⟩ := hexFirst suf hsuf_uses
      obtain ⟨u2, hw1, hrest2⟩ := undirWalk_split hsuf
      obtain ⟨v2, hs2w, _⟩ := undirWalk_split (w1 := [s2]) (w2 := w2) hrest2
      have hw1_lt : ∀ x ∈ w1, x.idx < cs.length := fun x hx => by
        have hle := undirWalk_idx_lt hw1 x hx
        simp only [List.length_append, List.length_singleton] at hle
        have hne' := hw1_ne x hx; omega
      have hw1_cs : UndirWalk cs v1 u2 w1 := hwalk_lt hw1 hw1_lt
      have he1 := hedge_eq hs1w hs1_idx
      have he2 := hedge_eq hs2w hs2_idx
      rcases he1 with ⟨hf1, hu1, hv1⟩ | ⟨hf1, hu1, hv1⟩ <;>
      rcases he2 with ⟨hf2, hu2, hv2⟩ | ⟨hf2, hu2, hv2⟩
      · rw [hv1, hu2] at hw1_cs; exact hdisj ⟨_, undirWalk_reverse hw1_cs⟩
      · rw [hv1, hu2] at hw1_cs
        cases w1 with
        | nil =>
            have hred' : ReducedWalk (s1 :: s2 :: w2) :=
              reducedWalk_append_right (w1 := w0) (w2 := s1 :: s2 :: w2) (by simpa using hred)
            cases hred' with
            | cons hnb _ => simp [UndirStep.isBacktrack, hs1_idx, hs2_idx, hf1, hf2] at hnb
        | cons t tl =>
            have hred' : ReducedWalk (t :: tl) :=
              reducedWalk_append_left (w1 := t :: tl) (w2 := s2 :: w2)
                (reducedWalk_tail (reducedWalk_append_right (w1 := w0) (by simpa using hred)))
            exact hf b _ (List.cons_ne_nil _ _) hred' hw1_cs
      · rw [hv1, hu2] at hw1_cs
        cases w1 with
        | nil =>
            have hred' : ReducedWalk (s1 :: s2 :: w2) :=
              reducedWalk_append_right (w1 := w0) (w2 := s1 :: s2 :: w2) (by simpa using hred)
            cases hred' with
            | cons hnb _ => simp [UndirStep.isBacktrack, hs1_idx, hs2_idx, hf1, hf2] at hnb
        | cons t tl =>
            have hred' : ReducedWalk (t :: tl) :=
              reducedWalk_append_left (w1 := t :: tl) (w2 := s2 :: w2)
                (reducedWalk_tail (reducedWalk_append_right (w1 := w0) (by simpa using hred)))
            exact hf a _ (List.cons_ne_nil _ _) hred' hw1_cs
      · rw [hv1, hu2] at hw1_cs; exact hdisj ⟨_, hw1_cs⟩
    · -- Only 1 occurrence of cs.length: suf ++ w0 connects v1 to u1 in cs!
      have hsuf_lt : ∀ x ∈ suf, x.idx < cs.length := fun x hx => by
        have hle := undirWalk_idx_lt hsuf x hx
        simp only [List.length_append, List.length_singleton] at hle
        have hne' : x.idx ≠ cs.length := fun heq => hsuf_uses ⟨x, hx, heq⟩
        omega
      have hconn : UndirWalk cs v1 u1 (suf ++ w0) := undirWalk_append (hwalk_lt hsuf hsuf_lt) hw0_cs
      rcases hedge_eq hs1w hs1_idx with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact hdisj ⟨_, undirWalk_reverse hconn⟩
      · exact hdisj ⟨_, hconn⟩
  · -- Never uses cs.length: closed reduced walk purely in cs!
    have hlt : ∀ x ∈ w, x.idx < cs.length := fun x hx => by
      have hle := undirWalk_idx_lt hcl x hx
      simp only [List.length_append, List.length_singleton] at hle
      have hne' : x.idx ≠ cs.length := fun heq => huses ⟨x, hx, heq⟩
      omega
    exact hf u w hne hred (hwalk_lt hcl hlt)

/-! ### `LitsWF`, `EnvWF`, and Preservation Under ALL `Math.Env` Mutators -/

/-- Well-formedness of a notation's item list `lits` at head precedence `p` (`mm0.md` "Notations"). -/
inductive LitsWF (env : Env) (p : Prec) : List Lit → Prop where
  | nil : LitsWF env p []
  | const {c : String} {rest : List Lit}
      (hc : ∃ q, (c, q) ∈ env.consts)
      (hrest : LitsWF env p rest) :
      LitsWF env p (.const c :: rest)
  | varLast {i : Nat}
      (hassoc : (p, true) ∈ env.assoc) :
      LitsWF env p [.var i p]
  | varVar {i j : Nat} {q' : Prec} {rest : List Lit}
      (hrest : LitsWF env p (.var j q' :: rest)) :
      LitsWF env p (.var i .max :: .var j q' :: rest)
  | varConst {i m : Nat} {c : String} {rest : List Lit}
      (hc : (c, .num m) ∈ env.consts)
      (hiny : c ∈ env.infixy)
      (hrest : LitsWF env p (.const c :: rest)) :
      LitsWF env p (.var i (.num (m + 1)) :: .const c :: rest)

/-- Full Stage 2 well-formedness invariant on `Math.Env` matching `mm0.md`. -/
structure EnvWF (env : Env) : Prop where
  consts_nodup : (env.consts.map Prod.fst).Nodup
  no_parens : ∀ c p, (c, p) ∈ env.consts → c ≠ "(" ∧ c ≠ ")"
  assoc_nodup : (env.assoc.map Prod.fst).Nodup
  notations_nodup : (env.notations.map Notation.head).Nodup
  infixes_nodup : (env.infixes.map Infix.tok).Nodup
  terms_nodup : (env.terms.map TermSig.name).Nodup
  sorts_nodup : (env.sorts.map Prod.fst).Nodup
  term_sorts : ∀ t ∈ env.terms,
    t.ret ∈ env.sorts.map Prod.fst ∧ ∀ a ∈ t.args, a.1 ∈ env.sorts.map Prod.fst
  notations_wf : ∀ n ∈ env.notations,
    (n.head, n.prec) ∈ env.consts ∧
    n.head ∉ env.infixes.map Infix.tok ∧
    n.head ∉ env.infixy ∧
    (∃ t ∈ env.terms, t.name = n.term ∧
      (∀ i < t.args.length, (n.lits.filter fun l => match l with
        | .var j _ => j == i | .const _ => false).length = 1) ∧
      (∀ i q, Lit.var i q ∈ n.lits → i < t.args.length)) ∧
    LitsWF env n.prec n.lits
  infixes_wf : ∀ op ∈ env.infixes,
    (op.tok, .num op.prec) ∈ env.consts ∧
    (.num op.prec, op.right) ∈ env.assoc ∧
    op.tok ∉ env.notations.map Notation.head ∧
    ∃ t ∈ env.terms, t.name = op.term ∧ t.args.length = 2
  infixy_wf : ∀ c ∈ env.infixy, c ∉ env.notations.map Notation.head
  coe_sigs : ∀ c ∈ env.coercions,
    ∃ t ∈ env.terms, t.name = c.term ∧ t.args = [(c.src, false)] ∧ t.ret = c.tgt
  coe_forest : CoeForest env.coercions
  coe_provable_unique : ∀ s ∈ env.sorts.map Prod.fst, ∀ p1 p2,
    env.provable p1 = true → env.provable p2 = true →
    DirReach env.coercions s p1 → DirReach env.coercions s p2 → p1 = p2

theorem pair_eq_of_nodup {α β : Type} {xs : List (α × β)} {k : α} {v1 v2 : β}
    (hnd : (xs.map Prod.fst).Nodup) (h1 : (k, v1) ∈ xs) (h2 : (k, v2) ∈ xs) : v1 = v2 := by
  induction xs with
  | nil => cases h1
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
      · cases h1'; cases h2'; rfl
      · cases h1'; exact absurd ⟨(k, v2), h2', rfl⟩ hnd.1
      · cases h2'; exact absurd ⟨(k, v1), h1', rfl⟩ hnd.1
      · exact ih hnd.2 h1' h2'

theorem eq_of_map_nodup {α β : Type} {f : α → β} {xs : List α} {x y : α}
    (hnd : (xs.map f).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (hf : f x = f y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd ⟨y, hy', hf.symm⟩ hnd.1
      · exact absurd ⟨x, hx', hf⟩ hnd.1
      · exact ih hnd.2 hx' hy'

private theorem mem_of_lookup_eq_some {α β : Type} [DecidableEq α] {xs : List (α × β)} {k : α} {v : β}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      by_cases hka : k = a
      · subst hka; simp at h; subst h; exact List.mem_cons_self
      · have hbeq : (k == a) = false := beq_false_of_ne hka
        simp only [List.lookup_cons, hbeq] at h
        exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_eq_none_not_mem {α β : Type} [DecidableEq α] {xs : List (α × β)} {k : α}
    (h : xs.lookup k = none) : k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      by_cases hka : k = a
      · subst hka; simp at h
      · have hbeq : (k == a) = false := beq_false_of_ne hka
        simp only [List.lookup_cons, hbeq] at h
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hka, ih h⟩

private theorem litsWF_mono {e1 e2 : Env} {p : Prec} {lits : List Lit}
    (hc : ∀ x, x ∈ e1.consts → x ∈ e2.consts)
    (ha : ∀ x, x ∈ e1.assoc → x ∈ e2.assoc)
    (hi : ∀ x, x ∈ e1.infixy → x ∈ e2.infixy)
    (h : LitsWF e1 p lits) : LitsWF e2 p lits := by
  induction h with
  | nil => exact .nil
  | const hcm _ ih => obtain ⟨q, hq⟩ := hcm; exact .const ⟨q, hc _ hq⟩ ih
  | varLast has => exact .varLast (ha _ has)
  | varVar _ ih => exact .varVar ih
  | varConst hcm hiny _ ih => exact .varConst (hc _ hcm) (hi _ hiny) ih

theorem envWF_empty : EnvWF {} where
  consts_nodup := List.nodup_nil
  no_parens := by simp
  assoc_nodup := List.nodup_nil
  notations_nodup := List.nodup_nil
  infixes_nodup := List.nodup_nil
  terms_nodup := List.nodup_nil
  sorts_nodup := List.nodup_nil
  term_sorts := by simp
  notations_wf := by simp
  infixes_wf := by simp
  infixy_wf := by simp
  coe_sigs := by simp
  coe_forest := fun _ _ hne _ hcl => by
    cases hcl with
    | nil _ => exact absurd rfl hne
    | fwd hi _ => simp at hi
    | bwd hi _ => simp at hi
  coe_provable_unique := by simp

/-- Adding a fresh sort to `Math.Env` (used in `StepStmt`). -/
def envAddSort (env : Env) (name : String) (isProvable : Bool) : Except String Env :=
  if env.sorts.any (·.1 == name) then .error s!"duplicate sort {name}"
  else .ok { env with sorts := env.sorts ++ [(name, isProvable)] }

/-- Adding a fresh term signature to `Math.Env` (used in `StepStmt`). -/
def envAddTerm (env : Env) (sig : TermSig) : Except String Env :=
  if env.terms.any (·.name == sig.name) then .error s!"duplicate term {sig.name}"
  else if !(env.sorts.any (·.1 == sig.ret) && sig.args.all fun a => env.sorts.any (·.1 == a.1)) then
    .error s!"unknown sort in {sig.name}"
  else .ok { env with terms := env.terms ++ [sig] }

private theorem coePath_nil_inv {cs : List Coercion} {a b : String}
    (h : CoePath cs a b []) : a = b := by
  generalize hp : ([] : List String) = p at h
  cases h with
  | nil _ => rfl
  | cons _ _ => cases hp

private theorem coePath_sorts_mem {env : Env} (hwf : EnvWF env) {a b : String} {p : List String}
    (hp : CoePath env.coercions a b p) (hne : p ≠ []) :
    a ∈ env.sorts.map Prod.fst ∧ b ∈ env.sorts.map Prod.fst := by
  induction hp with
  | nil _ => exact absurd rfl hne
  | @cons c tgt rest hc hrest ih =>
      obtain ⟨t, ht, _, hargs, hret⟩ := hwf.coe_sigs c hc
      have hts := hwf.term_sorts t ht
      have hsrc : c.src ∈ env.sorts.map Prod.fst := hts.2 (c.src, false) (by simp [hargs])
      have htgt : c.tgt ∈ env.sorts.map Prod.fst := by rw [← hret]; exact hts.1
      cases rest with
      | nil =>
          rw [← coePath_nil_inv hrest]; exact ⟨hsrc, htgt⟩
      | cons _ _ => exact ⟨hsrc, (ih (List.cons_ne_nil _ _)).2⟩

private theorem env_provable_iff {env : Env} (s : String) :
    env.provable s = true ↔ (s, true) ∈ env.sorts := by
  unfold Env.provable
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨n, p⟩, hmem, rfl, rfl⟩; exact hmem
  · intro hmem; exact ⟨(s, true), hmem, rfl, rfl⟩

theorem envWF_addSort {env env' : Env} {name : String} {isProvable : Bool}
    (hwf : EnvWF env) (h : envAddSort env name isProvable = .ok env') : EnvWF env' := by
  unfold envAddSort at h
  split at h
  · cases h
  · next hnot =>
      simp only [Except.ok.injEq] at h; subst env'
      have hfresh : name ∉ env.sorts.map Prod.fst := by
        intro hmem; apply hnot
        obtain ⟨⟨n, p⟩, hnp, rfl⟩ := List.mem_map.mp hmem
        exact List.any_eq_true.mpr ⟨(n, p), hnp, beq_self_eq_true n⟩
      refine
        { consts_nodup := hwf.consts_nodup
          no_parens := hwf.no_parens
          assoc_nodup := hwf.assoc_nodup
          notations_nodup := hwf.notations_nodup
          infixes_nodup := hwf.infixes_nodup
          terms_nodup := hwf.terms_nodup
          sorts_nodup := by
            rw [List.map_append, List.map_singleton, List.nodup_append]
            exact ⟨hwf.sorts_nodup, List.nodup_singleton _, fun x hx y hy => by
              simp at hy; subst hy; exact fun heq => hfresh (heq ▸ hx)⟩
          term_sorts := fun t ht => by
            have ⟨hr, ha⟩ := hwf.term_sorts t ht
            exact ⟨by simp [hr], fun a hma => by simp [ha a hma]⟩
          notations_wf := fun n hn => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.notations_wf n hn
            exact ⟨h1, h2, h3, h4, litsWF_mono (e1 := env) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h5⟩
          infixes_wf := hwf.infixes_wf
          infixy_wf := hwf.infixy_wf
          coe_sigs := hwf.coe_sigs
          coe_forest := hwf.coe_forest
          coe_provable_unique := fun s hs p1 p2 hp1 hp2 hr1 hr2 => by
            have hp1' := (env_provable_iff p1).mp hp1
            have hp2' := (env_provable_iff p2).mp hp2
            simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hp1' hp2'
            simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hs
            rcases hs with hsOld | rfl
            · -- s is an old sort: no coercion can reach fresh `name`!
              have hnot_new : ∀ p, DirReach env.coercions s p → p ≠ name := by
                rintro p ⟨path, hpath⟩ rfl
                cases path with
                | nil => cases hpath; exact hfresh hsOld
                | cons _ _ => exact hfresh (coePath_sorts_mem hwf hpath (List.cons_ne_nil _ _)).2
              have hp1old : env.provable p1 = true := by
                rw [env_provable_iff]
                rcases hp1' with h1 | ⟨rfl, _⟩
                · exact h1
                · exact absurd rfl (hnot_new p1 hr1)
              have hp2old : env.provable p2 = true := by
                rw [env_provable_iff]
                rcases hp2' with h2 | ⟨rfl, _⟩
                · exact h2
                · exact absurd rfl (hnot_new p2 hr2)
              exact hwf.coe_provable_unique s hsOld p1 p2 hp1old hp2old hr1 hr2
            · -- s = name (fresh): no coercion starts at `s`, so only `s` is reachable!
              have hself : ∀ p, DirReach env.coercions s p → p = s := by
                rintro p ⟨path, hpath⟩
                cases path with
                | nil => cases hpath; rfl
                | cons _ _ => exact absurd (coePath_sorts_mem hwf hpath (List.cons_ne_nil _ _)).1 hfresh
              rw [hself p1 hr1, hself p2 hr2] }

theorem envWF_addTerm {env env' : Env} {sig : TermSig}
    (hwf : EnvWF env) (h : envAddTerm env sig = .ok env') : EnvWF env' := by
  unfold envAddTerm at h
  split at h
  · cases h
  · next hnotDup =>
      split at h
      · cases h
      · next hokSorts =>
          simp only [Except.ok.injEq] at h; subst env'
          have hfresh : sig.name ∉ env.terms.map TermSig.name := by
            intro hmem; apply hnotDup
            obtain ⟨t, ht, htn⟩ := List.mem_map.mp hmem
            exact List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr htn⟩
          have hsorts : env.sorts.any (·.1 == sig.ret) = true ∧
              sig.args.all (fun a => env.sorts.any (·.1 == a.1)) = true := by
            cases h1 : env.sorts.any (·.1 == sig.ret) <;>
            cases h2 : sig.args.all (fun a => env.sorts.any (·.1 == a.1)) <;> simp_all
          refine
            { consts_nodup := hwf.consts_nodup
              no_parens := hwf.no_parens
              assoc_nodup := hwf.assoc_nodup
              notations_nodup := hwf.notations_nodup
              infixes_nodup := hwf.infixes_nodup
              terms_nodup := by
                rw [List.map_append, List.map_singleton, List.nodup_append]
                exact ⟨hwf.terms_nodup, List.nodup_singleton _, fun x hx y hy => by
                  simp at hy; subst hy; exact fun heq => hfresh (heq ▸ hx)⟩
              sorts_nodup := hwf.sorts_nodup
              term_sorts := fun t ht => by
                simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with ht | rfl
                · exact hwf.term_sorts t ht
                · refine ⟨?_, fun a ha => ?_⟩
                  · obtain ⟨⟨n, p⟩, hmem, heq⟩ := List.any_eq_true.mp hsorts.1
                    exact List.mem_map.mpr ⟨(n, p), hmem, beq_iff_eq.mp heq⟩
                  · obtain ⟨⟨n, p⟩, hmem, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsorts.2 a ha)
                    exact List.mem_map.mpr ⟨(n, p), hmem, beq_iff_eq.mp heq⟩
              notations_wf := fun n hn => by
                obtain ⟨h1, h2, h3, ⟨t, ht, htSpec⟩, h5⟩ := hwf.notations_wf n hn
                exact ⟨h1, h2, h3, ⟨t, List.mem_append_left _ ht, htSpec⟩,
                  litsWF_mono (e1 := env) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h5⟩
              infixes_wf := fun op hop => by
                obtain ⟨h1, h2, h3, t, ht, htSpec⟩ := hwf.infixes_wf op hop
                exact ⟨h1, h2, h3, t, List.mem_append_left _ ht, htSpec⟩
              infixy_wf := hwf.infixy_wf
              coe_sigs := fun c hc => by
                obtain ⟨t, ht, htSpec⟩ := hwf.coe_sigs c hc
                exact ⟨t, List.mem_append_left _ ht, htSpec⟩
              coe_forest := hwf.coe_forest
              coe_provable_unique := hwf.coe_provable_unique }

theorem envWF_addDelimiters {env env' : Env} {left right : List String}
    (hwf : EnvWF env) (h : env.addDelimiters left right = .ok env') : EnvWF env' := by
  unfold Env.addDelimiters at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases Except.ok.inj h
      exact
        { consts_nodup := hwf.consts_nodup
          no_parens := hwf.no_parens
          assoc_nodup := hwf.assoc_nodup
          notations_nodup := hwf.notations_nodup
          infixes_nodup := hwf.infixes_nodup
          terms_nodup := hwf.terms_nodup
          sorts_nodup := hwf.sorts_nodup
          term_sorts := hwf.term_sorts
          notations_wf := fun n hn => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.notations_wf n hn
            exact ⟨h1, h2, h3, h4, litsWF_mono (e1 := env) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h5⟩
          infixes_wf := hwf.infixes_wf
          infixy_wf := hwf.infixy_wf
          coe_sigs := hwf.coe_sigs
          coe_forest := hwf.coe_forest
          coe_provable_unique := hwf.coe_provable_unique }

private theorem envWF_setPrec {env env' : Env} {tok : String} {p : Prec}
    (hwf : EnvWF env) (h : env.setPrec tok p = .ok env') :
    EnvWF env' ∧ (tok, p) ∈ env'.consts ∧
    (∀ x, x ∈ env.consts → x ∈ env'.consts) ∧
    env'.assoc = env.assoc ∧ env'.notations = env.notations ∧
    env'.infixes = env.infixes ∧ env'.infixy = env.infixy ∧
    env'.terms = env.terms ∧ env'.sorts = env.sorts ∧ env'.coercions = env.coercions := by
  unfold Env.setPrec at h
  split at h
  · cases h
  · next hnp =>
      have hne_lp : tok ≠ "(" := fun heq => hnp (by simp [heq])
      have hne_rp : tok ≠ ")" := fun heq => hnp (by simp [heq])
      cases hlk : env.consts.lookup tok with
      | some q =>
          simp only [hlk] at h
          split at h
          · next hqp =>
              have hq : q = p := beq_iff_eq.mp hqp; subst hq
              simp only [Except.ok.injEq] at h; subst env'
              exact ⟨hwf, mem_of_lookup_eq_some hlk, fun _ hx => hx, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases h
      | none =>
          simp only [hlk, Except.ok.injEq] at h; subst env'
          have hfresh := lookup_eq_none_not_mem hlk
          have hsub : ∀ x, x ∈ env.consts → x ∈ env.consts ++ [(tok, p)] := fun _ hx => List.mem_append_left _ hx
          refine ⟨{
            consts_nodup := by
              rw [List.map_append, List.map_singleton, List.nodup_append]
              exact ⟨hwf.consts_nodup, List.nodup_singleton _, fun x hx y hy => by
                simp at hy; subst hy; exact fun heq => hfresh (heq ▸ hx)⟩
            no_parens := fun c q hcq => by
              simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hcq
              rcases hcq with h1 | ⟨rfl, rfl⟩
              · exact hwf.no_parens c q h1
              · exact ⟨hne_lp, hne_rp⟩
            assoc_nodup := hwf.assoc_nodup
            notations_nodup := hwf.notations_nodup
            infixes_nodup := hwf.infixes_nodup
            terms_nodup := hwf.terms_nodup
            sorts_nodup := hwf.sorts_nodup
            term_sorts := hwf.term_sorts
            notations_wf := fun n hn => by
              obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.notations_wf n hn
              exact ⟨hsub _ h1, h2, h3, h4, litsWF_mono hsub (fun _ hx => hx) (fun _ hx => hx) h5⟩
            infixes_wf := fun op hop => by
              obtain ⟨h1, h2, h3, h4⟩ := hwf.infixes_wf op hop
              exact ⟨hsub _ h1, h2, h3, h4⟩
            infixy_wf := hwf.infixy_wf
            coe_sigs := hwf.coe_sigs
            coe_forest := hwf.coe_forest
            coe_provable_unique := hwf.coe_provable_unique
          }, by simp, hsub, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem envWF_setAssoc {env env' : Env} {p : Prec} {right : Bool}
    (hwf : EnvWF env) (h : env.setAssoc p right = .ok env') :
    EnvWF env' ∧ (p, right) ∈ env'.assoc ∧
    (∀ x, x ∈ env.assoc → x ∈ env'.assoc) ∧
    env'.consts = env.consts ∧ env'.notations = env.notations ∧
    env'.infixes = env.infixes ∧ env'.infixy = env.infixy ∧
    env'.terms = env.terms ∧ env'.sorts = env.sorts ∧ env'.coercions = env.coercions := by
  unfold Env.setAssoc at h
  cases hlk : env.assoc.lookup p with
  | some r =>
      simp only [hlk] at h
      split at h
      · next hrr =>
          have hr : r = right := beq_iff_eq.mp hrr; subst hr
          simp only [Except.ok.injEq] at h; subst env'
          exact ⟨hwf, mem_of_lookup_eq_some hlk, fun _ hx => hx, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
  | none =>
      simp only [hlk, Except.ok.injEq] at h; subst env'
      have hfresh := lookup_eq_none_not_mem hlk
      have hsub : ∀ x, x ∈ env.assoc → x ∈ env.assoc ++ [(p, right)] := fun _ hx => List.mem_append_left _ hx
      refine ⟨{
        consts_nodup := hwf.consts_nodup
        no_parens := hwf.no_parens
        assoc_nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          exact ⟨hwf.assoc_nodup, List.nodup_singleton _, fun x hx y hy => by
            simp at hy; subst hy; exact fun heq => hfresh (heq ▸ hx)⟩
        notations_nodup := hwf.notations_nodup
        infixes_nodup := hwf.infixes_nodup
        terms_nodup := hwf.terms_nodup
        sorts_nodup := hwf.sorts_nodup
        term_sorts := hwf.term_sorts
        notations_wf := fun n hn => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.notations_wf n hn
          exact ⟨h1, h2, h3, h4, litsWF_mono (e1 := env) (fun _ hx => hx) hsub (fun _ hx => hx) h5⟩
        infixes_wf := fun op hop => by
          obtain ⟨h1, h2, h3, h4⟩ := hwf.infixes_wf op hop
          exact ⟨h1, hsub _ h2, h3, h4⟩
        infixy_wf := hwf.infixy_wf
        coe_sigs := hwf.coe_sigs
        coe_forest := hwf.coe_forest
        coe_provable_unique := hwf.coe_provable_unique
      }, by simp, hsub, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem newHead_spec {env : Env} {tok : String} (h : env.newHead tok = .ok ()) :
    tok ∉ env.notations.map Notation.head ∧ tok ∉ env.infixes.map Infix.tok ∧ tok ∉ env.infixy := by
  unfold Env.newHead Env.isHead Env.notation? Env.infix? at h
  split at h
  · cases h
  · next hnotHead =>
      split at h
      · cases h
      · next hnotIny =>
          refine ⟨?_, ?_, ?_⟩
          · intro hmem
            obtain ⟨n, hn, hnh⟩ := List.mem_map.mp hmem
            have hsome : (env.notations.find? (·.head == tok)).isSome = true :=
              List.find?_isSome.mpr ⟨n, hn, beq_iff_eq.mpr hnh⟩
            exact hnotHead (by simp [hsome])
          · intro hmem
            obtain ⟨op, hop, hopt⟩ := List.mem_map.mp hmem
            have hsome : (env.infixes.find? (·.tok == tok)).isSome = true :=
              List.find?_isSome.mpr ⟨op, hop, beq_iff_eq.mpr hopt⟩
            exact hnotHead (by simp [hsome])
          · intro hmem
            exact hnotIny (List.elem_eq_true_of_mem hmem)

private def prefixLitsFrom (p : Prec) (n : Nat) : Nat → Nat → List Lit
  | _, 0 => []
  | i, 1 => [.var i p]
  | i, k + 2 => .var i .max :: prefixLitsFrom p n (i + 1) (k + 1)

private theorem prefixLitsFrom_eq (p : Prec) :
    ∀ (k start : Nat),
      prefixLitsFrom p (start + k) start k =
        (List.range k).map fun j => Lit.var (start + j) (if start + j + 1 == start + k then p else .max)
  | 0, _ => rfl
  | 1, start => by simp [prefixLitsFrom]
  | k + 2, start => by
      have hne : (start + 0 + 1 == start + (k + 2)) = false := beq_false_of_ne (by omega)
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, hne, Bool.false_eq_true, ↓reduceIte, prefixLitsFrom]
      congr 1
      have hrec := prefixLitsFrom_eq p (k + 1) (start + 1)
      have hsum : start + 1 + (k + 1) = start + (k + 2) := by omega
      rw [hsum] at hrec
      rw [hrec]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      have h1 : start + 1 + j = start + (j + 1) := by omega
      rw [h1]

private theorem prefixLitsFrom_wf {env : Env} {p : Prec} {n : Nat}
    (hassoc : (p, true) ∈ env.assoc) :
    ∀ (k start : Nat), LitsWF env p (prefixLitsFrom p n start k)
  | 0, _ => .nil
  | 1, start => .varLast hassoc
  | k + 2, start => by
      unfold prefixLitsFrom
      cases k with
      | zero => exact .varVar (.varLast hassoc)
      | succ k' => exact .varVar (prefixLitsFrom_wf hassoc (k' + 2) (start + 1))

private theorem envWF_addPrefix_aux {env env' : Env} {f tok : String} {p : Prec}
    (hwf : EnvWF env) (h : env.addPrefix f tok p = .ok env') : EnvWF env' := by
  unfold Env.addPrefix at h
  cases ht : env.term? f with
  | none => simp [ht] at h
  | some t =>
      simp only [ht, bind, Except.bind] at h
      have htMem : t ∈ env.terms := List.mem_of_find?_eq_some (by exact ht : env.terms.find? (·.name == f) = some t)
      have htName : t.name = f := beq_iff_eq.mp (List.find?_some (p := fun x : TermSig => x.name == f) ht)
      cases hnh : env.newHead tok with
      | error e => simp [hnh] at h
      | ok _ =>
          simp only [hnh] at h
          have ⟨hnotNota, hnotInf, hnotIny⟩ := newHead_spec hnh
          cases hsp : env.setPrec tok p with
          | error e => simp [hsp] at h
          | ok env1 =>
              simp only [hsp] at h
              obtain ⟨hwf1, htok1, _, ha1, hn1, hi1, hiy1, htm1, hso1, hco1⟩ := envWF_setPrec hwf hsp
              set n := t.args.length
              set lits := (List.range n).map fun i => Lit.var i (if i + 1 == n then p else .max)
              have hstep : ∀ env2, (if n > 0 then env1.setAssoc p true else Except.ok env1) = .ok env2 →
                  EnvWF env2 ∧ (tok, p) ∈ env2.consts ∧ (n > 0 → (p, true) ∈ env2.assoc) ∧
                  env2.notations = env.notations ∧ env2.infixes = env.infixes ∧
                  env2.infixy = env.infixy ∧ env2.terms = env.terms := by
                intro env2 h2
                by_cases hpos : n > 0
                · simp only [hpos, ↓reduceIte] at h2
                  obtain ⟨hwf2, hass2, _, hc2, hn2, hi2, hiy2, htm2, _, _⟩ := envWF_setAssoc hwf1 h2
                  exact ⟨hwf2, hc2 ▸ htok1, fun _ => hass2, hn2.trans hn1, hi2.trans hi1,
                    hiy2.trans hiy1, htm2.trans htm1⟩
                · simp only [hpos, ↓reduceIte, Except.ok.injEq] at h2; subst env2
                  exact ⟨hwf1, htok1, fun hp => absurd hp hpos, hn1, hi1, hiy1, htm1⟩
              have ⟨env2, hsa, hfin⟩ : ∃ env2,
                  (if n > 0 then env1.setAssoc p true else Except.ok env1) = .ok env2 ∧
                  env' = { env2 with notations := env2.notations ++ [⟨tok, p, f, lits⟩] } := by
                by_cases hpos : n > 0
                · simp only [hpos, ↓reduceIte, pure, Except.pure] at h ⊢
                  cases hsa' : env1.setAssoc p true with
                  | error e => rw [hsa'] at h; cases h
                  | ok e2 => rw [hsa'] at h; exact ⟨e2, rfl, (Except.ok.inj h).symm⟩
                · simp only [hpos, ↓reduceIte, pure, Except.pure] at h ⊢
                  exact ⟨env1, rfl, (Except.ok.inj h).symm⟩
              subst hfin
              obtain ⟨hwf2, htok2, hass2, hn2, hi2, hiy2, htm2⟩ := hstep env2 hsa
              have hlitsWF : LitsWF env2 p lits := by
                cases hn0 : n with
                | zero => simp [lits, hn0]; exact .nil
                | succ m =>
                    have hpos : n > 0 := by omega
                    have heq : lits = prefixLitsFrom p (0 + n) 0 n := by
                      rw [prefixLitsFrom_eq]; simp [lits]
                    rw [heq]
                    exact prefixLitsFrom_wf (hass2 hpos) n 0
              have hvarOnce : ∀ i < n, (lits.filter fun l => match l with
                  | .var j _ => j == i | .const _ => false).length = 1 := by
                intro i hi
                have hfilt : (lits.filter fun l => match l with | .var j _ => j == i | .const _ => false) =
                    [Lit.var i (if i + 1 == n then p else .max)] := by
                  simp only [lits, List.filter_map]
                  have hrf : ∀ (xs : List Nat), xs.Nodup → i ∈ xs → xs.filter (fun x => x == i) = [i] := by
                    intro xs
                    induction xs with
                    | nil => intro _ hmem; cases hmem
                    | cons hd tl ih =>
                        intro hnd hmem
                        simp only [List.nodup_cons] at hnd
                        by_cases hhi : hd = i
                        · subst hhi
                          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte]
                          have hnil : tl.filter (fun x => x == hd) = [] := by
                            rw [List.filter_eq_nil_iff]
                            intro x hx h'; exact hnd.1 ((beq_iff_eq.mp h') ▸ hx)
                          rw [hnil]
                        · have hbf : (hd == i) = false := beq_false_of_ne hhi
                          simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte]
                          exact ih hnd.2 (by rcases List.mem_cons.mp hmem with rfl | h'; exact absurd rfl hhi; exact h')
                  have hcomp : ((fun l => match l with | Lit.var j _ => j == i | Lit.const _ => false) ∘
                      fun x => Lit.var x (if x + 1 == n then p else .max)) = (fun x => x == i) := rfl
                  rw [hcomp, hrf (List.range n) List.nodup_range (List.mem_range.mpr hi)]; rfl
                rw [hfilt]; rfl
              refine
                { consts_nodup := hwf2.consts_nodup
                  no_parens := hwf2.no_parens
                  assoc_nodup := hwf2.assoc_nodup
                  notations_nodup := by
                    rw [List.map_append, List.map_singleton, List.nodup_append]
                    exact ⟨hwf2.notations_nodup, List.nodup_singleton _, fun x hx y hy => by
                      simp at hy; subst hy; rw [hn2] at hx; exact fun heq => hnotNota (heq ▸ hx)⟩
                  infixes_nodup := hwf2.infixes_nodup
                  terms_nodup := hwf2.terms_nodup
                  sorts_nodup := hwf2.sorts_nodup
                  term_sorts := hwf2.term_sorts
                  notations_wf := fun m hm => by
                    simp only [List.mem_append, List.mem_singleton] at hm
                    rcases hm with hm | rfl
                    · obtain ⟨h1, h2, h3, h4, h5⟩ := hwf2.notations_wf m hm
                      exact ⟨h1, h2, h3, h4, litsWF_mono (e1 := env2) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h5⟩
                    · refine ⟨htok2, hi2 ▸ hnotInf, hiy2 ▸ hnotIny,
                        ⟨t, htm2 ▸ htMem, htName, hvarOnce, fun i q hiq => ?_⟩,
                        litsWF_mono (e1 := env2) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) hlitsWF⟩
                      obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hiq
                      cases hjeq; exact List.mem_range.mp hj
                  infixes_wf := fun op hop => by
                    obtain ⟨h1, h2, h3, h4⟩ := hwf2.infixes_wf op hop
                    refine ⟨h1, h2, ?_, h4⟩
                    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
                    exact ⟨h3, fun heq => hnotInf (hi2 ▸ List.mem_map.mpr ⟨op, hop, heq⟩)⟩
                  infixy_wf := fun c hc => by
                    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
                    exact ⟨hwf2.infixy_wf c hc, fun heq => hnotIny (hiy2 ▸ heq ▸ hc)⟩
                  coe_sigs := hwf2.coe_sigs
                  coe_forest := hwf2.coe_forest
                  coe_provable_unique := hwf2.coe_provable_unique }

theorem envWF_addPrefix {env env' : Env} {f tok : String} {p : Prec}
    (hwf : EnvWF env) (h : env.addPrefix f tok p = .ok env') : EnvWF env' :=
  envWF_addPrefix_aux hwf h

theorem envWF_addInfix {env env' : Env} {right : Bool} {f tok : String} {p : Prec}
    (hwf : EnvWF env) (h : env.addInfix right f tok p = .ok env') : EnvWF env' := by
  unfold Env.addInfix at h
  cases ht : env.term? f with
  | none => simp [ht] at h
  | some t =>
      simp only [ht, bind, Except.bind] at h
      have htMem : t ∈ env.terms := List.mem_of_find?_eq_some (by exact ht : env.terms.find? (·.name == f) = some t)
      have htName : t.name = f := beq_iff_eq.mp (List.find?_some (p := fun x : TermSig => x.name == f) ht)
      split at h
      · cases h
      · next hbin =>
          have hargs2 : t.args.length = 2 := by
            cases h2 : (t.args.length != 2) <;> simp_all
          cases p with
          | max => simp at h
          | num n =>
              simp only at h
              split at h
              · cases h
              · next hnotHead =>
                  have hnotNota : tok ∉ env.notations.map Notation.head := by
                    intro hmem; apply hnotHead
                    obtain ⟨m, hm, hmh⟩ := List.mem_map.mp hmem
                    have hsome : (env.notations.find? (·.head == tok)).isSome = true :=
                      List.find?_isSome.mpr ⟨m, hm, beq_iff_eq.mpr hmh⟩
                    simp [Env.isHead, Env.notation?, hsome]
                  have hnotInf : tok ∉ env.infixes.map Infix.tok := by
                    intro hmem; apply hnotHead
                    obtain ⟨op, hop, hopt⟩ := List.mem_map.mp hmem
                    have hsome : (env.infixes.find? (·.tok == tok)).isSome = true :=
                      List.find?_isSome.mpr ⟨op, hop, beq_iff_eq.mpr hopt⟩
                    simp [Env.isHead, Env.infix?, hsome]
                  cases hsp : env.setPrec tok (.num n) with
                  | error e => simp [hsp] at h
                  | ok env1 =>
                      simp only [hsp] at h
                      obtain ⟨hwf1, htok1, _, _, hn1, hi1, _, htm1, _, _⟩ := envWF_setPrec hwf hsp
                      cases hsa : env1.setAssoc (.num n) right with
                      | error e => simp [hsa] at h
                      | ok env2 =>
                          simp only [hsa, pure, Except.pure, Except.ok.injEq] at h; subst env'
                          obtain ⟨hwf2, hass2, _, hc2, hn2, hi2, _, htm2, _, _⟩ := envWF_setAssoc hwf1 hsa
                          refine
                            { consts_nodup := hwf2.consts_nodup
                              no_parens := hwf2.no_parens
                              assoc_nodup := hwf2.assoc_nodup
                              notations_nodup := hwf2.notations_nodup
                              infixes_nodup := by
                                rw [List.map_append, List.map_singleton, List.nodup_append]
                                exact ⟨hwf2.infixes_nodup, List.nodup_singleton _, fun x hx y hy => by
                                  simp at hy; subst hy; rw [hi2, hi1] at hx; exact fun heq => hnotInf (heq ▸ hx)⟩
                              terms_nodup := hwf2.terms_nodup
                              sorts_nodup := hwf2.sorts_nodup
                              term_sorts := hwf2.term_sorts
                              notations_wf := fun m hm => by
                                obtain ⟨h1, h2, h3, h4, h5⟩ := hwf2.notations_wf m hm
                                refine ⟨h1, ?_, h3, h4,
                                  litsWF_mono (e1 := env2) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h5⟩
                                simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
                                exact ⟨h2, fun heq => hnotNota (hn1 ▸ hn2 ▸ List.mem_map.mpr ⟨m, hm, heq⟩)⟩
                              infixes_wf := fun op hop => by
                                simp only [List.mem_append, List.mem_singleton] at hop
                                rcases hop with hop | rfl
                                · exact hwf2.infixes_wf op hop
                                · exact ⟨hc2 ▸ htok1, hass2, hn2 ▸ hn1 ▸ hnotNota,
                                    t, htm2 ▸ htm1 ▸ htMem, htName, hargs2⟩
                              infixy_wf := hwf2.infixy_wf
                              coe_sigs := hwf2.coe_sigs
                              coe_forest := hwf2.coe_forest
                              coe_provable_unique := hwf2.coe_provable_unique }

/-- Adding a coercion via `Math.Env.addCoercion` preserves `EnvWF`. -/
theorem envWF_addCoercion {env env' : Env} {f a b : String}
    (hwf : EnvWF env) (h : env.addCoercion f a b = .ok env') : EnvWF env' := by
  unfold Env.addCoercion at h
  cases ht : env.term? f with
  | none => simp [ht] at h
  | some t =>
      simp only [ht, bind, Except.bind] at h
      have htMem : t ∈ env.terms := List.mem_of_find?_eq_some (by exact ht : env.terms.find? (·.name == f) = some t)
      have htName : t.name = f := beq_iff_eq.mp (List.find?_some (p := fun x : TermSig => x.name == f) ht)
      split at h
      · cases h
      · next hsig =>
          have hargs : t.args = [(a, false)] ∧ t.ret = b := by
            simp only [Bool.or_eq_true, bne_iff_ne, List.any_eq_true, not_or, not_ne_iff, not_exists, not_and] at hsig
            rcases hsig with ⟨⟨hmap, hnb⟩, hret⟩
            cases ha : t.args with
            | nil => simp [ha] at hmap
            | cons hd tl =>
                cases tl with
                | cons _ _ => simp [ha] at hmap
                | nil =>
                    rcases hd with ⟨s, bnd⟩
                    simp only [ha, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                    subst hmap
                    have hbf : bnd = false := by
                      cases hb' : bnd with
                      | false => rfl
                      | true => subst hb'; exact absurd rfl (hnb (s, true) (by simp [ha]))
                    subst hbf
                    exact ⟨rfl, hret⟩
          split at h
          · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
          · next hnotConn =>
              have hdisj : ¬ UndirReach env.coercions a b := by
                rintro ⟨w, hw⟩
                exact hnotConn (connected_of_undirWalk hw)
              set env1 : Env := { env with coercions := env.coercions ++ [⟨f, a, b⟩] }
              have hforest1 : CoeForest env1.coercions := coeForest_add hwf.coe_forest hdisj
              -- Simplify the `do` block in `addCoercion`
              simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
              have hfor : ∀ (sorts : List (String × Bool)) (u : PUnit),
                  (forIn sorts PUnit.unit fun x _ =>
                    if (env1.provableReach x.1).length > 1 then
                      Except.error s!"{x.1} reaches two provable sorts"
                    else Except.ok (ForInStep.yield PUnit.unit)) = Except.ok u →
                  ∀ x ∈ sorts, (env1.provableReach x.1).length ≤ 1 := by
                intro sorts
                induction sorts with
                | nil => intro _ _ _ hx; cases hx
                | cons hd tl ih =>
                    intro u hloop x hx
                    rw [List.forIn_cons] at hloop
                    simp only [bind, Except.bind] at hloop
                    by_cases hgt : (env1.provableReach hd.1).length > 1
                    · simp only [hgt, ↓reduceIte] at hloop; cases hloop
                    · simp only [hgt, ↓reduceIte] at hloop
                      rcases List.mem_cons.mp hx with rfl | hx
                      · omega
                      · exact ih u hloop x hx
              split at h
              · cases h
              · next u hloop =>
                  have hall1 := hfor env1.sorts u hloop
                  have heqEnv : env1 = env' := Except.ok.inj h
                  subst env'
                  refine
                    { consts_nodup := hwf.consts_nodup
                      no_parens := hwf.no_parens
                      assoc_nodup := hwf.assoc_nodup
                      notations_nodup := hwf.notations_nodup
                      infixes_nodup := hwf.infixes_nodup
                      terms_nodup := hwf.terms_nodup
                      sorts_nodup := hwf.sorts_nodup
                      term_sorts := hwf.term_sorts
                      notations_wf := fun m hm => by
                        obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.notations_wf m hm
                        exact ⟨h1, h2, h3, h4, litsWF_mono (e1 := env) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h5⟩
                      infixes_wf := hwf.infixes_wf
                      infixy_wf := hwf.infixy_wf
                      coe_sigs := fun c hc => by
                        dsimp only [env1] at hc
                        simp only [List.mem_append, List.mem_singleton] at hc
                        rcases hc with hc | rfl
                        · exact hwf.coe_sigs c hc
                        · exact ⟨t, htMem, htName, hargs.1, hargs.2⟩
                      coe_forest := hforest1
                      coe_provable_unique := fun s hs p1 p2 hp1 hp2 hr1 hr2 => by
                        obtain ⟨⟨sn, sp⟩, hsmem, rfl⟩ := List.mem_map.mp hs
                        have hle1 := hall1 (sn, sp) hsmem
                        have hp1mem : p1 ∈ env1.provableReach sn := by
                          obtain ⟨path1, hpath1⟩ := hr1
                          have hsome1 : (coePath env1.coercions env1.coercions.length sn p1).isSome = true := by
                            rw [(coePath_eq_some_iff hforest1 sn p1 path1).mpr hpath1]; rfl
                          have hp1s := (env_provable_iff p1).mp hp1
                          exact List.mem_map.mpr ⟨(p1, true),
                            List.mem_filter.mpr ⟨hp1s, by simp [hsome1]⟩, rfl⟩
                        have hp2mem : p2 ∈ env1.provableReach sn := by
                          obtain ⟨path2, hpath2⟩ := hr2
                          have hsome2 : (coePath env1.coercions env1.coercions.length sn p2).isSome = true := by
                            rw [(coePath_eq_some_iff hforest1 sn p2 path2).mpr hpath2]; rfl
                          have hp2s := (env_provable_iff p2).mp hp2
                          exact List.mem_map.mpr ⟨(p2, true),
                            List.mem_filter.mpr ⟨hp2s, by simp [hsome2]⟩, rfl⟩
                        cases hpr : env1.provableReach sn with
                        | nil => rw [hpr] at hp1mem; cases hp1mem
                        | cons q rest =>
                            cases rest with
                            | cons _ _ => rw [hpr] at hle1; simp at hle1
                            | nil =>
                                rw [hpr, List.mem_singleton] at hp1mem hp2mem
                                exact hp1mem.trans hp2mem.symm }

private theorem findIdx?_lt_length {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {i : Nat}, xs.findIdx? p = some i → i < xs.length
  | [], _, h => by simp [List.findIdx?, List.findIdx?.go] at h
  | x :: xs, i, h => by
      have hgo : ∀ (ys : List α) (k : Nat), List.findIdx?.go p ys k = some i → k ≤ i ∧ i < k + ys.length := by
        intro ys
        induction ys with
        | nil => intro k h'; simp [List.findIdx?.go] at h'
        | cons y ys' ih =>
            intro k h'
            unfold List.findIdx?.go at h'
            split at h'
            · cases Option.some.inj h'; exact ⟨Nat.le_refl _, by simp⟩
            · obtain ⟨h1, h2⟩ := ih (k + 1) h'
              exact ⟨by omega, by simp; omega⟩
      have := hgo (x :: xs) 0 h
      simpa using this.2

/-- Preservation of `EnvWF` under `Math.Env.addNotation`. -/
private theorem notationLits_spec :
    ∀ (names : List String) (p : Prec) (items : List NLit) (lits : List Lit),
      notationLits names p items = .ok lits →
      (∀ i q, Lit.var i q ∈ lits → i < names.length) ∧
      ∀ (env : Env),
        (∀ c q, NLit.const c q ∈ items → (c, q) ∈ env.consts) →
        (∀ v c q pre suf, items = pre ++ NLit.var v :: NLit.const c q :: suf → c ∈ env.infixy) →
        (items.getLast? = some (.var (match items.getLast? with | some (.var v) => v | _ => "")) →
          (p, true) ∈ env.assoc) →
        LitsWF env p lits := by
  intro names p items
  induction items with
  | nil =>
      intro lits h
      simp only [notationLits, Except.ok.injEq] at h; subst lits
      exact ⟨by simp, fun _ _ _ _ => .nil⟩
  | cons hd tl ih =>
      intro lits h
      cases hd with
      | const c q =>
          unfold notationLits at h
          cases hrec : notationLits names p tl with
          | error e => simp [hrec] at h
          | ok rest =>
              simp only [hrec, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
              subst lits
              obtain ⟨hidx, hlwf⟩ := ih rest hrec
              refine ⟨fun i r hir => by
                rcases List.mem_cons.mp hir with h' | h'
                · cases h'
                · exact hidx i r h', fun env hcs hiny hlast => ?_⟩
              refine .const ⟨q, hcs c q List.mem_cons_self⟩
                (hlwf env (fun c' q' h' => hcs c' q' (List.mem_cons_of_mem _ h'))
                  (fun v c' q' pre suf heq => hiny v c' q' (.const c q :: pre) suf (by simp [heq])) ?_)
              intro htl_last
              apply hlast
              cases tl with
              | nil => simp at htl_last
              | cons _ _ => simpa using htl_last
      | var v =>
          unfold notationLits at h
          cases hfi : names.findIdx? (· == v) with
          | none => simp [hfi] at h
          | some idx =>
              have hidx_lt : idx < names.length := findIdx?_lt_length hfi
              simp only [hfi] at h
              cases tl with
              | nil =>
                  simp only [notationLits, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
                  subst lits
                  refine ⟨fun i r hir => by
                    simp only [List.mem_singleton, Lit.var.injEq] at hir
                    exact hir.1 ▸ hidx_lt, fun env _ _ hlast => .varLast (hlast rfl)⟩
              | cons next tl' =>
                  cases next with
                  | var v2 =>
                      simp only [bind, Except.bind, pure, Except.pure] at h
                      cases hrec : notationLits names p (.var v2 :: tl') with
                      | error e => rw [hrec] at h; cases h
                      | ok rest =>
                          rw [hrec] at h
                          cases Except.ok.inj h
                          obtain ⟨hidx2, hlwf2⟩ := ih rest hrec
                          -- First element of rest is a Lit.var
                          have hrest_var : ∃ j q' r', rest = .var j q' :: r' := by
                            unfold notationLits at hrec
                            cases hfi2 : names.findIdx? (· == v2) with
                            | none => simp [hfi2] at hrec
                            | some j =>
                                simp only [hfi2, bind, Except.bind, pure, Except.pure] at hrec
                                cases tl' with
                                | nil =>
                                    dsimp only at hrec
                                    split at hrec
                                    · cases hrec
                                    · exact ⟨j, p, _, (Except.ok.inj hrec).symm⟩
                                | cons next' tl'' =>
                                    cases next' with
                                    | var _ =>
                                        dsimp only at hrec
                                        split at hrec
                                        · cases hrec
                                        · exact ⟨j, .max, _, (Except.ok.inj hrec).symm⟩
                                    | const _ q' =>
                                        cases q' with
                                        | max =>
                                            simp only [throw, throwThe, MonadExceptOf.throw] at hrec
                                            cases hrec
                                        | num m =>
                                            dsimp only at hrec
                                            split at hrec
                                            · cases hrec
                                            · exact ⟨j, .num (m + 1), _, (Except.ok.inj hrec).symm⟩
                          obtain ⟨j, q', r', hreq⟩ := hrest_var
                          refine ⟨fun i r hir => by
                            rcases List.mem_cons.mp hir with h' | h'
                            · cases h'; exact hidx_lt
                            · exact hidx2 i r h', fun env hcs hiny hlast => ?_⟩
                          rw [hreq]
                          refine .varVar ?_
                          rw [← hreq]
                          exact hlwf2 env (fun c' q' h' => hcs c' q' (List.mem_cons_of_mem _ h'))
                            (fun v' c' q' pre suf heq => hiny v' c' q' (.var v :: pre) suf (by simp [heq]))
                            (fun hlast' => hlast (by simpa using hlast'))
                  | const c q =>
                      cases q with
                      | max =>
                          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
                          cases h
                      | num m =>
                          simp only [bind, Except.bind, pure, Except.pure] at h
                          cases hrec : notationLits names p (.const c (.num m) :: tl') with
                          | error e => rw [hrec] at h; cases h
                          | ok rest =>
                              rw [hrec] at h
                              cases Except.ok.inj h
                              obtain ⟨hidx2, hlwf2⟩ := ih rest hrec
                              have hrest_c : ∃ r', rest = .const c :: r' := by
                                unfold notationLits at hrec
                                simp only [bind, Except.bind, pure, Except.pure] at hrec
                                cases hrec' : notationLits names p tl' with
                                | error e => rw [hrec'] at hrec; cases hrec
                                | ok r' =>
                                    rw [hrec'] at hrec
                                    exact ⟨r', (Except.ok.inj hrec).symm⟩
                              obtain ⟨r', hreq⟩ := hrest_c
                              refine ⟨fun i r hir => by
                                rcases List.mem_cons.mp hir with h' | h'
                                · cases h'; exact hidx_lt
                                · exact hidx2 i r h', fun env hcs hiny hlast => ?_⟩
                              rw [hreq]
                              refine .varConst (hcs c (.num m) (by simp))
                                (hiny v c (.num m) [] tl' rfl) ?_
                              rw [← hreq]
                              exact hlwf2 env (fun c' q' h' => hcs c' q' (List.mem_cons_of_mem _ h'))
                                (fun v' c' q' pre suf heq => hiny v' c' q' (.var v :: pre) suf (by simp [heq]))
                                (fun hlast' => hlast (by simpa using hlast'))

theorem envWF_addNotation {env env' : Env} {f : String} {names : List String} {head : String}
    {p : Prec} {items : List NLit}
    (hwf : EnvWF env) (h : env.addNotation f names head p items = .ok env') : EnvWF env' := by
  unfold Env.addNotation at h
  cases ht : env.term? f with
  | none => simp [ht] at h
  | some t =>
      simp only [ht, bind, Except.bind] at h
      have htMem : t ∈ env.terms := List.mem_of_find?_eq_some (by exact ht : env.terms.find? (·.name == f) = some t)
      have htName : t.name = f := beq_iff_eq.mp (List.find?_some (p := fun x : TermSig => x.name == f) ht)
      split at h
      · cases h
      · next hlen =>
          have hlenEq : names.length = t.args.length := by
            cases hne : (names.length != t.args.length) <;> simp_all
          cases hnh : env.newHead head with
          | error e => simp [hnh] at h
          | ok _ =>
              simp only [hnh] at h
              have ⟨hnotNota, hnotInf, hnotIny⟩ := newHead_spec hnh
              cases hsp0 : env.setPrec head p with
              | error e => simp [hsp0] at h
              | ok env1 =>
                  simp only [hsp0] at h
                  obtain ⟨hwf1, hhead1, _, _, hn1, hi1, hiy1, htm1, _, _⟩ := envWF_setPrec hwf hsp0
                  cases hnl : notationLits names p items with
                  | error e => simp [hnl] at h
                  | ok lits =>
                      simp only [hnl, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
                      obtain ⟨hidx_lt, hlwf_build⟩ := notationLits_spec names p items lits hnl
                      -- Extract the variable-linearity loop
                      have hlin_lemma : ∀ (is : List Nat) (u : PUnit),
                          (forIn is PUnit.unit fun i _ =>
                            if (lits.filter fun l => match l with
                                | .var j _ => j == i | .const _ => false).length != 1 then
                              Except.error s!"{f}: argument {i} must appear exactly once"
                            else Except.ok (ForInStep.yield PUnit.unit)) = Except.ok u →
                          ∀ i ∈ is, (lits.filter fun l => match l with
                              | .var j _ => j == i | .const _ => false).length = 1 := by
                        intro is
                        induction is with
                        | nil => intro _ _ _ hx; cases hx
                        | cons hd tl ih =>
                            intro u hl i hi
                            rw [List.forIn_cons] at hl
                            simp only [bind, Except.bind] at hl
                            by_cases hbad : ((lits.filter fun l => match l with
                                | .var j _ => j == hd | .const _ => false).length != 1) = true
                            · simp only [hbad, ↓reduceIte] at hl; cases hl
                            · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hl
                              rcases List.mem_cons.mp hi with rfl | hi
                              · cases hne : ((lits.filter fun l => match l with
                                    | .var j _ => j == i | .const _ => false).length != 1) <;> simp_all
                              · exact ih u hl i hi
                      split at h
                      · cases h
                      · next u hlin =>
                          have hvarOnce := hlin_lemma (List.range names.length) u hlin
                          -- Extract the items loop registering const precedences & infixy flags
                          have hitems_loop : ∀ (xs : List NLit) (prev : Option NLit) (e0 eEnd : Env) (pEnd : Option NLit),
                              EnvWF e0 →
                              head ∉ e0.notations.map Notation.head →
                              head ∉ e0.infixy →
                              (forIn xs (e0, prev) fun item (st : Env × Option NLit) =>
                                match item, st.2 with
                                | .const c q, some (.var _) =>
                                    if (st.1.notation? c).isSome || c == head then
                                      Except.error s!"{c} follows a variable and is a notation head"
                                    else
                                      match st.1.setPrec c q with
                                      | Except.error err => Except.error err
                                      | Except.ok v =>
                                          Except.ok (ForInStep.yield
                                            ({ v with infixy := if v.infixy.contains c then v.infixy else v.infixy ++ [c] },
                                             some item))
                                | .const c q, _ =>
                                    match st.1.setPrec c q with
                                    | Except.error err => Except.error err
                                    | Except.ok v => Except.ok (ForInStep.yield (v, some item))
                                | .var _, _ => Except.ok (ForInStep.yield (st.1, some item))) = Except.ok (eEnd, pEnd) →
                              EnvWF eEnd ∧
                              head ∉ eEnd.infixy ∧
                              (∀ x, x ∈ e0.consts → x ∈ eEnd.consts) ∧
                              (∀ x, x ∈ e0.infixy → x ∈ eEnd.infixy) ∧
                              eEnd.notations = e0.notations ∧
                              eEnd.infixes = e0.infixes ∧
                              eEnd.terms = e0.terms ∧
                              eEnd.assoc = e0.assoc ∧
                              (∀ c q, NLit.const c q ∈ xs → (c, q) ∈ eEnd.consts) ∧
                              (∀ v c q pre suf, xs = pre ++ NLit.var v :: NLit.const c q :: suf → c ∈ eEnd.infixy) ∧
                              (∀ v c q suf, prev = some (.var v) → xs = NLit.const c q :: suf → c ∈ eEnd.infixy) := by
                            intro xs
                            induction xs with
                            | nil =>
                                intro prev e0 eEnd pEnd hw0 _ hhi0 hl
                                rw [List.forIn_nil] at hl
                                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hl
                                obtain ⟨rfl, _⟩ := hl
                                exact ⟨hw0, hhi0, fun _ hx => hx, fun _ hx => hx, rfl, rfl, rfl, rfl,
                                  by simp, fun _ _ _ pre _ heq => by cases pre <;> simp at heq,
                                  fun _ _ _ _ _ heq => by cases heq⟩
                            | cons it rest ih =>
                                intro prev e0 eEnd pEnd hw0 hhn0 hhi0 hl
                                rw [List.forIn_cons] at hl
                                simp only [bind, Except.bind] at hl
                                cases it with
                                | var v =>
                                    simp only at hl
                                    obtain ⟨hwE, hhiE, hcE, hiyE, hnE, hiE, htE, haE, hcsE, hinyE, hprevE⟩ :=
                                      ih (some (.var v)) e0 eEnd pEnd hw0 hhn0 hhi0 hl
                                    refine ⟨hwE, hhiE, hcE, hiyE, hnE, hiE, htE, haE,
                                      fun c q hmem => by
                                        rcases List.mem_cons.mp hmem with h' | h'
                                        · cases h'
                                        · exact hcsE c q h',
                                      fun v' c q pre suf heq => by
                                        cases pre with
                                        | nil =>
                                            simp only [List.nil_append, List.cons.injEq] at heq
                                            exact hprevE v c q suf rfl heq.2
                                        | cons _ pre' =>
                                            simp only [List.cons_append, List.cons.injEq] at heq
                                            exact hinyE v' c q pre' suf heq.2,
                                      fun _ _ _ _ _ heq => by cases heq⟩
                                | const c q =>
                                    cases prev with
                                    | some prevIt =>
                                        cases prevIt with
                                        | var pv =>
                                            simp only at hl
                                            by_cases hbad : ((e0.notation? c).isSome || c == head) = true
                                            · simp only [hbad, ↓reduceIte] at hl; cases hl
                                            · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hl
                                              have hcNotNota : c ∉ e0.notations.map Notation.head := by
                                                intro hmem; apply hbad
                                                obtain ⟨m, hm, hmh⟩ := List.mem_map.mp hmem
                                                have hsome : (e0.notations.find? (·.head == c)).isSome = true :=
                                                  List.find?_isSome.mpr ⟨m, hm, beq_iff_eq.mpr hmh⟩
                                                simp [Env.notation?, hsome]
                                              have hcNeHead : c ≠ head := fun heq => hbad (by simp [heq])
                                              cases hsp' : e0.setPrec c q with
                                              | error e => rw [hsp'] at hl; cases hl
                                              | ok e1 =>
                                                    rw [hsp'] at hl
                                                    dsimp only at hl
                                                    obtain ⟨hw1, hcq1, hsub1, ha1, hn1, hi1, hiy1, ht1, _, _⟩ := envWF_setPrec hw0 hsp'
                                                    set e2 : Env := { e1 with infixy := if e1.infixy.contains c then e1.infixy else e1.infixy ++ [c] }
                                                    have hsubIny : ∀ x, x ∈ e1.infixy → x ∈ e2.infixy := fun x hx => by
                                                      dsimp only [e2]; split <;> simp [hx]
                                                    have hcIny : c ∈ e2.infixy := by
                                                      dsimp only [e2]
                                                      split
                                                      · next hct => exact List.mem_of_elem_eq_true hct
                                                      · simp
                                                    have hhi2 : head ∉ e2.infixy := by
                                                      dsimp only [e2]
                                                      split
                                                      · exact hiy1 ▸ hhi0
                                                      · simp only [List.mem_append, List.mem_singleton, not_or]
                                                        exact ⟨hiy1 ▸ hhi0, hcNeHead.symm⟩
                                                    have hw2 : EnvWF e2 :=
                                                      { consts_nodup := hw1.consts_nodup
                                                        no_parens := hw1.no_parens
                                                        assoc_nodup := hw1.assoc_nodup
                                                        notations_nodup := hw1.notations_nodup
                                                        infixes_nodup := hw1.infixes_nodup
                                                        terms_nodup := hw1.terms_nodup
                                                        sorts_nodup := hw1.sorts_nodup
                                                        term_sorts := hw1.term_sorts
                                                        notations_wf := fun m hm => by
                                                          obtain ⟨h1, h2, h3, h4, h5⟩ := hw1.notations_wf m hm
                                                          refine ⟨h1, h2, ?_, h4, litsWF_mono (e1 := e1) (fun _ hx => hx) (fun _ hx => hx) hsubIny h5⟩
                                                          dsimp only [e2]; split
                                                          · exact h3
                                                          · simp only [List.mem_append, List.mem_singleton, not_or]
                                                            exact ⟨h3, fun heq => hcNotNota (hn1 ▸ List.mem_map.mpr ⟨m, hm, heq⟩)⟩
                                                        infixes_wf := hw1.infixes_wf
                                                        infixy_wf := fun x hx => by
                                                          dsimp only [e2] at hx; split at hx
                                                          · exact hw1.infixy_wf x hx
                                                          · simp only [List.mem_append, List.mem_singleton] at hx
                                                            rcases hx with hx | rfl
                                                            · exact hw1.infixy_wf x hx
                                                            · exact hn1 ▸ hcNotNota
                                                        coe_sigs := hw1.coe_sigs
                                                        coe_forest := hw1.coe_forest
                                                        coe_provable_unique := hw1.coe_provable_unique }
                                                    obtain ⟨hwE, hhiE, hcE, hiyE, hnE, hiE, htE, haE, hcsE, hinyE, _⟩ :=
                                                      ih (some (.const c q)) e2 eEnd pEnd hw2 (hn1 ▸ hhn0) hhi2 hl
                                                    refine ⟨hwE, hhiE, fun x hx => hcE x (hsub1 x hx),
                                                      fun x hx => hiyE x (hsubIny x (hiy1 ▸ hx)),
                                                      hnE.trans hn1, hiE.trans hi1, htE.trans ht1, haE.trans ha1,
                                                      fun c' q' hmem => by
                                                        rcases List.mem_cons.mp hmem with h' | h'
                                                        · cases h'; exact hcE _ hcq1
                                                        · exact hcsE c' q' h',
                                                      fun v' c' q' pre suf heq => by
                                                        cases pre with
                                                        | nil => simp at heq
                                                        | cons _ pre' =>
                                                            simp only [List.cons_append, List.cons.injEq] at heq
                                                            exact hinyE v' c' q' pre' suf heq.2,
                                                      fun _ c' q' _ _ heq => by
                                                        cases heq; exact hiyE _ hcIny⟩
                                        | const _ _ =>
                                            simp only at hl
                                            cases hsp' : e0.setPrec c q with
                                            | error e => rw [hsp'] at hl; cases hl
                                            | ok e1 =>
                                                rw [hsp'] at hl
                                                dsimp only at hl
                                                obtain ⟨hw1, hcq1, hsub1, ha1, hn1, hi1, hiy1, ht1, _, _⟩ := envWF_setPrec hw0 hsp'
                                                obtain ⟨hwE, hhiE, hcE, hiyE, hnE, hiE, htE, haE, hcsE, hinyE, _⟩ :=
                                                  ih (some (.const c q)) e1 eEnd pEnd hw1 (hn1 ▸ hhn0) (hiy1 ▸ hhi0) hl
                                                refine ⟨hwE, hhiE, fun x hx => hcE x (hsub1 x hx),
                                                  fun x hx => hiyE x (hiy1 ▸ hx),
                                                  hnE.trans hn1, hiE.trans hi1, htE.trans ht1, haE.trans ha1,
                                                  fun c' q' hmem => by
                                                    rcases List.mem_cons.mp hmem with h' | h'
                                                    · cases h'; exact hcE _ hcq1
                                                    · exact hcsE c' q' h',
                                                  fun v' c' q' pre suf heq => by
                                                    cases pre with
                                                    | nil => simp at heq
                                                    | cons _ pre' =>
                                                        simp only [List.cons_append, List.cons.injEq] at heq
                                                        exact hinyE v' c' q' pre' suf heq.2,
                                                  fun _ _ _ _ hp _ => by cases hp⟩
                                    | none =>
                                        simp only at hl
                                        cases hsp' : e0.setPrec c q with
                                        | error e => rw [hsp'] at hl; cases hl
                                        | ok e1 =>
                                            rw [hsp'] at hl
                                            dsimp only at hl
                                            obtain ⟨hw1, hcq1, hsub1, ha1, hn1, hi1, hiy1, ht1, _, _⟩ := envWF_setPrec hw0 hsp'
                                            obtain ⟨hwE, hhiE, hcE, hiyE, hnE, hiE, htE, haE, hcsE, hinyE, _⟩ :=
                                              ih (some (.const c q)) e1 eEnd pEnd hw1 (hn1 ▸ hhn0) (hiy1 ▸ hhi0) hl
                                            refine ⟨hwE, hhiE, fun x hx => hcE x (hsub1 x hx),
                                              fun x hx => hiyE x (hiy1 ▸ hx),
                                              hnE.trans hn1, hiE.trans hi1, htE.trans ht1, haE.trans ha1,
                                              fun c' q' hmem => by
                                                rcases List.mem_cons.mp hmem with h' | h'
                                                · cases h'; exact hcE _ hcq1
                                                · exact hcsE c' q' h',
                                              fun v' c' q' pre suf heq => by
                                                cases pre with
                                                | nil => simp at heq
                                                | cons _ pre' =>
                                                    simp only [List.cons_append, List.cons.injEq] at heq
                                                    exact hinyE v' c' q' pre' suf heq.2,
                                              fun _ _ _ _ hp _ => by cases hp⟩
                          -- Now run the `for item in items` step from `(env1, none)`!
                          split at h
                          · cases h
                          · next pair hfor2 =>
                              rcases pair with ⟨env2, pend⟩
                              dsimp only at h
                              obtain ⟨hwf2, hhi2, hsubC2, _, hn2, hi2, htm2, _, hcs2, hiny2, _⟩ :=
                                hitems_loop items none env1 env2 pend hwf1 (hn1 ▸ hnotNota) (hiy1 ▸ hnotIny) (by
                                  refine Eq.trans ?_ hfor2
                                  congr 1
                                  funext item st
                                  rcases st with ⟨e, pr⟩
                                  cases item with
                                  | var _ => rfl
                                  | const c q =>
                                      cases pr with
                                      | none => dsimp only; cases e.setPrec c q <;> rfl
                                      | some p0 =>
                                          cases p0 with
                                          | const _ _ => dsimp only; cases e.setPrec c q <;> rfl
                                          | var _ =>
                                              dsimp only
                                              by_cases hb : ((e.notation? c).isSome || c == head) = true
                                              · simp [hb]
                                              · simp only [hb, Bool.false_eq_true, ↓reduceIte]
                                                cases e.setPrec c q <;> rfl)
                              have hlastStep : ∀ env3,
                                  (match items.getLast? with
                                   | some (.var _) => env2.setAssoc p true
                                   | _ => Except.ok env2) = .ok env3 →
                                  EnvWF env3 ∧
                                  (∀ x, x ∈ env2.consts → x ∈ env3.consts) ∧
                                  (∀ x, x ∈ env2.infixy → x ∈ env3.infixy) ∧
                                  (∀ v, items.getLast? = some (.var v) → (p, true) ∈ env3.assoc) ∧
                                  env3.notations = env.notations ∧ env3.infixes = env.infixes ∧
                                  env3.terms = env.terms ∧ head ∉ env3.infixy := by
                                intro env3 h3
                                cases hgl : items.getLast? with
                                | none =>
                                    simp only [hgl, Except.ok.injEq] at h3; subst env3
                                    exact ⟨hwf2, fun _ hx => hx, fun _ hx => hx, fun _ h' => (by cases h'),
                                      hn2.trans hn1, hi2.trans hi1, htm2.trans htm1, hhi2⟩
                                | some lastIt =>
                                    cases lastIt with
                                    | const _ _ =>
                                        simp only [hgl, Except.ok.injEq] at h3; subst env3
                                        exact ⟨hwf2, fun _ hx => hx, fun _ hx => hx, fun _ h' => (by cases h'),
                                          hn2.trans hn1, hi2.trans hi1, htm2.trans htm1, hhi2⟩
                                    | var lv =>
                                        simp only [hgl] at h3
                                        obtain ⟨hwf3, hass3, _, hc3, hn3, hi3, hiy3, htm3, _, _⟩ := envWF_setAssoc hwf2 h3
                                        exact ⟨hwf3, fun _ hx => hc3 ▸ hx, fun _ hx => hiy3 ▸ hx, fun _ _ => hass3,
                                          hn3.trans (hn2.trans hn1), hi3.trans (hi2.trans hi1),
                                          htm3.trans (htm2.trans htm1), hiy3 ▸ hhi2⟩
                              have ⟨env3, hlast, hfin⟩ : ∃ env3,
                                  (match items.getLast? with
                                   | some (.var _) => env2.setAssoc p true
                                   | _ => Except.ok env2) = .ok env3 ∧
                                  env' = { env3 with notations := env3.notations ++ [⟨head, p, f, lits⟩] } := by
                                cases hgl : items.getLast? with
                                | none =>
                                    rw [hgl] at h; exact ⟨env2, rfl, (Except.ok.inj h).symm⟩
                                | some lastIt =>
                                    cases lastIt with
                                    | const _ _ =>
                                        rw [hgl] at h; exact ⟨env2, rfl, (Except.ok.inj h).symm⟩
                                    | var lv =>
                                        rw [hgl] at h
                                        cases hsa' : env2.setAssoc p true with
                                        | error e => rw [hsa'] at h; cases h
                                        | ok e3 => rw [hsa'] at h; exact ⟨e3, rfl, (Except.ok.inj h).symm⟩
                              subst hfin
                              obtain ⟨hwf3, hsubC3, hsubI3, hlastAss, hn3, hi3, htm3, hhi3⟩ := hlastStep env3 hlast
                              have hlitsWF : LitsWF env3 p lits :=
                                hlwf_build env3
                                  (fun c q hmem => hsubC3 _ (hcs2 c q hmem))
                                  (fun v c q pre suf heq => hsubI3 _ (hiny2 v c q pre suf heq))
                                  (fun hgl => hlastAss _ hgl)
                              refine
                                { consts_nodup := hwf3.consts_nodup
                                  no_parens := hwf3.no_parens
                                  assoc_nodup := hwf3.assoc_nodup
                                  notations_nodup := by
                                    rw [List.map_append, List.map_singleton, List.nodup_append]
                                    exact ⟨hwf3.notations_nodup, List.nodup_singleton _, fun x hx y hy => by
                                      simp at hy; subst hy; rw [hn3] at hx; exact fun heq => hnotNota (heq ▸ hx)⟩
                                  infixes_nodup := hwf3.infixes_nodup
                                  terms_nodup := hwf3.terms_nodup
                                  sorts_nodup := hwf3.sorts_nodup
                                  term_sorts := hwf3.term_sorts
                                  notations_wf := fun m hm => by
                                    simp only [List.mem_append, List.mem_singleton] at hm
                                    rcases hm with hm | rfl
                                    · obtain ⟨h1, h2, h3, h4, h5⟩ := hwf3.notations_wf m hm
                                      exact ⟨h1, h2, h3, h4,
                                        litsWF_mono (e1 := env3) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h5⟩
                                    · refine ⟨hsubC3 _ (hsubC2 _ hhead1), hi3 ▸ hnotInf, hhi3,
                                        ⟨t, htm3 ▸ htMem, htName,
                                         fun i hi => hvarOnce i (List.mem_range.mpr (hlenEq ▸ hi)),
                                         fun i q hiq => hlenEq ▸ hidx_lt i q hiq⟩,
                                        litsWF_mono (e1 := env3) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) hlitsWF⟩
                                  infixes_wf := fun op hop => by
                                    obtain ⟨h1, h2, h3, h4⟩ := hwf3.infixes_wf op hop
                                    refine ⟨h1, h2, ?_, h4⟩
                                    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
                                    exact ⟨h3, fun heq => hnotInf (hi3 ▸ List.mem_map.mpr ⟨op, hop, heq⟩)⟩
                                  infixy_wf := fun c hc => by
                                    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
                                    exact ⟨hwf3.infixy_wf c hc, fun heq => hhi3 (heq ▸ hc)⟩
                                  coe_sigs := hwf3.coe_sigs
                                  coe_forest := hwf3.coe_forest
                                  coe_provable_unique := hwf3.coe_provable_unique }

/-! ## Section 3: Stage 2 Expression CFG Unambiguity Modulo `stripLifts` (`LeftSpine` Proof) -/

mutual
/-- Erase `lift.a.b` wrapper nodes from a Stage 2 expression tree. -/
def stripLifts (env : Env) : Tree → Tree
  | .leaf c x => .leaf c x
  | .node l kids =>
      if env.isLift l then
        match kids with
        | [k] => stripLifts env k
        | ks => .node l (stripLiftsList env ks)
      else
        .node l (stripLiftsList env kids)
termination_by t => sizeOf t

def stripLiftsList (env : Env) : List Tree → List Tree
  | [] => []
  | k :: ks => stripLifts env k :: stripLiftsList env ks
termination_by ks => sizeOf ks
end

@[simp]
theorem stripLiftsList_eq_map (env : Env) :
    ∀ (kids : List Tree), stripLiftsList env kids = kids.map (stripLifts env)
  | [] => by simp [stripLiftsList]
  | k :: ks => by simp [stripLiftsList, stripLiftsList_eq_map env ks]

@[simp]
theorem stripLifts_leaf (env : Env) (c x : String) :
    stripLifts env (.leaf c x) = .leaf c x := by
  rw [stripLifts.eq_def]

@[simp]
theorem stripLifts_node_of_false {env : Env} {l : String} (h : env.isLift l = false) (kids : List Tree) :
    stripLifts env (.node l kids) = .node l (kids.map (stripLifts env)) := by
  rw [stripLifts.eq_def]; simp [h]

@[simp]
theorem stripLifts_node_lift {env : Env} {l : String} (h : env.isLift l = true) (k : Tree) :
    stripLifts env (.node l [k]) = stripLifts env k := by
  rw [stripLifts.eq_def]; simp [h]

private theorem treeSize_pos : ∀ t : Tree, 0 < treeSize t
  | .leaf _ _ => by simp [treeSize]
  | .node _ _ => by simp [treeSize]

/-- `CanFollow env p next`: `next` is NOT an infix operator of precedence `≥ p`. -/
def CanFollow (env : Env) (p : Prec) (next : Option String) : Prop :=
  ∀ op ∈ env.infixes, next = some op.tok → Prec.lt (.num op.prec) p = true

theorem canFollow_mono {env : Env} {p q : Prec} {next : Option String}
    (hle : p.le q = true) (h : CanFollow env p next) : CanFollow env q next :=
  fun op hop hnext => prec_lt_of_lt_of_le (h op hop hnext) hle

theorem canFollow_max (env : Env) (next : Option String) : CanFollow env .max next :=
  fun op _ _ => prec_num_lt_max op.prec

theorem canFollow_none (env : Env) (p : Prec) : CanFollow env p none :=
  fun _ _ h => by cases h

private theorem prodOf_mem_grammar {env : Env} {scope : List String} {p : Prod}
    (hp : (env.grammar scope).prodOf? p.label = some p) : p ∈ (env.grammar scope).prods := by
  unfold Grammar.prodOf? at hp
  cases hf : (env.grammar scope).prods.filter (·.label == p.label) with
  | nil => rw [hf] at hp; cases hp
  | cons q rest =>
      cases rest with
      | nil =>
          rw [hf] at hp
          simp only [Option.some.injEq] at hp; subst hp
          have hmem : q ∈ (env.grammar scope).prods.filter (·.label == q.label) := by
            rw [hf]; exact List.mem_singleton_self _
          exact (List.mem_filter.mp hmem).1
      | cons _ _ => rw [hf] at hp; cases hp

private theorem isLift_false_of_ne_prefix {env : Env} {l : String}
    (h : ∀ a b, l ≠ liftLabel a b) : env.isLift l = false := by
  unfold Env.isLift
  cases hc : (env.levels.any fun a => env.levels.any fun b => a.lt b && liftLabel a b == l) with
  | false => rfl
  | true =>
      obtain ⟨a, _, hb⟩ := List.any_eq_true.mp hc
      obtain ⟨b, _, hab⟩ := List.any_eq_true.mp hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      exact absurd hab.2.symm (h a b)

private theorem str_prefix_ne {p1 p2 s1 s2 : String} (h : p1.toList.head? ≠ p2.toList.head?)
    (hp1 : p1.toList ≠ []) (hp2 : p2.toList ≠ []) : p1 ++ s1 ≠ p2 ++ s2 := by
  intro heq
  have hl := congrArg String.toList heq
  simp only [String.toList_append] at hl
  cases h1 : p1.toList with
  | nil => exact absurd h1 hp1
  | cons c1 t1 =>
      cases h2 : p2.toList with
      | nil => exact absurd h2 hp2
      | cons c2 t2 =>
          rw [h1, h2] at hl h
          simp only [List.cons_append, List.cons.injEq] at hl
          exact h (congrArg some hl.1)

private theorem isLift_paren (env : Env) : env.isLift "paren" = false :=
  isLift_false_of_ne_prefix (fun a b => by
    have h := str_prefix_ne (p1 := "paren") (p2 := "lift.") (s1 := "") (s2 := a.name ++ "." ++ b.name)
      (by decide) (by decide) (by decide)
    simpa [liftLabel, String.append_assoc] using h)

private theorem isLift_var (env : Env) : env.isLift "var" = false :=
  isLift_false_of_ne_prefix (fun a b => by
    have h := str_prefix_ne (p1 := "var") (p2 := "lift.") (s1 := "") (s2 := a.name ++ "." ++ b.name)
      (by decide) (by decide) (by decide)
    simpa [liftLabel, String.append_assoc] using h)

private theorem isLift_term (env : Env) (f : String) : env.isLift (termLabel f) = false :=
  isLift_false_of_ne_prefix (fun a b => by
    have h := str_prefix_ne (p1 := "app.") (p2 := "lift.") (s1 := f) (s2 := a.name ++ "." ++ b.name)
      (by decide) (by decide) (by decide)
    simpa [termLabel, liftLabel, String.append_assoc] using h)

private theorem isLift_nota (env : Env) (c : String) : env.isLift (notaLabel c) = false :=
  isLift_false_of_ne_prefix (fun a b => by
    have h := str_prefix_ne (p1 := "nota.") (p2 := "lift.") (s1 := c) (s2 := a.name ++ "." ++ b.name)
      (by decide) (by decide) (by decide)
    simpa [notaLabel, liftLabel, String.append_assoc] using h)

private theorem isLift_infix (env : Env) (c : String) : env.isLift (infixLabel c) = false :=
  isLift_false_of_ne_prefix (fun a b => by
    have h := str_prefix_ne (p1 := "infix.") (p2 := "lift.") (s1 := c) (s2 := a.name ++ "." ++ b.name)
      (by decide) (by decide) (by decide)
    simpa [infixLabel, liftLabel, String.append_assoc] using h)

private theorem isLift_lift {env : Env} {a b : Prec}
    (ha : a ∈ env.levels) (hb : b ∈ env.levels) (hlt : a.lt b = true) :
    env.isLift (liftLabel a b) = true := by
  unfold Env.isLift
  exact List.any_eq_true.mpr ⟨a, ha, List.any_eq_true.mpr ⟨b, hb, by simp [hlt]⟩⟩

private theorem di_g_nil {g : Grammar} {toks : List String} {kids : List Tree}
    (h : DerivesItems g [] toks kids) : toks = [] ∧ kids = [] := by
  cases h; exact ⟨rfl, rfl⟩

private theorem di_g_lit {g : Grammar} {s : String} {rest : List Sym} {toks : List String} {kids : List Tree}
    (h : DerivesItems g (.lit s :: rest) toks kids) :
    ∃ toks', toks = s :: toks' ∧ DerivesItems g rest toks' kids := by
  cases h with | lit _ hr => exact ⟨_, rfl, hr⟩

private theorem di_g_tok {g : Grammar} {c : String} {rest : List Sym} {toks : List String} {kids : List Tree}
    (h : DerivesItems g (.tok c :: rest) toks kids) :
    ∃ x toks' kids', toks = x :: toks' ∧ kids = .leaf c x :: kids' ∧
      g.inSort c x = true ∧ DerivesItems g rest toks' kids' := by
  cases h with | tok _ x _ hx hr => exact ⟨x, _, _, rfl, rfl, hx, hr⟩

private theorem di_g_nt {g : Grammar} {n : String} {rest : List Sym} {toks : List String} {kids : List Tree}
    (h : DerivesItems g (.nt n :: rest) toks kids) :
    ∃ sub toks' t kids', toks = sub ++ toks' ∧ kids = t :: kids' ∧
      Derives g n sub t ∧ DerivesItems g rest toks' kids' := by
  cases h with | nt _ hs hr => exact ⟨_, _, _, _, rfl, rfl, hs, hr⟩

/-- A non-lift, non-infix root derivation of `Math.Env.grammar`: `paren`, `var`, `term`, or `nota`. -/
inductive NonInfix (env : Env) (scope : List String) : Prec → List String → Tree → Prop where
  | paren {sub : List String} {child : Tree}
      (h : Derives (env.grammar scope) (lvl (.num 0)) sub child) :
      NonInfix env scope .max ("(" :: (sub ++ [")"])) (.node "paren" [child])
  | var {x : String}
      (hscope : scope.contains x = true) (hnc : env.isConst x = false) :
      NonInfix env scope .max [x] (.node "var" [.leaf "var" x])
  | termNullary {t : TermSig}
      (ht : t ∈ env.terms) (hns : scope.contains t.name = false) (hnc : env.isConst t.name = false)
      (hnull : t.args = []) :
      NonInfix env scope .max [t.name] (.node (termLabel t.name) [])
  | termApp {t : TermSig} {argToks : List String} {kids : List Tree}
      (ht : t ∈ env.terms) (hns : scope.contains t.name = false) (hnc : env.isConst t.name = false)
      (hne : t.args ≠ [])
      (hargs : DerivesItems (env.grammar scope) (t.args.map fun _ => Sym.nt (lvl .max)) argToks kids) :
      NonInfix env scope appPrec (t.name :: argToks) (.node (termLabel t.name) kids)
  | nota {n : Notation} {argToks : List String} {kids : List Tree}
      (hn : n ∈ env.notations)
      (hlits : DerivesItems (env.grammar scope) (n.lits.map litSym) argToks kids) :
      NonInfix env scope n.prec (n.head :: argToks) (.node (notaLabel n.head) kids)

/-- Left-nested Pratt infix spine extending `lhs` (at level `q`) to level `p`, tracking the
maximum child tree size `bound` for well-founded induction. -/
inductive InfixTail (env : Env) (scope : List String) (bound : Nat) (p : Prec) :
    Prec → Tree → List String → Tree → Prop where
  | nil {q : Prec} {t : Tree} (hle : p.le q = true) :
      InfixTail env scope bound p q t [] t
  | cons {q : Prec} {lhs : Tree} {op : Infix} {rToks tailToks : List String}
      {rTree finalTree : Tree}
      (hop : op ∈ env.infixes)
      (hl : (if op.right then Prec.num (op.prec + 1) else Prec.num op.prec).le q = true)
      (hr : Derives (env.grammar scope)
        (lvl (if op.right then .num op.prec else .num (op.prec + 1))) rToks rTree)
      (hrsz : treeSize rTree < bound)
      (hrest : InfixTail env scope bound p (.num op.prec)
        (.node (infixLabel op.tok) [lhs, stripLifts env rTree]) tailToks finalTree) :
      InfixTail env scope bound p q lhs (op.tok :: (rToks ++ tailToks)) finalTree

private theorem infixTail_weaken_bound {env : Env} {scope : List String} {b1 b2 : Nat}
    {q p : Prec} {lhs finalTree : Tree} {toks : List String}
    (hb : b1 ≤ b2) (h : InfixTail env scope b1 p q lhs toks finalTree) :
    InfixTail env scope b2 p q lhs toks finalTree := by
  induction h with
  | nil hle => exact .nil hle
  | cons hop hl hr hrsz _ ih => exact .cons hop hl hr (by omega) ih

private theorem infixTail_weaken_lvl {env : Env} {scope : List String} {bound : Nat}
    {q p1 p2 : Prec} {lhs finalTree : Tree} {toks : List String}
    (hle : p2.le p1 = true) (h : InfixTail env scope bound p1 q lhs toks finalTree) :
    InfixTail env scope bound p2 q lhs toks finalTree := by
  induction h with
  | nil hle' => exact .nil (prec_le_trans hle hle')
  | cons hop hl hr hrsz _ ih => exact .cons hop hl hr hrsz ih

private theorem infixTail_snoc {env : Env} {scope : List String} {bound : Nat}
    {q0 pmid : Prec} {lhs mid : Tree} {toks : List String}
    (h : InfixTail env scope bound pmid q0 lhs toks mid)
    {op : Infix} {rToks : List String} {rTree : Tree}
    (hop : op ∈ env.infixes)
    (hl : (if op.right then Prec.num (op.prec + 1) else Prec.num op.prec).le pmid = true)
    (hr : Derives (env.grammar scope)
      (lvl (if op.right then .num op.prec else .num (op.prec + 1))) rToks rTree)
    (hrsz : treeSize rTree < bound) :
    InfixTail env scope bound (.num op.prec) q0 lhs (toks ++ op.tok :: rToks)
      (.node (infixLabel op.tok) [mid, stripLifts env rTree]) := by
  induction h with
  | nil hle =>
      simpa using InfixTail.cons hop (prec_le_trans hl hle) hr hrsz (.nil (prec_le_refl _))
  | cons hop' hl' hr' hrsz' _ ih =>
      simpa [List.cons_append, List.append_assoc] using InfixTail.cons hop' hl' hr' hrsz' ih

private theorem infixTail_le_base {env : Env} {scope : List String} {bound : Nat}
    {q p : Prec} {lhs finalTree : Tree} {toks : List String}
    (h : InfixTail env scope bound p q lhs toks finalTree) : p.le q = true := by
  induction h with
  | nil hle => exact hle
  | @cons _ _ op _ _ _ _ _ hl _ _ _ ih =>
      have hop_le : Prec.le (.num op.prec) (if op.right then .num (op.prec + 1) else .num op.prec) = true := by
        cases op.right <;> simp [Prec.le]
      exact prec_le_trans ih (prec_le_trans hop_le hl)

private theorem treeSize_kid_lt {l : String} {k : Tree} {kids : List Tree} (hk : k ∈ kids) :
    treeSize k < treeSize (.node l kids) := by
  have hfold : ∀ (ks : List Tree) (acc : Nat), k ∈ ks →
      acc + treeSize k ≤ ks.foldl (fun a x => a + treeSize x) acc := by
    intro ks
    induction ks with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
        intro acc hm
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hm
        · have hmono : ∀ (ys : List Tree) (a : Nat), a ≤ ys.foldl (fun x y => x + treeSize y) a := by
            intro ys
            induction ys with
            | nil => intro a; exact Nat.le_refl a
            | cons y ys' ihy => intro a; simp only [List.foldl_cons]; have := ihy (a + treeSize y); omega
          exact hmono tl (acc + treeSize k)
        · have := ih (acc + treeSize hd) hm; omega
  have := hfold kids 0 hk
  simp only [treeSize]; omega

private theorem derivesItems_size_lt {g : Grammar} {l : String} {syms : List Sym}
    {toks : List String} {kids : List Tree} :
    DerivesItems g syms toks kids → ∀ k ∈ kids, treeSize k < treeSize (.node l kids) :=
  fun _ _ hk => treeSize_kid_lt hk

/-- **Pratt Spine Decomposition:** every Stage 2 derivation `Derives (env.grammar scope) (lvl p) toks t`
decomposes into a `NonInfix` base tree (size `≤ treeSize t`) plus an `InfixTail` whose every right
operand has size strictly `< treeSize t`. -/
private theorem derives_to_spine {env : Env} {scope : List String} :
    ∀ {p : Prec} {toks : List String} {t : Tree},
      Derives (env.grammar scope) (lvl p) toks t →
      ∃ q0 toks0 base tailToks,
        NonInfix env scope q0 toks0 base ∧
        toks = toks0 ++ tailToks ∧
        treeSize base ≤ treeSize t ∧
        InfixTail env scope (treeSize t) p q0 (stripLifts env base) tailToks (stripLifts env t) := by
  suffices key : ∀ (N : Nat) (p : Prec) (toks : List String) (t : Tree),
      treeSize t ≤ N →
      Derives (env.grammar scope) (lvl p) toks t →
      ∃ q0 toks0 base tailToks,
        NonInfix env scope q0 toks0 base ∧
        toks = toks0 ++ tailToks ∧
        treeSize base ≤ treeSize t ∧
        InfixTail env scope (treeSize t) p q0 (stripLifts env base) tailToks (stripLifts env t) from
    fun {p toks t} hd => key (treeSize t) p toks t (Nat.le_refl _) hd
  intro N
  induction N with
  | zero => intro _ _ t hsz _; have := treeSize_pos t; omega
  | succ N ih =>
      intro p toks t hsz hd
      generalize hs : lvl p = s at hd
      cases hd with
      | leaf _ _ hc _ =>
          have hvar : s = "var" := by
            have := List.mem_of_elem_eq_true hc
            simpa [Env.grammar] using this
          rw [hvar] at hs; exact absurd hs (lvl_ne_var p)
      | node prod hprod _ kids items =>
          have hmem := prodOf_mem_grammar hprod
          simp only [Env.grammar, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
            List.mem_filter, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((rfl | rfl) | ⟨tm, ⟨htm, hflt⟩, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨op, hop, rfl⟩) | ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
          · -- parenProd
            have hp : p = .max := lvl_injective hs; subst hp
            obtain ⟨_, rfl, i1⟩ := di_g_lit items
            obtain ⟨sub, _, ch, _, rfl, rfl, hch, i2⟩ := di_g_nt i1
            obtain ⟨_, rfl, i3⟩ := di_g_lit i2
            obtain ⟨rfl, rfl⟩ := di_g_nil i3
            exact ⟨.max, "(" :: (sub ++ [")"]), .node "paren" [ch], [],
              .paren hch, by simp, Nat.le_refl _, .nil (prec_le_refl _)⟩
          · -- varProd
            have hp : p = .max := lvl_injective hs; subst hp
            obtain ⟨x, _, _, rfl, rfl, hx, i1⟩ := di_g_tok items
            obtain ⟨rfl, rfl⟩ := di_g_nil i1
            simp only [Env.grammar, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hx
            exact ⟨.max, [x], .node "var" [.leaf "var" x], [],
              .var hx.1 hx.2, by simp, Nat.le_refl _, .nil (prec_le_refl _)⟩
          · -- termProd tm
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflt
            unfold termProd at hs items
            cases hargs : tm.args with
            | nil =>
                simp only [hargs, List.isEmpty_nil, ↓reduceIte] at hs items
                have hp : p = .max := lvl_injective hs; subst hp
                obtain ⟨_, rfl, i1⟩ := di_g_lit items
                obtain ⟨rfl, rfl⟩ := di_g_nil i1
                simp only [termProd, hargs, List.isEmpty_nil, ↓reduceIte]
                exact ⟨.max, [tm.name], .node (termLabel tm.name) [], [],
                  .termNullary htm hflt.1 hflt.2 hargs, by simp, Nat.le_refl _, .nil (prec_le_refl _)⟩
            | cons a0 as0 =>
                simp only [hargs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hs items
                have hp : p = appPrec := lvl_injective hs; subst hp
                obtain ⟨argToks, rfl, i1⟩ := di_g_lit items
                rw [← hargs] at i1
                simp only [termProd, hargs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                exact ⟨appPrec, tm.name :: argToks, .node (termLabel tm.name) kids, [],
                  .termApp htm hflt.1 hflt.2 (by simp [hargs]) i1, by simp, Nat.le_refl _, .nil (prec_le_refl _)⟩
          · -- notationProd m
            have hp : p = m.prec := lvl_injective hs; subst hp
            obtain ⟨argToks, rfl, i1⟩ := di_g_lit items
            dsimp only [notationProd]
            exact ⟨m.prec, m.head :: argToks, .node (notaLabel m.head) kids, [],
              .nota hm i1, by simp, Nat.le_refl _, .nil (prec_le_refl _)⟩
          · -- infixProd op
            have hp : p = .num op.prec := lvl_injective hs; subst hp
            dsimp only [infixProd] at hsz ⊢
            unfold infixProd at items
            set lslot : Prec := if op.right then .num (op.prec + 1) else .num op.prec
            set rslot : Prec := if op.right then .num op.prec else .num (op.prec + 1)
            have hitems' : DerivesItems (env.grammar scope) [.nt (lvl lslot), .lit op.tok, .nt (lvl rslot)] toks kids := by
              cases hrt : op.right <;> simp only [hrt, lslot, rslot, ↓reduceIte, Bool.false_eq_true] at items ⊢ <;> exact items
            obtain ⟨ltoks, _, ltree, _, rfl, rfl, hl, i1⟩ := di_g_nt hitems'
            obtain ⟨_, rfl, i2⟩ := di_g_lit i1
            obtain ⟨rtoks, _, rtree, _, rfl, rfl, hr, i3⟩ := di_g_nt i2
            obtain ⟨rfl, rfl⟩ := di_g_nil i3
            simp only [List.append_nil]
            have hlsz : treeSize ltree < treeSize (.node (infixLabel op.tok) [ltree, rtree]) :=
              treeSize_kid_lt (by simp)
            have hrsz : treeSize rtree < treeSize (.node (infixLabel op.tok) [ltree, rtree]) :=
              treeSize_kid_lt (by simp)
            obtain ⟨q0, toks0, base, tailToks, hbase, hltoks, hbsz, hspine⟩ :=
              ih lslot ltoks ltree (by omega) hl
            have hspine' := infixTail_weaken_bound (Nat.le_of_lt hlsz) hspine
            have hsnoc := infixTail_snoc hspine' hop (prec_le_refl _) hr hrsz
            have hstrip : stripLifts env (.node (infixLabel op.tok) [ltree, rtree]) =
                .node (infixLabel op.tok) [stripLifts env ltree, stripLifts env rtree] := by
              simp [isLift_infix]
            rw [← hstrip] at hsnoc
            exact ⟨q0, toks0, base, tailToks ++ op.tok :: rtoks, hbase,
              by rw [hltoks, List.append_assoc], by omega, hsnoc⟩
          · -- liftProd a b
            have hp : p = a := lvl_injective hs; subst hp
            dsimp only [liftProd] at hsz ⊢
            obtain ⟨sub, _, ch, _, rfl, rfl, hch, i1⟩ := di_g_nt items
            obtain ⟨rfl, rfl⟩ := di_g_nil i1
            simp only [List.append_nil]
            have hchsz : treeSize ch < treeSize (.node (liftLabel p b) [ch]) :=
              treeSize_kid_lt (by simp)
            obtain ⟨q0, toks0, base, tailToks, hbase, hsub, hbsz, hspine⟩ :=
              ih b sub ch (by omega) hch
            have hstrip : stripLifts env (.node (liftLabel p b) [ch]) = stripLifts env ch := by
              simp [isLift_lift ha hb hab]
            rw [← hstrip] at hspine
            exact ⟨q0, toks0, base, tailToks, hbase, hsub, by omega,
              infixTail_weaken_lvl (prec_le_of_lt hab) (infixTail_weaken_bound (Nat.le_of_lt hchsz) hspine)⟩

/-- `CanFollow` check right after a `NonInfix` base whose head level `q` is right-associative. -/
private theorem infixTail_canFollow_of_rassoc {env : Env} {scope : List String} {bound : Nat}
    {q p : Prec} {lhs finalTree : Tree} {tailToks r : List String}
    (hwf : EnvWF env)
    (hass : (q, true) ∈ env.assoc)
    (hspine : InfixTail env scope bound p q lhs tailToks finalTree)
    (hf : CanFollow env p r.head?) :
    CanFollow env q (tailToks ++ r).head? := by
  cases hspine with
  | nil hle =>
      simpa using canFollow_mono hle hf
  | @cons _ _ op _ _ _ _ hop hl _ _ _ =>
      intro op' hop' hhead
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      have hopeq : op' = op := eq_of_map_nodup hwf.infixes_nodup hop' hop hhead.symm
      subst hopeq
      obtain ⟨_, hopAss, _, _⟩ := hwf.infixes_wf op' hop'
      cases hrt : op'.right with
      | true =>
          simp only [hrt, ↓reduceIte] at hl
          cases q with
          | max => exact prec_num_lt_max op'.prec
          | num n =>
              rw [prec_num_le_iff] at hl
              exact (prec_num_lt_iff op'.prec n).mpr (by omega)
      | false =>
          simp only [hrt, Bool.false_eq_true, ↓reduceIte] at hl
          rw [prec_lt_iff]
          refine ⟨hl, fun heq => ?_⟩
          rw [heq] at hopAss
          have htf := pair_eq_of_nodup hwf.assoc_nodup hass hopAss
          rw [hrt] at htf; exact Bool.noConfusion htf

/-- `CanFollow` check right after the right operand of an infix `op` inside an `InfixTail`. -/
private theorem infixTail_canFollow_of_rslot {env : Env} {scope : List String} {bound : Nat}
    {p : Prec} {lhs finalTree : Tree} {op : Infix} {tailToks r : List String}
    (hwf : EnvWF env) (hop : op ∈ env.infixes)
    (hspine : InfixTail env scope bound p (.num op.prec) lhs tailToks finalTree)
    (hf : CanFollow env p r.head?) :
    CanFollow env (if op.right then .num op.prec else .num (op.prec + 1)) (tailToks ++ r).head? := by
  have hopAss := (hwf.infixes_wf op hop).2.1
  cases hrt : op.right with
  | true =>
      simp only [↓reduceIte]
      rw [hrt] at hopAss
      exact infixTail_canFollow_of_rassoc hwf hopAss hspine hf
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hspine with
      | nil hle =>
          exact canFollow_mono (prec_le_trans hle (by simp [Prec.le])) hf
      | @cons _ _ op2 _ _ _ _ hop2 hl2 _ _ _ =>
          intro op' hop' hhead
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          have hopeq : op' = op2 := eq_of_map_nodup hwf.infixes_nodup hop' hop2 hhead.symm
          subst hopeq
          have hop2_le : Prec.le (.num op'.prec) (if op'.right then .num (op'.prec + 1) else .num op'.prec) = true := by
            cases op'.right <;> simp [Prec.le]
          have hle2 : Prec.le (.num op'.prec) (.num op.prec) = true := prec_le_trans hop2_le hl2
          rw [prec_num_le_iff] at hle2
          exact (prec_num_lt_iff op'.prec (op.prec + 1)).mpr (by omega)

private theorem isConst_of_mem {env : Env} {c : String} {q : Prec} (h : (c, q) ∈ env.consts) :
    env.isConst c = true := by
  unfold Env.isConst
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨(c, q), h, beq_self_eq_true c⟩

/-- **Stage 2 Expression CFG Unambiguity Modulo `stripLifts`:**
Under `EnvWF env`, any two derivations of `Math.Env.grammar` at the same precedence `p` whose
token lists share a prefix equation `toks1 ++ r1 = toks2 ++ r2` with `CanFollow env p` lookaheads
consume the exact same tokens and produce identical trees modulo `stripLifts`. -/
theorem exprDerives_unique {env : Env} {scope : List String} (hwf : EnvWF env) :
    ∀ (p : Prec) (toks1 toks2 r1 r2 : List String) (t1 t2 : Tree),
      Derives (env.grammar scope) (lvl p) toks1 t1 →
      Derives (env.grammar scope) (lvl p) toks2 t2 →
      toks1 ++ r1 = toks2 ++ r2 →
      CanFollow env p r1.head? →
      CanFollow env p r2.head? →
      toks1 = toks2 ∧ stripLifts env t1 = stripLifts env t2 := by
  suffices key : ∀ (N : Nat) (p : Prec) (toks1 toks2 r1 r2 : List String) (t1 t2 : Tree),
      treeSize t1 + treeSize t2 ≤ N →
      Derives (env.grammar scope) (lvl p) toks1 t1 →
      Derives (env.grammar scope) (lvl p) toks2 t2 →
      toks1 ++ r1 = toks2 ++ r2 →
      CanFollow env p r1.head? →
      CanFollow env p r2.head? →
      toks1 = toks2 ∧ stripLifts env t1 = stripLifts env t2 from
    fun p toks1 toks2 r1 r2 t1 t2 h1 h2 heq hf1 hf2 =>
      key (treeSize t1 + treeSize t2) p toks1 toks2 r1 r2 t1 t2 (Nat.le_refl _) h1 h2 heq hf1 hf2
  intro N
  induction N with
  | zero => intro _ _ _ _ _ t1 _ hsz; have := treeSize_pos t1; omega
  | succ N ih =>
      intro p toks1 toks2 r1 r2 t1 t2 hsz h1 h2 heq hf1 hf2
      -- Step 1: Decompose both derivations via Pratt LeftSpine
      obtain ⟨q1, toks01, base1, tail1, hbase1, rfl, hbsz1, hsp1⟩ := derives_to_spine h1
      obtain ⟨q2, toks02, base2, tail2, hbase2, rfl, hbsz2, hsp2⟩ := derives_to_spine h2
      have heq' : toks01 ++ (tail1 ++ r1) = toks02 ++ (tail2 ++ r2) := by
        simpa [List.append_assoc] using heq
      -- Helper: unique matching of `DerivesItems` on `t.args.map (fun _ => .nt (lvl .max))`
      have matchMaxArgs : ∀ (n : Nat) (a1 a2 s1 s2 : List String) (k1 k2 : List Tree),
          (∀ c ∈ k1, treeSize c < treeSize t1) →
          (∀ c ∈ k2, treeSize c < treeSize t2) →
          DerivesItems (env.grammar scope) ((List.replicate n ()).map fun _ => Sym.nt (lvl .max)) a1 k1 →
          DerivesItems (env.grammar scope) ((List.replicate n ()).map fun _ => Sym.nt (lvl .max)) a2 k2 →
          a1 ++ s1 = a2 ++ s2 →
          a1 = a2 ∧ k1.map (stripLifts env) = k2.map (stripLifts env) := by
        intro n
        induction n with
        | zero =>
            intro a1 a2 _ _ k1 k2 _ _ ha1 ha2 _
            obtain ⟨rfl, rfl⟩ := di_g_nil ha1; obtain ⟨rfl, rfl⟩ := di_g_nil ha2; exact ⟨rfl, rfl⟩
        | succ m ihm =>
            intro a1 a2 s1 s2 k1 k2 hsz1 hsz2 ha1 ha2 heqa
            simp only [List.replicate_succ, List.map_cons] at ha1 ha2
            obtain ⟨sub1, rest1, c1, ks1, rfl, rfl, hc1, hr1⟩ := di_g_nt ha1
            obtain ⟨sub2, rest2, c2, ks2, rfl, rfl, hc2, hr2⟩ := di_g_nt ha2
            have h1lt : treeSize c1 < treeSize t1 := hsz1 c1 List.mem_cons_self
            have h2lt : treeSize c2 < treeSize t2 := hsz2 c2 List.mem_cons_self
            have hceqa : sub1 ++ (rest1 ++ s1) = sub2 ++ (rest2 ++ s2) := by
              simpa [List.append_assoc] using heqa
            obtain ⟨rfl, hstripC⟩ := ih .max sub1 sub2 (rest1 ++ s1) (rest2 ++ s2) c1 c2
              (by omega) hc1 hc2 hceqa (canFollow_max env _) (canFollow_max env _)
            have htaila : rest1 ++ s1 = rest2 ++ s2 := List.append_cancel_left hceqa
            obtain ⟨rfl, hstripKs⟩ := ihm rest1 rest2 s1 s2 ks1 ks2
              (fun c hc => hsz1 c (List.mem_cons_of_mem _ hc))
              (fun c hc => hsz2 c (List.mem_cons_of_mem _ hc)) hr1 hr2 htaila
            exact ⟨rfl, by simp [hstripC, hstripKs]⟩
      -- Helper: unique matching of `DerivesItems` on `lits.map litSym` under `LitsWF`
      have matchLits : ∀ (lits : List Lit) (nq : Prec) (a1 a2 s1 s2 : List String) (k1 k2 : List Tree),
          LitsWF env nq lits →
          (∀ c ∈ k1, treeSize c < treeSize t1) →
          (∀ c ∈ k2, treeSize c < treeSize t2) →
          DerivesItems (env.grammar scope) (lits.map litSym) a1 k1 →
          DerivesItems (env.grammar scope) (lits.map litSym) a2 k2 →
          a1 ++ s1 = a2 ++ s2 →
          ((nq, true) ∈ env.assoc → CanFollow env nq s1.head? ∧ CanFollow env nq s2.head?) →
          a1 = a2 ∧ k1.map (stripLifts env) = k2.map (stripLifts env) := by
        intro lits nq
        induction lits with
        | nil =>
            intro a1 a2 _ _ k1 k2 _ _ _ ha1 ha2 _ _
            obtain ⟨rfl, rfl⟩ := di_g_nil ha1; obtain ⟨rfl, rfl⟩ := di_g_nil ha2; exact ⟨rfl, rfl⟩
        | cons l ls ihl =>
            intro a1 a2 s1 s2 k1 k2 hlwf hsz1 hsz2 ha1 ha2 heqa hcf
            cases hlwf with
            | @const c _ _ hrest =>
                simp only [List.map_cons, litSym] at ha1 ha2
                obtain ⟨r1', rfl, hr1⟩ := di_g_lit ha1
                obtain ⟨r2', rfl, hr2⟩ := di_g_lit ha2
                simp only [List.cons_append, List.cons.injEq, true_and] at heqa
                obtain ⟨rfl, hks⟩ := ihl r1' r2' s1 s2 k1 k2 hrest hsz1 hsz2 hr1 hr2 heqa hcf
                exact ⟨rfl, hks⟩
            | @varLast i hass =>
                simp only [List.map_cons, List.map_nil, litSym] at ha1 ha2
                obtain ⟨sub1, _, c1, _, rfl, rfl, hc1, hr1⟩ := di_g_nt ha1
                obtain ⟨rfl, rfl⟩ := di_g_nil hr1
                obtain ⟨sub2, _, c2, _, rfl, rfl, hc2, hr2⟩ := di_g_nt ha2
                obtain ⟨rfl, rfl⟩ := di_g_nil hr2
                simp only [List.append_nil] at heqa ⊢
                have h1lt := hsz1 c1 List.mem_cons_self
                have h2lt := hsz2 c2 List.mem_cons_self
                have ⟨hcf1, hcf2⟩ := hcf hass
                obtain ⟨rfl, hsc⟩ := ih nq sub1 sub2 s1 s2 c1 c2 (by omega) hc1 hc2 heqa hcf1 hcf2
                exact ⟨rfl, by simp [hsc]⟩
            | @varVar i j q' rest hrest =>
                simp only [List.map_cons, litSym] at ha1 ha2
                obtain ⟨sub1, r1', c1, ks1, rfl, rfl, hc1, hr1⟩ := di_g_nt ha1
                obtain ⟨sub2, r2', c2, ks2, rfl, rfl, hc2, hr2⟩ := di_g_nt ha2
                have h1lt := hsz1 c1 List.mem_cons_self
                have h2lt := hsz2 c2 List.mem_cons_self
                have hceqa : sub1 ++ (r1' ++ s1) = sub2 ++ (r2' ++ s2) := by
                  simpa [List.append_assoc] using heqa
                obtain ⟨rfl, hsc⟩ := ih .max sub1 sub2 (r1' ++ s1) (r2' ++ s2) c1 c2
                  (by omega) hc1 hc2 hceqa (canFollow_max env _) (canFollow_max env _)
                have htaila : r1' ++ s1 = r2' ++ s2 := List.append_cancel_left hceqa
                obtain ⟨rfl, hks⟩ := ihl r1' r2' s1 s2 ks1 ks2 hrest
                  (fun c hc => hsz1 c (List.mem_cons_of_mem _ hc))
                  (fun c hc => hsz2 c (List.mem_cons_of_mem _ hc)) hr1 hr2 htaila hcf
                exact ⟨rfl, by simp [hsc, hks]⟩
            | @varConst i m c rest hcm _ hrest =>
                simp only [List.map_cons, litSym] at ha1 ha2
                obtain ⟨sub1, r1', c1, ks1, rfl, rfl, hc1, hr1⟩ := di_g_nt ha1
                obtain ⟨sub2, r2', c2, ks2, rfl, rfl, hc2, hr2⟩ := di_g_nt ha2
                obtain ⟨t1', ht1', _⟩ := di_g_lit hr1
                obtain ⟨t2', ht2', _⟩ := di_g_lit hr2
                have h1lt := hsz1 c1 List.mem_cons_self
                have h2lt := hsz2 c2 List.mem_cons_self
                have hceqa : sub1 ++ (r1' ++ s1) = sub2 ++ (r2' ++ s2) := by
                  simpa [List.append_assoc] using heqa
                have hcfC : CanFollow env (.num (m + 1)) (some c) := by
                  intro op hop htok
                  cases Option.some.inj htok
                  have hopc := (hwf.infixes_wf op hop).1
                  have hpeq := pair_eq_of_nodup hwf.consts_nodup hopc hcm
                  cases hpeq
                  exact (prec_num_lt_iff op.prec (op.prec + 1)).mpr (Nat.lt_succ_self op.prec)
                have hcf1 : CanFollow env (.num (m + 1)) (r1' ++ s1).head? := by
                  rw [ht1']; exact hcfC
                have hcf2 : CanFollow env (.num (m + 1)) (r2' ++ s2).head? := by
                  rw [ht2']; exact hcfC
                obtain ⟨rfl, hsc⟩ := ih (.num (m + 1)) sub1 sub2 (r1' ++ s1) (r2' ++ s2) c1 c2
                  (by omega) hc1 hc2 hceqa hcf1 hcf2
                have htaila : r1' ++ s1 = r2' ++ s2 := List.append_cancel_left hceqa
                obtain ⟨rfl, hks⟩ := ihl r1' r2' s1 s2 ks1 ks2 hrest
                  (fun c hc => hsz1 c (List.mem_cons_of_mem _ hc))
                  (fun c hc => hsz2 c (List.mem_cons_of_mem _ hc)) hr1 hr2 htaila hcf
                exact ⟨rfl, by simp [hsc, hks]⟩
      -- Step 2: Compare the two `NonInfix` bases (4-way first-token disjointness!)
      have hbase_eq : toks01 = toks02 ∧ stripLifts env base1 = stripLifts env base2 ∧ q1 = q2 := by
        cases hbase1 with
        | @paren sub1 ch1 hch1 =>
            cases hbase2 with
            | @paren sub2 ch2 hch2 =>
                simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq'
                have h1lt : treeSize ch1 < treeSize t1 := by
                  have := treeSize_kid_lt (l := "paren") (k := ch1) (kids := [ch1]) List.mem_cons_self; omega
                have h2lt : treeSize ch2 < treeSize t2 := by
                  have := treeSize_kid_lt (l := "paren") (k := ch2) (kids := [ch2]) List.mem_cons_self; omega
                have hcfRp : CanFollow env (.num 0) (some ")") := fun op hop htok => by
                  have htok' : op.tok = ")" := (Option.some.inj htok).symm
                  exact absurd htok' (hwf.no_parens _ _ (hwf.infixes_wf op hop).1).2
                obtain ⟨rfl, hsc⟩ := ih (.num 0) sub1 sub2 (")" :: (tail1 ++ r1)) (")" :: (tail2 ++ r2))
                  ch1 ch2 (by omega) hch1 hch2 heq' hcfRp hcfRp
                exact ⟨rfl, by simp [isLift_paren, hsc], rfl⟩
            | @var x2 _ hnc2 =>
                have hx := (List.cons.inj heq').1; subst hx
                simp [Env.isConst] at hnc2
            | @termNullary tm2 _ _ hnc2 _ =>
                have hx := (List.cons.inj heq').1; rw [← hx] at hnc2
                simp [Env.isConst] at hnc2
            | @termApp tm2 _ _ _ _ hnc2 _ _ =>
                have hx := (List.cons.inj heq').1; rw [← hx] at hnc2
                simp [Env.isConst] at hnc2
            | @nota n2 _ _ hn2 _ =>
                have hx := (List.cons.inj heq').1
                exact absurd hx.symm (hwf.no_parens _ _ (hwf.notations_wf n2 hn2).1).1
        | @var x1 hs1 hnc1 =>
            cases hbase2 with
            | paren =>
                have hx := (List.cons.inj heq').1; subst hx; simp [Env.isConst] at hnc1
            | var =>
                have hx := (List.cons.inj heq').1; subst hx; exact ⟨rfl, rfl, rfl⟩
            | @termNullary tm2 _ hns2 _ _ =>
                have hx := (List.cons.inj heq').1; rw [← hx, hs1] at hns2; exact Bool.noConfusion hns2
            | @termApp tm2 _ _ _ hns2 _ _ _ =>
                have hx := (List.cons.inj heq').1; rw [← hx, hs1] at hns2; exact Bool.noConfusion hns2
            | @nota n2 _ _ hn2 _ =>
                have hx := (List.cons.inj heq').1; subst hx
                have hic := isConst_of_mem (hwf.notations_wf n2 hn2).1
                rw [hic] at hnc1; exact Bool.noConfusion hnc1
        | @termNullary tm1 htm1 hns1 hnc1 hnull1 =>
            cases hbase2 with
            | paren =>
                have hx := (List.cons.inj heq').1; rw [hx] at hnc1; simp [Env.isConst] at hnc1
            | @var x2 hs2 _ =>
                have hx := (List.cons.inj heq').1; rw [hx, hs2] at hns1; exact Bool.noConfusion hns1
            | @termNullary tm2 htm2 _ _ _ =>
                have hx := (List.cons.inj heq').1
                have heqt := eq_of_map_nodup hwf.terms_nodup htm1 htm2 hx
                subst heqt; exact ⟨rfl, rfl, rfl⟩
            | @termApp tm2 _ _ htm2 _ _ hne2 _ =>
                have hx := (List.cons.inj heq').1
                have heqt := eq_of_map_nodup hwf.terms_nodup htm1 htm2 hx
                subst heqt; exact absurd hnull1 hne2
            | @nota n2 _ _ hn2 _ =>
                have hx := (List.cons.inj heq').1
                have hic := isConst_of_mem (hwf.notations_wf n2 hn2).1
                rw [hx, hic] at hnc1; exact Bool.noConfusion hnc1
        | @termApp tm1 _ _ htm1 hns1 hnc1 hne1 hargs1 =>
            cases hbase2 with
            | paren =>
                have hx := (List.cons.inj heq').1; rw [hx] at hnc1; simp [Env.isConst] at hnc1
            | @var x2 hs2 _ =>
                have hx := (List.cons.inj heq').1; rw [hx, hs2] at hns1; exact Bool.noConfusion hns1
            | @termNullary tm2 htm2 _ _ hnull2 =>
                have hx := (List.cons.inj heq').1
                have heqt := eq_of_map_nodup hwf.terms_nodup htm1 htm2 hx
                subst heqt; exact absurd hnull2 hne1
            | @termApp tm2 _ _ htm2 _ _ _ hargs2 =>
                obtain ⟨hx, htail⟩ := List.cons.inj heq'
                have heqt := eq_of_map_nodup hwf.terms_nodup htm1 htm2 hx
                subst heqt
                have hmapEq : (tm1.args.map fun _ => Sym.nt (lvl .max)) =
                    (List.replicate tm1.args.length ()).map fun _ => Sym.nt (lvl .max) := by
                  simp
                rw [hmapEq] at hargs1 hargs2
                obtain ⟨rfl, hks⟩ := matchMaxArgs tm1.args.length _ _ (tail1 ++ r1) (tail2 ++ r2) _ _
                  (fun c hc => Nat.lt_of_lt_of_le (treeSize_kid_lt hc) hbsz1)
                  (fun c hc => Nat.lt_of_lt_of_le (treeSize_kid_lt hc) hbsz2)
                  hargs1 hargs2 htail
                exact ⟨rfl, by simp [isLift_term, hks], rfl⟩
            | @nota n2 _ _ hn2 _ =>
                have hx := (List.cons.inj heq').1
                have hic := isConst_of_mem (hwf.notations_wf n2 hn2).1
                rw [hx, hic] at hnc1; exact Bool.noConfusion hnc1
        | @nota n1 argToks1 kids1 hn1 hlits1 =>
            cases hbase2 with
            | paren =>
                have hx := (List.cons.inj heq').1
                exact absurd hx (hwf.no_parens _ _ (hwf.notations_wf n1 hn1).1).1
            | @var x2 _ hnc2 =>
                have hx := (List.cons.inj heq').1; subst hx
                have hic := isConst_of_mem (hwf.notations_wf n1 hn1).1
                rw [hic] at hnc2; exact Bool.noConfusion hnc2
            | @termNullary tm2 _ _ hnc2 _ =>
                have hx := (List.cons.inj heq').1
                have hic := isConst_of_mem (hwf.notations_wf n1 hn1).1
                rw [← hx, hic] at hnc2; exact Bool.noConfusion hnc2
            | @termApp tm2 _ _ _ _ hnc2 _ _ =>
                have hx := (List.cons.inj heq').1
                have hic := isConst_of_mem (hwf.notations_wf n1 hn1).1
                rw [← hx, hic] at hnc2; exact Bool.noConfusion hnc2
            | @nota n2 argToks2 kids2 hn2 hlits2 =>
                obtain ⟨hx, htail⟩ := List.cons.inj heq'
                have heqn := eq_of_map_nodup hwf.notations_nodup hn1 hn2 hx
                subst heqn
                have hlwf := (hwf.notations_wf n1 hn1).2.2.2.2
                obtain ⟨rfl, hks⟩ := matchLits n1.lits n1.prec argToks1 argToks2 (tail1 ++ r1) (tail2 ++ r2)
                  kids1 kids2 hlwf
                  (fun c hc => Nat.lt_of_lt_of_le (treeSize_kid_lt hc) hbsz1)
                  (fun c hc => Nat.lt_of_lt_of_le (treeSize_kid_lt hc) hbsz2)
                  hlits1 hlits2 htail
                  (fun hass => ⟨infixTail_canFollow_of_rassoc hwf hass hsp1 hf1,
                                infixTail_canFollow_of_rassoc hwf hass hsp2 hf2⟩)
                exact ⟨rfl, by simp [isLift_nota, hks], rfl⟩
      -- Step 3: Cancel `toks01 = toks02` and compare the two `InfixTail`s!
      obtain ⟨rfl, hstripBase, rfl⟩ := hbase_eq
      have htailEq : tail1 ++ r1 = tail2 ++ r2 := List.append_cancel_left heq'
      rw [hstripBase] at hsp1
      have matchTails : ∀ {q : Prec} {lhs : Tree} {tl1 tl2 : List String} {f1 f2 : Tree},
          InfixTail env scope (treeSize t1) p q lhs tl1 f1 →
          InfixTail env scope (treeSize t2) p q lhs tl2 f2 →
          tl1 ++ r1 = tl2 ++ r2 →
          tl1 = tl2 ∧ f1 = f2 := by
        intro q lhs tl1 tl2 f1 f2 hs1 hs2 hteq
        induction hs1 generalizing tl2 f2 with
        | nil _ =>
            cases hs2 with
            | nil _ => exact ⟨rfl, rfl⟩
            | @cons _ _ op2 _ _ _ _ hop2 _ _ _ hrest2 =>
                have hple : Prec.le p (.num op2.prec) = true := infixTail_le_base hrest2
                simp only [List.nil_append, List.cons_append] at hteq
                have hlt := hf1 op2 hop2 (by rw [hteq]; rfl)
                have hbad := prec_lt_of_le_of_lt hple hlt
                exact absurd rfl ((prec_lt_iff _ _).mp hbad).2
        | @cons _ _ op1 rToks1 tail1' rTree1 final1 hop1 _ hr1 hrsz1 hrest1 ihsp =>
            cases hs2 with
            | nil _ =>
                have hple : Prec.le p (.num op1.prec) = true := infixTail_le_base hrest1
                simp only [List.nil_append, List.cons_append] at hteq
                have hlt := hf2 op1 hop1 (by rw [← hteq]; rfl)
                have hbad := prec_lt_of_le_of_lt hple hlt
                exact absurd rfl ((prec_lt_iff _ _).mp hbad).2
            | @cons _ _ op2 rToks2 tail2' rTree2 final2 hop2 _ hr2 hrsz2 hrest2 =>
                simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hteq
                obtain ⟨htokEq, hrEq⟩ := hteq
                have hopeq := eq_of_map_nodup hwf.infixes_nodup hop1 hop2 htokEq
                subst hopeq
                have hcf1 := infixTail_canFollow_of_rslot hwf hop1 hrest1 hf1
                have hcf2 := infixTail_canFollow_of_rslot hwf hop1 hrest2 hf2
                obtain ⟨rfl, hstripR⟩ := ih (if op1.right then .num op1.prec else .num (op1.prec + 1))
                  rToks1 rToks2 (tail1' ++ r1) (tail2' ++ r2) rTree1 rTree2
                  (by omega) hr1 hr2 hrEq hcf1 hcf2
                have hrestEq : tail1' ++ r1 = tail2' ++ r2 := List.append_cancel_left hrEq
                rw [hstripR] at hrest1 ihsp
                obtain ⟨rfl, rfl⟩ := ihsp hrest2 hrestEq
                exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hfinal⟩ := matchTails hsp1 hsp2 htailEq
      exact ⟨rfl, hfinal⟩

/-- **Stage 2 Whole-Math-String Unambiguity:** any math token list has at most one `lvl 0`
derivation tree modulo `stripLifts`. -/
theorem mathExprDerives_unique {env : Env} {scope : List String} (hwf : EnvWF env)
    {toks : List String} {t1 t2 : Tree}
    (h1 : Derives (env.grammar scope) (lvl (.num 0)) toks t1)
    (h2 : Derives (env.grammar scope) (lvl (.num 0)) toks t2) :
    stripLifts env t1 = stripLifts env t2 :=
  (exprDerives_unique hwf (.num 0) toks toks [] [] t1 t2 h1 h2 rfl
    (canFollow_none env _) (canFollow_none env _)).2

/-! ## Section 4: `elabTree` Invariance Under `stripLifts` & Expression Elaboration Uniqueness -/

/-- Every lift node in a valid derivation of `env.grammar` has exactly one child, so `elabTree`
gives the exact same result on `t` and `stripLifts env t`. -/
theorem elabTree_stripLifts_eq {env : Env} {scope : List Var} :
    ∀ {s : String} {toks : List String} {t : Tree},
      Derives (env.grammar (scope.map Var.name)) s toks t →
      elabTree env scope t = elabTree env scope (stripLifts env t) := by
  suffices key : ∀ (N : Nat) (s : String) (toks : List String) (t : Tree),
      treeSize t ≤ N →
      Derives (env.grammar (scope.map Var.name)) s toks t →
      elabTree env scope t = elabTree env scope (stripLifts env t) from
    fun {s toks t} h => key (treeSize t) s toks t (Nat.le_refl _) h
  intro N
  induction N with
  | zero => intro _ _ t hsz _; have := treeSize_pos t; omega
  | succ N ih =>
      intro s toks t hsz hd
      cases hd with
      | leaf _ _ _ _ => simp
      | node prod hprod _ kids items =>
          have hmem := prodOf_mem_grammar hprod
          have helabKids : ∀ (syms : List Sym) (ts : List String) (ks : List Tree),
              DerivesItems (env.grammar (scope.map Var.name)) syms ts ks →
              (∀ k ∈ ks, treeSize k < treeSize (.node prod.label kids)) →
              elabTrees env scope ks = elabTrees env scope (ks.map (stripLifts env)) := by
            intro syms
            induction syms with
            | nil =>
                intro ts ks hdi _
                obtain ⟨_, rfl⟩ := di_g_nil hdi; rfl
            | cons sym rest ihd =>
                intro ts ks hdi hlt
                cases sym with
                | lit s =>
                    obtain ⟨ts', _, hrest⟩ := di_g_lit hdi
                    exact ihd ts' ks hrest hlt
                | tok c =>
                    obtain ⟨x, ts', ks', _, rfl, _, hrest⟩ := di_g_tok hdi
                    simp only [List.map_cons, elabTrees, stripLifts_leaf]
                    rw [ihd ts' ks' hrest (fun k hk => hlt k (List.mem_cons_of_mem _ hk))]
                | nt n =>
                    obtain ⟨sub, ts', k, ks', _, rfl, hsub, hrest⟩ := di_g_nt hdi
                    have hklt := hlt k List.mem_cons_self
                    simp only [List.map_cons, elabTrees]
                    rw [ih n sub k (by omega) hsub, ihd ts' ks' hrest (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
                | eof => cases hdi
          simp only [Env.grammar, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
            List.mem_filter, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((rfl | rfl) | ⟨tm, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨op, _, rfl⟩) | ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
          · -- paren
            have hk := helabKids _ _ kids items (fun k hk => treeSize_kid_lt hk)
            dsimp only [parenProd]
            rw [stripLifts_node_of_false (isLift_paren env)]
            conv_lhs => unfold elabTree
            conv_rhs => unfold elabTree
            simp [hk]
          · -- var
            obtain ⟨x, _, _, _, rfl, _, i1⟩ := di_g_tok items
            obtain ⟨_, rfl⟩ := di_g_nil i1
            dsimp only [varProd]
            simp [isLift_var]
          · -- term
            have hk := helabKids _ _ kids items (fun k hk => treeSize_kid_lt hk)
            unfold termProd
            split
            · dsimp only
              rw [stripLifts_node_of_false (isLift_term env tm.name)]
              have hne : (termLabel tm.name == "var") = false := beq_false_of_ne (by
                simpa [termLabel] using str_prefix_ne (p1 := "app.") (p2 := "var") (s1 := tm.name) (s2 := "")
                  (by decide) (by decide) (by decide))
              conv_lhs => unfold elabTree
              conv_rhs => unfold elabTree
              simp [hne, hk]
            · dsimp only
              rw [stripLifts_node_of_false (isLift_term env tm.name)]
              have hne : (termLabel tm.name == "var") = false := beq_false_of_ne (by
                simpa [termLabel] using str_prefix_ne (p1 := "app.") (p2 := "var") (s1 := tm.name) (s2 := "")
                  (by decide) (by decide) (by decide))
              conv_lhs => unfold elabTree
              conv_rhs => unfold elabTree
              simp [hne, hk]
          · -- nota
            have hk := helabKids _ _ kids items (fun k hk => treeSize_kid_lt hk)
            dsimp only [notationProd]
            rw [stripLifts_node_of_false (isLift_nota env m.head)]
            have hne : (notaLabel m.head == "var") = false := beq_false_of_ne (by
              simpa [notaLabel] using str_prefix_ne (p1 := "nota.") (p2 := "var") (s1 := m.head) (s2 := "")
                (by decide) (by decide) (by decide))
            conv_lhs => unfold elabTree
            conv_rhs => unfold elabTree
            simp [hne, hk]
          · -- infix
            have hk := helabKids _ _ kids items (fun k hk => treeSize_kid_lt hk)
            dsimp only [infixProd]
            rw [stripLifts_node_of_false (isLift_infix env op.tok)]
            have hne : (infixLabel op.tok == "var") = false := beq_false_of_ne (by
              simpa [infixLabel] using str_prefix_ne (p1 := "infix.") (p2 := "var") (s1 := op.tok) (s2 := "")
                (by decide) (by decide) (by decide))
            conv_lhs => unfold elabTree
            conv_rhs => unfold elabTree
            simp [hne, hk]
          · -- lift a b
            obtain ⟨sub, _, ch, _, _, rfl, hch, i1⟩ := di_g_nt items
            obtain ⟨_, rfl⟩ := di_g_nil i1
            dsimp only [liftProd] at hsz ⊢
            have hlt := treeSize_kid_lt (l := liftLabel a b) (k := ch) (kids := [ch]) List.mem_cons_self
            have hneVar : (liftLabel a b == "var") = false := by
              apply beq_false_of_ne
              have h := str_prefix_ne (p1 := "lift.") (p2 := "var") (s1 := a.name ++ "." ++ b.name) (s2 := "")
                (by decide) (by decide) (by decide)
              simpa [liftLabel, String.append_assoc] using h
            have hisL := isLift_lift ha hb hab
            have hstep : elabTree env scope (.node (liftLabel a b) [ch]) = elabTree env scope ch := by
              conv_lhs => unfold elabTree
              simp only [hneVar, Bool.false_eq_true, ↓reduceIte, elabTrees, bind, Except.bind, pure, Except.pure]
              cases he : elabTree env scope ch with
              | error e => rfl
              | ok res => simp [Env.elabNode, hisL]
            rw [hstep, ih (lvl b) sub ch (by omega) hch, stripLifts_node_lift hisL]

/-- Declarative Stage 2 elaboration of a math string `$ ... $` in environment `env` and `scope`. -/
def ElabMathExpr (env : Env) (scope : List Var) (math : String) (e : EExpr) (sort : String) : Prop :=
  ∃ rawToks t,
    MathLexesTo env.left env.right (bytesOf (inside math)) rawToks ∧
    Derives (env.grammar (scope.map Var.name)) (lvl (.num 0)) (rawToks.map ofBytes) t ∧
    elabTree env scope t = .ok (e, sort)

/-- **Stage 2 Math-String Elaboration Uniqueness:** under `EnvWF env`, every math string elaborates
to at most one `(EExpr, sort)` pair. -/
theorem elabMathExpr_unique {env : Env} (hwf : EnvWF env) {scope : List Var} {math : String}
    {e1 e2 : EExpr} {s1 s2 : String}
    (h1 : ElabMathExpr env scope math e1 s1) (h2 : ElabMathExpr env scope math e2 s2) :
    e1 = e2 ∧ s1 = s2 := by
  obtain ⟨rt1, t1, hl1, hd1, he1⟩ := h1
  obtain ⟨rt2, t2, hl2, hd2, he2⟩ := h2
  have hrt : rt1 = rt2 := mathLexesTo_unique hl1 hl2
  subst hrt
  have hstrip := mathExprDerives_unique hwf hd1 hd2
  have heq1 := elabTree_stripLifts_eq hd1
  have heq2 := elabTree_stripLifts_eq hd2
  rw [heq1, hstrip, ← heq2, he2] at he1
  have hp := Except.ok.inj he1
  exact Prod.mk.inj hp.symm

/-- Declarative Stage 2 elaboration of a formula `$ ... $`, coerced to its unique provable sort. -/
def ElabFormula (env : Env) (scope : List Var) (math : String) (e : EExpr) : Prop :=
  ∃ e0 s, ElabMathExpr env scope math e0 s ∧ env.toProvable e0 s = .ok e

theorem elabFormula_unique {env : Env} (hwf : EnvWF env) {scope : List Var} {math : String}
    {e1 e2 : EExpr}
    (h1 : ElabFormula env scope math e1) (h2 : ElabFormula env scope math e2) : e1 = e2 := by
  obtain ⟨e01, s1, hm1, hp1⟩ := h1
  obtain ⟨e02, s2, hm2, hp2⟩ := h2
  obtain ⟨rfl, rfl⟩ := elabMathExpr_unique hwf hm1 hm2
  rw [hp1] at hp2
  exact Except.ok.inj hp2

/-! ## Section 5: Whole-File Declarative Semantics (`SpecFileMeaning` & `specFileMeaning_unique`) -/

/-- Convert a Stage 1 `RawPrec` to `Math.Prec`. -/
def rawPrecToPrec : RawPrec → Prec
  | .num n => .num n
  | .max => .max

/-- Convert an elaborated `Math.EExpr` into an indexed `RuleModuleSpecSoundness.SExpr`. -/
def eexprToSExpr (termIdx : String → Option Nat) (varIdx : String → Option Nat) :
    EExpr → Option SExpr
  | .var x => (varIdx x).map SExpr.var
  | .app f args => do
      let tid ← termIdx f
      let args' ← eexprListToSExpr termIdx varIdx args
      pure (.app tid args')
where
  eexprListToSExpr (termIdx : String → Option Nat) (varIdx : String → Option Nat) :
      List EExpr → Option (List SExpr)
    | [] => some []
    | a :: as => do
        let a' ← eexprToSExpr termIdx varIdx a
        let as' ← eexprListToSExpr termIdx varIdx as
        pure (a' :: as')

/-- Canonical left-to-right first-occurrence list of dummy variable IDs (`≥ nargs`) in `SExpr`.
This matches the exact dummy ordering recorded by `Formats.MMB.Statements.decodeExpr` and
`RuleModuleSpecSoundness.checkExpr_def_refines_decodeExpr`. -/
def firstOccDummiesAcc (nargs : Nat) : List Nat → SExpr → List Nat
  | acc, .var v => if nargs ≤ v && !acc.contains v then acc ++ [v] else acc
  | acc, .app _ args => args.foldl (firstOccDummiesAcc nargs) acc

def firstOccDummies (nargs : Nat) (e : SExpr) : List Nat :=
  firstOccDummiesAcc nargs [] e

/-- Canonicalize a definition body (`SExpr` + dummy sort map) into `Kernel.Definition.Body`. -/
def canonicalizeDefBody (nargs : Nat) (dummySort : Nat → Option Nat) (e : SExpr) :
    Option Definition.Body := do
  let dids := firstOccDummies nargs e
  let dsorts ← dids.mapM dummySort
  let pt ← e.renameDummies nargs dids
  pure ⟨dsorts, pt⟩

/-- State threaded sequentially through a `.mm0` file's Stage 1 statements. -/
structure SpecDeclEnv where
  mathEnv : Env := {}
  sortIdx : List (String × Nat) := []
  termIdx : List (String × Nat) := []
  thmNames : List String := []
  nextSort : Nat := 0
  nextTerm : Nat := 0
  nextThm : Nat := 0
  deriving Repr

def SpecDeclEnv.empty : SpecDeclEnv := {}

/-- Resolve a list of dependency names against preceding bound variables in `varMap`. -/
def resolveDeps (varMap : List (String × Nat × Bool)) (deps : List String) : Option (Finset Nat) :=
  deps.foldlM (fun acc d =>
    match varMap.lookup d with
    | some (idx, true) => some (insert idx acc)
    | _ => none) ∅

/-- Elaborate declaration binders (`term`, `def`, `axiom`, `theorem`) into:
  - formal `Kernel.Context` (bound & regular binders with resolved dependency finsets),
  - scope `List Math.Var` (formals + dummies, with dummies marked bound),
  - variable name-to-index map `List (String × Nat)`,
  - dummy sort map `List (Nat × Nat)`,
  - list of `(count, math)` hypothesis groups (empty for `term`/`def`). -/
structure ElabBindersOut where
  formalCtx : Context
  mathScope : List Var
  varIdx : List (String × Nat)
  dummySorts : List (Nat × Nat)
  hypGroups : List (Nat × String)
  argSigs : List (String × Bool)

def elabVarBinders (allowDummy : Bool) (sortIdx : List (String × Nat))
    (groups : List RawGroup) (extraCount : Nat := 0) : Option ElabBindersOut :=
  let rec go (groups : List RawGroup) (hadHyp : Bool)
      (formalCtx : List Binder) (argSigs : List (String × Bool))
      (formalMap : List (String × Nat × Bool))
      (dummyVars : List (Option String × String))
      (hyps : List (Nat × String)) : Option ElabBindersOut :=
    match groups with
    | [] =>
        let nargs := formalCtx.length + extraCount
        let rec buildDummies (idx : Nat) (ds : List (Option String × String))
            (sc : List Var) (vmap : List (String × Nat)) (dsorts : List (Nat × Nat)) :
            Option (List Var × List (String × Nat) × List (Nat × Nat)) :=
          match ds with
          | [] => some (sc, vmap, dsorts)
          | (oname, sname) :: rest => do
              let sid ← sortIdx.lookup sname
              match oname with
              | none => buildDummies (idx + 1) rest sc vmap (dsorts ++ [(idx, sid)])
              | some nm =>
                  if vmap.any (·.1 == nm) then none
                  else buildDummies (idx + 1) rest (sc ++ [⟨nm, sname, true⟩]) (vmap ++ [(nm, idx)]) (dsorts ++ [(idx, sid)])
        let initScope := formalMap.filterMap fun (nm, idx, bnd) =>
          (argSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)
        let initVmap := formalMap.map fun (nm, idx, _) => (nm, idx)
        match buildDummies nargs dummyVars initScope initVmap [] with
        | none => none
        | some (sc, vmap, dsorts) =>
            some ⟨formalCtx, sc, vmap, dsorts, hyps, argSigs⟩
    | .hyps cnt m :: rest =>
        go rest true formalCtx argSigs formalMap dummyVars (hyps ++ [(cnt, m)])
    | .vars bs :: rest =>
        if hadHyp then none
        else
          let rec addBs (bs : List RawBinder)
              (fCtx : List Binder) (aSigs : List (String × Bool))
              (fMap : List (String × Nat × Bool)) (dVars : List (Option String × String)) :
              Option (List Binder × List (String × Bool) × List (String × Nat × Bool) × List (Option String × String)) :=
            match bs with
            | [] => some (fCtx, aSigs, fMap, dVars)
            | b :: more => do
                let sid ← sortIdx.lookup b.sort
                if b.dummy then
                  if !allowDummy || !b.deps.isEmpty then none
                  else addBs more fCtx aSigs fMap (dVars ++ [(b.name, b.sort)])
                else
                  let idx := fCtx.length
                  let binder ← if b.bound then
                      if !b.deps.isEmpty then none else some (Binder.bound sid)
                    else do
                      let ds ← resolveDeps formalMap b.deps
                      pure (Binder.regular sid ds)
                  let fMap' ← match b.name with
                    | none => some fMap
                    | some nm =>
                        if fMap.any (·.1 == nm) then none
                        else some (fMap ++ [(nm, idx, b.bound)])
                  addBs more (fCtx ++ [binder]) (aSigs ++ [(b.sort, b.bound)]) fMap' dVars
          match addBs bs formalCtx argSigs formalMap dummyVars with
          | none => none
          | some (fCtx', aSigs', fMap', dVars') =>
              go rest false fCtx' aSigs' fMap' dVars' hyps
  go groups false [] [] [] [] []

/-- Split an arrow list for `term` / `def` into extra anonymous argument types and the final return type. -/
def elabTermArrow (sortIdx : List (String × Nat)) (boundMap : List (String × Nat × Bool))
    (arrow : List RawArrowItem) : Option (List Binder × List (String × Bool) × Nat × String × Finset Nat) :=
  match arrow with
  | [] => none
  | [.type s deps] => do
      let sid ← sortIdx.lookup s
      let ds ← resolveDeps boundMap deps
      pure ([], [], sid, s, ds)
  | .type s deps :: rest => do
      let sid ← sortIdx.lookup s
      let ds ← resolveDeps boundMap deps
      let (bs, sigs, rsid, rs, rds) ← elabTermArrow sortIdx boundMap rest
      pure (Binder.regular sid ds :: bs, (s, false) :: sigs, rsid, rs, rds)
  | .formula _ :: _ => none

/-- Split a formula arrow list for `axiom` / `theorem` into extra anonymous argument types,
hypothesis formulas, and the final conclusion formula. -/
def elabFormulaArrow (sortIdx : List (String × Nat)) (boundMap : List (String × Nat × Bool))
    (hadHyp : Bool) (arrow : List RawArrowItem) :
    Option (List Binder × List String × String) :=
  match arrow with
  | [] => none
  | [.formula m] => some ([], [], m)
  | .formula m :: rest => do
      let (bs, hs, c) ← elabFormulaArrow sortIdx boundMap true rest
      if !bs.isEmpty then none else pure ([], m :: hs, c)
  | .type s deps :: rest =>
      if hadHyp then none
      else do
        let sid ← sortIdx.lookup s
        let ds ← resolveDeps boundMap deps
        let (bs, hs, c) ← elabFormulaArrow sortIdx boundMap false rest
        pure (Binder.regular sid ds :: bs, hs, c)

/-- Elaborate a list of hypothesis math strings into `List Preterm`. -/
inductive ElabFormulas (env : Env) (scope : List Var)
    (termIdx : String → Option Nat) (varIdx : String → Option Nat) :
    List String → List Preterm → Prop where
  | nil : ElabFormulas env scope termIdx varIdx [] []
  | cons {m : String} {ms : List String} {e : EExpr} {se : SExpr} {pts : List Preterm}
      (hf : ElabFormula env scope m e)
      (hse : eexprToSExpr termIdx varIdx e = some se)
      (hrest : ElabFormulas env scope termIdx varIdx ms pts) :
      ElabFormulas env scope termIdx varIdx (m :: ms) (se.toPreterm :: pts)

private theorem elabFormulas_unique {env : Env} (hwf : EnvWF env) {scope : List Var}
    {termIdx varIdx : String → Option Nat} {ms : List String} {p1 p2 : List Preterm}
    (h1 : ElabFormulas env scope termIdx varIdx ms p1)
    (h2 : ElabFormulas env scope termIdx varIdx ms p2) : p1 = p2 := by
  induction h1 generalizing p2 with
  | nil => cases h2; rfl
  | @cons m ms e1 se1 pts1 hf1 hse1 _ ih =>
      cases h2 with
      | @cons _ _ e2 se2 pts2 hf2 hse2 hr2 =>
          have he : e1 = e2 := elabFormula_unique hwf hf1 hf2
          subst he
          rw [hse1] at hse2; cases Option.some.inj hse2
          exact congrArg (se1.toPreterm :: ·) (ih hr2)

/-- Expand hypothesis groups `(count, math)` into flat math strings. -/
def expandHypGroups (hyps : List (Nat × String)) : List String :=
  hyps.flatMap fun (cnt, m) => List.replicate cnt m

/-- Extract the flat list of named binder variables for a `notation` statement (deterministic). -/
def notationVarNames (groups : List RawGroup) : Option (List String) := do
  let lists ← groups.mapM fun g => match g with
    | .vars bs => bs.mapM fun b => if !b.dummy then b.name else none
    | .hyps _ _ => none
  pure lists.flatten

/-- Declarative single-statement stepping relation from `RawStmt` to `Option SpecificationEntry`.
Note: `.input_` and `.output_` have NO rule (explicitly refused, matching `MM0Spec.module`). -/
inductive StepStmt : SpecDeclEnv → RawStmt → SpecDeclEnv → Option SpecificationEntry → Prop where
  | sort {st : SpecDeclEnv} {name : String} {p s pr f : Bool} {env' : Env}
      (hadd : envAddSort st.mathEnv name pr = .ok env') :
      StepStmt st (.sort name p s pr f)
        { st with
          mathEnv := env'
          sortIdx := st.sortIdx ++ [(name, st.nextSort)]
          nextSort := st.nextSort + 1 }
        (some (.sort st.nextSort ⟨p, s, pr, f⟩))
  | term {st : SpecDeclEnv} {name : String} {groups : List RawGroup} {arrow : List RawArrowItem}
      {bout : ElabBindersOut} {extraBs : List Binder} {extraSigs : List (String × Bool)}
      {rsid : Nat} {rs : String} {rds : Finset Nat} {env' : Env}
      (hnoHyp : bout.hypGroups = [])
      (hb : elabVarBinders false st.sortIdx groups = some bout)
      (ha : elabTermArrow st.sortIdx
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)) arrow =
        some (extraBs, extraSigs, rsid, rs, rds))
      (hadd : envAddTerm st.mathEnv ⟨name, bout.argSigs ++ extraSigs, rs⟩ = .ok env') :
      StepStmt st (.term name groups arrow)
        { st with
          mathEnv := env'
          termIdx := st.termIdx ++ [(name, st.nextTerm)]
          nextTerm := st.nextTerm + 1 }
        (some (.term st.nextTerm ⟨bout.formalCtx ++ extraBs, rsid, rds⟩))
  | defAbstract {st : SpecDeclEnv} {name : String} {groups : List RawGroup} {arrow : List RawArrowItem}
      {bout : ElabBindersOut} {extraBs : List Binder} {extraSigs : List (String × Bool)}
      {rsid : Nat} {rs : String} {rds : Finset Nat} {env' : Env}
      (hnoHyp : bout.hypGroups = [])
      (hb : elabVarBinders true st.sortIdx groups (arrow.length - 1) = some bout)
      (ha : elabTermArrow st.sortIdx
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)) arrow =
        some (extraBs, extraSigs, rsid, rs, rds))
      (hadd : envAddTerm st.mathEnv ⟨name, bout.argSigs ++ extraSigs, rs⟩ = .ok env') :
      StepStmt st (.def_ name groups arrow none)
        { st with
          mathEnv := env'
          termIdx := st.termIdx ++ [(name, st.nextTerm)]
          nextTerm := st.nextTerm + 1 }
        (some (.definition st.nextTerm ⟨bout.formalCtx ++ extraBs, rsid, rds⟩ none))
  | defValue {st : SpecDeclEnv} {name : String} {groups : List RawGroup} {arrow : List RawArrowItem}
      {math : String} {bout : ElabBindersOut} {extraBs : List Binder} {extraSigs : List (String × Bool)}
      {rsid : Nat} {rs : String} {rds : Finset Nat} {e0 eC : EExpr} {s0 : String}
      {se : SExpr} {body : Definition.Body} {env' : Env}
      (hnoHyp : bout.hypGroups = [])
      (hb : elabVarBinders true st.sortIdx groups (arrow.length - 1) = some bout)
      (ha : elabTermArrow st.sortIdx
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)) arrow =
        some (extraBs, extraSigs, rsid, rs, rds))
      (helab : ElabMathExpr st.mathEnv bout.mathScope math e0 s0)
      (hcoe : st.mathEnv.coerce e0 s0 rs = .ok eC)
      (hse : eexprToSExpr (fun k => st.termIdx.lookup k) (fun k => bout.varIdx.lookup k) eC = some se)
      (hbody : canonicalizeDefBody (bout.formalCtx.length + extraBs.length)
        (fun k => bout.dummySorts.lookup k) se = some body)
      (hadd : envAddTerm st.mathEnv ⟨name, bout.argSigs ++ extraSigs, rs⟩ = .ok env') :
      StepStmt st (.def_ name groups arrow (some math))
        { st with
          mathEnv := env'
          termIdx := st.termIdx ++ [(name, st.nextTerm)]
          nextTerm := st.nextTerm + 1 }
        (some (.definition st.nextTerm ⟨bout.formalCtx ++ extraBs, rsid, rds⟩ (some body)))
  | axiom_ {st : SpecDeclEnv} {name : String} {groups : List RawGroup} {arrow : List RawArrowItem}
      {bout : ElabBindersOut} {extraBs : List Binder} {arrowHyps : List String} {conclMath : String}
      {hypPts : List Preterm} {conclE : EExpr} {conclSe : SExpr}
      (hfresh : name ∉ st.thmNames)
      (hb : elabVarBinders false st.sortIdx groups = some bout)
      (ha : elabFormulaArrow st.sortIdx
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
        (!bout.hypGroups.isEmpty) arrow = some (extraBs, arrowHyps, conclMath))
      (hhyps : ElabFormulas st.mathEnv bout.mathScope (fun k => st.termIdx.lookup k) (fun k => bout.varIdx.lookup k)
        (expandHypGroups bout.hypGroups ++ arrowHyps) hypPts)
      (hconcl : ElabFormula st.mathEnv bout.mathScope conclMath conclE)
      (hconclSe : eexprToSExpr (fun k => st.termIdx.lookup k) (fun k => bout.varIdx.lookup k) conclE = some conclSe) :
      StepStmt st (.axiom_ name groups arrow)
        { st with thmNames := st.thmNames ++ [name], nextThm := st.nextThm + 1 }
        (some (.axiomDecl st.nextThm ⟨bout.formalCtx ++ extraBs, hypPts, conclSe.toPreterm⟩))
  | theorem_ {st : SpecDeclEnv} {name : String} {groups : List RawGroup} {arrow : List RawArrowItem}
      {bout : ElabBindersOut} {extraBs : List Binder} {arrowHyps : List String} {conclMath : String}
      {hypPts : List Preterm} {conclE : EExpr} {conclSe : SExpr}
      (hfresh : name ∉ st.thmNames)
      (hb : elabVarBinders false st.sortIdx groups = some bout)
      (ha : elabFormulaArrow st.sortIdx
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
        (!bout.hypGroups.isEmpty) arrow = some (extraBs, arrowHyps, conclMath))
      (hhyps : ElabFormulas st.mathEnv bout.mathScope (fun k => st.termIdx.lookup k) (fun k => bout.varIdx.lookup k)
        (expandHypGroups bout.hypGroups ++ arrowHyps) hypPts)
      (hconcl : ElabFormula st.mathEnv bout.mathScope conclMath conclE)
      (hconclSe : eexprToSExpr (fun k => st.termIdx.lookup k) (fun k => bout.varIdx.lookup k) conclE = some conclSe) :
      StepStmt st (.theorem_ name groups arrow)
        { st with thmNames := st.thmNames ++ [name], nextThm := st.nextThm + 1 }
        (some (.theoremDecl st.nextThm ⟨bout.formalCtx ++ extraBs, hypPts, conclSe.toPreterm⟩))
  | delimiter {st : SpecDeclEnv} {leftMath rightMath : String} {env' : Env}
      (hadd : st.mathEnv.addDelimiters (mathTokens [] [] (inside leftMath))
        (mathTokens [] [] (inside rightMath)) = .ok env') :
      StepStmt st (.delimiter leftMath rightMath) { st with mathEnv := env' } none
  | prefix_ {st : SpecDeclEnv} {f math tok : String} {rp : RawPrec} {env' : Env}
      (htok : mathTokens [] [] (inside math) = [tok])
      (hadd : st.mathEnv.addPrefix f tok (rawPrecToPrec rp) = .ok env') :
      StepStmt st (.prefix_ f math rp) { st with mathEnv := env' } none
  | infix_ {st : SpecDeclEnv} {right : Bool} {f math tok : String} {rp : RawPrec} {env' : Env}
      (htok : mathTokens [] [] (inside math) = [tok])
      (hadd : st.mathEnv.addInfix right f tok (rawPrecToPrec rp) = .ok env') :
      StepStmt st (.infix_ right f math rp) { st with mathEnv := env' } none
  | coercion {st : SpecDeclEnv} {f a b : String} {env' : Env}
      (hadd : st.mathEnv.addCoercion f a b = .ok env') :
      StepStmt st (.coercion f a b) { st with mathEnv := env' } none
  | notation_ {st : SpecDeclEnv} {f : String} {groups : List RawGroup}
      {retSort : String} {retDeps : List String} {headMath headTok : String} {headPrec : RawPrec}
      {rawLits : List RawNLit} {names : List String} {nlits : List NLit} {env' : Env}
      (hnames : notationVarNames groups = some names)
      (hhead : mathTokens [] [] (inside headMath) = [headTok])
      (hlits : rawLits.mapM (fun l => match l with
        | .const m rp => match mathTokens [] [] (inside m) with
            | [c] => some (NLit.const c (rawPrecToPrec rp))
            | _ => none
        | .var v => some (NLit.var v)) = some nlits)
      (hadd : st.mathEnv.addNotation f names headTok (rawPrecToPrec headPrec) nlits = .ok env') :
      StepStmt st (.notation f groups retSort retDeps headMath headPrec rawLits)
        { st with mathEnv := env' } none

theorem stepStmt_preserves_envWF {st st' : SpecDeclEnv} {stmt : RawStmt}
    {out : Option SpecificationEntry} (hwf : EnvWF st.mathEnv)
    (h : StepStmt st stmt st' out) : EnvWF st'.mathEnv := by
  cases h with
  | sort hadd => exact envWF_addSort hwf hadd
  | term _ _ _ hadd => exact envWF_addTerm hwf hadd
  | defAbstract _ _ _ hadd => exact envWF_addTerm hwf hadd
  | defValue _ _ _ _ _ _ _ hadd => exact envWF_addTerm hwf hadd
  | axiom_ => exact hwf
  | theorem_ => exact hwf
  | delimiter hadd => exact envWF_addDelimiters hwf hadd
  | prefix_ _ hadd => exact envWF_addPrefix hwf hadd
  | infix_ _ hadd => exact envWF_addInfix hwf hadd
  | coercion hadd => exact envWF_addCoercion hwf hadd
  | notation_ _ _ _ hadd => exact envWF_addNotation hwf hadd

theorem stepStmt_unique {st st1 st2 : SpecDeclEnv} {stmt : RawStmt}
    {out1 out2 : Option SpecificationEntry} (hwf : EnvWF st.mathEnv)
    (h1 : StepStmt st stmt st1 out1) (h2 : StepStmt st stmt st2 out2) :
    st1 = st2 ∧ out1 = out2 := by
  cases h1 with
  | sort hadd1 =>
      cases h2 with
      | sort hadd2 => rw [hadd1] at hadd2; cases Except.ok.inj hadd2; exact ⟨rfl, rfl⟩
  | term _ hb1 ha1 hadd1 =>
      cases h2 with
      | term _ hb2 ha2 hadd2 =>
          rw [hb1] at hb2; cases Option.some.inj hb2
          rw [ha1] at ha2; cases Option.some.inj ha2
          rw [hadd1] at hadd2; cases Except.ok.inj hadd2
          exact ⟨rfl, rfl⟩
  | defAbstract _ hb1 ha1 hadd1 =>
      cases h2 with
      | defAbstract _ hb2 ha2 hadd2 =>
          rw [hb1] at hb2; cases Option.some.inj hb2
          rw [ha1] at ha2; cases Option.some.inj ha2
          rw [hadd1] at hadd2; cases Except.ok.inj hadd2
          exact ⟨rfl, rfl⟩
  | defValue _ hb1 ha1 helab1 hcoe1 hse1 hbody1 hadd1 =>
      cases h2 with
      | defValue _ hb2 ha2 helab2 hcoe2 hse2 hbody2 hadd2 =>
          rw [hb1] at hb2; cases Option.some.inj hb2
          rw [ha1] at ha2; cases Option.some.inj ha2
          obtain ⟨rfl, rfl⟩ := elabMathExpr_unique hwf helab1 helab2
          rw [hcoe1] at hcoe2; cases Except.ok.inj hcoe2
          rw [hse1] at hse2; cases Option.some.inj hse2
          rw [hbody1] at hbody2; cases Option.some.inj hbody2
          rw [hadd1] at hadd2; cases Except.ok.inj hadd2
          exact ⟨rfl, rfl⟩
  | axiom_ _ hb1 ha1 hhyps1 hconcl1 hse1 =>
      cases h2 with
      | axiom_ _ hb2 ha2 hhyps2 hconcl2 hse2 =>
          rw [hb1] at hb2; cases Option.some.inj hb2
          rw [ha1] at ha2; cases Option.some.inj ha2
          have hhp := elabFormulas_unique hwf hhyps1 hhyps2; subst hhp
          have hce := elabFormula_unique hwf hconcl1 hconcl2; subst hce
          rw [hse1] at hse2; cases Option.some.inj hse2
          exact ⟨rfl, rfl⟩
  | theorem_ _ hb1 ha1 hhyps1 hconcl1 hse1 =>
      cases h2 with
      | theorem_ _ hb2 ha2 hhyps2 hconcl2 hse2 =>
          rw [hb1] at hb2; cases Option.some.inj hb2
          rw [ha1] at ha2; cases Option.some.inj ha2
          have hhp := elabFormulas_unique hwf hhyps1 hhyps2; subst hhp
          have hce := elabFormula_unique hwf hconcl1 hconcl2; subst hce
          rw [hse1] at hse2; cases Option.some.inj hse2
          exact ⟨rfl, rfl⟩
  | delimiter hadd1 =>
      cases h2 with
      | delimiter hadd2 => rw [hadd1] at hadd2; cases Except.ok.inj hadd2; exact ⟨rfl, rfl⟩
  | prefix_ htok1 hadd1 =>
      cases h2 with
      | prefix_ htok2 hadd2 =>
          rw [htok1] at htok2
          have ht := (List.cons.inj htok2).1; subst ht
          rw [hadd1] at hadd2; cases Except.ok.inj hadd2; exact ⟨rfl, rfl⟩
  | infix_ htok1 hadd1 =>
      cases h2 with
      | infix_ htok2 hadd2 =>
          rw [htok1] at htok2
          have ht := (List.cons.inj htok2).1; subst ht
          rw [hadd1] at hadd2; cases Except.ok.inj hadd2; exact ⟨rfl, rfl⟩
  | coercion hadd1 =>
      cases h2 with
      | coercion hadd2 => rw [hadd1] at hadd2; cases Except.ok.inj hadd2; exact ⟨rfl, rfl⟩
  | notation_ hnames1 hhead1 hlits1 hadd1 =>
      cases h2 with
      | notation_ hnames2 hhead2 hlits2 hadd2 =>
          rw [hnames1] at hnames2; cases Option.some.inj hnames2
          rw [hhead1] at hhead2
          have hh := (List.cons.inj hhead2).1; subst hh
          rw [hlits1] at hlits2; cases Option.some.inj hlits2
          rw [hadd1] at hadd2; cases Except.ok.inj hadd2; exact ⟨rfl, rfl⟩

/-- Sequential stepping of a whole list of Stage 1 statements into `List SpecificationEntry`. -/
inductive StepStmts : SpecDeclEnv → List RawStmt → List SpecificationEntry → Prop where
  | nil (st : SpecDeclEnv) : StepStmts st [] []
  | consNone {st st' : SpecDeclEnv} {s : RawStmt} {rest : List RawStmt}
      {entries : List SpecificationEntry}
      (hs : StepStmt st s st' none) (hr : StepStmts st' rest entries) :
      StepStmts st (s :: rest) entries
  | consSome {st st' : SpecDeclEnv} {s : RawStmt} {rest : List RawStmt}
      {entry : SpecificationEntry} {entries : List SpecificationEntry}
      (hs : StepStmt st s st' (some entry)) (hr : StepStmts st' rest entries) :
      StepStmts st (s :: rest) (entry :: entries)

theorem stepStmts_unique {st : SpecDeclEnv} (hwf : EnvWF st.mathEnv)
    {stmts : List RawStmt} {e1 e2 : List SpecificationEntry}
    (h1 : StepStmts st stmts e1) (h2 : StepStmts st stmts e2) : e1 = e2 := by
  induction h1 generalizing e2 with
  | nil _ => cases h2; rfl
  | consNone hs1 _ ih =>
      cases h2 with
      | consNone hs2 hr2 =>
          obtain ⟨rfl, _⟩ := stepStmt_unique hwf hs1 hs2
          exact ih (stepStmt_preserves_envWF hwf hs1) hr2
      | consSome hs2 _ =>
          obtain ⟨_, hbad⟩ := stepStmt_unique hwf hs1 hs2; cases hbad
  | consSome hs1 _ ih =>
      cases h2 with
      | consNone hs2 _ =>
          obtain ⟨_, hbad⟩ := stepStmt_unique hwf hs1 hs2; cases hbad
      | consSome hs2 hr2 =>
          obtain ⟨rfl, hent⟩ := stepStmt_unique hwf hs1 hs2
          cases Option.some.inj hent
          exact congrArg (_ :: ·) (ih (stepStmt_preserves_envWF hwf hs1) hr2)

/-- **Whole-File Declarative Meaning of an `.mm0` Byte Stream:**
`bs` is valid RFC 3629 UTF-8 with no NUL or forbidden whitespace, lexes via `LexesTo`,
parses under `MM0Syntax.module` (`mm0Stage1Grammar`), decodes to `stmts`, and elaborates
sequentially from `SpecDeclEnv.empty` under `mm0.md`'s Stage 2 rules to `entries`. -/
def SpecFileMeaning (bs : List UInt8) (entries : List SpecificationEntry) : Prop :=
  ∃ stmts, Stage1Reads bs stmts ∧ StepStmts SpecDeclEnv.empty stmts entries

/-- **Whole-File Unambiguity Theorem (`SpecFileMeaning` is functional):**
Every `.mm0` byte stream determines at most one `List Kernel.SpecificationEntry`. -/
theorem specFileMeaning_unique {bs : List UInt8} {e1 e2 : List SpecificationEntry}
    (h1 : SpecFileMeaning bs e1) (h2 : SpecFileMeaning bs e2) : e1 = e2 := by
  obtain ⟨s1, hr1, hs1⟩ := h1
  obtain ⟨s2, hr2, hs2⟩ := h2
  have hs : s1 = s2 := stage1Reads_unique hr1 hr2
  subst hs
  exact stepStmts_unique envWF_empty hs1 hs2

/-- Negative property: `input` and `output` directives are never admitted by `StepStmt`. -/
theorem stepStmt_refuses_io (st st' : SpecDeclEnv) (k : String) (out : Option SpecificationEntry) :
    ¬ StepStmt st (.input_ k) st' out ∧ ¬ StepStmt st (.output_ k) st' out :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-! ## Section 6: Positive and Negative Controls -/

def ctrlEnv0 : Env :=
  let e0 : Env := {}
  let e1 := (envAddSort e0 "wff" true).toOption.getD e0
  let e2 := (envAddSort e1 "nat" false).toOption.getD e1
  let e3 := (envAddTerm e2 ⟨"im", [("wff", false), ("wff", false)], "wff"⟩).toOption.getD e2
  let e4 := (envAddTerm e3 ⟨"not", [("wff", false)], "wff"⟩).toOption.getD e3
  let e5 := (e4.addInfix true "im" "->" (.num 25)).toOption.getD e4
  (e5.addPrefix "not" "~" (.num 40)).toOption.getD e5

/-- Positive control 1: `ctrlEnv0` satisfies `EnvWF` via our preservation theorems. -/
theorem ctrl_stage2_envWF_positive : EnvWF ctrlEnv0 := by
  let e1 : Env := { sorts := [("wff", true)] }
  let e2 : Env := { sorts := [("wff", true), ("nat", false)] }
  let e3 : Env := { sorts := [("wff", true), ("nat", false)],
                    terms := [⟨"im", [("wff", false), ("wff", false)], "wff"⟩] }
  let e4 : Env := { sorts := [("wff", true), ("nat", false)],
                    terms := [⟨"im", [("wff", false), ("wff", false)], "wff"⟩,
                              ⟨"not", [("wff", false)], "wff"⟩] }
  let e5 : Env := { sorts := [("wff", true), ("nat", false)],
                    terms := [⟨"im", [("wff", false), ("wff", false)], "wff"⟩,
                              ⟨"not", [("wff", false)], "wff"⟩],
                    consts := [("->", .num 25)],
                    assoc := [(.num 25, true)],
                    infixes := [⟨"->", 25, "im", true⟩] }
  have h1 : envAddSort {} "wff" true = .ok e1 := rfl
  have hwf1 := envWF_addSort envWF_empty h1
  have h2 : envAddSort e1 "nat" false = .ok e2 := rfl
  have hwf2 := envWF_addSort hwf1 h2
  have h3 : envAddTerm e2 ⟨"im", [("wff", false), ("wff", false)], "wff"⟩ = .ok e3 := rfl
  have hwf3 := envWF_addTerm hwf2 h3
  have h4 : envAddTerm e3 ⟨"not", [("wff", false)], "wff"⟩ = .ok e4 := rfl
  have hwf4 := envWF_addTerm hwf3 h4
  have h5 : e4.addInfix true "im" "->" (.num 25) = .ok e5 := rfl
  have hwf5 := envWF_addInfix hwf4 h5
  have h6 : e5.addPrefix "not" "~" (.num 40) = .ok ctrlEnv0 := rfl
  exact envWF_addPrefix hwf5 h6

/-- Positive control 2: Stage 2 math lexer agrees with `mm0.md`'s delimiter example via `MathLexesTo`. -/
theorem ctrl_stage2_math_lexer :
    MathLexesTo [40, 42] [41, 42] (bytesOf "a*b(**{}) c")
      (lexGo [40, 42] [41, 42] [] (bytesOf "a*b(**{}) c")) ∧
    mathTokens [40, 42] [41, 42] "a*b(**{}) c" = ["a", "*", "b(", "*", "*", "{}", ")", "c"] :=
  ⟨lexGo_sound [40, 42] [41, 42] (bytesOf "a*b(**{}) c"), by decide +kernel⟩

/-- Positive control 3: `def` dummy canonicalization orders dummies by left-to-right first occurrence. -/
theorem ctrl_stage2_dummy_canon :
    canonicalizeDefBody 1 (fun i => if i == 1 then some 0 else if i == 2 then some 1 else none)
      (.app 0 [.var 2, .var 0, .var 1, .var 2]) =
    some ⟨[1, 0], Preterm.applyArgs (.term 0) [.var 1, .var 0, .var 2, .var 1]⟩ := by
  simp [canonicalizeDefBody, firstOccDummies, firstOccDummiesAcc,
        SExpr.renameDummies, SExpr.renameDummiesList, RuleModuleSpecSoundness.findIdx?]

/-- Negative controls: conflicting prec, mixed assoc, duplicate head, infixy-as-head,
and parenthesized token are all refused by `Math.Env` mutators. -/
theorem ctrl_stage2_negatives :
    (ctrlEnv0.addInfix false "im" "->" (.num 30)).toOption.isNone = true ∧
    (ctrlEnv0.addInfix false "im" "=>" (.num 25)).toOption.isNone = true ∧
    (ctrlEnv0.addPrefix "not" "~" (.num 40)).toOption.isNone = true ∧
    (ctrlEnv0.addInfix true "im" "~" (.num 35)).toOption.isNone = true ∧
    (ctrlEnv0.addPrefix "not" "(" (.num 40)).toOption.isNone = true := by
  decide +kernel

/-- Positive and negative coercion forest controls:
a chain `nat > int > wff` preserves `EnvWF`, produces the unique path `["n2i", "i2w"]` via
`coePath_eq_some_iff`, and refuses cycles (`wff > nat`), diamonds (`nat > wff`), and double
provable targets (`int > wff2`). -/
theorem ctrl_stage2_coercions :
    let eBase : Env :=
      { sorts := [("nat", false), ("int", false), ("wff", true), ("wff2", true)],
        terms :=
          [ ⟨"n2i", [("nat", false)], "int"⟩,
            ⟨"i2w", [("int", false)], "wff"⟩,
            ⟨"n2w", [("nat", false)], "wff"⟩,
            ⟨"w2n", [("wff", false)], "nat"⟩,
            ⟨"i2w2", [("int", false)], "wff2"⟩ ] }
    let eCoe : Env :=
      { eBase with coercions := [⟨"n2i", "nat", "int"⟩, ⟨"i2w", "int", "wff"⟩] }
    EnvWF eCoe ∧
    CoePath eCoe.coercions "nat" "wff" ["n2i", "i2w"] ∧
    (eCoe.addCoercion "w2n" "wff" "nat").toOption.isNone = true ∧
    (eCoe.addCoercion "n2w" "nat" "wff").toOption.isNone = true ∧
    (eCoe.addCoercion "i2w2" "int" "wff2").toOption.isNone = true := by
  let s1 : Env := { sorts := [("nat", false)] }
  let s2 : Env := { sorts := [("nat", false), ("int", false)] }
  let s3 : Env := { sorts := [("nat", false), ("int", false), ("wff", true)] }
  let s4 : Env := { sorts := [("nat", false), ("int", false), ("wff", true), ("wff2", true)] }
  let t1 : Env := { s4 with terms := [⟨"n2i", [("nat", false)], "int"⟩] }
  let t2 : Env := { t1 with terms := t1.terms ++ [⟨"i2w", [("int", false)], "wff"⟩] }
  let t3 : Env := { t2 with terms := t2.terms ++ [⟨"n2w", [("nat", false)], "wff"⟩] }
  let t4 : Env := { t3 with terms := t3.terms ++ [⟨"w2n", [("wff", false)], "nat"⟩] }
  let eBase : Env := { t4 with terms := t4.terms ++ [⟨"i2w2", [("int", false)], "wff2"⟩] }
  let c1 : Env := { eBase with coercions := [⟨"n2i", "nat", "int"⟩] }
  let eCoe : Env := { eBase with coercions := [⟨"n2i", "nat", "int"⟩, ⟨"i2w", "int", "wff"⟩] }
  have hwf : EnvWF eCoe :=
    envWF_addCoercion
      (envWF_addCoercion
        (envWF_addTerm (envWF_addTerm (envWF_addTerm (envWF_addTerm (envWF_addTerm
          (envWF_addSort (envWF_addSort (envWF_addSort (envWF_addSort envWF_empty
            (rfl : envAddSort {} "nat" false = .ok s1))
            (rfl : envAddSort s1 "int" false = .ok s2))
            (rfl : envAddSort s2 "wff" true = .ok s3))
            (rfl : envAddSort s3 "wff2" true = .ok s4))
          (rfl : envAddTerm s4 ⟨"n2i", [("nat", false)], "int"⟩ = .ok t1))
          (rfl : envAddTerm t1 ⟨"i2w", [("int", false)], "wff"⟩ = .ok t2))
          (rfl : envAddTerm t2 ⟨"n2w", [("nat", false)], "wff"⟩ = .ok t3))
          (rfl : envAddTerm t3 ⟨"w2n", [("wff", false)], "nat"⟩ = .ok t4))
          (rfl : envAddTerm t4 ⟨"i2w2", [("int", false)], "wff2"⟩ = .ok eBase))
        (rfl : eBase.addCoercion "n2i" "nat" "int" = .ok c1))
      (rfl : c1.addCoercion "i2w" "int" "wff" = .ok eCoe)
  refine ⟨hwf, (coePath_eq_some_iff hwf.coe_forest "nat" "wff" ["n2i", "i2w"]).mp rfl,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Positive end-to-end whole-file control: a 4-statement `.mm0` byte stream (`sort`, `term`,
`infixr`, and `axiom` with infix formula `$p -> p$`) satisfies `SpecFileMeaning` and uniquely
determines its 3 kernel `SpecificationEntry` items. -/
theorem ctrl_stage2_specFileMeaning :
    let bs := "provable sort wff;\nterm im (p q: wff): wff;\ninfixr im: $->$ prec 25;\naxiom id (p: wff): $p -> p$;\n".toUTF8.toList
    SpecFileMeaning bs
      [ .sort 0 ⟨false, false, true, false⟩,
        .term 0 ⟨[.regular 0 ∅, .regular 0 ∅], 0, ∅⟩,
        .axiomDecl 0 ⟨[.regular 0 ∅], [], Preterm.applyArgs (.term 0) [.var 0, .var 0]⟩ ] := by
  intro bs
  let stmts : List RawStmt :=
    [ .sort "wff" false false true false,
      .term "im" [.vars [⟨some "p", "wff", false, [], false⟩, ⟨some "q", "wff", false, [], false⟩]]
        [.type "wff" []],
      .infix_ true "im" "$->$" (.num 25),
      .axiom_ "id" [.vars [⟨some "p", "wff", false, [], false⟩]] [.formula "$p -> p$"] ]
  let toks : List String :=
    ["provable", "sort", "wff", ";",
     "term", "im", "(", "p", "q", ":", "wff", ")", ":", "wff", ";",
     "infixr", "im", ":", "$->$", "prec", "25", ";",
     "axiom", "id", "(", "p", ":", "wff", ")", ":", "$p -> p$", ";"]
  let t1 : Tree :=
    .node "file_more"
      [ .node "statement_sort"
          [.node "pure_no" [], .node "strict_no" [], .node "provable_yes" [], .node "free_no" [],
           .leaf "id_tok" "wff"],
        .node "file_more"
          [ .node "statement_term"
              [.leaf "id_tok" "im",
               .node "tbinders_more"
                 [.node "tbinder_regular"
                    [.node "bids_more" [.leaf "id_tok" "p",
                       .node "bids_more" [.leaf "id_tok" "q",
                         .node "bids_empty" []]],
                     .node "typ_deps" [.leaf "id_tok" "wff", .node "ids_empty" []]],
                  .node "tbinders_empty" []],
               .node "arrow_last" [.node "typ_deps" [.leaf "id_tok" "wff", .node "ids_empty" []]]],
            .node "file_more"
              [ .node "statement_infixr"
                  [.leaf "id_tok" "im", .leaf "math_tok" "$->$",
                   .node "prec_number" [.leaf "num_tok" "25"]],
                .node "file_more"
                  [ .node "statement_axiom"
                      [.leaf "id_tok" "id",
                       .node "fbinders_more"
                         [.node "fbinder_regular"
                            [.node "bids_more" [.leaf "id_tok" "p",
                               .node "bids_empty" []],
                             .node "typ_deps" [.leaf "id_tok" "wff", .node "ids_empty" []]],
                          .node "fbinders_empty" []],
                       .node "farrow_last" [.leaf "math_tok" "$p -> p$"]],
                    .node "file_empty" [] ] ] ] ]
  have hchk := (specCheckBytes_iff bs).mp (by decide +kernel)
  have hlex : Stage1ValidLex bs toks :=
    ⟨hchk.1, hchk.2, (stage1Lex?_iff bs toks).mp (by decide +kernel)⟩
  have hprint1 : Mettapedia.GSLT.Readers.TreeCheck.printTree mm0Stage1Grammar t1 = some ("mm0_file", toks) := by
    decide +kernel
  have hder1 : Derives mm0Stage1Grammar "mm0_file" toks t1 :=
    Mettapedia.GSLT.Readers.TreeCheck.printTree_sound mm0Stage1Grammar t1 "mm0_file" toks hprint1
  have h25 : "25".toNat? = some 25 := by
    simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat]
  have hdec1 : decodeFileTree t1 = some stmts := by
    simp [t1, stmts, decodeFileTree, decodeStmt, decodeFlag, decodeLeaf, decodeTBinders, decodeTBinder,
      decodeBids, decodeTyp, decodeIds, decodeArrow, decodePrec, decodeFBinders, decodeFBinder,
      decodeFArrow, h25]
  refine ⟨stmts, ⟨toks, t1, hlex, hder1, hdec1⟩, ?_⟩
  let env1 : Env := { sorts := [("wff", true)] }
  let env2 : Env := { sorts := [("wff", true)],
                      terms := [⟨"im", [("wff", false), ("wff", false)], "wff"⟩] }
  let env3 : Env := { sorts := [("wff", true)],
                      terms := [⟨"im", [("wff", false), ("wff", false)], "wff"⟩],
                      consts := [("->", .num 25)],
                      assoc := [(.num 25, true)],
                      infixes := [⟨"->", 25, "im", true⟩] }
  let st1 : SpecDeclEnv := { mathEnv := env1, sortIdx := [("wff", 0)], nextSort := 1 }
  let st2 : SpecDeclEnv := { st1 with mathEnv := env2, termIdx := [("im", 0)], nextTerm := 1 }
  let st3 : SpecDeclEnv := { st2 with mathEnv := env3 }
  have hs1 : StepStmt SpecDeclEnv.empty (.sort "wff" false false true false) st1
      (some (.sort 0 ⟨false, false, true, false⟩)) :=
    StepStmt.sort (rfl : envAddSort {} "wff" true = .ok env1)
  have hbt : elabVarBinders false st1.sortIdx
      [.vars [⟨some "p", "wff", false, [], false⟩, ⟨some "q", "wff", false, [], false⟩]] =
      some ⟨[.regular 0 ∅, .regular 0 ∅],
            [⟨"p", "wff", false⟩, ⟨"q", "wff", false⟩],
            [("p", 0), ("q", 1)], [], [], [("wff", false), ("wff", false)]⟩ := rfl
  have hat : elabTermArrow st1.sortIdx
      ([("p", 0), ("q", 1)].map fun (nm, i) => (nm, i, ([("wff", false), ("wff", false)][i]?.map Prod.snd).getD false))
      [.type "wff" []] = some ([], [], 0, "wff", ∅) := rfl
  have hs2 : StepStmt st1
      (.term "im" [.vars [⟨some "p", "wff", false, [], false⟩, ⟨some "q", "wff", false, [], false⟩]]
        [.type "wff" []])
      st2 (some (.term 0 ⟨[.regular 0 ∅, .regular 0 ∅], 0, ∅⟩)) :=
    StepStmt.term rfl hbt hat
      (rfl : envAddTerm env1 ⟨"im", [("wff", false), ("wff", false)], "wff"⟩ = .ok env2)
  have hs3 : StepStmt st2 (.infix_ true "im" "$->$" (.num 25)) st3 none :=
    StepStmt.infix_ (by decide) (rfl : env2.addInfix true "im" "->" (.num 25) = .ok env3)
  let tMath : Tree :=
    .node "lift.0.25"
      [ .node "infix.->"
          [ .node "lift.26.max" [.node "var" [.leaf "var" "p"]],
            .node "lift.25.max" [.node "var" [.leaf "var" "p"]] ] ]
  have hprintM : Mettapedia.GSLT.Readers.TreeCheck.printTree (env3.grammar ["p"]) tMath =
      some (lvl (.num 0), ["p", "->", "p"]) := by
    decide +kernel
  have hderM : Derives (env3.grammar ["p"]) (lvl (.num 0)) ["p", "->", "p"] tMath :=
    Mettapedia.GSLT.Readers.TreeCheck.printTree_sound (env3.grammar ["p"]) tMath (lvl (.num 0)) ["p", "->", "p"] hprintM
  have hlexM : MathLexesTo [] [] (bytesOf (inside "$p -> p$"))
      (lexGo [] [] [] (bytesOf (inside "$p -> p$"))) :=
    lexGo_sound [] [] (bytesOf (inside "$p -> p$"))
  have htokM : (lexGo [] [] [] (bytesOf (inside "$p -> p$"))).map ofBytes = ["p", "->", "p"] := by
    decide +kernel
  have helabM : ElabMathExpr env3 [⟨"p", "wff", false⟩] "$p -> p$"
      (.app "im" [.var "p", .var "p"]) "wff" :=
    ⟨lexGo [] [] [] (bytesOf (inside "$p -> p$")), tMath, hlexM, htokM ▸ hderM, rfl⟩
  have hformM : ElabFormula env3 [⟨"p", "wff", false⟩] "$p -> p$"
      (.app "im" [.var "p", .var "p"]) :=
    ⟨.app "im" [.var "p", .var "p"], "wff", helabM, rfl⟩
  have hba : elabVarBinders false st3.sortIdx
      [.vars [⟨some "p", "wff", false, [], false⟩]] =
      some ⟨[.regular 0 ∅], [⟨"p", "wff", false⟩], [("p", 0)], [], [], [("wff", false)]⟩ := rfl
  have haa : elabFormulaArrow st3.sortIdx
      ([("p", 0)].map fun (nm, i) => (nm, i, ([("wff", false)][i]?.map Prod.snd).getD false))
      false [.formula "$p -> p$"] = some ([], [], "$p -> p$") := rfl
  have hseA : eexprToSExpr (fun k => st3.termIdx.lookup k) (fun k => [("p", 0)].lookup k)
      (.app "im" [.var "p", .var "p"]) = some (.app 0 [.var 0, .var 0]) := rfl
  have hs4 : StepStmt st3
      (.axiom_ "id" [.vars [⟨some "p", "wff", false, [], false⟩]] [.formula "$p -> p$"])
      { st3 with thmNames := ["id"], nextThm := 1 }
      (some (.axiomDecl 0 ⟨[.regular 0 ∅], [], Preterm.applyArgs (.term 0) [.var 0, .var 0]⟩)) :=
    StepStmt.axiom_ (by simp [st3, st2, st1]) hba haa .nil hformM hseA
  exact .consSome hs1 (.consSome hs2 (.consNone hs3 (.consSome hs4 (.nil _))))

end Mettapedia.Languages.MM0.SpecGrammarStage2

end
