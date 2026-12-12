module

public import Mettapedia.Languages.MM0.SpecParserSoundness.CheckAndCoercion

public meta import Mettapedia.Languages.MM0.SpecParserSoundness.CheckAndCoercion
import all Mettapedia.Languages.MM0.SpecParserSoundness.CheckAndCoercion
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
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-!
# `MM0Spec.module` Soundness: Iterative Pratt / Notation Parser (`FramesOk`)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecParserSoundness

open Mettapedia.GSLT.Readers.SLR (Sym Prod)
open Mettapedia.GSLT.Readers.TreeCheck (Tree Grammar Derives DerivesItems check)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness

/-! ## Section 4: Iterative Pratt / Notation Parser Soundness (`FramesOk`) -/

/-- Exact numeric precedence constants from `MM0Spec.module` (lines 1400–1403). -/
def precMax : Nat := 4294967295
def precMaxM1 : Nat := 4294967294
def precLim : Nat := 2147483648
def appPrecNat : Nat := 1024

/-- Map `MM0Spec.module`'s numeric precedence representation to `Math.Prec`. -/
def natToPrec (p : Nat) : Prec :=
  if p == precMax then .max else .num p

/-- Every precedence produced by `lex.prec`, `p + 1`, `0`, `1024`, or `precMax`. -/
def ValidSpecPrec (p : Nat) : Prop :=
  p ≤ precLim + 1 ∨ p = precMax

theorem natToPrec_le_iff {a b : Nat} (ha : ValidSpecPrec a) (hb : ValidSpecPrec b) :
    (natToPrec a).le (natToPrec b) = true ↔ a ≤ b := by
  unfold natToPrec
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · have ha' : (a == precMax) = false := beq_false_of_ne (by unfold precMax precLim at *; omega)
    have hb' : (b == precMax) = false := beq_false_of_ne (by unfold precMax precLim at *; omega)
    simp [ha', hb', Prec.le]
  · have ha' : (a == precMax) = false := beq_false_of_ne (by unfold precMax precLim at *; omega)
    simp only [ha', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Prec.le, true_iff]
    unfold precMax precLim at *; omega
  · have hb' : (b == precMax) = false := beq_false_of_ne (by unfold precMax precLim at *; omega)
    simp only [beq_self_eq_true, ↓reduceIte, hb', Bool.false_eq_true, Prec.le, false_iff]
    unfold precMax precLim at *; omega
  · simp [Prec.le]

theorem natToPrec_of_le_lim {p : Nat} (hp : p ≤ precLim + 1) :
    natToPrec p = .num p := by
  have hne : (p == precMax) = false := beq_false_of_ne (by unfold precMax precLim at *; omega)
  simp [natToPrec, hne]

/-- Exact transcription of `ExprSort`, `NLit`, `SpecTok`, `SpecPrefix`, `SpecInfix`,
`ParseMode`, `Frame`, and `ParseCtx` from `MM0Spec.module` (lines 2090–2219). -/
structure ExprSort where
  e : SExpr
  sort : Nat
  prec : Nat
  deriving Repr

inductive SpecNLit where
  | const (tok : Nat)
  | var (idx : Nat) (prec : Nat)
  deriving DecidableEq, Repr

structure SpecTok where
  sym : String
  pref : Option Nat
  inf : Option Nat
  iny : Bool
  prec : Option Nat
  deriving DecidableEq, Repr

structure SpecPrefix where
  tid : Nat
  nargs : Nat
  lits : List SpecNLit
  deriving DecidableEq, Repr

structure SpecInfix where
  tid : Nat
  rassoc : Bool
  deriving DecidableEq, Repr

inductive ParseMode where
  | prefix_ (pprec : Nat)
  | nota
  | ret
  | lhs
  | inner
  deriving DecidableEq, Repr

inductive Frame where
  | done
  | expr (prec : Nat)
  | lhs (prec : Nat) (lhs : ExprSort)
  | lhsRhs (prec p2 inf : Nat) (lhs : ExprSort)
  | lhsInner (prec p2 inf : Nat) (lhs rhs : ExprSort)
  | paren
  | nota (tid nargs nprec : Nat) (rem : List SpecNLit) (built : List (Nat × SExpr))
  | app (tid nargs idx : Nat) (revArgs : List SExpr)
  deriving Repr

structure SpecParseCtx where
  delims : Nat → Nat
  tokMap : List (String × Nat)
  tokens : List SpecTok
  prefixes : List SpecPrefix
  infixes : List SpecInfix
  terms : List (String × Nat)
  termSig : TermSignature
  coe : CoeState
  coeFuel : Nat
  vars : List (String × Nat)
  varInfo : Nat → Option (Nat × Bool)

/-- Exact transcription of `coerce.arg` in `MM0Spec.module` (lines 2056–2062). -/
def coerceArg (ctx : SpecParseCtx) (es : ExprSort) (ab : Bool) (target : Nat) : Option SExpr :=
  if ab then
    match es.e with
    | .var vid =>
        match ctx.varInfo vid with
        | some (_, true) => if es.sort == target then some (.var vid) else none
        | _ => none
    | .app _ _ => none
  else
    coerceTo ctx.coeFuel ctx.coe ctx.termSig es.e es.sort target target

/-- Exact transcription of `nas.order` in `MM0Spec.module` (line 2127). -/
def orderNamedArgs (nargs : Nat) (built : List (Nat × SExpr)) : Option (List SExpr) :=
  (List.range nargs).mapM fun i => built.lookup i

/-- Exact step result of `parse.step` in `MM0Spec.module` (lines 2096–2219). -/
inductive ParseStepRes where
  | ok (es : ExprSort) (rest : List UInt8)
  | go (mode : ParseMode) (bs : List UInt8) (ret : ExprSort) (frames : List Frame)
  | err
  deriving Repr

def binderIsBound : Binder → Bool
  | .bound _ => true
  | .regular _ _ => false

def binderSort : Binder → Nat
  | .bound s => s
  | .regular s _ => s

/-- Exact 1-to-1 transcription of `parse.step` in `MM0Spec.module` (lines 2096–2219),
including D.0's `lv` left-operand precedence guard, role disjointness, and `ab` bound-var check. -/
def parseStep (ctx : SpecParseCtx) :
    ParseMode → List UInt8 → ExprSort → List Frame → ParseStepRes
  | .prefix_ pprec, bs, _, frames =>
      match mathTok ctx.delims bs with
      | none => .err
      | some (tokBytes, rest) =>
          let sym := bytesToRawString tokBytes
          match ctx.tokMap.lookup sym with
          | some tokId =>
              if tokId == 0 then
                .go (.prefix_ 0) rest ⟨.var 0, 0, precMax⟩ (.expr 0 :: .paren :: frames)
              else
                match ctx.tokens[tokId]? with
                | some tk =>
                    match tk.pref, tk.prec with
                    | some pid, some tp =>
                        if pprec ≤ tp then
                          match ctx.prefixes[pid]? with
                          | some pr =>
                              .go .nota rest ⟨.var 0, 0, precMax⟩
                                (.nota pr.tid pr.nargs tp pr.lits [] :: frames)
                          | none => .err
                        else .err
                    | _, _ => .err
                | none => .err
          | none =>
              match ctx.vars.lookup sym with
              | some vid =>
                  match ctx.varInfo vid with
                  | some (srt, _) => .go .ret rest ⟨.var vid, srt, precMax⟩ frames
                  | none => .err
              | none =>
                  match ctx.terms.lookup sym with
                  | some tid =>
                      match ctx.termSig tid with
                      | some decl =>
                          let nargs := decl.arguments.length
                          if nargs == 0 then
                            .go .ret rest ⟨.app tid [], decl.resultSort, precMax⟩ frames
                          else if pprec ≤ appPrecNat then
                            .go (.prefix_ precMax) rest ⟨.var 0, 0, precMax⟩
                              (.expr precMax :: .app tid nargs 0 [] :: frames)
                          else .err
                      | none => .err
                  | none => .err
  | .nota, bs, _, .nota tid nargs nprec [] built :: restFrames =>
      match ctx.termSig tid, orderNamedArgs nargs built with
      | some decl, some ordered =>
          .go .ret bs ⟨.app tid ordered, decl.resultSort, nprec⟩ restFrames
      | _, _ => .err
  | .nota, bs, _, .nota tid nargs nprec (.const wantTok :: remLits) built :: restFrames =>
      match mathTok ctx.delims bs with
      | none => .err
      | some (tokBytes, rest) =>
          match ctx.tokMap.lookup (bytesToRawString tokBytes) with
          | some got =>
              if got == wantTok then
                .go .nota rest ⟨.var 0, 0, precMax⟩
                  (.nota tid nargs nprec remLits built :: restFrames)
              else .err
          | none => .err
  | .nota, bs, ret, .nota tid nargs nprec (.var v q :: remLits) built :: restFrames =>
      .go (.prefix_ q) bs ret (.expr q :: .nota tid nargs nprec (.var v q :: remLits) built :: restFrames)
  | .ret, bs, ret, [.done] => .ok ret bs
  | .ret, bs, ret, .expr prec :: restFrames =>
      .go .lhs bs ret (.lhs prec ret :: restFrames)
  | .ret, bs, ret, .paren :: restFrames =>
      match mathTok ctx.delims bs with
      | none => .err
      | some (tokBytes, rest) =>
          match ctx.tokMap.lookup (bytesToRawString tokBytes) with
          | some got =>
              if got == 1 then
                .go .ret rest ⟨ret.e, ret.sort, precMax⟩ restFrames
              else .err
          | none => .err
  | .ret, bs, ret, .nota tid nargs nprec (.var v _ :: remLits) built :: restFrames =>
      match ctx.termSig tid with
      | some decl =>
          match decl.arguments[v]? with
          | some b =>
              match coerceArg ctx ret (binderIsBound b) (binderSort b) with
              | some ce =>
                  .go .nota bs ⟨.var 0, 0, precMax⟩
                    (.nota tid nargs nprec remLits ((v, ce) :: built) :: restFrames)
              | none => .err
          | none => .err
      | none => .err
  | .ret, bs, ret, .app tid nargs idx revArgs :: restFrames =>
      match ctx.termSig tid with
      | some decl =>
          match decl.arguments[idx]? with
          | some b =>
              match coerceArg ctx ret (binderIsBound b) (binderSort b) with
              | some ce =>
                  let nidx := idx + 1
                  let nrev := ce :: revArgs
                  if nidx < nargs then
                    .go (.prefix_ precMax) bs ⟨.var 0, 0, precMax⟩
                      (.expr precMax :: .app tid nargs nidx nrev :: restFrames)
                  else
                    .go .ret bs ⟨.app tid nrev.reverse, decl.resultSort, appPrecNat⟩ restFrames
              | none => .err
          | none => .err
      | none => .err
  | .ret, bs, ret, .lhsRhs prec p2 inf lhs :: restFrames =>
      .go .inner bs ret (.lhsInner prec p2 inf lhs ret :: restFrames)
  | .ret, bs, ret, .lhsInner prec p2 inf lhs _ :: restFrames =>
      .go .inner bs ret (.lhsInner prec p2 inf lhs ret :: restFrames)
  | .lhs, bs, _, .lhs prec lhs :: restFrames =>
      if mathAtEnd bs then
        .go .ret bs lhs restFrames
      else
        match mathTok ctx.delims bs with
        | none => .err
        | some (tokBytes, rest) =>
            match ctx.tokMap.lookup (bytesToRawString tokBytes) with
            | none => .go .ret bs lhs restFrames
            | some tokId =>
                match ctx.tokens[tokId]? with
                | none => .err
                | some tk =>
                    match tk.inf, tk.prec with
                    | some iid, some tp =>
                        if prec ≤ tp then
                          match ctx.infixes[iid]? with
                          | none => .err
                          | some inf =>
                              let need := if inf.rassoc then tp + 1 else tp
                              let p2 := if inf.rassoc then tp else tp + 1
                              if need ≤ lhs.prec then
                                .go (.prefix_ p2) rest lhs (.lhsRhs prec p2 iid lhs :: restFrames)
                              else .err
                        else .go .ret bs lhs restFrames
                    | _, _ => .go .ret bs lhs restFrames
  | .inner, bs, _, .lhsInner prec p2 iid lhs rhs :: restFrames =>
      let doBuild : ParseStepRes :=
        match ctx.infixes[iid]? with
        | none => .err
        | some inf =>
            match ctx.termSig inf.tid with
            | none => .err
            | some decl =>
                match decl.arguments with
                | [b0, b1] =>
                    match coerceArg ctx lhs (binderIsBound b0) (binderSort b0),
                          coerceArg ctx rhs (binderIsBound b1) (binderSort b1) with
                    | some e1, some e2 =>
                        let opPrec := if inf.rassoc then p2 else p2 - 1
                        let built : ExprSort := ⟨.app inf.tid [e1, e2], decl.resultSort, opPrec⟩
                        .go .lhs bs built (.lhs prec built :: restFrames)
                    | _, _ => .err
                | _ => .err
      if mathAtEnd bs then doBuild
      else
        match mathTok ctx.delims bs with
        | none => .err
        | some (tokBytes, _) =>
            match ctx.tokMap.lookup (bytesToRawString tokBytes) with
            | none => doBuild
            | some tokId =>
                match ctx.tokens[tokId]? with
                | none => .err
                | some tk =>
                    match tk.inf, tk.prec with
                    | some _, some tp =>
                        if p2 ≤ tp then
                          .go .lhs bs rhs (.lhs tp rhs :: .lhsInner prec p2 iid lhs rhs :: restFrames)
                        else doBuild
                    | _, _ => doBuild
  | _, _, _, _ => .err

/-- Exact fuel-bounded transcription of `parse.loop` and `parse.expr` (lines 2091–2094). -/
def parseLoop (ctx : SpecParseCtx) :
    Nat → ParseMode → List UInt8 → ExprSort → List Frame → Option (ExprSort × List UInt8)
  | 0, _, _, _, _ => none
  | fuel + 1, mode, bs, ret, frames =>
      match parseStep ctx mode bs ret frames with
      | .ok es rest => some (es, rest)
      | .err => none
      | .go m' bs' ret' frames' => parseLoop ctx fuel m' bs' ret' frames'

def parseExpr (ctx : SpecParseCtx) (fuel : Nat) (bs : List UInt8) (prec0 : Nat) :
    Option (ExprSort × List UInt8) :=
  parseLoop ctx fuel (.prefix_ prec0) bs ⟨.var 0, 0, precMax⟩ [.expr prec0, .done]

/-- Exact transcription of `parse.formula` in `MM0Spec.module` (lines 2221–2231). -/
def parseFormula (ctx : SpecParseCtx) (fuel : Nat) (bs : List UInt8) (target : Option Nat) :
    Option (SExpr × List UInt8) :=
  match bs with
  | 0x24 :: rest =>
      match parseExpr ctx fuel (wsMath rest) 0 with
      | none => none
      | some (es, rem) =>
          match coerceExpr ctx.coeFuel ctx.coe ctx.termSig es.e es.sort target with
          | none => none
          | some ce =>
              match rem with
              | 0x24 :: after => some (ce, after)
              | _ => none
  | _ => none

/-- Item-wise correspondence between `MM0Spec.module`'s `SpecNLit` and `Math.Lit`. -/
inductive SpecLitsRel (tokMap : List (String × Nat)) : List SpecNLit → List Lit → Prop where
  | nil : SpecLitsRel tokMap [] []
  | const {tid : Nat} {c : String} {srest : List SpecNLit} {mrest : List Lit}
      (htok : ∀ s, tokMap.lookup s = some tid ↔ s = c)
      (hrest : SpecLitsRel tokMap srest mrest) :
      SpecLitsRel tokMap (.const tid :: srest) (.const c :: mrest)
  | var {idx q : Nat} {mq : Prec} {srest : List SpecNLit} {mrest : List Lit}
      (hval : ValidSpecPrec q)
      (hp : natToPrec q = mq)
      (hrest : SpecLitsRel tokMap srest mrest) :
      SpecLitsRel tokMap (.var idx q :: srest) (.var idx mq :: mrest)

/-- Full semantic refinement linking `SpecParseCtx` to `(env, sortIdx, scope, varIdx)`. -/
structure ParseCtxRefines (env : Env) (sortIdx : List (String × Nat))
    (scope : List Var) (varIdx : List (String × Nat))
    (nsorts nterms : Nat) (ctx : SpecParseCtx) : Prop where
  envWF : EnvWF env
  delims : DelimsRel env.left env.right ctx.delims
  sorts : SortMapRel env sortIdx nsorts
  terms : TermMapRel env sortIdx ctx.terms ctx.termSig nterms
  coe : CoeStateRel env sortIdx ctx.terms nsorts ctx.coe
  lparen : ∀ s, ctx.tokMap.lookup s = some 0 ↔ s = "("
  rparen : ∀ s, ctx.tokMap.lookup s = some 1 ↔ s = ")"
  isConst : ∀ s, (ctx.tokMap.lookup s).isSome = env.isConst s
  tokPref : ∀ s tokId tk pid tp pr,
    ctx.tokMap.lookup s = some tokId →
    ctx.tokens[tokId]? = some tk →
    tk.pref = some pid →
    tk.prec = some tp →
    ctx.prefixes[pid]? = some pr →
    ∃ n, env.notation? s = some n ∧ ValidSpecPrec tp ∧ natToPrec tp = n.prec ∧
      ctx.terms.lookup n.term = some pr.tid ∧
      (∃ ts, env.term? n.term = some ts ∧ pr.nargs = ts.args.length) ∧
      SpecLitsRel ctx.tokMap pr.lits n.lits
  tokInf : ∀ s tokId tk iid tp,
    ctx.tokMap.lookup s = some tokId →
    ctx.tokens[tokId]? = some tk →
    tk.inf = some iid →
    tk.prec = some tp →
    ∃ inf op, ctx.infixes[iid]? = some inf ∧ env.infix? s = some op ∧ tp ≤ precLim ∧
      tp = op.prec ∧ inf.rassoc = op.right ∧ ctx.terms.lookup op.term = some inf.tid
  varsEq : ctx.vars = varIdx
  varInj : ∀ x1 x2 vid, varIdx.lookup x1 = some vid → varIdx.lookup x2 = some vid → x1 = x2
  varRel : ∀ x vid, varIdx.lookup x = some vid →
    ∃ v s, scope.find? (·.name == x) = some v ∧
      sortIdx.lookup v.sort = some s ∧ ctx.varInfo vid = some (s, v.bound)
  scopeHasVar : ∀ v, v ∈ scope → (varIdx.lookup v.name).isSome = true

/-! ### Helper Lemmas on `Math.Env.levels`, `lift`, `elabTree`, and `Env.args` -/

private theorem mem_foldl_dedup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α) (x : α),
      x ∈ xs.foldl (fun a p => if a.contains p then a else a ++ [p]) acc ↔ x ∈ acc ∨ x ∈ xs
  | [], acc, x => by simp
  | y :: ys, acc, x => by
      simp only [List.foldl_cons]
      rw [mem_foldl_dedup ys]
      by_cases hc : acc.contains y = true
      · simp only [hc, ↓reduceIte, List.mem_cons]
        have hy : y ∈ acc := List.contains_iff_mem.mp hc
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hy
          · exact Or.inr h
      · have hcf : acc.contains y = false := by cases h : acc.contains y <;> simp_all
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons]
        tauto

private theorem zero_mem_levels (env : Env) : Prec.num 0 ∈ env.levels := by
  unfold Env.levels; rw [mem_foldl_dedup]; exact Or.inr (by simp)

private theorem appPrec_mem_levels (env : Env) : appPrec ∈ env.levels := by
  unfold Env.levels; rw [mem_foldl_dedup]; exact Or.inr (by simp)

private theorem max_mem_levels (env : Env) : Prec.max ∈ env.levels := by
  unfold Env.levels; rw [mem_foldl_dedup]; exact Or.inr (by simp)

private theorem notation_prec_mem_levels {env : Env} {n : Notation} (hn : n ∈ env.notations) :
    n.prec ∈ env.levels := by
  unfold Env.levels; rw [mem_foldl_dedup]
  refine Or.inr ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons]
  left; right; exact ⟨n, hn, Or.inl rfl⟩

private theorem notation_lit_mem_levels {env : Env} {n : Notation} (hn : n ∈ env.notations)
    {i : Nat} {q : Prec} (hl : Lit.var i q ∈ n.lits) : q ∈ env.levels := by
  unfold Env.levels; rw [mem_foldl_dedup]
  refine Or.inr ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_filterMap]
  left; right; exact ⟨n, hn, Or.inr ⟨.var i q, hl, rfl⟩⟩

private theorem infix_prec_mem_levels {env : Env} {op : Infix} (hop : op ∈ env.infixes) :
    Prec.num op.prec ∈ env.levels ∧ Prec.num (op.prec + 1) ∈ env.levels := by
  constructor
  · unfold Env.levels; rw [mem_foldl_dedup]; refine Or.inr ?_
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons]
    right; exact ⟨op, hop, Or.inl rfl⟩
  · unfold Env.levels; rw [mem_foldl_dedup]; refine Or.inr ?_
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons]
    right; exact ⟨op, hop, Or.inr (Or.inl rfl)⟩

private theorem isLift_liftLabel {env : Env} {a b : Prec}
    (ha : a ∈ env.levels) (hb : b ∈ env.levels) (hlt : a.lt b = true) :
    env.isLift (liftLabel a b) = true := by
  unfold Env.isLift
  rw [List.any_eq_true]
  refine ⟨a, ha, ?_⟩
  rw [List.any_eq_true]
  exact ⟨b, hb, by simp [hlt]⟩

private theorem liftProd_mem_grammar {env : Env} {scope : List String} {a b : Prec}
    (ha : a ∈ env.levels) (hb : b ∈ env.levels) (hlt : a.lt b = true) :
    liftProd a b ∈ (env.grammar scope).prods := by
  simp only [Env.grammar, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
  right; exact ⟨a, ha, b, ⟨hb, hlt⟩, rfl⟩

private theorem prec_eq_or_lt_of_le {a b : Prec} (hle : a.le b = true) :
    a = b ∨ a.lt b = true := by
  cases a with
  | max =>
      cases b with
      | max => exact Or.inl rfl
      | num _ => simp [Prec.le] at hle
  | num m =>
      cases b with
      | max => exact Or.inr rfl
      | num n =>
          simp only [Prec.le, decide_eq_true_eq] at hle
          by_cases heq : m = n
          · subst heq; exact Or.inl rfl
          · exact Or.inr (by unfold Prec.lt Prec.le; simp [hle, heq])

private theorem str_prefix_ne (pfx s target : String)
    (hdisj : ¬ List.IsPrefix pfx.toList target.toList) : (pfx ++ s == target) = false := by
  cases h : (pfx ++ s == target) with
  | false => rfl
  | true =>
      exfalso
      have heq : pfx ++ s = target := eq_of_beq h
      have hch := congrArg String.toList heq
      rw [String.toList_append] at hch
      exact hdisj ⟨s.toList, hch⟩

private theorem toDigitsCore_no_dot :
    ∀ fuel n ds, (∀ c ∈ ds, c ≠ '.') → ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, c ≠ '.'
  | 0, _, ds, hds, c, hc => hds c hc
  | fuel + 1, n, ds, hds, c, hc => by
      have hdm : Nat.digitChar (n % 10) ≠ '.' := by
        have hlt : n % 10 < 10 := Nat.mod_lt n (by omega)
        have hall : ∀ k < 10, Nat.digitChar k ≠ '.' := by decide
        exact hall (n % 10) hlt
      unfold Nat.toDigitsCore at hc
      dsimp only at hc
      split at hc
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact hdm
        · exact hds c hc
      · exact toDigitsCore_no_dot fuel (n / 10) (Nat.digitChar (n % 10) :: ds)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hdm; exact hds x hx) c hc

private theorem prec_name_no_dot (p : Prec) : '.' ∉ p.name.toList := by
  cases p with
  | max => decide
  | num n =>
      intro hm
      have h' : '.' ∈ Nat.toDigits 10 n := by simpa [Prec.name, Nat.repr, String.toList_ofList] using hm
      exact toDigitsCore_no_dot (n + 1) n [] (by simp) '.' h' rfl

private theorem list_append_sep_inj {α : Type} {sep : α} {a1 b1 a2 b2 : List α}
    (h1 : sep ∉ a1) (h2 : sep ∉ a2) (heq : a1 ++ sep :: b1 = a2 ++ sep :: b2) :
    a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
      cases a2 with
      | nil => exact ⟨rfl, (List.cons.inj heq).2⟩
      | cons x xs =>
          simp only [List.nil_append, List.cons_append] at heq
          exact absurd (List.cons.inj heq).1.symm (fun h => h2 (h ▸ List.mem_cons_self))
  | cons x xs ih =>
      cases a2 with
      | nil =>
          simp only [List.cons_append, List.nil_append] at heq
          exact absurd (List.cons.inj heq).1 (fun h => h1 (h ▸ List.mem_cons_self))
      | cons y ys =>
          simp only [List.cons_append] at heq
          have ⟨hxy, htail⟩ := List.cons.inj heq
          subst hxy
          have ⟨hxs, hbs⟩ := ih (fun hm => h1 (List.mem_cons_of_mem _ hm))
            (fun hm => h2 (List.mem_cons_of_mem _ hm)) htail
          exact ⟨congrArg (x :: ·) hxs, hbs⟩

private theorem liftLabel_inj {a1 b1 a2 b2 : Prec}
    (h : liftLabel a1 b1 = liftLabel a2 b2) : a1 = a2 ∧ b1 = b2 := by
  unfold liftLabel at h
  have hch := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at hch
  have hrest : a1.name.toList ++ '.' :: b1.name.toList = a2.name.toList ++ '.' :: b2.name.toList := by
    have h1 := List.append_cancel_left hch
    simpa [List.append_assoc] using h1
  have ⟨ha, hb⟩ := list_append_sep_inj (prec_name_no_dot a1) (prec_name_no_dot a2) hrest
  exact ⟨prec_name_injective (String.ext ha), prec_name_injective (String.ext hb)⟩

private theorem nodup_foldl_dedup {α : Type} [BEq α] [LawfulBEq α]
    (xs acc : List α) (hacc : acc.Nodup) :
    (xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
      simp only [List.foldl_cons]
      split
      · exact ih acc hacc
      · rename_i hnc
        apply ih
        rw [List.nodup_append]
        refine ⟨hacc, List.nodup_singleton x, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        intro heq; subst heq
        have hc : acc.contains a = true := List.contains_iff_mem.mpr ha
        exact hnc hc

private theorem env_levels_nodup (env : Env) : env.levels.Nodup :=
  nodup_foldl_dedup _ [] List.nodup_nil

private theorem nodup_flatMap_pair {α β γ : Type} {xs : List α} {ys : List β}
    {f : α → β → Bool} {g : α → β → γ}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hinj : ∀ a1 b1 a2 b2, g a1 b1 = g a2 b2 → a1 = a2 ∧ b1 = b2) :
    (xs.flatMap fun a => (ys.filter (f a)).map (g a)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hx
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨?_, ih hx.2, ?_⟩
      · exact (hy.filter _).map fun b1 b2 h => (hinj a b1 a b2 h).2
      · intro z1 hz1 z2 hz2 heq
        rw [List.mem_map] at hz1
        rw [List.mem_flatMap] at hz2
        rcases hz1 with ⟨b1, _, rfl⟩
        rcases hz2 with ⟨a2, ha2, hb2⟩
        rw [List.mem_map] at hb2
        rcases hb2 with ⟨b2, _, rfl⟩
        have haeq := (hinj a b1 a2 b2 heq).1
        exact hx.1 (haeq ▸ ha2)

theorem prodOf?_eq_some_of_mem_nodup {g : Grammar} {p : Prod}
    (hnodup : (g.prods.map (·.label)).Nodup) (hmem : p ∈ g.prods) :
    g.prodOf? p.label = some p := by
  unfold Grammar.prodOf?
  have key : ∀ (ps : List Prod), (ps.map (·.label)).Nodup → p ∈ ps →
      ps.filter (·.label == p.label) = [p] := by
    intro ps
    induction ps with
    | nil => intro _ hm; cases hm
    | cons q qs ih =>
        intro hnd hm
        rw [List.map_cons, List.nodup_cons] at hnd
        simp only [List.filter_cons]
        rcases List.mem_cons.mp hm with rfl | hmq
        · simp only [beq_self_eq_true, ↓reduceIte]
          have hnil : qs.filter (·.label == p.label) = [] := by
            rw [List.filter_eq_nil_iff]
            intro r hr
            simp only [beq_iff_eq]
            intro heq
            exact hnd.1 (List.mem_map.mpr ⟨r, hr, heq⟩)
          rw [hnil]
        · have hne : q.label ≠ p.label := fun heq => hnd.1 (List.mem_map.mpr ⟨p, hmq, heq.symm⟩)
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2 hmq
  rw [key g.prods hnodup hmem]

private theorem env_grammar_prods_nodup {env : Env} (hwf : EnvWF env) (scope : List String) :
    ((env.grammar scope).prods.map (·.label)).Nodup := by
  have htermProd_label : ∀ t : TermSig, (termProd t).label = termLabel t.name := fun t => by
    unfold termProd; split <;> rfl
  have hmap_term : ((env.terms.filter fun t => !scope.contains t.name && !env.isConst t.name).map
      termProd).map (·.label) =
      (env.terms.filter fun t => !scope.contains t.name && !env.isConst t.name).map (fun t => termLabel t.name) := by
    simp [List.map_map, Function.comp, htermProd_label]
  have hmap_nota : (env.notations.map notationProd).map (·.label) =
      env.notations.map (fun n => notaLabel n.head) := by
    simp [List.map_map, Function.comp, notationProd]
  have hmap_inf : (env.infixes.map infixProd).map (·.label) =
      env.infixes.map (fun op => infixLabel op.tok) := by
    simp [List.map_map, Function.comp, infixProd]
  have hmap_lift : (env.levels.flatMap fun a => (env.levels.filter (a.lt ·)).map (liftProd a)).map (·.label) =
      env.levels.flatMap fun a => (env.levels.filter (a.lt ·)).map (liftLabel a) := by
    rw [List.map_flatMap]
    congr 1; funext a
    simp [List.map_map, Function.comp, liftProd]
  have hndTerm : ((env.terms.filter fun t => !scope.contains t.name && !env.isConst t.name).map
      (fun t => termLabel t.name)).Nodup := by
    have h1 : ((env.terms.filter fun t => !scope.contains t.name && !env.isConst t.name).map TermSig.name).Nodup := by
      have hsub := List.Sublist.map TermSig.name (List.filter_sublist (l := env.terms)
        (p := fun t => !scope.contains t.name && !env.isConst t.name))
      exact hwf.terms_nodup.sublist hsub
    have h2 : (env.terms.filter fun t => !scope.contains t.name && !env.isConst t.name).map (fun t => termLabel t.name) =
        ((env.terms.filter fun t => !scope.contains t.name && !env.isConst t.name).map TermSig.name).map termLabel := by
      simp [List.map_map, Function.comp]
    rw [h2]
    exact h1.map fun a b h => by
      unfold termLabel at h
      have hch := congrArg String.toList h
      simp only [String.toList_append] at hch
      exact String.ext (List.append_cancel_left hch)
  have hndNota : (env.notations.map (fun n => notaLabel n.head)).Nodup := by
    have h2 : env.notations.map (fun n => notaLabel n.head) =
        (env.notations.map Notation.head).map notaLabel := by simp [List.map_map, Function.comp]
    rw [h2]
    exact hwf.notations_nodup.map fun a b h => by
      unfold notaLabel at h
      have hch := congrArg String.toList h
      simp only [String.toList_append] at hch
      exact String.ext (List.append_cancel_left hch)
  have hndInf : (env.infixes.map (fun op => infixLabel op.tok)).Nodup := by
    have h2 : env.infixes.map (fun op => infixLabel op.tok) =
        (env.infixes.map Infix.tok).map infixLabel := by simp [List.map_map, Function.comp]
    rw [h2]
    exact hwf.infixes_nodup.map fun a b h => by
      unfold infixLabel at h
      have hch := congrArg String.toList h
      simp only [String.toList_append] at hch
      exact String.ext (List.append_cancel_left hch)
  have hndLift : (env.levels.flatMap fun a => (env.levels.filter (a.lt ·)).map (liftLabel a)).Nodup :=
    nodup_flatMap_pair (env_levels_nodup env) (env_levels_nodup env) (fun _ _ _ _ h => liftLabel_inj h)
  have hstr_ne : ∀ (p1 p2 s1 s2 : String) (c1 c2 : Char) (t1 t2 : List Char),
      p1.toList = c1 :: t1 → p2.toList = c2 :: t2 → c1 ≠ c2 → p1 ++ s1 ≠ p2 ++ s2 := by
    intro p1 p2 s1 s2 c1 c2 t1 t2 hp1 hp2 hne heq
    have hch := congrArg String.toList heq
    simp only [String.toList_append, hp1, hp2, List.cons_append] at hch
    exact hne (List.cons.inj hch).1
  unfold Env.grammar
  simp only [List.map_append, List.map_cons, List.map_nil, varProd, parenProd,
    hmap_term, hmap_nota, hmap_inf, hmap_lift]
  repeat rw [List.nodup_append]
  refine ⟨⟨⟨⟨by decide, hndTerm, fun a ha b hb => ?_⟩, hndNota, fun a ha b hb => ?_⟩,
      hndInf, fun a ha b hb => ?_⟩, hndLift, fun a ha b hb => ?_⟩
  · rw [List.mem_map] at hb; rcases hb with ⟨t, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hstr_ne "paren" "app." "" t.name 'p' 'a' _ _ rfl rfl (by decide)
    · exact hstr_ne "var" "app." "" t.name 'v' 'a' _ _ rfl rfl (by decide)
  · rw [List.mem_map] at hb; rcases hb with ⟨n, _, rfl⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha
    rcases ha with (rfl | rfl) | ⟨t, _, rfl⟩
    · exact hstr_ne "paren" "nota." "" n.head 'p' 'n' _ _ rfl rfl (by decide)
    · exact hstr_ne "var" "nota." "" n.head 'v' 'n' _ _ rfl rfl (by decide)
    · exact hstr_ne "app." "nota." t.name n.head 'a' 'n' _ _ rfl rfl (by decide)
  · rw [List.mem_map] at hb; rcases hb with ⟨op, _, rfl⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha
    rcases ha with ((rfl | rfl) | ⟨t, _, rfl⟩) | ⟨n, _, rfl⟩
    · exact hstr_ne "paren" "infix." "" op.tok 'p' 'i' _ _ rfl rfl (by decide)
    · exact hstr_ne "var" "infix." "" op.tok 'v' 'i' _ _ rfl rfl (by decide)
    · exact hstr_ne "app." "infix." t.name op.tok 'a' 'i' _ _ rfl rfl (by decide)
    · exact hstr_ne "nota." "infix." n.head op.tok 'n' 'i' _ _ rfl rfl (by decide)
  · rw [List.mem_flatMap] at hb; rcases hb with ⟨x, _, hy⟩
    rw [List.mem_map] at hy; rcases hy with ⟨y, _, rfl⟩
    have hl : liftLabel x y = "lift." ++ (x.name ++ "." ++ y.name) := by
      unfold liftLabel; simp [String.append_assoc]
    rw [hl]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha
    rcases ha with (((rfl | rfl) | ⟨t, _, rfl⟩) | ⟨n, _, rfl⟩) | ⟨op, _, rfl⟩
    · exact hstr_ne "paren" "lift." "" _ 'p' 'l' _ _ rfl rfl (by decide)
    · exact hstr_ne "var" "lift." "" _ 'v' 'l' _ _ rfl rfl (by decide)
    · exact hstr_ne "app." "lift." t.name _ 'a' 'l' _ _ rfl rfl (by decide)
    · exact hstr_ne "nota." "lift." n.head _ 'n' 'l' _ _ rfl rfl (by decide)
    · exact hstr_ne "infix." "lift." op.tok _ 'i' 'l' _ _ rfl rfl (by decide)

private theorem env_grammar_prodOf? {env : Env} (hwf : EnvWF env) (scope : List String)
    {p : Prod} (hp : p ∈ (env.grammar scope).prods) :
    (env.grammar scope).prodOf? p.label = some p :=
  prodOf?_eq_some_of_mem_nodup (env_grammar_prods_nodup hwf scope) hp

private theorem env_grammar_derives_term0 {env : Env} (hwf : EnvWF env) (scope : List String)
    {ts : TermSig} (htsMem : ts ∈ env.terms) (hns : scope.contains ts.name = false)
    (hnc : env.isConst ts.name = false) (hargs : ts.args = []) :
    Derives (env.grammar scope) (lvl .max) [ts.name] (.node (termLabel ts.name) []) := by
  have hmem : termProd ts ∈ (env.grammar scope).prods := by
    simp only [Env.grammar, List.mem_append, List.mem_map, List.mem_filter]
    left; left; left; right
    exact ⟨ts, ⟨htsMem, by simp only [hns, hnc, Bool.not_false, Bool.and_self]⟩, rfl⟩
  have hpo := env_grammar_prodOf? hwf scope hmem
  have htp : termProd ts = GSLT.Readers.SLR.Prod.mk (termLabel ts.name) (lvl .max) [.lit ts.name] := by
    simp [termProd, hargs]
  have hitems : DerivesItems (env.grammar scope) (termProd ts).rhs [ts.name] [] := by
    rw [htp]; exact .lit ts.name .nil
  have hder := Derives.node (termProd ts) hpo [ts.name] [] hitems
  simpa [htp] using hder

private theorem env_grammar_derives_termApp {env : Env} (hwf : EnvWF env) (scope : List String)
    {ts : TermSig} (htsMem : ts ∈ env.terms) (hns : scope.contains ts.name = false)
    (hnc : env.isConst ts.name = false) (hne : ts.args.isEmpty = false)
    {toks : List String} {trees : List Tree}
    (hitems : DerivesItems (env.grammar scope)
      (List.replicate ts.args.length (.nt (lvl .max))) toks trees) :
    Derives (env.grammar scope) (lvl appPrec) (ts.name :: toks)
      (.node (termLabel ts.name) trees) := by
  have hmem : termProd ts ∈ (env.grammar scope).prods := by
    simp only [Env.grammar, List.mem_append, List.mem_map, List.mem_filter]
    left; left; left; right
    exact ⟨ts, ⟨htsMem, by simp only [hns, hnc, Bool.not_false, Bool.and_self]⟩, rfl⟩
  have hpo := env_grammar_prodOf? hwf scope hmem
  have hmapRep : ts.args.map (fun _ => Sym.nt (lvl .max)) =
      List.replicate ts.args.length (.nt (lvl .max)) := by
    induction ts.args with
    | nil => rfl
    | cons _ tl ih => simp [List.replicate_succ, ih]
  have htp : termProd ts = GSLT.Readers.SLR.Prod.mk (termLabel ts.name) (lvl appPrec)
      (.lit ts.name :: List.replicate ts.args.length (.nt (lvl .max))) := by
    simp [termProd, hne, hmapRep]
  have hdi : DerivesItems (env.grammar scope) (termProd ts).rhs (ts.name :: toks) trees := by
    rw [htp]; exact .lit ts.name hitems
  have hder := Derives.node (termProd ts) hpo (ts.name :: toks) trees hdi
  simpa [htp] using hder

private theorem env_grammar_derives_infix {env : Env} (hwf : EnvWF env) (scope : List String)
    {op : Infix} (hopMem : op ∈ env.infixes)
    {spanL spanR : List String} {tL tR : Tree}
    (hL : Derives (env.grammar scope) (lvl (if op.right then .num (op.prec + 1) else .num op.prec)) spanL tL)
    (hR : Derives (env.grammar scope) (lvl (if op.right then .num op.prec else .num (op.prec + 1))) spanR tR) :
    Derives (env.grammar scope) (lvl (.num op.prec)) (spanL ++ op.tok :: spanR)
      (.node (infixLabel op.tok) [tL, tR]) := by
  have hmem : infixProd op ∈ (env.grammar scope).prods := by
    simp only [Env.grammar, List.mem_append, List.mem_map]
    left; right; exact ⟨op, hopMem, rfl⟩
  have hpo := env_grammar_prodOf? hwf scope hmem
  have hprod : infixProd op = GSLT.Readers.SLR.Prod.mk (infixLabel op.tok) (lvl (.num op.prec))
      [.nt (lvl (if op.right then .num (op.prec + 1) else .num op.prec)),
       .lit op.tok,
       .nt (lvl (if op.right then .num op.prec else .num (op.prec + 1)))] := by
    unfold infixProd; cases op.right <;> rfl
  have hdi : DerivesItems (env.grammar scope) (infixProd op).rhs (spanL ++ op.tok :: spanR) [tL, tR] := by
    rw [hprod]
    exact DerivesItems.nt _ hL (.lit op.tok (by simpa using DerivesItems.nt _ hR .nil))
  have hder := Derives.node (infixProd op) hpo (spanL ++ op.tok :: spanR) [tL, tR] hdi
  simpa [hprod] using hder

private theorem lift_derives_elab {env : Env} (hwf : EnvWF env) {scope : List Var} {a b : Prec}
    {span : List String} {t : Tree} {res : EExpr × String}
    (ha : a ∈ env.levels) (hb : b ∈ env.levels) (hle : a.le b = true)
    (hder : Derives (env.grammar (scope.map (·.name))) (lvl b) span t)
    (helab : elabTree env scope t = .ok res) :
    ∃ t', Derives (env.grammar (scope.map (·.name))) (lvl a) span t' ∧
      elabTree env scope t' = .ok res := by
  rcases prec_eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨t, hder, helab⟩
  · refine ⟨.node (liftLabel a b) [t], ?_, ?_⟩
    · have hpm := env_grammar_prodOf? hwf (scope.map (·.name)) (liftProd_mem_grammar ha hb hlt)
      have hdi : DerivesItems (env.grammar (scope.map (·.name))) [Sym.nt (lvl b)] span [t] := by
        simpa using DerivesItems.nt (lvl b) hder .nil
      exact Derives.node (liftProd a b) hpm span [t] hdi
    · have hneVar : (liftLabel a b == "var") = false := by
        unfold liftLabel
        rw [String.append_assoc, String.append_assoc]
        exact str_prefix_ne "lift." _ "var" (by decide)
      have hlift : env.isLift (liftLabel a b) = true := isLift_liftLabel ha hb hlt
      simp [elabTree, elabTrees, Env.elabNode, hneVar, hlift, helab, bind, Except.bind, pure, Except.pure]

private theorem eexprToSExpr_var_inv {termIdx varIdx : String → Option Nat}
    {ee : EExpr} {vid : Nat}
    (h : eexprToSExpr termIdx varIdx ee = some (.var vid)) :
    ∃ x, ee = .var x ∧ varIdx x = some vid := by
  cases ee with
  | var x =>
      unfold eexprToSExpr at h
      cases hx : varIdx x with
      | none => simp [hx] at h
      | some v =>
          simp only [hx, Option.map_some, Option.some.injEq, SExpr.var.injEq] at h
          subst h; exact ⟨x, rfl, hx⟩
  | app f args =>
      unfold eexprToSExpr at h
      cases hf : termIdx f with
      | none => simp [hf] at h
      | some tid =>
          cases hargs : eexprToSExpr.eexprListToSExpr termIdx varIdx args with
          | none => simp [hf, hargs] at h
          | some _ => simp [hf, hargs] at h

/-- Semantic match between an `MM0Spec.module` `ExprSort` and a `Math.Env.grammar` derivation. -/
def ExprMatches (env : Env) (sortIdx : List (String × Nat))
    (scope : List Var) (varIdx termIdx : List (String × Nat))
    (es : ExprSort) (span : List String) : Prop :=
  ∃ (t : Tree) (ee : EExpr) (sName : String) (lv : Prec),
    ValidSpecPrec es.prec ∧
    natToPrec es.prec = lv ∧
    lv ∈ env.levels ∧
    Derives (env.grammar (scope.map (·.name))) (lvl lv) span t ∧
    elabTree env scope t = .ok (ee, sName) ∧
    eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee = some es.e ∧
    sortIdx.lookup sName = some es.sort

/-- Match between an already-coerced `SExpr` argument and the corresponding `Env.args` element. -/
def CoercedArgMatches (env : Env) (_sortIdx : List (String × Nat))
    (scope : List Var) (varIdx termIdx : List (String × Nat))
    (t : TermSig) (argIdx : Nat) (eRaw : EExpr × String) (ce : SExpr) : Prop :=
  ∃ ee',
    ((let (s, bound) := t.args.getD argIdx ("", false)
      if bound then
        match eRaw.1 with
        | .var x =>
            if scope.any (fun v => v.name == x && v.bound) && eRaw.2 == s then Except.ok eRaw.1
            else Except.error s!"{t.name}: {x} is not a bound variable of sort {s}"
        | _ => Except.error s!"{t.name}: an expression where a bound variable is wanted"
      else env.coerce eRaw.1 eRaw.2 s) : Except String EExpr) = Except.ok ee' ∧
    eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee' = some ce

private theorem coerceArg_refines
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {f : String} {tid : Nat} {ts : TermSig} {decl : TermDecl}
    (hf : ctx.terms.lookup f = some tid) (htf : env.term? f = some ts)
    (hsig : ctx.termSig tid = some decl)
    {idx : Nat} {b : Binder} (hb : decl.arguments[idx]? = some b)
    {es : ExprSort} {ee : EExpr} {sName : String} {ce : SExpr}
    (hee : eexprToSExpr (fun k => ctx.terms.lookup k) (fun k => varIdx.lookup k) ee = some es.e)
    (hs : sortIdx.lookup sName = some es.sort)
    (hc : coerceArg ctx es (binderIsBound b) (binderSort b) = some ce) :
    CoercedArgMatches env sortIdx scope varIdx ctx.terms ts idx (ee, sName) ce := by
  obtain ⟨ts', decl', htf', hsig', hlen, hargs, _⟩ := href.terms.2.2.2.2.1 f tid hf
  rw [htf] at htf'; cases Option.some.inj htf'
  rw [hsig] at hsig'; cases Option.some.inj hsig'
  have hlt : idx < ts.args.length := by
    have hlt' : idx < decl.arguments.length := (List.getElem?_eq_some_iff.mp hb).1
    omega
  have hargSpec := hargs idx hlt
  rw [hb] at hargSpec
  have hgetD : ts.args.getD idx ("", false) = ts.args[idx] := by
    simp [List.getD, List.getElem?_eq_getElem hlt]
  unfold CoercedArgMatches
  rw [hgetD]
  cases b with
  | bound asrt =>
      rcases hargSpec with ⟨hbnd, hasrt⟩
      have hbnd' : ts.args[idx].2 = true := hbnd
      simp only [hbnd', ↓reduceIte]
      unfold coerceArg binderIsBound binderSort at hc
      dsimp only at hc
      cases he : es.e with
      | app _ _ => rw [he] at hc; simp at hc
      | var vid =>
          rw [he] at hc hee
          dsimp only at hc
          obtain ⟨x, rfl, hvarx⟩ := eexprToSExpr_var_inv hee
          obtain ⟨v, vs, hvFind, hvSort, hvInfo⟩ := href.varRel x vid hvarx
          rw [hvInfo] at hc
          cases hvb : v.bound with
          | false => simp [hvb] at hc
          | true =>
              simp only [hvb, ↓reduceIte] at hc
              split at hc
              · next heq =>
                  cases Option.some.inj hc
                  have hsortEq : es.sort = asrt := eq_of_beq heq
                  subst hsortEq
                  have hnmEq : sName = ts.args[idx].1 := href.sorts.2.2.1 sName ts.args[idx].1 es.sort hs hasrt
                  have hvMem : v ∈ scope := List.mem_of_find?_eq_some hvFind
                  have hvNm : v.name = x := eq_of_beq (List.find?_some (p := fun u : Var => u.name == x) hvFind)
                  have hany : scope.any (fun u => u.name == x && u.bound) = true := by
                    rw [List.any_eq_true]
                    exact ⟨v, hvMem, by simp [hvNm, hvb]⟩
                  exact ⟨.var x, by simp [hany, hnmEq], hee⟩
              · cases hc
  | regular asrt deps =>
      rcases hargSpec with ⟨hbnd, hasrt⟩
      have hbnd' : ts.args[idx].2 = false := hbnd
      simp only [hbnd', Bool.false_eq_true, ↓reduceIte]
      unfold coerceArg binderIsBound binderSort at hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      exact coerceTo_refines_env_coerce href.envWF href.sorts href.terms href.coe hs hasrt hee hc

/-- Helper proving `Env.args` matches a list of individually coerced `SExpr` arguments. -/
private theorem env_args_of_coerced
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx termIdx : List (String × Nat)}
    {t : TermSig} {xs : List ((EExpr × String) × Nat)} {ses : List SExpr}
    (hlen : xs.length = t.args.length)
    (hlen2 : ses.length = xs.length)
    (hall : ∀ k (hk : k < xs.length) (hks : k < ses.length),
      CoercedArgMatches env sortIdx scope varIdx termIdx t xs[k].2 xs[k].1 ses[k]) :
    ∃ ees, env.args scope t xs = .ok ees ∧
      eexprToSExpr.eexprListToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ees = some ses := by
  have hmap : ∀ (ys : List ((EExpr × String) × Nat)) (zs : List SExpr),
      zs.length = ys.length →
      (∀ k (hk : k < ys.length) (hkz : k < zs.length),
        CoercedArgMatches env sortIdx scope varIdx termIdx t ys[k].2 ys[k].1 zs[k]) →
      ∃ ees,
        ys.mapM (fun ((e, s'), i) => do
          let (s, bound) := t.args.getD i ("", false)
          if bound then
            match e with
            | .var x =>
                if scope.any (fun v => v.name == x && v.bound) && s' == s then pure e
                else throw s!"{t.name}: {x} is not a bound variable of sort {s}"
            | _ => throw s!"{t.name}: an expression where a bound variable is wanted"
          else env.coerce e s' s) = .ok ees ∧
        eexprToSExpr.eexprListToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ees = some zs := by
    intro ys
    induction ys with
    | nil =>
        intro zs hzl _
        cases zs with
        | nil => exact ⟨[], rfl, rfl⟩
        | cons _ _ => simp at hzl
    | cons y yt ih =>
        intro zs hzl hall'
        cases zs with
        | nil => simp at hzl
        | cons z zt =>
            have h0 := hall' 0 (by simp) (by simp)
            simp only [List.getElem_cons_zero] at h0
            obtain ⟨ee0, hee0, hse0⟩ := h0
            obtain ⟨ees, hees, hses⟩ := ih zt (by simp at hzl; omega) (fun k hk hkz => by
              have h' := hall' (k + 1) (by simp; omega) (by simp; omega)
              simpa using h')
            refine ⟨ee0 :: ees, ?_, by simp [eexprToSExpr.eexprListToSExpr, hse0, hses]⟩
            rcases y with ⟨⟨e, s'⟩, i⟩
            simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure, throw, throwThe,
              MonadExceptOf.throw] at hee0 hees ⊢
            rw [hee0, hees]
  obtain ⟨ees, hees, hses⟩ := hmap xs ses hlen2 hall
  refine ⟨ees, ?_, hses⟩
  unfold Env.args
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact hees

/-- Prefix-slice of notation items already parsed in an `f.nota` frame. -/
def NotaPrefixDone (env : Env) (sortIdx : List (String × Nat))
    (scope : List Var) (varIdx termIdx : List (String × Nat)) (ts : TermSig)
    (doneLits : List Lit) (doneToks : List String) (doneTrees : List Tree)
    (built : List (Nat × SExpr)) : Prop :=
  DerivesItems (env.grammar (scope.map (·.name))) (doneLits.map litSym) doneToks doneTrees ∧
  ∃ es, elabTrees env scope doneTrees = .ok es ∧
    let idxs := doneLits.filterMap fun l => match l with | .var i _ => some i | .const _ => none
    es.length = idxs.length ∧
    ∀ k (hk : k < idxs.length) (hke : k < es.length),
      ∃ ce, built.lookup idxs[k] = some ce ∧
        CoercedArgMatches env sortIdx scope varIdx termIdx ts idxs[k] es[k] ce

private theorem derivesItems_append {g : Grammar} :
    ∀ {s1 s2 : List Sym} {w1 w2 : List String} {t1 t2 : List Tree},
      DerivesItems g s1 w1 t1 → DerivesItems g s2 w2 t2 →
      DerivesItems g (s1 ++ s2) (w1 ++ w2) (t1 ++ t2)
  | [], _, _, _, _, _, h1, h2 => by
      cases h1; simpa using h2
  | .lit c :: s1', s2, _, w2, _, t2, h1, h2 => by
      cases h1 with
      | lit _ hr => simpa [List.cons_append] using DerivesItems.lit c (derivesItems_append hr h2)
  | .tok c :: s1', s2, _, w2, _, t2, h1, h2 => by
      cases h1 with
      | tok _ x hc hx hr => simpa [List.cons_append] using DerivesItems.tok c x hc hx (derivesItems_append hr h2)
  | .nt n :: s1', s2, _, w2, _, t2, h1, h2 => by
      cases h1 with
      | nt _ hd hr => simpa [List.append_assoc] using DerivesItems.nt n hd (derivesItems_append hr h2)
  | .eof :: _, _, _, _, _, _, h1, _ => by cases h1

private theorem elabTrees_append {env : Env} {scope : List Var} {t1 t2 : List Tree}
    {e1 e2 : List (EExpr × String)}
    (h1 : elabTrees env scope t1 = .ok e1) (h2 : elabTrees env scope t2 = .ok e2) :
    elabTrees env scope (t1 ++ t2) = .ok (e1 ++ e2) := by
  induction t1 generalizing e1 with
  | nil => simp [elabTrees] at h1; subst h1; exact h2
  | cons t ts ih =>
      simp only [List.cons_append, elabTrees, bind, Except.bind, pure, Except.pure] at h1 ⊢
      cases ht : elabTree env scope t with
      | error _ => simp [ht] at h1
      | ok a =>
          simp only [ht] at h1 ⊢
          cases hts : elabTrees env scope ts with
          | error _ => simp [hts] at h1
          | ok as =>
              simp only [hts, Except.ok.injEq] at h1
              subst h1
              rw [ih hts]; rfl

/-- **McBride Zipper Invariant (`FramesOk`)** for `MM0Spec.module`'s 8-constructor Pratt/notation
frame stack. -/
inductive FramesOk (env : Env) (sortIdx : List (String × Nat))
    (scope : List Var) (varIdx : List (String × Nat))
    (nsorts nterms : Nat) (ctx : SpecParseCtx)
    (prec0 : Prec) (allToks : List String) :
    List Frame → Prec → List String → Prop where
  | done :
      prec0 ∈ env.levels →
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks [.done] prec0 allToks
  | expr {prec : Nat} {p : Prec} {rest : List Frame} {startToks : List String}
      (hval : ValidSpecPrec prec) (hp : natToPrec prec = p) (hlev : p ∈ env.levels)
      (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks rest p startToks) :
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks (.expr prec :: rest) p startToks
  | lhs {prec : Nat} {p need : Prec} {lhs : ExprSort} {rest : List Frame}
      {span curToks : List String}
      (hval : ValidSpecPrec prec) (hp : natToPrec prec = p) (hlev : p ∈ env.levels)
      (hneedLeP : need.le p = true)
      (hneedLeLhs : need.le (natToPrec lhs.prec) = true)
      (hlhs : ExprMatches env sortIdx scope varIdx ctx.terms lhs span)
      (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks rest need (span ++ curToks)) :
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks (.lhs prec lhs :: rest) p curToks
  | lhsRhs {prec p2 iid : Nat} {p need : Prec} {lhs : ExprSort} {rest : List Frame}
      {span curToks : List String} {op : Infix} {inf : SpecInfix}
      (hval : ValidSpecPrec prec) (hp : natToPrec prec = p) (hlev : p ∈ env.levels)
      (hneedLeP : need.le p = true)
      (hopMem : op ∈ env.infixes) (hinfGet : ctx.infixes[iid]? = some inf)
      (hinfRa : inf.rassoc = op.right) (hinfTid : ctx.terms.lookup op.term = some inf.tid)
      (hopLim : op.prec ≤ precLim)
      (hpLeOp : p.le (.num op.prec) = true)
      (hp2Eq : p2 = if op.right then op.prec else op.prec + 1)
      (hlhsNeed : (if op.right then Prec.num (op.prec + 1) else Prec.num op.prec).le (natToPrec lhs.prec) = true)
      (hlhs : ExprMatches env sortIdx scope varIdx ctx.terms lhs span)
      (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks rest need
        (span ++ op.tok :: curToks)) :
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks
        (.lhsRhs prec p2 iid lhs :: rest) (natToPrec p2) curToks
  | lhsInner {prec p2 iid : Nat} {p need : Prec} {lhs oldrhs : ExprSort} {rest : List Frame}
      {spanL startToks : List String} {op : Infix} {inf : SpecInfix}
      (hval : ValidSpecPrec prec) (hp : natToPrec prec = p) (hlev : p ∈ env.levels)
      (hneedLeP : need.le p = true)
      (hopMem : op ∈ env.infixes) (hinfGet : ctx.infixes[iid]? = some inf)
      (hinfRa : inf.rassoc = op.right) (hinfTid : ctx.terms.lookup op.term = some inf.tid)
      (hopLim : op.prec ≤ precLim)
      (hpLeOp : p.le (.num op.prec) = true)
      (hp2Eq : p2 = if op.right then op.prec else op.prec + 1)
      (hlhsNeed : (if op.right then Prec.num (op.prec + 1) else Prec.num op.prec).le (natToPrec lhs.prec) = true)
      (hlhs : ExprMatches env sortIdx scope varIdx ctx.terms lhs spanL)
      (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks rest need
        (spanL ++ op.tok :: startToks)) :
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks
        (.lhsInner prec p2 iid lhs oldrhs :: rest) (natToPrec p2) startToks
  | paren {need : Prec} {rest : List Frame} {curToks : List String}
      (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks rest need ("(" :: curToks)) :
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks (.paren :: rest) (.num 0) curToks
  | nota {tid nargs nprec : Nat} {remSL : List SpecNLit} {built : List (Nat × SExpr)}
      {rest : List Frame} {n : Notation} {ts : TermSig} {doneML remML : List Lit}
      {doneToks curToks : List String} {doneTrees : List Tree} {need : Prec}
      (hnMem : n ∈ env.notations) (htf : env.term? n.term = some ts)
      (htid : ctx.terms.lookup n.term = some tid) (hnargs : nargs = ts.args.length)
      (hnprecVal : ValidSpecPrec nprec) (hnprecEq : natToPrec nprec = n.prec)
      (hneedLe : need.le n.prec = true)
      (hsplit : n.lits = doneML ++ remML)
      (hremRel : SpecLitsRel ctx.tokMap remSL remML)
      (hdone : NotaPrefixDone env sortIdx scope varIdx ctx.terms ts doneML doneToks doneTrees built)
      (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks rest need
        (n.head :: (doneToks ++ curToks))) :
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks
        (.nota tid nargs nprec remSL built :: rest)
        (match remML with | .var _ mq :: _ => mq | _ => n.prec) curToks
  | app {tid nargs idx : Nat} {revArgs : List SExpr} {rest : List Frame}
      {ts : TermSig} {doneToks curToks : List String} {doneTrees : List Tree}
      {doneEs : List (EExpr × String)} {need : Prec}
      (htsMem : ts ∈ env.terms)
      (hnotScope : (scope.map (·.name)).contains ts.name = false)
      (hnotConst : env.isConst ts.name = false)
      (htid : ctx.terms.lookup ts.name = some tid)
      (hnargs : nargs = ts.args.length) (hpos : 0 < nargs) (hidxLt : idx < nargs)
      (hneedLe : need.le appPrec = true)
      (hlenRev : revArgs.length = idx)
      (hlenTrees : doneTrees.length = idx)
      (hlenEs : doneEs.length = idx)
      (hder : DerivesItems (env.grammar (scope.map (·.name)))
        (List.replicate idx (.nt (lvl .max))) doneToks doneTrees)
      (helab : elabTrees env scope doneTrees = .ok doneEs)
      (hcoerced : ∀ k (hk : k < idx),
        CoercedArgMatches env sortIdx scope varIdx ctx.terms ts k
          (doneEs[k]'(by omega))
          (revArgs.reverse[k]'(by simp [hlenRev]; omega)))
      (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks rest need
        (ts.name :: (doneToks ++ curToks))) :
      FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0 allToks
        (.app tid nargs idx revArgs :: rest) .max curToks

/-- Full parser configuration invariant for `MM0Spec.module`'s `parse.loop`. -/
inductive ConfigOk (env : Env) (sortIdx : List (String × Nat))
    (scope : List Var) (varIdx : List (String × Nat))
    (nsorts nterms : Nat) (ctx : SpecParseCtx)
    (prec0 : Prec) (allInner after : List UInt8) :
    ParseMode → List UInt8 → ExprSort → List Frame → Prop where
  | prefix_ {pprec : Nat} {p : Prec} {inner : List UInt8} {ret : ExprSort} {frames : List Frame}
      (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
      (hval : ValidSpecPrec pprec) (hp : natToPrec pprec = p) (hlev : p ∈ env.levels)
      (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
        (mathTokens env.left env.right (bytesToRawString allInner))
        frames p (mathTokens env.left env.right (bytesToRawString inner))) :
      ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
        (.prefix_ pprec) (wsMath (inner ++ 0x24 :: after)) ret frames
  | nota {inner : List UInt8} {ret : ExprSort}
      {tid nargs nprec : Nat} {remSL : List SpecNLit} {built : List (Nat × SExpr)}
      {rest : List Frame} {p : Prec}
      (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
      (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
        (mathTokens env.left env.right (bytesToRawString allInner))
        (.nota tid nargs nprec remSL built :: rest) p
        (mathTokens env.left env.right (bytesToRawString inner))) :
      ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
        .nota (wsMath (inner ++ 0x24 :: after)) ret (.nota tid nargs nprec remSL built :: rest)
  | ret {inner : List UInt8} {ret : ExprSort} {frames : List Frame} {need : Prec}
      {span : List String}
      (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
      (hmatch : ExprMatches env sortIdx scope varIdx ctx.terms ret span)
      (hneed : need.le (natToPrec ret.prec) = true)
      (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
        (mathTokens env.left env.right (bytesToRawString allInner))
        frames need (span ++ mathTokens env.left env.right (bytesToRawString inner))) :
      ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
        .ret (wsMath (inner ++ 0x24 :: after)) ret frames
  | lhs {inner : List UInt8} {ret lhsEs : ExprSort} {prec : Nat} {rest : List Frame} {p : Prec}
      (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
      (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
        (mathTokens env.left env.right (bytesToRawString allInner))
        (.lhs prec lhsEs :: rest) p (mathTokens env.left env.right (bytesToRawString inner))) :
      ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
        .lhs (wsMath (inner ++ 0x24 :: after)) ret (.lhs prec lhsEs :: rest)
  | inner {inner : List UInt8} {ret lhsEs rhsEs : ExprSort} {prec p2 iid : Nat}
      {rest : List Frame} {spanR : List String}
      (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
      (hrhs : ExprMatches env sortIdx scope varIdx ctx.terms rhsEs spanR)
      (hrhsNeed : (natToPrec p2).le (natToPrec rhsEs.prec) = true)
      (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
        (mathTokens env.left env.right (bytesToRawString allInner))
        (.lhsInner prec p2 iid lhsEs rhsEs :: rest) (natToPrec p2)
        (spanR ++ mathTokens env.left env.right (bytesToRawString inner))) :
      ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
        .inner (wsMath (inner ++ 0x24 :: after)) ret (.lhsInner prec p2 iid lhsEs rhsEs :: rest)

private theorem prec_le_trans {a b c : Prec} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [Prec.le] at h1 h2 ⊢
  omega

private theorem prec_le_max (a : Prec) : a.le .max = true := by
  cases a <;> rfl

private theorem prec_le_refl (a : Prec) : a.le a = true := by
  cases a <;> simp [Prec.le]

private theorem label_disjoint_term (env : Env) (f : String) :
    (termLabel f == "var") = false ∧
    (termLabel f == "paren") = false ∧
    env.isLift (termLabel f) = false := by
  refine ⟨str_prefix_ne "app." f "var" (by decide),
          str_prefix_ne "app." f "paren" (by decide), ?_⟩
  unfold Env.isLift
  cases h : env.levels.any (fun a => env.levels.any fun b => a.lt b && (liftLabel a b == termLabel f)) with
  | false => rfl
  | true =>
      rw [List.any_eq_true] at h
      rcases h with ⟨a, _, hb⟩
      rw [List.any_eq_true] at hb
      rcases hb with ⟨b, _, hcond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hch := congrArg String.toList hcond.2
      unfold liftLabel termLabel at hch
      simp only [String.toList_append] at hch
      have h1 : "lift.".toList = ['l', 'i', 'f', 't', '.'] := by decide +kernel
      have h2 : "app.".toList = ['a', 'p', 'p', '.'] := by decide +kernel
      rw [h1, h2] at hch; simp at hch

private theorem label_disjoint_nota (env : Env) (c : String) :
    (notaLabel c == "var") = false ∧
    (notaLabel c == "paren") = false ∧
    env.isLift (notaLabel c) = false ∧
    env.terms.find? (termLabel ·.name == notaLabel c) = none := by
  refine ⟨str_prefix_ne "nota." c "var" (by decide),
          str_prefix_ne "nota." c "paren" (by decide), ?_, ?_⟩
  · unfold Env.isLift
    cases h : env.levels.any (fun a => env.levels.any fun b => a.lt b && (liftLabel a b == notaLabel c)) with
    | false => rfl
    | true =>
        rw [List.any_eq_true] at h
        rcases h with ⟨a, _, hb⟩
        rw [List.any_eq_true] at hb
        rcases hb with ⟨b, _, hcond⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hch := congrArg String.toList hcond.2
        unfold liftLabel notaLabel at hch
        simp only [String.toList_append] at hch
        have h1 : "lift.".toList = ['l', 'i', 'f', 't', '.'] := by decide +kernel
        have h2 : "nota.".toList = ['n', 'o', 't', 'a', '.'] := by decide +kernel
        rw [h1, h2] at hch; simp at hch
  · rw [List.find?_eq_none]
    intro t _
    cases h : (termLabel t.name == notaLabel c) with
    | false => exact Bool.false_ne_true
    | true =>
        have hch := congrArg String.toList (eq_of_beq h)
        unfold termLabel notaLabel at hch
        simp only [String.toList_append] at hch
        have h1 : "app.".toList = ['a', 'p', 'p', '.'] := by decide +kernel
        have h2 : "nota.".toList = ['n', 'o', 't', 'a', '.'] := by decide +kernel
        rw [h1, h2] at hch; simp at hch

private theorem label_disjoint_infix (env : Env) (c : String) :
    (infixLabel c == "var") = false ∧
    (infixLabel c == "paren") = false ∧
    env.isLift (infixLabel c) = false ∧
    env.terms.find? (termLabel ·.name == infixLabel c) = none ∧
    env.notations.find? (notaLabel ·.head == infixLabel c) = none := by
  refine ⟨str_prefix_ne "infix." c "var" (by decide),
          str_prefix_ne "infix." c "paren" (by decide), ?_, ?_, ?_⟩
  · unfold Env.isLift
    cases h : env.levels.any (fun a => env.levels.any fun b => a.lt b && (liftLabel a b == infixLabel c)) with
    | false => rfl
    | true =>
        rw [List.any_eq_true] at h
        rcases h with ⟨a, _, hb⟩
        rw [List.any_eq_true] at hb
        rcases hb with ⟨b, _, hcond⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hch := congrArg String.toList hcond.2
        unfold liftLabel infixLabel at hch
        simp only [String.toList_append] at hch
        have h1 : "lift.".toList = ['l', 'i', 'f', 't', '.'] := by decide +kernel
        have h2 : "infix.".toList = ['i', 'n', 'f', 'i', 'x', '.'] := by decide +kernel
        rw [h1, h2] at hch; simp at hch
  · rw [List.find?_eq_none]
    intro t _
    cases h : (termLabel t.name == infixLabel c) with
    | false => exact Bool.false_ne_true
    | true =>
        have hch := congrArg String.toList (eq_of_beq h)
        unfold termLabel infixLabel at hch
        simp only [String.toList_append] at hch
        have h1 : "app.".toList = ['a', 'p', 'p', '.'] := by decide +kernel
        have h2 : "infix.".toList = ['i', 'n', 'f', 'i', 'x', '.'] := by decide +kernel
        rw [h1, h2] at hch; simp at hch
  · rw [List.find?_eq_none]
    intro n _
    cases h : (notaLabel n.head == infixLabel c) with
    | false => exact Bool.false_ne_true
    | true =>
        have hch := congrArg String.toList (eq_of_beq h)
        unfold notaLabel infixLabel at hch
        simp only [String.toList_append] at hch
        have h1 : "nota.".toList = ['n', 'o', 't', 'a', '.'] := by decide +kernel
        have h2 : "infix.".toList = ['i', 'n', 'f', 'i', 'x', '.'] := by decide +kernel
        rw [h1, h2] at hch; simp at hch

private theorem find_termLabel_eq {env : Env} (hwf : EnvWF env) {t : TermSig} (ht : t ∈ env.terms) :
    env.terms.find? (termLabel ·.name == termLabel t.name) = some t := by
  cases h : env.terms.find? (termLabel ·.name == termLabel t.name) with
  | none =>
      have hf := List.find?_eq_none.mp h t ht; simp at hf
  | some t' =>
      have hm := List.mem_of_find?_eq_some h
      have heq : termLabel t'.name = termLabel t.name :=
        eq_of_beq (List.find?_some (p := fun x : TermSig => termLabel x.name == termLabel t.name) h)
      have hnm : t'.name = t.name := by
        unfold termLabel at heq
        have hch := congrArg String.toList heq
        simp only [String.toList_append] at hch
        exact String.ext (List.append_cancel_left hch)
      exact congrArg some (eq_of_map_nodup hwf.terms_nodup hm ht hnm)

private theorem find_notaLabel_eq {env : Env} (hwf : EnvWF env) {n : Notation} (hn : n ∈ env.notations) :
    env.notations.find? (notaLabel ·.head == notaLabel n.head) = some n := by
  cases h : env.notations.find? (notaLabel ·.head == notaLabel n.head) with
  | none =>
      have hf := List.find?_eq_none.mp h n hn; simp at hf
  | some n' =>
      have hm := List.mem_of_find?_eq_some h
      have heq : notaLabel n'.head = notaLabel n.head :=
        eq_of_beq (List.find?_some (p := fun x : Notation => notaLabel x.head == notaLabel n.head) h)
      have hnm : n'.head = n.head := by
        unfold notaLabel at heq
        have hch := congrArg String.toList heq
        simp only [String.toList_append] at hch
        exact String.ext (List.append_cancel_left hch)
      exact congrArg some (eq_of_map_nodup hwf.notations_nodup hm hn hnm)

private theorem find_infixLabel_eq {env : Env} (hwf : EnvWF env) {op : Infix} (hop : op ∈ env.infixes) :
    env.infixes.find? (infixLabel ·.tok == infixLabel op.tok) = some op := by
  cases h : env.infixes.find? (infixLabel ·.tok == infixLabel op.tok) with
  | none =>
      have hf := List.find?_eq_none.mp h op hop; simp at hf
  | some op' =>
      have hm := List.mem_of_find?_eq_some h
      have heq : infixLabel op'.tok = infixLabel op.tok :=
        eq_of_beq (List.find?_some (p := fun x : Infix => infixLabel x.tok == infixLabel op.tok) h)
      have hnm : op'.tok = op.tok := by
        unfold infixLabel at heq
        have hch := congrArg String.toList heq
        simp only [String.toList_append] at hch
        exact String.ext (List.append_cancel_left hch)
      exact congrArg some (eq_of_map_nodup hwf.infixes_nodup hm hop hnm)

private theorem lit_var_unique_in_notation {env : Env} (hwf : EnvWF env) {n : Notation}
    (hn : n ∈ env.notations) {ts : TermSig} (htf : env.term? n.term = some ts) :
    let idxs := n.lits.filterMap fun l => match l with | .var i _ => some i | .const _ => none
    idxs.Nodup ∧ ∀ i < ts.args.length, i ∈ idxs := by
  obtain ⟨_, _, _, ⟨t', ht'Mem, ht'Nm, hcount, hlt⟩, _⟩ := hwf.notations_wf n hn
  have htEq : ts = t' := by
    have hf : env.term? n.term = some t' := by rw [← ht'Nm]; exact term_find_eq_of_mem hwf ht'Mem
    rw [htf] at hf; exact Option.some.inj hf
  subst htEq
  have hfilterCount : ∀ (lits : List Lit) (i : Nat),
      ((lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none).filter (· == i)).length =
      (lits.filter fun l => match l with | .var j _ => j == i | .const _ => false).length := by
    intro lits i
    induction lits with
    | nil => rfl
    | cons l rest ih =>
        cases l with
        | const _ => simpa using ih
        | var j q =>
            simp only [List.filterMap_cons, List.filter_cons]
            by_cases hji : j == i
            · simp [hji, ih]
            · simp [hji, ih]
  have hmem : ∀ i < ts.args.length,
      i ∈ n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none := by
    intro i hi
    have hlen1 : ((n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none).filter (· == i)).length = 1 :=
      (hfilterCount n.lits i).trans (hcount i hi)
    cases hf : (n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none).filter (· == i) with
    | nil => simp [hf] at hlen1
    | cons x xs =>
        have hxF : x ∈ (n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none).filter (· == i) :=
          hf ▸ List.mem_cons_self
        have ⟨hxm, hxeq⟩ := List.mem_filter.mp hxF
        exact eq_of_beq hxeq ▸ hxm
  have hnodup : (n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none).Nodup := by
    have hcountAll : ∀ x ∈ (n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none),
        ((n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none).filter (· == x)).length = 1 := by
      intro x hx
      rw [List.mem_filterMap] at hx
      rcases hx with ⟨l, hl, hxl⟩
      cases l with
      | const _ => cases hxl
      | var j q =>
          cases Option.some.inj hxl
          rw [hfilterCount]
          exact hcount x (hlt x q hl)
    clear hmem hcount hfilterCount hlt
    generalize (n.lits.filterMap fun l => match l with | .var j _ => some j | .const _ => none) = xs at hcountAll ⊢
    induction xs with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
        rw [List.nodup_cons]
        have ha := hcountAll a List.mem_cons_self
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
          Nat.succ.injEq, List.length_eq_zero_iff] at ha
        have hnot : a ∉ tl := by
          intro hmem
          have hm : a ∈ tl.filter (· == a) := List.mem_filter.mpr ⟨hmem, by simp⟩
          rw [ha] at hm; cases hm
        refine ⟨hnot, ih fun x hx => ?_⟩
        have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
        have hx' := hcountAll x (List.mem_cons_of_mem _ hx)
        simpa [List.filter_cons, beq_false_of_ne hne.symm] using hx'
  exact ⟨hnodup, hmem⟩

private theorem orderNamedArgs_getElem {nargs : Nat} {built : List (Nat × SExpr)}
    {ordered : List SExpr} (h : orderNamedArgs nargs built = some ordered) :
    ordered.length = nargs ∧ ∀ i (_hi : i < nargs) (hio : i < ordered.length),
      built.lookup i = some ordered[i] := by
  have key : ∀ (ks : List Nat) (ys : List SExpr),
      ks.mapM (fun i => built.lookup i) = some ys →
      ys.length = ks.length ∧ ∀ j (hj : j < ks.length) (hjy : j < ys.length),
        built.lookup ks[j] = some ys[j] := by
    intro ks
    induction ks with
    | nil =>
        intro ys h; simp at h; subst h; exact ⟨rfl, fun _ hj _ => by simp at hj⟩
    | cons k kt ih =>
        intro ys h
        simp only [List.mapM_cons, bind, Option.bind, pure] at h
        cases hk : built.lookup k with
        | none => simp [hk] at h
        | some v =>
            simp only [hk] at h
            cases hrest : kt.mapM (fun i => built.lookup i) with
            | none => simp [hrest] at h
            | some vt =>
                simp only [hrest, Option.some.injEq] at h
                subst h
                obtain ⟨hl, hget⟩ := ih vt hrest
                refine ⟨by simp [hl], fun j hj hjy => ?_⟩
                cases j with
                | zero => exact hk
                | succ j' => exact hget j' (by simp at hj; omega) (by simp at hjy; omega)
  obtain ⟨hl, hget⟩ := key (List.range nargs) ordered h
  rw [List.length_range] at hl
  refine ⟨hl, fun i hi hio => ?_⟩
  have h' := hget i (by rw [List.length_range]; exact hi) hio
  simpa [List.getElem_range] using h'

abbrev StepPost (env : Env) (sortIdx : List (String × Nat)) (scope : List Var)
    (varIdx : List (String × Nat)) (nsorts nterms : Nat) (ctx : SpecParseCtx)
    (prec0 : Prec) (allInner after : List UInt8) (res : ParseStepRes) : Prop :=
  match res with
  | .err => True
  | .ok es finalBs =>
      ∃ finalInner span,
        (∀ b ∈ finalInner, b ≠ 0x24) ∧
        finalBs = wsMath (finalInner ++ 0x24 :: after) ∧
        mathTokens env.left env.right (bytesToRawString allInner) =
          span ++ mathTokens env.left env.right (bytesToRawString finalInner) ∧
        ExprMatches env sortIdx scope varIdx ctx.terms es span ∧
        prec0.le (natToPrec es.prec) = true
  | .go m' bs' ret' frames' =>
      ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after m' bs' ret' frames'

private theorem parseStep_sound_prefix
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 : Prec} {allInner after : List UInt8}
    {pprec : Nat} {p : Prec} {inner : List UInt8} {ret : ExprSort} {frames : List Frame}
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24) (hval : ValidSpecPrec pprec) (hp : natToPrec pprec = p)
    (_hlev : p ∈ env.levels)
    (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
      (mathTokens env.left env.right (bytesToRawString allInner)) frames p
      (mathTokens env.left env.right (bytesToRawString inner))) :
    StepPost env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
      (parseStep ctx (.prefix_ pprec) (wsMath (inner ++ 0x24 :: after)) ret frames) := by
      unfold StepPost parseStep; dsimp only
      cases hmt : mathTok ctx.delims (wsMath (inner ++ 0x24 :: after)) with
      | none => trivial
      | some tokPr =>
          rcases tokPr with ⟨tokBytes, restBs⟩
          obtain ⟨_, _, inner', _, hnoDol', rfl, htokSplit⟩ :=
            mathTok_spec href.delims inner after hnoDol hmt
          dsimp only
          let sym := bytesToRawString tokBytes
          cases htkMap : ctx.tokMap.lookup sym with
          | some tokId =>
              dsimp only
              by_cases h0 : tokId == 0
              · simp only [h0, ↓reduceIte]
                have htok0 : tokId = 0 := eq_of_beq h0
                subst htok0
                have hsym : bytesToRawString tokBytes = "(" := (href.lparen sym).mp htkMap
                rw [hsym] at htokSplit
                rw [htokSplit] at hframes
                exact .prefix_ hnoDol' (Or.inl (by unfold precLim; omega))
                  (natToPrec_of_le_lim (by unfold precLim; omega)) (zero_mem_levels env)
                  (.expr (Or.inl (by unfold precLim; omega))
                    (natToPrec_of_le_lim (by unfold precLim; omega)) (zero_mem_levels env)
                    (.paren hframes))
              · simp only [h0, Bool.false_eq_true, ↓reduceIte]
                cases htk : ctx.tokens[tokId]? with
                | none => trivial
                | some tk =>
                    dsimp only
                    cases hpref : tk.pref with
                    | none => trivial
                    | some pid =>
                        cases htprec : tk.prec with
                        | none => trivial
                        | some tp =>
                            dsimp only
                            by_cases hle : pprec ≤ tp
                            · simp only [hle, ↓reduceIte]
                              cases hpr : ctx.prefixes[pid]? with
                              | none => trivial
                              | some pr =>
                                  dsimp only
                                  obtain ⟨n, hnFind, htpVal, htpEq, htid, ⟨ts, htf, hnargs⟩, hlitsRel⟩ :=
                                    href.tokPref sym tokId tk pid tp pr htkMap htk hpref htprec hpr
                                  have hnMem : n ∈ env.notations := List.mem_of_find?_eq_some hnFind
                                  have hnHead : n.head = bytesToRawString tokBytes :=
                                    eq_of_beq (List.find?_some (p := fun x : Notation => x.head == sym) hnFind)
                                  have hpLeN : p.le n.prec = true := by
                                    rw [← hp, ← htpEq]
                                    exact (natToPrec_le_iff hval htpVal).mpr hle
                                  rw [← hnHead] at htokSplit
                                  rw [htokSplit] at hframes
                                  have hdone0 : NotaPrefixDone env sortIdx scope varIdx ctx.terms ts
                                      [] [] [] [] :=
                                    ⟨.nil, [], rfl, rfl, fun _ hk _ => by simp at hk⟩
                                  exact .nota hnoDol' (.nota hnMem htf htid hnargs htpVal htpEq
                                    hpLeN rfl hlitsRel hdone0 (by simpa using hframes))
                            · simp [hle]
          | none =>
              dsimp only
              have hnotConst : env.isConst sym = false := by
                have := href.isConst sym; rw [htkMap] at this; exact this.symm
              cases hvar : ctx.vars.lookup sym with
              | some vid =>
                  dsimp only
                  rw [href.varsEq] at hvar
                  obtain ⟨v, vs, hvFind, hvSort, hvInfo⟩ := href.varRel sym vid hvar
                  rw [hvInfo]; dsimp only
                  have hvMem : v ∈ scope := List.mem_of_find?_eq_some hvFind
                  have hvNm : v.name = sym :=
                    eq_of_beq (List.find?_some (p := fun u : Var => u.name == sym) hvFind)
                  have hscCont : (scope.map (·.name)).contains sym = true := by
                    rw [List.contains_iff_mem, List.mem_map]; exact ⟨v, hvMem, hvNm⟩
                  have hvarProd : varProd ∈ (env.grammar (scope.map (·.name))).prods := by
                    simp [Env.grammar]
                  have hderVar : Derives (env.grammar (scope.map (·.name))) (lvl .max) [sym]
                      (.node "var" [.leaf "var" sym]) := by
                    have hleaf : DerivesItems (env.grammar (scope.map (·.name))) [.tok "var"] [sym]
                        [.leaf "var" sym] :=
                      .tok "var" sym (by simp [Env.grammar])
                        (by simp only [Env.grammar, beq_self_eq_true, hscCont, hnotConst, Bool.not_false, Bool.and_true]) .nil
                    exact Derives.node varProd (env_grammar_prodOf? href.envWF _ hvarProd) [sym] [.leaf "var" sym] hleaf
                  have helabVar : elabTree env scope (.node "var" [.leaf "var" sym]) =
                      .ok (.var sym, v.sort) := by
                    simp [elabTree, hvFind]
                  have hmatch : ExprMatches env sortIdx scope varIdx ctx.terms
                      ⟨.var vid, vs, precMax⟩ [sym] :=
                    ⟨.node "var" [.leaf "var" sym], .var sym, v.sort, .max, Or.inr rfl,
                     by simp [natToPrec], max_mem_levels env, hderVar, helabVar,
                     by simp [eexprToSExpr, hvar], hvSort⟩
                  rw [htokSplit] at hframes
                  exact .ret hnoDol' hmatch (by simp [natToPrec, prec_le_max]) (by simpa using hframes)
              | none =>
                  dsimp only
                  rw [href.varsEq] at hvar
                  have hnotScope : (scope.map (·.name)).contains sym = false := by
                    cases hc : (scope.map (·.name)).contains sym with
                    | false => rfl
                    | true =>
                        rw [List.contains_iff_mem, List.mem_map] at hc
                        rcases hc with ⟨v, hvMem, hvNm⟩
                        have hsome := href.scopeHasVar v hvMem
                        rw [hvNm, hvar] at hsome; simp at hsome
                  cases htm : ctx.terms.lookup sym with
                  | none => trivial
                  | some tid =>
                      dsimp only
                      obtain ⟨ts, decl, htf, hsig, hlen, _, hret⟩ := href.terms.2.2.2.2.1 sym tid htm
                      rw [hsig]; dsimp only
                      have htsMem : ts ∈ env.terms := List.mem_of_find?_eq_some htf
                      have htsNm : ts.name = sym :=
                        eq_of_beq (List.find?_some (p := fun x : TermSig => x.name == sym) htf)
                      by_cases hzero : decl.arguments.length == 0
                      · simp only [hzero, ↓reduceIte]
                        have hargsNil : ts.args = [] := List.eq_nil_of_length_eq_zero (by
                          have := eq_of_beq hzero; omega)
                        have hder0 : Derives (env.grammar (scope.map (·.name))) (lvl .max) [sym]
                            (.node (termLabel ts.name) []) := by
                          rw [← htsNm]
                          exact env_grammar_derives_term0 href.envWF (scope.map (·.name))
                            htsMem (htsNm.symm ▸ hnotScope) (htsNm.symm ▸ hnotConst) hargsNil
                        have ⟨hd1, hd2, hd3⟩ := label_disjoint_term env ts.name
                        have helab0 : elabTree env scope (.node (termLabel ts.name) []) =
                            .ok (.app ts.name [], ts.ret) := by
                          simp only [elabTree, hd1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
                            elabTrees, Env.elabNode, hd2, hd3, Bool.or_self,
                            find_termLabel_eq href.envWF htsMem, Env.args, hargsNil,
                            List.length_nil, bne_self_eq_false, List.zip_nil_left, List.mapM_nil,
                            pure, Except.pure]
                        have hmatch : ExprMatches env sortIdx scope varIdx ctx.terms
                            ⟨.app tid [], decl.resultSort, precMax⟩ [sym] :=
                          ⟨.node (termLabel ts.name) [], .app ts.name [], ts.ret, .max, Or.inr rfl,
                           by simp [natToPrec], max_mem_levels env, hder0, helab0,
                           by simp [eexprToSExpr, eexprToSExpr.eexprListToSExpr, htsNm, htm], hret⟩
                        rw [htokSplit] at hframes
                        exact .ret hnoDol' hmatch (by simp [natToPrec, prec_le_max])
                          (by simpa using hframes)
                      · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
                        by_cases hle : pprec ≤ appPrecNat
                        · simp only [hle, ↓reduceIte]
                          have hpos : 0 < decl.arguments.length := by
                            have : decl.arguments.length ≠ 0 := beq_eq_false_iff_ne.mp (by
                              cases h' : (decl.arguments.length == 0) <;> simp_all)
                            omega
                          have happVal : ValidSpecPrec appPrecNat := Or.inl (by unfold appPrecNat precLim; omega)
                          have hpLeApp : p.le appPrec = true := by
                            have h1 : natToPrec appPrecNat = appPrec := natToPrec_of_le_lim (by unfold appPrecNat precLim; omega)
                            rw [← hp, ← h1]; exact (natToPrec_le_iff hval happVal).mpr hle
                          change mathTokens env.left env.right (bytesToRawString inner) =
                            sym :: mathTokens env.left env.right (bytesToRawString inner') at htokSplit
                          rw [← htsNm] at htokSplit hnotScope hnotConst htm
                          rw [htokSplit] at hframes
                          exact .prefix_ hnoDol' (Or.inr rfl) (by simp [natToPrec]) (max_mem_levels env)
                            (.expr (Or.inr rfl) (by simp [natToPrec]) (max_mem_levels env)
                              (.app htsMem hnotScope hnotConst htm hlen hpos hpos hpLeApp rfl rfl rfl
                                .nil rfl (fun _ hk => by omega) (by simpa using hframes)))
                        · simp [hle]

private theorem parseStep_sound_nota
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 : Prec} {allInner after : List UInt8}
    {inner : List UInt8} {ret : ExprSort} {tid nargs nprec : Nat}
    {remSL : List SpecNLit} {built : List (Nat × SExpr)} {rest : List Frame} {p : Prec}
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
    (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
      (mathTokens env.left env.right (bytesToRawString allInner))
      (.nota tid nargs nprec remSL built :: rest) p
      (mathTokens env.left env.right (bytesToRawString inner))) :
    StepPost env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
      (parseStep ctx .nota (wsMath (inner ++ 0x24 :: after)) ret
        (.nota tid nargs nprec remSL built :: rest)) := by
      cases hframes with
      | @nota _ _ _ _ _ _ n ts doneML remML doneToks _ doneTrees need hnMem htf htid hnargs
          hnprecVal hnprecEq hneedLe hsplit hremRel hdone hrest =>
          cases hremRel with
          | nil =>
              unfold StepPost parseStep; dsimp only
              cases hsig : ctx.termSig tid with
              | none => trivial
              | some decl =>
                  cases hord : orderNamedArgs nargs built with
                  | none => trivial
                  | some ordered =>
                      dsimp only
                      obtain ⟨ts', decl', htf', hsig', _, _, hret⟩ := href.terms.2.2.2.2.1 n.term tid htid
                      rw [htf] at htf'; cases Option.some.inj htf'
                      rw [hsig] at hsig'; cases Option.some.inj hsig'
                      have hdoneFull : doneML = n.lits := by simpa using hsplit.symm
                      subst hdoneFull
                      rcases hdone with ⟨hderItems, es, helabTrees, hlenEs, hcoerced⟩
                      have ⟨hidxNodup, hidxAll⟩ := lit_var_unique_in_notation href.envWF hnMem htf
                      obtain ⟨hordLen, hordLookup⟩ := orderNamedArgs_getElem hord
                      let idx := n.lits.filterMap fun l => match l with | .var i _ => some i | .const _ => none
                      change es.length = idx.length at hlenEs
                      change idx.Nodup at hidxNodup
                      change ∀ i < ts.args.length, i ∈ idx at hidxAll
                      let placed := es.zip idx
                      let orderedPairs := (List.range ts.args.length).filterMap fun i => placed.find? (·.2 == i)
                      have hfindPlaced : ∀ (i : Nat), i < ts.args.length →
                          ∃ (k : Nat) (hk : k < idx.length), idx[k] = i ∧
                            placed.find? (·.2 == i) = some (es[k]'(by omega), i) := by
                        intro i hi
                        have himem : i ∈ idx := hidxAll i hi
                        obtain ⟨k, hk, hki⟩ := List.getElem_of_mem himem
                        refine ⟨k, hk, hki, ?_⟩
                        cases hfp : placed.find? (·.2 == i) with
                        | none =>
                            have hpm : (es[k]'(by omega), i) ∈ placed := by
                              have hk' : k < placed.length := by simp [placed, hlenEs]; exact hk
                              have hget : placed[k]'hk' = (es[k]'(by omega), i) := by
                                simp [placed, hki]
                              exact hget ▸ List.getElem_mem hk'
                            have hf := List.find?_eq_none.mp hfp _ hpm
                            simp at hf
                        | some pr =>
                            have hpm := List.mem_of_find?_eq_some hfp
                            have hpr2 : pr.2 = i :=
                              eq_of_beq (List.find?_some (p := fun p : (EExpr × String) × Nat => p.2 == i) hfp)
                            obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hpm
                            have hjlen : j < idx.length := by simp [placed, hlenEs] at hj; exact hj
                            have hjp' : placed[j] = (es[j]'(by omega), idx[j]) := by simp [placed]
                            rw [hjp'] at hjp
                            have hji : idx[j] = i := by rw [← hpr2, ← hjp]
                            have hjeq : j = k := (List.Nodup.getElem_inj_iff hidxNodup).mp (hji.trans hki.symm)
                            subst hjeq
                            rw [← hjp, hki]
                      have hordPairsSpec :
                          orderedPairs.length = ts.args.length ∧
                          ∀ (i : Nat) (hi : i < ts.args.length) (hio : i < orderedPairs.length),
                            ∃ (k : Nat) (hk : k < idx.length), idx[k] = i ∧
                              orderedPairs[i] = (es[k]'(by omega), i) := by
                        have hmap : ∀ (ks : List Nat),
                            (∀ i ∈ ks, i < ts.args.length) →
                            (ks.filterMap fun i => placed.find? (·.2 == i)).length = ks.length ∧
                            ∀ (m : Nat) (hm : m < ks.length) (hmo : m < (ks.filterMap fun i => placed.find? (·.2 == i)).length),
                              ∃ (k : Nat) (hk : k < idx.length), idx[k] = ks[m] ∧
                                (ks.filterMap fun i => placed.find? (·.2 == i))[m] = (es[k]'(by omega), ks[m]) := by
                          intro ks
                          induction ks with
                          | nil => intro _; exact ⟨rfl, fun _ hm _ => by simp at hm⟩
                          | cons a tl ih =>
                              intro hall
                              obtain ⟨ka, hka, hkai, hfa⟩ := hfindPlaced a (hall a List.mem_cons_self)
                              obtain ⟨hl, hg⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                              refine ⟨by simp [hfa, hl], fun m hm hmo => ?_⟩
                              cases m with
                              | zero => exact ⟨ka, hka, hkai, by simp [hfa]⟩
                              | succ m' =>
                                  have hmo' : m' < (tl.filterMap fun i => placed.find? (·.2 == i)).length := by
                                    simp [hfa] at hmo; omega
                                  obtain ⟨km, hkm, hkmi, hfm⟩ := hg m' (by simp at hm; omega) hmo'
                                  exact ⟨km, hkm, hkmi, by simpa [hfa] using hfm⟩
                        obtain ⟨hl, hg⟩ := hmap (List.range ts.args.length) (fun i hi => List.mem_range.mp hi)
                        rw [List.length_range] at hl
                        refine ⟨hl, fun i hi hio => ?_⟩
                        obtain ⟨k, hk, hki, hfi⟩ := hg i (by rw [List.length_range]; exact hi) hio
                        simp only [List.getElem_range] at hki hfi
                        exact ⟨k, hk, hki, hfi⟩
                      obtain ⟨ees, hees, hses⟩ := env_args_of_coerced
                        (env := env) (sortIdx := sortIdx) (scope := scope)
                        (varIdx := varIdx) (termIdx := ctx.terms) (t := ts)
                        (xs := orderedPairs) (ses := ordered) hordPairsSpec.1
                        (by omega) (fun i hi his => by
                          have hi' : i < ts.args.length := by omega
                          obtain ⟨k, hk, hki, hgetP⟩ := hordPairsSpec.2 i hi' hi
                          rw [hgetP]
                          obtain ⟨ce, hlu, hcm⟩ := hcoerced k hk (by omega)
                          have hlu2 := hordLookup i (by omega) his
                          rw [hki] at hlu
                          rw [hlu] at hlu2
                          cases Option.some.inj hlu2
                          rw [hki] at hcm
                          exact hcm)
                      have hnotaProdMem : notationProd n ∈ (env.grammar (scope.map (·.name))).prods := by
                        simp only [Env.grammar, List.mem_append, List.mem_map]
                        left; left; right; exact ⟨n, hnMem, rfl⟩
                      have hderNota : Derives (env.grammar (scope.map (·.name))) (lvl n.prec)
                          (n.head :: doneToks) (.node (notaLabel n.head) doneTrees) :=
                        Derives.node (notationProd n) (env_grammar_prodOf? href.envWF _ hnotaProdMem)
                          (n.head :: doneToks) doneTrees (.lit n.head hderItems)
                      have ⟨hd1, hd2, hd3, hd4⟩ := label_disjoint_nota env n.head
                      have helabNota : elabTree env scope (.node (notaLabel n.head) doneTrees) =
                          .ok (.app ts.name ees, ts.ret) := by
                        simp only [elabTree, hd1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
                          helabTrees, Env.elabNode, hd2, hd3, Bool.or_self, hd4,
                          find_notaLabel_eq href.envWF hnMem, htf, pure, Except.pure]
                        exact congrArg (Except.map (fun args => (EExpr.app ts.name args, ts.ret))) hees
                      have htsNm : ts.name = n.term :=
                        eq_of_beq (List.find?_some (p := fun x : TermSig => x.name == n.term) htf)
                      have hmatch : ExprMatches env sortIdx scope varIdx ctx.terms
                          ⟨.app tid ordered, decl.resultSort, nprec⟩ (n.head :: doneToks) :=
                        ⟨.node (notaLabel n.head) doneTrees, .app ts.name ees, ts.ret, n.prec,
                         hnprecVal, hnprecEq, notation_prec_mem_levels hnMem, hderNota, helabNota,
                         by simp [eexprToSExpr, htsNm, htid, hses], hret⟩
                      exact .ret hnoDol hmatch (hnprecEq.symm ▸ hneedLe) (by simpa using hrest)
          | @const wantTok c srest mrest htokMap hremRel' =>
              unfold StepPost parseStep; dsimp only
              cases hmt : mathTok ctx.delims (wsMath (inner ++ 0x24 :: after)) with
              | none => trivial
              | some tokPr =>
                  rcases tokPr with ⟨tokBytes, restBs⟩
                  obtain ⟨_, _, inner', _, hnoDol', rfl, htokSplit⟩ :=
                    mathTok_spec href.delims inner after hnoDol hmt
                  dsimp only
                  cases hlu : ctx.tokMap.lookup (bytesToRawString tokBytes) with
                  | none => trivial
                  | some got =>
                      dsimp only
                      by_cases hgw : got == wantTok
                      · simp only [hgw, ↓reduceIte]
                        have hgeq : got = wantTok := eq_of_beq hgw
                        subst hgeq
                        have hsym : bytesToRawString tokBytes = c := (htokMap _).mp hlu
                        rw [hsym] at htokSplit
                        rcases hdone with ⟨hderItems, es, helabTrees, hlenEs, hcoerced⟩
                        have hdone' : NotaPrefixDone env sortIdx scope varIdx ctx.terms ts
                            (doneML ++ [.const c]) (doneToks ++ [c]) doneTrees built := by
                          refine ⟨?_, es, helabTrees, ?_, ?_⟩
                          · rw [List.map_append]
                            simpa [litSym] using derivesItems_append hderItems (DerivesItems.lit c .nil)
                          · simpa [List.filterMap_append] using hlenEs
                          · simpa [List.filterMap_append] using hcoerced
                        rw [htokSplit] at hrest
                        exact .nota hnoDol' (.nota hnMem htf htid hnargs hnprecVal hnprecEq hneedLe
                          (by rw [hsplit, List.append_assoc]; rfl) hremRel' hdone'
                          (by simpa [List.append_assoc] using hrest))
                      · simp [hgw]
          | @var v q mq srest mrest hqVal hqEq hremRel' =>
              unfold StepPost parseStep; dsimp only
              have hmqMem : mq ∈ env.levels :=
                notation_lit_mem_levels hnMem (i := v) (by rw [hsplit]; simp)
              exact .prefix_ hnoDol hqVal hqEq hmqMem
                (.expr hqVal hqEq hmqMem
                  (.nota hnMem htf htid hnargs hnprecVal hnprecEq hneedLe hsplit
                    (.var hqVal hqEq hremRel') hdone hrest))

private theorem parseStep_sound_ret
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 : Prec} {allInner after : List UInt8}
    {inner : List UInt8} {ret : ExprSort} {frames : List Frame} {need : Prec} {span : List String}
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
    (hmatch : ExprMatches env sortIdx scope varIdx ctx.terms ret span)
    (hneed : need.le (natToPrec ret.prec) = true)
    (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
      (mathTokens env.left env.right (bytesToRawString allInner)) frames need
      (span ++ mathTokens env.left env.right (bytesToRawString inner))) :
    StepPost env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
      (parseStep ctx .ret (wsMath (inner ++ 0x24 :: after)) ret frames) := by
      unfold StepPost
      cases frames with
      | nil => unfold parseStep; dsimp only
      | cons f restFrames =>
          cases f with
          | done =>
              cases restFrames with
              | cons _ _ => unfold parseStep; dsimp only
              | nil =>
                  unfold parseStep; dsimp only
                  generalize hall : mathTokens env.left env.right (bytesToRawString allInner) = allToks at hframes
                  cases hframes with
                  | done _ =>
                      exact ⟨inner, span, hnoDol, rfl, rfl, hmatch, hneed⟩
          | expr prec =>
              unfold parseStep; dsimp only
              cases hframes with
              | expr hval hp hlev hrest =>
                  exact .lhs hnoDol (.lhs hval hp hlev (prec_le_refl _) hneed hmatch hrest)
          | paren =>
              unfold parseStep; dsimp only
              cases hframes with
              | paren hrest =>
                  cases hmt : mathTok ctx.delims (wsMath (inner ++ 0x24 :: after)) with
                  | none => trivial
                  | some tokPr =>
                      rcases tokPr with ⟨tokBytes, restBs⟩
                      obtain ⟨_, _, inner', _, hnoDol', rfl, htokSplit⟩ :=
                        mathTok_spec href.delims inner after hnoDol hmt
                      dsimp only
                      cases hlu : ctx.tokMap.lookup (bytesToRawString tokBytes) with
                      | none => trivial
                      | some got =>
                          dsimp only
                          by_cases h1 : got == 1
                          · simp only [h1, ↓reduceIte]
                            have hg1 : got = 1 := eq_of_beq h1
                            subst hg1
                            have hsym : bytesToRawString tokBytes = ")" := (href.rparen _).mp hlu
                            rw [hsym] at htokSplit
                            rcases hmatch with ⟨t, ee, sName, lv, _, hlvEq, hlvMem, hder, helab, hee, hs⟩
                            obtain ⟨t0, hder0, helab0⟩ :=
                              lift_derives_elab href.envWF (zero_mem_levels env) hlvMem (hlvEq ▸ hneed) hder helab
                            have hparenMem : parenProd ∈ (env.grammar (scope.map (·.name))).prods := by
                              simp [Env.grammar]
                            have hderP : Derives (env.grammar (scope.map (·.name))) (lvl .max)
                                ("(" :: (span ++ [")"])) (.node "paren" [t0]) := by
                              have hdi : DerivesItems (env.grammar (scope.map (·.name)))
                                  [.lit "(", .nt (lvl (.num 0)), .lit ")"] ("(" :: (span ++ [")"])) [t0] := by
                                apply DerivesItems.lit "("
                                simpa using DerivesItems.nt (lvl (.num 0)) hder0 (.lit ")" .nil)
                              exact Derives.node parenProd (env_grammar_prodOf? href.envWF _ hparenMem) _ _ hdi
                            have helabP : elabTree env scope (.node "paren" [t0]) = .ok (ee, sName) := by
                              simp [elabTree, elabTrees, Env.elabNode, helab0, bind, Except.bind, pure, Except.pure]
                            have hmatchP : ExprMatches env sortIdx scope varIdx ctx.terms
                                ⟨ret.e, ret.sort, precMax⟩ ("(" :: (span ++ [")"])) :=
                              ⟨.node "paren" [t0], ee, sName, .max, Or.inr rfl, by simp [natToPrec],
                               max_mem_levels env, hderP, helabP, hee, hs⟩
                            rw [htokSplit] at hrest
                            exact .ret hnoDol' hmatchP (by simp [natToPrec, prec_le_max])
                              (by simpa [List.append_assoc] using hrest)
                          · simp [h1]
          | nota tid nargs nprec remSL built =>
              cases remSL with
              | nil => unfold parseStep; dsimp only
              | cons headL remLits =>
                  cases headL with
                  | const _ => unfold parseStep; dsimp only
                  | var v q =>
                      unfold parseStep; dsimp only
                      cases hframes with
                      | @nota _ _ _ _ _ _ n ts doneML remML doneToks _ doneTrees needN hnMem htf
                          htid hnargs hnprecVal hnprecEq hneedLe hsplit hremRel hdone hrest =>
                          cases hremRel with
                          | @var _ _ mq _ mrest hqVal hqEq hremRel' =>
                              cases hsig : ctx.termSig tid with
                              | none => trivial
                              | some decl =>
                                  dsimp only
                                  cases hb : decl.arguments[v]? with
                                  | none => trivial
                                  | some b =>
                                      dsimp only
                                      cases hc : coerceArg ctx ret (binderIsBound b) (binderSort b) with
                                      | none => trivial
                                      | some ce =>
                                          dsimp only
                                          rcases hmatch with ⟨t, ee, sName, lv, _, hlvEq, hlvMem, hder, helab, hee, hs⟩
                                          have hmqMem : mq ∈ env.levels :=
                                            notation_lit_mem_levels hnMem (i := v) (by rw [hsplit]; simp)
                                          obtain ⟨tQ, hderQ, helabQ⟩ :=
                                            lift_derives_elab href.envWF hmqMem hlvMem (hlvEq ▸ hneed) hder helab
                                          have hcm := coerceArg_refines href htid htf hsig hb hee hs hc
                                          rcases hdone with ⟨hderItems, es, helabTrees, hlenEs, hcoerced⟩
                                          have ⟨hidxNodup, _⟩ := lit_var_unique_in_notation href.envWF hnMem htf
                                          have hvNotDone : v ∉ (doneML.filterMap fun l => match l with
                                              | .var i _ => some i | .const _ => none) := by
                                            rw [hsplit, List.filterMap_append, List.filterMap_cons] at hidxNodup
                                            intro hmem
                                            have hnd := (List.nodup_append.mp hidxNodup).2.2 v hmem v List.mem_cons_self
                                            exact hnd rfl
                                          have hdone' : NotaPrefixDone env sortIdx scope varIdx ctx.terms ts
                                              (doneML ++ [.var v mq]) (doneToks ++ span) (doneTrees ++ [tQ])
                                              ((v, ce) :: built) := by
                                            refine ⟨?_, es ++ [(ee, sName)], ?_, ?_, ?_⟩
                                            · rw [List.map_append]
                                              exact derivesItems_append hderItems
                                                (by simpa [litSym] using DerivesItems.nt (lvl mq) hderQ .nil)
                                            · exact elabTrees_append helabTrees (by simp [elabTrees, helabQ, bind, Except.bind, pure, Except.pure])
                                            · simp [List.filterMap_append, hlenEs]
                                            · intro k hk hke
                                              let fLit : Lit → Option Nat := fun l => match l with
                                                | .var i _ => some i | .const _ => none
                                              change es.length = (doneML.filterMap fLit).length at hlenEs
                                              change k < ((doneML ++ [Lit.var v mq]).filterMap fLit).length at hk
                                              have hk' : k < (doneML.filterMap fLit).length + 1 := by
                                                simpa [List.filterMap_append, fLit] using hk
                                              by_cases hlt : k < (doneML.filterMap fLit).length
                                              · have hidxK : ((doneML ++ [Lit.var v mq]).filterMap fLit)[k]'hk =
                                                    (doneML.filterMap fLit)[k]'hlt := by
                                                  simp only [List.filterMap_append, List.getElem_append_left hlt]
                                                have hne : (doneML.filterMap fLit)[k]'hlt ≠ v := by
                                                  intro heq
                                                  exact hvNotDone (heq ▸ List.getElem_mem hlt)
                                                obtain ⟨ce0, hlu0, hcm0⟩ := hcoerced k hlt (by omega)
                                                refine ⟨ce0, ?_, ?_⟩
                                                · change List.lookup (((doneML ++ [Lit.var v mq]).filterMap fLit)[k]'hk)
                                                    ((v, ce) :: built) = some ce0
                                                  rw [hidxK, List.lookup_cons, beq_false_of_ne hne]; exact hlu0
                                                · change CoercedArgMatches env sortIdx scope varIdx ctx.terms ts
                                                    (((doneML ++ [Lit.var v mq]).filterMap fLit)[k]'hk)
                                                    ((es ++ [(ee, sName)])[k]'hke) ce0
                                                  rw [hidxK, List.getElem_append_left (by omega)]
                                                  exact hcm0
                                              · have hkeq : k = (doneML.filterMap fLit).length := by omega
                                                have hidxK : ((doneML ++ [Lit.var v mq]).filterMap fLit)[k]'hk = v := by
                                                  subst hkeq
                                                  simp [List.filterMap_append, fLit]
                                                refine ⟨ce, ?_, ?_⟩
                                                · change List.lookup (((doneML ++ [Lit.var v mq]).filterMap fLit)[k]'hk)
                                                    ((v, ce) :: built) = some ce
                                                  rw [hidxK]; simp
                                                · change CoercedArgMatches env sortIdx scope varIdx ctx.terms ts
                                                    (((doneML ++ [Lit.var v mq]).filterMap fLit)[k]'hk)
                                                    ((es ++ [(ee, sName)])[k]'hke) ce
                                                  rw [hidxK]
                                                  have hge : es.length ≤ k := by rw [hkeq, hlenEs]
                                                  rw [List.getElem_append_right hge]
                                                  have hsub : k - es.length = 0 := by omega
                                                  simp only [hsub, List.getElem_cons_zero]
                                                  exact hcm
                                          exact .nota hnoDol (.nota hnMem htf htid hnargs hnprecVal hnprecEq hneedLe
                                            (by rw [hsplit, List.append_assoc]; rfl) hremRel' hdone'
                                            (by simpa [List.append_assoc] using hrest))
          | app tid nargs idx revArgs =>
              unfold parseStep; dsimp only
              cases hframes with
              | @app _ _ _ _ _ ts doneToks _ doneTrees doneEs needA htsMem hnotScope hnotConst
                  htid hnargs hpos hidxLt hneedLe hlenRev hlenTrees hlenEs hderA helabA hcoercedA hrest =>
                  cases hsig : ctx.termSig tid with
                  | none => trivial
                  | some decl =>
                      dsimp only
                      cases hb : decl.arguments[idx]? with
                      | none => trivial
                      | some b =>
                          dsimp only
                          cases hc : coerceArg ctx ret (binderIsBound b) (binderSort b) with
                          | none => trivial
                          | some ce =>
                              dsimp only
                              rcases hmatch with ⟨t, ee, sName, lv, _, hlvEq, hlvMem, hder, helab, hee, hs⟩
                              have htf : env.term? ts.name = some ts := term_find_eq_of_mem href.envWF htsMem
                              have hcm := coerceArg_refines href htid htf hsig hb hee hs hc
                              have hlvMax : lv = .max := by
                                rw [hlvEq] at hneed
                                cases lv with
                                | max => rfl
                                | num _ => simp [Prec.le] at hneed
                              subst hlvMax
                              have hder' : DerivesItems (env.grammar (scope.map (·.name)))
                                  (List.replicate (idx + 1) (.nt (lvl .max))) (doneToks ++ span)
                                  (doneTrees ++ [t]) := by
                                rw [List.replicate_succ']
                                exact derivesItems_append hderA (by simpa using DerivesItems.nt (lvl .max) hder .nil)
                              have helab' : elabTrees env scope (doneTrees ++ [t]) =
                                  .ok (doneEs ++ [(ee, sName)]) :=
                                elabTrees_append helabA (by simp [elabTrees, helab, bind, Except.bind, pure, Except.pure])
                              have hcoerced' : ∀ k (hk : k < idx + 1),
                                  CoercedArgMatches env sortIdx scope varIdx ctx.terms ts k
                                    ((doneEs ++ [(ee, sName)])[k]'(by simp [hlenEs]; omega))
                                    ((ce :: revArgs).reverse[k]'(by simp [hlenRev]; omega)) := by
                                intro k hk
                                by_cases hlt : k < idx
                                · have h1 := hcoercedA k hlt
                                  simp only [List.reverse_cons]
                                  rw [List.getElem_append_left (by omega),
                                      List.getElem_append_left (by simp [hlenRev]; omega)]
                                  exact h1
                                · have hkeq : k = idx := by omega
                                  subst k
                                  simp only [List.reverse_cons]
                                  rw [List.getElem_append_right (by omega),
                                      List.getElem_append_right (by simp [hlenRev])]
                                  have hsub1 : idx - doneEs.length = 0 := by omega
                                  have hsub2 : idx - revArgs.reverse.length = 0 := by simp [hlenRev]
                                  simpa [hsub1, hsub2] using hcm
                              by_cases hmore : idx + 1 < nargs
                              · simp only [hmore, ↓reduceIte]
                                exact .prefix_ hnoDol (Or.inr rfl) (by simp [natToPrec]) (max_mem_levels env)
                                  (.expr (Or.inr rfl) (by simp [natToPrec]) (max_mem_levels env)
                                    (.app htsMem hnotScope hnotConst htid hnargs hpos hmore hneedLe
                                      (by simp [hlenRev]) (by simp [hlenTrees]) (by simp [hlenEs])
                                      hder' helab' hcoerced' (by simpa [List.append_assoc] using hrest)))
                              · simp only [hmore, ↓reduceIte]
                                have hfull : idx + 1 = ts.args.length := by omega
                                obtain ⟨ts', decl', htf', hsig', _, _, hret⟩ :=
                                  href.terms.2.2.2.2.1 ts.name tid htid
                                rw [htf] at htf'; cases Option.some.inj htf'
                                rw [hsig] at hsig'; cases Option.some.inj hsig'
                                let allEs := doneEs ++ [(ee, sName)]
                                let allArgs := (ce :: revArgs).reverse
                                have hallEsLen : allEs.length = ts.args.length := by simp [allEs, hlenEs, hfull]
                                have hallArgsLen : allArgs.length = ts.args.length := by simp [allArgs, hlenRev, hfull]
                                obtain ⟨ees, hees, hses⟩ := env_args_of_coerced
                                  (env := env) (sortIdx := sortIdx) (scope := scope)
                                  (varIdx := varIdx) (termIdx := ctx.terms) (t := ts)
                                  (xs := allEs.zip (List.range allEs.length)) (ses := allArgs)
                                  (by simp [hallEsLen]) (by simp [hallArgsLen, hallEsLen])
                                  (fun k hk hks => by
                                    simp only [List.length_zip, List.length_range, Nat.min_self] at hk
                                    have hzk : (allEs.zip (List.range allEs.length))[k] = (allEs[k], k) := by
                                      simp
                                    rw [hzk]
                                    exact hcoerced' k (by omega))
                                have hnotEmpty : ts.args.isEmpty = false := by
                                  cases h' : ts.args with
                                  | nil => simp [h'] at hfull
                                  | cons _ _ => rfl
                                have hderApp : Derives (env.grammar (scope.map (·.name))) (lvl appPrec)
                                    (ts.name :: (doneToks ++ span)) (.node (termLabel ts.name) (doneTrees ++ [t])) :=
                                  env_grammar_derives_termApp href.envWF (scope.map (·.name))
                                    htsMem hnotScope hnotConst hnotEmpty (hfull ▸ hder')
                                have ⟨hd1, hd2, hd3⟩ := label_disjoint_term env ts.name
                                have helabApp : elabTree env scope (.node (termLabel ts.name) (doneTrees ++ [t])) =
                                    .ok (.app ts.name ees, ts.ret) := by
                                  simp only [elabTree, hd1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
                                    helab', Env.elabNode, hd2, hd3, Bool.or_self,
                                    find_termLabel_eq href.envWF htsMem, pure, Except.pure]
                                  exact congrArg (Except.map (fun args => (EExpr.app ts.name args, ts.ret))) hees
                                have happVal : ValidSpecPrec appPrecNat := Or.inl (by unfold appPrecNat precLim; omega)
                                have happEq : natToPrec appPrecNat = appPrec :=
                                  natToPrec_of_le_lim (by unfold appPrecNat precLim; omega)
                                have hmatchApp : ExprMatches env sortIdx scope varIdx ctx.terms
                                    ⟨.app tid allArgs, decl.resultSort, appPrecNat⟩
                                    (ts.name :: (doneToks ++ span)) :=
                                  ⟨.node (termLabel ts.name) (doneTrees ++ [t]), .app ts.name ees, ts.ret,
                                   appPrec, happVal, happEq, appPrec_mem_levels env, hderApp, helabApp,
                                   by simp [eexprToSExpr, htid, hses], hret⟩
                                exact .ret hnoDol hmatchApp (happEq.symm ▸ hneedLe)
                                  (by simpa [List.append_assoc] using hrest)
          | lhsRhs prec p2 iid lhs =>
              unfold parseStep; dsimp only
              cases hframes with
              | lhsRhs hval hp hlev hneedLeP hopMem hinfGet hinfRa hinfTid hopLim hpLeOp hp2Eq
                  hlhsNeed hlhs hrest =>
                  exact .inner hnoDol hmatch hneed
                    (.lhsInner hval hp hlev hneedLeP hopMem hinfGet hinfRa hinfTid hopLim hpLeOp
                      hp2Eq hlhsNeed hlhs hrest)
          | lhsInner prec p2 iid lhs oldrhs =>
              unfold parseStep; dsimp only
              cases hframes with
              | lhsInner hval hp hlev hneedLeP hopMem hinfGet hinfRa hinfTid hopLim hpLeOp hp2Eq
                  hlhsNeed hlhs hrest =>
                  exact .inner hnoDol hmatch hneed
                    (.lhsInner hval hp hlev hneedLeP hopMem hinfGet hinfRa hinfTid hopLim hpLeOp
                      hp2Eq hlhsNeed hlhs hrest)
          | lhs _ _ => unfold parseStep; dsimp only

private theorem parseStep_sound_lhs
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 : Prec} {allInner after : List UInt8}
    {inner : List UInt8} {ret lhsEs : ExprSort} {prec : Nat} {rest : List Frame} {p : Prec}
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
    (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
      (mathTokens env.left env.right (bytesToRawString allInner)) (.lhs prec lhsEs :: rest) p
      (mathTokens env.left env.right (bytesToRawString inner))) :
    StepPost env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
      (parseStep ctx .lhs (wsMath (inner ++ 0x24 :: after)) ret (.lhs prec lhsEs :: rest)) := by
      cases hframes with
      | @lhs _ _ need _ _ span _ hval hp hlev hneedLeP hneedLeLhs hlhs hrest =>
          unfold StepPost parseStep; dsimp only
          by_cases hend : mathAtEnd (wsMath (inner ++ 0x24 :: after)) = true
          · simp only [hend, ↓reduceIte]
            exact .ret hnoDol hlhs hneedLeLhs hrest
          · simp only [hend]
            cases hmt : mathTok ctx.delims (wsMath (inner ++ 0x24 :: after)) with
            | none => trivial
            | some tokPr =>
                rcases tokPr with ⟨tokBytes, restBs⟩
                obtain ⟨_, _, inner', _, hnoDol', rfl, htokSplit⟩ :=
                  mathTok_spec href.delims inner after hnoDol hmt
                dsimp only
                cases hlu : ctx.tokMap.lookup (bytesToRawString tokBytes) with
                | none => exact .ret hnoDol hlhs hneedLeLhs hrest
                | some tokId =>
                    dsimp only
                    cases htk : ctx.tokens[tokId]? with
                    | none => trivial
                    | some tk =>
                        dsimp only
                        cases hinfOpt : tk.inf with
                        | none => exact .ret hnoDol hlhs hneedLeLhs hrest
                        | some iid =>
                            cases htprec : tk.prec with
                            | none => exact .ret hnoDol hlhs hneedLeLhs hrest
                            | some tp =>
                                dsimp only
                                by_cases hle : prec ≤ tp
                                · simp only [hle, ↓reduceIte]
                                  cases hinf : ctx.infixes[iid]? with
                                  | none => trivial
                                  | some inf =>
                                      dsimp only
                                      obtain ⟨inf', op, hinf', hopFind, htpLim, htpEq, hinfRa, hinfTid⟩ :=
                                        href.tokInf (bytesToRawString tokBytes) tokId tk iid tp
                                          hlu htk hinfOpt htprec
                                      rw [hinf] at hinf'; cases Option.some.inj hinf'
                                      have hopMem : op ∈ env.infixes := List.mem_of_find?_eq_some hopFind
                                      have hopTok : op.tok = bytesToRawString tokBytes :=
                                        eq_of_beq (List.find?_some (p := fun x : Infix => x.tok == bytesToRawString tokBytes) hopFind)
                                      let needNat := if inf.rassoc = true then tp + 1 else tp
                                      let p2Nat := if inf.rassoc = true then tp else tp + 1
                                      by_cases hlvOk : (if inf.rassoc = true then tp + 1 else tp) ≤ lhsEs.prec
                                      · simp only [hlvOk, ↓reduceIte]
                                        have htpVal : ValidSpecPrec tp := Or.inl (by omega)
                                        have hneedVal : ValidSpecPrec needNat := by
                                          dsimp only [needNat]; split <;> exact Or.inl (by omega)
                                        have hp2Val : ValidSpecPrec p2Nat := by
                                          dsimp only [p2Nat]; split <;> exact Or.inl (by omega)
                                        have hpLeOp : p.le (.num op.prec) = true := by
                                          rw [← hp, ← htpEq, ← natToPrec_of_le_lim (by omega : tp ≤ precLim + 1)]
                                          exact (natToPrec_le_iff hval htpVal).mpr hle
                                        rcases hlhs with ⟨tL, eeL, sL, lvL, hlvLVal, hlvLEq, hlvLMem, hderL, helabL, heeL, hsL⟩
                                        have hlhsBack : ExprMatches env sortIdx scope varIdx ctx.terms lhsEs span :=
                                          ⟨tL, eeL, sL, lvL, hlvLVal, hlvLEq, hlvLMem, hderL, helabL, heeL, hsL⟩
                                        have hlhsNeed : (if op.right then Prec.num (op.prec + 1) else Prec.num op.prec).le
                                            (natToPrec lhsEs.prec) = true := by
                                          have h1 := (natToPrec_le_iff hneedVal hlvLVal).mpr hlvOk
                                          have h2 : natToPrec needNat = if op.right then Prec.num (op.prec + 1) else Prec.num op.prec := by
                                            dsimp only [needNat]; rw [hinfRa, htpEq]
                                            cases op.right <;> exact natToPrec_of_le_lim (by simp; omega)
                                          rwa [← h2]
                                        have hp2Mem : natToPrec p2Nat ∈ env.levels := by
                                          dsimp only [p2Nat]; rw [hinfRa, htpEq]
                                          have ⟨hm1, hm2⟩ := infix_prec_mem_levels hopMem
                                          cases op.right
                                          · simp only [Bool.false_eq_true, ↓reduceIte]
                                            rw [natToPrec_of_le_lim (by omega)]; exact hm2
                                          · simp only [↓reduceIte]
                                            rw [natToPrec_of_le_lim (by omega)]; exact hm1
                                        rw [← hopTok] at htokSplit
                                        rw [htokSplit] at hrest
                                        exact .prefix_ hnoDol' hp2Val rfl hp2Mem
                                          (.lhsRhs hval hp hlev hneedLeP hopMem hinf hinfRa hinfTid
                                            (htpEq ▸ htpLim) hpLeOp (by rw [hinfRa, htpEq])
                                            hlhsNeed hlhsBack hrest)
                                      · simp [hlvOk]
                                · simp only [hle, ↓reduceIte]
                                  exact .ret hnoDol hlhs hneedLeLhs hrest

private theorem parseStep_sound_inner_build
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 p need : Prec} {allInner after inner : List UInt8}
    {lhsEs rhsEs : ExprSort} {prec p2 iid : Nat} {rest : List Frame}
    {spanL spanR : List String} {op : Infix} {inf : SpecInfix}
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
    (hrhs : ExprMatches env sortIdx scope varIdx ctx.terms rhsEs spanR)
    (hrhsNeed : (natToPrec p2).le (natToPrec rhsEs.prec) = true)
    (hval : ValidSpecPrec prec) (hp : natToPrec prec = p) (hlev : p ∈ env.levels)
    (hneedLeP : need.le p = true) (hopMem : op ∈ env.infixes)
    (hinfGet : ctx.infixes[iid]? = some inf) (hinfRa : inf.rassoc = op.right)
    (hinfTid : ctx.terms.lookup op.term = some inf.tid) (hopLim : op.prec ≤ precLim)
    (hpLeOp : p.le (.num op.prec) = true)
    (hp2Eq : p2 = if op.right then op.prec else op.prec + 1)
    (hlhsNeed : (if op.right then Prec.num (op.prec + 1) else Prec.num op.prec).le (natToPrec lhsEs.prec) = true)
    (hlhs : ExprMatches env sortIdx scope varIdx ctx.terms lhsEs spanL)
    (hrest : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
      (mathTokens env.left env.right (bytesToRawString allInner)) rest need
      (spanL ++ op.tok :: (spanR ++ mathTokens env.left env.right (bytesToRawString inner)))) :
    StepPost env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
      (match ctx.infixes[iid]? with
       | none => ParseStepRes.err
       | some inf' =>
           match ctx.termSig inf'.tid with
           | none => .err
           | some decl =>
               match decl.arguments with
               | [b0, b1] =>
                   match coerceArg ctx lhsEs (binderIsBound b0) (binderSort b0),
                         coerceArg ctx rhsEs (binderIsBound b1) (binderSort b1) with
                   | some e1, some e2 =>
                       let opPrec := if inf'.rassoc then p2 else p2 - 1
                       let built : ExprSort := ⟨.app inf'.tid [e1, e2], decl.resultSort, opPrec⟩
                       .go .lhs (wsMath (inner ++ 0x24 :: after)) built (.lhs prec built :: rest)
                   | _, _ => .err
               | _ => .err) := by
  unfold StepPost
  rw [hinfGet]; dsimp only
  cases hsig : ctx.termSig inf.tid with
  | none => trivial
  | some decl =>
      dsimp only
      cases hargs : decl.arguments with
      | nil => trivial
      | cons b0 t0 =>
          cases t0 with
          | nil => trivial
          | cons b1 t1 =>
              cases t1 with
              | cons _ _ => trivial
              | nil =>
                  dsimp only
                  cases hc1 : coerceArg ctx lhsEs (binderIsBound b0) (binderSort b0) with
                  | none => trivial
                  | some e1 =>
                      cases hc2 : coerceArg ctx rhsEs (binderIsBound b1) (binderSort b1) with
                      | none => trivial
                      | some e2 =>
                          dsimp only
                          obtain ⟨ts, decl', htf, hsig', hlen, _, hret⟩ :=
                            href.terms.2.2.2.2.1 op.term inf.tid hinfTid
                          rw [hsig] at hsig'; cases Option.some.inj hsig'
                          have htsLen : ts.args.length = 2 := by rw [← hlen, hargs]; rfl
                          rcases hlhs with ⟨tL, eeL, sL, lvL, _, hlvLEq, hlvLMem, hderL, helabL, heeL, hsL⟩
                          rcases hrhs with ⟨tR, eeR, sR, lvR, _, hlvREq, hlvRMem, hderR, helabR, heeR, hsR⟩
                          have hcm1 := coerceArg_refines href hinfTid htf hsig
                            (by rw [hargs]; rfl : decl.arguments[0]? = some b0) heeL hsL hc1
                          have hcm2 := coerceArg_refines href hinfTid htf hsig
                            (by rw [hargs]; rfl : decl.arguments[1]? = some b1) heeR hsR hc2
                          have ⟨hmOp, hmOp1⟩ := infix_prec_mem_levels hopMem
                          have hlSlotMem : (if op.right then Prec.num (op.prec + 1) else Prec.num op.prec) ∈ env.levels := by
                            cases op.right <;> assumption
                          have hrSlotMem : (if op.right then Prec.num op.prec else Prec.num (op.prec + 1)) ∈ env.levels := by
                            cases op.right <;> assumption
                          have hrSlotEq : natToPrec p2 = (if op.right then Prec.num op.prec else Prec.num (op.prec + 1)) := by
                            rw [hp2Eq]
                            cases op.right <;> exact natToPrec_of_le_lim (by simp; omega)
                          obtain ⟨tL', hderL', helabL'⟩ :=
                            lift_derives_elab href.envWF hlSlotMem hlvLMem (hlvLEq ▸ hlhsNeed) hderL helabL
                          obtain ⟨tR', hderR', helabR'⟩ :=
                            lift_derives_elab href.envWF hrSlotMem hlvRMem (hrSlotEq ▸ hlvREq ▸ hrhsNeed) hderR helabR
                          have hderInf :=
                            env_grammar_derives_infix href.envWF (scope.map (·.name)) hopMem hderL' hderR'
                          obtain ⟨ees, hees, hses⟩ := env_args_of_coerced
                            (env := env) (sortIdx := sortIdx) (scope := scope)
                            (varIdx := varIdx) (termIdx := ctx.terms) (t := ts)
                            (xs := [(eeL, sL), (eeR, sR)].zip [0, 1]) (ses := [e1, e2])
                            (by simp [htsLen]) rfl (fun k hk _ => by
                              match k with
                              | 0 => exact hcm1
                              | 1 => exact hcm2)
                          have ⟨hd1, hd2, hd3, hd4, hd5⟩ := label_disjoint_infix env op.tok
                          have helabInf : elabTree env scope (.node (infixLabel op.tok) [tL', tR']) =
                              .ok (.app ts.name ees, ts.ret) := by
                            simp only [elabTree, hd1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
                              elabTrees, helabL', helabR', pure, Except.pure, Env.elabNode,
                              hd2, hd3, Bool.or_self, hd4, hd5,
                              find_infixLabel_eq href.envWF hopMem, htf]
                            exact congrArg (Except.map (fun args => (EExpr.app ts.name args, ts.ret))) hees
                          have hopPrecEq : (if inf.rassoc then p2 else p2 - 1) = op.prec := by
                            rw [hinfRa, hp2Eq]; cases op.right <;> simp
                          have htsNm : ts.name = op.term :=
                            eq_of_beq (List.find?_some (p := fun x : TermSig => x.name == op.term) htf)
                          have hmatchB : ExprMatches env sortIdx scope varIdx ctx.terms
                              ⟨.app inf.tid [e1, e2], decl.resultSort, if inf.rassoc then p2 else p2 - 1⟩
                              (spanL ++ op.tok :: spanR) :=
                            ⟨.node (infixLabel op.tok) [tL', tR'], .app ts.name ees, ts.ret,
                             .num op.prec, Or.inl (by dsimp only; rw [hopPrecEq]; omega),
                             by dsimp only; rw [hopPrecEq]; exact natToPrec_of_le_lim (Nat.le_succ_of_le hopLim),
                             hmOp, hderInf, helabInf,
                             by simp [eexprToSExpr, htsNm, hinfTid, hses], hret⟩
                          have hneedLeB : need.le (natToPrec (if inf.rassoc then p2 else p2 - 1)) = true := by
                            rw [hopPrecEq, natToPrec_of_le_lim (by omega)]
                            exact prec_le_trans hneedLeP hpLeOp
                          exact .lhs hnoDol (.lhs hval hp hlev hneedLeP hneedLeB hmatchB
                            (by simpa [List.append_assoc] using hrest))

private theorem parseStep_sound_inner
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 : Prec} {allInner after : List UInt8}
    {inner : List UInt8} {ret lhsEs rhsEs : ExprSort} {prec p2 iid : Nat} {rest : List Frame}
    {spanR : List String}
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
    (hrhs : ExprMatches env sortIdx scope varIdx ctx.terms rhsEs spanR)
    (hrhsNeed : (natToPrec p2).le (natToPrec rhsEs.prec) = true)
    (hframes : FramesOk env sortIdx scope varIdx nsorts nterms ctx prec0
      (mathTokens env.left env.right (bytesToRawString allInner))
      (.lhsInner prec p2 iid lhsEs rhsEs :: rest) (natToPrec p2)
      (spanR ++ mathTokens env.left env.right (bytesToRawString inner))) :
    StepPost env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
      (parseStep ctx .inner (wsMath (inner ++ 0x24 :: after)) ret
        (.lhsInner prec p2 iid lhsEs rhsEs :: rest)) := by
      cases hframes with
      | @lhsInner _ _ _ p need _ _ _ spanL _ op inf hval hp hlev hneedLeP hopMem hinfGet hinfRa
          hinfTid hopLim hpLeOp hp2Eq hlhsNeed hlhs hrest =>
          have hbuild := parseStep_sound_inner_build (after := after) href hnoDol hrhs hrhsNeed
            hval hp hlev hneedLeP hopMem hinfGet hinfRa hinfTid hopLim hpLeOp hp2Eq hlhsNeed hlhs hrest
          unfold StepPost parseStep; dsimp only
          by_cases hend : mathAtEnd (wsMath (inner ++ 0x24 :: after)) = true
          · simp only [hend, ↓reduceIte]; exact hbuild
          · simp only [hend]
            cases hmt : mathTok ctx.delims (wsMath (inner ++ 0x24 :: after)) with
            | none => trivial
            | some tokPr =>
                rcases tokPr with ⟨tokBytes, restBs⟩
                dsimp only
                cases hlu : ctx.tokMap.lookup (bytesToRawString tokBytes) with
                | none => exact hbuild
                | some tokId =>
                    dsimp only
                    cases htk : ctx.tokens[tokId]? with
                    | none => trivial
                    | some tk =>
                        dsimp only
                        cases hinfOpt : tk.inf with
                        | none => exact hbuild
                        | some iid2 =>
                            cases htprec : tk.prec with
                            | none => exact hbuild
                            | some tp2 =>
                                dsimp only
                                by_cases hle2 : p2 ≤ tp2
                                · simp only [hle2, ↓reduceIte]
                                  obtain ⟨inf2, op2, _, hop2Find, htp2Lim, htp2Eq, _, _⟩ :=
                                    href.tokInf (bytesToRawString tokBytes) tokId tk iid2 tp2
                                      hlu htk hinfOpt htprec
                                  have hop2Mem : op2 ∈ env.infixes := List.mem_of_find?_eq_some hop2Find
                                  have hp2Val : ValidSpecPrec p2 := by
                                    rw [hp2Eq]; cases op.right <;> exact Or.inl (by simp; omega)
                                  have htp2Val : ValidSpecPrec tp2 := Or.inl (by omega)
                                  have hp2LeTp2 : (natToPrec p2).le (natToPrec tp2) = true :=
                                    (natToPrec_le_iff hp2Val htp2Val).mpr hle2
                                  have htp2Mem : natToPrec tp2 ∈ env.levels := by
                                    rw [natToPrec_of_le_lim (by omega), htp2Eq]
                                    exact (infix_prec_mem_levels hop2Mem).1
                                  exact .lhs hnoDol (.lhs htp2Val rfl htp2Mem hp2LeTp2 hrhsNeed hrhs
                                    (.lhsInner hval hp hlev hneedLeP hopMem hinfGet hinfRa hinfTid
                                      hopLim hpLeOp hp2Eq hlhsNeed hlhs hrest))
                                · simp only [hle2, ↓reduceIte]; exact hbuild

/-- Single-step soundness of `parseStep`: either terminates at `.ok` with `ExprMatches` for
`allInner \ finalInner` at `≥ prec0`, or steps to a new `ConfigOk` configuration. -/
theorem parseStep_sound
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 : Prec} {allInner after : List UInt8}
    {mode : ParseMode} {bs : List UInt8} {ret : ExprSort} {frames : List Frame}
    (hok : ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after mode bs ret frames) :
    StepPost env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after
      (parseStep ctx mode bs ret frames) := by
  cases hok with
  | prefix_ hnoDol hval hp hlev hframes =>
      exact parseStep_sound_prefix href hnoDol hval hp hlev hframes
  | nota hnoDol hframes =>
      exact parseStep_sound_nota href hnoDol hframes
  | ret hnoDol hmatch hneed hframes =>
      exact parseStep_sound_ret href hnoDol hmatch hneed hframes
  | lhs hnoDol hframes =>
      exact parseStep_sound_lhs href hnoDol hframes
  | inner hnoDol hrhs hrhsNeed hframes =>
      exact parseStep_sound_inner href hnoDol hrhs hrhsNeed hframes

/-- Multi-step soundness of `parseLoop`: any accepting run from a `ConfigOk` configuration yields
an `ExprMatches` for `allInner \ finalInner` at `≥ prec0`. -/
theorem parseLoop_sound
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {prec0 : Prec} {allInner after : List UInt8} :
    ∀ (fuel : Nat) (mode : ParseMode) (bs : List UInt8) (ret : ExprSort) (frames : List Frame)
      (es : ExprSort) (finalBs : List UInt8),
      ConfigOk env sortIdx scope varIdx nsorts nterms ctx prec0 allInner after mode bs ret frames →
      parseLoop ctx fuel mode bs ret frames = some (es, finalBs) →
      ∃ finalInner span,
        (∀ b ∈ finalInner, b ≠ 0x24) ∧
        finalBs = wsMath (finalInner ++ 0x24 :: after) ∧
        mathTokens env.left env.right (bytesToRawString allInner) =
          span ++ mathTokens env.left env.right (bytesToRawString finalInner) ∧
        ExprMatches env sortIdx scope varIdx ctx.terms es span ∧
        prec0.le (natToPrec es.prec) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [parseLoop] at h
  | succ fuel ih =>
      intro mode bs ret frames es finalBs hok hrun
      have hstep := parseStep_sound href hok
      unfold parseLoop at hrun
      cases hs : parseStep ctx mode bs ret frames with
      | err => simp [hs] at hrun
      | ok es' finalBs' =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          rw [hs] at hstep; exact hstep
      | go m' bs' ret' frames' =>
          simp only [hs] at hrun
          rw [hs] at hstep
          exact ih m' bs' ret' frames' es finalBs hstep hrun

/-- **Iterative Pratt/Notation Expression Parser Soundness:** any accepted `parseExpr` at `prec0 = 0`
on `wsMath (inner ++ 0x24 :: after)` ending at `0x24 :: after` produces a full `ElabMathExpr`
elaboration matching `es` under `eexprToSExpr`. -/
theorem parseExpr_sound
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {fuel : Nat} {inner after : List UInt8} (hnoDol : ∀ b ∈ inner, b ≠ 0x24)
    {es : ExprSort}
    (hparse : parseExpr ctx fuel (wsMath (inner ++ 0x24 :: after)) 0 = some (es, 0x24 :: after)) :
    ∃ ee sName,
      ElabMathExpr env scope (bytesToRawString (0x24 :: inner ++ [0x24])) ee sName ∧
      eexprToSExpr (fun k => ctx.terms.lookup k) (fun k => varIdx.lookup k) ee = some es.e ∧
      sortIdx.lookup sName = some es.sort := by
  have h0Val : ValidSpecPrec 0 := Or.inl (by unfold precLim; omega)
  have h0Eq : natToPrec 0 = .num 0 := natToPrec_of_le_lim (by unfold precLim; omega)
  have hinit : ConfigOk env sortIdx scope varIdx nsorts nterms ctx (.num 0) inner after
      (.prefix_ 0) (wsMath (inner ++ 0x24 :: after)) ⟨.var 0, 0, precMax⟩ [.expr 0, .done] :=
    .prefix_ hnoDol h0Val h0Eq (zero_mem_levels env)
      (.expr h0Val h0Eq (zero_mem_levels env) (.done (zero_mem_levels env)))
  obtain ⟨finalInner, span, hfinNoDol, hfinBs, hsplit, hmatch, hneed⟩ :=
    parseLoop_sound href fuel _ _ _ _ es (0x24 :: after) hinit hparse
  have hatEnd : mathAtEnd (wsMath (finalInner ++ 0x24 :: after)) = true := by
    rw [← hfinBs]; rfl
  have hfinEmpty : mathTokens env.left env.right (bytesToRawString finalInner) = [] :=
    (mathAtEnd_spec finalInner after hfinNoDol).1.mp hatEnd
  rw [hfinEmpty, List.append_nil] at hsplit
  rcases hmatch with ⟨t, ee, sName, lv, _, hlvEq, hlvMem, hder, helab, hee, hs⟩
  obtain ⟨t0, hder0, helab0⟩ :=
    lift_derives_elab href.envWF (zero_mem_levels env) hlvMem (hlvEq ▸ hneed) hder helab
  refine ⟨ee, sName, ?_, hee, hs⟩
  let mathStr := bytesToRawString (0x24 :: inner ++ [0x24])
  have hins : inside mathStr = bytesToRawString inner := inside_math_bytes inner
  refine ⟨lexGo env.left env.right [] (bytesOf (inside mathStr)), t0, lexGo_sound _ _ _, ?_, helab0⟩
  have hmt : (lexGo env.left env.right [] (bytesOf (inside mathStr))).map ofBytes = span := by
    show mathTokens env.left env.right (inside mathStr) = span
    rw [hins, hsplit]
  rw [hmt]; exact hder0

theorem wsMath_suffix (bs : List UInt8) : ∃ pfx, pfx ++ wsMath bs = bs := by
  induction bs with
  | nil => exact ⟨[], rfl⟩
  | cons b rest ih =>
      unfold wsMath
      split
      · obtain ⟨pfx, hp⟩ := ih; exact ⟨b :: pfx, by simp [hp]⟩
      · exact ⟨[], rfl⟩

private theorem mathTokLoop_suffix (dt : Nat → Nat) :
    ∀ (bs : List UInt8) (pl : Bool) (acc : List UInt8),
      ∃ pfx, pfx ++ (mathTokLoop dt bs pl acc).2 = bs
  | bs, true, _ => by simp only [mathTokLoop]; exact wsMath_suffix bs
  | [], false, _ => ⟨[], rfl⟩
  | b :: rest, false, acc => by
      unfold mathTokLoop; dsimp only
      split
      · exact wsMath_suffix (b :: rest)
      · obtain ⟨pfx, hp⟩ := mathTokLoop_suffix dt rest ((dt b.toNat &&& 1) != 0) (b :: acc)
        exact ⟨b :: pfx, by rw [List.cons_append, hp]⟩

private theorem mathTok_suffix (dt : Nat → Nat) {bs tok rest : List UInt8}
    (h : mathTok dt bs = some (tok, rest)) : ∃ pfx, pfx ++ rest = bs := by
  cases bs with
  | nil => simp [mathTok] at h
  | cons b rem =>
      unfold mathTok at h
      by_cases h36 : b == 0x24
      · simp [h36] at h
      · simp only [h36, Bool.false_eq_true, ↓reduceIte] at h
        have h2 : rest = (mathTokLoop dt rem ((dt b.toNat &&& 1) != 0) [b]).2 := by
          cases hm : mathTokLoop dt rem ((dt b.toNat &&& 1) != 0) [b] with
          | mk t r =>
              simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
              exact h.2.symm
        rw [h2]
        obtain ⟨pfx, hp⟩ := mathTokLoop_suffix dt rem ((dt b.toNat &&& 1) != 0) [b]
        exact ⟨b :: pfx, by rw [List.cons_append, hp]⟩

private theorem parseStep_suffix (ctx : SpecParseCtx) (mode : ParseMode)
    (bs : List UInt8) (ret : ExprSort) (frames : List Frame) :
    match parseStep ctx mode bs ret frames with
    | .err => True
    | .ok _ bs' => ∃ pfx, pfx ++ bs' = bs
    | .go _ bs' _ _ => ∃ pfx, pfx ++ bs' = bs := by
  cases mode with
  | prefix_ pprec =>
      unfold parseStep; dsimp only
      cases hmt : mathTok ctx.delims bs with
      | none => trivial
      | some pr =>
          obtain ⟨pfx, hp⟩ := mathTok_suffix ctx.delims hmt
          rcases pr with ⟨tb, rest⟩
          dsimp only at hp ⊢
          cases ctx.tokMap.lookup (bytesToRawString tb) with
          | some tid =>
              dsimp only
              by_cases h0 : tid == 0
              · simp only [h0, ↓reduceIte]; exact ⟨pfx, hp⟩
              · simp only [h0, Bool.false_eq_true, ↓reduceIte]
                cases ctx.tokens[tid]? with
                | none => trivial
                | some tk =>
                    dsimp only
                    cases tk.pref with
                    | none => trivial
                    | some pid =>
                        cases tk.prec with
                        | none => trivial
                        | some tp =>
                            dsimp only
                            by_cases hle : pprec ≤ tp
                            · simp only [hle, ↓reduceIte]
                              cases ctx.prefixes[pid]? with
                              | none => trivial
                              | some _ => exact ⟨pfx, hp⟩
                            · simp only [hle, ↓reduceIte]
          | none =>
              dsimp only
              cases ctx.vars.lookup (bytesToRawString tb) with
              | some vid =>
                  dsimp only
                  cases ctx.varInfo vid with
                  | none => trivial
                  | some _ => exact ⟨pfx, hp⟩
              | none =>
                  dsimp only
                  cases ctx.terms.lookup (bytesToRawString tb) with
                  | none => trivial
                  | some tid =>
                      dsimp only
                      cases ctx.termSig tid with
                      | none => trivial
                      | some decl =>
                          dsimp only
                          by_cases hz : decl.arguments.length == 0
                          · simp only [hz, ↓reduceIte]; exact ⟨pfx, hp⟩
                          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                            by_cases hle : pprec ≤ appPrecNat
                            · simp only [hle, ↓reduceIte]; exact ⟨pfx, hp⟩
                            · simp only [hle, ↓reduceIte]
  | nota =>
      cases frames with
      | nil => unfold parseStep; trivial
      | cons f restFrames =>
          cases f with
          | nota tid nargs nprec remLits built =>
              cases remLits with
              | nil =>
                  unfold parseStep; dsimp only
                  cases ctx.termSig tid with
                  | none => trivial
                  | some _ =>
                      cases orderNamedArgs nargs built with
                      | none => trivial
                      | some _ => exact ⟨[], rfl⟩
              | cons l more =>
                  cases l with
                  | const wantTok =>
                      unfold parseStep; dsimp only
                      cases hmt : mathTok ctx.delims bs with
                      | none => trivial
                      | some pr =>
                          obtain ⟨pfx, hp⟩ := mathTok_suffix ctx.delims hmt
                          rcases pr with ⟨tb, rest⟩
                          dsimp only at hp ⊢
                          cases ctx.tokMap.lookup (bytesToRawString tb) with
                          | none => trivial
                          | some got =>
                              dsimp only
                              by_cases hgw : got == wantTok
                              · simp only [hgw, ↓reduceIte]; exact ⟨pfx, hp⟩
                              · simp only [hgw, Bool.false_eq_true, ↓reduceIte]
                  | var v q => unfold parseStep; dsimp only; exact ⟨[], rfl⟩
          | _ => unfold parseStep; trivial
  | ret =>
      cases frames with
      | nil => unfold parseStep; trivial
      | cons f restFrames =>
          cases f with
          | done =>
              cases restFrames with
              | nil => unfold parseStep; dsimp only; exact ⟨[], rfl⟩
              | cons _ _ => unfold parseStep; trivial
          | expr _ => unfold parseStep; dsimp only; exact ⟨[], rfl⟩
          | paren =>
              unfold parseStep; dsimp only
              cases hmt : mathTok ctx.delims bs with
              | none => trivial
              | some pr =>
                  obtain ⟨pfx, hp⟩ := mathTok_suffix ctx.delims hmt
                  rcases pr with ⟨tb, rest⟩
                  dsimp only at hp ⊢
                  cases ctx.tokMap.lookup (bytesToRawString tb) with
                  | none => trivial
                  | some got =>
                      dsimp only
                      by_cases h1 : got == 1
                      · simp only [h1, ↓reduceIte]; exact ⟨pfx, hp⟩
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          | nota tid nargs nprec remLits built =>
              cases remLits with
              | nil => unfold parseStep; trivial
              | cons l more =>
                  cases l with
                  | const _ => unfold parseStep; trivial
                  | var v q =>
                      unfold parseStep; dsimp only
                      cases ctx.termSig tid with
                      | none => trivial
                      | some decl =>
                          dsimp only
                          cases decl.arguments[v]? with
                          | none => trivial
                          | some b =>
                              dsimp only
                              cases coerceArg ctx ret (binderIsBound b) (binderSort b) with
                              | none => trivial
                              | some _ => exact ⟨[], rfl⟩
          | app tid nargs idx revArgs =>
              unfold parseStep; dsimp only
              cases ctx.termSig tid with
              | none => trivial
              | some decl =>
                  dsimp only
                  cases decl.arguments[idx]? with
                  | none => trivial
                  | some b =>
                      dsimp only
                      cases coerceArg ctx ret (binderIsBound b) (binderSort b) with
                      | none => trivial
                      | some _ =>
                          dsimp only
                          by_cases hmore : idx + 1 < nargs
                          · simp only [hmore, ↓reduceIte]; exact ⟨[], rfl⟩
                          · simp only [hmore, ↓reduceIte]; exact ⟨[], rfl⟩
          | lhsRhs _ _ _ _ => unfold parseStep; dsimp only; exact ⟨[], rfl⟩
          | lhsInner _ _ _ _ _ => unfold parseStep; dsimp only; exact ⟨[], rfl⟩
          | lhs _ _ => unfold parseStep; trivial
  | lhs =>
      cases frames with
      | nil => unfold parseStep; trivial
      | cons f restFrames =>
          cases f with
          | lhs prec lhsEs =>
              unfold parseStep; dsimp only
              by_cases hend : mathAtEnd bs = true
              · simp only [hend, ↓reduceIte]; exact ⟨[], rfl⟩
              · simp only [hend]
                cases hmt : mathTok ctx.delims bs with
                | none => trivial
                | some pr =>
                    obtain ⟨pfx, hp⟩ := mathTok_suffix ctx.delims hmt
                    rcases pr with ⟨tb, rest⟩
                    dsimp only at hp ⊢
                    cases ctx.tokMap.lookup (bytesToRawString tb) with
                    | none => exact ⟨[], rfl⟩
                    | some tokId =>
                        dsimp only
                        cases ctx.tokens[tokId]? with
                        | none => trivial
                        | some tk =>
                            dsimp only
                            cases tk.inf with
                            | none => exact ⟨[], rfl⟩
                            | some iid =>
                                cases tk.prec with
                                | none => exact ⟨[], rfl⟩
                                | some tp =>
                                    dsimp only
                                    by_cases hle : prec ≤ tp
                                    · simp only [hle, ↓reduceIte]
                                      cases ctx.infixes[iid]? with
                                      | none => trivial
                                      | some inf =>
                                          dsimp only
                                          by_cases hlv : (if inf.rassoc = true then tp + 1 else tp) ≤ lhsEs.prec
                                          · simp only [hlv, ↓reduceIte]; exact ⟨pfx, hp⟩
                                          · simp [hlv]
                                    · simp only [hle, ↓reduceIte]; exact ⟨[], rfl⟩
          | _ => unfold parseStep; trivial
  | inner =>
      cases frames with
      | nil => unfold parseStep; trivial
      | cons f restFrames =>
          cases f with
          | lhsInner prec p2 iid lhsEs rhsEs =>
              have hbuildSuf :
                  match (match ctx.infixes[iid]? with
                   | none => ParseStepRes.err
                   | some inf =>
                       match ctx.termSig inf.tid with
                       | none => .err
                       | some decl =>
                           match decl.arguments with
                           | [b0, b1] =>
                               match coerceArg ctx lhsEs (binderIsBound b0) (binderSort b0),
                                     coerceArg ctx rhsEs (binderIsBound b1) (binderSort b1) with
                               | some e1, some e2 =>
                                   let opPrec := if inf.rassoc then p2 else p2 - 1
                                   let built : ExprSort := ⟨.app inf.tid [e1, e2], decl.resultSort, opPrec⟩
                                   .go .lhs bs built (.lhs prec built :: restFrames)
                               | _, _ => .err
                           | _ => .err) with
                  | .err => True
                  | .ok _ bs' => ∃ pfx, pfx ++ bs' = bs
                  | .go _ bs' _ _ => ∃ pfx, pfx ++ bs' = bs := by
                cases ctx.infixes[iid]? with
                | none => trivial
                | some inf =>
                    dsimp only
                    cases ctx.termSig inf.tid with
                    | none => trivial
                    | some decl =>
                        dsimp only
                        cases hargs : decl.arguments with
                        | nil => trivial
                        | cons b0 t0 =>
                            cases t0 with
                            | nil => trivial
                            | cons b1 t1 =>
                                cases t1 with
                                | cons _ _ => trivial
                                | nil =>
                                    dsimp only
                                    cases coerceArg ctx lhsEs (binderIsBound b0) (binderSort b0) with
                                    | none => trivial
                                    | some _ =>
                                        cases coerceArg ctx rhsEs (binderIsBound b1) (binderSort b1) with
                                        | none => trivial
                                        | some _ => exact ⟨[], rfl⟩
              unfold parseStep; dsimp only
              by_cases hend : mathAtEnd bs = true
              · simp only [hend, ↓reduceIte]; exact hbuildSuf
              · simp only [hend]
                cases mathTok ctx.delims bs with
                | none => trivial
                | some pr =>
                    rcases pr with ⟨tb, _⟩
                    dsimp only
                    cases ctx.tokMap.lookup (bytesToRawString tb) with
                    | none => exact hbuildSuf
                    | some tokId =>
                        dsimp only
                        cases ctx.tokens[tokId]? with
                        | none => trivial
                        | some tk =>
                            dsimp only
                            cases tk.inf with
                            | none => exact hbuildSuf
                            | some _ =>
                                cases tk.prec with
                                | none => exact hbuildSuf
                                | some tp2 =>
                                    dsimp only
                                    by_cases hle2 : p2 ≤ tp2
                                    · simp only [hle2, ↓reduceIte]; exact ⟨[], rfl⟩
                                    · simp only [hle2, ↓reduceIte]; exact hbuildSuf
          | _ => unfold parseStep; trivial

theorem parseLoop_suffix (ctx : SpecParseCtx) :
    ∀ (fuel : Nat) (mode : ParseMode) (bs : List UInt8) (ret : ExprSort) (frames : List Frame)
      (es : ExprSort) (bs' : List UInt8),
      parseLoop ctx fuel mode bs ret frames = some (es, bs') → ∃ pfx, pfx ++ bs' = bs
  | 0, _, _, _, _, _, _, h => by simp [parseLoop] at h
  | fuel + 1, mode, bs, ret, frames, es, bs', h => by
      have hsuf := parseStep_suffix ctx mode bs ret frames
      unfold parseLoop at h
      cases hst : parseStep ctx mode bs ret frames with
      | err => simp [hst] at h
      | ok es1 bs1 =>
          simp only [hst, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hst] at hsuf; exact hsuf
      | go m1 bs1 ret1 frames1 =>
          simp only [hst] at h
          rw [hst] at hsuf
          obtain ⟨p1, hp1⟩ := hsuf
          obtain ⟨p2, hp2⟩ := parseLoop_suffix ctx fuel m1 bs1 ret1 frames1 es bs' h
          exact ⟨p1 ++ p2, by rw [List.append_assoc, hp2, hp1]⟩

private theorem parseExpr_closing_dollar
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {fuel : Nat} {rest after : List UInt8} {es : ExprSort}
    (hpe : parseExpr ctx fuel (wsMath rest) 0 = some (es, 0x24 :: after)) :
    ∃ inner ee sName,
      rest = inner ++ 0x24 :: after ∧
      (∀ b ∈ inner, b ≠ 0x24) ∧
      ElabMathExpr env scope (bytesToRawString (0x24 :: inner ++ [0x24])) ee sName ∧
      eexprToSExpr (fun k => ctx.terms.lookup k) (fun k => varIdx.lookup k) ee = some es.e ∧
      sortIdx.lookup sName = some es.sort := by
  cases htu : takeUntilByte 0x24 rest with
  | none =>
      have hno := takeUntilByte_none htu
      obtain ⟨p1, hp1⟩ := wsMath_suffix rest
      obtain ⟨p2, hp2⟩ := parseLoop_suffix ctx fuel _ _ _ _ es (0x24 :: after) hpe
      have hmem : (0x24 : UInt8) ∈ rest := by
        rw [← hp1, ← hp2]
        exact List.mem_append_right p1 (List.mem_append_right p2 List.mem_cons_self)
      exact absurd rfl (hno 0x24 hmem)
  | some sp =>
      rcases sp with ⟨inner, after1⟩
      obtain ⟨happ, hnoDol, _⟩ := takeUntilByte_some htu
      have h0Val : ValidSpecPrec 0 := Or.inl (by unfold precLim; omega)
      have h0Eq : natToPrec 0 = .num 0 := natToPrec_of_le_lim (by unfold precLim; omega)
      have hinit : ConfigOk env sortIdx scope varIdx nsorts nterms ctx (.num 0) inner after1
          (.prefix_ 0) (wsMath (inner ++ 0x24 :: after1)) ⟨.var 0, 0, precMax⟩ [.expr 0, .done] :=
        .prefix_ hnoDol h0Val h0Eq (zero_mem_levels env)
          (.expr h0Val h0Eq (zero_mem_levels env) (.done (zero_mem_levels env)))
      have hpe' : parseExpr ctx fuel (wsMath (inner ++ 0x24 :: after1)) 0 = some (es, 0x24 :: after) := by
        simpa [happ] using hpe
      obtain ⟨finalInner, _, hfinNoDol, hfinBs, _, _, _⟩ :=
        parseLoop_sound href fuel _ _ _ _ es (0x24 :: after) hinit hpe'
      have hatEnd : mathAtEnd (wsMath (finalInner ++ 0x24 :: after1)) = true := by
        rw [← hfinBs]; rfl
      have hfinEq := (mathAtEnd_spec (left := env.left) (right := env.right) finalInner after1 hfinNoDol).2 hatEnd
      rw [hfinEq] at hfinBs
      have hafterEq : after = after1 := (List.cons.inj hfinBs).2
      subst hafterEq
      obtain ⟨ee, sName, helab, hee, hs⟩ := parseExpr_sound href hnoDol hpe'
      exact ⟨inner, ee, sName, happ.symm, hnoDol, helab, hee, hs⟩

/-- **Formula Parser Soundness (Target Sort):** any accepted `parseFormula ... (some target)`
consumes `0x24 :: inner ++ 0x24 :: after` with `∀ b ∈ inner, b ≠ 0x24` and produces an
`ElabMathExpr` coerced by `env.coerce` to `tName`, matching `ce` under `eexprToSExpr`. -/
theorem parseFormula_target_sound
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {fuel : Nat} {bs after : List UInt8} {target : Nat} {tName : String} {ce : SExpr}
    (ht : sortIdx.lookup tName = some target)
    (hform : parseFormula ctx fuel bs (some target) = some (ce, after)) :
    ∃ inner e0 eC s0,
      bs = 0x24 :: inner ++ 0x24 :: after ∧
      (∀ b ∈ inner, b ≠ 0x24) ∧
      ElabMathExpr env scope (bytesToRawString (0x24 :: inner ++ [0x24])) e0 s0 ∧
      env.coerce e0 s0 tName = .ok eC ∧
      eexprToSExpr (fun k => ctx.terms.lookup k) (fun k => varIdx.lookup k) eC = some ce := by
  cases bs with
  | nil => simp [parseFormula] at hform
  | cons b rest =>
      by_cases hb : b = 0x24
      · subst hb
        simp only [parseFormula] at hform
        cases hpe : parseExpr ctx fuel (wsMath rest) 0 with
        | none => simp [hpe] at hform
        | some pr =>
            rcases pr with ⟨es, rem⟩
            simp only [hpe] at hform
            cases hce : coerceExpr ctx.coeFuel ctx.coe ctx.termSig es.e es.sort (some target) with
            | none => simp [hce] at hform
            | some ce' =>
                simp only [hce] at hform
                cases rem with
                | nil => simp at hform
                | cons b2 after' =>
                    by_cases hb2 : b2 = 0x24
                    · subst hb2
                      simp only [Option.some.injEq, Prod.mk.injEq] at hform
                      obtain ⟨rfl, rfl⟩ := hform
                      obtain ⟨inner, e0, s0, hrestEq, hnoDol, helab, he0, hs0⟩ :=
                        parseExpr_closing_dollar href hpe
                      obtain ⟨eC, hcoeOk, heC⟩ :=
                        coerceTo_refines_env_coerce href.envWF href.sorts href.terms href.coe
                          hs0 ht he0 hce
                      exact ⟨inner, e0, eC, s0, by simp [hrestEq], hnoDol, helab, hcoeOk, heC⟩
                    · exfalso
                      cases hform' : (match b2 :: after' with | 0x24 :: after2 => some (ce', after2) | _ => none) with
                      | none => rw [hform'] at hform; cases hform
                      | some _ =>
                          split at hform'
                          · next heq => exact hb2 (List.cons.inj heq).1
                          · cases hform'
      · exfalso
        unfold parseFormula at hform
        split at hform
        · next heq => exact hb (List.cons.inj heq).1
        · cases hform

/-- **Formula Parser Soundness (Provable Sort):** any accepted `parseFormula ... none`
consumes `0x24 :: inner ++ 0x24 :: after` with `∀ b ∈ inner, b ≠ 0x24` and produces an
`ElabFormula` matching `ce` under `eexprToSExpr`. -/
theorem parseFormula_provable_sound
    {env : Env} {sortIdx : List (String × Nat)} {scope : List Var} {varIdx : List (String × Nat)}
    {nsorts nterms : Nat} {ctx : SpecParseCtx}
    (href : ParseCtxRefines env sortIdx scope varIdx nsorts nterms ctx)
    {fuel : Nat} {bs after : List UInt8} {ce : SExpr}
    (hform : parseFormula ctx fuel bs none = some (ce, after)) :
    ∃ inner eC,
      bs = 0x24 :: inner ++ 0x24 :: after ∧
      (∀ b ∈ inner, b ≠ 0x24) ∧
      ElabFormula env scope (bytesToRawString (0x24 :: inner ++ [0x24])) eC ∧
      eexprToSExpr (fun k => ctx.terms.lookup k) (fun k => varIdx.lookup k) eC = some ce := by
  cases bs with
  | nil => simp [parseFormula] at hform
  | cons b rest =>
      by_cases hb : b = 0x24
      · subst hb
        simp only [parseFormula] at hform
        cases hpe : parseExpr ctx fuel (wsMath rest) 0 with
        | none => simp [hpe] at hform
        | some pr =>
            rcases pr with ⟨es, rem⟩
            simp only [hpe] at hform
            cases hce : coerceExpr ctx.coeFuel ctx.coe ctx.termSig es.e es.sort none with
            | none => simp [hce] at hform
            | some ce' =>
                simp only [hce] at hform
                cases rem with
                | nil => simp at hform
                | cons b2 after' =>
                    by_cases hb2 : b2 = 0x24
                    · subst hb2
                      simp only [Option.some.injEq, Prod.mk.injEq] at hform
                      obtain ⟨rfl, rfl⟩ := hform
                      obtain ⟨inner, e0, s0, hrestEq, hnoDol, helab, he0, hs0⟩ :=
                        parseExpr_closing_dollar href hpe
                      obtain ⟨eC, hprovOk, heC⟩ :=
                        coerceExpr_none_refines_env_toProvable href.envWF href.sorts href.terms
                          href.coe hs0 he0 hce
                      exact ⟨inner, eC, by simp [hrestEq], hnoDol, ⟨e0, s0, helab, hprovOk⟩, heC⟩
                    · exfalso
                      cases hform' : (match b2 :: after' with | 0x24 :: after2 => some (ce', after2) | _ => none) with
                      | none => rw [hform'] at hform; cases hform
                      | some _ =>
                          split at hform'
                          · next heq => exact hb2 (List.cons.inj heq).1
                          · cases hform'
      · exfalso
        unfold parseFormula at hform
        split at hform
        · next heq => exact hb (List.cons.inj heq).1
        · cases hform


end Mettapedia.Languages.MM0.SpecParserSoundness

end
