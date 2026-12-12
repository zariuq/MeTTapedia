module

public import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage1Printer

public meta import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage1Printer
import all Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage1Printer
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
@[expose] public section

/-!
# Stage 2 Math Expression Printer & Round-Trip (Phase D.4, Layer 2)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecPrinterRoundTrip

open Mettapedia.GSLT.Readers.TreeCheck (Tree Derives DerivesItems)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness
  (SExpr isForbiddenWs specCheckBytes ValidUtf8)
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2

/-! ## Section 2: Stage 2 Math Expression Printer & Round-Trip (`pretermToSExpr?`, `printSExprMath`) -/

/-- Decompose a kernel `Preterm` spine into an `SExpr` (`var` or `app tid args`). -/
def pretermToSExpr? : Preterm → Option SExpr
  | .var i => some (.var i)
  | .term t => some (.app t [])
  | .app f a =>
      match pretermToSExpr? f, pretermToSExpr? a with
      | some (.app t args), some a' => some (.app t (args ++ [a']))
      | _, _ => none

theorem pretermToSExpr?_toPreterm : ∀ {pt : Preterm} {se : SExpr},
    pretermToSExpr? pt = some se → se.toPreterm = pt
  | .var i, se, h => by simp [pretermToSExpr?] at h; subst h; rfl
  | .term t, se, h => by simp [pretermToSExpr?] at h; subst h; rfl
  | .app f a, se, h => by
      unfold pretermToSExpr? at h
      cases hf : pretermToSExpr? f with
      | none => simp [hf] at h
      | some sf =>
          cases sf with
          | var _ => simp [hf] at h
          | app t args =>
              cases ha : pretermToSExpr? a with
              | none => simp [hf, ha] at h
              | some sa =>
                  simp only [hf, ha, Option.some.injEq] at h
                  subst se
                  have ihf := pretermToSExpr?_toPreterm hf
                  have iha := pretermToSExpr?_toPreterm ha
                  rw [SExpr.toPreterm, SExpr.toPretermList_eq_map] at ihf ⊢
                  rw [List.map_append, Preterm.applyArgs_append, List.map_singleton]
                  change Preterm.app (Preterm.applyArgs (.term t) (args.map SExpr.toPreterm)) sa.toPreterm = .app f a
                  rw [← iha]
                  exact congrArg (Preterm.app · sa.toPreterm) ihf

/-- Structural well-typedness of `SExpr` mirroring `Kernel.Preterm.HasType`. -/
inductive SExprHasType (sig : TermSignature) (ctx : Context) : SExpr → Nat → Prop where
  | var {i : Nat} {b : Binder} (hb : ctx[i]? = some b) :
      SExprHasType sig ctx (.var i) b.sort
  | app {tid : Nat} {decl : TermDecl} {args : List SExpr}
      (ht : sig tid = some decl)
      (hlen : args.length = decl.arguments.length)
      (hbound : ∀ k (hk : k < args.length) (hk' : k < decl.arguments.length) (s : Nat),
        decl.arguments[k]'hk' = .bound s → ∃ v, args[k]'hk = .var v ∧ ctx[v]? = some (.bound s))
      (hreg : ∀ k (hk : k < args.length) (hk' : k < decl.arguments.length) (s : Nat) (deps : Finset Nat),
        decl.arguments[k]'hk' = .regular s deps → SExprHasType sig ctx (args[k]'hk) s) :
      SExprHasType sig ctx (.app tid args) decl.resultSort

/-- Every well-typed closed-arity `Kernel.Preterm` decomposes via `pretermToSExpr?` into a
well-typed `SExpr` whose `toPreterm` is identically the original `Preterm`. -/
theorem preterm_hasType_to_sexpr {sig : TermSignature} {ctx : Context} {pt : Preterm} {sort : Nat}
    (ht : Preterm.HasType sig ctx pt [] sort) :
    ∃ se, pretermToSExpr? pt = some se ∧ SExprHasType sig ctx se sort ∧ se.toPreterm = pt := by
  have spine : ∀ {e : Preterm} {rem : Context} {s : Nat},
      Preterm.HasType sig ctx e rem s →
      (∃ i b, e = .var i ∧ rem = [] ∧ ctx[i]? = some b ∧ s = b.sort) ∨
      (∃ tid decl args pref,
        pretermToSExpr? e = some (.app tid args) ∧
        sig tid = some decl ∧
        decl.resultSort = s ∧
        decl.arguments = pref ++ rem ∧
        args.length = pref.length ∧
        (∀ k (hk : k < args.length) (hk' : k < pref.length) (bs : Nat),
          pref[k]'hk' = .bound bs → ∃ v, args[k]'hk = .var v ∧ ctx[v]? = some (.bound bs)) ∧
        (∀ k (hk : k < args.length) (hk' : k < pref.length) (bs : Nat) (deps : Finset Nat),
          pref[k]'hk' = .regular bs deps → SExprHasType sig ctx (args[k]'hk) bs)) := by
    intro e rem s hty
    induction hty with
    | var hb => exact Or.inl ⟨_, _, rfl, rfl, hb, rfl⟩
    | @term tid decl hsig =>
        exact Or.inr ⟨tid, decl, [], [], rfl, hsig, rfl, rfl, rfl,
          fun _ hk _ _ _ => by simp at hk, fun _ hk _ _ _ _ => by simp at hk⟩
    | @bound fn idx bs res rem' hfn hctx ih =>
        rcases ih with ⟨_, _, _, hnil, _, _⟩ | ⟨tid, decl, args, pref, hse, hsig, hres, hsplit, hlen, hbd, hrg⟩
        · cases hnil
        · right
          refine ⟨tid, decl, args ++ [.var idx], pref ++ [.bound bs], ?_, hsig, hres, ?_, ?_, ?_, ?_⟩
          · simp [pretermToSExpr?, hse]
          · simp [hsplit, List.append_assoc]
          · simp [hlen]
          · intro k hk hk' bs' hbk
            by_cases hlt : k < args.length
            · have hlt' : k < pref.length := by omega
              simp only [List.getElem_append_left hlt, List.getElem_append_left hlt'] at hbk ⊢
              exact hbd k hlt hlt' bs' hbk
            · have hkEq : k = args.length := by simp at hk; omega
              subst hkEq
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
              have hgetR : (pref ++ [.bound bs])[args.length]'hk' = .bound bs := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen]
              rw [hgetR] at hbk
              cases hbk
              exact ⟨idx, rfl, hctx⟩
          · intro k hk hk' bs' deps' hbk
            by_cases hlt : k < args.length
            · have hlt' : k < pref.length := by omega
              simp only [List.getElem_append_left hlt, List.getElem_append_left hlt'] at hbk ⊢
              exact hrg k hlt hlt' bs' deps' hbk
            · have hkEq : k = args.length := by simp at hk; omega
              subst hkEq
              have hgetR : (pref ++ [.bound bs])[args.length]'hk' = .bound bs := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen]
              rw [hgetR] at hbk
              cases hbk
    | @regular fn arg bs res deps rem' hfn harg ihfn iharg =>
        rcases ihfn with ⟨_, _, _, hnil, _, _⟩ | ⟨tid, decl, args, pref, hse, hsig, hres, hsplit, hlen, hbd, hrg⟩
        · cases hnil
        · have hargSe : ∃ sa, pretermToSExpr? arg = some sa ∧ SExprHasType sig ctx sa bs := by
            rcases iharg with ⟨i, b, rfl, _, hbi, rfl⟩ | ⟨t2, d2, a2, p2, hse2, hsig2, hres2, hsp2, hlen2, hb2, hr2⟩
            · exact ⟨.var i, rfl, .var hbi⟩
            · rw [List.append_nil] at hsp2; subst hres2
              exact ⟨.app t2 a2, hse2, .app hsig2 (by rw [hsp2, hlen2])
                (fun k hk hk' s' hbk => hb2 k hk (by rw [← hsp2]; exact hk') s' (by simpa [hsp2] using hbk))
                (fun k hk hk' s' d' hbk => hr2 k hk (by rw [← hsp2]; exact hk') s' d' (by simpa [hsp2] using hbk))⟩
          obtain ⟨sa, hsa, hsaty⟩ := hargSe
          right
          refine ⟨tid, decl, args ++ [sa], pref ++ [.regular bs deps], ?_, hsig, hres, ?_, ?_, ?_, ?_⟩
          · simp [pretermToSExpr?, hse, hsa]
          · simp [hsplit, List.append_assoc]
          · simp [hlen]
          · intro k hk hk' bs' hbk
            by_cases hlt : k < args.length
            · have hlt' : k < pref.length := by omega
              simp only [List.getElem_append_left hlt, List.getElem_append_left hlt'] at hbk ⊢
              exact hbd k hlt hlt' bs' hbk
            · have hkEq : k = args.length := by simp at hk; omega
              subst hkEq
              have hgetR : (pref ++ [.regular bs deps])[args.length]'hk' = .regular bs deps := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen]
              rw [hgetR] at hbk
              cases hbk
          · intro k hk hk' bs' deps' hbk
            by_cases hlt : k < args.length
            · have hlt' : k < pref.length := by omega
              simp only [List.getElem_append_left hlt, List.getElem_append_left hlt'] at hbk ⊢
              exact hrg k hlt hlt' bs' deps' hbk
            · have hkEq : k = args.length := by simp at hk; omega
              subst hkEq
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
              have hgetR : (pref ++ [.regular bs deps])[args.length]'hk' = .regular bs deps := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen]
              rw [hgetR] at hbk
              cases hbk
              exact hsaty
  rcases spine ht with ⟨i, b, rfl, _, hbi, rfl⟩ | ⟨tid, decl, args, pref, hse, hsig, hres, hsp, hlen, hbd, hrg⟩
  · exact ⟨.var i, rfl, .var hbi, rfl⟩
  · rw [List.append_nil] at hsp; subst hres
    refine ⟨.app tid args, hse, .app hsig (by rw [hsp, hlen])
      (fun k hk hk' s' hbk => hbd k hk (by rw [← hsp]; exact hk') s' (by simpa [hsp] using hbk))
      (fun k hk hk' s' d' hbk => hrg k hk (by rw [← hsp]; exact hk') s' d' (by simpa [hsp] using hbk)),
      pretermToSExpr?_toPreterm hse⟩

/-! ### Section 2b: Parenthesized Application Math-String Printer & Stage 2 Round-Trip -/

mutual
  /-- Emit the Stage 2 math token list for an `SExpr` in parenthesized application syntax. -/
  def sexprMathTokens (termName varName : Nat → Option String) : SExpr → Option (List String)
    | .var v => (varName v).map ([·])
    | .app tid [] => (termName tid).map ([·])
    | .app tid (a :: as) => do
        let f ← termName tid
        let argToks ← sexprListMathTokens termName varName (a :: as)
        pure ("(" :: f :: argToks ++ [")"])

  def sexprListMathTokens (termName varName : Nat → Option String) : List SExpr → Option (List String)
    | [] => some []
    | e :: rest => do
        let t1 ← sexprMathTokens termName varName e
        let tr ← sexprListMathTokens termName varName rest
        pure (t1 ++ tr)
end

/-- Emit a `$ ... $` Stage 1 math-string token for an `SExpr`. -/
def printSExprMath (termName varName : Nat → Option String) (e : SExpr) : Option String :=
  (sexprMathTokens termName varName e).map fun toks => "$ " ++ joinSep " " toks ++ " $"

/-- Emit a `$ ... $` Stage 1 math-string token directly from a `Kernel.Preterm`. -/
def printPretermMath (termName varName : Nat → Option String) (pt : Preterm) : Option String := do
  let se ← pretermToSExpr? pt
  printSExprMath termName varName se

mutual
  /-- Exact Stage 2 `Math.Env.grammar` derivation tree at level `lvl .max` for `sexprMathTokens`. -/
  def sexprMathTree (termName varName : Nat → Option String) : SExpr → Option Tree
    | .var v => (varName v).map fun x => .node "var" [.leaf "var" x]
    | .app tid [] => (termName tid).map fun f => .node (termLabel f) []
    | .app tid (a :: as) => do
        let f ← termName tid
        let ts ← sexprListMathTree termName varName (a :: as)
        pure (.node "paren" [.node (liftLabel (.num 0) appPrec) [.node (termLabel f) ts]])

  def sexprListMathTree (termName varName : Nat → Option String) : List SExpr → Option (List Tree)
    | [] => some []
    | e :: rest => do
        let t1 ← sexprMathTree termName varName e
        let tr ← sexprListMathTree termName varName rest
        pure (t1 :: tr)
end

/-- A valid math token emitted by `sexprMathTokens`: `"("`, `")"`, or an `isIdTok` identifier. -/
def ValidPrintedMathTok (t : String) : Prop :=
  t = "(" ∨ t = ")" ∨ isIdTok t = true

private theorem validPrintedMathTok_spec {t : String} (ht : ValidPrintedMathTok t) :
    IsAsciiString t ∧ t ≠ "" ∧
    (∀ c ∈ t.toList, c ≠ '$' ∧ c ≠ ' ' ∧ c ≠ '\n' ∧ c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false) ∧
    (bytesOf t ≠ []) ∧
    (∀ b ∈ bytesOf t, isMathSpace b = false) ∧
    NoInternalCut [40] [41] (bytesOf t) ∧
    ofBytes (bytesOf t) = t := by
  have hofBytes_ascii : ∀ s : String, IsAsciiString s → ofBytes (bytesOf s) = s := by
    intro s hs
    have hmap : (s.toList.map fun c => Char.ofNat c.toNat) = s.toList := by
      induction s.toList with
      | nil => rfl
      | cons c cr ih => simp [Char.ofNat_toNat]
    unfold ofBytes bytesOf
    rw [List.map_map]
    change String.ofList (s.toList.map fun c => Char.ofNat c.toNat) = s
    rw [hmap, String.ofList_toList]
  rcases ht with rfl | rfl | hid
  · refine ⟨fun c hc => by simp at hc; subst hc; decide, by decide,
      fun c hc => by simp at hc; subst hc; decide,
      by decide, fun b hb => by simp [bytesOf] at hb; subst hb; rfl,
      .single 40, by decide⟩
  · refine ⟨fun c hc => by simp at hc; subst hc; decide, by decide,
      fun c hc => by simp at hc; subst hc; decide,
      by decide, fun b hb => by simp [bytesOf] at hb; subst hb; rfl,
      .single 41, by decide⟩
  · have hasc := isAsciiString_of_isIdTok hid
    have hne : t.toList ≠ [] := by
      unfold isIdTok at hid; cases hl : t.toList with | nil => simp [hl] at hid | cons _ _ => simp
    have hcharOk : ∀ c ∈ t.toList,
        c ≠ '$' ∧ c ≠ ' ' ∧ c ≠ '\n' ∧ c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false ∧
        isMathSpace c.toNat = false ∧ c.toNat ≠ 40 ∧ c.toNat ≠ 41 := by
      intro c hc
      unfold isIdTok at hid
      cases hl : t.toList with
      | nil => simp [hl] at hid
      | cons c0 cs =>
          rw [hl] at hid hc
          simp only [Bool.and_eq_true] at hid
          have hrest : isAsciiIdentRest c = true := by
            rcases List.mem_cons.mp hc with rfl | htl
            · simp [isAsciiIdentRest, hid.1.1]
            · exact (List.all_eq_true.mp hid.1.2) c htl
          have hbyte := isAsciiIdentRest_byte hrest
          simp only [isAsciiIdentRest, isAsciiIdentStart, isAsciiDigit, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hrest
          refine ⟨?_, ?_, ?_, by omega, hbyte.2.2.2, ?_, by omega, by omega⟩
          · intro hEq; subst hEq; have : '$'.toNat = 36 := rfl; omega
          · intro hEq; subst hEq; have : ' '.toNat = 32 := rfl; omega
          · intro hEq; subst hEq; have : '\n'.toNat = 10 := rfl; omega
          · unfold isMathSpace
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            omega
    have hnoCut : ∀ bs : List Nat, (∀ b ∈ bs, b ≠ 40 ∧ b ≠ 41) → NoInternalCut [40] [41] bs := by
      intro bs hbs
      induction bs with
      | nil => exact .nil
      | cons a rest ih =>
          cases rest with
          | nil => exact .single a
          | cons b br =>
              have ha := hbs a List.mem_cons_self
              have hb := hbs b (List.mem_cons_of_mem _ List.mem_cons_self)
              exact .cons (by simp [ha.1]) (by simp [hb.2])
                (ih fun x hx => hbs x (List.mem_cons_of_mem _ hx))
    refine ⟨hasc, fun h => hne (by simp [h]),
      fun c hc => let r := hcharOk c hc; ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩,
      by simp [bytesOf, hne],
      fun b hb => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb; exact (hcharOk c hc).2.2.2.2.2.1,
      hnoCut (bytesOf t) (fun b hb => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        exact ⟨(hcharOk c hc).2.2.2.2.2.2.1, (hcharOk c hc).2.2.2.2.2.2.2⟩),
      hofBytes_ascii t hasc⟩

private theorem bytesOf_append (a b : String) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf, String.toList_append, List.map_append]

/-- Joining valid printed math tokens with spaces inside `$ ... $` produces a valid UTF-8
Stage 1 math token whose Stage 2 math lexing recovers the exact token list. -/
theorem mathLexesTo_printedMath {toks : List String}
    (htoks : ∀ t ∈ toks, ValidPrintedMathTok t) :
    let m := "$ " ++ joinSep " " toks ++ " $"
    IsAsciiString m ∧
    isMathTokUtf8 m = true ∧
    ∃ rawToks, MathLexesTo [40] [41] (bytesOf (inside m)) rawToks ∧ rawToks.map ofBytes = toks := by
  intro m
  have hascJoin : IsAsciiString (joinSep " " toks) :=
    isAsciiString_joinSep (fun c hc => by simp at hc; subst hc; decide)
      (fun t ht => (validPrintedMathTok_spec (htoks t ht)).1)
  have hascM : IsAsciiString m :=
    isAsciiString_append (isAsciiString_append (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> decide) hascJoin)
      (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> decide)
  have hmidChars : ∀ c ∈ (" " ++ joinSep " " toks ++ " ").toList,
      c ≠ '$' ∧ c.toNat < 128 ∧ c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false := by
    have hjoinC : ∀ (xs : List String), (∀ t ∈ xs, ValidPrintedMathTok t) →
        ∀ c ∈ (joinSep " " xs).toList,
          c ≠ '$' ∧ c.toNat < 128 ∧ c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false := by
      intro xs
      induction xs with
      | nil => intro _ c hc; simp [joinSep] at hc
      | cons t ts ih =>
          intro hxs
          cases ts with
          | nil =>
              intro c hc
              have sp := validPrintedMathTok_spec (hxs t List.mem_cons_self)
              have hc' := sp.2.2.1 c hc
              exact ⟨hc'.1, sp.1 c hc, hc'.2.2.2.1, hc'.2.2.2.2⟩
          | cons t2 tr =>
              have h1 : joinSep " " (t :: t2 :: tr) = t ++ " " ++ joinSep " " (t2 :: tr) := rfl
              rw [h1]
              intro c hc
              rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append] at hc
              rcases hc with (h1 | h2) | h3
              · have sp := validPrintedMathTok_spec (hxs t List.mem_cons_self)
                have hc' := sp.2.2.1 c h1
                exact ⟨hc'.1, sp.1 c h1, hc'.2.2.2.1, hc'.2.2.2.2⟩
              · simp at h2; subst h2; decide
              · exact ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) c h3
    intro c hc
    rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append] at hc
    rcases hc with (h1 | h2) | h3
    · simp at h1; subst h1; decide
    · exact hjoinC toks htoks c h2
    · simp at h3; subst h3; decide
  have hmSplit : m.toList = '$' :: ((" " ++ joinSep " " toks ++ " ").toList ++ ['$']) := by
    simp [m, String.toList_append, List.append_assoc]
  have hmTok : isMathTokUtf8 m = true := by
    unfold isMathTokUtf8
    rw [hmSplit]
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro c hc
      have h := hmidChars c hc
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨h.1, by omega⟩
    · rw [specCheckBytes_iff]
      refine ⟨validUtf8_of_all_ascii ?_, ?_⟩
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have hcLt : c.toNat < 128 := hascM c (by rw [hmSplit]; exact hc)
        exact UInt8.lt_iff_toNat_lt.mpr (by simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.toNat < 256)]; exact hcLt)
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_cons.mp hc with rfl | htl
        · decide
        · rcases List.mem_append.mp htl with hmid | hlast
          · have h := hmidChars c hmid
            refine ⟨?_, h.2.2.2⟩
            intro h0; have := congrArg UInt8.toNat h0
            simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.toNat < 256)] at this
            exact h.2.2.1 this
          · rw [List.mem_singleton] at hlast; subst hlast; decide
  have hinside : inside m = " " ++ joinSep " " toks ++ " " := by
    unfold inside
    rw [hmSplit, List.drop_succ_cons, List.drop_zero,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil, String.ofList_toList]
  have hlexJoin : ∀ (xs : List String), (∀ t ∈ xs, ValidPrintedMathTok t) →
      MathLexesTo [40] [41] (bytesOf (joinSep " " xs) ++ [32]) (xs.map bytesOf) := by
    intro xs hxs
    induction xs with
    | nil =>
        change MathLexesTo [40] [41] [32] []
        exact .space (by decide) .nil
    | cons t tr ih =>
        cases tr with
        | nil =>
            have sp := validPrintedMathTok_spec (hxs t List.mem_cons_self)
            have h1 : joinSep " " [t] = t := rfl
            rw [h1, List.map_singleton]
            exact .tok sp.2.2.2.1 sp.2.2.2.2.1 sp.2.2.2.2.2.1
              (fun b _ hb => by cases hb; exact Or.inl (by decide))
              (.space (by decide) .nil)
        | cons t2 ts =>
            have sp := validPrintedMathTok_spec (hxs t List.mem_cons_self)
            have h1 : joinSep " " (t :: t2 :: ts) = t ++ " " ++ joinSep " " (t2 :: ts) := rfl
            rw [h1, bytesOf_append, bytesOf_append, List.append_assoc, List.append_assoc]
            have hsp32 : bytesOf " " = [32] := rfl
            rw [hsp32, List.singleton_append, List.map_cons]
            exact .tok sp.2.2.2.1 sp.2.2.2.2.1 sp.2.2.2.2.2.1
              (fun b _ hb => by cases hb; exact Or.inl (by decide))
              (.space (by decide) (ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)))
  refine ⟨hascM, hmTok, toks.map bytesOf, ?_, ?_⟩
  · rw [hinside, bytesOf_append, bytesOf_append, List.append_assoc]
    have hsp32 : bytesOf " " = [32] := rfl
    rw [hsp32, List.singleton_append]
    exact .space (by decide) (hlexJoin toks htoks)
  · rw [List.map_map]
    have key : ∀ xs : List String, (∀ t ∈ xs, ValidPrintedMathTok t) →
        xs.map (ofBytes ∘ bytesOf) = xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons t tr ih =>
          simp only [List.map_cons, Function.comp_apply,
            (validPrintedMathTok_spec (hxs t List.mem_cons_self)).2.2.2.2.2.2,
            ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)]
    exact key toks htoks

/-- Printer-environment agreement invariant for Stage 2 notation-free parenthesized expressions. -/
structure PrintMathEnvRel (env : Env) (sortSig : SortSignature) (termSig : TermSignature)
    (sortIdx termIdx : List (String × Nat))
    (sortName termName : Nat → Option String) : Prop where
  leftEq : env.left = [40]
  rightEq : env.right = [41]
  constsNil : env.consts = []
  notasNil : env.notations = []
  infixesNil : env.infixes = []
  coeNil : env.coercions = []
  sortsNodup : (env.sorts.map Prod.fst).Nodup
  termsNodup : (env.terms.map TermSig.name).Nodup
  sortBiject : ∀ sid info, sortSig sid = some info →
      ∃ sn, sortName sid = some sn ∧ isIdTok sn = true ∧
        sortIdx.lookup sn = some sid ∧ (sn, info.provable) ∈ env.sorts
  termBiject : ∀ tid decl, termSig tid = some decl →
      ∃ tn ts, termName tid = some tn ∧ isIdTok tn = true ∧
        termIdx.lookup tn = some tid ∧ ts ∈ env.terms ∧ ts.name = tn ∧
        ts.args.length = decl.arguments.length ∧
        (∀ k (hk : k < decl.arguments.length),
          ∃ sn, sortName (decl.arguments[k]'hk).sort = some sn ∧
            ts.args.getD k ("", false) = (sn, match decl.arguments[k]'hk with | .bound _ => true | .regular _ _ => false)) ∧
        (∃ rsn, sortName decl.resultSort = some rsn ∧ ts.ret = rsn)

/-- Printer-scope agreement invariant for variables (`varName`, `scope`, `varIdx`) disjoint from term names. -/
structure PrintScopeRel (ctx : Context) (sortName termName varName : Nat → Option String)
    (scope : List Var) (varIdx : List (String × Nat)) : Prop where
  scopeNamesNodup : (scope.map Var.name).Nodup
  varBiject : ∀ i b, ctx[i]? = some b →
      ∃ vn sn, varName i = some vn ∧ isIdTok vn = true ∧
        sortName b.sort = some sn ∧
        varIdx.lookup vn = some i ∧
        (⟨vn, sn, match b with | .bound _ => true | .regular _ _ => false⟩ : Var) ∈ scope
  disjointTerms : ∀ tid tn, termName tid = some tn → tn ∉ scope.map Var.name

private theorem env_levels_plain {env : Env} (hN : env.notations = []) (hI : env.infixes = []) :
    env.levels = [.num 0, appPrec, .max] := by
  simp [Env.levels, hN, hI, appPrec]

private theorem env_isLift_0_app {env : Env} (hN : env.notations = []) (hI : env.infixes = []) :
    env.isLift (liftLabel (.num 0) appPrec) = true := by
  simp [Env.isLift, env_levels_plain hN hI, appPrec, Prec.lt, Prec.le]

private theorem env_isLift_0_max {env : Env} (hN : env.notations = []) (hI : env.infixes = []) :
    env.isLift (liftLabel (.num 0) .max) = true := by
  simp [Env.isLift, env_levels_plain hN hI, appPrec, Prec.lt, Prec.le]

private theorem isIdTok_ne_parens {s : String} (h : isIdTok s = true) : s ≠ "(" ∧ s ≠ ")" := by
  constructor <;> (intro heq; subst heq; revert h; decide)

private theorem env_isConst_of_isIdTok {env : Env} (hC : env.consts = []) {s : String} (hs : isIdTok s = true) :
    env.isConst s = false := by
  obtain ⟨hne1, hne2⟩ := isIdTok_ne_parens hs
  simp [Env.isConst, hC, beq_false_of_ne hne1, beq_false_of_ne hne2]

private theorem env_isLift_termLabel_false {env : Env} (hN : env.notations = []) (hI : env.infixes = [])
    (f : String) : env.isLift (termLabel f) = false := by
  simp only [Env.isLift, env_levels_plain hN hI, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  have hne : ∀ s1 : String, liftLabel (.num 0) appPrec ≠ termLabel f ∧
      liftLabel (.num 0) .max ≠ termLabel f ∧ liftLabel appPrec .max ≠ termLabel f := by
    intro _
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
      (have := congrArg String.toList heq; simp [liftLabel, termLabel, Prec.name, appPrec] at this)
  have ⟨h1, h2, h3⟩ := hne f
  refine ⟨⟨Or.inl (by decide), Or.inr h1, Or.inr h2⟩,
          ⟨Or.inl (by decide), Or.inl (by decide), Or.inr h3⟩,
          ⟨Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩⟩

private theorem termLabel_ne_var (f : String) : (termLabel f == "var") = false := by
  apply beq_false_of_ne
  intro heq; have := congrArg String.toList heq; simp [termLabel] at this

private theorem termLabel_ne_paren (f : String) : (termLabel f == "paren") = false := by
  apply beq_false_of_ne
  intro heq; have := congrArg String.toList heq; simp [termLabel] at this

private theorem termLabel_ne_lift (f : String) (a b : Prec) : (termLabel f == liftLabel a b) = false := by
  apply beq_false_of_ne
  intro heq; have := congrArg String.toList heq; simp [termLabel, liftLabel] at this

private theorem list_find?_of_mem_nodup_key {α : Type} {f : α → String} {xs : List α} {x : α}
    (hnd : (xs.map f).Nodup) (hx : x ∈ xs) :
    xs.find? (fun y => f y == f x) = some x := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | htl
      · simp
      · have hne : f a ≠ f x := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
        simp only [List.find?_cons, beq_false_of_ne hne]
        exact ih hnd.2 htl

private theorem env_find?_termLabel {env : Env} {t : TermSig}
    (hnd : (env.terms.map TermSig.name).Nodup) (ht : t ∈ env.terms) :
    env.terms.find? (fun y => termLabel y.name == termLabel t.name) = some t := by
  have hinj : ∀ a b : String, termLabel a = termLabel b → a = b := by
    intro a b h
    have h1 := congrArg String.toList h
    simp only [termLabel, String.toList_append] at h1
    exact String.ext_iff.mpr (List.append_cancel_left h1)
  have hnd' : (env.terms.map (fun y => termLabel y.name)).Nodup := by
    rw [show (fun y : TermSig => termLabel y.name) = termLabel ∘ TermSig.name from rfl, ← List.map_map]
    exact hnd.map (fun _ _ h => hinj _ _ h)
  exact list_find?_of_mem_nodup_key hnd' ht

private theorem termProd_label (t : TermSig) : (termProd t).label = termLabel t.name := by
  unfold termProd; split <;> rfl

private theorem list_filter_eq_nil_of_ne {α : Type} {f : α → String} {xs : List α} {s : String}
    (h : ∀ y ∈ xs, f y ≠ s) :
    xs.filter (fun y => f y == s) = [] := by
  rw [List.filter_eq_nil_iff]
  intro y hy
  simp [beq_false_of_ne (h y hy)]

private theorem list_filter_eq_singleton_of_nodup {α : Type} {f : α → String} {xs : List α} {x : α}
    (hnd : (xs.map f).Nodup) (hx : x ∈ xs) :
    xs.filter (fun y => f y == f x) = [x] := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | htl
      · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
        exact list_filter_eq_nil_of_ne (fun y hy heq => hnd.1 (heq ▸ List.mem_map_of_mem hy))
      · have hne : f a ≠ f x := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
        simp only [List.filter_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2 htl

private theorem env_grammar_prods_plain {env : Env} {sc : List String}
    (hN : env.notations = []) (hI : env.infixes = []) :
    (env.grammar sc).prods =
      [parenProd, varProd] ++
      (env.terms.filter fun t => !sc.contains t.name && !env.isConst t.name).map termProd ++
      [liftProd (.num 0) appPrec, liftProd (.num 0) .max, liftProd appPrec .max] := by
  unfold Env.grammar
  dsimp only
  rw [env_levels_plain hN hI, hN, hI]
  simp only [List.map_nil, List.append_nil]
  rfl

private theorem env_grammar_prodOf?_paren {env : Env} {sc : List String}
    (hN : env.notations = []) (hI : env.infixes = []) :
    (env.grammar sc).prodOf? parenProd.label = some parenProd := by
  unfold GSLT.Readers.TreeCheck.Grammar.prodOf?
  rw [env_grammar_prods_plain hN hI, List.filter_append, List.filter_append]
  have hT : ((env.terms.filter fun t => !sc.contains t.name && !env.isConst t.name).map termProd).filter
      (·.label == parenProd.label) = [] :=
    list_filter_eq_nil_of_ne (fun p hp => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
      rw [termProd_label]; exact beq_eq_false_iff_ne.mp (termLabel_ne_paren t.name))
  have h1 : [parenProd, varProd].filter (·.label == parenProd.label) = [parenProd] := by decide
  have h3 : [liftProd (.num 0) appPrec, liftProd (.num 0) .max, liftProd appPrec .max].filter
      (·.label == parenProd.label) = [] := by decide
  rw [h1, hT, h3]; rfl

private theorem env_grammar_prodOf?_var {env : Env} {sc : List String}
    (hN : env.notations = []) (hI : env.infixes = []) :
    (env.grammar sc).prodOf? varProd.label = some varProd := by
  unfold GSLT.Readers.TreeCheck.Grammar.prodOf?
  rw [env_grammar_prods_plain hN hI, List.filter_append, List.filter_append]
  have hT : ((env.terms.filter fun t => !sc.contains t.name && !env.isConst t.name).map termProd).filter
      (·.label == varProd.label) = [] :=
    list_filter_eq_nil_of_ne (fun p hp => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
      rw [termProd_label]; exact beq_eq_false_iff_ne.mp (termLabel_ne_var t.name))
  have h1 : [parenProd, varProd].filter (·.label == varProd.label) = [varProd] := by decide
  have h3 : [liftProd (.num 0) appPrec, liftProd (.num 0) .max, liftProd appPrec .max].filter
      (·.label == varProd.label) = [] := by decide
  rw [h1, hT, h3]; rfl

private theorem env_grammar_prodOf?_term {env : Env} {sc : List String} {ts : TermSig}
    (hN : env.notations = []) (hI : env.infixes = [])
    (hnd : (env.terms.map TermSig.name).Nodup)
    (hts : ts ∈ env.terms) (hnotSc : sc.contains ts.name = false) (hnotC : env.isConst ts.name = false) :
    (env.grammar sc).prodOf? (termProd ts).label = some (termProd ts) := by
  unfold GSLT.Readers.TreeCheck.Grammar.prodOf?
  rw [env_grammar_prods_plain hN hI, List.filter_append, List.filter_append]
  have hlab : (termProd ts).label = termLabel ts.name := termProd_label ts
  have h1 : [parenProd, varProd].filter (·.label == (termProd ts).label) = [] :=
    list_filter_eq_nil_of_ne (fun p hp => by
      rw [hlab]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Ne.symm (beq_eq_false_iff_ne.mp (termLabel_ne_paren ts.name))
      · exact Ne.symm (beq_eq_false_iff_ne.mp (termLabel_ne_var ts.name)))
  have h3 : [liftProd (.num 0) appPrec, liftProd (.num 0) .max, liftProd appPrec .max].filter
      (·.label == (termProd ts).label) = [] :=
    list_filter_eq_nil_of_ne (fun p hp => by
      rw [hlab]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ne.symm (beq_eq_false_iff_ne.mp (termLabel_ne_lift ts.name (.num 0) appPrec))
      · exact Ne.symm (beq_eq_false_iff_ne.mp (termLabel_ne_lift ts.name (.num 0) .max))
      · exact Ne.symm (beq_eq_false_iff_ne.mp (termLabel_ne_lift ts.name appPrec .max)))
  have hfiltMem : ts ∈ env.terms.filter (fun t => !sc.contains t.name && !env.isConst t.name) :=
    List.mem_filter.mpr ⟨hts, by simp only [hnotSc, hnotC, Bool.not_false, Bool.and_self]⟩
  have hfiltNodup : ((env.terms.filter (fun t => !sc.contains t.name && !env.isConst t.name)).map TermSig.name).Nodup :=
    hnd.sublist (List.Sublist.map _ (List.filter_sublist))
  have hinj : ∀ a b : String, termLabel a = termLabel b → a = b := by
    intro a b h
    have h1' := congrArg String.toList h
    simp only [termLabel, String.toList_append] at h1'
    exact String.ext_iff.mpr (List.append_cancel_left h1')
  have hprodsNodup : (((env.terms.filter (fun t => !sc.contains t.name && !env.isConst t.name)).map termProd).map GSLT.Readers.SLR.Prod.label).Nodup := by
    rw [List.map_map, show (GSLT.Readers.SLR.Prod.label ∘ termProd) = (termLabel ∘ TermSig.name) from by
      funext t; exact termProd_label t, ← List.map_map]
    exact hfiltNodup.map (fun _ _ h => hinj _ _ h)
  have h2 := list_filter_eq_singleton_of_nodup hprodsNodup (List.mem_map_of_mem (f := termProd) hfiltMem)
  rw [h1, h2, h3]; rfl

private theorem env_grammar_prodOf?_lift {env : Env} {sc : List String}
    (hN : env.notations = []) (hI : env.infixes = []) :
    (env.grammar sc).prodOf? (liftProd (.num 0) appPrec).label = some (liftProd (.num 0) appPrec) ∧
    (env.grammar sc).prodOf? (liftProd (.num 0) .max).label = some (liftProd (.num 0) .max) := by
  have hT : ∀ a b : Prec, ((env.terms.filter fun t => !sc.contains t.name && !env.isConst t.name).map termProd).filter
      (·.label == (liftProd a b).label) = [] := fun a b =>
    list_filter_eq_nil_of_ne (fun p hp => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
      rw [termProd_label]; exact beq_eq_false_iff_ne.mp (termLabel_ne_lift t.name a b))
  constructor
  · unfold GSLT.Readers.TreeCheck.Grammar.prodOf?
    rw [env_grammar_prods_plain hN hI, List.filter_append, List.filter_append, hT]
    have h1 : [parenProd, varProd].filter (·.label == (liftProd (.num 0) appPrec).label) = [] := by decide
    have h3 : [liftProd (.num 0) appPrec, liftProd (.num 0) .max, liftProd appPrec .max].filter
        (·.label == (liftProd (.num 0) appPrec).label) = [liftProd (.num 0) appPrec] := by decide
    rw [h1, h3]; rfl
  · unfold GSLT.Readers.TreeCheck.Grammar.prodOf?
    rw [env_grammar_prods_plain hN hI, List.filter_append, List.filter_append, hT]
    have h1 : [parenProd, varProd].filter (·.label == (liftProd (.num 0) .max).label) = [] := by decide
    have h3 : [liftProd (.num 0) appPrec, liftProd (.num 0) .max, liftProd appPrec .max].filter
        (·.label == (liftProd (.num 0) .max).label) = [liftProd (.num 0) .max] := by decide
    rw [h1, h3]; rfl

private theorem env_coerce_refl {env : Env} (hcoe : env.coercions = []) (e : EExpr) (s : String) :
    env.coerce e s s = .ok e := by
  simp [Env.coerce, hcoe, coePath, applyPath]

private theorem env_toProvable_refl {env : Env} (hcoe : env.coercions = [])
    (hnd : (env.sorts.map Prod.fst).Nodup) {s : String} (hmem : (s, true) ∈ env.sorts) (e : EExpr) :
    env.toProvable e s = .ok e := by
  have hreach : env.provableReach s = [s] := by
    unfold Env.provableReach
    have hcoeEq : ∀ t : String, (coePath env.coercions env.coercions.length s t).isSome = (s == t) := by
      intro t; by_cases hst : s = t <;> simp [hcoe, coePath, hst]
    have hfilt : ∀ xs : List (String × Bool), (xs.map Prod.fst).Nodup →
        ((s, true) ∈ xs → ((xs.filter fun p => p.2 && (s == p.1)).map Prod.fst) = [s]) ∧
        (s ∉ xs.map Prod.fst → ((xs.filter fun p => p.2 && (s == p.1)).map Prod.fst) = []) := by
      intro xs
      induction xs with
      | nil => intro _; exact ⟨fun h => (by cases h), fun _ => rfl⟩
      | cons hd tl ih =>
          rcases hd with ⟨a, pr⟩
          intro hnd'
          simp only [List.map_cons, List.nodup_cons] at hnd'
          obtain ⟨ihIn, ihOut⟩ := ih hnd'.2
          constructor
          · intro hIn
            rcases List.mem_cons.mp hIn with hEq | htl
            · cases hEq
              simp only [List.filter_cons, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                List.map_cons, List.cons.injEq, true_and]
              exact ihOut hnd'.1
            · have hne : s ≠ a := fun he => hnd'.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) htl)
              simp only [List.filter_cons, beq_false_of_ne hne, Bool.and_false]
              exact ihIn htl
          · intro hOut
            have hne : s ≠ a := fun he => hOut (by simp [he])
            have hOut' : s ∉ tl.map Prod.fst := fun hm => hOut (List.mem_cons_of_mem _ hm)
            simp only [List.filter_cons, beq_false_of_ne hne, Bool.and_false]
            exact ihOut hOut'
    have hstep : (env.sorts.filter fun p => p.2 && (coePath env.coercions env.coercions.length s p.1).isSome) =
        (env.sorts.filter fun p => p.2 && (s == p.1)) := by
      apply List.filter_congr; intro p _; rw [hcoeEq]
    rw [hstep]
    exact (hfilt env.sorts hnd).1 hmem
  simp [Env.toProvable, hreach, env_coerce_refl hcoe]

/-- Core Stage 2 round-trip for `sexprMathTokens` / `sexprMathTree` at level `lvl .max`. -/
theorem sexpr_stage2_roundTrip
    {env : Env} {sortSig : SortSignature} {termSig : TermSignature} {ctx : Context}
    {sortIdx termIdx varIdx : List (String × Nat)}
    {sortName termName varName : Nat → Option String} {scope : List Var}
    (henv : PrintMathEnvRel env sortSig termSig sortIdx termIdx sortName termName)
    (hscope : PrintScopeRel ctx sortName termName varName scope varIdx)
    {se : SExpr} {sort : Nat} (hty : SExprHasType termSig ctx se sort) :
    ∃ toks tree ee sn,
      sexprMathTokens termName varName se = some toks ∧
      sexprMathTree termName varName se = some tree ∧
      sortName sort = some sn ∧
      (∀ t ∈ toks, ValidPrintedMathTok t) ∧
      Derives (env.grammar (scope.map Var.name)) (lvl .max) toks tree ∧
      elabTree env scope tree = .ok (ee, sn) ∧
      eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee = some se := by
  induction hty with
  | @var i b hb =>
      obtain ⟨vn, sn, hvn, hvnId, hsn, hlu, hvMem⟩ := hscope.varBiject i b hb
      have hvnScope : (scope.map Var.name).contains vn = true := by
        rw [List.contains_iff_exists_mem_beq]
        exact ⟨vn, List.mem_map_of_mem (f := Var.name) hvMem, beq_self_eq_true _⟩
      have hvnNotConst : env.isConst vn = false := env_isConst_of_isIdTok henv.constsNil hvnId
      have hfind := list_find?_of_mem_nodup_key (f := Var.name) hscope.scopeNamesNodup hvMem
      dsimp only [Var.name] at hfind
      refine ⟨[vn], .node "var" [.leaf "var" vn], .var vn, sn, ?_, ?_, hsn, ?_, ?_, ?_, ?_⟩
      · simp [sexprMathTokens, hvn]
      · simp [sexprMathTree, hvn]
      · intro t ht; rw [List.mem_singleton.mp ht]; exact Or.inr (Or.inr hvnId)
      · exact Derives.node varProd (env_grammar_prodOf?_var henv.notasNil henv.infixesNil) _ _
          (.tok "var" vn (by simp [Env.grammar])
            (by dsimp [Env.grammar]; simp only [hvnScope, hvnNotConst, Bool.not_false, Bool.and_self]) .nil)
      · simp [elabTree, hfind]
      · simp [eexprToSExpr, hlu]
  | @app tid decl args htSig hlen hbound hreg ih =>
      obtain ⟨tn, ts, htn, htnId, htnLu, htsMem, htsName, htsLen, htsArgs, rsn, hrsn, htsRet⟩ :=
        henv.termBiject tid decl htSig
      have hnotScope : (scope.map Var.name).contains tn = false := by
        rw [Bool.eq_false_iff]; intro hc
        obtain ⟨x, hx, hEq⟩ := List.contains_iff_exists_mem_beq.mp hc
        rw [beq_iff_eq] at hEq; subst hEq
        exact hscope.disjointTerms tid tn htn hx
      have hnotConst : env.isConst tn = false := env_isConst_of_isIdTok henv.constsNil htnId
      have htermProdOf : (env.grammar (scope.map Var.name)).prodOf? (termProd ts).label = some (termProd ts) :=
        env_grammar_prodOf?_term henv.notasNil henv.infixesNil henv.termsNodup htsMem
          (by rw [htsName]; exact hnotScope) (by rw [htsName]; exact hnotConst)
      cases args with
      | nil =>
          have htsEmpty : ts.args.isEmpty = true := by
            have : ts.args.length = 0 := by rw [htsLen, ← hlen]; rfl
            cases hta : ts.args with | nil => rfl | cons _ _ => rw [hta] at this; simp at this
          refine ⟨[tn], .node (termLabel tn) [], .app tn [], rsn, ?_, ?_, hrsn, ?_, ?_, ?_, ?_⟩
          · simp [sexprMathTokens, htn]
          · simp [sexprMathTree, htn]
          · intro t ht; rw [List.mem_singleton.mp ht]; exact Or.inr (Or.inr htnId)
          · have htp : termProd ts = { label := termLabel tn, lhs := lvl .max, rhs := [.lit tn] } := by
              simp [termProd, htsEmpty, htsName]
            have hder := Derives.node (termProd ts) htermProdOf [tn] [] (by rw [htp]; exact .lit tn .nil)
            simpa [htp] using hder
          · unfold elabTree
            simp only [termLabel_ne_var tn, Bool.false_eq_true, ↓reduceIte, elabTrees,
              bind, Except.bind, pure, Except.pure, Env.elabNode, termLabel_ne_paren tn,
              env_isLift_termLabel_false henv.notasNil henv.infixesNil tn, Bool.or_false]
            have hfind := env_find?_termLabel henv.termsNodup htsMem
            rw [htsName] at hfind
            rw [hfind]
            have hlen0 : ts.args.length = 0 := by rw [htsLen, ← hlen]; rfl
            simp [Env.args, hlen0, htsName, htsRet, pure, Except.pure]
          · simp [eexprToSExpr, eexprToSExpr.eexprListToSExpr, htnLu]
      | cons a0 as =>
          have hargsInfo : ∀ k (hk : k < (a0 :: as).length),
              ∃ toksK treeK eeK snK,
                sexprMathTokens termName varName ((a0 :: as)[k]'hk) = some toksK ∧
                sexprMathTree termName varName ((a0 :: as)[k]'hk) = some treeK ∧
                (∀ t ∈ toksK, ValidPrintedMathTok t) ∧
                Derives (env.grammar (scope.map Var.name)) (lvl .max) toksK treeK ∧
                elabTree env scope treeK = .ok (eeK, snK) ∧
                eexprToSExpr (fun x => termIdx.lookup x) (fun x => varIdx.lookup x) eeK = some ((a0 :: as)[k]'hk) ∧
                ts.args.getD k ("", false) =
                  (snK, match decl.arguments[k]'(by omega) with | .bound _ => true | .regular _ _ => false) ∧
                (∀ bs, decl.arguments[k]'(by omega) = .bound bs →
                  ∃ vn, eeK = .var vn ∧ scope.any (fun v => v.name == vn && v.bound) = true) := by
            intro k hk
            have hk' : k < decl.arguments.length := by omega
            obtain ⟨snK, hsnK, hgetD⟩ := htsArgs k hk'
            cases hbk : decl.arguments[k]'hk' with
            | bound bs =>
                rw [hbk] at hgetD
                obtain ⟨v, hvEq, hvCtx⟩ := hbound k hk hk' bs hbk
                obtain ⟨vn, sn', hvn, hvnId, hsn', hlu, hvMem⟩ := hscope.varBiject v (.bound bs) hvCtx
                have hsnEq : sn' = snK := Option.some.inj (hsn'.symm.trans (by simpa [hbk] using hsnK))
                subst hsnEq
                have hvnScope : (scope.map Var.name).contains vn = true := by
                  rw [List.contains_iff_exists_mem_beq]
                  exact ⟨vn, List.mem_map_of_mem (f := Var.name) hvMem, beq_self_eq_true _⟩
                have hvnNotConst : env.isConst vn = false := env_isConst_of_isIdTok henv.constsNil hvnId
                have hfind : scope.find? (fun u => u.name == vn) = some ⟨vn, sn', true⟩ :=
                  list_find?_of_mem_nodup_key (f := Var.name) hscope.scopeNamesNodup hvMem
                refine ⟨[vn], .node "var" [.leaf "var" vn], .var vn, sn', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp [hvEq, sexprMathTokens, hvn]
                · simp [hvEq, sexprMathTree, hvn]
                · intro t ht; rw [List.mem_singleton.mp ht]; exact Or.inr (Or.inr hvnId)
                · exact Derives.node varProd (env_grammar_prodOf?_var henv.notasNil henv.infixesNil) _ _
                    (.tok "var" vn (by simp [Env.grammar])
                      (by dsimp [Env.grammar]; simp only [hvnScope, hvnNotConst, Bool.not_false, Bool.and_self]) .nil)
                · simp [elabTree, hfind]
                · simp [hvEq, eexprToSExpr, hlu]
                · simpa [hbk] using hgetD
                · intro _ _
                  refine ⟨vn, rfl, ?_⟩
                  rw [List.any_eq_true]
                  exact ⟨⟨vn, sn', true⟩, hvMem, by simp⟩
            | regular bs deps =>
                rw [hbk] at hgetD hsnK
                dsimp only [Binder.sort] at hsnK
                obtain ⟨toksK, treeK, eeK, sn', htk, htr, hsn', hvK, hderK, helK, hseK⟩ := ih k hk hk' bs deps hbk
                have hsnEq : sn' = snK := Option.some.inj (hsn'.symm.trans hsnK)
                subst hsnEq
                refine ⟨toksK, treeK, eeK, sn', htk, htr, hvK, hderK, helK, hseK, by simpa [hbk] using hgetD,
                  fun _ hbad => by cases hbad⟩
          -- Assemble the argument lists across `k = 0 .. (a0 :: as).length - 1`
          let argStep : (EExpr × String) × Nat → Except String EExpr := fun ((e, s'), i) => do
            let (s, bound) := ts.args.getD i ("", false)
            if bound then
              match e with
              | .var x =>
                  if scope.any (fun v => v.name == x && v.bound) && s' == s then pure e
                  else throw s!"{ts.name}: {x} is not a bound variable of sort {s}"
              | _ => throw s!"{ts.name}: an expression where a bound variable is wanted"
            else env.coerce e s' s
          have hbuild : ∀ (m : Nat) (hm : m ≤ (a0 :: as).length),
              let suf := (a0 :: as).drop m
              ∃ (toksS : List String) (treesS : List Tree) (esS : List (EExpr × String)) (eesS : List EExpr),
                sexprListMathTokens termName varName suf = some toksS ∧
                sexprListMathTree termName varName suf = some treesS ∧
                (∀ t ∈ toksS, ValidPrintedMathTok t) ∧
                DerivesItems (env.grammar (scope.map Var.name))
                  (List.replicate suf.length (.nt (lvl .max))) toksS treesS ∧
                elabTrees env scope treesS = .ok esS ∧
                esS.length = suf.length ∧
                (esS.zip (List.range' m suf.length)).mapM argStep = .ok eesS ∧
                eexprToSExpr.eexprListToSExpr (fun x => termIdx.lookup x) (fun x => varIdx.lookup x) eesS = some suf := by
            intro m hm
            have hrec : ∀ (d m : Nat) (hd : m + d = (a0 :: as).length),
                let suf := (a0 :: as).drop m
                ∃ (toksS : List String) (treesS : List Tree) (esS : List (EExpr × String)) (eesS : List EExpr),
                  sexprListMathTokens termName varName suf = some toksS ∧
                  sexprListMathTree termName varName suf = some treesS ∧
                  (∀ t ∈ toksS, ValidPrintedMathTok t) ∧
                  DerivesItems (env.grammar (scope.map Var.name))
                    (List.replicate suf.length (.nt (lvl .max))) toksS treesS ∧
                  elabTrees env scope treesS = .ok esS ∧
                  esS.length = suf.length ∧
                  (esS.zip (List.range' m suf.length)).mapM argStep = .ok eesS ∧
                  eexprToSExpr.eexprListToSExpr (fun x => termIdx.lookup x) (fun x => varIdx.lookup x) eesS = some suf := by
              intro d
              induction d with
              | zero =>
                  intro m hd
                  have hmEq : m = (a0 :: as).length := by omega
                  subst hmEq
                  simp only [List.drop_length, List.length_nil, List.replicate_zero, List.range'_zero, List.zip_nil_right]
                  exact ⟨[], [], [], [], rfl, rfl, by simp, .nil, rfl, rfl, rfl, rfl⟩
              | succ d ihd =>
                  intro m hd
                  have hlt : m < (a0 :: as).length := by omega
                  have hdrop : (a0 :: as).drop m = ((a0 :: as)[m]'hlt) :: (a0 :: as).drop (m + 1) :=
                    List.drop_eq_getElem_cons hlt
                  obtain ⟨toksM, treeM, eeM, snM, htkM, htrM, hvM, hderM, helM, hseM, hgetDM, hbndM⟩ :=
                    hargsInfo m hlt
                  obtain ⟨toksR, treesR, esR, eesR, htkR, htrR, hvR, hderR, helR, hlenR, hmapR, hseR⟩ :=
                    ihd (m + 1) (by omega)
                  refine ⟨toksM ++ toksR, treeM :: treesR, (eeM, snM) :: esR, eeM :: eesR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [hdrop]; simp only [sexprListMathTokens, htkM, htkR, bind, Option.bind, pure]
                  · rw [hdrop]; simp only [sexprListMathTree, htrM, htrR, bind, Option.bind, pure]
                  · intro t ht; exact (List.mem_append.mp ht).elim (hvM t) (hvR t)
                  · rw [hdrop, List.length_cons, List.replicate_succ]
                    exact .nt (lvl .max) hderM hderR
                  · simp [elabTrees, helM, helR, bind, Except.bind, pure, Except.pure]
                  · rw [hdrop, List.length_cons, List.length_cons, hlenR]
                  · rw [hdrop, List.length_cons, List.range'_succ, List.zip_cons_cons, List.mapM_cons]
                    have hstep1 : argStep ((eeM, snM), m) = .ok eeM := by
                      dsimp only [argStep]
                      rw [hgetDM]
                      cases hbm : decl.arguments[m]'(by omega) with
                      | bound bs =>
                          obtain ⟨vn, rfl, hany⟩ := hbndM bs hbm
                          simp [hany, pure, Except.pure]
                      | regular bs deps =>
                          simp [env_coerce_refl henv.coeNil]
                    simp only [hstep1, hmapR, bind, Except.bind, pure, Except.pure]
                  · rw [hdrop]; simp [eexprToSExpr.eexprListToSExpr, hseM, hseR]
            exact hrec ((a0 :: as).length - m) m (by omega)
          obtain ⟨toksA, treesA, esA, eesA, htkA, htrA, hvA, hderA, helA, hlenA, hmapA, hseA⟩ :=
            hbuild 0 (Nat.zero_le _)
          simp only [List.drop_zero, List.range'_eq_map_range, Nat.zero_add, List.map_id'] at htkA htrA hderA hlenA hmapA hseA
          have htsNonEmpty : ts.args.isEmpty = false := by
            cases hta : ts.args with
            | nil => rw [hta] at htsLen; simp at htsLen hlen; omega
            | cons _ _ => rfl
          have htp : termProd ts = { label := termLabel tn, lhs := lvl appPrec, rhs := .lit tn :: List.replicate (a0 :: as).length (.nt (lvl .max)) } := by
            simp only [termProd, htsNonEmpty, Bool.false_eq_true, ↓reduceIte, htsName]
            congr 2
            rw [List.map_const', htsLen, ← hlen]
          have hderApp : Derives (env.grammar (scope.map Var.name)) (lvl appPrec) (tn :: toksA)
              (.node (termLabel tn) treesA) := by
            have := Derives.node (termProd ts) htermProdOf (tn :: toksA) treesA
              (by rw [htp]; exact .lit tn hderA)
            simpa [htp] using this
          have hliftProdOf := (env_grammar_prodOf?_lift (sc := scope.map Var.name) henv.notasNil henv.infixesNil).1
          have hderLift : Derives (env.grammar (scope.map Var.name)) (lvl (.num 0)) (tn :: toksA)
              (.node (liftLabel (.num 0) appPrec) [.node (termLabel tn) treesA]) :=
            Derives.node (liftProd (.num 0) appPrec) hliftProdOf _ _
              (derivesItems_cast (DerivesItems.nt (lvl appPrec) hderApp .nil) (by simp))
          have hderParen : Derives (env.grammar (scope.map Var.name)) (lvl .max) ("(" :: tn :: toksA ++ [")"])
              (.node "paren" [.node (liftLabel (.num 0) appPrec) [.node (termLabel tn) treesA]]) :=
            Derives.node parenProd (env_grammar_prodOf?_paren henv.notasNil henv.infixesNil) _ _
              (derivesItems_cast (DerivesItems.lit "(" (.nt (lvl (.num 0)) hderLift (.lit ")" .nil))) (by simp))
          have helApp : elabTree env scope (.node (termLabel tn) treesA) = .ok (.app tn eesA, rsn) := by
            unfold elabTree
            simp only [termLabel_ne_var tn, Bool.false_eq_true, ↓reduceIte, helA,
              bind, Except.bind, pure, Except.pure, Env.elabNode, termLabel_ne_paren tn,
              env_isLift_termLabel_false henv.notasNil henv.infixesNil tn, Bool.or_false]
            have hfind := env_find?_termLabel henv.termsNodup htsMem
            rw [htsName] at hfind
            rw [hfind]
            have hlenEq : (esA.zip (List.range esA.length)).length = ts.args.length := by
              rw [List.length_zip, List.length_range, Nat.min_self, hlenA, hlen, ← htsLen]
            have hzipEq : esA.zip (List.range esA.length) = esA.zip (List.range (a0 :: as).length) := by
              rw [hlenA]
            have hargsOk : env.args scope ts (esA.zip (List.range esA.length)) = .ok eesA := by
              unfold Env.args
              rw [hlenEq]
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hzipEq]
              exact hmapA
            simp [hargsOk, htsName, htsRet]
          have hneVarLift : (liftLabel (.num 0) appPrec == "var") = false := by decide
          have hneVarParen : ("paren" == "var") = false := by decide
          have helParen : elabTree env scope
              (.node "paren" [.node (liftLabel (.num 0) appPrec) [.node (termLabel tn) treesA]]) =
              .ok (.app tn eesA, rsn) := by
            have helLift : elabTree env scope (.node (liftLabel (.num 0) appPrec) [.node (termLabel tn) treesA]) =
                .ok (.app tn eesA, rsn) := by
              unfold elabTree
              simp only [hneVarLift, Bool.false_eq_true, ↓reduceIte, elabTrees, helApp,
                bind, Except.bind, pure, Except.pure, Env.elabNode,
                env_isLift_0_app henv.notasNil henv.infixesNil, Bool.or_true]
            unfold elabTree
            simp only [hneVarParen, Bool.false_eq_true, ↓reduceIte, elabTrees, helLift,
              bind, Except.bind, pure, Except.pure, Env.elabNode, beq_self_eq_true, Bool.true_or]
          refine ⟨"(" :: tn :: toksA ++ [")"],
            .node "paren" [.node (liftLabel (.num 0) appPrec) [.node (termLabel tn) treesA]],
            .app tn eesA, rsn, ?_, ?_, hrsn, ?_, hderParen, helParen, ?_⟩
          · simp [sexprMathTokens, htn, htkA]
          · simp [sexprMathTree, htn, htrA]
          · intro t ht
            simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | ha | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htnId)
            · exact hvA t ha
            · exact Or.inr (Or.inl rfl)
          · simp [eexprToSExpr, htnLu, hseA]

/-- **Stage 2 Math Expression Round-Trip (`printSExprMath_elabMathExpr`):**
Every well-typed `SExpr` prints to an ASCII Stage 1 math token that elaborates via
`ElabMathExpr` back to an `EExpr` whose `eexprToSExpr` recovers the exact original `SExpr`. -/
theorem printSExprMath_elabMathExpr
    {env : Env} {sortSig : SortSignature} {termSig : TermSignature} {ctx : Context}
    {sortIdx termIdx varIdx : List (String × Nat)}
    {sortName termName varName : Nat → Option String} {scope : List Var}
    (henv : PrintMathEnvRel env sortSig termSig sortIdx termIdx sortName termName)
    (hscope : PrintScopeRel ctx sortName termName varName scope varIdx)
    {se : SExpr} {sort : Nat} (hty : SExprHasType termSig ctx se sort) :
    ∃ mathStr ee sn,
      printSExprMath termName varName se = some mathStr ∧
      sortName sort = some sn ∧
      IsAsciiString mathStr ∧
      isMathTokUtf8 mathStr = true ∧
      ElabMathExpr env scope mathStr ee sn ∧
      env.coerce ee sn sn = .ok ee ∧
      eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee = some se := by
  obtain ⟨toks, tree, ee, sn, htk, _, hsn, hvToks, hderMax, helMax, hse⟩ :=
    sexpr_stage2_roundTrip henv hscope hty
  obtain ⟨hasc, hmTok, rawToks, hlex, hmap⟩ := mathLexesTo_printedMath hvToks
  have hliftProdOf := (env_grammar_prodOf?_lift (sc := scope.map Var.name) henv.notasNil henv.infixesNil).2
  have hder0 : Derives (env.grammar (scope.map Var.name)) (lvl (.num 0)) toks
      (.node (liftLabel (.num 0) .max) [tree]) :=
    Derives.node (liftProd (.num 0) .max) hliftProdOf _ _
      (derivesItems_cast (DerivesItems.nt (lvl .max) hderMax .nil) (by simp))
  have hneVar : (liftLabel (.num 0) .max == "var") = false := by decide
  have hel0 : elabTree env scope (.node (liftLabel (.num 0) .max) [tree]) = .ok (ee, sn) := by
    unfold elabTree
    simp only [hneVar, Bool.false_eq_true, ↓reduceIte, elabTrees, helMax,
      bind, Except.bind, pure, Except.pure, Env.elabNode,
      env_isLift_0_max henv.notasNil henv.infixesNil, Bool.or_true]
  refine ⟨"$ " ++ joinSep " " toks ++ " $", ee, sn,
    by simp [printSExprMath, htk], hsn, hasc, hmTok, ?_, env_coerce_refl henv.coeNil ee sn, hse⟩
  exact ⟨rawToks, .node (liftLabel (.num 0) .max) [tree],
    by rw [henv.leftEq, henv.rightEq]; exact hlex, hmap.symm ▸ hder0, hel0⟩

/-- **Stage 2 Formula Round-Trip (`printSExprMath_elabFormula`):**
When the expression's sort is provable, the printed math token satisfies `ElabFormula`
and recovers the exact original `SExpr`. -/
theorem printSExprMath_elabFormula
    {env : Env} {sortSig : SortSignature} {termSig : TermSignature} {ctx : Context}
    {sortIdx termIdx varIdx : List (String × Nat)}
    {sortName termName varName : Nat → Option String} {scope : List Var}
    (henv : PrintMathEnvRel env sortSig termSig sortIdx termIdx sortName termName)
    (hscope : PrintScopeRel ctx sortName termName varName scope varIdx)
    {se : SExpr} {sort : Nat} {info : SortInfo}
    (hsort : sortSig sort = some info) (hprov : info.provable = true)
    (hty : SExprHasType termSig ctx se sort) :
    ∃ mathStr ee,
      printSExprMath termName varName se = some mathStr ∧
      IsAsciiString mathStr ∧
      isMathTokUtf8 mathStr = true ∧
      ElabFormula env scope mathStr ee ∧
      eexprToSExpr (fun k => termIdx.lookup k) (fun k => varIdx.lookup k) ee = some se := by
  obtain ⟨mathStr, ee, sn, hpm, hsn, hasc, hmTok, hel, _, hse⟩ :=
    printSExprMath_elabMathExpr henv hscope hty
  obtain ⟨sn', hsn', _, _, hmemS⟩ := henv.sortBiject sort info hsort
  have hsnEq : sn' = sn := Option.some.inj (hsn'.symm.trans hsn)
  subst hsnEq
  rw [hprov] at hmemS
  exact ⟨mathStr, ee, hpm, hasc, hmTok,
    ⟨ee, sn', hel, env_toProvable_refl henv.coeNil henv.sortsNodup hmemS ee⟩, hse⟩

end Mettapedia.Languages.MM0.SpecPrinterRoundTrip

end
