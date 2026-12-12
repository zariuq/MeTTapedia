module

public import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage2MathPrinter
public import Mettapedia.Languages.MM0.SpecParserSoundness

public meta import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage2MathPrinter
import all Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage2MathPrinter
public meta import Mettapedia.Languages.MM0.SpecParserSoundness
import all Mettapedia.Languages.MM0.SpecParserSoundness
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
# Whole-File Kernel `SpecificationEntry` Printer & End-to-End Round-Trip (Phase D.4, Layer 3)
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
open Mettapedia.Languages.MM0.SpecParserSoundness

/-! ## Section 3: Whole-File Kernel `SpecificationEntry` Printer & End-to-End Round-Trip -/

/-- Name table supplying concrete `.mm0` identifiers for sort, term/definition, and
axiom/theorem indices when printing a `List Kernel.SpecificationEntry`. -/
structure SpecNames where
  sortName : Nat → Option String
  termName : Nat → Option String
  thmName  : Nat → Option String

/-- Canonical formal binder variable name (`v_0`, `v_1`, ...). -/
def formalVarName (i : Nat) : String := "v_" ++ Nat.repr i

/-- Canonical definition dummy variable name (`d_0`, `d_1`, ...). -/
def dummyVarName (j : Nat) : String := "d_" ++ Nat.repr j

/-- Unified variable naming for a definition body with `nargs` formal parameters. -/
def defVarName (nargs k : Nat) : String :=
  if k < nargs then formalVarName k else dummyVarName (k - nargs)

/-- User-declared term name: valid MM0 identifier not colliding with printer-generated
`v_*` formal variables or `d_*` dummy variables. -/
def IsUserDeclName (s : String) : Prop :=
  isIdTok s = true ∧ s.toList.take 2 ≠ ['v', '_'] ∧ s.toList.take 2 ≠ ['d', '_']

/-- Computable sorted list serialization of a finite subset of `{0, ..., bound - 1}`. -/
def finsetToSortedList (bound : Nat) (s : Finset Nat) : List Nat :=
  (List.range bound).filter (· ∈ s)

/-- Print a single formal kernel `Binder` at position `idx` as a Stage 1 singleton `RawGroup`. -/
def binderToRawGroup (names : SpecNames) (idx : Nat) : Binder → Option RawGroup
  | .bound s => do
      let sn ← names.sortName s
      pure (.vars [⟨some (formalVarName idx), sn, true, [], false⟩])
  | .regular s deps => do
      let sn ← names.sortName s
      let depNames := (finsetToSortedList idx deps).map formalVarName
      pure (.vars [⟨some (formalVarName idx), sn, false, depNames, false⟩])

/-- Print a formal `Kernel.Context` starting at variable index `idx` into singleton binder groups. -/
def contextToRawGroupsFrom (names : SpecNames) : Nat → Context → Option (List RawGroup)
  | _, [] => some []
  | idx, b :: bs => do
      let g ← binderToRawGroup names idx b
      let gs ← contextToRawGroupsFrom names (idx + 1) bs
      pure (g :: gs)

/-- Print a formal `Kernel.Context` into Stage 1 binder groups. -/
def contextToRawGroups (names : SpecNames) (ctx : Context) : Option (List RawGroup) :=
  contextToRawGroupsFrom names 0 ctx

/-- Print definition dummy sort IDs starting at dummy index `j` into singleton dummy binder groups. -/
def dummiesToRawGroupsFrom (names : SpecNames) : Nat → List Nat → Option (List RawGroup)
  | _, [] => some []
  | j, s :: ds => do
      let sn ← names.sortName s
      let gs ← dummiesToRawGroupsFrom names (j + 1) ds
      pure (.vars [⟨some (dummyVarName j), sn, true, [], true⟩] :: gs)

/-- Print definition dummy sort IDs into Stage 1 dummy binder groups. -/
def dummiesToRawGroups (names : SpecNames) (dummies : List Nat) : Option (List RawGroup) :=
  dummiesToRawGroupsFrom names 0 dummies

/-- Print a single `Kernel.SpecificationEntry` into a Stage 1 `RawStmt`. -/
def entryToRawStmt (names : SpecNames) : SpecificationEntry → Option RawStmt
  | .sort sid info => do
      let sn ← names.sortName sid
      pure (.sort sn info.pure info.strict info.provable info.free)
  | .term tid decl => do
      let tn ← names.termName tid
      let gs ← contextToRawGroups names decl.arguments
      let rsn ← names.sortName decl.resultSort
      let rdeps := (finsetToSortedList decl.arguments.length decl.dependencies).map formalVarName
      pure (.term tn gs [.type rsn rdeps])
  | .definition tid decl none => do
      let tn ← names.termName tid
      let gs ← contextToRawGroups names decl.arguments
      let rsn ← names.sortName decl.resultSort
      let rdeps := (finsetToSortedList decl.arguments.length decl.dependencies).map formalVarName
      pure (.def_ tn gs [.type rsn rdeps] none)
  | .definition tid decl (some body) => do
      let tn ← names.termName tid
      let fgs ← contextToRawGroups names decl.arguments
      let dgs ← dummiesToRawGroups names body.dummies
      let rsn ← names.sortName decl.resultSort
      let rdeps := (finsetToSortedList decl.arguments.length decl.dependencies).map formalVarName
      let math ← printPretermMath names.termName
        (fun k => some (defVarName decl.arguments.length k)) body.expression
      pure (.def_ tn (fgs ++ dgs) [.type rsn rdeps] (some math))
  | .axiomDecl aid decl => do
      let an ← names.thmName aid
      let gs ← contextToRawGroups names decl.arguments
      let hms ← decl.hypotheses.mapM
        (printPretermMath names.termName (fun k => some (formalVarName k)))
      let cm ← printPretermMath names.termName (fun k => some (formalVarName k)) decl.conclusion
      pure (.axiom_ an gs (hms.map RawArrowItem.formula ++ [.formula cm]))
  | .theoremDecl tid decl => do
      let tn ← names.thmName tid
      let gs ← contextToRawGroups names decl.arguments
      let hms ← decl.hypotheses.mapM
        (printPretermMath names.termName (fun k => some (formalVarName k)))
      let cm ← printPretermMath names.termName (fun k => some (formalVarName k)) decl.conclusion
      pure (.theorem_ tn gs (hms.map RawArrowItem.formula ++ [.formula cm]))

/-- Print a whole `List Kernel.SpecificationEntry` to Stage 1 statements, prefixed by
`delimiter $ ( $ $ ) $;` so parenthesized math applications lex unambiguously. -/
def specEntriesToRawStmts (names : SpecNames) (entries : List SpecificationEntry) :
    Option (List RawStmt) := do
  let body ← entries.mapM (entryToRawStmt names)
  pure (.delimiter "$($" "$)$" :: body)

/-- Standalone whole-file concrete-syntax `.mm0` printer for `List Kernel.SpecificationEntry`. -/
def printSpecEntries (names : SpecNames) (entries : List SpecificationEntry) : Option String :=
  (specEntriesToRawStmts names entries).map printRawStmts

/-! ### Section 3a: Variable Naming, `finsetToSortedList`, `renameDummies`, and ASCII Helpers -/

private theorem nat_repr_all_digits (n : Nat) :
    ∀ c ∈ (Nat.repr n).toList, isAsciiDigit c = true := by
  cases n with
  | zero =>
      intro c hc
      change c ∈ ['0'] at hc
      rw [List.mem_singleton.mp hc]; decide
  | succ k =>
      obtain ⟨c0, cs, hdigs, hcPos, hcsDig⟩ :=
        toDigitsCore_pos_spec (k + 2) (k + 1) [] (by omega) (by omega) (by simp)
      have hlist : (Nat.repr (k + 1)).toList = c0 :: cs := by
        unfold Nat.repr Nat.toDigits; rw [String.toList_ofList]; exact hdigs
      rw [hlist]
      intro c hc
      rcases List.mem_cons.mp hc with rfl | htl
      · simp only [isAsciiPosDigit, Bool.and_eq_true, decide_eq_true_eq] at hcPos
        simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq]; omega
      · exact hcsDig c htl

theorem isIdTok_formalVarName (i : Nat) : isIdTok (formalVarName i) = true := by
  unfold isIdTok formalVarName
  rw [String.toList_append]
  have hv : "v_".toList = ['v', '_'] := rfl
  rw [hv, List.cons_append, List.cons_append, List.nil_append]
  have hne : ("v_" ++ Nat.repr i == "_") = false := by
    apply beq_false_of_ne; intro h
    have h1 := congrArg String.toList h
    simp [String.toList_append] at h1
  simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
  refine ⟨⟨by decide, by decide, fun c hc => ?_⟩, ?_⟩
  · simp [isAsciiIdentRest, nat_repr_all_digits i c hc]
  · intro h; rw [h] at hne; simp at hne

theorem isIdTok_dummyVarName (j : Nat) : isIdTok (dummyVarName j) = true := by
  unfold isIdTok dummyVarName
  rw [String.toList_append]
  have hd : "d_".toList = ['d', '_'] := rfl
  rw [hd, List.cons_append, List.cons_append, List.nil_append]
  have hne : ("d_" ++ Nat.repr j == "_") = false := by
    apply beq_false_of_ne; intro h
    have h1 := congrArg String.toList h
    simp [String.toList_append] at h1
  simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
  refine ⟨⟨by decide, by decide, fun c hc => ?_⟩, ?_⟩
  · simp [isAsciiIdentRest, nat_repr_all_digits j c hc]
  · intro h; rw [h] at hne; simp at hne

theorem formalVarName_injective {i j : Nat} (h : formalVarName i = formalVarName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [formalVarName, String.toList_append] at h1
  exact nat_repr_injective (String.ext_iff.mpr (List.append_cancel_left h1))

theorem dummyVarName_injective {i j : Nat} (h : dummyVarName i = dummyVarName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [dummyVarName, String.toList_append] at h1
  exact nat_repr_injective (String.ext_iff.mpr (List.append_cancel_left h1))

theorem formalVarName_ne_dummyVarName (i j : Nat) : formalVarName i ≠ dummyVarName j := by
  intro h
  have h1 := congrArg String.toList h
  simp [formalVarName, dummyVarName, String.toList_append] at h1

theorem isUserDeclName_ne_formal {s : String} (hs : IsUserDeclName s) (i : Nat) :
    s ≠ formalVarName i := by
  intro h; subst h
  apply hs.2.1
  simp [formalVarName, String.toList_append]

theorem isUserDeclName_ne_dummy {s : String} (hs : IsUserDeclName s) (j : Nat) :
    s ≠ dummyVarName j := by
  intro h; subst h
  apply hs.2.2
  simp [dummyVarName, String.toList_append]

private theorem mem_finsetToSortedList {bound : Nat} {s : Finset Nat} {x : Nat} :
    x ∈ finsetToSortedList bound s ↔ x < bound ∧ x ∈ s := by
  simp [finsetToSortedList]

private theorem resolveDeps_finsetToSortedList {bound : Nat} {s : Finset Nat}
    {varMap : List (String × Nat × Bool)}
    (hbound : ∀ x ∈ s, x < bound)
    (hlookup : ∀ x ∈ s, varMap.lookup (formalVarName x) = some (x, true)) :
    resolveDeps varMap ((finsetToSortedList bound s).map formalVarName) = some s := by
  have hfold : ∀ (xs : List Nat) (acc : Finset Nat),
      (∀ x ∈ xs, varMap.lookup (formalVarName x) = some (x, true)) →
      List.foldlM (m := Option) (fun acc d =>
        match varMap.lookup d with
        | some (idx, true) => some (insert idx acc)
        | _ => none) acc (xs.map formalVarName) = some (xs.foldl (fun a x => insert x a) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons x rest ih =>
        intro acc hx
        simp only [List.map_cons, List.foldlM_cons, hx x List.mem_cons_self, bind, Option.bind, List.foldl_cons]
        exact ih (insert x acc) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  have hmemFold : ∀ (xs : List Nat) (acc : Finset Nat) (y : Nat),
      y ∈ xs.foldl (fun a x => insert x a) acc ↔ y ∈ acc ∨ y ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc y; simp
    | cons x rest ih =>
        intro acc y
        simp only [List.foldl_cons, ih, Finset.mem_insert, List.mem_cons]
        tauto
  unfold resolveDeps
  refine (hfold (finsetToSortedList bound s) ∅ (fun x hx => hlookup x (mem_finsetToSortedList.mp hx).2)).trans ?_
  congr 1
  ext y
  simp only [hmemFold, Finset.notMem_empty, false_or, mem_finsetToSortedList]
  exact ⟨fun h => h.2, fun h => ⟨hbound y h, h⟩⟩

private theorem findIdx?_range' (start len k : Nat) (hk : k < len) :
    RuleModuleSpecSoundness.findIdx? (List.range' start len) (start + k) = some k := by
  induction len generalizing start k with
  | zero => omega
  | succ len ih =>
      rw [List.range'_succ, RuleModuleSpecSoundness.findIdx?]
      cases k with
      | zero => simp
      | succ k' =>
          have hne : (start == start + (k' + 1)) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hstep := ih (start + 1) k' (by omega)
          have heq : start + 1 + k' = start + (k' + 1) := by omega
          rw [heq] at hstep
          rw [hstep]; rfl

private theorem sexpr_vars_lt_of_hasType {sig : TermSignature} {ctx : Context} {se : SExpr} {sort : Nat}
    (hty : SExprHasType sig ctx se sort) :
    ∀ nargs ndummies, ctx.length = nargs + ndummies →
      se.renameDummies nargs (List.range' nargs ndummies) = some se.toPreterm := by
  induction hty with
  | @var i b hb =>
      intro nargs ndummies hlen
      have hilt : i < nargs + ndummies := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        omega
      unfold RuleModuleSpecSoundness.SExpr.renameDummies RuleModuleSpecSoundness.SExpr.toPreterm
      by_cases hlt : i < nargs
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hk : i - nargs < ndummies := by omega
        have hf := findIdx?_range' nargs ndummies (i - nargs) hk
        have heq : nargs + (i - nargs) = i := by omega
        rw [heq] at hf
        simp [hf, heq]
  | @app tid decl args htSig hlenArgs hbound hreg ih =>
      intro nargs ndummies hlen
      have hlist : ∀ (m : Nat) (hm : m ≤ args.length),
          RuleModuleSpecSoundness.SExpr.renameDummiesList nargs (List.range' nargs ndummies) (args.drop m) =
          some (RuleModuleSpecSoundness.SExpr.toPretermList (args.drop m)) := by
        intro m hm
        have hrec : ∀ (d m : Nat) (hd : m + d = args.length),
            RuleModuleSpecSoundness.SExpr.renameDummiesList nargs (List.range' nargs ndummies) (args.drop m) =
            some (RuleModuleSpecSoundness.SExpr.toPretermList (args.drop m)) := by
          intro d
          induction d with
          | zero =>
              intro m hd
              have hmEq : m = args.length := by omega
              subst hmEq
              simp [RuleModuleSpecSoundness.SExpr.renameDummiesList, RuleModuleSpecSoundness.SExpr.toPretermList]
          | succ d ihd =>
              intro m hd
              have hlt : m < args.length := by omega
              have hlt' : m < decl.arguments.length := by omega
              have hdrop : args.drop m = (args[m]'hlt) :: args.drop (m + 1) := List.drop_eq_getElem_cons hlt
              rw [hdrop]
              unfold RuleModuleSpecSoundness.SExpr.renameDummiesList RuleModuleSpecSoundness.SExpr.toPretermList
              have h1 : (args[m]'hlt).renameDummies nargs (List.range' nargs ndummies) = some (args[m]'hlt).toPreterm := by
                cases hbk : decl.arguments[m]'hlt' with
                | bound bs =>
                    obtain ⟨v, hvEq, hvCtx⟩ := hbound m hlt hlt' bs hbk
                    rw [hvEq]
                    have hvlt : v < nargs + ndummies := by
                      have := (List.getElem?_eq_some_iff.mp hvCtx).1; omega
                    unfold RuleModuleSpecSoundness.SExpr.renameDummies RuleModuleSpecSoundness.SExpr.toPreterm
                    by_cases hvlt' : v < nargs
                    · simp [hvlt']
                    · simp only [hvlt', ↓reduceIte]
                      have hk : v - nargs < ndummies := by omega
                      have hf := findIdx?_range' nargs ndummies (v - nargs) hk
                      have heq : nargs + (v - nargs) = v := by omega
                      rw [heq] at hf
                      simp [hf, heq]
                | regular bs deps =>
                    exact ih m hlt hlt' bs deps hbk nargs ndummies hlen
              rw [h1, ihd (m + 1) (by omega)]
        exact hrec (args.length - m) m (by omega)
      have h0 := hlist 0 (Nat.zero_le _)
      rw [List.drop_zero] at h0
      unfold RuleModuleSpecSoundness.SExpr.renameDummies RuleModuleSpecSoundness.SExpr.toPreterm
      rw [h0]

private theorem isAsciiString_of_validStage1Token_nonMath {t : String} (hv : ValidStage1Token t)
    (hmath : ∀ s, t = s → isMathTokUtf8 s = true → IsAsciiString s) : IsAsciiString t := by
  cases hv with
  | @delim b hb =>
      intro c hc
      have hlt : b.toNat < 128 := by clear c hc hmath; revert b hb; decide
      simp [bytesToRawString] at hc; subst hc
      have hvc : Nat.isValidChar b.toNat := Or.inl (by omega)
      simp only [Char.ofNat, hvc, ↓reduceDIte, Char.toNat]
      exact hlt
  | ident hs => exact isAsciiString_of_isIdTok hs
  | blank => intro c hc; simp at hc; subst hc; decide
  | zero => intro c hc; simp at hc; subst hc; decide
  | num hs =>
      intro c hc
      unfold isNumTok at hs
      cases hl : t.toList with
      | nil => simp [hl] at hs
      | cons c0 cs =>
          rw [hl] at hs hc
          simp only [Bool.and_eq_true, List.all_eq_true] at hs
          rcases List.mem_cons.mp hc with rfl | htl
          · exact (isAsciiPosDigit_byte hs.1).1
          · exact (isAsciiDigit_byte (hs.2 c htl)).1
  | math hs => exact hmath _ rfl hs

private theorem isAsciiString_printRawStmts {stmts : List RawStmt}
    (hv : ∀ s ∈ stmts, ValidRawStmt s)
    (hasc : ∀ s ∈ stmts, ∀ t ∈ rawStmtTokens s, isMathTokUtf8 t = true → IsAsciiString t) :
    IsAsciiString (printRawStmts stmts) := by
  apply isAsciiString_joinSep (fun c hc => by simp at hc; subst hc; decide)
  intro line hline
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hline
  apply isAsciiString_joinSep (fun c hc => by simp at hc; subst hc; decide)
  intro tok htok
  have hvt := (rawStmt_derives (hv s hs)).1 tok htok
  exact isAsciiString_of_validStage1Token_nonMath hvt (fun _ heq hm => by subst heq; exact hasc s hs tok htok hm)

private theorem isAsciiString_of_rawStmt_math {s : RawStmt} (hv : ValidRawStmt s)
    (hm : match s with
      | .def_ _ _ _ (some m) => IsAsciiString m
      | .axiom_ _ _ ar => ∀ m, .formula m ∈ ar → IsAsciiString m
      | .theorem_ _ _ ar => ∀ m, .formula m ∈ ar → IsAsciiString m
      | .delimiter l r => IsAsciiString l ∧ IsAsciiString r
      | _ => True)
    (hnoHyp : match s with
      | .axiom_ _ gs _ => ∀ g ∈ gs, match g with | .hyps _ _ => False | .vars _ => True
      | .theorem_ _ gs _ => ∀ g ∈ gs, match g with | .hyps _ _ => False | .vars _ => True
      | .prefix_ _ _ _ | .infix_ _ _ _ _ | .coercion _ _ _ | .notation _ _ _ _ _ _ _ => False
      | _ => True) :
    ∀ t ∈ rawStmtTokens s, isMathTokUtf8 t = true → IsAsciiString t := by
  have notMath_of_nonMath : ∀ t, ValidStage1Token t →
      (t.toList.head? ≠ some '$') → isMathTokUtf8 t = true → IsAsciiString t := by
    intro t _ hne hmt
    unfold isMathTokUtf8 at hmt
    cases hl : t.toList with
    | nil => simp [hl] at hmt
    | cons c0 cs =>
        rw [hl] at hmt hne
        simp only [Bool.and_eq_true, beq_iff_eq] at hmt
        exact absurd (congrArg some hmt.1.1.1) hne
  have isId_ne_dollar : ∀ x, isIdTok x = true → x.toList.head? ≠ some '$' := by
    intro x hx hEq
    unfold isIdTok at hx
    cases hl : x.toList with
    | nil => simp [hl] at hx
    | cons c0 cs =>
        rw [hl] at hx hEq
        have hc0 : c0 = '$' := Option.some.inj hEq
        subst hc0; simp [isAsciiIdentStart] at hx
  have delim_ne_dollar : ∀ b : UInt8, isSingleDelimByte b = true → (bytesToRawString [b]).toList.head? ≠ some '$' := by
    intro b hb
    have hne : b ≠ 0x24 := by clear s hv hm hnoHyp notMath_of_nonMath isId_ne_dollar; revert b hb; decide
    have hlt : b.toNat < 128 := by clear s hv hm hnoHyp notMath_of_nonMath isId_ne_dollar hne; revert b hb; decide
    simp only [bytesToRawString, String.toList_ofList, List.map_singleton, List.head?_cons, ne_eq, Option.some.injEq]
    intro heq
    have h1 := congrArg Char.toNat heq
    have hvc : Nat.isValidChar b.toNat := Or.inl (by omega)
    simp only [Char.ofNat, hvc, ↓reduceDIte, Char.toNat] at h1
    apply hne
    exact UInt8.ext_iff.mpr (by change b.toNat = 36; exact h1)
  have htypNoDollar : ∀ s0 d0, isIdTok s0 = true → (∀ d ∈ d0, isIdTok d = true) →
      ∀ t ∈ typTokens s0 d0, t.toList.head? ≠ some '$' := by
    intro s0 d0 hs0 hd0 t ht
    rcases List.mem_cons.mp ht with rfl | htl
    · exact isId_ne_dollar t hs0
    · exact isId_ne_dollar t (hd0 t htl)
  have harrowNoDollar : ∀ ar, ValidArrow ar → ∀ t ∈ arrowTokens ar, t.toList.head? ≠ some '$' := by
    intro ar har
    induction har with
    | last hs0 hd0 => exact htypNoDollar _ _ hs0 hd0
    | @more s0 d0 rest hs0 hd0 hr ih =>
        cases rest with
        | nil => cases hr
        | cons r0 rs =>
            intro t ht
            simp only [arrowTokens, List.mem_append, List.mem_cons] at ht
            rcases ht with h1 | rfl | h2
            · exact htypNoDollar _ _ hs0 hd0 t h1
            · exact delim_ne_dollar 0x3E (by decide)
            · exact ih t h2
  have htbNoDollar : ∀ gs, (∀ g ∈ gs, ValidTBinderGroup g) →
      ∀ t ∈ tbindersTokens gs, t.toList.head? ≠ some '$' := by
    intro gs hgs
    induction gs with
    | nil => intro t ht; simp [tbindersTokens] at ht
    | cons g rest ih =>
        intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · have hg := hgs g List.mem_cons_self
          cases g with
          | hyps _ _ => exact False.elim hg
          | vars bs =>
              cases bs with
              | nil => exact False.elim hg
              | cons b br =>
                  obtain ⟨hs0, hd0, _, hnames⟩ := hg
                  cases hbd : b.bound with
                  | true =>
                      simp only [hbd, ↓reduceIte] at hnames
                      simp only [tbinderGroupTokens, hbd, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1
                      rcases h1 with ((rfl | hi) | rfl | hty) | rfl
                      · exact delim_ne_dollar 0x7B (by decide)
                      · obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hi
                        obtain ⟨nm, heq, hid⟩ := hnames x hx
                        rw [heq] at hxn; have htEq := Option.some.inj hxn; subst htEq; exact isId_ne_dollar nm hid
                      · exact delim_ne_dollar 0x3A (by decide)
                      · exact htypNoDollar _ _ hs0 hd0 t hty
                      · exact delim_ne_dollar 0x7D (by decide)
                  | false =>
                      simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hnames
                      simp only [tbinderGroupTokens, hbd, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1
                      rcases h1 with ((rfl | hb) | rfl | hty) | rfl
                      · exact delim_ne_dollar 0x28 (by decide)
                      · have hbids : ∀ xs : List (Option String),
                            (∀ x ∈ xs, ∀ nm, x = some nm → isIdTok nm = true) →
                            ∀ u ∈ bidsTokens xs, u.toList.head? ≠ some '$' := by
                          intro xs hxs
                          induction xs with
                          | nil => intro u hu; simp [bidsTokens] at hu
                          | cons x xr ihx =>
                              intro u hu
                              cases x with
                              | none =>
                                  rcases List.mem_cons.mp hu with rfl | htl
                                  · decide
                                  · exact ihx (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) u htl
                              | some nm =>
                                  rcases List.mem_cons.mp hu with rfl | htl
                                  · exact isId_ne_dollar u (hxs (some u) List.mem_cons_self u rfl)
                                  · exact ihx (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) u htl
                        exact hbids ((b :: br).map RawBinder.name) (fun x hx nm heq => by
                          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hnames y hy nm heq) t hb
                      · exact delim_ne_dollar 0x3A (by decide)
                      · exact htypNoDollar _ _ hs0 hd0 t hty
                      · exact delim_ne_dollar 0x29 (by decide)
        · exact ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx)) t h2
  have hdbNoDollar : ∀ gs, (∀ g ∈ gs, ValidDBinderGroup g) →
      ∀ t ∈ dbindersTokens gs, t.toList.head? ≠ some '$' := by
    intro gs hgs
    induction gs with
    | nil => intro t ht; simp [dbindersTokens] at ht
    | cons g rest ih =>
        intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · have hg := hgs g List.mem_cons_self
          cases g with
          | hyps _ _ => exact False.elim hg
          | vars bs =>
              cases bs with
              | nil => exact False.elim hg
              | cons b br =>
                  obtain ⟨hs0, hd0, _, hnames⟩ := hg
                  have hdum : ∀ xs : List (Option String × Bool),
                      (∀ p ∈ xs, match p.1 with | some nm => isIdTok nm = true | none => p.2 = false) →
                      ∀ u ∈ dummyIdsTokens xs, u.toList.head? ≠ some '$' := by
                    intro xs hxs
                    induction xs with
                    | nil => intro u hu; simp [dummyIdsTokens] at hu
                    | cons p pr ihp =>
                        rcases p with ⟨onm, dum⟩
                        have hp := hxs (onm, dum) List.mem_cons_self
                        intro u hu
                        cases onm with
                        | none =>
                            dsimp only at hp; subst hp
                            rcases List.mem_cons.mp hu with rfl | htl
                            · decide
                            · exact ihp (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) u htl
                        | some nm =>
                            dsimp only at hp
                            cases dum with
                            | false =>
                                rcases List.mem_cons.mp hu with rfl | htl
                                · exact isId_ne_dollar u hp
                                · exact ihp (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) u htl
                            | true =>
                                rcases List.mem_cons.mp hu with rfl | htl
                                · exact delim_ne_dollar 0x2E (by decide)
                                · rcases List.mem_cons.mp htl with rfl | htl2
                                  · exact isId_ne_dollar u hp
                                  · exact ihp (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) u htl2
                  cases hbd : b.bound with
                  | true =>
                      simp only [dbinderGroupTokens, hbd, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1
                      rcases h1 with ((rfl | hd) | rfl | hty) | rfl
                      · exact delim_ne_dollar 0x7B (by decide)
                      · exact hdum _ (fun p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hnames x hx) t hd
                      · exact delim_ne_dollar 0x3A (by decide)
                      · exact htypNoDollar _ _ hs0 hd0 t hty
                      · exact delim_ne_dollar 0x7D (by decide)
                  | false =>
                      simp only [dbinderGroupTokens, hbd, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1
                      rcases h1 with ((rfl | hd) | rfl | hty) | rfl
                      · exact delim_ne_dollar 0x28 (by decide)
                      · exact hdum _ (fun p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hnames x hx) t hd
                      · exact delim_ne_dollar 0x3A (by decide)
                      · exact htypNoDollar _ _ hs0 hd0 t hty
                      · exact delim_ne_dollar 0x29 (by decide)
        · exact ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx)) t h2
  have hfbNoDollar : ∀ gs, (∀ g ∈ gs, ValidFBinderGroup g) →
      (∀ g ∈ gs, match g with | .hyps _ _ => False | .vars _ => True) →
      ∀ t ∈ fbindersTokens gs, t.toList.head? ≠ some '$' := by
    intro gs hgs hnh
    have heq : fbindersTokens gs = tbindersTokens gs := by
      induction gs with
      | nil => rfl
      | cons g rest ih =>
          have h1 := hnh g List.mem_cons_self
          cases g with
          | hyps _ _ => exact False.elim h1
          | vars bs =>
              cases bs with
              | nil => exact False.elim (hgs (.vars []) List.mem_cons_self)
              | cons b br =>
                  have hfg : fbinderGroupTokens (.vars (b :: br)) = tbinderGroupTokens (.vars (b :: br)) := rfl
                  rw [fbindersTokens, tbindersTokens, hfg,
                    ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
                       (fun x hx => hnh x (List.mem_cons_of_mem _ hx))]
    rw [heq]
    exact htbNoDollar gs (fun g hg => by
      have h1 := hnh g hg; have h2 := hgs g hg
      cases g with | hyps _ _ => exact False.elim h1 | vars _ => exact h2)
  have hfarrowAsc : ∀ ar, ValidFArrow ar → (∀ m, .formula m ∈ ar → IsAsciiString m) →
      ∀ t ∈ farrowTokens ar, isMathTokUtf8 t = true → IsAsciiString t := by
    intro ar har hma
    induction har with
    | last hm' =>
        intro t ht _
        rw [List.mem_singleton.mp ht]
        exact hma _ List.mem_cons_self
    | @type s0 d0 rest hs0 hd0 hr ih =>
        intro t ht hmt
        simp only [farrowTokens, List.mem_append, List.mem_cons] at ht
        rcases ht with h1 | rfl | h2
        · exact notMath_of_nonMath t ((typ_derives hs0 hd0).1 t h1) (htypNoDollar _ _ hs0 hd0 t h1) hmt
        · exact notMath_of_nonMath ">" (validTok_delim_str (b := 0x3E) rfl (by decide)) (delim_ne_dollar 0x3E (by decide)) hmt
        · exact ih (fun m hm' => hma m (List.mem_cons_of_mem _ hm')) t h2 hmt
    | @hyp m0 rest hm0 hr ih =>
        cases rest with
        | nil => cases hr
        | cons r0 rs =>
            intro t ht hmt
            simp only [farrowTokens, List.mem_cons] at ht
            rcases ht with rfl | rfl | h2
            · exact hma t List.mem_cons_self
            · exact notMath_of_nonMath ">" (validTok_delim_str (b := 0x3E) rfl (by decide)) (delim_ne_dollar 0x3E (by decide)) hmt
            · exact ih (fun m hm' => hma m (List.mem_cons_of_mem _ hm')) t h2 hmt
  cases s with
  | sort name p s0 pr f =>
      have hnm : isIdTok name = true := hv
      intro t ht hmt
      simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (((h1 | h2) | h3) | h4) | (rfl | rfl | rfl)
      · cases p <;> simp at h1; subst h1; exact notMath_of_nonMath _ (.ident (by decide)) (by decide) hmt
      · cases s0 <;> simp at h2; subst h2; exact notMath_of_nonMath _ (.ident (by decide)) (by decide) hmt
      · cases pr <;> simp at h3; subst h3; exact notMath_of_nonMath _ (.ident (by decide)) (by decide) hmt
      · cases f <;> simp at h4; subst h4; exact notMath_of_nonMath _ (.ident (by decide)) (by decide) hmt
      · exact notMath_of_nonMath _ (.ident (by decide)) (by decide) hmt
      · exact notMath_of_nonMath _ (.ident hnm) (isId_ne_dollar t hnm) hmt
      · exact notMath_of_nonMath _ (validTok_delim_str (b := 0x3B) rfl (by decide)) (delim_ne_dollar 0x3B (by decide)) hmt
  | term name gs ar =>
      obtain ⟨hnm, hgs, har⟩ := hv
      intro t ht hmt
      have hvt := (rawStmt_derives (s := .term name gs ar) ⟨hnm, hgs, har⟩).1 t ht
      simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
      · exact notMath_of_nonMath _ hvt (by decide) hmt
      · exact notMath_of_nonMath _ hvt (isId_ne_dollar t hnm) hmt
      · exact notMath_of_nonMath _ hvt (htbNoDollar gs hgs t hg) hmt
      · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3A (by decide)) hmt
      · exact notMath_of_nonMath _ hvt (harrowNoDollar ar har t ha) hmt
      · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3B (by decide)) hmt
  | def_ name gs ar val =>
      cases val with
      | none =>
          obtain ⟨hnm, hgs, har⟩ := hv
          intro t ht hmt
          have hvt := (rawStmt_derives (s := .def_ name gs ar none) ⟨hnm, hgs, har⟩).1 t ht
          simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
          · exact notMath_of_nonMath _ hvt (by decide) hmt
          · exact notMath_of_nonMath _ hvt (isId_ne_dollar t hnm) hmt
          · exact notMath_of_nonMath _ hvt (hdbNoDollar gs hgs t hg) hmt
          · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3A (by decide)) hmt
          · exact notMath_of_nonMath _ hvt (harrowNoDollar ar har t ha) hmt
          · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3B (by decide)) hmt
      | some m =>
          obtain ⟨hnm, hgs, har, hmTok⟩ := hv
          intro t ht hmt
          have hvt := (rawStmt_derives (s := .def_ name gs ar (some m)) ⟨hnm, hgs, har, hmTok⟩).1 t ht
          simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl | rfl | rfl
          · exact notMath_of_nonMath _ hvt (by decide) hmt
          · exact notMath_of_nonMath _ hvt (isId_ne_dollar t hnm) hmt
          · exact notMath_of_nonMath _ hvt (hdbNoDollar gs hgs t hg) hmt
          · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3A (by decide)) hmt
          · exact notMath_of_nonMath _ hvt (harrowNoDollar ar har t ha) hmt
          · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3D (by decide)) hmt
          · exact hm
          · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3B (by decide)) hmt
  | axiom_ name gs ar =>
      obtain ⟨hnm, hgs, har⟩ := hv
      intro t ht hmt
      have hvt := (rawStmt_derives (s := .axiom_ name gs ar) ⟨hnm, hgs, har⟩).1 t ht
      simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
      · exact notMath_of_nonMath _ hvt (by decide) hmt
      · exact notMath_of_nonMath _ hvt (isId_ne_dollar t hnm) hmt
      · exact notMath_of_nonMath _ hvt (hfbNoDollar gs hgs hnoHyp t hg) hmt
      · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3A (by decide)) hmt
      · exact hfarrowAsc ar har hm t ha hmt
      · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3B (by decide)) hmt
  | theorem_ name gs ar =>
      obtain ⟨hnm, hgs, har⟩ := hv
      intro t ht hmt
      have hvt := (rawStmt_derives (s := .theorem_ name gs ar) ⟨hnm, hgs, har⟩).1 t ht
      simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
      · exact notMath_of_nonMath _ hvt (by decide) hmt
      · exact notMath_of_nonMath _ hvt (isId_ne_dollar t hnm) hmt
      · exact notMath_of_nonMath _ hvt (hfbNoDollar gs hgs hnoHyp t hg) hmt
      · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3A (by decide)) hmt
      · exact hfarrowAsc ar har hm t ha hmt
      · exact notMath_of_nonMath _ hvt (delim_ne_dollar 0x3B (by decide)) hmt
  | delimiter l r =>
      intro t ht hmt
      simp only [rawStmtTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact notMath_of_nonMath _ (.ident (by decide)) (by decide) hmt
      · exact hm.1
      · exact hm.2
      · exact notMath_of_nonMath _ (validTok_delim_str (b := 0x3B) rfl (by decide)) (delim_ne_dollar 0x3B (by decide)) hmt
  | prefix_ _ _ _ | infix_ _ _ _ _ | coercion _ _ _ | «notation» _ _ _ _ _ _ _ =>
      exact False.elim hnoHyp
  | input_ _ | output_ _ => exact False.elim hv

/-! ### Section 3b: Honest Well-Formedness Predicate `PrintSpecWF` & Binder Elaboration -/

/-- Well-formedness of a formal `Kernel.Context` against a `SortSignature`:
every binder's sort is declared, and every regular binder's dependencies refer to
strictly preceding bound binders. -/
def ContextWF (sortSig : SortSignature) (ctx : Context) : Prop :=
  ∀ i (hi : i < ctx.length),
    (∃ info, sortSig (ctx[i]'hi).sort = some info) ∧
    (∀ s deps, ctx[i]'hi = .regular s deps →
      ∀ d ∈ deps, ∃ (hd : d < i) (bs : Nat), ctx[d]'(Nat.lt_trans hd hi) = .bound bs)

/-- Well-formedness of a return dependency finset against a formal `Kernel.Context`:
every dependency index refers to a bound variable in `ctx`. -/
def DepsWF (ctx : Context) (deps : Finset Nat) : Prop :=
  ∀ d ∈ deps, ∃ (hd : d < ctx.length) (bs : Nat), ctx[d]'hd = .bound bs

/-- Inductive specification well-formedness predicate matching MM0's concrete syntax and kernel rules. -/
inductive PrintSpecWFAt (names : SpecNames) :
    Nat → Nat → Nat → SortSignature → TermSignature →
    List String → List String → List String →
    List SpecificationEntry → Prop where
  | nil {ns nt nth sortSig termSig sNames tNames thmNames} :
      PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames []
  | sort {ns nt nth sortSig termSig sNames tNames thmNames info sn rest}
      (hname : names.sortName ns = some sn)
      (hid : isIdTok sn = true)
      (hfresh : sn ∉ sNames)
      (hrest : PrintSpecWFAt names (ns + 1) nt nth
        (fun i => if i = ns then some info else sortSig i) termSig
        (sNames ++ [sn]) tNames thmNames rest) :
      PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames
        (.sort ns info :: rest)
  | term {ns nt nth sortSig termSig sNames tNames thmNames decl tn rinfo rest}
      (hname : names.termName nt = some tn)
      (huser : IsUserDeclName tn)
      (hfresh : tn ∉ tNames)
      (hctx : ContextWF sortSig decl.arguments)
      (hret : sortSig decl.resultSort = some rinfo)
      (hdeps : DepsWF decl.arguments decl.dependencies)
      (hrest : PrintSpecWFAt names ns (nt + 1) nth
        sortSig (fun i => if i = nt then some decl else termSig i)
        sNames (tNames ++ [tn]) thmNames rest) :
      PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames
        (.term nt decl :: rest)
  | defAbstract {ns nt nth sortSig termSig sNames tNames thmNames decl tn rinfo rest}
      (hname : names.termName nt = some tn)
      (huser : IsUserDeclName tn)
      (hfresh : tn ∉ tNames)
      (hctx : ContextWF sortSig decl.arguments)
      (hret : sortSig decl.resultSort = some rinfo)
      (hdeps : DepsWF decl.arguments decl.dependencies)
      (hrest : PrintSpecWFAt names ns (nt + 1) nth
        sortSig (fun i => if i = nt then some decl else termSig i)
        sNames (tNames ++ [tn]) thmNames rest) :
      PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames
        (.definition nt decl none :: rest)
  | defValue {ns nt nth sortSig termSig sNames tNames thmNames decl body tn rinfo rest}
      (hname : names.termName nt = some tn)
      (huser : IsUserDeclName tn)
      (hfresh : tn ∉ tNames)
      (hctx : ContextWF sortSig decl.arguments)
      (hret : sortSig decl.resultSort = some rinfo)
      (hdeps : DepsWF decl.arguments decl.dependencies)
      (hdumSorts : ∀ ds ∈ body.dummies, ∃ info, sortSig ds = some info)
      (hbodyTy : Preterm.HasType termSig (decl.arguments ++ body.dummies.map Binder.bound)
        body.expression [] decl.resultSort)
      (hbodyDums : ∀ se, pretermToSExpr? body.expression = some se →
        firstOccDummies decl.arguments.length se = List.range' decl.arguments.length body.dummies.length)
      (hrest : PrintSpecWFAt names ns (nt + 1) nth
        sortSig (fun i => if i = nt then some decl else termSig i)
        sNames (tNames ++ [tn]) thmNames rest) :
      PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames
        (.definition nt decl (some body) :: rest)
  | axiomDecl {ns nt nth sortSig termSig sNames tNames thmNames decl an rest}
      (hname : names.thmName nth = some an)
      (hid : isIdTok an = true)
      (hfresh : an ∉ thmNames)
      (hctx : ContextWF sortSig decl.arguments)
      (hhyps : ∀ h ∈ decl.hypotheses, ∃ s info, sortSig s = some info ∧ info.provable = true ∧
        Preterm.HasType termSig decl.arguments h [] s)
      (hconcl : ∃ s info, sortSig s = some info ∧ info.provable = true ∧
        Preterm.HasType termSig decl.arguments decl.conclusion [] s)
      (hrest : PrintSpecWFAt names ns nt (nth + 1)
        sortSig termSig sNames tNames (thmNames ++ [an]) rest) :
      PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames
        (.axiomDecl nth decl :: rest)
  | theoremDecl {ns nt nth sortSig termSig sNames tNames thmNames decl tn rest}
      (hname : names.thmName nth = some tn)
      (hid : isIdTok tn = true)
      (hfresh : tn ∉ thmNames)
      (hctx : ContextWF sortSig decl.arguments)
      (hhyps : ∀ h ∈ decl.hypotheses, ∃ s info, sortSig s = some info ∧ info.provable = true ∧
        Preterm.HasType termSig decl.arguments h [] s)
      (hconcl : ∃ s info, sortSig s = some info ∧ info.provable = true ∧
        Preterm.HasType termSig decl.arguments decl.conclusion [] s)
      (hrest : PrintSpecWFAt names ns nt (nth + 1)
        sortSig termSig sNames tNames (thmNames ++ [tn]) rest) :
      PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames
        (.theoremDecl nth decl :: rest)

/-- Whole-file well-formedness precondition for `printSpecEntries` round-trip. -/
def PrintSpecWF (names : SpecNames) (entries : List SpecificationEntry) : Prop :=
  (∀ tid tn, names.termName tid = some tn → IsUserDeclName tn) ∧
  PrintSpecWFAt names 0 0 0 (fun _ => none) (fun _ => none) [] [] [] entries

private theorem list_lookup_append_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} (h : k ∉ xs.map Prod.fst) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, List.lookup_cons, beq_false_of_ne h.1]
      exact ih h.2

private theorem list_lookup_append_of_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) :
    (xs ++ ys).lookup k = some v := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.cons_append, List.lookup_cons] at h ⊢
      cases hka : (k == a) with
      | true => rw [hka] at h; exact h
      | false => rw [hka] at h; exact ih h

/-- Helper: building formal binder groups + elaborating them via `elabVarBinders.go`. -/
private theorem elabVarBinders_printed_core
    {names : SpecNames} {sortSig : SortSignature} {sortIdx : List (String × Nat)}
    (hsort : ∀ sid info, sortSig sid = some info →
      ∃ sn, names.sortName sid = some sn ∧ isIdTok sn = true ∧ sortIdx.lookup sn = some sid)
    (allowDummy : Bool) (ctx : Context) (dummies : List Nat)
    (hdumAllowed : allowDummy = false → dummies = [])
    (hctx : ContextWF sortSig ctx)
    (hdums : ∀ ds ∈ dummies, ∃ info, sortSig ds = some info) :
    ∃ fgs dgs bout,
      contextToRawGroups names ctx = some fgs ∧
      dummiesToRawGroups names dummies = some dgs ∧
      (∀ g ∈ fgs, ValidTBinderGroup g) ∧
      (∀ g ∈ fgs ++ dgs, ValidDBinderGroup g) ∧
      (∀ g ∈ fgs, ValidFBinderGroup g ∧ match g with | .hyps _ _ => False | .vars _ => True) ∧
      elabVarBinders allowDummy sortIdx (fgs ++ dgs) 0 = some bout ∧
      bout.formalCtx = ctx ∧
      bout.hypGroups = [] ∧
      bout.argSigs.length = ctx.length ∧
      (∀ k (hk : k < ctx.length),
        ∃ sn, names.sortName (ctx[k]'hk).sort = some sn ∧
          bout.argSigs.getD k ("", false) =
            (sn, match ctx[k]'hk with | .bound _ => true | .regular _ _ => false)) ∧
      (bout.mathScope.map Var.name).Nodup ∧
      (∀ k (hk : k < ctx.length),
        ∃ sn, names.sortName (ctx[k]'hk).sort = some sn ∧
          bout.varIdx.lookup (formalVarName k) = some k ∧
          (⟨formalVarName k, sn, match ctx[k]'hk with | .bound _ => true | .regular _ _ => false⟩ : Var) ∈ bout.mathScope) ∧
      (∀ j (hj : j < dummies.length),
        ∃ sn, names.sortName (dummies[j]'hj) = some sn ∧
          bout.varIdx.lookup (dummyVarName j) = some (ctx.length + j) ∧
          bout.dummySorts.lookup (ctx.length + j) = some (dummies[j]'hj) ∧
          (⟨dummyVarName j, sn, true⟩ : Var) ∈ bout.mathScope) ∧
      (∀ v ∈ bout.mathScope, (∃ i < ctx.length, v.name = formalVarName i) ∨
        (∃ j < dummies.length, v.name = dummyVarName j)) ∧
      (∀ k (hk : k < ctx.length),
        (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)).lookup (formalVarName k) =
          some (k, match ctx[k]'hk with | .bound _ => true | .regular _ _ => false)) := by
  -- Step 1: Build `fgs` and step `elabVarBinders.go` across all formal binders
  have hformal : ∀ (m : Nat) (hm : m ≤ ctx.length),
      let pref := ctx.take m
      let suf := ctx.drop m
      ∃ fgsSuf,
        contextToRawGroupsFrom names m suf = some fgsSuf ∧
        (∀ g ∈ fgsSuf, ValidTBinderGroup g ∧ ValidDBinderGroup g ∧ ValidFBinderGroup g ∧
          match g with | .hyps _ _ => False | .vars _ => True) ∧
        ∀ (aSigs : List (String × Bool)) (fMap : List (String × Nat × Bool))
          (tailGroups : List RawGroup) (dVars : List (Option String × String)),
          aSigs.length = m →
          (∀ k (hk : k < m),
            ∃ sn, names.sortName (ctx[k]'(by omega)).sort = some sn ∧
              aSigs[k]? = some (sn, match ctx[k]'(by omega) with | .bound _ => true | .regular _ _ => false)) →
          fMap = (List.range m).map (fun k =>
            (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) →
          ∃ aSigsEnd fMapEnd,
            aSigsEnd.length = ctx.length ∧
            (∀ k (hk : k < ctx.length),
              ∃ sn, names.sortName (ctx[k]'hk).sort = some sn ∧
                aSigsEnd[k]? = some (sn, match ctx[k]'hk with | .bound _ => true | .regular _ _ => false)) ∧
            fMapEnd = (List.range ctx.length).map (fun k =>
              (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) ∧
            elabVarBinders.go allowDummy sortIdx 0 (fgsSuf ++ tailGroups) false pref aSigs fMap dVars [] =
              elabVarBinders.go allowDummy sortIdx 0 tailGroups false ctx aSigsEnd fMapEnd dVars [] := by
    intro m hm
    have hrec : ∀ (d m : Nat) (hd : m + d = ctx.length),
        let pref := ctx.take m
        let suf := ctx.drop m
        ∃ fgsSuf,
          contextToRawGroupsFrom names m suf = some fgsSuf ∧
          (∀ g ∈ fgsSuf, ValidTBinderGroup g ∧ ValidDBinderGroup g ∧ ValidFBinderGroup g ∧
            match g with | .hyps _ _ => False | .vars _ => True) ∧
          ∀ (aSigs : List (String × Bool)) (fMap : List (String × Nat × Bool))
            (tailGroups : List RawGroup) (dVars : List (Option String × String)),
            aSigs.length = m →
            (∀ k (hk : k < m),
              ∃ sn, names.sortName (ctx[k]'(by omega)).sort = some sn ∧
                aSigs[k]? = some (sn, match ctx[k]'(by omega) with | .bound _ => true | .regular _ _ => false)) →
            fMap = (List.range m).map (fun k =>
              (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) →
            ∃ aSigsEnd fMapEnd,
              aSigsEnd.length = ctx.length ∧
              (∀ k (hk : k < ctx.length),
                ∃ sn, names.sortName (ctx[k]'hk).sort = some sn ∧
                  aSigsEnd[k]? = some (sn, match ctx[k]'hk with | .bound _ => true | .regular _ _ => false)) ∧
              fMapEnd = (List.range ctx.length).map (fun k =>
                (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) ∧
              elabVarBinders.go allowDummy sortIdx 0 (fgsSuf ++ tailGroups) false pref aSigs fMap dVars [] =
                elabVarBinders.go allowDummy sortIdx 0 tailGroups false ctx aSigsEnd fMapEnd dVars [] := by
      intro d
      induction d with
      | zero =>
          intro m hd
          have hmEq : m = ctx.length := by omega
          subst hmEq
          refine ⟨[], by simp [contextToRawGroupsFrom], by simp, ?_⟩
          intro aSigs fMap tailGroups dVars hlen haSigs hfMap
          exact ⟨aSigs, fMap, hlen, haSigs, hfMap, by simp⟩
      | succ d ihd =>
          intro m hd
          have hlt : m < ctx.length := by omega
          have hdrop : ctx.drop m = (ctx[m]'hlt) :: ctx.drop (m + 1) := List.drop_eq_getElem_cons hlt
          have htake : ctx.take (m + 1) = ctx.take m ++ [ctx[m]'hlt] := List.take_succ_eq_append_getElem hlt
          obtain ⟨⟨infoM, hsortM⟩, hdepsM⟩ := hctx m hlt
          obtain ⟨snM, hsnM, hsnId, hsnLu⟩ := hsort _ infoM hsortM
          obtain ⟨fgsR, hctxR, hvR, hstepR⟩ := ihd (m + 1) (by omega)
          have hLookupFmap : ∀ (fMap : List (String × Nat × Bool)),
              fMap = (List.range m).map (fun k =>
                (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) →
              (fMap.any (·.1 == formalVarName m) = false) ∧
              ∀ k (hk : k < m),
                fMap.lookup (formalVarName k) =
                  some (k, match ctx[k]'(by omega) with | .bound _ => true | .regular _ _ => false) := by
            intro fMap hfMap
            subst hfMap
            constructor
            · rw [List.any_eq_false]
              intro p hp
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
              rw [List.mem_range] at hk
              have hne : formalVarName k ≠ formalVarName m := fun h => by have := formalVarName_injective h; omega
              simp [beq_false_of_ne hne]
            · intro k hk
              have hlu : ∀ (n : Nat), k < n → n ≤ ctx.length →
                  ((List.range n).map (fun i =>
                    (formalVarName i, i, match ctx[i]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false))).lookup
                    (formalVarName k) =
                  some (k, match ctx[k]'(by omega) with | .bound _ => true | .regular _ _ => false) := by
                intro n
                induction n with
                | zero => intro h _; omega
                | succ n ihn =>
                    intro hkn hnle
                    rw [List.range_succ, List.map_append, List.map_singleton]
                    by_cases hlt' : k < n
                    · exact list_lookup_append_of_some (ihn hlt' (by omega))
                    · have hkEq : k = n := by omega
                      subst hkEq
                      rw [list_lookup_append_of_not_mem]
                      · simp [List.getElem?_eq_getElem (by omega : k < ctx.length)]
                      · intro hmem
                        rw [List.map_map] at hmem
                        obtain ⟨j, hj, hjEq⟩ := List.mem_map.mp hmem
                        rw [List.mem_range] at hj
                        have := formalVarName_injective hjEq; omega
              exact hlu m hk (by omega)
          cases hbm : ctx[m]'hlt with
          | bound sidM =>
              rw [hbm] at hsnM hsnLu
              dsimp only [Binder.sort] at hsnM hsnLu
              let bRaw : RawBinder := ⟨some (formalVarName m), snM, true, [], false⟩
              refine ⟨.vars [bRaw] :: fgsR, ?_, ?_, ?_⟩
              · rw [hdrop, contextToRawGroupsFrom]
                simp [hbm, binderToRawGroup, hsnM, hctxR, bRaw]
              · intro g hg
                rcases List.mem_cons.mp hg with rfl | htl
                · refine ⟨?_, ?_, ?_, trivial⟩
                  · exact ⟨hsnId, by simp [bRaw], by simp [bRaw], by simp [bRaw, isIdTok_formalVarName]⟩
                  · exact ⟨hsnId, by simp [bRaw], by simp [bRaw], by simp [bRaw, isIdTok_formalVarName]⟩
                  · exact ⟨hsnId, by simp [bRaw], by simp [bRaw], by simp [bRaw, isIdTok_formalVarName]⟩
                · exact hvR g htl
              · intro aSigs fMap tailGroups dVars hlenA haSigs hfMap
                obtain ⟨hanyF, _⟩ := hLookupFmap fMap hfMap
                have haSigs' : (aSigs ++ [(snM, true)]).length = m + 1 := by simp [hlenA]
                have haSigsGet : ∀ k (hk : k < m + 1),
                    ∃ sn, names.sortName (ctx[k]'(by omega)).sort = some sn ∧
                      (aSigs ++ [(snM, true)])[k]? = some (sn, match ctx[k]'(by omega) with | .bound _ => true | .regular _ _ => false) := by
                  intro k hk
                  by_cases hkm : k < m
                  · rw [List.getElem?_append_left (by omega)]
                    exact haSigs k hkm
                  · have hkEq : k = m := by omega
                    subst hkEq
                    rw [List.getElem?_append_right (by omega), hlenA, Nat.sub_self, hbm]
                    exact ⟨snM, hsnM, rfl⟩
                have hfMap' : fMap ++ [(formalVarName m, (ctx.take m).length, true)] =
                    (List.range (m + 1)).map (fun k =>
                      (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) := by
                  rw [hfMap, List.range_succ, List.map_append, List.map_singleton, List.length_take_of_le (by omega)]
                  simp [List.getElem?_eq_getElem hlt, hbm]
                obtain ⟨aSigsEnd, fMapEnd, hlenE, haE, hfE, hgoR⟩ :=
                  hstepR (aSigs ++ [(snM, true)]) (fMap ++ [(formalVarName m, (ctx.take m).length, true)])
                    tailGroups dVars haSigs' haSigsGet hfMap'
                refine ⟨aSigsEnd, fMapEnd, hlenE, haE, hfE, ?_⟩
                rw [List.cons_append]
                conv_lhs => unfold elabVarBinders.go
                have hadd1 : elabVarBinders.go.addBs allowDummy sortIdx fMap [bRaw] (ctx.take m) aSigs fMap dVars =
                    some (ctx.take (m + 1), aSigs ++ [(snM, true)], fMap ++ [(formalVarName m, (ctx.take m).length, true)], dVars) := by
                  simp only [elabVarBinders.go.addBs, bRaw, hsnLu, Bool.false_eq_true, ↓reduceIte,
                    List.isEmpty_nil, Bool.not_true, hanyF, bind, Option.bind]
                  rw [htake, hbm]
                simp only [Bool.false_eq_true, ↓reduceIte, hadd1]
                exact hgoR
          | regular sidM depsM =>
              rw [hbm] at hsnM hsnLu
              dsimp only [Binder.sort] at hsnM hsnLu
              let depNames := (finsetToSortedList m depsM).map formalVarName
              let bRaw : RawBinder := ⟨some (formalVarName m), snM, false, depNames, false⟩
              refine ⟨.vars [bRaw] :: fgsR, ?_, ?_, ?_⟩
              · rw [hdrop, contextToRawGroupsFrom]
                simp [hbm, binderToRawGroup, hsnM, hctxR, bRaw, depNames]
              · intro g hg
                rcases List.mem_cons.mp hg with rfl | htl
                · have hdepToks : ∀ d ∈ depNames, isIdTok d = true := by
                    intro d hd
                    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd
                    exact isIdTok_formalVarName k
                  refine ⟨?_, ?_, ?_, trivial⟩
                  · exact ⟨hsnId, hdepToks, by simp [bRaw], by simp [bRaw, isIdTok_formalVarName]⟩
                  · exact ⟨hsnId, hdepToks, by simp [bRaw], by simp [bRaw, isIdTok_formalVarName]⟩
                  · exact ⟨hsnId, hdepToks, by simp [bRaw], by simp [bRaw, isIdTok_formalVarName]⟩
                · exact hvR g htl
              · intro aSigs fMap tailGroups dVars hlenA haSigs hfMap
                obtain ⟨hanyF, hluF⟩ := hLookupFmap fMap hfMap
                have hresDeps : resolveDeps fMap depNames = some depsM := by
                  apply resolveDeps_finsetToSortedList
                  · intro x hx
                    obtain ⟨hdlt, _, _⟩ := hdepsM sidM depsM hbm x hx
                    exact hdlt
                  · intro x hx
                    obtain ⟨hdlt, bsx, hbx⟩ := hdepsM sidM depsM hbm x hx
                    have hlu := hluF x hdlt
                    rw [hbx] at hlu
                    exact hlu
                have haSigs' : (aSigs ++ [(snM, false)]).length = m + 1 := by simp [hlenA]
                have haSigsGet : ∀ k (hk : k < m + 1),
                    ∃ sn, names.sortName (ctx[k]'(by omega)).sort = some sn ∧
                      (aSigs ++ [(snM, false)])[k]? = some (sn, match ctx[k]'(by omega) with | .bound _ => true | .regular _ _ => false) := by
                  intro k hk
                  by_cases hkm : k < m
                  · rw [List.getElem?_append_left (by omega)]
                    exact haSigs k hkm
                  · have hkEq : k = m := by omega
                    subst hkEq
                    rw [List.getElem?_append_right (by omega), hlenA, Nat.sub_self, hbm]
                    exact ⟨snM, hsnM, rfl⟩
                have hfMap' : fMap ++ [(formalVarName m, (ctx.take m).length, false)] =
                    (List.range (m + 1)).map (fun k =>
                      (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) := by
                  rw [hfMap, List.range_succ, List.map_append, List.map_singleton, List.length_take_of_le (by omega)]
                  simp [List.getElem?_eq_getElem hlt, hbm]
                obtain ⟨aSigsEnd, fMapEnd, hlenE, haE, hfE, hgoR⟩ :=
                  hstepR (aSigs ++ [(snM, false)]) (fMap ++ [(formalVarName m, (ctx.take m).length, false)])
                    tailGroups dVars haSigs' haSigsGet hfMap'
                refine ⟨aSigsEnd, fMapEnd, hlenE, haE, hfE, ?_⟩
                rw [List.cons_append]
                conv_lhs => unfold elabVarBinders.go
                have hadd1 : elabVarBinders.go.addBs allowDummy sortIdx fMap [bRaw] (ctx.take m) aSigs fMap dVars =
                    some (ctx.take (m + 1), aSigs ++ [(snM, false)], fMap ++ [(formalVarName m, (ctx.take m).length, false)], dVars) := by
                  simp only [elabVarBinders.go.addBs, bRaw, hsnLu, Bool.false_eq_true, ↓reduceIte,
                    hresDeps, hanyF, bind, Option.bind, pure]
                  rw [htake, hbm]
                simp only [Bool.false_eq_true, ↓reduceIte, hadd1]
                exact hgoR
    exact hrec (ctx.length - m) m (by omega)
  -- Step 2: Build `dgs` and step `elabVarBinders.go` across dummy groups
  have hdumStep : ∀ (m : Nat) (hm : m ≤ dummies.length),
      ∃ dgsSuf dVarsSuf,
        dummiesToRawGroupsFrom names m (dummies.drop m) = some dgsSuf ∧
        (∀ g ∈ dgsSuf, ValidDBinderGroup g) ∧
        dVarsSuf.length = dummies.length - m ∧
        (∀ j (hj : j < dummies.length - m),
          ∃ sn, names.sortName (dummies[m + j]'(by omega)) = some sn ∧
            sortIdx.lookup sn = some (dummies[m + j]'(by omega)) ∧
            dVarsSuf[j]? = some (some (dummyVarName (m + j)), sn)) ∧
        ∀ (aSigs : List (String × Bool)) (fMap : List (String × Nat × Bool)) (dVars : List (Option String × String)),
          elabVarBinders.go allowDummy sortIdx 0 dgsSuf false ctx aSigs fMap dVars [] =
            elabVarBinders.go allowDummy sortIdx 0 [] false ctx aSigs fMap (dVars ++ dVarsSuf) [] := by
    intro m hm
    have hrec : ∀ (d m : Nat) (hd : m + d = dummies.length),
        ∃ dgsSuf dVarsSuf,
          dummiesToRawGroupsFrom names m (dummies.drop m) = some dgsSuf ∧
          (∀ g ∈ dgsSuf, ValidDBinderGroup g) ∧
          dVarsSuf.length = d ∧
          (∀ j (hj : j < d),
            ∃ sn, names.sortName (dummies[m + j]'(by omega)) = some sn ∧
              sortIdx.lookup sn = some (dummies[m + j]'(by omega)) ∧
              dVarsSuf[j]? = some (some (dummyVarName (m + j)), sn)) ∧
          ∀ (aSigs : List (String × Bool)) (fMap : List (String × Nat × Bool)) (dVars : List (Option String × String)),
            elabVarBinders.go allowDummy sortIdx 0 dgsSuf false ctx aSigs fMap dVars [] =
              elabVarBinders.go allowDummy sortIdx 0 [] false ctx aSigs fMap (dVars ++ dVarsSuf) [] := by
      intro d
      induction d with
      | zero =>
          intro m hd
          have hmEq : m = dummies.length := by omega
          subst hmEq
          refine ⟨[], [], by simp [dummiesToRawGroupsFrom], by simp, rfl, fun _ hj => by omega, ?_⟩
          intro aSigs fMap dVars; simp
      | succ d ihd =>
          intro m hd
          have hlt : m < dummies.length := by omega
          have hallow : allowDummy = true := by
            cases ha : allowDummy with
            | true => rfl
            | false => have := hdumAllowed ha; rw [this] at hlt; simp at hlt
          have hdrop : dummies.drop m = (dummies[m]'hlt) :: dummies.drop (m + 1) := List.drop_eq_getElem_cons hlt
          obtain ⟨infoM, hsortM⟩ := hdums (dummies[m]'hlt) (List.getElem_mem hlt)
          obtain ⟨snM, hsnM, hsnId, hsnLu⟩ := hsort _ infoM hsortM
          obtain ⟨dgsR, dVarsR, hdR, hvR, hlenR, hgetR, hgoR⟩ := ihd (m + 1) (by omega)
          let bRaw : RawBinder := ⟨some (dummyVarName m), snM, true, [], true⟩
          refine ⟨.vars [bRaw] :: dgsR, (some (dummyVarName m), snM) :: dVarsR, ?_, ?_, by simp [hlenR], ?_, ?_⟩
          · rw [hdrop, dummiesToRawGroupsFrom]; simp [hsnM, hdR, bRaw]
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | htl
            · exact ⟨hsnId, by simp [bRaw], by simp [bRaw], by simp [bRaw, isIdTok_dummyVarName]⟩
            · exact hvR g htl
          · intro j hj
            cases j with
            | zero => exact ⟨snM, by simpa using hsnM, by simpa using hsnLu, rfl⟩
            | succ j' =>
                obtain ⟨snJ, hsnJ, hluJ, hgetJ⟩ := hgetR j' (by omega)
                have heq : m + 1 + j' = m + (j' + 1) := by omega
                exact ⟨snJ, by simpa [heq] using hsnJ, by simpa [heq] using hluJ, by simpa [heq] using hgetJ⟩
          · intro aSigs fMap dVars
            unfold elabVarBinders.go
            have hadd1 : elabVarBinders.go.addBs allowDummy sortIdx fMap [bRaw] ctx aSigs fMap dVars =
                some (ctx, aSigs, fMap, dVars ++ [(some (dummyVarName m), snM)]) := by
              simp [elabVarBinders.go.addBs, bRaw, hsnLu, hallow]
            simp only [Bool.false_eq_true, ↓reduceIte, hadd1]
            rw [hgoR aSigs fMap (dVars ++ [(some (dummyVarName m), snM)]), List.append_assoc]
            rfl
    exact hrec (dummies.length - m) m (by omega)
  -- Combine Step 1 and Step 2
  obtain ⟨fgs, hfgs, hvFgs, hgoF⟩ := hformal 0 (Nat.zero_le _)
  rw [List.drop_zero] at hfgs
  rw [List.take_zero] at hgoF
  obtain ⟨dgs, dVars, hdgs, hvDgs, hlenDV, hgetDV, hgoD⟩ := hdumStep 0 (Nat.zero_le _)
  rw [List.drop_zero] at hdgs
  rw [Nat.sub_zero] at hlenDV
  obtain ⟨aSigs, fMap, hlenA, haSigs, hfMap, hgoStep1⟩ := hgoF [] [] dgs [] rfl (fun _ hk => by omega) rfl
  have hgoAll : elabVarBinders allowDummy sortIdx (fgs ++ dgs) 0 =
      elabVarBinders.go allowDummy sortIdx 0 [] false ctx aSigs fMap dVars [] := by
    unfold elabVarBinders
    rw [hgoStep1, hgoD aSigs fMap [], List.nil_append]
  -- Step 3: Evaluate `initScope`, `initVmap`, and `buildDummies`
  let initScope : List Var := fMap.filterMap fun (nm, idx, bnd) =>
    (aSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)
  let initVmap : List (String × Nat) := fMap.map fun (nm, idx, _) => (nm, idx)
  have hinitProps :
      (initScope.map Var.name) = (List.range ctx.length).map formalVarName ∧
      initVmap = (List.range ctx.length).map (fun k => (formalVarName k, k)) ∧
      (∀ k (hk : k < ctx.length),
        ∃ sn, names.sortName (ctx[k]'hk).sort = some sn ∧
          (⟨formalVarName k, sn, match ctx[k]'hk with | .bound _ => true | .regular _ _ => false⟩ : Var) ∈ initScope) := by
    have hfm : fMap = (List.range ctx.length).map (fun k =>
        (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false)) := hfMap
    have hVmap : initVmap = (List.range ctx.length).map (fun k => (formalVarName k, k)) := by
      simp [initVmap, hfm, List.map_map]
    have hScopeSub : ∀ (n : Nat) (hn : n ≤ ctx.length),
        let sub := ((List.range n).map (fun k =>
          (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false))).filterMap
          fun (nm, idx, bnd) => (aSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)
        sub.map Var.name = (List.range n).map formalVarName ∧
        ∀ k (hk : k < n),
          ∃ sn, names.sortName (ctx[k]'(by omega)).sort = some sn ∧
            (⟨formalVarName k, sn, match ctx[k]'(by omega) with | .bound _ => true | .regular _ _ => false⟩ : Var) ∈ sub := by
      intro n
      induction n with
      | zero => intro _; exact ⟨rfl, fun _ hk => by omega⟩
      | succ n ihn =>
          intro hn
          obtain ⟨ihNames, ihMem⟩ := ihn (by omega)
          obtain ⟨snN, hsnN, haN⟩ := haSigs n (by omega)
          have hstep : ((List.range (n + 1)).map (fun k =>
              (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false))).filterMap
              (fun (nm, idx, bnd) => (aSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var)) =
            (((List.range n).map (fun k =>
              (formalVarName k, k, match ctx[k]?.getD (.bound 0) with | .bound _ => true | .regular _ _ => false))).filterMap
              (fun (nm, idx, bnd) => (aSigs[idx]?).map fun (sn, _) => (⟨nm, sn, bnd⟩ : Var))) ++
            [⟨formalVarName n, snN, match ctx[n]'(by omega) with | .bound _ => true | .regular _ _ => false⟩] := by
            rw [List.range_succ, List.map_append, List.map_singleton, List.filterMap_append]
            simp [List.filterMap_nil, haN, List.getElem?_eq_getElem (by omega : n < ctx.length)]
          constructor
          · rw [hstep, List.map_append, ihNames, List.range_succ, List.map_append]; rfl
          · intro k hk
            rw [hstep]
            by_cases hkn : k < n
            · obtain ⟨snK, hsnK, hmemK⟩ := ihMem k hkn
              exact ⟨snK, hsnK, List.mem_append_left _ hmemK⟩
            · have hkEq : k = n := by omega
              subst hkEq
              exact ⟨snN, hsnN, List.mem_append_right _ List.mem_cons_self⟩
    obtain ⟨hNames, hMem⟩ := hScopeSub ctx.length (le_refl _)
    exact ⟨by simpa [initScope, hfm] using hNames, hVmap, by simpa [initScope, hfm] using hMem⟩
  -- Step 4: Step `buildDummies` across `dVars`
  have hbuild : ∀ (m : Nat) (hm : m ≤ dummies.length)
      (sc : List Var) (vmap : List (String × Nat)) (dsorts : List (Nat × Nat)),
      (∀ v ∈ sc, (∃ i < ctx.length, v.name = formalVarName i) ∨ (∃ j < m, v.name = dummyVarName j)) →
      (sc.map Var.name).Nodup →
      (∀ p ∈ vmap, (∃ i < ctx.length, p.1 = formalVarName i) ∨ (∃ j < m, p.1 = dummyVarName j)) →
      (∀ p ∈ dsorts, p.1 < ctx.length + m) →
      ∃ sc' vmap' dsorts',
        elabVarBinders.go.buildDummies sortIdx (ctx.length + m) (dVars.drop m) sc vmap dsorts =
          some (sc', vmap', dsorts') ∧
        (∀ v, v ∈ sc → v ∈ sc') ∧
        (sc'.map Var.name).Nodup ∧
        (∀ v ∈ sc', (∃ i < ctx.length, v.name = formalVarName i) ∨ (∃ j < dummies.length, v.name = dummyVarName j)) ∧
        (∀ k val, vmap.lookup k = some val → vmap'.lookup k = some val) ∧
        (∀ j (hj : j < dummies.length - m),
          ∃ sn, names.sortName (dummies[m + j]'(by omega)) = some sn ∧
            vmap'.lookup (dummyVarName (m + j)) = some (ctx.length + (m + j)) ∧
            dsorts'.lookup (ctx.length + (m + j)) = some (dummies[m + j]'(by omega)) ∧
            (⟨dummyVarName (m + j), sn, true⟩ : Var) ∈ sc') ∧
        (∀ k val, dsorts.lookup k = some val → dsorts'.lookup k = some val) := by
    intro m hm
    have hrec : ∀ (d m : Nat) (hd : m + d = dummies.length)
        (sc : List Var) (vmap : List (String × Nat)) (dsorts : List (Nat × Nat)),
        (∀ v ∈ sc, (∃ i < ctx.length, v.name = formalVarName i) ∨ (∃ j < m, v.name = dummyVarName j)) →
        (sc.map Var.name).Nodup →
        (∀ p ∈ vmap, (∃ i < ctx.length, p.1 = formalVarName i) ∨ (∃ j < m, p.1 = dummyVarName j)) →
        (∀ p ∈ dsorts, p.1 < ctx.length + m) →
        ∃ sc' vmap' dsorts',
          elabVarBinders.go.buildDummies sortIdx (ctx.length + m) (dVars.drop m) sc vmap dsorts =
            some (sc', vmap', dsorts') ∧
          (∀ v, v ∈ sc → v ∈ sc') ∧
          (sc'.map Var.name).Nodup ∧
          (∀ v ∈ sc', (∃ i < ctx.length, v.name = formalVarName i) ∨ (∃ j < dummies.length, v.name = dummyVarName j)) ∧
          (∀ k val, vmap.lookup k = some val → vmap'.lookup k = some val) ∧
          (∀ j (hj : j < d),
            ∃ sn, names.sortName (dummies[m + j]'(by omega)) = some sn ∧
              vmap'.lookup (dummyVarName (m + j)) = some (ctx.length + (m + j)) ∧
              dsorts'.lookup (ctx.length + (m + j)) = some (dummies[m + j]'(by omega)) ∧
              (⟨dummyVarName (m + j), sn, true⟩ : Var) ∈ sc') ∧
          (∀ k val, dsorts.lookup k = some val → dsorts'.lookup k = some val) := by
      intro d
      induction d with
      | zero =>
          intro m hd sc vmap dsorts hscM hscNd _ _
          have hmEq : m = dummies.length := by omega
          subst hmEq
          have hdropNil : dVars.drop dummies.length = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdropNil]
          exact ⟨sc, vmap, dsorts, rfl, fun _ h => h, hscNd, hscM, fun _ _ h => h, fun _ hj => by omega, fun _ _ h => h⟩
      | succ d ihd =>
          intro m hd sc vmap dsorts hscM hscNd hvM hdM
          have hlt : m < dVars.length := by omega
          have hdrop : dVars.drop m = (dVars[m]'hlt) :: dVars.drop (m + 1) := List.drop_eq_getElem_cons hlt
          obtain ⟨snM, hsnM, hluM, hgetM⟩ := hgetDV m (by omega)
          rw [List.getElem?_eq_getElem hlt] at hgetM
          have hgetM' : dVars[m]'hlt = (some (dummyVarName (0 + m)), snM) := Option.some.inj hgetM
          simp only [Nat.zero_add] at hsnM hluM hgetM'
          have hnotVmap : vmap.any (·.1 == dummyVarName m) = false := by
            rw [List.any_eq_false]
            intro p hp
            rcases hvM p hp with ⟨i, _, hi⟩ | ⟨j, hj, hjEq⟩
            · rw [hi]; simp [beq_false_of_ne (formalVarName_ne_dummyVarName i m)]
            · rw [hjEq]
              have hne : dummyVarName j ≠ dummyVarName m := fun h => by have := dummyVarName_injective h; omega
              simp [beq_false_of_ne hne]
          have hnotInVmap : dummyVarName m ∉ vmap.map Prod.fst := by
            intro hm'
            obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hm'
            rcases hvM p hp with ⟨i, _, hi⟩ | ⟨j, hj, hjEq⟩
            · exact formalVarName_ne_dummyVarName i m (hi.symm.trans hpEq)
            · have := dummyVarName_injective (hjEq.symm.trans hpEq); omega
          have hnotInSc : dummyVarName m ∉ sc.map Var.name := by
            intro hm'
            obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp hm'
            rcases hscM v hv with ⟨i, _, hi⟩ | ⟨j, hj, hjEq⟩
            · exact formalVarName_ne_dummyVarName i m (hi.symm.trans hvEq)
            · have := dummyVarName_injective (hjEq.symm.trans hvEq); omega
          have hnotInDs : ctx.length + m ∉ dsorts.map Prod.fst := by
            intro hm'
            obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hm'
            have := hdM p hp; omega
          have hscM' : ∀ v ∈ sc ++ [⟨dummyVarName m, snM, true⟩],
              (∃ i < ctx.length, v.name = formalVarName i) ∨ (∃ j < m + 1, v.name = dummyVarName j) := by
            intro v hv
            rcases List.mem_append.mp hv with h1 | h2
            · rcases hscM v h1 with hL | ⟨j, hj, hjEq⟩
              · exact Or.inl hL
              · exact Or.inr ⟨j, by omega, hjEq⟩
            · rw [List.mem_singleton.mp h2]; exact Or.inr ⟨m, by omega, rfl⟩
          have hscNd' : ((sc ++ [(⟨dummyVarName m, snM, true⟩ : Var)]).map Var.name).Nodup := by
            rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hscNd, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            rw [List.mem_singleton.mp hb] at heq; subst heq; exact hnotInSc ha
          have hvM' : ∀ p ∈ vmap ++ [(dummyVarName m, ctx.length + m)],
              (∃ i < ctx.length, p.1 = formalVarName i) ∨ (∃ j < m + 1, p.1 = dummyVarName j) := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · rcases hvM p h1 with hL | ⟨j, hj, hjEq⟩
              · exact Or.inl hL
              · exact Or.inr ⟨j, by omega, hjEq⟩
            · rw [List.mem_singleton.mp h2]; exact Or.inr ⟨m, by omega, rfl⟩
          have hdM' : ∀ p ∈ dsorts ++ [(ctx.length + m, dummies[m]'(by omega))], p.1 < ctx.length + (m + 1) := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · have := hdM p h1; omega
            · rw [List.mem_singleton.mp h2]; dsimp; omega
          obtain ⟨sc', vmap', dsorts', hbdR, hsubSc, hnd', hmemSc', hsubV, hgetD', hsubDs⟩ :=
            ihd (m + 1) (by omega)
              (sc ++ [⟨dummyVarName m, snM, true⟩])
              (vmap ++ [(dummyVarName m, ctx.length + m)])
              (dsorts ++ [(ctx.length + m, dummies[m]'(by omega))])
              hscM' hscNd' hvM' hdM'
          have hidxEq : ctx.length + m + 1 = ctx.length + (m + 1) := by omega
          refine ⟨sc', vmap', dsorts', ?_, fun v hv => hsubSc v (List.mem_append_left _ hv), hnd', hmemSc',
            fun k val h => hsubV k val (list_lookup_append_of_some h), ?_,
            fun k val h => hsubDs k val (list_lookup_append_of_some h)⟩
          · rw [hdrop, hgetM']
            unfold elabVarBinders.go.buildDummies
            simp only [hluM, hnotVmap, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
            rw [hidxEq]
            exact hbdR
          · intro j hj
            cases j with
            | zero =>
                refine ⟨snM, by simpa using hsnM, ?_, ?_, hsubSc _ (List.mem_append_right _ List.mem_cons_self)⟩
                · apply hsubV
                  simp only [Nat.add_zero]
                  rw [list_lookup_append_of_not_mem hnotInVmap]; simp
                · apply hsubDs
                  simp only [Nat.add_zero]
                  rw [list_lookup_append_of_not_mem hnotInDs]; simp
            | succ j' =>
                obtain ⟨snJ, hsnJ, hluV', hluD', hmemScJ⟩ := hgetD' j' (by omega)
                have heq : m + 1 + j' = m + (j' + 1) := by omega
                exact ⟨snJ, by simpa [heq] using hsnJ, by simpa [heq] using hluV',
                  by simpa [heq] using hluD', by simpa [heq] using hmemScJ⟩
    exact hrec (dummies.length - m) m (by omega)
  -- Apply `hbuild` at `m = 0`
  have hinitScMem : ∀ v ∈ initScope,
      (∃ i < ctx.length, v.name = formalVarName i) ∨ (∃ j < 0, v.name = dummyVarName j) := by
    intro v hv
    have hm : v.name ∈ initScope.map Var.name := List.mem_map_of_mem hv
    rw [hinitProps.1] at hm
    obtain ⟨i, hi, hiEq⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hi
    exact Or.inl ⟨i, hi, hiEq.symm⟩
  have hinitScNd : (initScope.map Var.name).Nodup := by
    rw [hinitProps.1]
    exact List.nodup_range.map (fun _ _ h => formalVarName_injective h)
  have hinitVmMem : ∀ p ∈ initVmap,
      (∃ i < ctx.length, p.1 = formalVarName i) ∨ (∃ j < 0, p.1 = dummyVarName j) := by
    intro p hp
    rw [hinitProps.2.1] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hi
    exact Or.inl ⟨i, hi, rfl⟩
  obtain ⟨sc', vmap', dsorts', hbd0, hsubSc, hndSc', hmemSc', hsubV, hgetD', _⟩ :=
    hbuild 0 (Nat.zero_le _) initScope initVmap [] hinitScMem hinitScNd hinitVmMem (fun _ h => by cases h)
  rw [Nat.add_zero, List.drop_zero] at hbd0
  -- Lookup in `initVmap`
  have hinitVmapLookup : ∀ k (hk : k < ctx.length), initVmap.lookup (formalVarName k) = some k := by
    intro k hk
    rw [hinitProps.2.1]
    have key : ∀ n, k < n → ((List.range n).map fun i => (formalVarName i, i)).lookup (formalVarName k) = some k := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ihn =>
          intro hkn
          rw [List.range_succ, List.map_append, List.map_singleton]
          by_cases hlt' : k < n
          · exact list_lookup_append_of_some (ihn hlt')
          · have hkEq : k = n := by omega
            subst hkEq
            rw [list_lookup_append_of_not_mem]
            · simp
            · intro hmem
              rw [List.map_map] at hmem
              obtain ⟨j, hj, hjEq⟩ := List.mem_map.mp hmem
              rw [List.mem_range] at hj
              have := formalVarName_injective hjEq; omega
    exact key ctx.length hk
  let bout : ElabBindersOut := ⟨ctx, sc', vmap', dsorts', [], aSigs⟩
  have helabEq : elabVarBinders allowDummy sortIdx (fgs ++ dgs) 0 = some bout := by
    rw [hgoAll]
    unfold elabVarBinders.go
    dsimp only
    change (match elabVarBinders.go.buildDummies sortIdx (ctx.length + 0) dVars initScope initVmap [] with
      | none => none
      | some (sc, vmap, dsorts) => some ⟨ctx, sc, vmap, dsorts, [], aSigs⟩) = some bout
    rw [Nat.add_zero, hbd0]
  -- Bound-map lookup for `elabTermArrow`
  have hlookupMapped : ∀ k (hk : k < ctx.length),
      (vmap'.map fun (nm, i) => (nm, i, (aSigs[i]?.map Prod.snd).getD false)).lookup (formalVarName k) =
        some (k, match ctx[k]'hk with | .bound _ => true | .regular _ _ => false) := by
    intro k hk
    have hluV : vmap'.lookup (formalVarName k) = some k := hsubV _ _ (hinitVmapLookup k hk)
    obtain ⟨_, _, haK⟩ := haSigs k hk
    have hmapLu : ∀ (xs : List (String × Nat)) (f : Nat → Nat × Bool),
        xs.lookup (formalVarName k) = some k →
        (xs.map fun (nm, i) => (nm, f i)).lookup (formalVarName k) = some (f k) := by
      intro xs f
      induction xs with
      | nil => intro h; cases h
      | cons hd tl ih =>
          rcases hd with ⟨a, b⟩
          intro h
          simp only [List.map_cons, List.lookup_cons] at h ⊢
          cases hka : (formalVarName k == a) with
          | true => rw [hka] at h; cases Option.some.inj h; rfl
          | false => rw [hka] at h; exact ih h
    have h1 := hmapLu vmap' (fun i => (i, (aSigs[i]?.map Prod.snd).getD false)) hluV
    simpa [haK] using h1
  refine ⟨fgs, dgs, bout, hfgs, hdgs,
    fun g hg => (hvFgs g hg).1,
    fun g hg => (List.mem_append.mp hg).elim (fun h1 => (hvFgs g h1).2.1) (hvDgs g),
    fun g hg => ⟨(hvFgs g hg).2.2.1, (hvFgs g hg).2.2.2⟩,
    helabEq, rfl, rfl, hlenA, ?_, hndSc', ?_, ?_, hmemSc', hlookupMapped⟩
  · intro k hk
    obtain ⟨sn, hsn, haK⟩ := haSigs k hk
    refine ⟨sn, hsn, ?_⟩
    rw [List.getD_eq_getElem?_getD, haK]; rfl
  · intro k hk
    obtain ⟨sn, hsn, hmemK⟩ := hinitProps.2.2 k hk
    exact ⟨sn, hsn, hsubV _ _ (hinitVmapLookup k hk), hsubSc _ hmemK⟩
  · intro j hj
    obtain ⟨sn, hsn, hluV, hluD, hmemD⟩ := hgetD' j (by omega)
    exact ⟨sn, by simpa using hsn, by simpa using hluV, by simpa using hluD, by simpa using hmemD⟩

/-! ### Section 3c: Sequential Stepping Invariant & Whole-File Round-Trip Theorems -/

/-- State invariant connecting the declarative `SpecDeclEnv` during `StepStmts` to the
typed kernel signatures and naming table. -/
private structure PrintStateInv (names : SpecNames) (ns nt nth : Nat)
    (sortSig : SortSignature) (termSig : TermSignature)
    (sNames tNames thmNames : List String) (st : SpecDeclEnv) : Prop where
  nextSortEq : st.nextSort = ns
  nextTermEq : st.nextTerm = nt
  nextThmEq  : st.nextThm = nth
  thmNamesEq : st.thmNames = thmNames
  sNamesEq   : st.mathEnv.sorts.map Prod.fst = sNames
  tNamesEq   : st.mathEnv.terms.map TermSig.name = tNames
  sortIdxMap : st.sortIdx.map Prod.fst = sNames
  termIdxMap : st.termIdx.map Prod.fst = tNames
  sortsNodup : sNames.Nodup
  termsNodup : tNames.Nodup
  sortDom    : ∀ sid, sortSig sid ≠ none → sid < ns
  termDom    : ∀ tid, termSig tid ≠ none → tid < nt
  mathRel    : PrintMathEnvRel st.mathEnv sortSig termSig st.sortIdx st.termIdx names.sortName names.termName

private theorem printSpecWFAt_roundTrip
    {names : SpecNames}
    (huserAll : ∀ tid tn, names.termName tid = some tn → IsUserDeclName tn)
    {ns nt nth : Nat} {sortSig : SortSignature} {termSig : TermSignature}
    {sNames tNames thmNames : List String} {entries : List SpecificationEntry}
    (hwf : PrintSpecWFAt names ns nt nth sortSig termSig sNames tNames thmNames entries)
    {st : SpecDeclEnv}
    (hinv : PrintStateInv names ns nt nth sortSig termSig sNames tNames thmNames st) :
    ∃ stmts,
      entries.mapM (entryToRawStmt names) = some stmts ∧
      (∀ s ∈ stmts, ValidRawStmt s) ∧
      (∀ s ∈ stmts, ∀ t ∈ rawStmtTokens s, isMathTokUtf8 t = true → IsAsciiString t) ∧
      StepStmts st stmts entries := by
  induction hwf generalizing st with
  | nil =>
      exact ⟨[], rfl, by simp, by simp, .nil st⟩
  | @sort ns nt nth sortSig termSig sNames tNames thmNames info sn rest hname hid hfresh _ ih =>
      have hnotSorts : st.mathEnv.sorts.any (·.1 == sn) = false := by
        rw [List.any_eq_false]
        intro p hp
        have hne : p.1 ≠ sn := fun heq => hfresh (by rw [← hinv.sNamesEq, ← heq]; exact List.mem_map_of_mem hp)
        simp [beq_false_of_ne hne]
      have haddSort : envAddSort st.mathEnv sn info.provable =
          .ok { st.mathEnv with sorts := st.mathEnv.sorts ++ [(sn, info.provable)] } := by
        simp [envAddSort, hnotSorts]
      let env' := { st.mathEnv with sorts := st.mathEnv.sorts ++ [(sn, info.provable)] }
      let st' : SpecDeclEnv :=
        { st with
          mathEnv := env'
          sortIdx := st.sortIdx ++ [(sn, st.nextSort)]
          nextSort := st.nextSort + 1 }
      have hstep : StepStmt st (.sort sn info.pure info.strict info.provable info.free) st'
          (some (.sort ns info)) := by
        have h1 := StepStmt.sort (p := info.pure) (s := info.strict) (pr := info.provable) (f := info.free) haddSort
        simpa [st', env', hinv.nextSortEq] using h1
      have hnotSortIdx : sn ∉ st.sortIdx.map Prod.fst := by rw [hinv.sortIdxMap]; exact hfresh
      have hsNamesNd' : (sNames ++ [sn]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hinv.sortsNodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq; subst heq; exact hfresh ha
      have hinv' : PrintStateInv names (ns + 1) nt nth
          (fun i => if i = ns then some info else sortSig i) termSig
          (sNames ++ [sn]) tNames thmNames st' :=
        { nextSortEq := by simp [st', hinv.nextSortEq]
          nextTermEq := hinv.nextTermEq
          nextThmEq := hinv.nextThmEq
          thmNamesEq := hinv.thmNamesEq
          sNamesEq := by simp [st', env', hinv.sNamesEq]
          tNamesEq := hinv.tNamesEq
          sortIdxMap := by simp [st', hinv.sortIdxMap]
          termIdxMap := hinv.termIdxMap
          sortsNodup := hsNamesNd'
          termsNodup := hinv.termsNodup
          sortDom := fun sid h => by
            by_cases heq : sid = ns
            · omega
            · simp only [heq, ↓reduceIte] at h; have := hinv.sortDom sid h; omega
          termDom := hinv.termDom
          mathRel :=
            { leftEq := hinv.mathRel.leftEq
              rightEq := hinv.mathRel.rightEq
              constsNil := hinv.mathRel.constsNil
              notasNil := hinv.mathRel.notasNil
              infixesNil := hinv.mathRel.infixesNil
              coeNil := hinv.mathRel.coeNil
              sortsNodup := by simp [st', env', hinv.sNamesEq]; exact hsNamesNd'
              termsNodup := hinv.mathRel.termsNodup
              sortBiject := fun sid info' hsid => by
                by_cases heq : sid = ns
                · subst heq
                  simp only [↓reduceIte, Option.some.injEq] at hsid; subst hsid
                  refine ⟨sn, hname, hid, ?_, List.mem_append_right _ List.mem_cons_self⟩
                  simp only [st', hinv.nextSortEq]
                  rw [list_lookup_append_of_not_mem hnotSortIdx]; simp
                · simp only [heq, ↓reduceIte] at hsid
                  obtain ⟨sn0, hsn0, hid0, hlu0, hmem0⟩ := hinv.mathRel.sortBiject sid info' hsid
                  exact ⟨sn0, hsn0, hid0, list_lookup_append_of_some hlu0, List.mem_append_left _ hmem0⟩
              termBiject := hinv.mathRel.termBiject } }
      obtain ⟨stmtsR, hmapR, hvR, hascR, hstepsR⟩ := ih hinv'
      refine ⟨.sort sn info.pure info.strict info.provable info.free :: stmtsR, ?_, ?_, ?_, .consSome hstep hstepsR⟩
      · simp [entryToRawStmt, hname, hmapR, bind, Option.bind, pure]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hid
        · exact hvR s htl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact isAsciiString_of_rawStmt_math (s := .sort sn info.pure info.strict info.provable info.free) hid trivial trivial
        · exact hascR s htl
  | @term ns nt nth sortSig termSig sNames tNames thmNames decl tn rinfo rest hname huser hfresh hctx hret hdeps _ ih =>
      have hsortLk : ∀ sid info, sortSig sid = some info →
          ∃ sn, names.sortName sid = some sn ∧ isIdTok sn = true ∧ st.sortIdx.lookup sn = some sid :=
        fun sid info h => let ⟨sn, h1, h2, h3, _⟩ := hinv.mathRel.sortBiject sid info h; ⟨sn, h1, h2, h3⟩
      obtain ⟨fgs, dgs, bout, hfgs, hdgs, hvT, _, _, helabB, hctxEq, hhypEq, hlenA, hgetDA, _, _, _, _, hluMap⟩ :=
        elabVarBinders_printed_core hsortLk false decl.arguments [] (fun _ => rfl) hctx (fun _ h => by cases h)
      have hdgsNil : dgs = [] := by simp [dummiesToRawGroups, dummiesToRawGroupsFrom] at hdgs; exact hdgs
      subst hdgsNil; rw [List.append_nil] at helabB
      obtain ⟨rsn, hrsn, hrsnId, hrsnLu, hrsnMem⟩ := hinv.mathRel.sortBiject decl.resultSort rinfo hret
      let rdeps := (finsetToSortedList decl.arguments.length decl.dependencies).map formalVarName
      have hrdepsOk : ∀ d ∈ rdeps, isIdTok d = true := fun d hd => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd; exact isIdTok_formalVarName k
      have hresRet : resolveDeps
          (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)) rdeps =
          some decl.dependencies := by
        apply resolveDeps_finsetToSortedList
        · intro x hx; obtain ⟨hlt, _, _⟩ := hdeps x hx; exact hlt
        · intro x hx
          obtain ⟨hlt, bsx, hbx⟩ := hdeps x hx
          have h1 := hluMap x hlt; rw [hbx] at h1; exact h1
      have htermArr : elabTermArrow st.sortIdx
          (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
          [.type rsn rdeps] = some ([], [], decl.resultSort, rsn, decl.dependencies) := by
        simp [elabTermArrow, hrsnLu, hresRet]
      have hnotTerms : st.mathEnv.terms.any (·.name == tn) = false := by
        rw [List.any_eq_false]
        intro t ht
        have hne : t.name ≠ tn := fun heq => hfresh (by rw [← hinv.tNamesEq, ← heq]; exact List.mem_map_of_mem ht)
        simp [beq_false_of_ne hne]
      have hretInSorts : st.mathEnv.sorts.any (·.1 == rsn) = true :=
        List.any_eq_true.mpr ⟨(rsn, rinfo.provable), hrsnMem, by simp⟩
      have hargsInSorts : bout.argSigs.all (fun a => st.mathEnv.sorts.any (·.1 == a.1)) = true := by
        rw [List.all_eq_true]
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        have hk' : k < decl.arguments.length := by omega
        obtain ⟨infoK, hsortK⟩ := (hctx k hk').1
        obtain ⟨snK, hsnK, _, _, hmemK⟩ := hinv.mathRel.sortBiject _ infoK hsortK
        obtain ⟨snK', hsnK', hgetK⟩ := hgetDA k hk'
        have hsnEq : snK' = snK := Option.some.inj (hsnK'.symm.trans hsnK)
        subst hsnEq
        have hgetEq : bout.argSigs.getD k ("", false) = bout.argSigs[k]'hk := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hgetEq] at hgetK
        rw [hgetK]
        exact List.any_eq_true.mpr ⟨(snK', infoK.provable), hmemK, by simp⟩
      let tsNew : TermSig := ⟨tn, bout.argSigs, rsn⟩
      have haddTerm : envAddTerm st.mathEnv ⟨tn, bout.argSigs ++ [], rsn⟩ =
          .ok { st.mathEnv with terms := st.mathEnv.terms ++ [tsNew] } := by
        simp [envAddTerm, hnotTerms, hretInSorts, hargsInSorts, tsNew]
      let st' : SpecDeclEnv :=
        { st with
          mathEnv := { st.mathEnv with terms := st.mathEnv.terms ++ [tsNew] }
          termIdx := st.termIdx ++ [(tn, st.nextTerm)]
          nextTerm := st.nextTerm + 1 }
      have hstep : StepStmt st (.term tn fgs [.type rsn rdeps]) st' (some (.term nt decl)) := by
        have h1 := StepStmt.term hhypEq helabB htermArr haddTerm
        simpa [st', hinv.nextTermEq, hctxEq] using h1
      have hnotTermIdx : tn ∉ st.termIdx.map Prod.fst := by rw [hinv.termIdxMap]; exact hfresh
      have htNamesNd' : (tNames ++ [tn]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hinv.termsNodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq; subst heq; exact hfresh ha
      have hinv' : PrintStateInv names ns (nt + 1) nth
          sortSig (fun i => if i = nt then some decl else termSig i)
          sNames (tNames ++ [tn]) thmNames st' :=
        { nextSortEq := hinv.nextSortEq
          nextTermEq := by simp [st', hinv.nextTermEq]
          nextThmEq := hinv.nextThmEq
          thmNamesEq := hinv.thmNamesEq
          sNamesEq := hinv.sNamesEq
          tNamesEq := by simp [st', tsNew, hinv.tNamesEq]
          sortIdxMap := hinv.sortIdxMap
          termIdxMap := by simp [st', hinv.termIdxMap]
          sortsNodup := hinv.sortsNodup
          termsNodup := htNamesNd'
          sortDom := hinv.sortDom
          termDom := fun tid h => by
            by_cases heq : tid = nt
            · omega
            · simp only [heq, ↓reduceIte] at h; have := hinv.termDom tid h; omega
          mathRel :=
            { leftEq := hinv.mathRel.leftEq
              rightEq := hinv.mathRel.rightEq
              constsNil := hinv.mathRel.constsNil
              notasNil := hinv.mathRel.notasNil
              infixesNil := hinv.mathRel.infixesNil
              coeNil := hinv.mathRel.coeNil
              sortsNodup := hinv.mathRel.sortsNodup
              termsNodup := by simp [st', tsNew, hinv.tNamesEq]; exact htNamesNd'
              sortBiject := hinv.mathRel.sortBiject
              termBiject := fun tid decl' htid => by
                by_cases heq : tid = nt
                · subst heq
                  simp only [↓reduceIte, Option.some.injEq] at htid; subst htid
                  refine ⟨tn, tsNew, hname, huser.1, ?_, List.mem_append_right _ List.mem_cons_self,
                    rfl, hlenA, hgetDA, rsn, hrsn, rfl⟩
                  simp only [st', hinv.nextTermEq]
                  rw [list_lookup_append_of_not_mem hnotTermIdx]; simp
                · simp only [heq, ↓reduceIte] at htid
                  obtain ⟨tn0, ts0, h1, h2, h3, h4, h5, h6, h7, r0, hr0, hr0'⟩ :=
                    hinv.mathRel.termBiject tid decl' htid
                  exact ⟨tn0, ts0, h1, h2, list_lookup_append_of_some h3,
                    List.mem_append_left _ h4, h5, h6, h7, r0, hr0, hr0'⟩ } }
      obtain ⟨stmtsR, hmapR, hvR, hascR, hstepsR⟩ := ih hinv'
      have hvStmt : ValidRawStmt (.term tn fgs [.type rsn rdeps]) :=
        ⟨huser.1, hvT, .last hrsnId hrdepsOk⟩
      refine ⟨.term tn fgs [.type rsn rdeps] :: stmtsR, ?_, ?_, ?_, .consSome hstep hstepsR⟩
      · simp [entryToRawStmt, hname, hfgs, hrsn, rdeps, hmapR, bind, Option.bind, pure]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hvStmt
        · exact hvR s htl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact isAsciiString_of_rawStmt_math hvStmt trivial trivial
        · exact hascR s htl
  | @defAbstract ns nt nth sortSig termSig sNames tNames thmNames decl tn rinfo rest hname huser hfresh hctx hret hdeps _ ih =>
      have hsortLk : ∀ sid info, sortSig sid = some info →
          ∃ sn, names.sortName sid = some sn ∧ isIdTok sn = true ∧ st.sortIdx.lookup sn = some sid :=
        fun sid info h => let ⟨sn, h1, h2, h3, _⟩ := hinv.mathRel.sortBiject sid info h; ⟨sn, h1, h2, h3⟩
      obtain ⟨fgs, dgs, bout, hfgs, hdgs, _, hvD, _, helabB, hctxEq, hhypEq, hlenA, hgetDA, _, _, _, _, hluMap⟩ :=
        elabVarBinders_printed_core hsortLk true decl.arguments [] (fun h => by cases h) hctx (fun _ h => by cases h)
      have hdgsNil : dgs = [] := by simp [dummiesToRawGroups, dummiesToRawGroupsFrom] at hdgs; exact hdgs
      subst hdgsNil; rw [List.append_nil] at helabB hvD
      obtain ⟨rsn, hrsn, hrsnId, hrsnLu, hrsnMem⟩ := hinv.mathRel.sortBiject decl.resultSort rinfo hret
      let rdeps := (finsetToSortedList decl.arguments.length decl.dependencies).map formalVarName
      have hrdepsOk : ∀ d ∈ rdeps, isIdTok d = true := fun d hd => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd; exact isIdTok_formalVarName k
      have hresRet : resolveDeps
          (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)) rdeps =
          some decl.dependencies := by
        apply resolveDeps_finsetToSortedList
        · intro x hx; obtain ⟨hlt, _, _⟩ := hdeps x hx; exact hlt
        · intro x hx
          obtain ⟨hlt, bsx, hbx⟩ := hdeps x hx
          have h1 := hluMap x hlt; rw [hbx] at h1; exact h1
      have htermArr : elabTermArrow st.sortIdx
          (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
          [.type rsn rdeps] = some ([], [], decl.resultSort, rsn, decl.dependencies) := by
        simp [elabTermArrow, hrsnLu, hresRet]
      have hnotTerms : st.mathEnv.terms.any (·.name == tn) = false := by
        rw [List.any_eq_false]
        intro t ht
        have hne : t.name ≠ tn := fun heq => hfresh (by rw [← hinv.tNamesEq, ← heq]; exact List.mem_map_of_mem ht)
        simp [beq_false_of_ne hne]
      have hretInSorts : st.mathEnv.sorts.any (·.1 == rsn) = true :=
        List.any_eq_true.mpr ⟨(rsn, rinfo.provable), hrsnMem, by simp⟩
      have hargsInSorts : bout.argSigs.all (fun a => st.mathEnv.sorts.any (·.1 == a.1)) = true := by
        rw [List.all_eq_true]
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        have hk' : k < decl.arguments.length := by omega
        obtain ⟨infoK, hsortK⟩ := (hctx k hk').1
        obtain ⟨snK, hsnK, _, _, hmemK⟩ := hinv.mathRel.sortBiject _ infoK hsortK
        obtain ⟨snK', hsnK', hgetK⟩ := hgetDA k hk'
        have hsnEq : snK' = snK := Option.some.inj (hsnK'.symm.trans hsnK)
        subst hsnEq
        have hgetEq : bout.argSigs.getD k ("", false) = bout.argSigs[k]'hk := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hgetEq] at hgetK
        rw [hgetK]
        exact List.any_eq_true.mpr ⟨(snK', infoK.provable), hmemK, by simp⟩
      let tsNew : TermSig := ⟨tn, bout.argSigs, rsn⟩
      have haddTerm : envAddTerm st.mathEnv ⟨tn, bout.argSigs ++ [], rsn⟩ =
          .ok { st.mathEnv with terms := st.mathEnv.terms ++ [tsNew] } := by
        simp [envAddTerm, hnotTerms, hretInSorts, hargsInSorts, tsNew]
      let st' : SpecDeclEnv :=
        { st with
          mathEnv := { st.mathEnv with terms := st.mathEnv.terms ++ [tsNew] }
          termIdx := st.termIdx ++ [(tn, st.nextTerm)]
          nextTerm := st.nextTerm + 1 }
      have hstep : StepStmt st (.def_ tn fgs [.type rsn rdeps] none) st' (some (.definition nt decl none)) := by
        have h1 := StepStmt.defAbstract hhypEq helabB htermArr haddTerm
        simpa [st', hinv.nextTermEq, hctxEq] using h1
      have hnotTermIdx : tn ∉ st.termIdx.map Prod.fst := by rw [hinv.termIdxMap]; exact hfresh
      have htNamesNd' : (tNames ++ [tn]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hinv.termsNodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq; subst heq; exact hfresh ha
      have hinv' : PrintStateInv names ns (nt + 1) nth
          sortSig (fun i => if i = nt then some decl else termSig i)
          sNames (tNames ++ [tn]) thmNames st' :=
        { nextSortEq := hinv.nextSortEq
          nextTermEq := by simp [st', hinv.nextTermEq]
          nextThmEq := hinv.nextThmEq
          thmNamesEq := hinv.thmNamesEq
          sNamesEq := hinv.sNamesEq
          tNamesEq := by simp [st', tsNew, hinv.tNamesEq]
          sortIdxMap := hinv.sortIdxMap
          termIdxMap := by simp [st', hinv.termIdxMap]
          sortsNodup := hinv.sortsNodup
          termsNodup := htNamesNd'
          sortDom := hinv.sortDom
          termDom := fun tid h => by
            by_cases heq : tid = nt
            · omega
            · simp only [heq, ↓reduceIte] at h; have := hinv.termDom tid h; omega
          mathRel :=
            { leftEq := hinv.mathRel.leftEq
              rightEq := hinv.mathRel.rightEq
              constsNil := hinv.mathRel.constsNil
              notasNil := hinv.mathRel.notasNil
              infixesNil := hinv.mathRel.infixesNil
              coeNil := hinv.mathRel.coeNil
              sortsNodup := hinv.mathRel.sortsNodup
              termsNodup := by simp [st', tsNew, hinv.tNamesEq]; exact htNamesNd'
              sortBiject := hinv.mathRel.sortBiject
              termBiject := fun tid decl' htid => by
                by_cases heq : tid = nt
                · subst heq
                  simp only [↓reduceIte, Option.some.injEq] at htid; subst htid
                  refine ⟨tn, tsNew, hname, huser.1, ?_, List.mem_append_right _ List.mem_cons_self,
                    rfl, hlenA, hgetDA, rsn, hrsn, rfl⟩
                  simp only [st', hinv.nextTermEq]
                  rw [list_lookup_append_of_not_mem hnotTermIdx]; simp
                · simp only [heq, ↓reduceIte] at htid
                  obtain ⟨tn0, ts0, h1, h2, h3, h4, h5, h6, h7, r0, hr0, hr0'⟩ :=
                    hinv.mathRel.termBiject tid decl' htid
                  exact ⟨tn0, ts0, h1, h2, list_lookup_append_of_some h3,
                    List.mem_append_left _ h4, h5, h6, h7, r0, hr0, hr0'⟩ } }
      obtain ⟨stmtsR, hmapR, hvR, hascR, hstepsR⟩ := ih hinv'
      have hvStmt : ValidRawStmt (.def_ tn fgs [.type rsn rdeps] none) :=
        ⟨huser.1, hvD, .last hrsnId hrdepsOk⟩
      refine ⟨.def_ tn fgs [.type rsn rdeps] none :: stmtsR, ?_, ?_, ?_, .consSome hstep hstepsR⟩
      · simp [entryToRawStmt, hname, hfgs, hrsn, rdeps, hmapR, bind, Option.bind, pure]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hvStmt
        · exact hvR s htl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact isAsciiString_of_rawStmt_math hvStmt trivial trivial
        · exact hascR s htl
  | @defValue ns nt nth sortSig termSig sNames tNames thmNames decl body tn rinfo rest
      hname huser hfresh hctx hret hdeps hdumSorts hbodyTy hbodyDums _ ih =>
      have hsortLk : ∀ sid info, sortSig sid = some info →
          ∃ sn, names.sortName sid = some sn ∧ isIdTok sn = true ∧ st.sortIdx.lookup sn = some sid :=
        fun sid info h => let ⟨sn, h1, h2, h3, _⟩ := hinv.mathRel.sortBiject sid info h; ⟨sn, h1, h2, h3⟩
      obtain ⟨fgs, dgs, bout, hfgs, hdgs, _, hvD, _, helabB, hctxEq, hhypEq, hlenA, hgetDA,
          hndSc, hvarF, hvarD, hmemSc, hluMap⟩ :=
        elabVarBinders_printed_core hsortLk true decl.arguments body.dummies (fun h => by cases h) hctx hdumSorts
      obtain ⟨rsn, hrsn, hrsnId, hrsnLu, hrsnMem⟩ := hinv.mathRel.sortBiject decl.resultSort rinfo hret
      let rdeps := (finsetToSortedList decl.arguments.length decl.dependencies).map formalVarName
      have hrdepsOk : ∀ d ∈ rdeps, isIdTok d = true := fun d hd => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd; exact isIdTok_formalVarName k
      have hresRet : resolveDeps
          (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false)) rdeps =
          some decl.dependencies := by
        apply resolveDeps_finsetToSortedList
        · intro x hx; obtain ⟨hlt, _, _⟩ := hdeps x hx; exact hlt
        · intro x hx
          obtain ⟨hlt, bsx, hbx⟩ := hdeps x hx
          have h1 := hluMap x hlt; rw [hbx] at h1; exact h1
      have htermArr : elabTermArrow st.sortIdx
          (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
          [.type rsn rdeps] = some ([], [], decl.resultSort, rsn, decl.dependencies) := by
        simp [elabTermArrow, hrsnLu, hresRet]
      -- Elaborate the definition body expression via Section 2
      obtain ⟨se, hpreSe, hseTy, hsePt⟩ := preterm_hasType_to_sexpr hbodyTy
      have hscopeRel : PrintScopeRel (decl.arguments ++ body.dummies.map Binder.bound)
          names.sortName names.termName (fun k => some (defVarName decl.arguments.length k))
          bout.mathScope bout.varIdx :=
        { scopeNamesNodup := hndSc
          varBiject := fun i b hb => by
            have hilt : i < (decl.arguments ++ body.dummies.map Binder.bound).length :=
              (List.getElem?_eq_some_iff.mp hb).1
            by_cases hlt : i < decl.arguments.length
            · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hb
              have hbEq : decl.arguments[i]'hlt = b := Option.some.inj hb
              obtain ⟨snI, hsnI, hluI, hmemI⟩ := hvarF i hlt
              rw [hbEq] at hsnI hmemI
              exact ⟨formalVarName i, snI, by simp [defVarName, hlt], isIdTok_formalVarName i, hsnI, hluI, hmemI⟩
            · have hj : i - decl.arguments.length < body.dummies.length := by
                simp only [List.length_append, List.length_map] at hilt; omega
              rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), List.getElem?_map,
                List.getElem?_eq_getElem hj] at hb
              have hbEq : Binder.bound (body.dummies[i - decl.arguments.length]'hj) = b := Option.some.inj hb
              subst hbEq
              obtain ⟨snJ, hsnJ, hluJ, _, hmemJ⟩ := hvarD (i - decl.arguments.length) hj
              have hiEq : decl.arguments.length + (i - decl.arguments.length) = i := by omega
              rw [hiEq] at hluJ
              exact ⟨dummyVarName (i - decl.arguments.length), snJ, by simp [defVarName, hlt],
                isIdTok_dummyVarName _, hsnJ, hluJ, hmemJ⟩
          disjointTerms := fun tid tn' htn' hmem => by
            obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp hmem
            have hu := huserAll tid tn' htn'
            rcases hmemSc v hv with ⟨i, _, hi⟩ | ⟨j, _, hj⟩
            · exact isUserDeclName_ne_formal hu i (hvEq.symm.trans hi)
            · exact isUserDeclName_ne_dummy hu j (hvEq.symm.trans hj) }
      obtain ⟨mathStr, ee, sn0, hpm, hsn0, hascM, hmTok, helabM, hcoeM, hseEq⟩ :=
        printSExprMath_elabMathExpr hinv.mathRel hscopeRel hseTy
      have hsn0Eq : sn0 = rsn := Option.some.inj (hsn0.symm.trans hrsn)
      subst hsn0Eq
      -- Canonicalize the definition body back to exact `body`
      have hcanon : canonicalizeDefBody (bout.formalCtx.length + ([] : List Binder).length)
          (fun k => bout.dummySorts.lookup k) se = some body := by
        unfold canonicalizeDefBody
        rw [hctxEq, List.length_nil, Nat.add_zero, hbodyDums se hpreSe]
        have hmapD : (List.range' decl.arguments.length body.dummies.length).mapM
            (fun k => bout.dummySorts.lookup k) = some body.dummies := by
          have hrecD : ∀ (m : Nat) (hm : m ≤ body.dummies.length),
              (List.range' (decl.arguments.length + m) (body.dummies.length - m)).mapM
                (fun k => bout.dummySorts.lookup k) = some (body.dummies.drop m) := by
            intro m hm
            have hgo : ∀ (d m : Nat) (hd : m + d = body.dummies.length),
                (List.range' (decl.arguments.length + m) d).mapM
                  (fun k => bout.dummySorts.lookup k) = some (body.dummies.drop m) := by
              intro d
              induction d with
              | zero =>
                  intro m hd
                  have hmEq : m = body.dummies.length := by omega
                  subst hmEq; simp
              | succ d ihd =>
                  intro m hd
                  have hlt : m < body.dummies.length := by omega
                  rw [List.range'_succ, List.mapM_cons, List.drop_eq_getElem_cons hlt]
                  obtain ⟨_, _, _, hluD, _⟩ := hvarD m hlt
                  have hnext := ihd (m + 1) (by omega)
                  have heq : decl.arguments.length + m + 1 = decl.arguments.length + (m + 1) := by omega
                  rw [heq, hluD, hnext]; rfl
            exact hgo (body.dummies.length - m) m (by omega)
          have h0 := hrecD 0 (Nat.zero_le _)
          simpa using h0
        have hren : se.renameDummies decl.arguments.length
            (List.range' decl.arguments.length body.dummies.length) = some body.expression := by
          rw [← hsePt]
          exact sexpr_vars_lt_of_hasType hseTy decl.arguments.length body.dummies.length (by simp)
        simp (config := { zetaHave := true }) only [hmapD, hren, bind, Option.bind, pure]
      have hnotTerms : st.mathEnv.terms.any (·.name == tn) = false := by
        rw [List.any_eq_false]
        intro t ht
        have hne : t.name ≠ tn := fun heq => hfresh (by rw [← hinv.tNamesEq, ← heq]; exact List.mem_map_of_mem ht)
        simp [beq_false_of_ne hne]
      have hretInSorts : st.mathEnv.sorts.any (·.1 == sn0) = true :=
        List.any_eq_true.mpr ⟨(sn0, rinfo.provable), hrsnMem, by simp⟩
      have hargsInSorts : bout.argSigs.all (fun a => st.mathEnv.sorts.any (·.1 == a.1)) = true := by
        rw [List.all_eq_true]
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        have hk' : k < decl.arguments.length := by omega
        obtain ⟨infoK, hsortK⟩ := (hctx k hk').1
        obtain ⟨snK, hsnK, _, _, hmemK⟩ := hinv.mathRel.sortBiject _ infoK hsortK
        obtain ⟨snK', hsnK', hgetK⟩ := hgetDA k hk'
        have hsnEq : snK' = snK := Option.some.inj (hsnK'.symm.trans hsnK)
        subst hsnEq
        have hgetEq : bout.argSigs.getD k ("", false) = bout.argSigs[k]'hk := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hgetEq] at hgetK
        rw [hgetK]
        exact List.any_eq_true.mpr ⟨(snK', infoK.provable), hmemK, by simp⟩
      let tsNew : TermSig := ⟨tn, bout.argSigs, sn0⟩
      have haddTerm : envAddTerm st.mathEnv ⟨tn, bout.argSigs ++ [], sn0⟩ =
          .ok { st.mathEnv with terms := st.mathEnv.terms ++ [tsNew] } := by
        simp [envAddTerm, hnotTerms, hretInSorts, hargsInSorts, tsNew]
      let st' : SpecDeclEnv :=
        { st with
          mathEnv := { st.mathEnv with terms := st.mathEnv.terms ++ [tsNew] }
          termIdx := st.termIdx ++ [(tn, st.nextTerm)]
          nextTerm := st.nextTerm + 1 }
      have hstep : StepStmt st (.def_ tn (fgs ++ dgs) [.type sn0 rdeps] (some mathStr)) st'
          (some (.definition nt decl (some body))) := by
        have h1 := StepStmt.defValue hhypEq helabB htermArr helabM hcoeM hseEq hcanon haddTerm
        simpa [st', hinv.nextTermEq, hctxEq] using h1
      have hnotTermIdx : tn ∉ st.termIdx.map Prod.fst := by rw [hinv.termIdxMap]; exact hfresh
      have htNamesNd' : (tNames ++ [tn]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hinv.termsNodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq; subst heq; exact hfresh ha
      have hinv' : PrintStateInv names ns (nt + 1) nth
          sortSig (fun i => if i = nt then some decl else termSig i)
          sNames (tNames ++ [tn]) thmNames st' :=
        { nextSortEq := hinv.nextSortEq
          nextTermEq := by simp [st', hinv.nextTermEq]
          nextThmEq := hinv.nextThmEq
          thmNamesEq := hinv.thmNamesEq
          sNamesEq := hinv.sNamesEq
          tNamesEq := by simp [st', tsNew, hinv.tNamesEq]
          sortIdxMap := hinv.sortIdxMap
          termIdxMap := by simp [st', hinv.termIdxMap]
          sortsNodup := hinv.sortsNodup
          termsNodup := htNamesNd'
          sortDom := hinv.sortDom
          termDom := fun tid h => by
            by_cases heq : tid = nt
            · omega
            · simp only [heq, ↓reduceIte] at h; have := hinv.termDom tid h; omega
          mathRel :=
            { leftEq := hinv.mathRel.leftEq
              rightEq := hinv.mathRel.rightEq
              constsNil := hinv.mathRel.constsNil
              notasNil := hinv.mathRel.notasNil
              infixesNil := hinv.mathRel.infixesNil
              coeNil := hinv.mathRel.coeNil
              sortsNodup := hinv.mathRel.sortsNodup
              termsNodup := by simp [st', tsNew, hinv.tNamesEq]; exact htNamesNd'
              sortBiject := hinv.mathRel.sortBiject
              termBiject := fun tid decl' htid => by
                by_cases heq : tid = nt
                · subst heq
                  simp only [↓reduceIte, Option.some.injEq] at htid; subst htid
                  refine ⟨tn, tsNew, hname, huser.1, ?_, List.mem_append_right _ List.mem_cons_self,
                    rfl, hlenA, hgetDA, sn0, hrsn, rfl⟩
                  simp only [st', hinv.nextTermEq]
                  rw [list_lookup_append_of_not_mem hnotTermIdx]; simp
                · simp only [heq, ↓reduceIte] at htid
                  obtain ⟨tn0, ts0, h1, h2, h3, h4, h5, h6, h7, r0, hr0, hr0'⟩ :=
                    hinv.mathRel.termBiject tid decl' htid
                  exact ⟨tn0, ts0, h1, h2, list_lookup_append_of_some h3,
                    List.mem_append_left _ h4, h5, h6, h7, r0, hr0, hr0'⟩ } }
      obtain ⟨stmtsR, hmapR, hvR, hascR, hstepsR⟩ := ih hinv'
      have hvStmt : ValidRawStmt (.def_ tn (fgs ++ dgs) [.type sn0 rdeps] (some mathStr)) :=
        ⟨huser.1, hvD, .last hrsnId hrdepsOk, hmTok⟩
      have hprintBody : printPretermMath names.termName
          (fun k => some (defVarName decl.arguments.length k)) body.expression = some mathStr := by
        simp [printPretermMath, hpreSe, hpm]
      refine ⟨.def_ tn (fgs ++ dgs) [.type sn0 rdeps] (some mathStr) :: stmtsR, ?_, ?_, ?_, .consSome hstep hstepsR⟩
      · simp [entryToRawStmt, hname, hfgs, hdgs, hrsn, rdeps, hprintBody, hmapR, bind, Option.bind, pure]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hvStmt
        · exact hvR s htl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact isAsciiString_of_rawStmt_math hvStmt hascM trivial
        · exact hascR s htl
  | @axiomDecl ns nt nth sortSig termSig sNames tNames thmNames decl an rest
      hname hid hfresh hctx hhyps hconcl _ ih =>
      have hsortLk : ∀ sid info, sortSig sid = some info →
          ∃ sn, names.sortName sid = some sn ∧ isIdTok sn = true ∧ st.sortIdx.lookup sn = some sid :=
        fun sid info h => let ⟨sn, h1, h2, h3, _⟩ := hinv.mathRel.sortBiject sid info h; ⟨sn, h1, h2, h3⟩
      obtain ⟨fgs, dgs, bout, hfgs, hdgs, _, _, hvF, helabB, hctxEq, hhypEq, _, _,
          hndSc, hvarF, _, hmemSc, _⟩ :=
        elabVarBinders_printed_core hsortLk false decl.arguments [] (fun _ => rfl) hctx (fun _ h => by cases h)
      have hdgsNil : dgs = [] := by simp [dummiesToRawGroups, dummiesToRawGroupsFrom] at hdgs; exact hdgs
      subst hdgsNil; rw [List.append_nil] at helabB
      have hscopeRel : PrintScopeRel decl.arguments names.sortName names.termName
          (fun k => some (formalVarName k)) bout.mathScope bout.varIdx :=
        { scopeNamesNodup := hndSc
          varBiject := fun i b hb => by
            have hilt : i < decl.arguments.length := (List.getElem?_eq_some_iff.mp hb).1
            rw [List.getElem?_eq_getElem hilt] at hb
            have hbEq : decl.arguments[i]'hilt = b := Option.some.inj hb
            obtain ⟨snI, hsnI, hluI, hmemI⟩ := hvarF i hilt
            rw [hbEq] at hsnI hmemI
            exact ⟨formalVarName i, snI, rfl, isIdTok_formalVarName i, hsnI, hluI, hmemI⟩
          disjointTerms := fun tid tn' htn' hmem => by
            obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp hmem
            have hu := huserAll tid tn' htn'
            rcases hmemSc v hv with ⟨i, _, hi⟩ | ⟨j, hj, _⟩
            · exact isUserDeclName_ne_formal hu i (hvEq.symm.trans hi)
            · simp at hj }
      -- Print & elaborate hypotheses
      have hhypsElab : ∀ (hs : List Preterm),
          (∀ h ∈ hs, ∃ s info, sortSig s = some info ∧ info.provable = true ∧
            Preterm.HasType termSig decl.arguments h [] s) →
          ∃ hms,
            hs.mapM (printPretermMath names.termName (fun k => some (formalVarName k))) = some hms ∧
            (∀ m ∈ hms, IsAsciiString m ∧ isMathTokUtf8 m = true) ∧
            ElabFormulas st.mathEnv bout.mathScope (fun k => st.termIdx.lookup k) (fun k => bout.varIdx.lookup k) hms hs := by
        intro hs hhs
        induction hs with
        | nil => exact ⟨[], rfl, by simp, .nil⟩
        | cons h hr ihr =>
            obtain ⟨s, info, hsortS, hprovS, htyH⟩ := hhs h List.mem_cons_self
            obtain ⟨se, hpreSe, hseTy, hsePt⟩ := preterm_hasType_to_sexpr htyH
            obtain ⟨m, ee, hpm, hascM, hmTok, helF, hseEq⟩ :=
              printSExprMath_elabFormula hinv.mathRel hscopeRel hsortS hprovS hseTy
            obtain ⟨hmsR, hmapR, hvalidR, helR⟩ := ihr (fun x hx => hhs x (List.mem_cons_of_mem _ hx))
            refine ⟨m :: hmsR, ?_, ?_, ?_⟩
            · simp [printPretermMath, hpreSe, hpm, hmapR, bind, Option.bind, pure]
            · intro u hu; rcases List.mem_cons.mp hu with rfl | htl
              · exact ⟨hascM, hmTok⟩
              · exact hvalidR u htl
            · rw [← hsePt]
              exact .cons helF hseEq helR
      obtain ⟨hms, hmapHyps, hhypsValid, hhypsEl⟩ := hhypsElab decl.hypotheses hhyps
      -- Print & elaborate conclusion
      obtain ⟨sc, infoc, hsortC, hprovC, htyC⟩ := hconcl
      obtain ⟨seC, hpreC, hseTyC, hsePtC⟩ := preterm_hasType_to_sexpr htyC
      obtain ⟨cm, eeC, hpmC, hascC, hmTokC, helC, hseEqC⟩ :=
        printSExprMath_elabFormula hinv.mathRel hscopeRel hsortC hprovC hseTyC
      have hprintC : printPretermMath names.termName (fun k => some (formalVarName k)) decl.conclusion = some cm := by
        simp [printPretermMath, hpreC, hpmC]
      -- Formula arrow elaboration & validity
      have hfarrowEl : ∀ (ms : List String) (had : Bool),
          elabFormulaArrow st.sortIdx
            (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
            had (ms.map RawArrowItem.formula ++ [.formula cm]) = some ([], ms, cm) := by
        intro ms
        induction ms with
        | nil => intro had; rfl
        | cons m mr ihms =>
            intro had
            cases mr with
            | nil => simp [elabFormulaArrow]
            | cons m2 mr2 =>
                have hnext := ihms true
                simp only [List.map_cons, List.cons_append, elabFormulaArrow] at hnext ⊢
                rw [hnext]; rfl
      have hvalidFArrow : ∀ (ms : List String), (∀ m ∈ ms, isMathTokUtf8 m = true) →
          ValidFArrow (ms.map RawArrowItem.formula ++ [.formula cm]) := by
        intro ms hmsV
        induction ms with
        | nil => exact .last hmTokC
        | cons m mr ihms =>
            exact .hyp (hmsV m List.mem_cons_self) (ihms fun u hu => hmsV u (List.mem_cons_of_mem _ hu))
      let st' : SpecDeclEnv := { st with thmNames := st.thmNames ++ [an], nextThm := st.nextThm + 1 }
      have hstep : StepStmt st (.axiom_ an fgs (hms.map RawArrowItem.formula ++ [.formula cm])) st'
          (some (.axiomDecl nth decl)) := by
        have h1 := StepStmt.axiom_ (hfresh := by rw [hinv.thmNamesEq]; exact hfresh)
          helabB (by rw [hhypEq]; exact hfarrowEl hms false)
          (by rw [hhypEq]; exact hhypsEl) helC hseEqC
        simpa [st', hinv.nextThmEq, hctxEq, hsePtC] using h1
      have hinv' : PrintStateInv names ns nt (nth + 1) sortSig termSig sNames tNames (thmNames ++ [an]) st' :=
        { nextSortEq := hinv.nextSortEq
          nextTermEq := hinv.nextTermEq
          nextThmEq := by simp [st', hinv.nextThmEq]
          thmNamesEq := by simp [st', hinv.thmNamesEq]
          sNamesEq := hinv.sNamesEq
          tNamesEq := hinv.tNamesEq
          sortIdxMap := hinv.sortIdxMap
          termIdxMap := hinv.termIdxMap
          sortsNodup := hinv.sortsNodup
          termsNodup := hinv.termsNodup
          sortDom := hinv.sortDom
          termDom := hinv.termDom
          mathRel := hinv.mathRel }
      obtain ⟨stmtsR, hmapR, hvR, hascR, hstepsR⟩ := ih hinv'
      have hvStmt : ValidRawStmt (.axiom_ an fgs (hms.map RawArrowItem.formula ++ [.formula cm])) :=
        ⟨hid, fun g hg => (hvF g hg).1, hvalidFArrow hms (fun m hm => (hhypsValid m hm).2)⟩
      refine ⟨.axiom_ an fgs (hms.map RawArrowItem.formula ++ [.formula cm]) :: stmtsR,
        ?_, ?_, ?_, .consSome hstep hstepsR⟩
      · simp [entryToRawStmt, hname, hfgs, hmapHyps, hprintC, hmapR, bind, Option.bind, pure]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hvStmt
        · exact hvR s htl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact isAsciiString_of_rawStmt_math hvStmt
            (fun m hm => by
              simp only [List.mem_append, List.mem_map, List.mem_singleton] at hm
              rcases hm with ⟨m', hm', hmEq⟩ | hmEq
              · cases hmEq; exact (hhypsValid m hm').1
              · cases hmEq; exact hascC)
            (fun g hg => (hvF g hg).2)
        · exact hascR s htl
  | @theoremDecl ns nt nth sortSig termSig sNames tNames thmNames decl tn rest
      hname hid hfresh hctx hhyps hconcl _ ih =>
      have hsortLk : ∀ sid info, sortSig sid = some info →
          ∃ sn, names.sortName sid = some sn ∧ isIdTok sn = true ∧ st.sortIdx.lookup sn = some sid :=
        fun sid info h => let ⟨sn, h1, h2, h3, _⟩ := hinv.mathRel.sortBiject sid info h; ⟨sn, h1, h2, h3⟩
      obtain ⟨fgs, dgs, bout, hfgs, hdgs, _, _, hvF, helabB, hctxEq, hhypEq, _, _,
          hndSc, hvarF, _, hmemSc, _⟩ :=
        elabVarBinders_printed_core hsortLk false decl.arguments [] (fun _ => rfl) hctx (fun _ h => by cases h)
      have hdgsNil : dgs = [] := by simp [dummiesToRawGroups, dummiesToRawGroupsFrom] at hdgs; exact hdgs
      subst hdgsNil; rw [List.append_nil] at helabB
      have hscopeRel : PrintScopeRel decl.arguments names.sortName names.termName
          (fun k => some (formalVarName k)) bout.mathScope bout.varIdx :=
        { scopeNamesNodup := hndSc
          varBiject := fun i b hb => by
            have hilt : i < decl.arguments.length := (List.getElem?_eq_some_iff.mp hb).1
            rw [List.getElem?_eq_getElem hilt] at hb
            have hbEq : decl.arguments[i]'hilt = b := Option.some.inj hb
            obtain ⟨snI, hsnI, hluI, hmemI⟩ := hvarF i hilt
            rw [hbEq] at hsnI hmemI
            exact ⟨formalVarName i, snI, rfl, isIdTok_formalVarName i, hsnI, hluI, hmemI⟩
          disjointTerms := fun tid tn' htn' hmem => by
            obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp hmem
            have hu := huserAll tid tn' htn'
            rcases hmemSc v hv with ⟨i, _, hi⟩ | ⟨j, hj, _⟩
            · exact isUserDeclName_ne_formal hu i (hvEq.symm.trans hi)
            · simp at hj }
      have hhypsElab : ∀ (hs : List Preterm),
          (∀ h ∈ hs, ∃ s info, sortSig s = some info ∧ info.provable = true ∧
            Preterm.HasType termSig decl.arguments h [] s) →
          ∃ hms,
            hs.mapM (printPretermMath names.termName (fun k => some (formalVarName k))) = some hms ∧
            (∀ m ∈ hms, IsAsciiString m ∧ isMathTokUtf8 m = true) ∧
            ElabFormulas st.mathEnv bout.mathScope (fun k => st.termIdx.lookup k) (fun k => bout.varIdx.lookup k) hms hs := by
        intro hs hhs
        induction hs with
        | nil => exact ⟨[], rfl, by simp, .nil⟩
        | cons h hr ihr =>
            obtain ⟨s, info, hsortS, hprovS, htyH⟩ := hhs h List.mem_cons_self
            obtain ⟨se, hpreSe, hseTy, hsePt⟩ := preterm_hasType_to_sexpr htyH
            obtain ⟨m, ee, hpm, hascM, hmTok, helF, hseEq⟩ :=
              printSExprMath_elabFormula hinv.mathRel hscopeRel hsortS hprovS hseTy
            obtain ⟨hmsR, hmapR, hvalidR, helR⟩ := ihr (fun x hx => hhs x (List.mem_cons_of_mem _ hx))
            refine ⟨m :: hmsR, ?_, ?_, ?_⟩
            · simp [printPretermMath, hpreSe, hpm, hmapR, bind, Option.bind, pure]
            · intro u hu; rcases List.mem_cons.mp hu with rfl | htl
              · exact ⟨hascM, hmTok⟩
              · exact hvalidR u htl
            · rw [← hsePt]
              exact .cons helF hseEq helR
      obtain ⟨hms, hmapHyps, hhypsValid, hhypsEl⟩ := hhypsElab decl.hypotheses hhyps
      obtain ⟨sc, infoc, hsortC, hprovC, htyC⟩ := hconcl
      obtain ⟨seC, hpreC, hseTyC, hsePtC⟩ := preterm_hasType_to_sexpr htyC
      obtain ⟨cm, eeC, hpmC, hascC, hmTokC, helC, hseEqC⟩ :=
        printSExprMath_elabFormula hinv.mathRel hscopeRel hsortC hprovC hseTyC
      have hprintC : printPretermMath names.termName (fun k => some (formalVarName k)) decl.conclusion = some cm := by
        simp [printPretermMath, hpreC, hpmC]
      have hfarrowEl : ∀ (ms : List String) (had : Bool),
          elabFormulaArrow st.sortIdx
            (bout.varIdx.map fun (nm, i) => (nm, i, (bout.argSigs[i]?.map Prod.snd).getD false))
            had (ms.map RawArrowItem.formula ++ [.formula cm]) = some ([], ms, cm) := by
        intro ms
        induction ms with
        | nil => intro had; rfl
        | cons m mr ihms =>
            intro had
            cases mr with
            | nil => simp [elabFormulaArrow]
            | cons m2 mr2 =>
                have hnext := ihms true
                simp only [List.map_cons, List.cons_append, elabFormulaArrow] at hnext ⊢
                rw [hnext]; rfl
      have hvalidFArrow : ∀ (ms : List String), (∀ m ∈ ms, isMathTokUtf8 m = true) →
          ValidFArrow (ms.map RawArrowItem.formula ++ [.formula cm]) := by
        intro ms hmsV
        induction ms with
        | nil => exact .last hmTokC
        | cons m mr ihms =>
            exact .hyp (hmsV m List.mem_cons_self) (ihms fun u hu => hmsV u (List.mem_cons_of_mem _ hu))
      let st' : SpecDeclEnv := { st with thmNames := st.thmNames ++ [tn], nextThm := st.nextThm + 1 }
      have hstep : StepStmt st (.theorem_ tn fgs (hms.map RawArrowItem.formula ++ [.formula cm])) st'
          (some (.theoremDecl nth decl)) := by
        have h1 := StepStmt.theorem_ (hfresh := by rw [hinv.thmNamesEq]; exact hfresh)
          helabB (by rw [hhypEq]; exact hfarrowEl hms false)
          (by rw [hhypEq]; exact hhypsEl) helC hseEqC
        simpa [st', hinv.nextThmEq, hctxEq, hsePtC] using h1
      have hinv' : PrintStateInv names ns nt (nth + 1) sortSig termSig sNames tNames (thmNames ++ [tn]) st' :=
        { nextSortEq := hinv.nextSortEq
          nextTermEq := hinv.nextTermEq
          nextThmEq := by simp [st', hinv.nextThmEq]
          thmNamesEq := by simp [st', hinv.thmNamesEq]
          sNamesEq := hinv.sNamesEq
          tNamesEq := hinv.tNamesEq
          sortIdxMap := hinv.sortIdxMap
          termIdxMap := hinv.termIdxMap
          sortsNodup := hinv.sortsNodup
          termsNodup := hinv.termsNodup
          sortDom := hinv.sortDom
          termDom := hinv.termDom
          mathRel := hinv.mathRel }
      obtain ⟨stmtsR, hmapR, hvR, hascR, hstepsR⟩ := ih hinv'
      have hvStmt : ValidRawStmt (.theorem_ tn fgs (hms.map RawArrowItem.formula ++ [.formula cm])) :=
        ⟨hid, fun g hg => (hvF g hg).1, hvalidFArrow hms (fun m hm => (hhypsValid m hm).2)⟩
      refine ⟨.theorem_ tn fgs (hms.map RawArrowItem.formula ++ [.formula cm]) :: stmtsR,
        ?_, ?_, ?_, .consSome hstep hstepsR⟩
      · simp [entryToRawStmt, hname, hfgs, hmapHyps, hprintC, hmapR, bind, Option.bind, pure]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hvStmt
        · exact hvR s htl
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact isAsciiString_of_rawStmt_math hvStmt
            (fun m hm => by
              simp only [List.mem_append, List.mem_map, List.mem_singleton] at hm
              rcases hm with ⟨m', hm', hmEq⟩ | hmEq
              · cases hmEq; exact (hhypsValid m hm').1
              · cases hmEq; exact hascC)
            (fun g hg => (hvF g hg).2)
        · exact hascR s htl

/-- **Whole-File Concrete-Syntax Round-Trip Theorem (`printSpecEntries_specFileMeaning`):**
Every well-formed `List Kernel.SpecificationEntry` prints via `printSpecEntries` to an ASCII
`.mm0` text string whose UTF-8 bytes satisfy `SpecFileMeaning` for the exact original entries,
and uniquely determine those entries. -/
theorem printSpecEntries_specFileMeaning
    {names : SpecNames} {entries : List SpecificationEntry}
    (hwf : PrintSpecWF names entries) :
    ∃ text : String,
      printSpecEntries names entries = some text ∧
      IsAsciiString text ∧
      SpecFileMeaning text.toUTF8.toList entries ∧
      (∀ entries', SpecFileMeaning text.toUTF8.toList entries' → entries' = entries) := by
  let st0 : SpecDeclEnv := { SpecDeclEnv.empty with mathEnv := { left := [40], right := [41] } }
  have hdelim : StepStmt SpecDeclEnv.empty (.delimiter "$($" "$)$") st0 none := by
    apply StepStmt.delimiter
    rfl
  have hinv0 : PrintStateInv names 0 0 0 (fun _ => none) (fun _ => none) [] [] [] st0 :=
    { nextSortEq := rfl
      nextTermEq := rfl
      nextThmEq := rfl
      thmNamesEq := rfl
      sNamesEq := rfl
      tNamesEq := rfl
      sortIdxMap := rfl
      termIdxMap := rfl
      sortsNodup := List.nodup_nil
      termsNodup := List.nodup_nil
      sortDom := fun _ h => absurd rfl h
      termDom := fun _ h => absurd rfl h
      mathRel :=
        { leftEq := rfl
          rightEq := rfl
          constsNil := rfl
          notasNil := rfl
          infixesNil := rfl
          coeNil := rfl
          sortsNodup := List.nodup_nil
          termsNodup := List.nodup_nil
          sortBiject := fun _ _ h => by cases h
          termBiject := fun _ _ h => by cases h } }
  obtain ⟨bodyStmts, hmapBody, hvBody, hascBody, hstepsBody⟩ :=
    printSpecWFAt_roundTrip hwf.1 hwf.2 hinv0
  let allStmts := RawStmt.delimiter "$($" "$)$" :: bodyStmts
  have hspecStmts : specEntriesToRawStmts names entries = some allStmts := by
    simp [specEntriesToRawStmts, hmapBody, allStmts]
  have hvDelim : ValidRawStmt (.delimiter "$($" "$)$") := ⟨by decide, by decide⟩
  have hvAll : ∀ s ∈ allStmts, ValidRawStmt s := fun s hs =>
    (List.mem_cons.mp hs).elim (fun h => h ▸ hvDelim) (hvBody s)
  have hascAll : ∀ s ∈ allStmts, ∀ t ∈ rawStmtTokens s, isMathTokUtf8 t = true → IsAsciiString t := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | htl
    · exact isAsciiString_of_rawStmt_math hvDelim
        ⟨fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl <;> decide,
         fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl <;> decide⟩ trivial
    · exact hascBody s htl
  have hascText : IsAsciiString (printRawStmts allStmts) := isAsciiString_printRawStmts hvAll hascAll
  have hutf8 : (printRawStmts allStmts).toUTF8.toList = rawStringToBytes (printRawStmts allStmts) :=
    ascii_toUTF8_eq_rawStringToBytes hascText
  have hstage1 : Stage1Reads (rawStringToBytes (printRawStmts allStmts)) allStmts :=
    (printRawStmts_stage1Reads allStmts hvAll).1
  have hmeaning : SpecFileMeaning (printRawStmts allStmts).toUTF8.toList entries := by
    rw [hutf8]
    exact ⟨allStmts, hstage1, .consNone hdelim hstepsBody⟩
  refine ⟨printRawStmts allStmts, by simp [printSpecEntries, hspecStmts], hascText, hmeaning,
    fun _ h' => specFileMeaning_unique h' hmeaning⟩

/-- **End-to-End Printer + Executable Verifier Composition Theorem (`printSpecEntries_verify_sound`):**
If `printSpecEntries` prints a well-formed `List Kernel.SpecificationEntry` to `text` and Phase D.3's
executable byte-level verifier `specVerifyBytes?` accepts a proof stream `decls` against `text.toUTF8.toList`
producing `theory`, then `Kernel.SpecificationAdmission.verify? entries decls = some theory`,
`Runs ⟨{}, entries⟩ decls ⟨theory, []⟩`, `Theory.WellFormed theory`, and the axiom payload matches
`entries` identically. -/
theorem printSpecEntries_verify_sound
    {names : SpecNames} {entries : List SpecificationEntry} {text : String}
    {decls : List ProofDeclaration} {theory : Theory}
    (hwf : PrintSpecWF names entries)
    (hprint : printSpecEntries names entries = some text)
    (hverify : specVerifyBytes? text.toUTF8.toList decls = some theory) :
    Kernel.SpecificationAdmission.verify? entries decls = some theory ∧
    Kernel.SpecificationAdmission.Runs ⟨{}, entries⟩ decls ⟨theory, []⟩ ∧
    Kernel.Theory.WellFormed theory ∧
    Kernel.SpecificationAdmission.declarationAxioms decls =
      Kernel.SpecificationAdmission.specificationAxioms entries := by
  obtain ⟨text', hprint', _, hmeaning, huniq⟩ := printSpecEntries_specFileMeaning hwf
  rw [hprint] at hprint'
  cases Option.some.inj hprint'
  obtain ⟨entries', hmeaning', _, hver, hruns, hwfT, hax⟩ := specVerifyBytes?_sound hverify
  have heq : entries' = entries := huniq entries' hmeaning'
  subst heq
  exact ⟨hver, hruns, hwfT, hax⟩

end Mettapedia.Languages.MM0.SpecPrinterRoundTrip

end
