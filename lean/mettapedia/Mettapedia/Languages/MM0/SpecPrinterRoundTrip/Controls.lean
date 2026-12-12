module

public import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.WholeFile

public meta import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.WholeFile
import all Mettapedia.Languages.MM0.SpecPrinterRoundTrip.WholeFile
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
import all Init.Prelude
@[expose] public section

/-!
# Kernel-Checked Positive & Negative Controls for `.mm0` Printer Round-Trip (Phase D.4, Layer 4)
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

/-! ## Section 4: Kernel-Checked Positive & Negative Controls -/

mutual
  /-- Kernel-reducible structural mirror of `firstOccDummiesAcc` (avoids `Acc.rec` in `decide +kernel`). -/
  private def firstOccDummiesAccK (nargs : Nat) (acc : List Nat) : SExpr → List Nat
    | .var v => if nargs ≤ v && !acc.contains v then acc ++ [v] else acc
    | .app _ args => firstOccDummiesAccListK nargs acc args

  private def firstOccDummiesAccListK (nargs : Nat) (acc : List Nat) : List SExpr → List Nat
    | [] => acc
    | e :: rest => firstOccDummiesAccListK nargs (firstOccDummiesAccK nargs acc e) rest
end

private theorem firstOccDummiesAcc_eq_K :
    ∀ (e : SExpr) (nargs : Nat) (acc : List Nat),
      firstOccDummiesAcc nargs acc e = firstOccDummiesAccK nargs acc e
  | .var v, nargs, acc => by simp [firstOccDummiesAcc, firstOccDummiesAccK]
  | .app tid args, nargs, acc => by
      rw [firstOccDummiesAcc, firstOccDummiesAccK]
      have hfold : ∀ (es : List SExpr) (a : List Nat),
          (∀ e ∈ es, ∀ acc', firstOccDummiesAcc nargs acc' e = firstOccDummiesAccK nargs acc' e) →
          es.foldl (firstOccDummiesAcc nargs) a = firstOccDummiesAccListK nargs a es := by
        intro es
        induction es with
        | nil => intro a _; rfl
        | cons e rest ih =>
            intro a he
            simp only [List.foldl_cons, firstOccDummiesAccListK]
            rw [he e List.mem_cons_self a]
            exact ih _ (fun x hx => he x (List.mem_cons_of_mem _ hx))
      exact hfold args acc (fun e he acc' => firstOccDummiesAcc_eq_K e nargs acc')

private theorem firstOccDummies_eq_K :
    firstOccDummies = fun nargs e => firstOccDummiesAccK nargs [] e := by
  funext nargs e
  exact firstOccDummiesAcc_eq_K e nargs []

def ctrlD4Names : SpecNames where
  sortName
    | 0 => some "wff"
    | 1 => some "nat"
    | 2 => some "psf"
    | _ => none
  termName
    | 0 => some "im"
    | 1 => some "all"
    | 2 => some "iddef"
    | 3 => some "absdef"
    | 4 => some "binddef"
    | _ => none
  thmName
    | 0 => some "ax_id"
    | 1 => some "thm_id"
    | _ => none

def ctrlD4WffInfo : SortInfo := ⟨false, false, true, false⟩
def ctrlD4NatInfo : SortInfo := ⟨false, false, false, false⟩
def ctrlD4PsfInfo : SortInfo := ⟨true, true, false, true⟩
def ctrlD4ImDecl : TermDecl := ⟨[.regular 0 ∅, .regular 0 ∅], 0, ∅⟩
def ctrlD4AllDecl : TermDecl := ⟨[.bound 1, .regular 0 ∅], 0, ∅⟩
def ctrlD4IdDefDecl : TermDecl := ⟨[.regular 0 ∅], 0, ∅⟩
def ctrlD4IdDefBody : Definition.Body := ⟨[], .app (.app (.term 0) (.var 0)) (.var 0)⟩
def ctrlD4AbsDefDecl : TermDecl := ⟨[.regular 0 ∅], 0, ∅⟩
def ctrlD4AbsDefActualBody : Definition.Body := ⟨[], .var 0⟩
def ctrlD4BindDefDecl : TermDecl := ⟨[.regular 0 ∅], 0, ∅⟩
def ctrlD4BindDefBody : Definition.Body := ⟨[1], .app (.app (.term 1) (.var 1)) (.var 0)⟩
def ctrlD4ThmDecl : TheoremDecl := ⟨[.regular 0 ∅], [.var 0], .var 0⟩

def ctrlD4Entries : List SpecificationEntry :=
  [ .sort 0 ctrlD4WffInfo
  , .sort 1 ctrlD4NatInfo
  , .sort 2 ctrlD4PsfInfo
  , .term 0 ctrlD4ImDecl
  , .term 1 ctrlD4AllDecl
  , .definition 2 ctrlD4IdDefDecl (some ctrlD4IdDefBody)
  , .definition 3 ctrlD4AbsDefDecl none
  , .definition 4 ctrlD4BindDefDecl (some ctrlD4BindDefBody)
  , .axiomDecl 0 ctrlD4ThmDecl
  , .theoremDecl 1 ctrlD4ThmDecl ]

def ctrlD4Decls : List ProofDeclaration :=
  [ ⟨.sort 0 ctrlD4WffInfo, false⟩
  , ⟨.sort 1 ctrlD4NatInfo, false⟩
  , ⟨.sort 2 ctrlD4PsfInfo, false⟩
  , ⟨.term 0 ctrlD4ImDecl, false⟩
  , ⟨.term 1 ctrlD4AllDecl, false⟩
  , ⟨.definition 2 ctrlD4IdDefDecl ctrlD4IdDefBody, false⟩
  , ⟨.definition 3 ctrlD4AbsDefDecl ctrlD4AbsDefActualBody, false⟩
  , ⟨.definition 4 ctrlD4BindDefDecl ctrlD4BindDefBody, false⟩
  , ⟨.axiomDecl 0 ctrlD4ThmDecl, false⟩
  , ⟨.theoremDecl 1 ctrlD4ThmDecl [] (.hyp 0), false⟩ ]

private theorem ctrlD4Entries_wf : PrintSpecWF ctrlD4Names ctrlD4Entries := by
  refine ⟨?_, ?_⟩
  · intro tid tn htn
    match tid with
    | 0 => simp [ctrlD4Names] at htn; subst htn; exact ⟨by decide, by decide, by decide⟩
    | 1 => simp [ctrlD4Names] at htn; subst htn; exact ⟨by decide, by decide, by decide⟩
    | 2 => simp [ctrlD4Names] at htn; subst htn; exact ⟨by decide, by decide, by decide⟩
    | 3 => simp [ctrlD4Names] at htn; subst htn; exact ⟨by decide, by decide, by decide⟩
    | 4 => simp [ctrlD4Names] at htn; subst htn; exact ⟨by decide, by decide, by decide⟩
    | _ + 5 => simp [ctrlD4Names] at htn
  · refine PrintSpecWFAt.sort (sn := "wff") rfl (by decide) (by decide) ?_
    refine PrintSpecWFAt.sort (sn := "nat") rfl (by decide) (by decide) ?_
    refine PrintSpecWFAt.sort (sn := "psf") rfl (by decide) (by decide) ?_
    refine PrintSpecWFAt.term (tn := "im") (rinfo := ctrlD4WffInfo) rfl
      ⟨by decide, by decide, by decide⟩ (by decide) ?_ rfl (fun _ h => by simp [ctrlD4ImDecl] at h) ?_
    · intro i hi
      match i with
      | 0 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | 1 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | _ + 2 => simp [ctrlD4ImDecl] at hi
    refine PrintSpecWFAt.term (tn := "all") (rinfo := ctrlD4WffInfo) rfl
      ⟨by decide, by decide, by decide⟩ (by decide) ?_ rfl (fun _ h => by simp [ctrlD4AllDecl] at h) ?_
    · intro i hi
      match i with
      | 0 => exact ⟨⟨ctrlD4NatInfo, rfl⟩, fun _ _ h => by cases h⟩
      | 1 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | _ + 2 => simp [ctrlD4AllDecl] at hi
    refine PrintSpecWFAt.defValue (tn := "iddef") (rinfo := ctrlD4WffInfo) rfl
      ⟨by decide, by decide, by decide⟩ (by decide) ?_ rfl (fun _ h => by simp [ctrlD4IdDefDecl] at h)
      (fun _ h => by cases h) ?_ ?_ ?_
    · intro i hi
      match i with
      | 0 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | _ + 1 => simp [ctrlD4IdDefDecl] at hi
    · exact Preterm.HasType.regular
        (Preterm.HasType.regular (Preterm.HasType.term (declaration := ctrlD4ImDecl) rfl)
          (Preterm.HasType.var (binder := .regular 0 ∅) rfl))
        (Preterm.HasType.var (binder := .regular 0 ∅) rfl)
    · intro se hse
      simp [ctrlD4IdDefBody, pretermToSExpr?] at hse; subst hse
      simp [ctrlD4IdDefDecl, ctrlD4IdDefBody, firstOccDummies_eq_K, firstOccDummiesAccK, firstOccDummiesAccListK]
    refine PrintSpecWFAt.defAbstract (tn := "absdef") (rinfo := ctrlD4WffInfo) rfl
      ⟨by decide, by decide, by decide⟩ (by decide) ?_ rfl (fun _ h => by simp [ctrlD4AbsDefDecl] at h) ?_
    · intro i hi
      match i with
      | 0 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | _ + 1 => simp [ctrlD4AbsDefDecl] at hi
    refine PrintSpecWFAt.defValue (tn := "binddef") (rinfo := ctrlD4WffInfo) rfl
      ⟨by decide, by decide, by decide⟩ (by decide) ?_ rfl (fun _ h => by simp [ctrlD4BindDefDecl] at h)
      (fun ds hds => by simp [ctrlD4BindDefBody] at hds; subst hds; exact ⟨ctrlD4NatInfo, rfl⟩) ?_ ?_ ?_
    · intro i hi
      match i with
      | 0 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | _ + 1 => simp [ctrlD4BindDefDecl] at hi
    · exact Preterm.HasType.regular
        (Preterm.HasType.bound (Preterm.HasType.term (declaration := ctrlD4AllDecl) rfl) rfl)
        (Preterm.HasType.var (binder := .regular 0 ∅) rfl)
    · intro se hse
      simp [ctrlD4BindDefBody, pretermToSExpr?] at hse; subst hse
      simp [ctrlD4BindDefDecl, ctrlD4BindDefBody, firstOccDummies_eq_K, firstOccDummiesAccK, firstOccDummiesAccListK]
    refine PrintSpecWFAt.axiomDecl (an := "ax_id") rfl (by decide) (by decide) ?_ ?_ ?_ ?_
    · intro i hi
      match i with
      | 0 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | _ + 1 => simp [ctrlD4ThmDecl] at hi
    · intro h hh
      simp [ctrlD4ThmDecl] at hh; subst hh
      exact ⟨0, ctrlD4WffInfo, rfl, rfl, Preterm.HasType.var (binder := .regular 0 ∅) rfl⟩
    · exact ⟨0, ctrlD4WffInfo, rfl, rfl, Preterm.HasType.var (binder := .regular 0 ∅) rfl⟩
    refine PrintSpecWFAt.theoremDecl (tn := "thm_id") rfl (by decide) (by decide) ?_ ?_ ?_ .nil
    · intro i hi
      match i with
      | 0 => exact ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => by cases h; simp at hd⟩
      | _ + 1 => simp [ctrlD4ThmDecl] at hi
    · intro h hh
      simp [ctrlD4ThmDecl] at hh; subst hh
      exact ⟨0, ctrlD4WffInfo, rfl, rfl, Preterm.HasType.var (binder := .regular 0 ∅) rfl⟩
    · exact ⟨0, ctrlD4WffInfo, rfl, rfl, Preterm.HasType.var (binder := .regular 0 ∅) rfl⟩

private theorem finsetToSortedList_empty (n : Nat) : finsetToSortedList n ∅ = [] := by
  simp [finsetToSortedList]

private theorem finsetToSortedList_singleton_zero (n : Nat) :
    finsetToSortedList (n + 1) ({0} : Finset Nat) = [0] := by
  have h : ∀ k : Nat, (List.range' 1 k).filter (fun x => decide (x = 0)) = [] := by
    intro k
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_range'] at hx
    simp; omega
  unfold finsetToSortedList
  rw [List.range_eq_range', List.range'_succ]
  simp only [List.filter_cons, Finset.mem_singleton, decide_true, ↓reduceIte,
    Nat.zero_add, List.cons.injEq, true_and]
  exact h n

private def ctrlD4ExpectedText : String :=
  "delimiter $($ $)$ ;\n" ++
  "provable sort wff ;\n" ++
  "sort nat ;\n" ++
  "pure strict free sort psf ;\n" ++
  "term im ( v_0 : wff ) ( v_1 : wff ) : wff ;\n" ++
  "term all { v_0 : nat } ( v_1 : wff ) : wff ;\n" ++
  "def iddef ( v_0 : wff ) : wff = $ ( im v_0 v_0 ) $ ;\n" ++
  "def absdef ( v_0 : wff ) : wff ;\n" ++
  "def binddef ( v_0 : wff ) { . d_0 : nat } : wff = $ ( all d_0 v_0 ) $ ;\n" ++
  "axiom ax_id ( v_0 : wff ) : $ v_0 $ > $ v_0 $ ;\n" ++
  "theorem thm_id ( v_0 : wff ) : $ v_0 $ > $ v_0 $ ;"

private theorem ctrlD4_print_eq :
    printSpecEntries ctrlD4Names ctrlD4Entries = some ctrlD4ExpectedText := by
  simp only [printSpecEntries, specEntriesToRawStmts, ctrlD4Entries, List.mapM_cons, List.mapM_nil,
    entryToRawStmt, ctrlD4Names, ctrlD4WffInfo, ctrlD4NatInfo, ctrlD4PsfInfo, ctrlD4ImDecl, ctrlD4AllDecl,
    ctrlD4IdDefDecl, ctrlD4IdDefBody, ctrlD4AbsDefDecl, ctrlD4BindDefDecl, ctrlD4BindDefBody,
    ctrlD4ThmDecl, contextToRawGroups, contextToRawGroupsFrom, binderToRawGroup,
    dummiesToRawGroups, dummiesToRawGroupsFrom, printPretermMath, pretermToSExpr?,
    printSExprMath, sexprMathTokens, sexprListMathTokens,
    finsetToSortedList_empty,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
    bind, Option.bind, pure, Option.map_some]
  rfl

/-- **Positive Control 1 (Whole-File Print → `SpecFileMeaning` → `specVerifyBytes?` → Kernel Admission):**
Exercises all 4 sort modifiers (`pure`, `strict`, `provable`, `free`), bound & regular binders,
abstract `def`, concrete `def` without dummies, concrete `def` with canonical bound dummy variable,
`axiom` with hypothesis, and `theorem` with hypothesis & proof — instantiating BOTH
`printSpecEntries_specFileMeaning` AND `printSpecEntries_verify_sound` with executable verification
proved by `decide +kernel`. -/
theorem ctrl_d4_spec_entries_roundtrip_positive :
    ∃ text theory,
      printSpecEntries ctrlD4Names ctrlD4Entries = some text ∧
      IsAsciiString text ∧
      SpecFileMeaning text.toUTF8.toList ctrlD4Entries ∧
      specVerifyBytes? text.toUTF8.toList ctrlD4Decls = some theory ∧
      Kernel.SpecificationAdmission.verify? ctrlD4Entries ctrlD4Decls = some theory ∧
      Kernel.Theory.WellFormed theory ∧
      Kernel.SpecificationAdmission.declarationAxioms ctrlD4Decls =
        Kernel.SpecificationAdmission.specificationAxioms ctrlD4Entries := by
  obtain ⟨text, hprint, hasc, hmeaning, _⟩ := printSpecEntries_specFileMeaning ctrlD4Entries_wf
  have htxt : text = ctrlD4ExpectedText := Option.some.inj (hprint.symm.trans ctrlD4_print_eq)
  have hokRaw : (specVerifyBytes? (rawStringToBytes ctrlD4ExpectedText) ctrlD4Decls).isSome = true := by
    simp only [ctrlD4Decls, specVerifyBytes?, specRunDeclsBytes?, specStepDeclBytes?,
      stepDefBytes, canonicalizeDefBody, firstOccDummies_eq_K]
    decide +kernel
  have hok : (specVerifyBytes? text.toUTF8.toList ctrlD4Decls).isSome = true := by
    rw [ascii_toUTF8_eq_rawStringToBytes hasc, htxt]
    exact hokRaw
  cases hv : specVerifyBytes? text.toUTF8.toList ctrlD4Decls with
  | none => rw [hv] at hok; simp at hok
  | some theory =>
      obtain ⟨hver, _, hwfT, hax⟩ := printSpecEntries_verify_sound ctrlD4Entries_wf hprint hv
      exact ⟨text, theory, hprint, hasc, hmeaning, hv, hver, hwfT, hax⟩

def ctrlD4DepNames : SpecNames where
  sortName
    | 0 => some "wff"
    | 1 => some "nat"
    | _ => none
  termName
    | 0 => some "dep"
    | _ => none
  thmName
    | _ => none

def ctrlD4DepDecl : TermDecl :=
  ⟨[.bound 1, .regular 0 ({0} : Finset Nat)], 0, ({0} : Finset Nat)⟩

def ctrlD4DepEntries : List SpecificationEntry :=
  [ .sort 0 ctrlD4WffInfo
  , .sort 1 ctrlD4NatInfo
  , .term 0 ctrlD4DepDecl ]

/-- **Positive Control 2 (Non-Empty Binder & Return Dependency Finsets Round-Trip):**
Exercises non-empty `{0} : Finset Nat` dependencies in BOTH a regular binder (`v_1 : wff v_0`)
and the return type (`: wff v_0`), instantiating `printSpecEntries_specFileMeaning`. -/
theorem ctrl_d4_nonempty_deps_roundtrip_positive :
    let expected :=
      "delimiter $($ $)$ ;\n" ++
      "provable sort wff ;\n" ++
      "sort nat ;\n" ++
      "term dep { v_0 : nat } ( v_1 : wff v_0 ) : wff v_0 ;"
    printSpecEntries ctrlD4DepNames ctrlD4DepEntries = some expected ∧
    IsAsciiString expected ∧
    SpecFileMeaning expected.toUTF8.toList ctrlD4DepEntries ∧
    (∀ entries', SpecFileMeaning expected.toUTF8.toList entries' → entries' = ctrlD4DepEntries) := by
  have hwf : PrintSpecWF ctrlD4DepNames ctrlD4DepEntries := by
    refine ⟨?_, ?_⟩
    · intro tid tn htn
      match tid with
      | 0 => simp [ctrlD4DepNames] at htn; subst htn; exact ⟨by decide, by decide, by decide⟩
      | _ + 1 => simp [ctrlD4DepNames] at htn
    · refine PrintSpecWFAt.sort (sn := "wff") rfl (by decide) (by decide) ?_
      refine PrintSpecWFAt.sort (sn := "nat") rfl (by decide) (by decide) ?_
      refine PrintSpecWFAt.term (tn := "dep") (rinfo := ctrlD4WffInfo) rfl
        ⟨by decide, by decide, by decide⟩ (by decide) ?_ rfl ?_ .nil
      · intro i hi
        match i with
        | 0 => exact ⟨⟨ctrlD4NatInfo, rfl⟩, fun _ _ h => by cases h⟩
        | 1 =>
            refine ⟨⟨ctrlD4WffInfo, rfl⟩, fun _ _ h d hd => ?_⟩
            cases h
            have hd0 : d = 0 := by simpa using hd
            subst hd0
            exact ⟨by omega, 1, rfl⟩
        | _ + 2 => simp [ctrlD4DepDecl] at hi
      · intro d hd
        have hd0 : d = 0 := by simpa [ctrlD4DepDecl] using hd
        subst hd0
        exact ⟨by simp [ctrlD4DepDecl], 1, rfl⟩
  have hprint : printSpecEntries ctrlD4DepNames ctrlD4DepEntries =
      some ("delimiter $($ $)$ ;\nprovable sort wff ;\nsort nat ;\nterm dep { v_0 : nat } ( v_1 : wff v_0 ) : wff v_0 ;") := by
    simp only [printSpecEntries, specEntriesToRawStmts, ctrlD4DepEntries, List.mapM_cons, List.mapM_nil,
      entryToRawStmt, ctrlD4DepNames, ctrlD4WffInfo, ctrlD4NatInfo, ctrlD4DepDecl,
      contextToRawGroups, contextToRawGroupsFrom, binderToRawGroup,
      Nat.zero_add, finsetToSortedList_singleton_zero,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      bind, Option.bind, pure, Option.map_some]
    rfl
  obtain ⟨text, hp, hasc, hmean, huniq⟩ := printSpecEntries_specFileMeaning hwf
  have htx : text = _ := Option.some.inj (hp.symm.trans hprint)
  subst htx
  exact ⟨hprint, hasc, hmean, huniq⟩

/-- All 11 non-I/O Stage 1 `.mm0` statement forms (`sort`, `delimiter`, `term`, `def` abstract
and concrete, `prefix`, `infixl`, `infixr`, `coercion`, `notation`, `axiom`, `theorem`). -/
def ctrlAll11RawStmts : List RawStmt :=
  [ .sort "wff" false false true false
  , .sort "nat" true true false true
  , .delimiter "$($" "$)$"
  , .term "im" [.vars [⟨some "p", "wff", false, [], false⟩, ⟨some "q", "wff", false, [], false⟩]] [.type "wff" []]
  , .term "not" [.vars [⟨some "p", "wff", false, [], false⟩]] [.type "wff" []]
  , .term "cnat" [.vars [⟨some "n", "nat", false, [], false⟩]] [.type "wff" []]
  , .def_ "absd" [.vars [⟨some "p", "wff", false, [], false⟩]] [.type "wff" []] none
  , .def_ "idw"
      [.vars [⟨some "p", "wff", false, [], false⟩], .vars [⟨some "d", "wff", true, [], true⟩]]
      [.type "wff" []] (some "$ im p p $")
  , .prefix_ "not" "$~$" (.num 40)
  , .infix_ false "im" "$<-$" (.num 20)
  , .infix_ true "im" "$->$" (.num 25)
  , .coercion "cnat" "nat" "wff"
  , .notation "im"
      [.vars [⟨some "p", "wff", false, [], false⟩, ⟨some "q", "wff", false, [], false⟩]]
      "wff" [] "$imp$" (.num 30) [.var "p", .const "$to$" (.num 30), .var "q"]
  , .axiom_ "ax1" [.vars [⟨some "p", "wff", false, [], false⟩], .hyps 1 "$ p $"] [.formula "$ p $"]
  , .theorem_ "th1" [.vars [⟨some "p", "wff", false, [], false⟩]] [.formula "$ p $", .formula "$ p $"] ]

/-- **Positive Control 3 (All 11 Non-I/O Stage 1 Statement Forms Exact Print-Parse Round-Trip):**
Directly instantiates `printRawStmts_stage1Reads` on a document exercising every non-I/O
`RawStmt` form in `mm0.md`. -/
theorem ctrl_d4_all_11_raw_stmts_stage1_positive :
    Stage1Reads (rawStringToBytes (printRawStmts ctrlAll11RawStmts)) ctrlAll11RawStmts ∧
    (∀ stmts', Stage1Reads (rawStringToBytes (printRawStmts ctrlAll11RawStmts)) stmts' →
      stmts' = ctrlAll11RawStmts) := by
  apply printRawStmts_stage1Reads
  intro s hs
  simp only [ctrlAll11RawStmts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [ValidRawStmt]; decide +kernel
  · dsimp only [ValidRawStmt]; decide +kernel
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · refine ⟨by decide +kernel, fun g hg => ?_, .last (by decide +kernel) (by simp)⟩
    rw [List.mem_singleton.mp hg]
    exact ⟨by decide +kernel, by simp, by simp, fun x hx nm h => by simp at hx; rcases hx with rfl | rfl <;> (cases h; decide +kernel)⟩
  · refine ⟨by decide +kernel, fun g hg => ?_, .last (by decide +kernel) (by simp)⟩
    rw [List.mem_singleton.mp hg]
    exact ⟨by decide +kernel, by simp, by simp, fun x hx nm h => by simp at hx; subst hx; cases h; decide +kernel⟩
  · refine ⟨by decide +kernel, fun g hg => ?_, .last (by decide +kernel) (by simp)⟩
    rw [List.mem_singleton.mp hg]
    exact ⟨by decide +kernel, by simp, by simp, fun x hx nm h => by simp at hx; subst hx; cases h; decide +kernel⟩
  · refine ⟨by decide +kernel, fun g hg => ?_, .last (by decide +kernel) (by simp)⟩
    rw [List.mem_singleton.mp hg]
    exact ⟨by decide +kernel, by simp, by simp, fun x hx => by simp at hx; subst hx; decide +kernel⟩
  · refine ⟨by decide +kernel, fun g hg => ?_, .last (by decide +kernel) (by simp), by decide +kernel⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by decide +kernel, by simp, by simp, fun x hx => by simp at hx; subst hx; decide +kernel⟩
    · exact ⟨by decide +kernel, by simp, by simp, fun x hx => by simp at hx; subst hx; decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨by decide +kernel, fun g hg => ?_, by decide +kernel, by simp, by decide +kernel, fun l hl => ?_⟩
    · rw [List.mem_singleton.mp hg]
      exact ⟨by decide +kernel, by simp, by simp, fun x hx nm h => by simp at hx; rcases hx with rfl | rfl <;> (cases h; decide +kernel)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> (dsimp only [ValidNLit]; decide +kernel)
  · refine ⟨by decide +kernel, fun g hg => ?_, .last (by decide +kernel)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by decide +kernel, by simp, by simp, fun x hx nm h => by simp at hx; subst hx; cases h; decide +kernel⟩
    · dsimp only [ValidFBinderGroup]; decide +kernel
  · refine ⟨by decide +kernel, fun g hg => ?_, .hyp (by decide +kernel) (.last (by decide +kernel))⟩
    rw [List.mem_singleton.mp hg]
    exact ⟨by decide +kernel, by simp, by simp, fun x hx nm h => by simp at hx; subst hx; cases h; decide +kernel⟩

/-- **Negative Control 1:** invalid identifier tokens (`"_"`, `"0abc"`, `"a b"`, `""`) are rejected by `isIdTok`. -/
theorem ctrl_d4_neg_invalid_identifiers :
    isIdTok "_" = false ∧ isIdTok "0abc" = false ∧ isIdTok "a b" = false ∧ isIdTok "" = false := by
  decide +kernel

/-- **Negative Control 2:** printer-reserved variable prefixes (`"v_0"`, `"d_0"`) are rejected by `IsUserDeclName`. -/
theorem ctrl_d4_neg_reserved_printer_names :
    ¬ IsUserDeclName "v_0" ∧ ¬ IsUserDeclName "d_0" := by
  constructor
  · intro h; exact h.2.1 (by decide)
  · intro h; exact h.2.2 (by decide)

/-- **Negative Control 3:** malformed math tokens (`"$ a $ b $"`, `"$ unclosed"`, `"plain"`) are rejected by `isMathTokUtf8`. -/
theorem ctrl_d4_neg_invalid_math_tokens :
    isMathTokUtf8 "$ a $ b $" = false ∧
    isMathTokUtf8 "$ unclosed" = false ∧
    isMathTokUtf8 "plain" = false := by
  decide +kernel

/-- **Negative Control 4:** incomplete `SpecNames` table causes `printSpecEntries` to return `none`. -/
theorem ctrl_d4_neg_missing_name_returns_none :
    printSpecEntries ⟨fun _ => none, fun _ => none, fun _ => none⟩ ctrlD4Entries = none :=
  by rfl

/-- **Negative Control 5:** verifying a mismatched proof declaration (wrong sort modifier `pure := true` on `wff`)
against printed `.mm0` bytes is rejected (`none`) by `specVerifyBytes?`. -/
theorem ctrl_d4_neg_mismatched_proof_rejected :
    let smallEntries : List SpecificationEntry := [.sort 0 ctrlD4WffInfo]
    let text := (printSpecEntries ctrlD4Names smallEntries).getD ""
    let badDecls : List ProofDeclaration := [⟨.sort 0 ⟨true, false, true, false⟩, false⟩]
    specVerifyBytes? (rawStringToBytes text) badDecls = none := by
  dsimp only
  have hsmall : printSpecEntries ctrlD4Names [.sort 0 ctrlD4WffInfo] =
      some ("delimiter $($ $)$ ;\nprovable sort wff ;") := rfl
  rw [hsmall]
  simp only [Option.getD_some, specVerifyBytes?, specRunDeclsBytes?, specStepDeclBytes?]
  decide +kernel

/-- **Negative Control 6:** appending trailing malformed syntax (`"\nsort ;"`) to printed `.mm0`
bytes is rejected (`none`) by `specVerifyBytes?`. -/
theorem ctrl_d4_neg_corrupted_bytes_rejected :
    let smallEntries : List SpecificationEntry := [.sort 0 ctrlD4WffInfo]
    let smallDecls : List ProofDeclaration := [⟨.sort 0 ctrlD4WffInfo, false⟩]
    let text := (printSpecEntries ctrlD4Names smallEntries).getD "" ++ "\nsort ;"
    specVerifyBytes? (rawStringToBytes text) smallDecls = none := by
  dsimp only
  have hsmall : printSpecEntries ctrlD4Names [.sort 0 ctrlD4WffInfo] =
      some ("delimiter $($ $)$ ;\nprovable sort wff ;") := rfl
  rw [hsmall]
  simp only [Option.getD_some, specVerifyBytes?, specRunDeclsBytes?, specStepDeclBytes?]
  decide +kernel

end Mettapedia.Languages.MM0.SpecPrinterRoundTrip

end
