module

public import Mettapedia.Languages.GF.HandCrafted.English.Examples
public meta import Mettapedia.Languages.GF.HandCrafted.English.Examples
public import Mettapedia.Languages.GF.HandCrafted.English.Pronouns
public meta import Mettapedia.Languages.GF.HandCrafted.English.Pronouns
public import Mettapedia.DocText.ReadmeGFHelpers
public meta import Mettapedia.DocText.ReadmeGFHelpers
public import Mettapedia.DocText.ReadmeTree
public meta import Mettapedia.DocText.ReadmeTree
public import Mettapedia.DocText.ReadmeStructuredParse
public meta import Mettapedia.DocText.ReadmeStructuredParse


@[expose] public section

namespace Mettapedia.DocText.OSLFReadmeCompositional

open Mettapedia.Languages.GF.HandCrafted.English
open Mettapedia.Languages.GF.HandCrafted.English.Nouns
open Mettapedia.Languages.GF.HandCrafted.English.Verbs
open Mettapedia.Languages.GF.HandCrafted.English.Adjectives
open Mettapedia.Languages.GF.HandCrafted.English.Syntax
open Mettapedia.Languages.GF.HandCrafted.English.Pronouns
open Mettapedia.DocText.ReadmeGFHelpers
open Mettapedia.DocText.ReadmeTree
open Mettapedia.DocText.ReadmeStructuredParse

/-! # A reader's guide to Operational Semantics in Logical Form

The grammatical clauses below include technical names and document links
as noun phrases. The diagram and the runnable scripts are literal blocks.
The eight original sentence anchors remain examples for the English grammar.
-/

def interface_N := regN "interface"
def system_N := regN "system"
def into_Prep : EnglishPrep := mkPrep "into"
def construction_N := regN "construction"
def premise_N := regN "premise"
def parser_N := regN "parser"
def standard_N := regN "standard"
def target_N := regN "target"
def validation_N := regN "validation"
def path_N := regN "path"
def outcome_N := regN "outcome"
def on_top_of_Prep : EnglishPrep := mkPrep "on top of"
def semantics_N := regN "semantics"
def proof_N := regN "proof"

namespace Guide

def word (n : String) : EnglishCN := linUseN (regN n)
def attrN (a : String) (n : EnglishCN) : EnglishCN :=
  linAdjCN (linPositA (compoundA a)) n
def qual (a n : String) := attrN a (word n)
def refNP (s : String) := properNameNP s
def named (x : String) := refNP ("`" ++ x ++ "`")
def both (a b : EnglishNP) := linConjNP and_Conj [a,b]
def indef (n : EnglishCN) := linDetCN aIndefArt n
def defn (n : EnglishCN) := linDetCN theDefArt n
def quant (q : String) (num : Number) (n : EnglishCN) :=
  linDetCN { s := q, n := num, isDef := true } n
def rel (n : EnglishCN) (p : String) (obj : EnglishNP) :=
  linAdvCN n (ppAdv (mkPrep p) obj)
def prep (p : String) (obj : EnglishNP) := ppAdv (mkPrep p) obj
def relNP (n : EnglishNP) (p : String) (obj : EnglishNP) : EnglishNP :=
  { n with s := fun c => n.s c ++ " " ++ prep p obj }
def imperative (v : String) (obj : EnglishNP) :=
  capitalizeFirst ((regV v).s .VInf ++ " " ++ obj.s .NPAcc)
def tr (v : String) (obj : EnglishNP) := complV2 (mkV2 (regV v)) obj
def clause (subject : EnglishNP) (vp : EnglishVP) :=
  capitalizeFirst (mkPresPos subject vp)
def says (subject : EnglishNP) (v : String) (obj : EnglishNP) :=
  clause subject (tr v obj)
def link (label url : String) := "[" ++ label ++ "](" ++ url ++ ")"
def linked (n : EnglishCN) (url : String) : EnglishCN :=
  { n with s := fun num cas => link (n.s num cas) url }

def revision := "2db69bfab3320ca5dfa77a7e2c5062777a4f76eb"
def cettaPath (path : String) :=
  "https://github.com/zariuq/CeTTa/blob/" ++ revision ++ "/" ++ path
def paper (ext : String) := "../../../../papers/OSLF." ++ ext
def logic (name : String) := "NativeTypes/GeneratedLogic/" ++ name ++ ".lean"
def mapsTo (source : EnglishNP) (target : EnglishNP) :=
  clause source (advVP (predV (regV "lead")) (prep "to" target))
def quoted (name path : String) := refNP (link ("`" ++ name ++ "`") path)


end Guide

open Guide

inductive OSLFClaim where
  | oneMove
  | what
  | test
  | prove
  | article
  | coin
  | reveal
  | possible
  | necessary
  | source
  | requirements
  | arguments
  | readAnswer
  | first
  | second
  | checked
  | scope
  | change
  | flip
  | coinComplete
  | onlyHeads
  | old
  | back
  | backAll
  | twoSources
  | separate
  | adjunction
  | bot
  | dead
  | progress
  | depth
  | path
  | demos
  | suspended
  | rounds
  | meaning
  | host
  | exports
  | api
  | regression
  | moduleExport
  | stepExport
  | equations
  | bad
  | whyBad
  | runtimePaper
  | checkout
  | orders
  | discard
  | orderAnswers
  | nameAnswer
  | valueAnswer
  | valueFailure
  | game
  | force
  | reply
  | prereq
  | location
  | script
  | reuse
  | results
  | sound
  | separateProof
  | reading
  | native
  | rho
  | law
  | evidence
  | quorum
  | witnesses
  | shared
  | counter
  | directory
  | paid
  | weather
  | rain
  | wind
  | adjacent
  | missing
  | openWorld
  | sourceText
  | theory
  | ntt
  | presentation
  | issuedCore
  | languageLayer
  | strategyLayer
  | synthesis
  | tiny
  | context
  | finite
  | complete
  | limit
  | start
  | generated
  | trackers
  | oslfTurnsRewriteSystemsIntoInterface
  | oslfIsConstruction
  | takesRewriteSystemWithPremises
  | isNotParserOrStandard
  | coreMainIsRecommendedTarget
  | coreDerivePath
  | outcomeIsReusableInterface
  | isNotProofOfAllProperties
  deriving Repr, DecidableEq

def renderOSLFClaim : OSLFClaim → String
  | .oneMove =>
      says (indef (qual "rewrite" "rule")) "describe" (quant "one" .Sg (qual "possible" "move"))
  | .what =>
      clause (refNP "OSLF") (advVP (tr "derive" (linMassPluralNP (qual "behavioral" "type")))
        (prep "from" (linDetCN theDefArtPl (rel (qual "operational" "rule") "of" (indef (word "language"))))))
  | .test =>
      clause (refNP (link "CeTTa" (cettaPath "docs/oslf.txt")))
        (advVP (tr "answer" (linMassPluralNP (rel (word "question") "about" (linMassPluralNP (word "program")))))
          (prep "with" (linMassNP (qual "replayable" "evidence"))))
  | .prove =>
      clause (refNP "MeTTapedia") (advVP
        (tr "formalize" (both (defn (word "construction")) (linDetCN theDefArtPl (qual "soundness" "theorem"))))
        (prep "in" (refNP "Lean 4")))
  | .article =>
      says (defn (linked (word "paper") (paper "pdf"))) "explain"
        (defn (rel (word "connection") "between" (both (linMassNP (word "proof")) (linMassNP (word "execution"))))) ++
        " (" ++ link "TeX" (paper "tex") ++ ")"
  | .coin =>
      clause (defn (linked (qual "coin" "example") "../../artifacts/oslf-languages/Coins.module"))
        (advVP (tr "allow" (quant "two" .Pl (word "outcome"))) (prep "for" (named "Toss")))
  | .reveal =>
      mapsTo (named "(Show s)") (named "s")
  | .possible =>
      says (named "(dia (is H))") "require" (quant "at least one" .Sg (rel (word "step") "to" (named "H")))
  | .necessary =>
      clause (named "(box (is H))") (advVP (tr "require" (named "H"))
        (prep "after" (quant "every" .Sg (word "step"))))
  | .source =>
      says (linDetCN these_Det (word "command")) "use"
        (refNP (link "CeTTa revision `2db69bfab`" ("https://github.com/zariuq/CeTTa/tree/" ++ revision)))
  | .requirements =>
      imperative "install" (defn (linked (rel (word "toolchain") "for" (refNP "CeTTa"))
        (cettaPath "README.md#requirements")))
  | .arguments =>
      says (defn (qual "module" "path")) "precede"
        (linConjNP and_Conj [defn (word "formula"), defn (word "subject"), defn (qual "round" "limit")])
  | .readAnswer =>
      imperative "read" (relNP (defn (attrN "`answer`" (word "field"))) "in" (quant "each" .Sg (qual "JSON" "record")))
  | .first =>
      clause (defn (qual "first" "query")) (advVP (tr "return" (named "established"))
        (prep "via" (named "TossH")))
  | .second =>
      clause (named "TossT") (advVP (tr "supply" (indef (word "counterexample")))
        (prep "to" (defn (qual "second" "query")))) ++
        ", so " ++ mkPresPos (defn (word "answer")) (copulaNP (named "refuted"))
  | .checked =>
      says (named "--replay") "return" (named "{\"checked\":\"refuted\"}")
  | .scope =>
      clause (defn (linked (qual "replay" "procedure") (cettaPath "docs/oslf-replay.txt")))
        (advVP (tr "share" (linConjNP and_Conj [defn (qual "language" "reader"), defn (qual "equality" "test"),
          defn (qual "transition" "engine")])) (prep "with" (defn (qual "original" "search"))))
  | .change =>
      imperative "remove" (relNP (named "TossT") "from" (indef (rel (word "copy") "of" (defn (word "language")))))
  | .flip =>
      says (defn (qual "universal" "claim")) "become" (named "established")
  | .coinComplete =>
      clause (named "observations[0].complete")
        (advVP (copulaNP (named "true")) (prep "in" (defn (qual "new" "answer"))))
  | .onlyHeads =>
      clause (named "H") (copulaNP (defn (qual "only" "successor")))
  | .old =>
      clause (named "--replay") (advVP (tr "reject" (defn (qual "old" "counterexample")))
        (prep "with" (linMassNP (attrN "exit" (attrN "status" (word "2"))))))
  | .back =>
      says (named "before") "require" (quant "at least one" .Sg (qual "matching" "predecessor"))
  | .backAll =>
      says (named "alwaysBefore") "check" (quant "every" .Sg (word "predecessor"))
  | .twoSources =>
      mapsTo (both (named "Toss") (named "(Show H)")) (named "H")
  | .separate =>
      says (named "(Show H)") "refute" (defn (rel (word "claim") "about" (quant "all" .Pl (word "predecessor"))))
  | .adjunction =>
      clause (defn (linked (qual "Lean" "adjunction") "Framework/TypeSynthesis.lean"))
        (advVP (tr "pair" (named "dia")) (prep "with" (named "alwaysBefore")))
  | .bot =>
      says (quant "no" .Sg (word "term")) "satisfy" (named "bot")
  | .dead =>
      clause (named "(box bot)") (advVP (predV (regV "hold")) (prep "at" (named "H"))) ++
        " because " ++ mkPresPos (quant "no" .Sg (word "rule"))
          (advVP (predV (regV "start")) (prep "at" (named "H")))

  | .progress =>
      says (named "(and (dia top) (box P))") "require"
        (both (linMassNP (word "progress")) (linMassNP (rel (word "agreement") "on" (named "P"))))
  | .depth =>
      says (quant "each" .Sg (qual "trailing" "number")) "set" (indef (qual "round" "limit"))
  | .path =>
      mapsTo (named "Low") (relNP (named "High") "through" (named "Mid"))
  | .demos =>
      clause (defn (linked (qual "parcel" "tutorial") (cettaPath "docs/oslf-start.txt")))
        (advVP (predV (regV "start")) (prep "with" (indef (attrN "complete" (qual "`.module`" "file")))))
  | .suspended =>
      says (quant "the first two" .Pl (word "query")) "return" (named "suspended")
  | .rounds =>
      says (defn (qual "third" "query")) "return" (named "established")
  | .meaning =>
      clause (indef (word "suspension")) (advVP (tr "leave" (defn (word "question"))) "open")
  | .host =>
      says (both (named "./cetta --oslf") (named "runtime/oslf")) "use" (defn (qual "same" "library"))
  | .exports =>
      says (named "--ntt") "list" (linDetCN theDefArtPl (qual "available" "operation"))
  | .api =>
      clause (defn (linked (qual "C" "interface") (cettaPath "native/oslf/oslf.h")))
        (advVP (tr "reuse" (indef (attrN "installed" (linked (attrN "graph-structured" (qual "lambda" "theory")) "../GSLT/README.md"))))
          (prep "through" (named "cetta_oslf_from_gslt")))
  | .regression =>
      clause (defn (linked (qual "comparison" "suite") (cettaPath "tests/oslf/matrix.metta")))
        (advVP (tr "check" (both (linMassPluralNP (word "answer")) (linMassNP (qual "evidence" "replay"))))
          (prep "on" (linDetCN theDefArtPl
            (linked (attrN "published" (qual "question" "table")) "../../artifacts/oslf-languages/"))))
  | .moduleExport =>
      says (named "--ntt-module") "generate"
        (indef (rel (word "grammar") "for" (linMassPluralNP (qual "typed" "predicate"))))
  | .stepExport =>
      says (named "--transform") "emit" (defn (qual "step" "program"))
  | .equations =>
      clause (defn (word "observer")) (advVP (tr "handle"
        (both (linMassPluralNP (word "equation")) (linMassNP (qual "search" "coverage")))) "separately")
  | .bad =>
      clause (defn (word "reader")) (advVP (tr "reject" (named "(Show Z)"))
        (prep "before" (linMassNP (word "search"))))
  | .whyBad =>
      clause (named "Show") (tr "expect" (indef (word "side"))) ++
        ", and " ++ mkPresPos (named "Z") (copulaNP (indef (word "number")))

  | .runtimePaper =>
      says (defn (linked (qual "CeTTa" "paper") "../../../../papers/CeTTa.pdf")) "describe"
        (linConjNP and_Conj [linDetCN theDefArtPl (qual "MeTTa" "dialect"),
          defn (qual "C" "runtime"), defn (qual "embedding" "interface")])
  | .checkout =>
      imperative "use" (relNP (named "git clone https://github.com/zariuq/MeTTapedia.git ../MeTTapedia")
        "for" (indef (qual "fresh" "checkout")))
  | .orders =>
      says (defn (linked (qual "lambda" "example") (cettaPath "tests/tcalc/modules/cek/LocalStrategies.module")))
        "define" (both (named "ByName") (named "ByValue"))
  | .discard =>
      clause (defn (rel (word "body") "of" (defn (word "function")))) (copulaNP (named "Ok"))
  | .orderAnswers =>
      says (refNP "CeTTa") "report"
        (both (relNP (named "established") "for" (named "ByName"))
              (relNP (named "refuted") "for" (named "ByValue")))
  | .nameAnswer =>
      says (named "ByName") "skip" (defn (word "argument"))
  | .valueAnswer =>
      says (named "ByValue") "require" (indef (rel (word "value") "for" (named "(App Ok Ok)")))
  | .valueFailure =>
      says (quant "no" .Sg (word "rule")) "reduce" (linDetCN this_Det (word "application"))
  | .game =>
      clause (quoted "canForce" (logic "ReachabilityPolicy"))
        (advVP (tr "express" (linMassNP (qual "strategic" "reachability")))
          (prep "in" (linMassPluralNP (qual "turn-based" "game"))))
  | .force =>
      clause (quoted "uniform_reachability_policy" (logic "ReachabilityPolicy"))
        (advVP (tr "give" (quant "one" .Sg (qual "positional" "policy")))
          (prep "for" (quant "all" .Pl (qual "winning" "state"))))
  | .reply =>
      says (defn (word "policy")) "preserve" (quant "every" .Sg (rel (word "reply") "of" (defn (word "environment"))))
  | .prereq =>
      imperative "follow" (relNP (defn (linked (qual "Lean" "setup") "../../README.md#build"))
        "in" (defn (qual "MeTTapedia" "repository")))
  | .location =>
      imperative "run" (relNP (linDetCN these_Det (word "command")) "in" (named "lean/mettapedia"))
  | .script =>
      imperative "save" (relNP (defn (qual "following" "example")) "as" (named "lean/mettapedia/Toss.lean"))
  | .reuse =>
      clause it_Pron (tr "import"
        (defn (linked (rel (word "definition") "of" (named "coins")) (logic "JudgmentControls"))))
  | .results =>
      says (named "judge") "return"
        (both (relNP (named ".proved") "for" (defn (qual "first" "question")))
              (relNP (named ".refuted") "for" (defn (qual "second" "question"))))
  | .sound =>
      says (both (quoted "askOpen_proved" (logic "Judgments")) (quoted "askOpen_refuted" (logic "Judgments")))
        "justify" (linDetCN these_Det (word "conclusion"))
  | .separateProof =>
      says (linDetCN these_Det (word "proof")) "concern" (linDetCN theDefArtPl (qual "Lean" "definition"))
  | .reading =>
      clause (named ".necessarily") (advVP (predV (regV "correspond")) (prep "to" (named "box")))
  | .native =>
      clause (linMassPluralNP (qual "native" "test")) (advVP (tr "check"
        (defn (qual "C" "implementation"))) "separately")
  | .rho =>
      clause (quoted "PaidRho" (cettaPath "examples/Purses.module")) (advVP
        (tr "consume" (quant "one" .Sg (word "coin"))) (prep "per" (linMassNP (word "communication"))))
  | .law =>
      says (quant "both" .Pl (word "answer")) "assume" (named "QuoteDrop")
  | .evidence =>
      clause (quant "each" .Sg (qual "answer" "record")) (advVP (tr "list" (defn (word "equation"))) (prep "under" (named "assuming")))
  | .quorum =>
      clause (quoted "Pair" (cettaPath "examples/oslf/Consensus.module"))
        (tr "reach" (linDetCN theDefArtPl (rel (qual "common" "member") "of" (quant "two" .Pl (word "group")))))
  | .witnesses =>
      clause (named "atLeast") (tr "count" (linMassPluralNP (qual "distinct" "successor")))
  | .shared =>
      says (quant "every" .Sg (rel (word "pair") "of" (linMassPluralNP (word "group"))))
        "share" (quant "at least two" .Pl (word "voter"))
  | .counter =>
      clause (both (named "East") (named "North")) (advVP (tr "share" (both (named "Ben") (named "Cid"))) "only")
  | .directory =>
      imperative "run" (relNP (linDetCN these_Det (word "command")) "from" (defn (qual "CeTTa" "directory")))
  | .paid =>
      says (defn (qual "empty" "purse")) "block" (named "Comm")
  | .weather =>
      clause (quoted "Forecast" "../../artifacts/oslf-languages/world/WorldModel.module")
        (advVP (tr "combine" (quant "two" .Pl (qual "weather" "report")))
          (prep "in" (defn (linked (qual "world" "model") "NativeTypes/Product/WorldQuestions.lean"))))
  | .rain =>
      clause (linDetCN theDefArtPl (word "report")) (advVP (predV (regV "disagree"))
        (prep "about" (linMassNP (word "rain"))))
  | .wind =>
      says (named "Dusk") "contribute" (linMassNP (rel (qual "zero" "evidence") "about" (defn (word "wind"))))
  | .adjacent =>
      imperative "place" (relNP (defn (qual "MeTTapedia" "checkout")) "beside" (defn (qual "CeTTa" "directory")))
  | .missing =>
      says (indef (qual "explicit" "rule")) "supply" (linDetCN this_Det (word "zero"))
  | .openWorld =>
      says (indef (qual "open" "relation")) "supply" (quant "no" .Sg (qual "such" "default"))
  | .sourceText =>
      says (defn (linked (qual "syntax" "reference") (cettaPath "native/gslt/INTERFACE.txt")))
        "describe" (linDetCN theDefArtPl (qual "supported" "declaration"))
  | .theory =>
      clause (both (refNP "Meredith") (refNP "Stay"))
        (advVP (tr "derive" (linMassPluralNP (qual "spatial-behavioral" "type")))
          (prep "in" (refNP (link "Operational Semantics in Logical Form"
            "https://github.com/leithaus/rho4u/blob/main/oslf/oslf.pdf"))))
  | .ntt =>
      clause (both (refNP "Williams") (refNP "Stay"))
        (advVP (tr "develop" (defn (qual "categorical" "construction")))
          (prep "in" (refNP (link "Native Type Theory" "https://doi.org/10.4204/EPTCS.372.9"))))
  | .presentation =>
      says (quoted "LanguageDef.Source" "MeTTaIL/Syntax.lean") "describe"
        (linConjNP and_Conj [linMassPluralNP (word "sort"), linMassPluralNP (word "constructor"),
          linMassPluralNP (word "equation"), linMassPluralNP (qual "rewrite" "rule")])
  | .issuedCore =>
      clause (quoted "LanguageDef.Source.toCore" "MeTTaIL/CoreLanguageDef.lean")
        (advVP (tr "return" (quoted "CoreLanguageDef" "MeTTaIL/CoreLanguageDef.lean"))
          (prep "after" (linMassNP (qual "successful" "validation"))))
  | .languageLayer =>
      clause (quoted "LanguageDef L" "../GSLT/LanguageDef/Authoring.lean")
        (advVP (tr "combine" (indef (word "base")))
          (prep "with" (indef (linked (rel (word "layer") "of" (linMassPluralNP (word "declaration")))
            "../GSLT/LanguageDef/CheckedLayers.lean"))))
  | .strategyLayer =>
      clause (quoted "StrategyExamples" "../GSLT/Control/StrategyExamples.lean")
        (advVP (tr "compare" (quant "two" .Pl (qual "strategy" "catalogue")))
          (prep "on" (quant "one" .Sg (qual "checked" "core"))))
  | .synthesis =>
      clause (quoted "langOSLFUsing" "Framework/TypeSynthesis.lean")
        (tr "use" (linMassPluralNP (qual "equation-invariant" "predicate")))
  | .tiny =>
      clause (quoted "TinyML" "Framework/TinyMLInstance.lean") (advVP
        (tr "illustrate" (linMassPluralNP (qual "modal" "typing rule")))
        (prep "for" (both (linMassPluralNP (word "thunk")) (linMassNP (word "injection")))))
  | .context =>
      says (quoted "ContextualStep" "MeTTaIL/ContextualStep.lean") "derive"
        (linMassPluralNP (rel (qual "contextual" "step") "from" (linMassPluralNP (qual "declared" "premise"))))
  | .finite =>
      clause (quoted "FiniteStructure.check_iff" (logic "Finite")) (advVP (tr "relate" (linMassNP (word "evaluation")))
        (prep "to" (linMassNP (rel (word "satisfaction") "on" (linMassPluralNP (qual "finite" "structure"))))))
  | .complete =>
      says (both (quoted "ask_decides" (logic "Completeness")) (quoted "ask_decides_modulo" (logic "CompletenessModulo")))
        "give" (linMassPluralNP (rel (qual "sufficient" "condition") "for" (indef (qual "definite" "answer"))))
  | .limit =>
      clause (defn (linked (qual "halting" "reduction") "SatisfactionUndecidable.lean"))
        (tr "exclude" (indef (attrN "general" (qual "decision" "procedure"))))
  | .start =>
      says (quoted "CoreMain" "CoreMain.lean") "collect"
        (linDetCN theDefArtPl (qual "core" "result"))
  | .generated =>
      says (quoted "GeneratedLogic" "NativeTypes/GeneratedLogic.lean") "collect"
        (linDetCN theDefArtPl (qual "executable" "construction"))
  | .trackers =>
      clause (both (defn (linked (qual "OSLF" "inventory") "Framework/FULLStatus.lean"))
        (defn (linked (qual "NTT" "inventory") "Framework/NTTClaimTracker.lean")))
        (tr "record" (both (linMassPluralNP (qual "proved" "result")) (linMassPluralNP (qual "open" "question"))))

  -- Earlier English grammar examples used by the anchor theorems.
  | .oslfTurnsRewriteSystemsIntoInterface =>
      let subj := properNameNP "OSLF"
      let objNP := linDetCN aIndefArt
        (linAdjCN (linPositA (compoundA "logical/type-theoretic"))
          (linUseN interface_N))
      -- bare plural: "operational rewrite systems"
      let directObj := linMassPluralNP
        (linAdjCN (linPositA (compoundA "operational"))
          (linAdjCN (linPositA (compoundA "rewrite"))
            (linUseN system_N)))
      let vp := advVP
        (complV2 (mkV2 (regV "turn")) directObj)
        (ppAdv into_Prep objNP)
      mkPresPos subj vp
  | .oslfIsConstruction =>
      let subj := properNameNP "OSLF"
      mkPresPos subj (copulaNP
        (linDetCN aIndefArt (linUseN construction_N)))
  | .takesRewriteSystemWithPremises =>
      let subj := properNameNP "It"
      let objNP := linDetCN aIndefArt
        (linAdvCN
          (linAdjCN (linPositA (compoundA "rewrite"))
            (linUseN system_N))
          -- bare plural "premises" via linMassPluralNP
          (ppAdv with_Prep (linMassPluralNP (linUseN premise_N))))
      mkPresPos subj (complV2 (mkV2 (regV "take")) objNP)
  | .isNotParserOrStandard =>
      let subj := properNameNP "It"
      let parserNP := linDetCN aIndefArt (linUseN parser_N)
      let standardNP := linDetCN aIndefArt
        (linAdjCN (linPositA (compoundA "concrete"))
          (linAdjCN (linPositA (compoundA "syntax"))
            (linUseN standard_N)))
      let coordCompl := linConjNP or_Conj [parserNP, standardNP]
      mkPresNegCopulaNP subj coordCompl
  | .coreMainIsRecommendedTarget =>
      let subj := properNameNP "`CoreMain`"
      let complement := linDetCN theDefArt
        (linAdjCN (linPositA (compoundA "recommended"))
          (linUseN target_N))
      let vp := advVP (copulaNP complement)
        (ppAdv for_Prep
          (linMassNP
            (linAdjCN (linPositA (compoundA "core"))
              (linAdjCN (linPositA (compoundA "OSLF/GSLT"))
                (linUseN validation_N)))))
      mkPresPos subj vp
  | .coreDerivePath =>
      let subj := properNameNP "This"
      let complement := linDetCN theDefArt
        (linAdjCN (linPositA (compoundA "core"))
          (linAdjCN
            { s := fun _ => "\"derive a type system from operational semantics\"", isPre := true }
            (linUseN path_N)))
      mkPresPos subj (copulaNP complement)
  | .outcomeIsReusableInterface =>
      let subj := linDetCN theDefArt (linUseN outcome_N)
      let complement := linDetCN aIndefArt
        (linAdjCN (linPositA (compoundA "reusable"))
          (linAdjCN (linPositA (compoundA "logical"))
            (linUseN interface_N)))
      let vp := advVP (copulaNP complement)
        (ppAdv on_top_of_Prep
          (linMassNP
            (linAdjCN (linPositA (compoundA "operational"))
              (linUseN semantics_N))))
      capitalizeFirst (mkPresPos subj vp)
  | .isNotProofOfAllProperties =>
      let subj := properNameNP "It"
      let complement := linDetCN aIndefArt
        (linAdvCN (linUseN proof_N)
          (ppAdv of_Prep (properNameNP "\"all desired properties\"")))
      mkPresNegCopulaNP subj complement

inductive OSLFHeading where
  | title
  | coin
  | native
  | directions
  | moreTime
  | proof
  | examples
  | paid
  | orders
  | quorum
  | weather
  | exports
  | theory
  | reading
  deriving Repr, DecidableEq

def renderOSLFHeading : OSLFHeading → String
  | .title => (refNP "Operational Semantics in Logical Form").s (.NCase .Nom) ++ " (OSLF)"
  | .coin => capitalizeFirst <| (indef (rel (word "coin") "with" (quant "two" .Pl (word "outcome")))).s (.NCase .Nom)
  | .native => headingPlNP (rel (word "question") "in" (refNP "CeTTa"))
  | .directions => capitalizeFirst <| (both (linMassPluralNP (word "successor")) (linMassPluralNP (word "predecessor"))).s (.NCase .Nom)
  | .moreTime => headingNP (rel (word "reachability") "with" (indef (qual "search" "budget")))
  | .proof => headingNP (rel (word "proof") "in" (refNP "Lean"))
  | .examples => headingPlNP (qual "worked" "example")
  | .paid => headingNP (rel (word "communication") "with" (indef (word "purse")))
  | .orders => headingPlNP (qual "evaluation" "order")
  | .quorum => headingNP (qual "quorum" "intersection")
  | .weather => headingPlNP (qual "conflicting" "report")
  | .exports => headingPlNP (qual "compiler" "output")
  | .theory => headingPlNP (rel (word "result") "in" (refNP "Lean"))
  | .reading => headingNP (qual "further" "reading")

def allOSLFHeadings : List OSLFHeading :=
  [ .title
  , .coin
  , .native
  , .directions
  , .moreTime
  , .proof
  , .examples
  , .paid
  , .orders
  , .quorum
  , .weather
  , .exports
  , .theory
  , .reading
  ]

def parseOSLFHeadingLine? (line : String) : Option OSLFHeading :=
  allOSLFHeadings.find? (fun h => renderOSLFHeading h = line)

def prose (xs : List OSLFClaim) : ReadmeBlock :=
  .paragraph (xs.map renderOSLFClaim)

def bullets (xs : List OSLFClaim) : ReadmeBlock :=
  .claimBullets (xs.map fun c => ⟨renderOSLFClaim c⟩)

def sectionTitle (h : OSLFHeading) : ReadmeBlock := .heading 2 (renderOSLFHeading h)
def subsectionTitle (h : OSLFHeading) : ReadmeBlock := .heading 3 (renderOSLFHeading h)
def shell (commands : List String) : ReadmeBlock :=
  .codeBlock "bash" (String.intercalate "\n" commands)

def oslfReadmeBlocks : List ReadmeBlock :=
  [ .heading 1 (renderOSLFHeading .title)
  , prose [.oneMove, .what, .test, .prove, .article]
  , sectionTitle .coin
  , prose [.coin, .reveal]
  , .codeBlock "text"
      "Show(H) ──Reveal──▶ H ◀──TossH── Toss ──TossT──▶ T ◀──Reveal── Show(T)"
  , prose [.possible, .necessary]
  , sectionTitle .native
  , prose [.requirements, .source, .arguments]
  , shell
      [ "rev=" ++ revision
      , "curl -fL \"https://github.com/zariuq/CeTTa/archive/$rev.tar.gz\" -o CeTTa.tar.gz"
      , "tar -xzf CeTTa.tar.gz"
      , "cd \"CeTTa-$rev\""
      , "make BUILD=core oslf"
      , ""
      , "p=tests/tcalc/modules/oslf/Coins.module"
      , "runtime/oslf \"$p\" '(dia (is H))' Toss 1"
      , "q='(box (is H))'"
      , "runtime/oslf \"$p\" \"$q\" Toss 1 > runtime/toss.json"
      , "runtime/oslf --replay \"$p\" \"$q\" Toss runtime/toss.json" ]
  , prose [.readAnswer, .first, .second, .checked]
  , prose [.change, .flip, .coinComplete, .onlyHeads, .old]
  , shell
      [ "sed '/TossT :/d' \"$p\" > runtime/Heads.module"
      , "runtime/oslf runtime/Heads.module \"$q\" Toss 1"
      , "runtime/oslf --replay runtime/Heads.module \"$q\" Toss runtime/toss.json" ]
  , prose [.scope]
  , subsectionTitle .directions
  , prose [.back, .backAll, .twoSources]
  , shell
      [ "runtime/oslf \"$p\" '(before (is Toss))' H 1"
      , "runtime/oslf \"$p\" '(alwaysBefore (is Toss))' H 1" ]
  , prose [.separate, .adjunction]
  , prose [.bot, .dead, .progress]
  , subsectionTitle .moreTime
  , prose [.depth, .path]
  , shell ["runtime/oslf tests/tcalc/modules/oslf/Levels.module '(reach High)' Low 0 1 2"]
  , prose [.suspended, .rounds, .meaning]
  , prose [.bad, .whyBad]
  , prose [.demos, .sourceText]
  , sectionTitle .proof
  , prose [.checkout, .prereq, .script, .reuse]
  , .codeBlock "lean" (String.intercalate "\n"
      [ "import Mettapedia.OSLF.Framework.TypeSynthesis"
      , "import Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls"
      , ""
      , "open Mettapedia.OSLF.Framework.TypeSynthesis"
      , "open Mettapedia.OSLF.NativeTypes.GeneratedLogic"
      , "open Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls"
      , ""
      , "#check langGalois coins"
      , "#eval judge [] (.possibly .any (.is heads)) toss"
      , "#eval judge [] (.necessarily .any (.is heads)) toss"
      , ""
      , "example : OpenHolds Coins [] (.possibly .any (.is heads)) toss :="
      , "  askOpen_proved (show judge [] (.possibly .any (.is heads)) toss ="
      , "    .proved (.instances 1) by decide +kernel)"
      , ""
      , "example : ¬ OpenHolds Coins [] (.necessarily .any (.is heads)) toss :="
      , "  askOpen_refuted (show judge [] (.necessarily .any (.is heads)) toss ="
      , "    .refuted (.atInstance toss (.closedRegion 4)) by decide +kernel)" ])
  , prose [.location]
  , shell
      [ "lake build Mettapedia.OSLF.Framework.TypeSynthesis \\"
      , "  Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls"
      , "lake env lean Toss.lean" ]
  , prose [.results, .reading, .sound]
  , prose [.separateProof, .native]
  , sectionTitle .examples
  , prose [.directory]
  , subsectionTitle .orders
  , prose [.orders, .discard]
  , shell
      [ "p=tests/tcalc/modules/cek/LocalStrategies.module"
      , "t='(RunTerm (App (Lam (lam x Ok)) (App Ok Ok)))'"
      , "q='(reach (ResultTerm Ok))'"
      , "runtime/oslf \"$p\" \"$q\" \"$t\" 8 strategy=ByName"
      , "runtime/oslf \"$p\" \"$q\" \"$t\" 8 strategy=ByValue" ]
  , prose [.orderAnswers, .nameAnswer, .valueAnswer, .valueFailure]
  , subsectionTitle .quorum
  , prose [.quorum, .witnesses, .shared, .counter]
  , shell
      [ "p=examples/oslf/Consensus.module"
      , "runtime/oslf --ask \"$p\" '(everyOf PairSort (atLeast 2 top))' 4"
      , "runtime/oslf --ask \"$p\" '(everyOf PairSort (atLeast 3 top))' 4" ]
  , subsectionTitle .paid
  , prose [.rho, .paid, .law, .evidence]
  , shell
      [ "p=examples/Purses.module#PaidRho"
      , "r='(Par (bag (Receive (fvar a) (lam x (Drop x))) (Send (fvar a) Nil)))'"
      , "runtime/oslf \"$p\" '(dia (rule Comm) top)' \"(Paid $r (Coin None))\" 4"
      , "runtime/oslf \"$p\" '(dia (rule Comm) top)' \"(Paid $r None)\" 4" ]
  , subsectionTitle .weather
  , prose [.weather, .rain, .wind, .missing, .openWorld]
  , prose [.adjacent]
  , shell
      [ "wm=../MeTTapedia/lean/mettapedia/artifacts/oslf-languages/world/WorldModel.module"
      , "runtime/oslf \"$wm\" '(reach (Combine Support Oppose))' '(Extract (Revise Dawn Dusk) Rain)' 6"
      , "runtime/oslf \"$wm\" '(reach Oppose)' '(Extract (Revise Dawn Dusk) Wind)' 6" ]
  , sectionTitle .exports
  , bullets [.exports, .moduleExport, .stepExport]
  , prose [.equations, .host]
  , shell
      [ "p=tests/tcalc/modules/oslf/Coins.module"
      , "runtime/oslf --ntt \"$p\""
      , "runtime/oslf --ntt-module \"$p\" > runtime/CoinPredicates.module"
      , "runtime/oslf --ntt runtime/CoinPredicates.module"
      , "runtime/oslf --transform \"$p\" > runtime/Coins.tcalc"
      , "make BUILD=core cetta"
      , "./cetta --oslf \"$p\" '(dia (is H))' Toss 1" ]
  , prose [.api, .regression]
  , sectionTitle .theory
  , prose [.start, .generated]
  , bullets [.presentation, .issuedCore, .languageLayer, .strategyLayer, .context, .synthesis, .tiny, .finite, .complete, .limit]
  , prose [.game, .force, .reply]
  , sectionTitle .reading
  , prose [.theory, .ntt, .runtimePaper, .trackers]
  ]

def oslfReadmeMarkdown : String :=
  renderDoc oslfReadmeBlocks

/-! ## Grammar and parse-back checks -/

theorem anchor_oslf_turns :
    renderOSLFClaim .oslfTurnsRewriteSystemsIntoInterface =
      "OSLF turns operational rewrite systems into a logical/type-theoretic interface" := by
  decide +kernel

theorem anchor_oslf_is_construction :
    renderOSLFClaim .oslfIsConstruction =
      "OSLF is a construction" := by
  decide +kernel

theorem anchor_takes_rewrite :
    renderOSLFClaim .takesRewriteSystemWithPremises =
      "It takes a rewrite system with premises" := by
  decide +kernel

theorem anchor_not_parser :
    renderOSLFClaim .isNotParserOrStandard =
      "It isn't a parser or a concrete syntax standard" := by
  decide +kernel

theorem anchor_coremain_recommended :
    renderOSLFClaim .coreMainIsRecommendedTarget =
      "`CoreMain` is the recommended target for core OSLF/GSLT validation" := by
  decide +kernel

theorem anchor_core_derive :
    renderOSLFClaim .coreDerivePath =
      "This is the core \"derive a type system from operational semantics\" path" := by
  decide +kernel

theorem anchor_outcome :
    renderOSLFClaim .outcomeIsReusableInterface =
      "The outcome is a reusable logical interface on top of operational semantics" := by
  decide +kernel

theorem anchor_not_proof :
    renderOSLFClaim .isNotProofOfAllProperties =
      "It isn't a proof of \"all desired properties\"" := by
  decide +kernel

def allOSLFClaims : List OSLFClaim :=
  [ .oneMove
  , .what
  , .test
  , .prove
  , .article
  , .coin
  , .reveal
  , .possible
  , .necessary
  , .source
  , .requirements
  , .arguments
  , .readAnswer
  , .first
  , .second
  , .checked
  , .scope
  , .change
  , .flip
  , .coinComplete
  , .onlyHeads
  , .old
  , .back
  , .backAll
  , .twoSources
  , .separate
  , .adjunction
  , .bot
  , .dead
  , .progress
  , .depth
  , .path
  , .demos
  , .suspended
  , .rounds
  , .meaning
  , .host
  , .exports
  , .api
  , .regression
  , .moduleExport
  , .stepExport
  , .equations
  , .bad
  , .whyBad
  , .runtimePaper
  , .checkout
  , .orders
  , .discard
  , .orderAnswers
  , .nameAnswer
  , .valueAnswer
  , .valueFailure
  , .game
  , .force
  , .reply
  , .prereq
  , .location
  , .script
  , .reuse
  , .results
  , .sound
  , .separateProof
  , .reading
  , .native
  , .rho
  , .law
  , .evidence
  , .quorum
  , .witnesses
  , .shared
  , .counter
  , .directory
  , .paid
  , .weather
  , .rain
  , .wind
  , .adjacent
  , .missing
  , .openWorld
  , .sourceText
  , .theory
  , .ntt
  , .presentation
  , .issuedCore
  , .languageLayer
  , .strategyLayer
  , .synthesis
  , .tiny
  , .context
  , .finite
  , .complete
  , .limit
  , .start
  , .generated
  , .trackers
  , .oslfTurnsRewriteSystemsIntoInterface
  , .oslfIsConstruction
  , .takesRewriteSystemWithPremises
  , .isNotParserOrStandard
  , .coreMainIsRecommendedTarget
  , .coreDerivePath
  , .outcomeIsReusableInterface
  , .isNotProofOfAllProperties
  ]

def parseOSLFClaimLine? (line : String) : Option OSLFClaim :=
  allOSLFClaims.find? fun c =>
    let text := renderOSLFClaim c
    text == line || ReadmeTree.ensurePeriod text == line

inductive ParsedOSLFStructuredLine where
  | technical (line : ParsedTechnicalLine)
  | claimBullet (claim : OSLFClaim)
  deriving Repr

def parseSelectedStructuredOSLFLine? (line : String) : Option ParsedOSLFStructuredLine :=
  match parseTechnicalLine? oslfReadmeBlocks line with
  | some t => some (.technical t)
  | none =>
      if (claimBulletLines oslfReadmeBlocks).contains line then
        match parseClaimBulletLine? parseOSLFClaimLine? line with
        | some c => some (.claimBullet c)
        | none => none
      else
        none

def selectedStructuredOSLFLines : List String :=
  technicalLines oslfReadmeBlocks ++
  claimBulletLines oslfReadmeBlocks

def oslfHardAuditPasses : Bool :=
  oslfReadmeBlocks.all (blockPassesHardAuditWith parseOSLFClaimLine? parseOSLFHeadingLine?)

/-! Prove recognition once per kind of block. The grammar may produce
long technical links. Their character encodings play no role in the
proof that the original clause can be found. -/

theorem claim_listed (c : OSLFClaim) : c ∈ allOSLFClaims := by
  cases c <;> decide

theorem heading_listed (h : OSLFHeading) : h ∈ allOSLFHeadings := by
  cases h <;> decide

theorem claim_recognized (c : OSLFClaim) :
    (parseOSLFClaimLine? (renderOSLFClaim c)).isSome = true := by
  rw [parseOSLFClaimLine?, List.isSome_find?, List.any_eq_true]
  exact ⟨c, claim_listed c, by simp⟩

theorem heading_recognized (h : OSLFHeading) :
    (parseOSLFHeadingLine? (renderOSLFHeading h)).isSome = true := by
  rw [parseOSLFHeadingLine?, List.isSome_find?, List.any_eq_true]
  exact ⟨h, heading_listed h, by simp⟩

theorem prose_audit (xs : List OSLFClaim) :
    blockPassesHardAuditWith parseOSLFClaimLine? parseOSLFHeadingLine? (prose xs) = true := by
  rw [prose, blockPassesHardAuditWith, List.all_map, List.all_eq_true]
  exact fun c _ => claim_recognized c

theorem bullets_audit (xs : List OSLFClaim) :
    blockPassesHardAuditWith parseOSLFClaimLine? parseOSLFHeadingLine? (bullets xs) = true := by
  rw [bullets, blockPassesHardAuditWith, List.all_map, List.all_eq_true]
  exact fun c _ => claim_recognized c

theorem code_audit (lang code : String) :
    blockPassesHardAuditWith parseOSLFClaimLine? parseOSLFHeadingLine? (.codeBlock lang code) = true :=
  rfl

theorem heading_audit (n : Nat) (h : OSLFHeading) :
    blockPassesHardAuditWith parseOSLFClaimLine? parseOSLFHeadingLine?
      (.heading n (renderOSLFHeading h)) = true :=
  heading_recognized h

theorem oslf_hard_audit :
    oslfHardAuditPasses = true := by
  simp only [oslfHardAuditPasses, oslfReadmeBlocks, List.all_cons, List.all_nil,
    sectionTitle, subsectionTitle, shell, prose_audit, bullets_audit,
    code_audit, heading_audit, Bool.and_true]

def oslfHeadingImageCheck : Bool :=
  headingRenderImageCheck parseOSLFHeadingLine? renderOSLFHeading oslfReadmeBlocks

theorem heading_images_of_audit (blocks : List ReadmeBlock)
    (passes : blocks.all (blockPassesHardAuditWith parseOSLFClaimLine? parseOSLFHeadingLine?) = true) :
    headingRenderImageCheck parseOSLFHeadingLine? renderOSLFHeading blocks = true := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true] at passes
    obtain ⟨headOK, tailOK⟩ := passes
    have rest := ih tailOK
    cases b with
    | heading level text =>
      obtain ⟨h, found⟩ := Option.isSome_iff_exists.mp headOK
      have hit := found
      unfold parseOSLFHeadingLine? at hit
      have same : renderOSLFHeading h = text := by simpa using List.find?_some hit
      simp only [headingRenderImageCheck, headingEntries, List.foldr_cons, List.all_cons,
        found, same, decide_true, Bool.true_and] at *
      exact rest
    | _ => exact rest

theorem oslf_heading_images :
    oslfHeadingImageCheck = true :=
  heading_images_of_audit _ oslf_hard_audit

theorem oslf_heading_image_witness
    {lvl : Nat} {txt : String}
    (hMem : (lvl, txt) ∈ headingEntries oslfReadmeBlocks) :
    ∃ h, parseOSLFHeadingLine? txt = some h ∧ renderOSLFHeading h = txt := by
  exact headingRenderImageWitness
    parseOSLFHeadingLine? renderOSLFHeading oslfReadmeBlocks
    oslf_heading_images hMem

def insertRenderedBucket (acc : List (String × List OSLFClaim)) (rendered : String) (c : OSLFClaim) :
    List (String × List OSLFClaim) :=
  match acc with
  | [] => [(rendered, [c])]
  | (k, cs) :: rest =>
      if k = rendered then
        (k, c :: cs) :: rest
      else
        (k, cs) :: insertRenderedBucket rest rendered c

def claimRenderedBuckets : List (String × List OSLFClaim) :=
  allOSLFClaims.foldl
    (fun acc c => insertRenderedBucket acc (renderOSLFClaim c) c) []

def ambiguousClaimRenderings : List (String × List OSLFClaim) :=
  claimRenderedBuckets.filter (fun p => p.snd.length > 1)

-- Runtime diagnostics
#eval
  let fails := allOSLFClaims.filter (fun c =>
    parseOSLFClaimLine? (renderOSLFClaim c) != some c)
  if fails.isEmpty then
    "OSLF parse-back check: all claim lines roundtrip"
  else
    s!"OSLF parse-back failures: {repr fails}"

#eval
  if oslfHardAuditPasses then
    "OSLF hard audit: no prose-bearing bypass blocks detected"
  else
    "OSLF hard audit: violation detected"

#eval
  let fails := selectedStructuredOSLFLines.filter
    (fun line =>
      match parseSelectedStructuredOSLFLine? line with
      | none => true
      | _ => false)
  if fails.isEmpty then
    "OSLF parse-back check: selected headings + bullet families roundtrip"
  else
    s!"OSLF structured parse failures: {repr fails}"

#eval
  if ambiguousClaimRenderings.isEmpty then
    "OSLF ambiguity diagnostic: no duplicate renderings across distinct claims"
  else
    s!"OSLF ambiguity diagnostic: duplicate renderings found: {repr ambiguousClaimRenderings}"

end Mettapedia.DocText.OSLFReadmeCompositional
