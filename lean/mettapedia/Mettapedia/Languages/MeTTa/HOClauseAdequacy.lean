module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Portions
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public import Mettapedia.Tools.KernelReflexivity
import all Init.Data.Repr

/-!
# General Mathematical Adequacy of `HOClause.module`

This module formalizes the general mathematical adequacy of `HOClause.module` — higher-order
nominal unification with occurs check and capture-avoiding `binderVar`/`localBinder` scoping,
acyclic `Bindings` lookup and dereferencing with `consCell` normalization, CBV `aLit` wrapping
and stripping, capture-avoiding nominal variable substitution, bound-variable elimination,
clause/entry matching, and deterministic 2-rule ν-GC (`closeFresh` / `closeMatchRes`) —
directly over `DerivesWith (reconstructed text)` loaded from `HOClause.module`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Languages.MeTTa.HOClauseAdequacy

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Loading `HOClause.module` directly from source -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
set_option maxHeartbeats 2000000 in
#joined_theory "../../../../../metta/gslt/module/definitions/ho/HOClause.module" Clauses
end

#assembled_block Clauses

/-- The sort formers declared in `HOClause.module`. -/
def families : List ParametricDecode.Family := read_page% Clauses.block

abbrev H : Sorts := ParametricDecode.heads families

/-- The constructors, judgments, and inference rules of `HOClause.module`. -/
def text : Declarations H := read_page% Clauses.block

theorem block_eq : ParametricDeclarations.assembledBlock [] Clauses.module = .ok Clauses.block := by
  kernel_reflexivity

theorem page_eq : ParametricDeclarations.extendR ⟨[], {}⟩ Clauses.block = .ok ⟨families, text⟩ := by
  kernel_reflexivity

/-- **Source-of-truth theorem:** `families` and `text` are the exact declarations parsed from
`HOClause.module`. -/
theorem language_eq : Clauses.language = .ok ⟨families, text⟩ :=
  ParametricDeclarations.language_of_block block_eq page_eq

theorem distinct : (families.map (·.head.name)).Nodup := by decide +kernel

/-- The places of the sort formers of `HOClause.module`. -/
def formers : FormerPlaces H := .heads distinct

/-- The constructors of `HOClause.module` extended with framework splices. -/
abbrev Terms : Schemes H Constructor := FamilyFormation.WrittenOut.Terms text.constructors

/-- The declared judgments and framework claims of `HOClause.module`. -/
abbrev Judged : Schemes H Relation := JudgmentsWithProofs.table (declared text.judgments) (claims H)

/-- Numbers for the sorts, constructors, and judgments of `HOClause.module`. -/
abbrev numbers : Numbers H (.ofList text.constructors) Judged (nothing H) :=
  provedNumbers formers text.constructors text.judgments

/-- The code of an inference reading of `HOClause.module`. -/
abbrev codeOfReading (r : Reading text) : InferenceCode :=
  codeProved (d := text) (js := text.judgments) (is := text.rules) formers r

/-- Whether every premise of an inference reading is a judgment or claim. -/
def isClaimReading (r : Reading text) : Bool :=
  r.body.1.all fun
    | .claim _ => true
    | _ => false

/-- Code and all-claims flag of an inference reading. -/
def readingEntry (r : Reading text) : InferenceCode × Bool :=
  (codeOfReading r, isClaimReading r)

/-- All 168 inference codes of `HOClause.module`, evaluated once. -/
def codes : List InferenceCode := evaluated% ((found text).map codeOfReading)

/-- The 168 inference codes partitioned into 8 logical groups for modular verification. -/
def group1Codes : List InferenceCode := evaluated% (codes.take 29)
def group2Codes : List InferenceCode := evaluated% ((codes.drop 29).take 17)
def group3Codes : List InferenceCode := evaluated% ((codes.drop 46).take 19)
def group4Codes : List InferenceCode := evaluated% ((codes.drop 65).take 20)
def group5Codes : List InferenceCode := evaluated% ((codes.drop 85).take 20)
def group6Codes : List InferenceCode := evaluated% ((codes.drop 105).take 26)
def group7Codes : List InferenceCode := evaluated% ((codes.drop 131).take 19)
def group8Codes : List InferenceCode := evaluated% ((codes.drop 150).take 18)

theorem counts :
    families.length = 17 ∧
    text.constructors.length = 44 ∧
    text.judgments.length = 53 ∧
    text.rules.length = 168 ∧
    codes.length = 168 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_reflexivity

theorem codes_eq_groups :
    codes = group1Codes ++ (group2Codes ++ (group3Codes ++ (group4Codes ++
      (group5Codes ++ (group6Codes ++ (group7Codes ++ group8Codes)))))) := by
  kernel_reflexivity

/-- Portion check for verifying `codes` and `isClaimReading` against `text` in the Lean kernel. -/
def portion (k : Nat) : Bool :=
  codedFrom readingEntry (0 + k * 10) (((codes.map (·, true)).drop (k * 10)).take 10)

kernel_checks portions : portion below 17

theorem text_read : (readings text).isOk = true ∧ (found text).map readingEntry = codes.map (·, true) :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 10 17 (by decide +kernel) portions)

/-- **Every inference of `HOClause.module` is accepted by the GSLT reader, and `codes` are its
exact coded inferences.** -/
theorem text_coded : (readings text).isOk = true ∧ (found text).map codeOfReading = codes := by
  refine ⟨text_read.1, ?_⟩
  have h := congrArg (List.map Prod.fst) text_read.2
  rw [List.map_map, List.map_map] at h
  exact h.trans (List.map_id _)

/-- **Every premise of every inference in `HOClause.module` is a judgment or claim.** -/
theorem ofClaims_text : OfClaims (inferences text) := by
  refine (ofClaims_iff (readings_found text_coded.1)).mpr fun r mem p pmem => ?_
  have hmem := List.mem_map_of_mem (f := readingEntry) mem
  rw [text_read.2] at hmem
  obtain ⟨_, _, heq⟩ := List.mem_map.mp hmem
  have hall : isClaimReading r = true := (congrArg Prod.snd heq).symm
  have hp := List.all_eq_true.mp hall p pmem
  cases p with
  | claim q => exact ⟨q, rfl⟩
  | _ => cases hp

theorem zero_params_codes : ∀ c ∈ codes, c.parameters = 0 := by decide +kernel

theorem plain_group1 : ∀ c ∈ group1Codes, c.isPlain = true := by decide +kernel
theorem plain_group2 : ∀ c ∈ group2Codes, c.isPlain = true := by decide +kernel
theorem plain_group3 : ∀ c ∈ group3Codes, c.isPlain = true := by decide +kernel
theorem plain_group4 : ∀ c ∈ group4Codes, c.isPlain = true := by decide +kernel

theorem here (t : Tree) : t.substituteMany (SignatureIndexedABT.Scheme.supplied 0 []) = t :=
  SignatureIndexedABT.Term.substituteMany_ids t

/-! ## Sorts, constructors, and judgments of `HOClause.module` -/

theorem var_arity : H "Var" = some 0 := by decide +kernel
theorem name_arity : H "Name" = some 0 := by decide +kernel
theorem value_arity : H "Value" = some 0 := by decide +kernel
theorem atom_arity : H "Atom" = some 0 := by decide +kernel
theorem atoms_arity : H "Atoms" = some 0 := by decide +kernel
theorem body_arity : H "Body" = some 0 := by decide +kernel
theorem clause_arity : H "Clause" = some 0 := by decide +kernel
theorem conjClause_arity : H "ConjClause" = some 0 := by decide +kernel
theorem entry_arity : H "Entry" = some 0 := by decide +kernel
theorem answer_arity : H "Answer" = some 0 := by decide +kernel
theorem atomTag_arity : H "AtomTag" = some 0 := by decide +kernel
theorem bindings_arity : H "Bindings" = some 0 := by decide +kernel
theorem lookupRes_arity : H "LookupRes" = some 0 := by decide +kernel
theorem maybeBindings_arity : H "MaybeBindings" = some 0 := by decide +kernel
theorem occursRes_arity : H "OccursRes" = some 0 := by decide +kernel
theorem pairKind_arity : H "PairKind" = some 0 := by decide +kernel
theorem matchRes_arity : H "MatchRes" = some 0 := by decide +kernel

/-- Enumeration of the 7 `AtomTag` values of `HOClause.module`. -/
inductive AtomTagVal where
  | sym | var | val | expr | cons | lit | binder
  deriving DecidableEq, Repr

/-- Enumeration of the 7 `PairKind` values of `HOClause.module`. -/
inductive PairKindVal where
  | varVar | varLeft | varRight | same | consExpr | exprCons | diff
  deriving DecidableEq, Repr

/-- Exact tag-partition classification function matching `unifyPairKind`. -/
def pairKindOf : AtomTagVal → AtomTagVal → PairKindVal
  | .var, .var => .varVar
  | .var, _ => .varLeft
  | _, .var => .varRight
  | .cons, .expr => .consExpr
  | .expr, .cons => .exprCons
  | t1, t2 => if t1 = t2 then .same else .diff

section Syntax
variable {U : Type}

abbrev varTy : Ty H U := .con "Var" [] var_arity
abbrev nameTy : Ty H U := .con "Name" [] name_arity
abbrev valueTy : Ty H U := .con "Value" [] value_arity
abbrev atomTy : Ty H U := .con "Atom" [] atom_arity
abbrev atomsTy : Ty H U := .con "Atoms" [] atoms_arity
abbrev bodyTy : Ty H U := .con "Body" [] body_arity
abbrev clauseTy : Ty H U := .con "Clause" [] clause_arity
abbrev conjClauseTy : Ty H U := .con "ConjClause" [] conjClause_arity
abbrev entryTy : Ty H U := .con "Entry" [] entry_arity
abbrev answerTy : Ty H U := .con "Answer" [] answer_arity
abbrev atomTagTy : Ty H U := .con "AtomTag" [] atomTag_arity
abbrev bindingsTy : Ty H U := .con "Bindings" [] bindings_arity
abbrev lookupResTy : Ty H U := .con "LookupRes" [] lookupRes_arity
abbrev maybeBindingsTy : Ty H U := .con "MaybeBindings" [] maybeBindings_arity
abbrev occursResTy : Ty H U := .con "OccursRes" [] occursRes_arity
abbrev pairKindTy : Ty H U := .con "PairKind" [] pairKind_arity
abbrev matchResTy : Ty H U := .con "MatchRes" [] matchRes_arity

abbrev arrowTy (a b : Ty H U) : Ty H U :=
  ⟨.arrow a.expr b.expr, Bool.and_eq_true_iff.mpr ⟨a.valid, b.valid⟩⟩

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The judgments and claims of `HOClause.module` in context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged U) F Γ

/-! ### Typed term constructors (all 44 constructors + higher-order lambda) -/

def symTerm (n : T F Γ nameTy) : T F Γ atomTy :=
  .op (.inl ⟨.declared ⟨.inl (0 : Fin 44), noSorts⟩, rfl⟩) (.cons n .nil)
def varTerm (v : T F Γ varTy) : T F Γ atomTy :=
  .op (.inl ⟨.declared ⟨.inl (1 : Fin 44), noSorts⟩, rfl⟩) (.cons v .nil)
def valTerm (k : T F Γ valueTy) : T F Γ atomTy :=
  .op (.inl ⟨.declared ⟨.inl (2 : Fin 44), noSorts⟩, rfl⟩) (.cons k .nil)
def exprTerm (xs : T F Γ atomsTy) : T F Γ atomTy :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 44), noSorts⟩, rfl⟩) (.cons xs .nil)
def consCellTerm (hd tl : T F Γ atomTy) : T F Γ atomTy :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 44), noSorts⟩, rfl⟩) (.cons hd (.cons tl .nil))
def aLitTerm (a : T F Γ atomTy) : T F Γ atomTy :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 44), noSorts⟩, rfl⟩) (.cons a .nil)

def aNilTerm : T F Γ atomsTy :=
  .op (.inl ⟨.declared ⟨.inl (6 : Fin 44), noSorts⟩, rfl⟩) .nil
def aConsTerm (x : T F Γ atomTy) (xs : T F Γ atomsTy) : T F Γ atomsTy :=
  .op (.inl ⟨.declared ⟨.inl (7 : Fin 44), noSorts⟩, rfl⟩) (.cons x (.cons xs .nil))

def bodyTerm (a : T F Γ atomTy) : T F Γ bodyTy :=
  .op (.inl ⟨.declared ⟨.inl (8 : Fin 44), noSorts⟩, rfl⟩) (.cons a .nil)
def bodyFreshTerm (b : T F (varTy :: Γ) bodyTy) : T F Γ bodyTy :=
  .op (.inl ⟨.declared ⟨.inl (9 : Fin 44), noSorts⟩, rfl⟩) (.cons b .nil)

def ruleTerm (pat : T F Γ atomTy) (rhs : T F Γ bodyTy) : T F Γ clauseTy :=
  .op (.inl ⟨.declared ⟨.inl (10 : Fin 44), noSorts⟩, rfl⟩) (.cons pat (.cons rhs .nil))
def bindTerm (c : T F (atomTy :: Γ) clauseTy) : T F Γ clauseTy :=
  .op (.inl ⟨.declared ⟨.inl (11 : Fin 44), noSorts⟩, rfl⟩) (.cons c .nil)

def cDoneTerm (rhs : T F Γ atomTy) : T F Γ conjClauseTy :=
  .op (.inl ⟨.declared ⟨.inl (12 : Fin 44), noSorts⟩, rfl⟩) (.cons rhs .nil)
def cGoalTerm (pat : T F Γ atomTy) (rest : T F Γ conjClauseTy) : T F Γ conjClauseTy :=
  .op (.inl ⟨.declared ⟨.inl (13 : Fin 44), noSorts⟩, rfl⟩) (.cons pat (.cons rest .nil))
def cBindTerm (c : T F (atomTy :: Γ) conjClauseTy) : T F Γ conjClauseTy :=
  .op (.inl ⟨.declared ⟨.inl (14 : Fin 44), noSorts⟩, rfl⟩) (.cons c .nil)

def itemTerm (a : T F Γ atomTy) : T F Γ entryTy :=
  .op (.inl ⟨.declared ⟨.inl (15 : Fin 44), noSorts⟩, rfl⟩) (.cons a .nil)
def itemBindTerm (e : T F (varTy :: Γ) entryTy) : T F Γ entryTy :=
  .op (.inl ⟨.declared ⟨.inl (16 : Fin 44), noSorts⟩, rfl⟩) (.cons e .nil)

def ansValTerm (a : T F Γ atomTy) : T F Γ answerTy :=
  .op (.inl ⟨.declared ⟨.inl (17 : Fin 44), noSorts⟩, rfl⟩) (.cons a .nil)
def ansFreshTerm (a : T F (varTy :: Γ) answerTy) : T F Γ answerTy :=
  .op (.inl ⟨.declared ⟨.inl (18 : Fin 44), noSorts⟩, rfl⟩) (.cons a .nil)

def tgSymTerm : T F Γ atomTagTy := .op (.inl ⟨.declared ⟨.inl (19 : Fin 44), noSorts⟩, rfl⟩) .nil
def tgVarTerm : T F Γ atomTagTy := .op (.inl ⟨.declared ⟨.inl (20 : Fin 44), noSorts⟩, rfl⟩) .nil
def tgValTerm : T F Γ atomTagTy := .op (.inl ⟨.declared ⟨.inl (21 : Fin 44), noSorts⟩, rfl⟩) .nil
def tgExprTerm : T F Γ atomTagTy := .op (.inl ⟨.declared ⟨.inl (22 : Fin 44), noSorts⟩, rfl⟩) .nil
def tgConsTerm : T F Γ atomTagTy := .op (.inl ⟨.declared ⟨.inl (23 : Fin 44), noSorts⟩, rfl⟩) .nil
def tgLitTerm : T F Γ atomTagTy := .op (.inl ⟨.declared ⟨.inl (24 : Fin 44), noSorts⟩, rfl⟩) .nil
def tgBinderTerm : T F Γ atomTagTy := .op (.inl ⟨.declared ⟨.inl (25 : Fin 44), noSorts⟩, rfl⟩) .nil

def bNilTerm : T F Γ bindingsTy := .op (.inl ⟨.declared ⟨.inl (26 : Fin 44), noSorts⟩, rfl⟩) .nil
def bConsTerm (v : T F Γ varTy) (a : T F Γ atomTy) (rest : T F Γ bindingsTy) : T F Γ bindingsTy :=
  .op (.inl ⟨.declared ⟨.inl (27 : Fin 44), noSorts⟩, rfl⟩) (.cons v (.cons a (.cons rest .nil)))

def luNoneTerm : T F Γ lookupResTy := .op (.inl ⟨.declared ⟨.inl (28 : Fin 44), noSorts⟩, rfl⟩) .nil
def luSomeTerm (a : T F Γ atomTy) : T F Γ lookupResTy :=
  .op (.inl ⟨.declared ⟨.inl (29 : Fin 44), noSorts⟩, rfl⟩) (.cons a .nil)

def mbNoneTerm : T F Γ maybeBindingsTy := .op (.inl ⟨.declared ⟨.inl (30 : Fin 44), noSorts⟩, rfl⟩) .nil
def mbSomeTerm (b : T F Γ bindingsTy) : T F Γ maybeBindingsTy :=
  .op (.inl ⟨.declared ⟨.inl (31 : Fin 44), noSorts⟩, rfl⟩) (.cons b .nil)

def occNoTerm : T F Γ occursResTy := .op (.inl ⟨.declared ⟨.inl (32 : Fin 44), noSorts⟩, rfl⟩) .nil
def occYesTerm : T F Γ occursResTy := .op (.inl ⟨.declared ⟨.inl (33 : Fin 44), noSorts⟩, rfl⟩) .nil

def pkVarVarTerm : T F Γ pairKindTy := .op (.inl ⟨.declared ⟨.inl (34 : Fin 44), noSorts⟩, rfl⟩) .nil
def pkVarLeftTerm : T F Γ pairKindTy := .op (.inl ⟨.declared ⟨.inl (35 : Fin 44), noSorts⟩, rfl⟩) .nil
def pkVarRightTerm : T F Γ pairKindTy := .op (.inl ⟨.declared ⟨.inl (36 : Fin 44), noSorts⟩, rfl⟩) .nil
def pkSameTerm : T F Γ pairKindTy := .op (.inl ⟨.declared ⟨.inl (37 : Fin 44), noSorts⟩, rfl⟩) .nil
def pkConsExprTerm : T F Γ pairKindTy := .op (.inl ⟨.declared ⟨.inl (38 : Fin 44), noSorts⟩, rfl⟩) .nil
def pkExprConsTerm : T F Γ pairKindTy := .op (.inl ⟨.declared ⟨.inl (39 : Fin 44), noSorts⟩, rfl⟩) .nil
def pkDiffTerm : T F Γ pairKindTy := .op (.inl ⟨.declared ⟨.inl (40 : Fin 44), noSorts⟩, rfl⟩) .nil

def mrNoneTerm : T F Γ matchResTy := .op (.inl ⟨.declared ⟨.inl (41 : Fin 44), noSorts⟩, rfl⟩) .nil
def mrFreshTerm (r : T F (varTy :: Γ) matchResTy) : T F Γ matchResTy :=
  .op (.inl ⟨.declared ⟨.inl (42 : Fin 44), noSorts⟩, rfl⟩) (.cons r .nil)
def mrOkTerm (b : T F Γ bindingsTy) (bd : T F Γ bodyTy) : T F Γ matchResTy :=
  .op (.inl ⟨.declared ⟨.inl (43 : Fin 44), noSorts⟩, rfl⟩) (.cons b (.cons bd .nil))

/-- Built-in higher-order lambda `^x. body : a -> b`. -/
def lamTerm {a b : Ty H U} (body : T F (a :: Γ) b) : T F Γ (arrowTy a b) :=
  .op (.inl ⟨.lambda a b, rfl⟩) (.cons body .nil)

/-! ### Typed encoders and binder-context operations -/

def atomTagTerm : AtomTagVal → T F Γ atomTagTy
  | .sym => tgSymTerm
  | .var => tgVarTerm
  | .val => tgValTerm
  | .expr => tgExprTerm
  | .cons => tgConsTerm
  | .lit => tgLitTerm
  | .binder => tgBinderTerm

def pairKindTerm : PairKindVal → T F Γ pairKindTy
  | .varVar => pkVarVarTerm
  | .varLeft => pkVarLeftTerm
  | .varRight => pkVarRightTerm
  | .same => pkSameTerm
  | .consExpr => pkConsExprTerm
  | .exprCons => pkExprConsTerm
  | .diff => pkDiffTerm

def occursTerm : Bool → T F Γ occursResTy
  | false => occNoTerm
  | true => occYesTerm

def lookupTerm : Option (T F Γ atomTy) → T F Γ lookupResTy
  | none => luNoneTerm
  | some a => luSomeTerm a

def encodeAtoms : List (T F Γ atomTy) → T F Γ atomsTy
  | [] => aNilTerm
  | x :: xs => aConsTerm x (encodeAtoms xs)

def encodeBindings : List (T F Γ varTy × T F Γ atomTy) → T F Γ bindingsTy
  | [] => bNilTerm
  | (v, a) :: rest => bConsTerm v a (encodeBindings rest)

def maybeBindingsTerm : Option (T F Γ bindingsTy) → T F Γ maybeBindingsTy
  | none => mbNoneTerm
  | some b => mbSomeTerm b

/-- Weaken a typed term across one fresh binder sort. -/
def weaken1 {s t : Ty H U} (u : T F Γ s) : T F (t :: Γ) s :=
  Mettapedia.OSLF.Binding.rename (fun _ v => .succ v) u

/-- Instantiate the top bound `Atom` variable in a typed term with `varTerm (.var .zero)`
under a fresh `Var` binder. -/
def openAtomAsVar {s : Ty H U} (t : T F (atomTy :: Γ) s) : T F (varTy :: Γ) s :=
  let σ : (s' : Ty H U) → Var (atomTy :: Γ) s' → T F (varTy :: Γ) s'
    | _, .zero => varTerm (.var .zero)
    | _, .succ w => .var (.succ w)
  Mettapedia.OSLF.Binding.bind σ t

/-- Rename a 1-binder `Var`-parameterized term to reference the inner `Var` (`.idx 0`)
under two fresh `Var` binders. -/
def atVarInner {s : Ty H U} (f : T F (varTy :: Γ) s) : T F (varTy :: varTy :: Γ) s :=
  let ρ : (s' : Ty H U) → Var (varTy :: Γ) s' → Var (varTy :: varTy :: Γ) s'
    | _, .zero => .zero
    | _, .succ w => .succ (.succ w)
  Mettapedia.OSLF.Binding.rename ρ f

/-- Rename a 1-binder `Var`-parameterized term to reference the outer `Var` (`.idx 1`)
under two fresh `Var` binders. -/
def atVarOuter {s : Ty H U} (f : T F (varTy :: Γ) s) : T F (varTy :: varTy :: Γ) s :=
  let ρ : (s' : Ty H U) → Var (varTy :: Γ) s' → Var (varTy :: varTy :: Γ) s'
    | _, .zero => .succ .zero
    | _, .succ w => .succ (.succ w)
  Mettapedia.OSLF.Binding.rename ρ f

/-! ### Typed judgment constructors (all 53 declared judgments + apartness claim) -/

def binderVarJ (a : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (0 : Fin 53), noSorts⟩, .cons a .nil⟩
def localBinderJ (a : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (1 : Fin 53), noSorts⟩, .cons a .nil⟩
def nonExprJ (a : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (2 : Fin 53), noSorts⟩, .cons a .nil⟩
def atomTagJ (a : T F Γ atomTy) (tg : T F Γ atomTagTy) : J F Γ :=
  ⟨⟨.inl (3 : Fin 53), noSorts⟩, .cons a (.cons tg .nil)⟩
def differentJ (a b : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (4 : Fin 53), noSorts⟩, .cons a (.cons b .nil)⟩
def distinctJ (a b : T F Γ nameTy) : J F Γ :=
  ⟨⟨.inl (5 : Fin 53), noSorts⟩, .cons a (.cons b .nil)⟩

def lookupVarJ (b : T F Γ bindingsTy) (v : T F Γ varTy) (out : T F Γ lookupResTy) : J F Γ :=
  ⟨⟨.inl (6 : Fin 53), noSorts⟩, .cons b (.cons v (.cons out .nil))⟩
def walkJ (b : T F Γ bindingsTy) (a out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (7 : Fin 53), noSorts⟩, .cons b (.cons a (.cons out .nil))⟩
def walkStepJ (lu : T F Γ lookupResTy) (b : T F Γ bindingsTy) (v : T F Γ varTy) (out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (8 : Fin 53), noSorts⟩, .cons lu (.cons b (.cons v (.cons out .nil)))⟩

def occursInJ (v : T F Γ varTy) (b : T F Γ bindingsTy) (a : T F Γ atomTy) (out : T F Γ occursResTy) : J F Γ :=
  ⟨⟨.inl (9 : Fin 53), noSorts⟩, .cons v (.cons b (.cons a (.cons out .nil)))⟩
def occursWalkedJ (v : T F Γ varTy) (b : T F Γ bindingsTy) (a : T F Γ atomTy) (out : T F Γ occursResTy) : J F Γ :=
  ⟨⟨.inl (10 : Fin 53), noSorts⟩, .cons v (.cons b (.cons a (.cons out .nil)))⟩
def occursInListJ (v : T F Γ varTy) (b : T F Γ bindingsTy) (xs : T F Γ atomsTy) (out : T F Γ occursResTy) : J F Γ :=
  ⟨⟨.inl (11 : Fin 53), noSorts⟩, .cons v (.cons b (.cons xs (.cons out .nil)))⟩
def occursNextJ (r : T F Γ occursResTy) (v : T F Γ varTy) (b : T F Γ bindingsTy) (t : T F Γ atomTy)
    (out : T F Γ occursResTy) : J F Γ :=
  ⟨⟨.inl (12 : Fin 53), noSorts⟩, .cons r (.cons v (.cons b (.cons t (.cons out .nil))))⟩
def occursListNextJ (r : T F Γ occursResTy) (v : T F Γ varTy) (b : T F Γ bindingsTy) (xs : T F Γ atomsTy)
    (out : T F Γ occursResTy) : J F Γ :=
  ⟨⟨.inl (13 : Fin 53), noSorts⟩, .cons r (.cons v (.cons b (.cons xs (.cons out .nil))))⟩
def bindIfNoOccursJ (r : T F Γ occursResTy) (v : T F Γ varTy) (a : T F Γ atomTy) (b : T F Γ bindingsTy)
    (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (14 : Fin 53), noSorts⟩, .cons r (.cons v (.cons a (.cons b (.cons out .nil))))⟩

def unifyPairKindJ (t1 t2 : T F Γ atomTagTy) (pk : T F Γ pairKindTy) : J F Γ :=
  ⟨⟨.inl (15 : Fin 53), noSorts⟩, .cons t1 (.cons t2 (.cons pk .nil))⟩
def unifyJ (a c : T F Γ atomTy) (b : T F Γ bindingsTy) (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (16 : Fin 53), noSorts⟩, .cons a (.cons c (.cons b (.cons out .nil)))⟩
def unifyByKindJ (pk : T F Γ pairKindTy) (a c : T F Γ atomTy) (b : T F Γ bindingsTy)
    (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (17 : Fin 53), noSorts⟩, .cons pk (.cons a (.cons c (.cons b (.cons out .nil))))⟩
def unifyVarVarJ (v w : T F Γ varTy) (b : T F Γ bindingsTy) (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (18 : Fin 53), noSorts⟩, .cons v (.cons w (.cons b (.cons out .nil)))⟩
def unifySameJ (a c : T F Γ atomTy) (b : T F Γ bindingsTy) (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (19 : Fin 53), noSorts⟩, .cons a (.cons c (.cons b (.cons out .nil)))⟩
def unifyConsExprJ (h t : T F Γ atomTy) (ys : T F Γ atomsTy) (b : T F Γ bindingsTy)
    (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (20 : Fin 53), noSorts⟩, .cons h (.cons t (.cons ys (.cons b (.cons out .nil))))⟩
def unifyExprConsJ (xs : T F Γ atomsTy) (h t : T F Γ atomTy) (b : T F Γ bindingsTy)
    (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (21 : Fin 53), noSorts⟩, .cons xs (.cons h (.cons t (.cons b (.cons out .nil))))⟩
def unifyListJ (xs ys : T F Γ atomsTy) (b : T F Γ bindingsTy) (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (22 : Fin 53), noSorts⟩, .cons xs (.cons ys (.cons b (.cons out .nil)))⟩
def unifyListNextJ (mb : T F Γ maybeBindingsTy) (xs ys : T F Γ atomsTy) (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (23 : Fin 53), noSorts⟩, .cons mb (.cons xs (.cons ys (.cons out .nil)))⟩
def unifyThenJ (mb : T F Γ maybeBindingsTy) (a c : T F Γ atomTy) (out : T F Γ maybeBindingsTy) : J F Γ :=
  ⟨⟨.inl (24 : Fin 53), noSorts⟩, .cons mb (.cons a (.cons c (.cons out .nil)))⟩

def mkConsJ (h t out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (25 : Fin 53), noSorts⟩, .cons h (.cons t (.cons out .nil))⟩
def derefAtomJ (b : T F Γ bindingsTy) (a out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (26 : Fin 53), noSorts⟩, .cons b (.cons a (.cons out .nil))⟩
def derefLookupJ (lu : T F Γ lookupResTy) (b : T F Γ bindingsTy) (v : T F Γ varTy) (out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (27 : Fin 53), noSorts⟩, .cons lu (.cons b (.cons v (.cons out .nil)))⟩
def derefAtomsJ (b : T F Γ bindingsTy) (xs ys : T F Γ atomsTy) : J F Γ :=
  ⟨⟨.inl (28 : Fin 53), noSorts⟩, .cons b (.cons xs (.cons ys .nil))⟩
def derefBodyJ (b : T F Γ bindingsTy) (bd bd2 : T F Γ bodyTy) : J F Γ :=
  ⟨⟨.inl (29 : Fin 53), noSorts⟩, .cons b (.cons bd (.cons bd2 .nil))⟩
def derefClauseJ (b : T F Γ bindingsTy) (cl cl2 : T F Γ clauseTy) : J F Γ :=
  ⟨⟨.inl (30 : Fin 53), noSorts⟩, .cons b (.cons cl (.cons cl2 .nil))⟩
def derefConjJ (b : T F Γ bindingsTy) (cj cj2 : T F Γ conjClauseTy) : J F Γ :=
  ⟨⟨.inl (31 : Fin 53), noSorts⟩, .cons b (.cons cj (.cons cj2 .nil))⟩

def wrapValJ (a out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (32 : Fin 53), noSorts⟩, .cons a (.cons out .nil)⟩
def stripLitTopJ (a out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (33 : Fin 53), noSorts⟩, .cons a (.cons out .nil)⟩
def stripLitJ (a out : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (34 : Fin 53), noSorts⟩, .cons a (.cons out .nil)⟩
def stripLitAtomsJ (xs ys : T F Γ atomsTy) : J F Γ :=
  ⟨⟨.inl (35 : Fin 53), noSorts⟩, .cons xs (.cons ys .nil)⟩
def stripLitBodyJ (bd bd2 : T F Γ bodyTy) : J F Γ :=
  ⟨⟨.inl (36 : Fin 53), noSorts⟩, .cons bd (.cons bd2 .nil)⟩
def stripLitClauseJ (cl cl2 : T F Γ clauseTy) : J F Γ :=
  ⟨⟨.inl (37 : Fin 53), noSorts⟩, .cons cl (.cons cl2 .nil)⟩
def stripLitConjJ (cj cj2 : T F Γ conjClauseTy) : J F Γ :=
  ⟨⟨.inl (38 : Fin 53), noSorts⟩, .cons cj (.cons cj2 .nil)⟩

def substVarAtomJ (z : T F Γ varTy) (r a a2 : T F Γ atomTy) : J F Γ :=
  ⟨⟨.inl (39 : Fin 53), noSorts⟩, .cons z (.cons r (.cons a (.cons a2 .nil)))⟩
def substVarAtomsJ (z : T F Γ varTy) (r : T F Γ atomTy) (xs ys : T F Γ atomsTy) : J F Γ :=
  ⟨⟨.inl (40 : Fin 53), noSorts⟩, .cons z (.cons r (.cons xs (.cons ys .nil)))⟩
def substVarBodyJ (z : T F Γ varTy) (r : T F Γ atomTy) (bd bd2 : T F Γ bodyTy) : J F Γ :=
  ⟨⟨.inl (41 : Fin 53), noSorts⟩, .cons z (.cons r (.cons bd (.cons bd2 .nil)))⟩
def substVarClauseJ (z : T F Γ varTy) (r : T F Γ atomTy) (cl cl2 : T F Γ clauseTy) : J F Γ :=
  ⟨⟨.inl (42 : Fin 53), noSorts⟩, .cons z (.cons r (.cons cl (.cons cl2 .nil)))⟩
def substVarConjJ (z : T F Γ varTy) (r : T F Γ atomTy) (cj cj2 : T F Γ conjClauseTy) : J F Γ :=
  ⟨⟨.inl (43 : Fin 53), noSorts⟩, .cons z (.cons r (.cons cj (.cons cj2 .nil)))⟩
def substEntryVarJ (z : T F Γ varTy) (r : T F Γ atomTy) (e e2 : T F Γ entryTy) : J F Γ :=
  ⟨⟨.inl (44 : Fin 53), noSorts⟩, .cons z (.cons r (.cons e (.cons e2 .nil)))⟩

def elimVarBindingsJ (z : T F Γ varTy) (r : T F Γ atomTy) (b b2 : T F Γ bindingsTy) : J F Γ :=
  ⟨⟨.inl (45 : Fin 53), noSorts⟩, .cons z (.cons r (.cons b (.cons b2 .nil)))⟩
def elimMatchResJ (z : T F Γ varTy) (mr out : T F Γ matchResTy) : J F Γ :=
  ⟨⟨.inl (46 : Fin 53), noSorts⟩, .cons z (.cons mr (.cons out .nil))⟩
def elimMatchOkJ (lu : T F Γ lookupResTy) (z : T F Γ varTy) (b : T F Γ bindingsTy) (bd : T F Γ bodyTy)
    (out : T F Γ matchResTy) : J F Γ :=
  ⟨⟨.inl (47 : Fin 53), noSorts⟩, .cons lu (.cons z (.cons b (.cons bd (.cons out .nil))))⟩
def closeMatchResJ (f : T F Γ (arrowTy varTy matchResTy)) (out : T F Γ matchResTy) : J F Γ :=
  ⟨⟨.inl (48 : Fin 53), noSorts⟩, .cons f (.cons out .nil)⟩
def mkMatchResJ (mb : T F Γ maybeBindingsTy) (bd : T F Γ bodyTy) (out : T F Γ matchResTy) : J F Γ :=
  ⟨⟨.inl (49 : Fin 53), noSorts⟩, .cons mb (.cons bd (.cons out .nil))⟩
def matchClauseJ (cl : T F Γ clauseTy) (arg : T F Γ atomTy) (b : T F Γ bindingsTy)
    (out : T F Γ matchResTy) : J F Γ :=
  ⟨⟨.inl (50 : Fin 53), noSorts⟩, .cons cl (.cons arg (.cons b (.cons out .nil)))⟩
def matchEntryClauseJ (e : T F Γ entryTy) (cl : T F Γ clauseTy) (b : T F Γ bindingsTy)
    (out : T F Γ matchResTy) : J F Γ :=
  ⟨⟨.inl (51 : Fin 53), noSorts⟩, .cons e (.cons cl (.cons b (.cons out .nil)))⟩

def closeFreshJ (f : T F Γ (arrowTy varTy answerTy)) (out : T F Γ answerTy) : J F Γ :=
  ⟨⟨.inl (52 : Fin 53), noSorts⟩, .cons f (.cons out .nil)⟩

/-- The apartness claim `[s] l /= r`. -/
def apartJ {s : Ty H U} (l r : T F Γ s) : J F Γ :=
  ⟨⟨.inr .apart, fun _ => s⟩, .cons l (.cons r .nil)⟩

end Syntax

/-! ## Pure `Tree`-Level Representation, Structural Views, & De Bruijn / Nominal Algebra -/

section TreeModel

abbrev symT (n : Tree) : Tree := .node (.operation 0 []) (.cons 0 n .nil)
abbrev varT (v : Tree) : Tree := .node (.operation 1 []) (.cons 0 v .nil)
abbrev valT (k : Tree) : Tree := .node (.operation 2 []) (.cons 0 k .nil)
abbrev exprT (xs : Tree) : Tree := .node (.operation 3 []) (.cons 0 xs .nil)
abbrev consCellT (hd tl : Tree) : Tree := .node (.operation 4 []) (.cons 0 hd (.cons 0 tl .nil))
abbrev aLitT (a : Tree) : Tree := .node (.operation 5 []) (.cons 0 a .nil)

abbrev aNilT : Tree := .node (.operation 6 []) .nil
abbrev aConsT (x xs : Tree) : Tree := .node (.operation 7 []) (.cons 0 x (.cons 0 xs .nil))

abbrev bodyT (a : Tree) : Tree := .node (.operation 8 []) (.cons 0 a .nil)
abbrev bodyFreshT (b : Tree) : Tree := .node (.operation 9 []) (.cons 1 b .nil)

abbrev ruleT (pat rhs : Tree) : Tree := .node (.operation 10 []) (.cons 0 pat (.cons 0 rhs .nil))
abbrev bindT (c : Tree) : Tree := .node (.operation 11 []) (.cons 1 c .nil)

abbrev cDoneT (rhs : Tree) : Tree := .node (.operation 12 []) (.cons 0 rhs .nil)
abbrev cGoalT (pat rest : Tree) : Tree := .node (.operation 13 []) (.cons 0 pat (.cons 0 rest .nil))
abbrev cBindT (c : Tree) : Tree := .node (.operation 14 []) (.cons 1 c .nil)

abbrev itemT (a : Tree) : Tree := .node (.operation 15 []) (.cons 0 a .nil)
abbrev itemBindT (e : Tree) : Tree := .node (.operation 16 []) (.cons 1 e .nil)

abbrev ansValT (a : Tree) : Tree := .node (.operation 17 []) (.cons 0 a .nil)
abbrev ansFreshT (a : Tree) : Tree := .node (.operation 18 []) (.cons 1 a .nil)

abbrev tgSymT : Tree := .node (.operation 19 []) .nil
abbrev tgVarT : Tree := .node (.operation 20 []) .nil
abbrev tgValT : Tree := .node (.operation 21 []) .nil
abbrev tgExprT : Tree := .node (.operation 22 []) .nil
abbrev tgConsT : Tree := .node (.operation 23 []) .nil
abbrev tgLitT : Tree := .node (.operation 24 []) .nil
abbrev tgBinderT : Tree := .node (.operation 25 []) .nil

abbrev bNilT : Tree := .node (.operation 26 []) .nil
abbrev bConsT (v a rest : Tree) : Tree := .node (.operation 27 []) (.cons 0 v (.cons 0 a (.cons 0 rest .nil)))

abbrev luNoneT : Tree := .node (.operation 28 []) .nil
abbrev luSomeT (a : Tree) : Tree := .node (.operation 29 []) (.cons 0 a .nil)

abbrev mbNoneT : Tree := .node (.operation 30 []) .nil
abbrev mbSomeT (b : Tree) : Tree := .node (.operation 31 []) (.cons 0 b .nil)

abbrev occNoT : Tree := .node (.operation 32 []) .nil
abbrev occYesT : Tree := .node (.operation 33 []) .nil

abbrev pkVarVarT : Tree := .node (.operation 34 []) .nil
abbrev pkVarLeftT : Tree := .node (.operation 35 []) .nil
abbrev pkVarRightT : Tree := .node (.operation 36 []) .nil
abbrev pkSameT : Tree := .node (.operation 37 []) .nil
abbrev pkConsExprT : Tree := .node (.operation 38 []) .nil
abbrev pkExprConsT : Tree := .node (.operation 39 []) .nil
abbrev pkDiffT : Tree := .node (.operation 40 []) .nil

abbrev mrNoneT : Tree := .node (.operation 41 []) .nil
abbrev mrFreshT (r : Tree) : Tree := .node (.operation 42 []) (.cons 1 r .nil)
abbrev mrOkT (b bd : Tree) : Tree := .node (.operation 43 []) (.cons 0 b (.cons 0 bd .nil))

abbrev varArrowAnsT (f : Tree) : Tree := .node (.lambda (.former 0 []) (.former 9 [])) (.cons 1 f .nil)
abbrev varArrowMrT (f : Tree) : Tree := .node (.lambda (.former 0 []) (.former 16 [])) (.cons 1 f .nil)

abbrev binderVarT (a : Tree) : Tree := .node (.judgment 0 []) (.cons 0 a .nil)
abbrev localBinderT (a : Tree) : Tree := .node (.judgment 1 []) (.cons 0 a .nil)

def atomTagT : AtomTagVal → Tree
  | .sym => tgSymT | .var => tgVarT | .val => tgValT | .expr => tgExprT
  | .cons => tgConsT | .lit => tgLitT | .binder => tgBinderT

def pairKindT : PairKindVal → Tree
  | .varVar => pkVarVarT | .varLeft => pkVarLeftT | .varRight => pkVarRightT
  | .same => pkSameT | .consExpr => pkConsExprT | .exprCons => pkExprConsT | .diff => pkDiffT

def occursT : Bool → Tree
  | false => occNoT | true => occYesT

def lookupT : Option Tree → Tree
  | none => luNoneT | some a => luSomeT a

def encodeBindingsT : List (Tree × Tree) → Tree
  | [] => bNilT
  | (v, a) :: rest => bConsT v a (encodeBindingsT rest)

def encodeMaybeBindingsT : Option (List (Tree × Tree)) → Tree
  | none => mbNoneT
  | some bl => mbSomeT (encodeBindingsT bl)

theorem atomTagT_injective : Function.Injective atomTagT := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

theorem pairKindT_injective : Function.Injective pairKindT := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

theorem occursT_injective : Function.Injective occursT := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

theorem lookupT_injective : Function.Injective lookupT := by
  intro a b h
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · simp only [lookupT, SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at h
    exact congrArg some h

theorem encodeBindingsT_injective : Function.Injective encodeBindingsT := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => cases h
  | cons p r1 ih =>
      rcases p with ⟨v1, a1⟩
      intro l2 h
      cases l2 with
      | nil => cases h
      | cons q r2 =>
          rcases q with ⟨v2, a2⟩
          simp only [encodeBindingsT, SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at h
          obtain ⟨rfl, rfl, hr⟩ := h
          exact congrArg₂ List.cons rfl (ih hr)

theorem encodeMaybeBindingsT_injective : Function.Injective encodeMaybeBindingsT := by
  intro a b h
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · simp only [encodeMaybeBindingsT, SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at h
    exact congrArg some (encodeBindingsT_injective h)

/-! ### Clean structural views on `Tree` (collapses raw-tree case analysis uniformly) -/

/-- Constructor-level view of an `Atom` tree (independent of `bv`). -/
inductive RawAtomView where
  | sym (n : Tree)
  | var (v : Tree)
  | val (k : Tree)
  | expr (xs : Tree)
  | consCell (h t : Tree)
  | aLit (a : Tree)
  | other

def viewRawAtom : Tree → RawAtomView
  | .node (.operation 0 []) (.cons 0 n .nil) => .sym n
  | .node (.operation 1 []) (.cons 0 v .nil) => .var v
  | .node (.operation 2 []) (.cons 0 k .nil) => .val k
  | .node (.operation 3 []) (.cons 0 xs .nil) => .expr xs
  | .node (.operation 4 []) (.cons 0 h (.cons 0 t .nil)) => .consCell h t
  | .node (.operation 5 []) (.cons 0 a .nil) => .aLit a
  | _ => .other

/-- Structural view of an `Atoms` list tree. -/
inductive AtomsView where
  | nil
  | cons (x xs : Tree)
  | other

def viewAtoms : Tree → AtomsView
  | .node (.operation 6 []) .nil => .nil
  | .node (.operation 7 []) (.cons 0 x (.cons 0 xs .nil)) => .cons x xs
  | _ => .other

/-- `bv`-aware structural view of an `Atom` tree (distinguishing `binderVar` indices). -/
inductive AtomView where
  | sym (n : Tree)
  | var (v : Tree)
  | val (k : Tree)
  | expr (xs : Tree)
  | consCell (h t : Tree)
  | aLit (a : Tree)
  | binder (k : Nat)
  | other

def viewAtom (bv : Nat → Bool) : Tree → AtomView
  | .node (.operation 0 []) (.cons 0 n .nil) => .sym n
  | .node (.operation 1 []) (.cons 0 v .nil) => .var v
  | .node (.operation 2 []) (.cons 0 k .nil) => .val k
  | .node (.operation 3 []) (.cons 0 xs .nil) => .expr xs
  | .node (.operation 4 []) (.cons 0 h (.cons 0 t .nil)) => .consCell h t
  | .node (.operation 5 []) (.cons 0 a .nil) => .aLit a
  | .idx k => if bv k then .binder k else .other
  | _ => .other

theorem viewRawAtom_eq_sym {a n : Tree} (h : viewRawAtom a = .sym n) : a = symT n := by
  unfold viewRawAtom at h; split at h <;> cases h; rfl
theorem viewRawAtom_eq_var {a v : Tree} (h : viewRawAtom a = .var v) : a = varT v := by
  unfold viewRawAtom at h; split at h <;> cases h; rfl
theorem viewRawAtom_eq_val {a k : Tree} (h : viewRawAtom a = .val k) : a = valT k := by
  unfold viewRawAtom at h; split at h <;> cases h; rfl
theorem viewRawAtom_eq_expr {a xs : Tree} (h : viewRawAtom a = .expr xs) : a = exprT xs := by
  unfold viewRawAtom at h; split at h <;> cases h; rfl
theorem viewRawAtom_eq_consCell {a h1 t1 : Tree} (h : viewRawAtom a = .consCell h1 t1) : a = consCellT h1 t1 := by
  unfold viewRawAtom at h; split at h <;> cases h; rfl
theorem viewRawAtom_eq_aLit {a u : Tree} (h : viewRawAtom a = .aLit u) : a = aLitT u := by
  unfold viewRawAtom at h; split at h <;> cases h; rfl

theorem viewAtoms_eq_nil {xs : Tree} (h : viewAtoms xs = .nil) : xs = aNilT := by
  unfold viewAtoms at h; split at h <;> cases h; rfl
theorem viewAtoms_eq_cons {xs x xs' : Tree} (h : viewAtoms xs = .cons x xs') : xs = aConsT x xs' := by
  unfold viewAtoms at h; split at h <;> cases h; rfl

theorem viewAtom_eq_sym {bv : Nat → Bool} {a n : Tree} (h : viewAtom bv a = .sym n) : a = symT n := by
  unfold viewAtom at h; split at h <;> (try split at h) <;> cases h; rfl
theorem viewAtom_eq_var {bv : Nat → Bool} {a v : Tree} (h : viewAtom bv a = .var v) : a = varT v := by
  unfold viewAtom at h; split at h <;> (try split at h) <;> cases h; rfl
theorem viewAtom_eq_val {bv : Nat → Bool} {a k : Tree} (h : viewAtom bv a = .val k) : a = valT k := by
  unfold viewAtom at h; split at h <;> (try split at h) <;> cases h; rfl
theorem viewAtom_eq_expr {bv : Nat → Bool} {a xs : Tree} (h : viewAtom bv a = .expr xs) : a = exprT xs := by
  unfold viewAtom at h; split at h <;> (try split at h) <;> cases h; rfl
theorem viewAtom_eq_consCell {bv : Nat → Bool} {a h1 t1 : Tree} (h : viewAtom bv a = .consCell h1 t1) :
    a = consCellT h1 t1 := by
  unfold viewAtom at h; split at h <;> (try split at h) <;> cases h; rfl
theorem viewAtom_eq_aLit {bv : Nat → Bool} {a u : Tree} (h : viewAtom bv a = .aLit u) : a = aLitT u := by
  unfold viewAtom at h; split at h <;> (try split at h) <;> cases h; rfl
theorem viewAtom_eq_binder {bv : Nat → Bool} {a : Tree} {k : Nat} (h : viewAtom bv a = .binder k) :
    a = .idx k ∧ bv k = true := by
  unfold viewAtom at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · split at h
    · rename_i hbv; cases h; exact ⟨rfl, hbv⟩
    · cases h
  · cases h

theorem sizeOf_lt_of_viewRawAtom_expr {a xs : Tree} (h : viewRawAtom a = .expr xs) : sizeOf xs < sizeOf a := by
  rw [viewRawAtom_eq_expr h]; simp
theorem sizeOf_lt_of_viewRawAtom_consCell {a h1 t1 : Tree} (h : viewRawAtom a = .consCell h1 t1) :
    sizeOf h1 < sizeOf a ∧ sizeOf t1 < sizeOf a := by
  rw [viewRawAtom_eq_consCell h]; simp; omega
theorem sizeOf_lt_of_viewRawAtom_aLit {a u : Tree} (h : viewRawAtom a = .aLit u) : sizeOf u < sizeOf a := by
  rw [viewRawAtom_eq_aLit h]; simp
theorem sizeOf_lt_of_viewAtoms_cons {xs x xs' : Tree} (h : viewAtoms xs = .cons x xs') :
    sizeOf x < sizeOf xs ∧ sizeOf xs' < sizeOf xs := by
  rw [viewAtoms_eq_cons h]; simp; omega

theorem viewRawAtom_lift (c d : Nat) (a : Tree) :
    viewRawAtom (a.lift c d) = match viewRawAtom a with
      | .sym n => .sym (n.lift c d)
      | .var v => .var (v.lift c d)
      | .val k => .val (k.lift c d)
      | .expr xs => .expr (xs.lift c d)
      | .consCell h t => .consCell (h.lift c d) (t.lift c d)
      | .aLit u => .aLit (u.lift c d)
      | .other => .other := by
  cases a with
  | idx i =>
      simp only [SignatureIndexedABT.Term.lift]
      split <;> rfl
  | node hd fs =>
      cases hd with
      | operation i ss =>
          cases ss with
          | cons _ _ => simp [SignatureIndexedABT.Term.lift, viewRawAtom]
          | nil =>
              cases fs with
              | nil => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewRawAtom]
              | cons n t r =>
                  cases n with
                  | succ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewRawAtom]
                  | zero =>
                      cases r with
                      | nil =>
                          match i with
                          | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
                              simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewRawAtom]
                      | cons m u r2 =>
                          cases m with
                          | succ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewRawAtom]
                          | zero =>
                              cases r2 with
                              | cons _ _ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewRawAtom]
                              | nil =>
                                  match i with
                                  | 4 | 0 | 1 | 2 | 3 | 5 | _ + 6 =>
                                      simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewRawAtom]
      | _ => simp [SignatureIndexedABT.Term.lift, viewRawAtom]

theorem viewAtoms_lift (c d : Nat) (xs : Tree) :
    viewAtoms (xs.lift c d) = match viewAtoms xs with
      | .nil => .nil
      | .cons x xs' => .cons (x.lift c d) (xs'.lift c d)
      | .other => .other := by
  cases xs with
  | idx i =>
      simp only [SignatureIndexedABT.Term.lift]
      split <;> rfl
  | node hd fs =>
      cases hd with
      | operation i ss =>
          cases ss with
          | cons _ _ => simp [SignatureIndexedABT.Term.lift, viewAtoms]
          | nil =>
              cases fs with
              | nil =>
                  match i with
                  | 6 | 0 | 1 | 2 | 3 | 4 | 5 | 7 | _ + 8 =>
                      simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewAtoms]
              | cons n t r =>
                  cases n with
                  | succ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewAtoms]
                  | zero =>
                      cases r with
                      | nil => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewAtoms]
                      | cons m u r2 =>
                          cases m with
                          | succ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewAtoms]
                          | zero =>
                              cases r2 with
                              | cons _ _ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewAtoms]
                              | nil =>
                                  match i with
                                  | 7 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 8 =>
                                      simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, viewAtoms]
      | _ => simp [SignatureIndexedABT.Term.lift, viewAtoms]

/-! ### De Bruijn shifting, `dropAt?`, and exact ν-GC equivalence -/

mutual
theorem lift_injective_aux (c d : Nat) : ∀ {t u : Tree}, t.lift c d = u.lift c d → t = u
  | .idx i, .idx j, h => by
      simp only [SignatureIndexedABT.Term.lift] at h
      split at h <;> split at h
      · simp only [SignatureIndexedABT.Term.idx.injEq] at h; exact congrArg SignatureIndexedABT.Term.idx h
      · simp only [SignatureIndexedABT.Term.idx.injEq] at h; omega
      · simp only [SignatureIndexedABT.Term.idx.injEq] at h; omega
      · simp only [SignatureIndexedABT.Term.idx.injEq] at h; exact congrArg SignatureIndexedABT.Term.idx (by omega)
  | .node k fs, .node k' gs, h => by
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.node.injEq] at h
      obtain ⟨rfl, hfs⟩ := h
      exact congrArg (SignatureIndexedABT.Term.node k) (fields_lift_injective_aux c d hfs)
  | .idx _, .node _ _, h => by simp only [SignatureIndexedABT.Term.lift] at h; split at h <;> cases h
  | .node _ _, .idx _, h => by simp only [SignatureIndexedABT.Term.lift] at h; split at h <;> cases h

theorem fields_lift_injective_aux (c d : Nat) :
    ∀ {fs gs : Fields HeadCode},
      SignatureIndexedABT.Term.Fields.lift c d fs = SignatureIndexedABT.Term.Fields.lift c d gs →
        fs = gs
  | .nil, .nil, _ => rfl
  | .cons n t r, .cons n' t' r', h => by
      simp only [SignatureIndexedABT.Term.Fields.lift, Fields.cons.injEq] at h
      obtain ⟨rfl, ht, hr⟩ := h
      exact congrArg₂ (Fields.cons n) (lift_injective_aux (c + n) d ht) (fields_lift_injective_aux c d hr)
  | .nil, .cons _ _ _, h | .cons _ _ _, .nil, h => by
      simp only [SignatureIndexedABT.Term.Fields.lift] at h; cases h
end

theorem lift_injective (c d : Nat) : Function.Injective (SignatureIndexedABT.Term.lift (Head := HeadCode) c d) :=
  fun _ _ h => lift_injective_aux c d h

mutual
theorem dropAt?_lift_one (c : Nat) : ∀ t : Tree, (t.lift c 1).dropAt? c = some t
  | .idx i => by
      simp only [SignatureIndexedABT.Term.lift]
      by_cases hi : i < c
      · simp only [hi, ite_true, SignatureIndexedABT.Term.dropAt?]
      · have h1 : ¬(i + 1 < c) := by omega
        have h2 : ¬(i + 1 = c) := by omega
        simp only [hi, ite_false, SignatureIndexedABT.Term.dropAt?, h1, h2, Nat.add_sub_cancel]
  | .node k fs => by
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.dropAt?,
        fields_dropAt?_lift_one c fs]
      rfl

theorem fields_dropAt?_lift_one (c : Nat) :
    ∀ fs : Fields HeadCode,
      SignatureIndexedABT.Term.Fields.dropAt? c (SignatureIndexedABT.Term.Fields.lift c 1 fs) = some fs
  | .nil => rfl
  | .cons n t r => by
      simp only [SignatureIndexedABT.Term.Fields.lift, SignatureIndexedABT.Term.Fields.dropAt?,
        dropAt?_lift_one (c + n) t, fields_dropAt?_lift_one c r]
      rfl
end

mutual
theorem lift_one_of_dropAt?_eq_some (c : Nat) :
    ∀ {t u : Tree}, t.dropAt? c = some u → u.lift c 1 = t
  | .idx i, u, h => by
      simp only [SignatureIndexedABT.Term.dropAt?] at h
      by_cases hlt : i < c
      · simp only [hlt, ite_true, Option.some.injEq] at h
        subst h; simp [SignatureIndexedABT.Term.lift, hlt]
      · by_cases heq : i = c
        · simp [heq] at h
        · simp only [hlt, heq, ite_false, Option.some.injEq] at h
          subst h
          have hge : ¬(i - 1 < c) := by omega
          simp only [SignatureIndexedABT.Term.lift, hge, ite_false]
          congr 1; omega
  | .node k fs, u, h => by
      simp only [SignatureIndexedABT.Term.dropAt?] at h
      cases hfs : SignatureIndexedABT.Term.Fields.dropAt? c fs with
      | none => rw [hfs] at h; cases h
      | some gs =>
          rw [hfs] at h
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          cases h
          simp only [SignatureIndexedABT.Term.lift, fields_lift_one_of_dropAt?_eq_some c hfs]

theorem fields_lift_one_of_dropAt?_eq_some (c : Nat) :
    ∀ {fs gs : Fields HeadCode},
      SignatureIndexedABT.Term.Fields.dropAt? c fs = some gs →
        SignatureIndexedABT.Term.Fields.lift c 1 gs = fs
  | .nil, gs, h => by cases h; rfl
  | .cons n t r, gs, h => by
      simp only [SignatureIndexedABT.Term.Fields.dropAt?] at h
      cases ht : SignatureIndexedABT.Term.dropAt? (c + n) t with
      | none => rw [ht] at h; cases h
      | some t' =>
          rw [ht] at h
          simp only [Option.bind_eq_bind, Option.bind_some] at h
          cases hr : SignatureIndexedABT.Term.Fields.dropAt? c r with
          | none => rw [hr] at h; cases h
          | some r' =>
              rw [hr] at h
              simp only [Option.bind_some, Option.some.injEq] at h
              cases h
              simp only [SignatureIndexedABT.Term.Fields.lift,
                lift_one_of_dropAt?_eq_some (c + n) ht,
                fields_lift_one_of_dropAt?_eq_some c hr]
end

theorem dropAt?_eq_some_iff_lift (t u : Tree) : t.dropAt? 0 = some u ↔ t = u.lift 0 1 :=
  ⟨fun h => (lift_one_of_dropAt?_eq_some 0 h).symm, fun h => h ▸ dropAt?_lift_one 0 u⟩

theorem supplied_one_idx0 (t : Tree) :
    t.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [.idx 0]) = t := by
  have h : SignatureIndexedABT.Scheme.supplied (K := HeadCode) 1 [.idx 0] = SignatureIndexedABT.Term.idx := by
    funext i
    cases i with
    | zero => rfl
    | succ k => simp [SignatureIndexedABT.Scheme.supplied]
  rw [h]
  exact SignatureIndexedABT.Term.substituteMany_ids t

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
mutual
theorem close_eq_iff_dropAt?_isSome (c : Nat) :
    ∀ t : Tree,
      t.substituteMany (underBinders c (SignatureIndexedABT.Scheme.supplied 2 [.idx 1])) =
        t.substituteMany (underBinders c (SignatureIndexedABT.Scheme.supplied 2 [.idx 0])) ↔
      (t.dropAt? c).isSome = true
  | .idx i => by
      simp only [SignatureIndexedABT.Term.substituteMany_idx, SignatureIndexedABT.Term.dropAt?]
      by_cases hlt : i < c
      · simp [SignatureIndexedABT.Scheme.underBinders_below _ hlt, hlt]
      · rw [SignatureIndexedABT.Scheme.underBinders_above _ (by omega),
            SignatureIndexedABT.Scheme.underBinders_above _ (by omega)]
        by_cases heq : i = c
        · subst heq
          simp only [Nat.sub_self, SignatureIndexedABT.Scheme.supplied, List.getElem?_cons_zero,
            Option.getD_some, SignatureIndexedABT.Scheme.lift_idx, SignatureIndexedABT.Term.idx.injEq,
            hlt, ite_true, ite_false, Option.isSome_none, Bool.false_eq_true, iff_false]
          omega
        · have hpos1 : ([SignatureIndexedABT.Term.idx (Head := HeadCode) 1]).length ≤ i - c := by simp; omega
          have hpos0 : ([SignatureIndexedABT.Term.idx (Head := HeadCode) 0]).length ≤ i - c := by simp; omega
          simp only [SignatureIndexedABT.Scheme.supplied, List.getElem?_eq_none hpos1,
            List.getElem?_eq_none hpos0, Option.getD_none, List.length_singleton,
            hlt, heq, ite_false, Option.isSome_some]
  | .node k fs => by
      simp only [substitute_node, SignatureIndexedABT.Term.node.injEq, true_and,
        SignatureIndexedABT.Term.dropAt?]
      rw [fields_close_eq_iff_dropAt?_isSome c fs]
      cases SignatureIndexedABT.Term.Fields.dropAt? c fs <;> simp

theorem fields_close_eq_iff_dropAt?_isSome (c : Nat) :
    ∀ fs : Fields HeadCode,
      substituteFields (underBinders c (SignatureIndexedABT.Scheme.supplied 2 [.idx 1])) fs =
        substituteFields (underBinders c (SignatureIndexedABT.Scheme.supplied 2 [.idx 0])) fs ↔
      (SignatureIndexedABT.Term.Fields.dropAt? c fs).isSome = true
  | .nil => by simp [substitute_fields_nil, SignatureIndexedABT.Term.Fields.dropAt?]
  | .cons n t r => by
      simp only [substitute_fields_cons, Fields.cons.injEq, true_and,
        SignatureIndexedABT.Scheme.underBinders_underBinders,
        SignatureIndexedABT.Term.Fields.dropAt?]
      rw [close_eq_iff_dropAt?_isSome (c + n) t, fields_close_eq_iff_dropAt?_isSome c r]
      cases SignatureIndexedABT.Term.dropAt? (c + n) t <;>
        cases SignatureIndexedABT.Term.Fields.dropAt? c r <;> simp
end

/-- **Fundamental 2-rule ν-GC Equivalence:** substituting two fresh variables into a 1-binder
tree yields distinct trees if and only if the bound variable (`.idx 0`) genuinely occurs free. -/
theorem close_apart_iff_dropAt?_none (t : Tree) :
    t.substituteMany (SignatureIndexedABT.Scheme.supplied 2 [.idx 1]) ≠
      t.substituteMany (SignatureIndexedABT.Scheme.supplied 2 [.idx 0]) ↔
    t.dropAt? 0 = none := by
  have h := close_eq_iff_dropAt?_isSome 0 t
  simp only [Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns.underBinders_zero] at h
  cases hd : t.dropAt? 0 with
  | none =>
      simp only [hd, Option.isSome_none, Bool.false_eq_true, iff_false] at h
      exact ⟨fun _ => rfl, fun _ => h⟩
  | some u =>
      simp only [hd, Option.isSome_some, iff_true] at h
      exact ⟨fun hne => absurd h hne, fun hc => nomatch hc⟩

/-! ### Binder environment & `BinderClean` hypotheses -/

/-- Whether judgment tree `t` is one of the 53 declared `HOClause` judgments or apartness (`56`). -/
def RelevantTree : Tree → Prop
  | .node (.judgment i _) _ => i < 53 ∨ i = 56
  | _ => False

/-- Decidable lookup of `binderVar(.idx k)` in a coded hypothesis list. -/
def bvOf (hs : List Tree) (k : Nat) : Bool :=
  hs.contains (binderVarT (.idx k))

/-- Decidable lookup of `localBinder(.idx k)` in a coded hypothesis list. -/
def lvOf (hs : List Tree) (k : Nat) : Bool :=
  hs.contains (localBinderT (.idx k))

/-- Shift a `binderVar` predicate across `d` newly introduced non-`binderVar` binders (`fresh y:Var`). -/
def liftBV (d : Nat) (bv : Nat → Bool) (k : Nat) : Bool :=
  decide (d ≤ k) && bv (k - d)

/-- Extend a `binderVar` predicate with a new `binderVar(.idx 0)` (`fresh x:Atom with binderVar(x)`). -/
def shiftBV (bv : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => bv k

/-- A hypothesis list is binder-clean if its only `HOClause`-relevant entries are disjoint
`binderVar(.idx k)` / `localBinder(.idx k)` declarations. -/
def BinderClean (hs : List Tree) : Prop :=
  (∀ h ∈ hs, ¬ RelevantTree h ∨ (∃ k, h = binderVarT (.idx k)) ∨ (∃ k, h = localBinderT (.idx k))) ∧
  (∀ k, ¬ (binderVarT (.idx k) ∈ hs ∧ localBinderT (.idx k) ∈ hs))

theorem binderClean_nil : BinderClean [] := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h.1)⟩

theorem relevantTree_lift (d : Nat) (t : Tree) : RelevantTree (t.lift 0 d) ↔ RelevantTree t := by
  cases t with
  | idx _ => simp [SignatureIndexedABT.Term.lift, RelevantTree]
  | node head _ => cases head <;> simp [SignatureIndexedABT.Term.lift, RelevantTree]

theorem binderVarT_lift (d k : Nat) : (binderVarT (.idx k)).lift 0 d = binderVarT (.idx (k + d)) := by
  simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]

theorem localBinderT_lift (d k : Nat) : (localBinderT (.idx k)).lift 0 d = localBinderT (.idx (k + d)) := by
  simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]

theorem binderClean_lift (d : Nat) {hs : List Tree} (h : BinderClean hs) :
    BinderClean (hs.map (·.lift 0 d)) := by
  refine ⟨fun t ht => ?_, fun k ⟨hb, hl⟩ => ?_⟩
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    rcases h.1 t0 ht0 with hnr | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl (mt (relevantTree_lift d t0).mp hnr)
    · exact Or.inr (Or.inl ⟨k + d, binderVarT_lift d k⟩)
    · exact Or.inr (Or.inr ⟨k + d, localBinderT_lift d k⟩)
  · obtain ⟨t1, ht1, heq1⟩ := List.mem_map.mp hb
    obtain ⟨t2, ht2, heq2⟩ := List.mem_map.mp hl
    rcases h.1 t1 ht1 with hnr | ⟨k1, rfl⟩ | ⟨k1, rfl⟩
    · have : RelevantTree (t1.lift 0 d) := by rw [heq1]; exact Or.inl (by decide)
      exact hnr ((relevantTree_lift d t1).mp this)
    · rcases h.1 t2 ht2 with hnr2 | ⟨k2, rfl⟩ | ⟨k2, rfl⟩
      · have : RelevantTree (t2.lift 0 d) := by rw [heq2]; exact Or.inl (by decide)
        exact hnr2 ((relevantTree_lift d t2).mp this)
      · rw [binderVarT_lift] at heq2; cases heq2
      · rw [binderVarT_lift] at heq1; rw [localBinderT_lift] at heq2
        simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq,
          SignatureIndexedABT.Term.idx.injEq, true_and, and_true] at heq1 heq2
        have : k1 = k2 := by omega
        subst this
        exact h.2 k1 ⟨ht1, ht2⟩
    · rw [localBinderT_lift] at heq1; cases heq1

theorem binderClean_cons_binderVar0 {hs : List Tree} (h : BinderClean hs) :
    BinderClean (binderVarT (.idx 0) :: hs.map (·.lift 0 1)) := by
  have hlift := binderClean_lift 1 h
  refine ⟨fun t ht => ?_, fun k ⟨hb, hl⟩ => ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht'
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact hlift.1 t ht'
  · rcases List.mem_cons.mp hl with h0 | hl'
    · cases h0
    · rcases List.mem_cons.mp hb with h0 | hb'
      · simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq,
          SignatureIndexedABT.Term.idx.injEq, true_and, and_true] at h0
        subst h0
        obtain ⟨t2, ht2, heq2⟩ := List.mem_map.mp hl'
        rcases h.1 t2 ht2 with hnr2 | ⟨k2, rfl⟩ | ⟨k2, rfl⟩
        · have : RelevantTree (t2.lift 0 1) := by rw [heq2]; exact Or.inl (by decide)
          exact hnr2 ((relevantTree_lift 1 t2).mp this)
        · rw [binderVarT_lift] at heq2; cases heq2
        · rw [localBinderT_lift] at heq2
          simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq,
            SignatureIndexedABT.Term.idx.injEq, true_and, and_true] at heq2
          omega
      · exact hlift.2 k ⟨hb', hl'⟩

theorem bvOf_eq_true_iff (hs : List Tree) (k : Nat) :
    bvOf hs k = true ↔ binderVarT (.idx k) ∈ hs :=
  List.contains_iff_mem

theorem lvOf_eq_true_iff (hs : List Tree) (k : Nat) :
    lvOf hs k = true ↔ localBinderT (.idx k) ∈ hs :=
  List.contains_iff_mem

theorem bvOf_false_of_lvOf {hs : List Tree} (h : BinderClean hs) {k : Nat}
    (hl : lvOf hs k = true) : bvOf hs k = false := by
  by_contra hne
  have hb : bvOf hs k = true := by cases hbv : bvOf hs k <;> simp_all
  exact h.2 k ⟨(bvOf_eq_true_iff hs k).mp hb, (lvOf_eq_true_iff hs k).mp hl⟩

theorem bvOf_lift (d : Nat) (hs : List Tree) (k : Nat) :
    bvOf (hs.map (·.lift 0 d)) k = liftBV d (bvOf hs) k := by
  apply Bool.eq_iff_iff.mpr
  rw [bvOf_eq_true_iff, liftBV, Bool.and_eq_true, decide_eq_true_eq, bvOf_eq_true_iff]
  constructor
  · intro hm
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
    cases t with
    | idx _ => simp [SignatureIndexedABT.Term.lift] at heq
    | node hd fs =>
        cases hd with
        | judgment i ss =>
            cases fs with
            | nil => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at heq
            | cons n u rest =>
                cases rest with
                | cons _ _ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at heq
                | nil =>
                    cases u with
                    | node _ _ =>
                        simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at heq
                    | idx j =>
                        simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                          SignatureIndexedABT.Term.node.injEq, HeadCode.judgment.injEq,
                          Fields.cons.injEq, and_true] at heq
                        obtain ⟨⟨rfl, rfl⟩, rfl, hj⟩ := heq
                        simp only [Nat.reduceAdd, Nat.not_lt_zero, ite_false,
                          SignatureIndexedABT.Term.idx.injEq] at hj
                        subst hj
                        refine ⟨by omega, ?_⟩
                        simpa [Nat.add_sub_cancel] using ht
        | _ => simp [SignatureIndexedABT.Term.lift] at heq
  · rintro ⟨hge, hm⟩
    refine List.mem_map.mpr ⟨binderVarT (.idx (k - d)), hm, ?_⟩
    rw [binderVarT_lift, Nat.sub_add_cancel hge]

theorem bvOf_cons_binderVar0 (hs : List Tree) (k : Nat) :
    bvOf (binderVarT (.idx 0) :: hs.map (·.lift 0 1)) k = shiftBV (bvOf hs) k := by
  cases k with
  | zero => simp [bvOf, shiftBV]
  | succ k =>
      apply Bool.eq_iff_iff.mpr
      rw [bvOf_eq_true_iff, List.mem_cons]
      have hne : binderVarT (.idx (k + 1)) ≠ binderVarT (.idx 0) := by intro h; cases h
      simp only [hne, false_or]
      rw [← bvOf_eq_true_iff, bvOf_lift 1 hs (k + 1), liftBV, shiftBV]
      simp

/-! ### Well-formed `Tree` predicates -/

mutual
/-- Well-formed `Atom` tree under `binderVar` predicate `bv`. -/
inductive WFAtom (bv : Nat → Bool) : Tree → Prop where
  | sym (n : Tree) : WFAtom bv (symT n)
  | var (v : Tree) : WFAtom bv (varT v)
  | val (k : Tree) : WFAtom bv (valT k)
  | expr {xs : Tree} : WFAtoms bv xs → WFAtom bv (exprT xs)
  | consCell {h t : Tree} : WFAtom bv h → WFAtom bv t → WFAtom bv (consCellT h t)
  | aLit {a : Tree} : WFAtom bv a → WFAtom bv (aLitT a)
  | binder {k : Nat} : bv k = true → WFAtom bv (.idx k)

/-- Well-formed `Atoms` list tree under `binderVar` predicate `bv`. -/
inductive WFAtoms (bv : Nat → Bool) : Tree → Prop where
  | nil : WFAtoms bv aNilT
  | cons {x xs : Tree} : WFAtom bv x → WFAtoms bv xs → WFAtoms bv (aConsT x xs)
end

/-- Well-formed `Atom` tree also allowing `localBinder` indices (for `walk` / `occursIn`). -/
inductive WFAtomLoc (bv lv : Nat → Bool) : Tree → Prop where
  | ofAtom {a : Tree} : WFAtom bv a → WFAtomLoc bv lv a
  | local_ {k : Nat} : lv k = true → WFAtomLoc bv lv (.idx k)

/-- Well-formed `Body` tree under `binderVar` predicate `bv`. -/
inductive WFBody : (Nat → Bool) → Tree → Prop where
  | body {bv a} : WFAtom bv a → WFBody bv (bodyT a)
  | bodyFresh {bv b} : WFBody (liftBV 1 bv) b → WFBody bv (bodyFreshT b)

/-- Well-formed `Clause` tree under `binderVar` predicate `bv`. -/
inductive WFClause : (Nat → Bool) → Tree → Prop where
  | rule {bv p r} : WFAtom bv p → WFBody bv r → WFClause bv (ruleT p r)
  | bind {bv c} : WFClause (shiftBV bv) c → WFClause bv (bindT c)

/-- Well-formed `ConjClause` tree under `binderVar` predicate `bv`. -/
inductive WFConj : (Nat → Bool) → Tree → Prop where
  | done {bv a} : WFAtom bv a → WFConj bv (cDoneT a)
  | goal {bv p rest} : WFAtom bv p → WFConj bv rest → WFConj bv (cGoalT p rest)
  | bind {bv c} : WFConj (shiftBV bv) c → WFConj bv (cBindT c)

/-- Well-formed `Entry` tree under `binderVar` predicate `bv`. -/
inductive WFEntry : (Nat → Bool) → Tree → Prop where
  | item {bv a} : WFAtom bv a → WFEntry bv (itemT a)
  | itemBind {bv e} : WFEntry (liftBV 1 bv) e → WFEntry bv (itemBindT e)

/-- All RHS atoms in a `Bindings` list are well-formed under `bv`. -/
def WFBindings (bv : Nat → Bool) (bl : List (Tree × Tree)) : Prop :=
  ∀ p ∈ bl, WFAtom bv p.2

theorem wfAtom_mono {bv1 bv2 : Nat → Bool} (hm : ∀ k, bv1 k = true → bv2 k = true) :
    ∀ {a}, WFAtom bv1 a → WFAtom bv2 a
  | _, .sym n => .sym n
  | _, .var v => .var v
  | _, .val k => .val k
  | _, .expr hxs => .expr (wfAtoms_mono hm hxs)
  | _, .consCell hh ht => .consCell (wfAtom_mono hm hh) (wfAtom_mono hm ht)
  | _, .aLit ha => .aLit (wfAtom_mono hm ha)
  | _, .binder hk => .binder (hm _ hk)
where
  wfAtoms_mono {bv1 bv2 : Nat → Bool} (hm : ∀ k, bv1 k = true → bv2 k = true) :
      ∀ {xs}, WFAtoms bv1 xs → WFAtoms bv2 xs
    | _, .nil => .nil
    | _, .cons hx hxs => .cons (wfAtom_mono hm hx) (wfAtoms_mono hm hxs)

theorem wfAtom_lift {bv : Nat → Bool} (d : Nat) :
    ∀ {a}, WFAtom bv a → WFAtom (liftBV d bv) (a.lift 0 d)
  | _, .sym _ => .sym _
  | _, .var _ => .var _
  | _, .val _ => .val _
  | _, .expr hxs => .expr (wfAtoms_lift d hxs)
  | _, .consCell hh ht => .consCell (wfAtom_lift d hh) (wfAtom_lift d ht)
  | _, .aLit ha => .aLit (wfAtom_lift d ha)
  | _, .binder (k := k) hk => by
      change WFAtom (liftBV d bv) (.idx (k + d))
      exact .binder (by simp [liftBV, hk])
where
  wfAtoms_lift {bv : Nat → Bool} (d : Nat) :
      ∀ {xs}, WFAtoms bv xs → WFAtoms (liftBV d bv) (xs.lift 0 d)
    | _, .nil => .nil
    | _, .cons hx hxs => .cons (wfAtom_lift d hx) (wfAtoms_lift d hxs)

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
theorem wfAtom_open0 {bv : Nat → Bool} :
    ∀ {a}, WFAtom (shiftBV bv) a →
      WFAtom (liftBV 1 bv) (a.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]))
  | _, .sym _ => by simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]; exact .sym _
  | _, .var _ => by simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]; exact .var _
  | _, .val _ => by simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]; exact .val _
  | _, .expr hxs => by
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .expr (wfAtoms_open0 hxs)
  | _, .consCell hh ht => by
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .consCell (wfAtom_open0 hh) (wfAtom_open0 ht)
  | _, .aLit ha => by
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .aLit (wfAtom_open0 ha)
  | _, .binder (k := k) hk => by
      cases k with
      | zero => exact .var (.idx 0)
      | succ k =>
          change WFAtom (liftBV 1 bv) (.idx (k + 1))
          exact .binder (by simpa [liftBV, shiftBV] using hk)
where
  wfAtoms_open0 {bv : Nat → Bool} :
      ∀ {xs}, WFAtoms (shiftBV bv) xs →
        WFAtoms (liftBV 1 bv) (xs.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]))
    | _, .nil => by simp only [substitute_node, substitute_fields_nil]; exact .nil
    | _, .cons hx hxs => by
        simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
        exact .cons (wfAtom_open0 hx) (wfAtoms_open0 hxs)

/-! ### Association-list `Bindings`, variable footprint, acyclicity, `walk`, `deref`, and `occurs` -/

/-- Association-list lookup matching `lookupVar`. -/
def lookupList (bl : List (Tree × Tree)) (v : Tree) : Option Tree :=
  match bl with
  | [] => none
  | (w, a) :: rest => if w = v then some a else lookupList rest v

/-- Lift every variable and atom in a `Bindings` list at cutoff `c` by amount `d`. -/
def liftBindingsAt (c d : Nat) (bl : List (Tree × Tree)) : List (Tree × Tree) :=
  bl.map fun p => (p.1.lift c d, p.2.lift c d)

/-- Lift every variable and atom in a `Bindings` list across `d` binders at cutoff 0. -/
abbrev liftBindings (d : Nat) (bl : List (Tree × Tree)) : List (Tree × Tree) :=
  liftBindingsAt 0 d bl

theorem encodeBindingsT_liftAt (c d : Nat) (bl : List (Tree × Tree)) :
    encodeBindingsT (liftBindingsAt c d bl) = (encodeBindingsT bl).lift c d := by
  induction bl with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨v, a⟩
      simp only [liftBindingsAt, List.map_cons, encodeBindingsT,
        SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero]
      rw [← ih]; rfl

theorem encodeBindingsT_lift (d : Nat) (bl : List (Tree × Tree)) :
    encodeBindingsT (liftBindings d bl) = (encodeBindingsT bl).lift 0 d :=
  encodeBindingsT_liftAt 0 d bl

theorem lookupList_liftAt_eq (c d : Nat) (bl : List (Tree × Tree)) (v : Tree) :
    lookupList (liftBindingsAt c d bl) (v.lift c d) = (lookupList bl v).map (·.lift c d) := by
  induction bl with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨w, a⟩
      change lookupList ((w.lift c d, a.lift c d) :: liftBindingsAt c d rest) (v.lift c d) = _
      simp only [lookupList]
      by_cases h : w = v
      · subst h; simp
      · have hne : w.lift c d ≠ v.lift c d := fun heq => h (lift_injective c d heq)
        simp only [h, hne, ite_false]
        exact ih

theorem lookupList_lift_eq (d : Nat) (bl : List (Tree × Tree)) (v : Tree) :
    lookupList (liftBindings d bl) (v.lift 0 d) = (lookupList bl v).map (·.lift 0 d) :=
  lookupList_liftAt_eq 0 d bl v

theorem lookupList_lift_some {d : Nat} {bl : List (Tree × Tree)} {w' a' : Tree}
    (h : lookupList (liftBindings d bl) w' = some a') :
    ∃ w a, w' = w.lift 0 d ∧ a' = a.lift 0 d ∧ lookupList bl w = some a := by
  induction bl with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨w, a⟩
      change lookupList ((w.lift 0 d, a.lift 0 d) :: liftBindings d rest) w' = some a' at h
      simp only [lookupList] at h
      split at h
      · rename_i heq
        cases h
        exact ⟨w, a, heq.symm, rfl, by simp [lookupList]⟩
      · rename_i hne
        obtain ⟨w0, a0, rfl, rfl, hrest⟩ := ih h
        have hne0 : w ≠ w0 := fun eq => hne (congrArg (·.lift 0 d) eq)
        exact ⟨w0, a0, rfl, rfl, by simp [lookupList, hne0, hrest]⟩

theorem wfBindings_lift {bv : Nat → Bool} (d : Nat) {bl : List (Tree × Tree)}
    (hwf : WFBindings bv bl) : WFBindings (liftBV d bv) (liftBindings d bl) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact wfAtom_lift d (hwf q hq)

mutual
/-- Collect all nominal `Var` trees appearing in `var v` positions inside an `Atom` tree. -/
def atomVars : Tree → List Tree
  | .node (.operation 1 []) (.cons 0 v .nil) => [v]
  | .node (.operation 3 []) (.cons 0 xs .nil) => atomsVars xs
  | .node (.operation 4 []) (.cons 0 hd (.cons 0 tl .nil)) => atomVars hd ++ atomVars tl
  | .node (.operation 5 []) (.cons 0 u .nil) => atomVars u
  | _ => []
termination_by a => sizeOf a

/-- Collect all nominal `Var` trees appearing inside an `Atoms` list tree. -/
def atomsVars : Tree → List Tree
  | .node (.operation 7 []) (.cons 0 x (.cons 0 xs' .nil)) => atomVars x ++ atomsVars xs'
  | _ => []
termination_by xs => sizeOf xs
end

@[simp] theorem atomVars_sym (n : Tree) : atomVars (symT n) = [] := by simp [atomVars]
@[simp] theorem atomVars_var (v : Tree) : atomVars (varT v) = [v] := by rw [atomVars]
@[simp] theorem atomVars_val (k : Tree) : atomVars (valT k) = [] := by simp [atomVars]
@[simp] theorem atomVars_idx (k : Nat) : atomVars (.idx k) = [] := by simp [atomVars]
@[simp] theorem atomVars_expr (xs : Tree) : atomVars (exprT xs) = atomsVars xs := by rw [atomVars]
@[simp] theorem atomVars_consCell (h t : Tree) : atomVars (consCellT h t) = atomVars h ++ atomVars t := by
  conv_lhs => rw [atomVars]
@[simp] theorem atomVars_aLit (a : Tree) : atomVars (aLitT a) = atomVars a := by
  conv_lhs => rw [atomVars]
@[simp] theorem atomsVars_nil : atomsVars aNilT = [] := by simp [atomsVars]
@[simp] theorem atomsVars_cons (x xs : Tree) : atomsVars (aConsT x xs) = atomVars x ++ atomsVars xs := by
  conv_lhs => rw [atomsVars]

theorem atomVars_of_viewRawAtom_other {a : Tree} (h : viewRawAtom a = .other) : atomVars a = [] := by
  unfold atomVars; split <;> first | rfl | (simp [viewRawAtom] at h)

theorem atomsVars_of_viewAtoms_other {xs : Tree} (h : viewAtoms xs = .other) : atomsVars xs = [] := by
  unfold atomsVars; split <;> first | rfl | (simp [viewAtoms] at h)

/-- All `Var` trees appearing as keys or inside RHS atoms of a `Bindings` list. -/
def bindingsVars : List (Tree × Tree) → List Tree
  | [] => []
  | (v, a) :: rest => v :: atomVars a ++ bindingsVars rest

mutual
theorem atomVars_liftAt (c d : Nat) (a : Tree) :
    atomVars (a.lift c d) = (atomVars a).map (·.lift c d) := by
  cases h : viewRawAtom a with
  | sym n => rw [viewRawAtom_eq_sym h]; simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
  | var v => rw [viewRawAtom_eq_var h]; simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
  | val k => rw [viewRawAtom_eq_val h]; simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr h
      rw [viewRawAtom_eq_expr h]
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero, atomVars_expr]
      exact atomsVars_liftAt c d xs
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell h).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell h).2
      rw [viewRawAtom_eq_consCell h]
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero,
        atomVars_consCell, List.map_append, atomVars_liftAt c d hd, atomVars_liftAt c d tl]
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit h
      rw [viewRawAtom_eq_aLit h]
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero, atomVars_aLit]
      exact atomVars_liftAt c d u
  | other =>
      have h' : viewRawAtom (a.lift c d) = .other := by rw [viewRawAtom_lift, h]
      rw [atomVars_of_viewRawAtom_other h, atomVars_of_viewRawAtom_other h']; rfl
termination_by sizeOf a

theorem atomsVars_liftAt (c d : Nat) (xs : Tree) :
    atomsVars (xs.lift c d) = (atomsVars xs).map (·.lift c d) := by
  cases h : viewAtoms xs with
  | nil => rw [viewAtoms_eq_nil h]; simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons h).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons h).2
      rw [viewAtoms_eq_cons h]
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero,
        atomsVars_cons, List.map_append, atomVars_liftAt c d x, atomsVars_liftAt c d xs']
  | other =>
      have h' : viewAtoms (xs.lift c d) = .other := by rw [viewAtoms_lift, h]
      rw [atomsVars_of_viewAtoms_other h, atomsVars_of_viewAtoms_other h']; rfl
termination_by sizeOf xs
end

theorem atomVars_lift (d : Nat) (a : Tree) : atomVars (a.lift 0 d) = (atomVars a).map (·.lift 0 d) :=
  atomVars_liftAt 0 d a

mutual
/-- Whether any `binderVar` index (`bv k = true`) occurs inside an `Atom` tree. -/
def hasBinderVar (bv : Nat → Bool) : Tree → Bool
  | .node (.operation 3 []) (.cons 0 xs .nil) => hasBinderVarAtoms bv xs
  | .node (.operation 4 []) (.cons 0 hd (.cons 0 tl .nil)) => hasBinderVar bv hd || hasBinderVar bv tl
  | .node (.operation 5 []) (.cons 0 u .nil) => hasBinderVar bv u
  | .idx k => bv k
  | _ => false
termination_by a => sizeOf a

/-- Whether any `binderVar` index (`bv k = true`) occurs inside an `Atoms` tree. -/
def hasBinderVarAtoms (bv : Nat → Bool) : Tree → Bool
  | .node (.operation 7 []) (.cons 0 x (.cons 0 xs' .nil)) => hasBinderVar bv x || hasBinderVarAtoms bv xs'
  | _ => false
termination_by xs => sizeOf xs
end

@[simp] theorem hasBinderVar_sym (bv : Nat → Bool) (n : Tree) : hasBinderVar bv (symT n) = false := by
  simp [hasBinderVar]
@[simp] theorem hasBinderVar_var (bv : Nat → Bool) (v : Tree) : hasBinderVar bv (varT v) = false := by
  simp [hasBinderVar]
@[simp] theorem hasBinderVar_val (bv : Nat → Bool) (k : Tree) : hasBinderVar bv (valT k) = false := by
  simp [hasBinderVar]
@[simp] theorem hasBinderVar_idx (bv : Nat → Bool) (k : Nat) : hasBinderVar bv (.idx k) = bv k := by
  rw [hasBinderVar]
@[simp] theorem hasBinderVar_expr (bv : Nat → Bool) (xs : Tree) :
    hasBinderVar bv (exprT xs) = hasBinderVarAtoms bv xs := by rw [hasBinderVar]
@[simp] theorem hasBinderVar_consCell (bv : Nat → Bool) (h t : Tree) :
    hasBinderVar bv (consCellT h t) = (hasBinderVar bv h || hasBinderVar bv t) := by
  conv_lhs => rw [hasBinderVar]
@[simp] theorem hasBinderVar_aLit (bv : Nat → Bool) (a : Tree) :
    hasBinderVar bv (aLitT a) = hasBinderVar bv a := by
  conv_lhs => rw [hasBinderVar]
@[simp] theorem hasBinderVarAtoms_nil (bv : Nat → Bool) : hasBinderVarAtoms bv aNilT = false := by
  simp [hasBinderVarAtoms]
@[simp] theorem hasBinderVarAtoms_cons (bv : Nat → Bool) (x xs : Tree) :
    hasBinderVarAtoms bv (aConsT x xs) = (hasBinderVar bv x || hasBinderVarAtoms bv xs) := by
  conv_lhs => rw [hasBinderVarAtoms]

theorem hasBinderVar_of_viewRawAtom_other {bv : Nat → Bool} {a : Tree} (h : viewRawAtom a = .other) :
    hasBinderVar bv a = match a with | .idx k => bv k | _ => false := by
  cases a with
  | idx k => simp
  | node hd fs =>
      unfold hasBinderVar
      split <;>
        first
        | rfl
        | (rename_i heq; cases heq; done)
        | (rename_i heq; rw [heq] at h; cases h)

theorem hasBinderVarAtoms_of_viewAtoms_other {bv : Nat → Bool} {xs : Tree} (h : viewAtoms xs = .other) :
    hasBinderVarAtoms bv xs = false := by
  unfold hasBinderVarAtoms; split <;> first | rfl | (simp [viewAtoms] at h)

/-- Variable dependency relation of a `Bindings` list: `depRel bl w v` holds when `v` is bound
to an atom `a` in `bl` containing `var w`. -/
abbrev depRel (bl : List (Tree × Tree)) (w v : Tree) : Prop :=
  ∃ a, lookupList bl v = some a ∧ w ∈ atomVars a

/-- A `Bindings` list is acyclic iff its variable-dependency graph is well-founded. -/
abbrev Acyclic (bl : List (Tree × Tree)) : Prop :=
  WellFounded (depRel bl)

theorem acyclic_nil : Acyclic [] :=
  ⟨fun v => ⟨v, fun _ ⟨_, h, _⟩ => nomatch h⟩⟩

theorem acyclic_lift (d : Nat) {bl : List (Tree × Tree)} (hb : Acyclic bl) :
    Acyclic (liftBindings d bl) := by
  refine ⟨fun w' => ?_⟩
  by_cases hex : ∃ w : Tree, w' = w.lift 0 d
  · obtain ⟨w, rfl⟩ := hex
    induction w using hb.induction with
    | h w ih =>
        refine ⟨_, fun u' ⟨a', hlu, hu'⟩ => ?_⟩
        obtain ⟨w0, a0, hw0, rfl, hlu0⟩ := lookupList_lift_some hlu
        obtain rfl := lift_injective 0 d hw0
        rw [atomVars_lift] at hu'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
        exact ih u ⟨a0, hlu0, hu⟩
  · refine ⟨_, fun u' ⟨a', hlu, _⟩ => ?_⟩
    obtain ⟨w, _, hw, _, _⟩ := lookupList_lift_some hlu
    exact absurd ⟨w, hw⟩ hex

theorem acyclic_of_liftAt {c d : Nat} {bl : List (Tree × Tree)} (hb : Acyclic (liftBindingsAt c d bl)) :
    Acyclic bl := by
  refine ⟨fun v => ?_⟩
  have hacc : ∀ v', Acc (depRel (liftBindingsAt c d bl)) v' → ∀ v, v' = v.lift c d → Acc (depRel bl) v := by
    intro v' acc
    induction acc with
    | intro v' _ ih =>
        intro v rfl
        refine ⟨v, fun w ⟨a, hlu, hw⟩ => ?_⟩
        have hlu' : lookupList (liftBindingsAt c d bl) (v.lift c d) = some (a.lift c d) := by
          rw [lookupList_liftAt_eq, hlu]; rfl
        have hw' : w.lift c d ∈ atomVars (a.lift c d) := by
          rw [atomVars_liftAt]; exact List.mem_map_of_mem hw
        exact ih (w.lift c d) ⟨a.lift c d, hlu', hw'⟩ w rfl
  exact hacc (v.lift c d) (hb.apply (v.lift c d)) v rfl

/-- Strip outer `aLit` wrappers (matching `WalkLit`). -/
def stripALits : Tree → Tree
  | .node (.operation 5 []) (.cons 0 u .nil) => stripALits u
  | a => a
termination_by a => sizeOf a

@[simp] theorem stripALits_aLit (a : Tree) : stripALits (aLitT a) = stripALits a := by
  conv_lhs => rw [stripALits]
@[simp] theorem stripALits_sym (n : Tree) : stripALits (symT n) = symT n := by simp [stripALits]
@[simp] theorem stripALits_var (v : Tree) : stripALits (varT v) = varT v := by simp [stripALits]
@[simp] theorem stripALits_val (k : Tree) : stripALits (valT k) = valT k := by simp [stripALits]
@[simp] theorem stripALits_expr (xs : Tree) : stripALits (exprT xs) = exprT xs := by simp [stripALits]
@[simp] theorem stripALits_consCell (h t : Tree) : stripALits (consCellT h t) = consCellT h t := by
  simp [stripALits]
@[simp] theorem stripALits_idx (k : Nat) : stripALits (.idx k) = .idx k := by simp [stripALits]

theorem stripALits_of_viewRawAtom_other {a : Tree} (h : viewRawAtom a = .other) : stripALits a = a := by
  unfold stripALits; split <;> first | rfl | (simp [viewRawAtom] at h)

theorem atomVars_stripALits (a : Tree) : atomVars (stripALits a) = atomVars a := by
  cases h : viewRawAtom a with
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit h
      rw [viewRawAtom_eq_aLit h, stripALits_aLit, atomVars_aLit, atomVars_stripALits u]
  | sym n => rw [viewRawAtom_eq_sym h, stripALits_sym]
  | var v => rw [viewRawAtom_eq_var h, stripALits_var]
  | val k => rw [viewRawAtom_eq_val h, stripALits_val]
  | expr xs => rw [viewRawAtom_eq_expr h, stripALits_expr]
  | consCell hd tl => rw [viewRawAtom_eq_consCell h, stripALits_consCell]
  | other => rw [stripALits_of_viewRawAtom_other h]
termination_by sizeOf a

theorem mem_atomVars_of_stripALits_var {a w : Tree} (h : stripALits a = varT w) : w ∈ atomVars a := by
  rw [← atomVars_stripALits a, h, atomVars_var]; exact List.mem_cons_self

theorem stripALits_not_aLit (a a' : Tree) : stripALits a ≠ aLitT a' := by
  cases h : viewRawAtom a with
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit h
      rw [viewRawAtom_eq_aLit h, stripALits_aLit]
      exact stripALits_not_aLit u a'
  | sym n => rw [viewRawAtom_eq_sym h, stripALits_sym]; intro hc; cases hc
  | var v => rw [viewRawAtom_eq_var h, stripALits_var]; intro hc; cases hc
  | val k => rw [viewRawAtom_eq_val h, stripALits_val]; intro hc; cases hc
  | expr xs => rw [viewRawAtom_eq_expr h, stripALits_expr]; intro hc; cases hc
  | consCell hd tl => rw [viewRawAtom_eq_consCell h, stripALits_consCell]; intro hc; cases hc
  | other => rw [stripALits_of_viewRawAtom_other h]; intro hc; rw [hc] at h; cases h
termination_by sizeOf a

theorem stripALits_wfAtom {bv : Nat → Bool} : ∀ {a : Tree}, WFAtom bv a → WFAtom bv (stripALits a)
  | _, .aLit ha => by rw [stripALits_aLit]; exact stripALits_wfAtom ha
  | _, .sym _ => by rw [stripALits_sym]; exact .sym _
  | _, .var _ => by rw [stripALits_var]; exact .var _
  | _, .val _ => by rw [stripALits_val]; exact .val _
  | _, .expr hxs => by rw [stripALits_expr]; exact .expr hxs
  | _, .consCell hh ht => by rw [stripALits_consCell]; exact .consCell hh ht
  | _, .binder hk => by rw [stripALits_idx]; exact .binder hk

/-- Body of `walkVarFn` (for clean 1-step unfolding). -/
def walkVarFnBody (bl : List (Tree × Tree)) (v : Tree) (rec : ∀ w, depRel bl w v → Tree) : Tree :=
  match h : lookupList bl v with
  | none => varT v
  | some a =>
      match hs : viewRawAtom (stripALits a) with
      | .var w => rec w ⟨a, h, mem_atomVars_of_stripALits_var (viewRawAtom_eq_var hs)⟩
      | _ => stripALits a

/-- Walk a variable through an acyclic `Bindings` list via `WellFounded.fix`. -/
def walkVarFn (bl : List (Tree × Tree)) (hb : Acyclic bl) : Tree → Tree :=
  hb.fix (walkVarFnBody bl)

theorem walkVarFn_eq (bl : List (Tree × Tree)) (hb : Acyclic bl) (v : Tree) :
    walkVarFn bl hb v = walkVarFnBody bl v (fun w _ => walkVarFn bl hb w) :=
  WellFounded.fix_eq hb (walkVarFnBody bl) v

theorem walkVarFn_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (v : Tree) :
    walkVarFn bl hb1 v = walkVarFn bl hb2 v := rfl

/-- Exact head-walk dereference function on acyclic `Bindings` (matching `walk`). -/
def walkVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) : Tree :=
  match viewRawAtom (stripALits a) with
  | .var v => walkVarFn bl hb v
  | _ => stripALits a

theorem walkVal_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (a : Tree) :
    walkVal bl hb1 a = walkVal bl hb2 a := by
  unfold walkVal; split
  · exact walkVarFn_irrel hb1 hb2 _
  · rfl

@[simp] theorem walkVal_sym (bl : List (Tree × Tree)) (hb : Acyclic bl) (n : Tree) :
    walkVal bl hb (symT n) = symT n := by simp [walkVal, viewRawAtom]
@[simp] theorem walkVal_val (bl : List (Tree × Tree)) (hb : Acyclic bl) (k : Tree) :
    walkVal bl hb (valT k) = valT k := by simp [walkVal, viewRawAtom]
@[simp] theorem walkVal_expr (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs : Tree) :
    walkVal bl hb (exprT xs) = exprT xs := by simp [walkVal, viewRawAtom]
@[simp] theorem walkVal_consCell (bl : List (Tree × Tree)) (hb : Acyclic bl) (h t : Tree) :
    walkVal bl hb (consCellT h t) = consCellT h t := by simp [walkVal, viewRawAtom]
@[simp] theorem walkVal_idx (bl : List (Tree × Tree)) (hb : Acyclic bl) (k : Nat) :
    walkVal bl hb (.idx k) = .idx k := by simp [walkVal, viewRawAtom]
@[simp] theorem walkVal_aLit (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    walkVal bl hb (aLitT a) = walkVal bl hb a := by simp [walkVal]

theorem walkVal_var_none {bl : List (Tree × Tree)} (hb : Acyclic bl) {v : Tree}
    (h : lookupList bl v = none) : walkVal bl hb (varT v) = varT v := by
  simp only [walkVal, stripALits_var, viewRawAtom]
  rw [walkVarFn_eq]; unfold walkVarFnBody
  split
  · rfl
  · rename_i a h'; rw [h] at h'; cases h'

theorem walkVal_var_some {bl : List (Tree × Tree)} (hb : Acyclic bl) {v a : Tree}
    (h : lookupList bl v = some a) : walkVal bl hb (varT v) = walkVal bl hb a := by
  conv_lhs => simp only [walkVal, stripALits_var, viewRawAtom]
  rw [walkVarFn_eq]; unfold walkVarFnBody
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i a' h'; rw [h] at h'; cases h'
    unfold walkVal
    split
    · rename_i w hs; simp only [hs]
    · rename_i hnv
      split
      · rename_i w hs; exact absurd hs (hnv w)
      · rfl

theorem walkVarFn_not_aLit (bl : List (Tree × Tree)) (hb : Acyclic bl) (v a' : Tree) :
    walkVarFn bl hb v ≠ aLitT a' := by
  induction v using hb.induction with
  | h v ih =>
      rw [walkVarFn_eq]; unfold walkVarFnBody
      split
      · intro h; cases h
      · rename_i a hlu
        split
        · rename_i w hs
          exact ih w ⟨a, hlu, mem_atomVars_of_stripALits_var (viewRawAtom_eq_var hs)⟩
        · exact stripALits_not_aLit a a'

theorem walkVal_not_aLit (bl : List (Tree × Tree)) (hb : Acyclic bl) (a a' : Tree) :
    walkVal bl hb a ≠ aLitT a' := by
  unfold walkVal; split
  · exact walkVarFn_not_aLit bl hb _ a'
  · exact stripALits_not_aLit a a'

theorem walkVarFn_var_unbound (bl : List (Tree × Tree)) (hb : Acyclic bl) {v w : Tree}
    (heq : walkVarFn bl hb v = varT w) : lookupList bl w = none := by
  induction v using hb.induction with
  | h v ih =>
      rw [walkVarFn_eq] at heq; unfold walkVarFnBody at heq
      split at heq
      · rename_i hlu
        simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at heq
        subst heq; exact hlu
      · rename_i a hlu
        split at heq
        · rename_i u hs
          exact ih u ⟨a, hlu, mem_atomVars_of_stripALits_var (viewRawAtom_eq_var hs)⟩ heq
        · rename_i hnv; exact absurd (by rw [heq]; rfl) (hnv w)

theorem walkVal_var_unbound {bl : List (Tree × Tree)} (hb : Acyclic bl) {a w : Tree}
    (heq : walkVal bl hb a = varT w) : lookupList bl w = none := by
  unfold walkVal at heq
  split at heq
  · exact walkVarFn_var_unbound bl hb heq
  · rename_i hnv; exact absurd (by rw [heq]; rfl) (hnv w)

theorem walkVal_idempotent (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    walkVal bl hb (walkVal bl hb a) = walkVal bl hb a := by
  generalize hw : walkVal bl hb a = wa
  have hna : ∀ u, wa ≠ aLitT u := fun u => hw ▸ walkVal_not_aLit bl hb a u
  have hstrip : stripALits wa = wa := by
    cases h : viewRawAtom wa with
    | aLit u => exact absurd (viewRawAtom_eq_aLit h) (hna u)
    | sym n => rw [viewRawAtom_eq_sym h, stripALits_sym]
    | var v => rw [viewRawAtom_eq_var h, stripALits_var]
    | val k => rw [viewRawAtom_eq_val h, stripALits_val]
    | expr xs => rw [viewRawAtom_eq_expr h, stripALits_expr]
    | consCell hd tl => rw [viewRawAtom_eq_consCell h, stripALits_consCell]
    | other => rw [stripALits_of_viewRawAtom_other h]
  unfold walkVal; rw [hstrip]
  cases h : viewRawAtom wa with
  | var v =>
      have hv := viewRawAtom_eq_var h
      rw [hv] at hw
      have hnone := walkVal_var_unbound hb hw
      dsimp only
      rw [walkVarFn_eq]; unfold walkVarFnBody
      split
      · exact hv.symm
      · rename_i a' h'; rw [hnone] at h'; cases h'
  | _ => rfl

theorem lookupList_wfAtom {bv : Nat → Bool} {bl : List (Tree × Tree)}
    (hwf : WFBindings bv bl) {v a : Tree} (hlu : lookupList bl v = some a) : WFAtom bv a := by
  induction bl with
  | nil => cases hlu
  | cons p rest ih =>
      rcases p with ⟨w, t⟩
      simp only [lookupList] at hlu
      split at hlu
      · cases hlu; exact hwf _ List.mem_cons_self
      · exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) hlu

theorem walkVal_wfAtom {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwf : WFBindings bv bl) {a : Tree} (ha : WFAtom bv a) : WFAtom bv (walkVal bl hb a) := by
  have hvar : ∀ v, WFAtom bv (walkVarFn bl hb v) := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        rw [walkVarFn_eq]; unfold walkVarFnBody
        split
        · exact .var v
        · rename_i a0 hlu
          split
          · rename_i w hs
            exact ih w ⟨a0, hlu, mem_atomVars_of_stripALits_var (viewRawAtom_eq_var hs)⟩
          · exact stripALits_wfAtom (lookupList_wfAtom hwf hlu)
  unfold walkVal; split
  · exact hvar _
  · exact stripALits_wfAtom ha

/-- Normalized `consCell` construction matching `mkCons`. -/
def mkConsT (h t : Tree) : Tree :=
  match viewRawAtom t with
  | .expr ts => exprT (aConsT h ts)
  | _ => consCellT h t

@[simp] theorem mkConsT_expr (h ts : Tree) : mkConsT h (exprT ts) = exprT (aConsT h ts) := rfl

theorem mkConsT_of_ne_expr {h t : Tree} (hne : ∀ ts, t ≠ exprT ts) : mkConsT h t = consCellT h t := by
  unfold mkConsT
  cases hv : viewRawAtom t with
  | expr ts => exact absurd (viewRawAtom_eq_expr hv) (hne ts)
  | _ => rfl

theorem atomVars_mkConsT (h t : Tree) : atomVars (mkConsT h t) = atomVars h ++ atomVars t := by
  unfold mkConsT
  cases hv : viewRawAtom t with
  | expr ts => rw [viewRawAtom_eq_expr hv]; simp
  | _ => simp

theorem hasBinderVar_mkConsT (bv : Nat → Bool) (h t : Tree) :
    hasBinderVar bv (mkConsT h t) = (hasBinderVar bv h || hasBinderVar bv t) := by
  unfold mkConsT
  cases hv : viewRawAtom t with
  | expr ts => rw [viewRawAtom_eq_expr hv]; simp
  | _ => simp

theorem mkConsT_lift (d : Nat) (h t : Tree) :
    mkConsT (h.lift 0 d) (t.lift 0 d) = (mkConsT h t).lift 0 d := by
  unfold mkConsT
  rw [viewRawAtom_lift]
  cases viewRawAtom t <;> rfl

theorem mkConsT_wfAtom {bv : Nat → Bool} {h t : Tree} (hh : WFAtom bv h) (ht : WFAtom bv t) :
    WFAtom bv (mkConsT h t) := by
  cases ht with
  | expr hxs => exact .expr (.cons hh hxs)
  | sym n => exact .consCell hh (.sym n)
  | var v => exact .consCell hh (.var v)
  | val k => exact .consCell hh (.val k)
  | consCell h1 h2 => exact .consCell hh (.consCell h1 h2)
  | aLit ha => exact .consCell hh (.aLit ha)
  | binder hk => exact .consCell hh (.binder hk)

theorem mkConsT_inj {h1 t1 h2 t2 : Tree} (h : mkConsT h1 t1 = mkConsT h2 t2) :
    h1 = h2 ∧ t1 = t2 := by
  unfold mkConsT at h
  cases hv1 : viewRawAtom t1 <;> cases hv2 : viewRawAtom t2 <;> simp only [hv1, hv2] at h <;> cases h
  all_goals
    first
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, by rw [viewRawAtom_eq_expr hv1, viewRawAtom_eq_expr hv2]⟩

theorem mkConsT_eq_expr_cons_iff {h t y ys : Tree} :
    mkConsT h t = exprT (aConsT y ys) ↔ h = y ∧ t = exprT ys :=
  ⟨fun heq => mkConsT_inj (h2 := y) (t2 := exprT ys) heq, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩

theorem mkConsT_ne_sym (h t n : Tree) : mkConsT h t ≠ symT n := by
  unfold mkConsT; cases viewRawAtom t <;> (intro hc; cases hc)
theorem mkConsT_ne_val (h t k : Tree) : mkConsT h t ≠ valT k := by
  unfold mkConsT; cases viewRawAtom t <;> (intro hc; cases hc)
theorem mkConsT_ne_idx (h t : Tree) (k : Nat) : mkConsT h t ≠ .idx k := by
  unfold mkConsT; cases viewRawAtom t <;> (intro hc; cases hc)
theorem mkConsT_ne_expr_nil (h t : Tree) : mkConsT h t ≠ exprT aNilT := by
  unfold mkConsT; cases viewRawAtom t <;> (intro hc; cases hc)
theorem mkConsT_ne_aLit (h t u : Tree) : mkConsT h t ≠ aLitT u := by
  unfold mkConsT; cases viewRawAtom t <;> (intro hc; cases hc)
theorem mkConsT_ne_var (h t v : Tree) : mkConsT h t ≠ varT v := by
  unfold mkConsT; cases viewRawAtom t <;> (intro hc; cases hc)

mutual
/-- Structural dereferencing of an `Atom` given a variable resolver `ρ`. -/
def derefAtomWith (ρ : Tree → Tree) : Tree → Tree
  | .node (.operation 1 []) (.cons 0 v .nil) => ρ v
  | .node (.operation 3 []) (.cons 0 xs .nil) => exprT (derefAtomsWith ρ xs)
  | .node (.operation 4 []) (.cons 0 hd (.cons 0 tl .nil)) =>
      mkConsT (derefAtomWith ρ hd) (derefAtomWith ρ tl)
  | .node (.operation 5 []) (.cons 0 u .nil) => derefAtomWith ρ u
  | a => a
termination_by a => sizeOf a

/-- Structural dereferencing of an `Atoms` list given a variable resolver `ρ`. -/
def derefAtomsWith (ρ : Tree → Tree) : Tree → Tree
  | .node (.operation 7 []) (.cons 0 x (.cons 0 xs' .nil)) =>
      aConsT (derefAtomWith ρ x) (derefAtomsWith ρ xs')
  | xs => xs
termination_by xs => sizeOf xs
end

@[simp] theorem derefAtomWith_sym (ρ : Tree → Tree) (n : Tree) : derefAtomWith ρ (symT n) = symT n := by
  simp [derefAtomWith]
@[simp] theorem derefAtomWith_var (ρ : Tree → Tree) (v : Tree) : derefAtomWith ρ (varT v) = ρ v := by
  rw [derefAtomWith]
@[simp] theorem derefAtomWith_val (ρ : Tree → Tree) (k : Tree) : derefAtomWith ρ (valT k) = valT k := by
  simp [derefAtomWith]
@[simp] theorem derefAtomWith_idx (ρ : Tree → Tree) (k : Nat) : derefAtomWith ρ (.idx k) = .idx k := by
  simp [derefAtomWith]
@[simp] theorem derefAtomWith_expr (ρ : Tree → Tree) (xs : Tree) :
    derefAtomWith ρ (exprT xs) = exprT (derefAtomsWith ρ xs) := by rw [derefAtomWith]
@[simp] theorem derefAtomWith_consCell (ρ : Tree → Tree) (h t : Tree) :
    derefAtomWith ρ (consCellT h t) = mkConsT (derefAtomWith ρ h) (derefAtomWith ρ t) := by
  conv_lhs => rw [derefAtomWith]
@[simp] theorem derefAtomWith_aLit (ρ : Tree → Tree) (a : Tree) :
    derefAtomWith ρ (aLitT a) = derefAtomWith ρ a := by
  conv_lhs => rw [derefAtomWith]
@[simp] theorem derefAtomsWith_nil (ρ : Tree → Tree) : derefAtomsWith ρ aNilT = aNilT := by
  simp [derefAtomsWith]
@[simp] theorem derefAtomsWith_cons (ρ : Tree → Tree) (x xs : Tree) :
    derefAtomsWith ρ (aConsT x xs) = aConsT (derefAtomWith ρ x) (derefAtomsWith ρ xs) := by
  conv_lhs => rw [derefAtomsWith]

theorem derefAtomWith_of_viewRawAtom_other {ρ : Tree → Tree} {a : Tree} (h : viewRawAtom a = .other) :
    derefAtomWith ρ a = a := by
  unfold derefAtomWith; split <;> first | rfl | (simp [viewRawAtom] at h)

theorem derefAtomsWith_of_viewAtoms_other {ρ : Tree → Tree} {xs : Tree} (h : viewAtoms xs = .other) :
    derefAtomsWith ρ xs = xs := by
  unfold derefAtomsWith; split <;> first | rfl | (simp [viewAtoms] at h)

theorem derefAtomWith_mkConsT (ρ : Tree → Tree) (h t : Tree) :
    derefAtomWith ρ (mkConsT h t) = mkConsT (derefAtomWith ρ h) (derefAtomWith ρ t) := by
  conv_lhs => unfold mkConsT
  cases hv : viewRawAtom t with
  | expr ts => rw [viewRawAtom_eq_expr hv]; simp
  | _ => exact derefAtomWith_consCell ρ h t

mutual
theorem derefAtomWith_congr {ρ1 ρ2 : Tree → Tree} (a : Tree)
    (h : ∀ v ∈ atomVars a, ρ1 v = ρ2 v) : derefAtomWith ρ1 a = derefAtomWith ρ2 a := by
  cases hv : viewRawAtom a with
  | var v =>
      rw [viewRawAtom_eq_var hv] at h ⊢
      simp only [derefAtomWith_var]
      exact h v (by simp)
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv] at h ⊢
      simp only [atomVars_expr] at h
      simp only [derefAtomWith_expr]
      exact congrArg exprT (derefAtomsWith_congr xs h)
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv] at h ⊢
      simp only [atomVars_consCell] at h
      simp only [derefAtomWith_consCell]
      exact congrArg₂ mkConsT
        (derefAtomWith_congr hd fun v vm => h v (List.mem_append_left _ vm))
        (derefAtomWith_congr tl fun v vm => h v (List.mem_append_right _ vm))
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv] at h ⊢
      simp only [atomVars_aLit] at h
      simp only [derefAtomWith_aLit]
      exact derefAtomWith_congr u h
  | sym n => rw [viewRawAtom_eq_sym hv]; simp
  | val k => rw [viewRawAtom_eq_val hv]; simp
  | other => rw [derefAtomWith_of_viewRawAtom_other hv, derefAtomWith_of_viewRawAtom_other hv]
termination_by sizeOf a

theorem derefAtomsWith_congr {ρ1 ρ2 : Tree → Tree} (xs : Tree)
    (h : ∀ v ∈ atomsVars xs, ρ1 v = ρ2 v) : derefAtomsWith ρ1 xs = derefAtomsWith ρ2 xs := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv] at h ⊢
      simp only [atomsVars_cons] at h
      simp only [derefAtomsWith_cons]
      exact congrArg₂ aConsT
        (derefAtomWith_congr x fun v vm => h v (List.mem_append_left _ vm))
        (derefAtomsWith_congr xs' fun v vm => h v (List.mem_append_right _ vm))
  | nil => rw [viewAtoms_eq_nil hv]; simp
  | other => rw [derefAtomsWith_of_viewAtoms_other hv, derefAtomsWith_of_viewAtoms_other hv]
termination_by sizeOf xs
end

mutual
/-- Monad associativity law for `derefAtomWith`. -/
theorem derefAtomWith_comp (ρ1 ρ2 : Tree → Tree) (a : Tree) :
    derefAtomWith ρ2 (derefAtomWith ρ1 a) = derefAtomWith (fun v => derefAtomWith ρ2 (ρ1 v)) a := by
  cases hv : viewRawAtom a with
  | var v => rw [viewRawAtom_eq_var hv]; simp
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv]
      simp only [derefAtomWith_expr, derefAtomsWith_comp ρ1 ρ2 xs]
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv]
      simp only [derefAtomWith_consCell, derefAtomWith_mkConsT,
        derefAtomWith_comp ρ1 ρ2 hd, derefAtomWith_comp ρ1 ρ2 tl]
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv]
      simp only [derefAtomWith_aLit, derefAtomWith_comp ρ1 ρ2 u]
  | sym n => rw [viewRawAtom_eq_sym hv]; simp
  | val k => rw [viewRawAtom_eq_val hv]; simp
  | other => rw [derefAtomWith_of_viewRawAtom_other hv, derefAtomWith_of_viewRawAtom_other hv, derefAtomWith_of_viewRawAtom_other hv]
termination_by sizeOf a

theorem derefAtomsWith_comp (ρ1 ρ2 : Tree → Tree) (xs : Tree) :
    derefAtomsWith ρ2 (derefAtomsWith ρ1 xs) = derefAtomsWith (fun v => derefAtomWith ρ2 (ρ1 v)) xs := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv]
      simp only [derefAtomsWith_cons, derefAtomWith_comp ρ1 ρ2 x, derefAtomsWith_comp ρ1 ρ2 xs']
  | nil => rw [viewAtoms_eq_nil hv]; simp
  | other => rw [derefAtomsWith_of_viewAtoms_other hv, derefAtomsWith_of_viewAtoms_other hv, derefAtomsWith_of_viewAtoms_other hv]
termination_by sizeOf xs
end

mutual
theorem atomVars_derefAtomWith (ρ : Tree → Tree) (a : Tree) {w : Tree}
    (hw : w ∈ atomVars (derefAtomWith ρ a)) : ∃ v ∈ atomVars a, w ∈ atomVars (ρ v) := by
  cases hv : viewRawAtom a with
  | var v =>
      rw [viewRawAtom_eq_var hv] at hw ⊢
      simp only [derefAtomWith_var] at hw
      exact ⟨v, by simp, hw⟩
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv] at hw ⊢
      simp only [derefAtomWith_expr, atomVars_expr] at hw ⊢
      exact atomsVars_derefAtomsWith ρ xs hw
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv] at hw ⊢
      simp only [derefAtomWith_consCell, atomVars_mkConsT, List.mem_append] at hw
      simp only [atomVars_consCell]
      rcases hw with hw | hw
      · obtain ⟨v, hvm, hvw⟩ := atomVars_derefAtomWith ρ hd hw
        exact ⟨v, List.mem_append_left _ hvm, hvw⟩
      · obtain ⟨v, hvm, hvw⟩ := atomVars_derefAtomWith ρ tl hw
        exact ⟨v, List.mem_append_right _ hvm, hvw⟩
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv] at hw ⊢
      simp only [derefAtomWith_aLit, atomVars_aLit] at hw ⊢
      exact atomVars_derefAtomWith ρ u hw
  | sym n => rw [viewRawAtom_eq_sym hv] at hw; simp at hw
  | val k => rw [viewRawAtom_eq_val hv] at hw; simp at hw
  | other => rw [derefAtomWith_of_viewRawAtom_other hv, atomVars_of_viewRawAtom_other hv] at hw; cases hw
termination_by sizeOf a

theorem atomsVars_derefAtomsWith (ρ : Tree → Tree) (xs : Tree) {w : Tree}
    (hw : w ∈ atomsVars (derefAtomsWith ρ xs)) : ∃ v ∈ atomsVars xs, w ∈ atomVars (ρ v) := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv] at hw ⊢
      simp only [derefAtomsWith_cons, atomsVars_cons, List.mem_append] at hw
      simp only [atomsVars_cons]
      rcases hw with hw | hw
      · obtain ⟨v, hvm, hvw⟩ := atomVars_derefAtomWith ρ x hw
        exact ⟨v, List.mem_append_left _ hvm, hvw⟩
      · obtain ⟨v, hvm, hvw⟩ := atomsVars_derefAtomsWith ρ xs' hw
        exact ⟨v, List.mem_append_right _ hvm, hvw⟩
  | nil => rw [viewAtoms_eq_nil hv] at hw; simp at hw
  | other => rw [derefAtomsWith_of_viewAtoms_other hv, atomsVars_of_viewAtoms_other hv] at hw; cases hw
termination_by sizeOf xs
end

mutual
theorem mem_atomVars_derefAtomWith_of_mem (ρ : Tree → Tree) (a : Tree) {v w : Tree}
    (hv : v ∈ atomVars a) (hw : w ∈ atomVars (ρ v)) : w ∈ atomVars (derefAtomWith ρ a) := by
  cases h : viewRawAtom a with
  | var u =>
      rw [viewRawAtom_eq_var h] at hv ⊢
      simp only [atomVars_var, List.mem_singleton] at hv
      subst hv; simpa using hw
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr h
      rw [viewRawAtom_eq_expr h] at hv ⊢
      simp only [atomVars_expr, derefAtomWith_expr] at hv ⊢
      exact mem_atomsVars_derefAtomsWith_of_mem ρ xs hv hw
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell h).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell h).2
      rw [viewRawAtom_eq_consCell h] at hv ⊢
      simp only [atomVars_consCell, List.mem_append] at hv
      simp only [derefAtomWith_consCell, atomVars_mkConsT, List.mem_append]
      rcases hv with hv | hv
      · exact Or.inl (mem_atomVars_derefAtomWith_of_mem ρ hd hv hw)
      · exact Or.inr (mem_atomVars_derefAtomWith_of_mem ρ tl hv hw)
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit h
      rw [viewRawAtom_eq_aLit h] at hv ⊢
      simp only [atomVars_aLit, derefAtomWith_aLit] at hv ⊢
      exact mem_atomVars_derefAtomWith_of_mem ρ u hv hw
  | sym n => rw [viewRawAtom_eq_sym h] at hv; simp at hv
  | val k => rw [viewRawAtom_eq_val h] at hv; simp at hv
  | other => rw [atomVars_of_viewRawAtom_other h] at hv; cases hv
termination_by sizeOf a

theorem mem_atomsVars_derefAtomsWith_of_mem (ρ : Tree → Tree) (xs : Tree) {v w : Tree}
    (hv : v ∈ atomsVars xs) (hw : w ∈ atomVars (ρ v)) : w ∈ atomsVars (derefAtomsWith ρ xs) := by
  cases h : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons h).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons h).2
      rw [viewAtoms_eq_cons h] at hv ⊢
      simp only [atomsVars_cons, List.mem_append] at hv
      simp only [derefAtomsWith_cons, atomsVars_cons, List.mem_append]
      rcases hv with hv | hv
      · exact Or.inl (mem_atomVars_derefAtomWith_of_mem ρ x hv hw)
      · exact Or.inr (mem_atomsVars_derefAtomsWith_of_mem ρ xs' hv hw)
  | nil => rw [viewAtoms_eq_nil h] at hv; simp at hv
  | other => rw [atomsVars_of_viewAtoms_other h] at hv; cases hv
termination_by sizeOf xs
end

mutual
theorem derefAtomWith_lift (d : Nat) {ρ ρ' : Tree → Tree} (a : Tree)
    (hρ : ∀ v ∈ atomVars a, ρ' (v.lift 0 d) = (ρ v).lift 0 d) :
    derefAtomWith ρ' (a.lift 0 d) = (derefAtomWith ρ a).lift 0 d := by
  cases hv : viewRawAtom a with
  | var v =>
      rw [viewRawAtom_eq_var hv] at hρ ⊢
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero, derefAtomWith_var]
      exact hρ v (by simp)
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv] at hρ ⊢
      simp only [atomVars_expr] at hρ
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero, derefAtomWith_expr]
      exact congrArg exprT (derefAtomsWith_lift d xs hρ)
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv] at hρ ⊢
      simp only [atomVars_consCell] at hρ
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero, derefAtomWith_consCell]
      rw [derefAtomWith_lift d hd (fun v vm => hρ v (List.mem_append_left _ vm)),
          derefAtomWith_lift d tl (fun v vm => hρ v (List.mem_append_right _ vm)), mkConsT_lift]
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv] at hρ ⊢
      simp only [atomVars_aLit] at hρ
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero, derefAtomWith_aLit]
      exact derefAtomWith_lift d u hρ
  | sym n => rw [viewRawAtom_eq_sym hv]; simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
  | val k => rw [viewRawAtom_eq_val hv]; simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
  | other =>
      have hv' : viewRawAtom (a.lift 0 d) = .other := by rw [viewRawAtom_lift, hv]
      rw [derefAtomWith_of_viewRawAtom_other hv, derefAtomWith_of_viewRawAtom_other hv']
termination_by sizeOf a

theorem derefAtomsWith_lift (d : Nat) {ρ ρ' : Tree → Tree} (xs : Tree)
    (hρ : ∀ v ∈ atomsVars xs, ρ' (v.lift 0 d) = (ρ v).lift 0 d) :
    derefAtomsWith ρ' (xs.lift 0 d) = (derefAtomsWith ρ xs).lift 0 d := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv] at hρ ⊢
      simp only [atomsVars_cons] at hρ
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero, derefAtomsWith_cons]
      exact congrArg₂ aConsT
        (derefAtomWith_lift d x fun v vm => hρ v (List.mem_append_left _ vm))
        (derefAtomsWith_lift d xs' fun v vm => hρ v (List.mem_append_right _ vm))
  | nil => rw [viewAtoms_eq_nil hv]; simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
  | other =>
      have hv' : viewAtoms (xs.lift 0 d) = .other := by rw [viewAtoms_lift, hv]
      rw [derefAtomsWith_of_viewAtoms_other hv, derefAtomsWith_of_viewAtoms_other hv']
termination_by sizeOf xs
end

/-- Body of `derefVarFn` (for clean 1-step unfolding). -/
def derefVarFnBody (bl : List (Tree × Tree)) (v : Tree) (rec : ∀ w, depRel bl w v → Tree) : Tree :=
  match h : lookupList bl v with
  | none => varT v
  | some a => derefAtomWith (fun w => if hw : w ∈ atomVars a then rec w ⟨a, h, hw⟩ else varT w) a

/-- Full recursive dereference of a variable under acyclic `bl` via `WellFounded.fix`. -/
def derefVarFn (bl : List (Tree × Tree)) (hb : Acyclic bl) : Tree → Tree :=
  hb.fix (derefVarFnBody bl)

theorem derefVarFn_eq (bl : List (Tree × Tree)) (hb : Acyclic bl) (v : Tree) :
    derefVarFn bl hb v = derefVarFnBody bl v (fun w _ => derefVarFn bl hb w) :=
  WellFounded.fix_eq hb (derefVarFnBody bl) v

theorem derefVarFn_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (v : Tree) :
    derefVarFn bl hb1 v = derefVarFn bl hb2 v := rfl

/-- Exact full dereference of an `Atom` under acyclic `Bindings` (with `consCell` normalization). -/
def derefAtomVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) : Tree :=
  derefAtomWith (derefVarFn bl hb) a

/-- Exact full dereference of an `Atoms` list under acyclic `Bindings`. -/
def derefAtomsVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs : Tree) : Tree :=
  derefAtomsWith (derefVarFn bl hb) xs

theorem derefAtomVal_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (a : Tree) :
    derefAtomVal bl hb1 a = derefAtomVal bl hb2 a :=
  derefAtomWith_congr a fun _ _ => derefVarFn_irrel hb1 hb2 _

theorem derefAtomsVal_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (xs : Tree) :
    derefAtomsVal bl hb1 xs = derefAtomsVal bl hb2 xs :=
  derefAtomsWith_congr xs fun _ _ => derefVarFn_irrel hb1 hb2 _

@[simp] theorem derefAtomVal_sym (bl : List (Tree × Tree)) (hb : Acyclic bl) (n : Tree) :
    derefAtomVal bl hb (symT n) = symT n := derefAtomWith_sym _ n
@[simp] theorem derefAtomVal_val (bl : List (Tree × Tree)) (hb : Acyclic bl) (k : Tree) :
    derefAtomVal bl hb (valT k) = valT k := derefAtomWith_val _ k
@[simp] theorem derefAtomVal_idx (bl : List (Tree × Tree)) (hb : Acyclic bl) (k : Nat) :
    derefAtomVal bl hb (.idx k) = .idx k := derefAtomWith_idx _ k
@[simp] theorem derefAtomVal_aLit (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefAtomVal bl hb (aLitT a) = derefAtomVal bl hb a := derefAtomWith_aLit _ a
@[simp] theorem derefAtomVal_expr (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs : Tree) :
    derefAtomVal bl hb (exprT xs) = exprT (derefAtomsVal bl hb xs) := derefAtomWith_expr _ xs
@[simp] theorem derefAtomVal_consCell (bl : List (Tree × Tree)) (hb : Acyclic bl) (h t : Tree) :
    derefAtomVal bl hb (consCellT h t) = mkConsT (derefAtomVal bl hb h) (derefAtomVal bl hb t) :=
  derefAtomWith_consCell _ h t
@[simp] theorem derefAtomsVal_nil (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    derefAtomsVal bl hb aNilT = aNilT := derefAtomsWith_nil _
@[simp] theorem derefAtomsVal_cons (bl : List (Tree × Tree)) (hb : Acyclic bl) (x xs : Tree) :
    derefAtomsVal bl hb (aConsT x xs) = aConsT (derefAtomVal bl hb x) (derefAtomsVal bl hb xs) :=
  derefAtomsWith_cons _ x xs

theorem derefAtomVal_var_none {bl : List (Tree × Tree)} (hb : Acyclic bl) {v : Tree}
    (h : lookupList bl v = none) : derefAtomVal bl hb (varT v) = varT v := by
  simp only [derefAtomVal, derefAtomWith_var]
  rw [derefVarFn_eq]; unfold derefVarFnBody
  split
  · rfl
  · rename_i a h'; rw [h] at h'; cases h'

theorem derefAtomVal_var_some {bl : List (Tree × Tree)} (hb : Acyclic bl) {v a : Tree}
    (h : lookupList bl v = some a) : derefAtomVal bl hb (varT v) = derefAtomVal bl hb a := by
  simp only [derefAtomVal, derefAtomWith_var]
  rw [derefVarFn_eq]; unfold derefVarFnBody
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i a' h'; rw [h] at h'; cases h'
    refine derefAtomWith_congr a fun w hw => ?_
    simp only [dite_eq_left hw]

theorem derefAtomVal_stripALits (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefAtomVal bl hb (stripALits a) = derefAtomVal bl hb a := by
  cases h : viewRawAtom a with
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit h
      rw [viewRawAtom_eq_aLit h, stripALits_aLit, derefAtomVal_aLit, derefAtomVal_stripALits bl hb u]
  | sym n => rw [viewRawAtom_eq_sym h, stripALits_sym]
  | var v => rw [viewRawAtom_eq_var h, stripALits_var]
  | val k => rw [viewRawAtom_eq_val h, stripALits_val]
  | expr xs => rw [viewRawAtom_eq_expr h, stripALits_expr]
  | consCell hd tl => rw [viewRawAtom_eq_consCell h, stripALits_consCell]
  | other => rw [stripALits_of_viewRawAtom_other h]
termination_by sizeOf a

theorem derefAtomVal_walkVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefAtomVal bl hb (walkVal bl hb a) = derefAtomVal bl hb a := by
  have hvar : ∀ v, derefAtomVal bl hb (walkVarFn bl hb v) = derefAtomVal bl hb (varT v) := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        rw [walkVarFn_eq]; unfold walkVarFnBody
        split
        · rfl
        · rename_i a0 hlu
          rw [derefAtomVal_var_some hb hlu]
          split
          · rename_i w hs
            have hweq := viewRawAtom_eq_var hs
            rw [ih w ⟨a0, hlu, mem_atomVars_of_stripALits_var hweq⟩, ← hweq, derefAtomVal_stripALits]
          · exact derefAtomVal_stripALits bl hb a0
  unfold walkVal
  cases hs : viewRawAtom (stripALits a) with
  | var v =>
      have hveq := viewRawAtom_eq_var hs
      rw [hvar v, ← hveq, derefAtomVal_stripALits]
  | _ => exact derefAtomVal_stripALits bl hb a

theorem derefVarFn_vars_unbound (bl : List (Tree × Tree)) (hb : Acyclic bl) (v : Tree) :
    ∀ w ∈ atomVars (derefVarFn bl hb v), lookupList bl w = none := by
  induction v using hb.induction with
  | h v ih =>
      intro w hw
      rw [derefVarFn_eq] at hw; unfold derefVarFnBody at hw
      split at hw
      · rename_i hlu
        simp only [atomVars_var, List.mem_singleton] at hw
        subst hw; exact hlu
      · rename_i a hlu
        obtain ⟨u, hu, hwu⟩ := atomVars_derefAtomWith _ a hw
        simp only [dite_eq_left hu] at hwu
        exact ih u ⟨a, hlu, hu⟩ w hwu

/-- Every variable remaining in a fully dereferenced atom is unbound in `bl`. -/
theorem derefAtomVal_vars_unbound (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    ∀ w ∈ atomVars (derefAtomVal bl hb a), lookupList bl w = none := by
  intro w hw
  obtain ⟨v, _, hvw⟩ := atomVars_derefAtomWith _ a hw
  exact derefVarFn_vars_unbound bl hb v w hvw

/-- **Idempotence of `derefAtomVal`:** dereferencing twice equals dereferencing once. -/
theorem derefAtomVal_idempotent (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefAtomVal bl hb (derefAtomVal bl hb a) = derefAtomVal bl hb a := by
  have hvar : ∀ v, derefAtomVal bl hb (derefVarFn bl hb v) = derefVarFn bl hb v := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        rw [derefVarFn_eq bl hb v]; unfold derefVarFnBody
        split
        · rename_i hlu; exact derefAtomVal_var_none hb hlu
        · rename_i a0 hlu
          unfold derefAtomVal
          rw [derefAtomWith_comp]
          refine derefAtomWith_congr a0 fun u hu => ?_
          simp only [dite_eq_left hu]
          exact ih u ⟨a0, hlu, hu⟩
  unfold derefAtomVal
  rw [derefAtomWith_comp]
  exact derefAtomWith_congr a fun v _ => hvar v

theorem derefAtomWith_not_aLit {ρ : Tree → Tree} (hρ : ∀ v u, ρ v ≠ aLitT u) (a u : Tree) :
    derefAtomWith ρ a ≠ aLitT u := by
  cases hv : viewRawAtom a with
  | var v => rw [viewRawAtom_eq_var hv, derefAtomWith_var]; exact hρ v u
  | consCell hd tl => rw [viewRawAtom_eq_consCell hv, derefAtomWith_consCell]; exact mkConsT_ne_aLit _ _ u
  | aLit a0 =>
      have : sizeOf a0 < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv, derefAtomWith_aLit]
      exact derefAtomWith_not_aLit hρ a0 u
  | sym n => rw [viewRawAtom_eq_sym hv, derefAtomWith_sym]; intro hc; cases hc
  | val k => rw [viewRawAtom_eq_val hv, derefAtomWith_val]; intro hc; cases hc
  | expr xs => rw [viewRawAtom_eq_expr hv, derefAtomWith_expr]; intro hc; cases hc
  | other => rw [derefAtomWith_of_viewRawAtom_other hv]; intro heq; rw [heq] at hv; cases hv
termination_by sizeOf a

theorem derefAtomVal_not_aLit (bl : List (Tree × Tree)) (hb : Acyclic bl) (a u : Tree) :
    derefAtomVal bl hb a ≠ aLitT u := by
  have hvar : ∀ v u, derefVarFn bl hb v ≠ aLitT u := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        intro u
        rw [derefVarFn_eq]; unfold derefVarFnBody
        split
        · intro h; cases h
        · rename_i a0 hlu
          refine derefAtomWith_not_aLit (fun w u' => ?_) a0 u
          split
          · rename_i hw; exact ih w ⟨a0, hlu, hw⟩ u'
          · intro h; cases h
  exact derefAtomWith_not_aLit hvar a u

theorem derefAtomWith_wfAtom {bv : Nat → Bool} {ρ : Tree → Tree} :
    ∀ {a}, WFAtom bv a → (∀ v ∈ atomVars a, WFAtom bv (ρ v)) → WFAtom bv (derefAtomWith ρ a)
  | _, .sym n, _ => by rw [derefAtomWith_sym]; exact .sym n
  | _, .var v, hρ => by rw [derefAtomWith_var]; exact hρ v (by simp)
  | _, .val k, _ => by rw [derefAtomWith_val]; exact .val k
  | _, .expr hxs, hρ => by
      rw [derefAtomWith_expr]
      exact .expr (derefAtomsWith_wfAtoms hxs fun v hv => hρ v (by simpa using hv))
  | _, .consCell hh ht, hρ => by
      rw [derefAtomWith_consCell]
      exact mkConsT_wfAtom
        (derefAtomWith_wfAtom hh fun v hv => hρ v (by simp [hv]))
        (derefAtomWith_wfAtom ht fun v hv => hρ v (by simp [hv]))
  | _, .aLit ha, hρ => by
      rw [derefAtomWith_aLit]
      exact derefAtomWith_wfAtom ha fun v hv => hρ v (by simpa using hv)
  | _, .binder hk, _ => by rw [derefAtomWith_idx]; exact .binder hk
where
  derefAtomsWith_wfAtoms {bv : Nat → Bool} {ρ : Tree → Tree} :
      ∀ {xs}, WFAtoms bv xs → (∀ v ∈ atomsVars xs, WFAtom bv (ρ v)) → WFAtoms bv (derefAtomsWith ρ xs)
    | _, .nil, _ => by rw [derefAtomsWith_nil]; exact .nil
    | _, .cons hx hxs, hρ => by
        rw [derefAtomsWith_cons]
        exact .cons
          (derefAtomWith_wfAtom hx fun v hv => hρ v (by simp [hv]))
          (derefAtomsWith_wfAtoms hxs fun v hv => hρ v (by simp [hv]))

theorem derefAtomVal_wfAtom {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwf : WFBindings bv bl) {a : Tree} (ha : WFAtom bv a) : WFAtom bv (derefAtomVal bl hb a) := by
  have hvar : ∀ v, WFAtom bv (derefVarFn bl hb v) := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        rw [derefVarFn_eq]; unfold derefVarFnBody
        split
        · exact .var v
        · rename_i a0 hlu
          refine derefAtomWith_wfAtom (lookupList_wfAtom hwf hlu) fun w hw => ?_
          simp only [dite_eq_left hw]
          exact ih w ⟨a0, hlu, hw⟩
  exact derefAtomWith_wfAtom ha fun v _ => hvar v

theorem derefAtomsVal_wfAtoms {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwf : WFBindings bv bl) {xs : Tree} (hxs : WFAtoms bv xs) : WFAtoms bv (derefAtomsVal bl hb xs) :=
  derefAtomWith_wfAtom.derefAtomsWith_wfAtoms hxs fun v _ => by
    simpa [derefAtomVal] using derefAtomVal_wfAtom hb hwf (.var v)

theorem derefAtomVal_lift (d : Nat) {bl : List (Tree × Tree)} (hb : Acyclic bl) (a : Tree) :
    derefAtomVal (liftBindings d bl) (acyclic_lift d hb) (a.lift 0 d) = (derefAtomVal bl hb a).lift 0 d := by
  have hvar : ∀ v, derefVarFn (liftBindings d bl) (acyclic_lift d hb) (v.lift 0 d) =
      (derefVarFn bl hb v).lift 0 d := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        conv_rhs => rw [derefVarFn_eq]; unfold derefVarFnBody
        split
        · rename_i hlu
          have hlu' : lookupList (liftBindings d bl) (v.lift 0 d) = none := by
            rw [lookupList_lift_eq, hlu]; rfl
          simpa [derefAtomVal, SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift]
            using derefAtomVal_var_none (acyclic_lift d hb) hlu'
        · rename_i a0 hlu
          have hlu' : lookupList (liftBindings d bl) (v.lift 0 d) = some (a0.lift 0 d) := by
            rw [lookupList_lift_eq, hlu]; rfl
          rw [show derefVarFn (liftBindings d bl) (acyclic_lift d hb) (v.lift 0 d) =
                derefAtomVal (liftBindings d bl) (acyclic_lift d hb) (varT (v.lift 0 d)) by simp [derefAtomVal]]
          rw [derefAtomVal_var_some (acyclic_lift d hb) hlu']
          refine derefAtomWith_lift d a0 fun w hw => ?_
          simp only [dite_eq_left hw]
          exact ih w ⟨a0, hlu, hw⟩
  exact derefAtomWith_lift d a fun v _ => hvar v

/-- Full dereference of a `Body` tree under acyclic `Bindings`. -/
def derefBodyVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (bd : Tree) : Tree :=
  match bd with
  | .node (.operation 8 []) (.cons 0 a .nil) => bodyT (derefAtomVal bl hb a)
  | .node (.operation 9 []) (.cons 1 b .nil) =>
      bodyFreshT (derefBodyVal (liftBindings 1 bl) (acyclic_lift 1 hb) b)
  | t => t
termination_by sizeOf bd

/-- Full dereference of a `Clause` tree under acyclic `Bindings`. -/
def derefClauseVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (cl : Tree) : Tree :=
  match cl with
  | .node (.operation 10 []) (.cons 0 p (.cons 0 r .nil)) =>
      ruleT (derefAtomVal bl hb p) (derefBodyVal bl hb r)
  | .node (.operation 11 []) (.cons 1 c .nil) =>
      bindT (derefClauseVal (liftBindings 1 bl) (acyclic_lift 1 hb) c)
  | t => t
termination_by sizeOf cl

/-- Full dereference of a `ConjClause` tree under acyclic `Bindings`. -/
def derefConjVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (cj : Tree) : Tree :=
  match cj with
  | .node (.operation 12 []) (.cons 0 a .nil) => cDoneT (derefAtomVal bl hb a)
  | .node (.operation 13 []) (.cons 0 p (.cons 0 rest .nil)) =>
      cGoalT (derefAtomVal bl hb p) (derefConjVal bl hb rest)
  | .node (.operation 14 []) (.cons 1 c .nil) =>
      cBindT (derefConjVal (liftBindings 1 bl) (acyclic_lift 1 hb) c)
  | t => t
termination_by sizeOf cj

theorem derefBodyVal_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (t : Tree) :
    derefBodyVal bl hb1 t = derefBodyVal bl hb2 t := by
  unfold derefBodyVal
  split
  · exact congrArg bodyT (derefAtomVal_irrel hb1 hb2 _)
  · exact congrArg bodyFreshT (derefBodyVal_irrel (acyclic_lift 1 hb1) (acyclic_lift 1 hb2) _)
  · rfl
termination_by sizeOf t

theorem derefClauseVal_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (t : Tree) :
    derefClauseVal bl hb1 t = derefClauseVal bl hb2 t := by
  unfold derefClauseVal
  split
  · exact congrArg₂ ruleT (derefAtomVal_irrel hb1 hb2 _) (derefBodyVal_irrel hb1 hb2 _)
  · exact congrArg bindT (derefClauseVal_irrel (acyclic_lift 1 hb1) (acyclic_lift 1 hb2) _)
  · rfl
termination_by sizeOf t

theorem derefConjVal_irrel {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (t : Tree) :
    derefConjVal bl hb1 t = derefConjVal bl hb2 t := by
  unfold derefConjVal
  split
  · exact congrArg cDoneT (derefAtomVal_irrel hb1 hb2 _)
  · exact congrArg₂ cGoalT (derefAtomVal_irrel hb1 hb2 _) (derefConjVal_irrel hb1 hb2 _)
  · exact congrArg cBindT (derefConjVal_irrel (acyclic_lift 1 hb1) (acyclic_lift 1 hb2) _)
  · rfl
termination_by sizeOf t

/-! ### Exact occurs-check specification & acyclicity preservation -/

/-- Exact occurs-check specification on acyclic `Bindings`: true iff `v` occurs free in
`derefAtomVal bl hb a` OR a `binderVar` (`bv k = true`) occurs in `derefAtomVal bl hb a`. -/
def occursVal (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v a : Tree) : Bool :=
  decide (v ∈ atomVars (derefAtomVal bl hb a)) || hasBinderVar bv (derefAtomVal bl hb a)

/-- Exact list occurs-check specification on acyclic `Bindings`. -/
def occursListVal (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v xs : Tree) : Bool :=
  decide (v ∈ atomsVars (derefAtomsVal bl hb xs)) || hasBinderVarAtoms bv (derefAtomsVal bl hb xs)

theorem occursVal_irrel {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (v a : Tree) :
    occursVal bv bl hb1 v a = occursVal bv bl hb2 v a := by
  simp only [occursVal, derefAtomVal_irrel hb1 hb2]

theorem occursVal_walkVal (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v a : Tree) :
    occursVal bv bl hb v (walkVal bl hb a) = occursVal bv bl hb v a := by
  simp only [occursVal, derefAtomVal_walkVal]

theorem occursVal_var_hit {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {v : Tree}
    (hnone : lookupList bl v = none) : occursVal bv bl hb v (varT v) = true := by
  simp [occursVal, derefAtomVal_var_none hb hnone]

theorem occursVal_var_diff {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {v w : Tree}
    (hne : w ≠ v) (hnone : lookupList bl w = none) : occursVal bv bl hb v (varT w) = false := by
  simp [occursVal, derefAtomVal_var_none hb hnone, Ne.symm hne]

theorem occursVal_sym (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v n : Tree) :
    occursVal bv bl hb v (symT n) = false := by simp [occursVal]
theorem occursVal_val (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v k : Tree) :
    occursVal bv bl hb v (valT k) = false := by simp [occursVal]
theorem occursVal_idx (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v : Tree) (k : Nat) :
    occursVal bv bl hb v (.idx k) = bv k := by simp [occursVal]
theorem occursVal_expr (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v xs : Tree) :
    occursVal bv bl hb v (exprT xs) = occursListVal bv bl hb v xs := by
  simp [occursVal, occursListVal]

theorem occursVal_consCell (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v h t : Tree) :
    occursVal bv bl hb v (consCellT h t) = (occursVal bv bl hb v h || occursVal bv bl hb v t) := by
  simp only [occursVal, derefAtomVal_consCell, atomVars_mkConsT, hasBinderVar_mkConsT,
    List.mem_append, Bool.decide_or]
  cases decide (v ∈ atomVars (derefAtomVal bl hb h)) <;>
    cases decide (v ∈ atomVars (derefAtomVal bl hb t)) <;>
    cases hasBinderVar bv (derefAtomVal bl hb h) <;>
    cases hasBinderVar bv (derefAtomVal bl hb t) <;> rfl

theorem occursListVal_nil (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v : Tree) :
    occursListVal bv bl hb v aNilT = false := by simp [occursListVal]

theorem occursListVal_cons (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (v x xs : Tree) :
    occursListVal bv bl hb v (aConsT x xs) = (occursVal bv bl hb v x || occursListVal bv bl hb v xs) := by
  simp only [occursListVal, occursVal, derefAtomsVal_cons, atomsVars_cons, hasBinderVarAtoms_cons,
    List.mem_append, Bool.decide_or]
  cases decide (v ∈ atomVars (derefAtomVal bl hb x)) <;>
    cases decide (v ∈ atomsVars (derefAtomsVal bl hb xs)) <;>
    cases hasBinderVar bv (derefAtomVal bl hb x) <;>
    cases hasBinderVarAtoms bv (derefAtomsVal bl hb xs) <;> rfl

/-- **Acyclicity Preservation under Occurs-Check Extension:**
Extending an acyclic `Bindings` list `bl` with `(v, a)` preserves `Acyclic` whenever `v` is
unbound in `bl` and `v` does not occur in `derefAtomVal bl hb a`. -/
theorem acyclic_cons_of_not_mem {bl : List (Tree × Tree)} (hb : Acyclic bl) {v a : Tree}
    (hnone : lookupList bl v = none) (hnot : v ∉ atomVars (derefAtomVal bl hb a)) :
    Acyclic ((v, a) :: bl) := by
  have hsub : ∀ u w, depRel bl w u →
      ∀ x ∈ atomVars (derefAtomVal bl hb (varT w)), x ∈ atomVars (derefAtomVal bl hb (varT u)) := by
    intro u w ⟨t, hlu, hw⟩ x hx
    rw [derefAtomVal, derefAtomWith_var] at hx
    rw [derefAtomVal_var_some hb hlu]
    exact mem_atomVars_derefAtomWith_of_mem _ t hw hx
  have hclean : ∀ u, v ∉ atomVars (derefAtomVal bl hb (varT u)) → Acc (depRel ((v, a) :: bl)) u := by
    intro u
    induction u using hb.induction with
    | h u ih =>
        intro huv
        have hne : u ≠ v := by
          rintro rfl
          exact huv (by rw [derefAtomVal_var_none hb hnone, atomVars_var]; exact List.mem_cons_self)
        refine ⟨u, fun w ⟨t, hlu, hw⟩ => ?_⟩
        simp only [lookupList, Ne.symm hne, ite_false] at hlu
        have hdep : depRel bl w u := ⟨t, hlu, hw⟩
        exact ih w hdep fun hvw => huv (hsub u w hdep v hvw)
  have hacc_v : Acc (depRel ((v, a) :: bl)) v := by
    refine ⟨v, fun w ⟨t, hlu, hw⟩ => ?_⟩
    simp only [lookupList, ite_true, Option.some.injEq] at hlu
    subst hlu
    exact hclean w fun hvw => by
      rw [derefAtomVal, derefAtomWith_var] at hvw
      exact hnot (mem_atomVars_derefAtomWith_of_mem _ a hw hvw)
  refine ⟨fun u => ?_⟩
  induction u using hb.induction with
  | h u ih =>
      by_cases huv : u = v
      · subst huv; exact hacc_v
      · refine ⟨u, fun w ⟨t, hlu, hw⟩ => ?_⟩
        simp only [lookupList, Ne.symm huv, ite_false] at hlu
        exact ih w ⟨t, hlu, hw⟩

theorem acyclic_cons_of_not_occurs {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {v a : Tree} (hnone : lookupList bl v = none) (hocc : occursVal bv bl hb v a = false) :
    Acyclic ((v, a) :: bl) := by
  simp only [occursVal, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hocc
  exact acyclic_cons_of_not_mem hb hnone hocc.1

/-! ### Extensions, `SafeExt`, `Solves`, and Martelli–Montanari unification (`unifyVal`, `unifyListVal`) -/

/-- `bl'` extends `bl` without overwriting any existing variable binding. -/
def Extends (bl bl' : List (Tree × Tree)) : Prop :=
  ∀ u t, lookupList bl u = some t → lookupList bl' u = some t

theorem extends_refl (bl : List (Tree × Tree)) : Extends bl bl := fun _ _ h => h
theorem extends_trans {b1 b2 b3 : List (Tree × Tree)} (h1 : Extends b1 b2) (h2 : Extends b2 b3) :
    Extends b1 b3 := fun u t hu => h2 u t (h1 u t hu)

theorem extends_cons_of_none {bl : List (Tree × Tree)} {v a : Tree} (hnone : lookupList bl v = none) :
    Extends bl ((v, a) :: bl) := by
  intro u t hlu
  have hne : v ≠ u := by rintro rfl; rw [hnone] at hlu; cases hlu
  simp [lookupList, hne, hlu]

theorem derefAtomVal_extends {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) (hb' : Acyclic bl')
    (hext : Extends bl bl') (a : Tree) :
    derefAtomVal bl' hb' (derefAtomVal bl hb a) = derefAtomVal bl' hb' a := by
  have hvar : ∀ v, derefAtomVal bl' hb' (derefVarFn bl hb v) = derefVarFn bl' hb' v := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        rw [derefVarFn_eq]; unfold derefVarFnBody
        split
        · exact derefAtomWith_var _ v
        · rename_i a0 hlu
          rw [← derefAtomWith_var (derefVarFn bl' hb') v]
          change derefAtomVal bl' hb' _ = derefAtomVal bl' hb' (varT v)
          rw [derefAtomVal_var_some hb' (hext v a0 hlu)]
          unfold derefAtomVal
          rw [derefAtomWith_comp]
          refine derefAtomWith_congr a0 fun w hw => ?_
          simp only [dite_eq_left hw]
          exact ih w ⟨a0, hlu, hw⟩
  unfold derefAtomVal
  rw [derefAtomWith_comp]
  exact derefAtomWith_congr a fun v _ => hvar v

theorem derefAtomVal_cons_of_not_mem {bl : List (Tree × Tree)} (hb : Acyclic bl) {v a : Tree}
    (hnone : lookupList bl v = none) (hb' : Acyclic ((v, a) :: bl)) {t : Tree}
    (hnot : v ∉ atomVars (derefAtomVal bl hb t)) :
    derefAtomVal ((v, a) :: bl) hb' t = derefAtomVal bl hb t := by
  rw [← derefAtomVal_extends hb hb' (extends_cons_of_none hnone) t]
  have hcongr : derefAtomVal ((v, a) :: bl) hb' (derefAtomVal bl hb t) =
      derefAtomVal bl hb (derefAtomVal bl hb t) := by
    refine derefAtomWith_congr (derefAtomVal bl hb t) fun w hw => ?_
    have hwnone : lookupList bl w = none := derefAtomVal_vars_unbound bl hb t w hw
    have hne : v ≠ w := fun heq => hnot (heq ▸ hw)
    have hwnone' : lookupList ((v, a) :: bl) w = none := by simp [lookupList, hne, hwnone]
    rw [← derefAtomWith_var (derefVarFn ((v, a) :: bl) hb') w,
        ← derefAtomWith_var (derefVarFn bl hb) w]
    exact (derefAtomVal_var_none hb' hwnone').trans (derefAtomVal_var_none hb hwnone).symm
  rw [hcongr, derefAtomVal_idempotent]

mutual
/-- Normalized structural size of an `Atom` tree (`mkConsT h t` always has size `size h + size t + 1`). -/
def atomSize : Tree → Nat
  | .node (.operation 3 []) (.cons 0 xs .nil) => atomsSize xs + 1
  | .node (.operation 4 []) (.cons 0 hd (.cons 0 tl .nil)) => atomSize hd + atomSize tl + 1
  | .node (.operation 5 []) (.cons 0 u .nil) => atomSize u
  | _ => 1
termination_by a => sizeOf a

/-- Normalized structural size of an `Atoms` tree. -/
def atomsSize : Tree → Nat
  | .node (.operation 7 []) (.cons 0 x (.cons 0 xs' .nil)) => atomSize x + atomsSize xs' + 1
  | _ => 0
termination_by xs => sizeOf xs
end

@[simp] theorem atomSize_sym (n : Tree) : atomSize (symT n) = 1 := by simp [atomSize]
@[simp] theorem atomSize_var (v : Tree) : atomSize (varT v) = 1 := by simp [atomSize]
@[simp] theorem atomSize_val (k : Tree) : atomSize (valT k) = 1 := by simp [atomSize]
@[simp] theorem atomSize_idx (k : Nat) : atomSize (.idx k) = 1 := by simp [atomSize]
@[simp] theorem atomSize_expr (xs : Tree) : atomSize (exprT xs) = atomsSize xs + 1 := by rw [atomSize]
@[simp] theorem atomSize_consCell (h t : Tree) : atomSize (consCellT h t) = atomSize h + atomSize t + 1 := by
  conv_lhs => rw [atomSize]
@[simp] theorem atomSize_aLit (a : Tree) : atomSize (aLitT a) = atomSize a := by
  conv_lhs => rw [atomSize]
@[simp] theorem atomsSize_nil : atomsSize aNilT = 0 := by simp [atomsSize]
@[simp] theorem atomsSize_cons (x xs : Tree) : atomsSize (aConsT x xs) = atomSize x + atomsSize xs + 1 := by
  conv_lhs => rw [atomsSize]

theorem atomSize_of_viewRawAtom_other {a : Tree} (h : viewRawAtom a = .other) : atomSize a = 1 := by
  unfold atomSize; split <;> first | rfl | (simp [viewRawAtom] at h)

theorem atomsSize_of_viewAtoms_other {xs : Tree} (h : viewAtoms xs = .other) : atomsSize xs = 0 := by
  unfold atomsSize; split <;> first | rfl | (simp [viewAtoms] at h)

theorem atomSize_pos (a : Tree) : 0 < atomSize a := by
  cases h : viewRawAtom a with
  | sym n => rw [viewRawAtom_eq_sym h, atomSize_sym]; exact Nat.succ_pos 0
  | var v => rw [viewRawAtom_eq_var h, atomSize_var]; exact Nat.succ_pos 0
  | val k => rw [viewRawAtom_eq_val h, atomSize_val]; exact Nat.succ_pos 0
  | expr xs => rw [viewRawAtom_eq_expr h, atomSize_expr]; exact Nat.succ_pos _
  | consCell hd tl => rw [viewRawAtom_eq_consCell h, atomSize_consCell]; exact Nat.succ_pos _
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit h
      rw [viewRawAtom_eq_aLit h, atomSize_aLit]; exact atomSize_pos u
  | other => rw [atomSize_of_viewRawAtom_other h]; exact Nat.succ_pos 0
termination_by sizeOf a

theorem atomSize_mkConsT (h t : Tree) : atomSize (mkConsT h t) = atomSize h + atomSize t + 1 := by
  unfold mkConsT
  cases hv : viewRawAtom t with
  | expr ts => rw [viewRawAtom_eq_expr hv]; simp
  | _ => simp

abbrev derefSize (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) : Nat :=
  atomSize (derefAtomVal bl hb a)
abbrev derefListSize (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs : Tree) : Nat :=
  atomsSize (derefAtomsVal bl hb xs)

theorem derefSize_consCell (bl : List (Tree × Tree)) (hb : Acyclic bl) (h t : Tree) :
    derefSize bl hb (consCellT h t) = derefSize bl hb h + derefSize bl hb t + 1 := by
  simp [derefSize, atomSize_mkConsT]
theorem derefSize_expr (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs : Tree) :
    derefSize bl hb (exprT xs) = derefListSize bl hb xs + 1 := by simp [derefSize, derefListSize]
theorem derefListSize_cons (bl : List (Tree × Tree)) (hb : Acyclic bl) (x xs : Tree) :
    derefListSize bl hb (aConsT x xs) = derefSize bl hb x + derefListSize bl hb xs + 1 := by
  simp [derefSize, derefListSize]
theorem derefSize_walkVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefSize bl hb (walkVal bl hb a) = derefSize bl hb a := by
  simp [derefSize, derefAtomVal_walkVal]

mutual
theorem atomSize_derefAtomWith_ge (ρ : Tree → Tree) (a : Tree) {v : Tree}
    (hv : v ∈ atomVars a) : atomSize (ρ v) ≤ atomSize (derefAtomWith ρ a) := by
  cases h : viewRawAtom a with
  | var u =>
      rw [viewRawAtom_eq_var h] at hv ⊢
      simp only [atomVars_var, List.mem_singleton] at hv
      subst hv; rw [derefAtomWith_var]
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr h
      rw [viewRawAtom_eq_expr h] at hv ⊢
      simp only [atomVars_expr] at hv
      rw [derefAtomWith_expr, atomSize_expr]
      exact Nat.le_trans (atomsSize_derefAtomsWith_ge ρ xs hv) (Nat.le_succ _)
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell h).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell h).2
      rw [viewRawAtom_eq_consCell h] at hv ⊢
      simp only [atomVars_consCell, List.mem_append] at hv
      rw [derefAtomWith_consCell, atomSize_mkConsT]
      rcases hv with hv | hv
      · have := atomSize_derefAtomWith_ge ρ hd hv; omega
      · have := atomSize_derefAtomWith_ge ρ tl hv; omega
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit h
      rw [viewRawAtom_eq_aLit h] at hv ⊢
      simp only [atomVars_aLit] at hv
      rw [derefAtomWith_aLit]
      exact atomSize_derefAtomWith_ge ρ u hv
  | sym n => rw [viewRawAtom_eq_sym h] at hv; simp at hv
  | val k => rw [viewRawAtom_eq_val h] at hv; simp at hv
  | other => rw [atomVars_of_viewRawAtom_other h] at hv; cases hv
termination_by sizeOf a

theorem atomsSize_derefAtomsWith_ge (ρ : Tree → Tree) (xs : Tree) {v : Tree}
    (hv : v ∈ atomsVars xs) : atomSize (ρ v) ≤ atomsSize (derefAtomsWith ρ xs) := by
  cases h : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons h).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons h).2
      rw [viewAtoms_eq_cons h] at hv ⊢
      simp only [atomsVars_cons, List.mem_append] at hv
      rw [derefAtomsWith_cons, atomsSize_cons]
      rcases hv with hv | hv
      · have := atomSize_derefAtomWith_ge ρ x hv; omega
      · have := atomsSize_derefAtomsWith_ge ρ xs' hv; omega
  | nil => rw [viewAtoms_eq_nil h] at hv; simp at hv
  | other => rw [atomsVars_of_viewAtoms_other h] at hv; cases hv
termination_by sizeOf xs
end

theorem atomSize_derefAtomWith_gt_of_ne_var (ρ : Tree → Tree) {a v : Tree}
    (hnot_aLit : ∀ a', a ≠ aLitT a') (hne : a ≠ varT v) (hv : v ∈ atomVars a) :
    atomSize (ρ v) < atomSize (derefAtomWith ρ a) := by
  cases h : viewRawAtom a with
  | var u =>
      have ha := viewRawAtom_eq_var h
      rw [ha, atomVars_var, List.mem_singleton] at hv
      subst hv; exact absurd ha hne
  | expr xs =>
      rw [viewRawAtom_eq_expr h] at hv ⊢
      simp only [atomVars_expr] at hv
      rw [derefAtomWith_expr, atomSize_expr]
      have := atomsSize_derefAtomsWith_ge ρ xs hv; omega
  | consCell hd tl =>
      rw [viewRawAtom_eq_consCell h] at hv ⊢
      simp only [atomVars_consCell, List.mem_append] at hv
      rw [derefAtomWith_consCell, atomSize_mkConsT]
      rcases hv with hv | hv
      · have := atomSize_derefAtomWith_ge ρ hd hv; omega
      · have := atomSize_derefAtomWith_ge ρ tl hv; omega
  | aLit u => exact absurd (viewRawAtom_eq_aLit h) (hnot_aLit u)
  | sym n => rw [viewRawAtom_eq_sym h] at hv; simp at hv
  | val k => rw [viewRawAtom_eq_val h] at hv; simp at hv
  | other => rw [atomVars_of_viewRawAtom_other h] at hv; cases hv

mutual
theorem hasBinderVar_derefAtomWith_mono (bv : Nat → Bool) (ρ : Tree → Tree) (a : Tree)
    (h : hasBinderVar bv a = true) : hasBinderVar bv (derefAtomWith ρ a) = true := by
  cases hv : viewRawAtom a with
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv] at h ⊢
      simp only [hasBinderVar_expr, derefAtomWith_expr] at h ⊢
      exact hasBinderVarAtoms_derefAtomsWith_mono bv ρ xs h
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv] at h ⊢
      simp only [hasBinderVar_consCell, Bool.or_eq_true] at h
      rw [derefAtomWith_consCell, hasBinderVar_mkConsT, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (hasBinderVar_derefAtomWith_mono bv ρ hd h)
      · exact Or.inr (hasBinderVar_derefAtomWith_mono bv ρ tl h)
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv] at h ⊢
      simp only [hasBinderVar_aLit, derefAtomWith_aLit] at h ⊢
      exact hasBinderVar_derefAtomWith_mono bv ρ u h
  | other => rw [derefAtomWith_of_viewRawAtom_other hv]; exact h
  | sym n => rw [viewRawAtom_eq_sym hv] at h; simp at h
  | var v => rw [viewRawAtom_eq_var hv] at h; simp at h
  | val k => rw [viewRawAtom_eq_val hv] at h; simp at h
termination_by sizeOf a

theorem hasBinderVarAtoms_derefAtomsWith_mono (bv : Nat → Bool) (ρ : Tree → Tree) (xs : Tree)
    (h : hasBinderVarAtoms bv xs = true) : hasBinderVarAtoms bv (derefAtomsWith ρ xs) = true := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv] at h ⊢
      simp only [hasBinderVarAtoms_cons, Bool.or_eq_true] at h
      rw [derefAtomsWith_cons, hasBinderVarAtoms_cons, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (hasBinderVar_derefAtomWith_mono bv ρ x h)
      · exact Or.inr (hasBinderVarAtoms_derefAtomsWith_mono bv ρ xs' h)
  | nil => rw [viewAtoms_eq_nil hv] at h; simp at h
  | other => rw [hasBinderVarAtoms_of_viewAtoms_other hv] at h; cases h
termination_by sizeOf xs
end

mutual
theorem hasBinderVar_derefAtomWith_false (bv : Nat → Bool) (ρ : Tree → Tree) (a : Tree)
    (hnb : hasBinderVar bv a = false) (hρ : ∀ v ∈ atomVars a, hasBinderVar bv (ρ v) = false) :
    hasBinderVar bv (derefAtomWith ρ a) = false := by
  cases hv : viewRawAtom a with
  | var v =>
      rw [viewRawAtom_eq_var hv] at hρ ⊢
      rw [derefAtomWith_var]
      exact hρ v (by simp)
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv] at hnb hρ ⊢
      simp only [hasBinderVar_expr, atomVars_expr] at hnb hρ
      rw [derefAtomWith_expr, hasBinderVar_expr]
      exact hasBinderVarAtoms_derefAtomsWith_false bv ρ xs hnb hρ
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv] at hnb hρ ⊢
      simp only [hasBinderVar_consCell, Bool.or_eq_false_iff] at hnb
      simp only [atomVars_consCell] at hρ
      rw [derefAtomWith_consCell, hasBinderVar_mkConsT, Bool.or_eq_false_iff]
      exact ⟨hasBinderVar_derefAtomWith_false bv ρ hd hnb.1 fun v vm => hρ v (List.mem_append_left _ vm),
             hasBinderVar_derefAtomWith_false bv ρ tl hnb.2 fun v vm => hρ v (List.mem_append_right _ vm)⟩
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv] at hnb hρ ⊢
      simp only [hasBinderVar_aLit, atomVars_aLit] at hnb hρ
      rw [derefAtomWith_aLit]
      exact hasBinderVar_derefAtomWith_false bv ρ u hnb hρ
  | sym n => rw [viewRawAtom_eq_sym hv]; simp
  | val k => rw [viewRawAtom_eq_val hv]; simp
  | other => rw [derefAtomWith_of_viewRawAtom_other hv]; exact hnb
termination_by sizeOf a

theorem hasBinderVarAtoms_derefAtomsWith_false (bv : Nat → Bool) (ρ : Tree → Tree) (xs : Tree)
    (hnb : hasBinderVarAtoms bv xs = false) (hρ : ∀ v ∈ atomsVars xs, hasBinderVar bv (ρ v) = false) :
    hasBinderVarAtoms bv (derefAtomsWith ρ xs) = false := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv] at hnb hρ ⊢
      simp only [hasBinderVarAtoms_cons, Bool.or_eq_false_iff] at hnb
      simp only [atomsVars_cons] at hρ
      rw [derefAtomsWith_cons, hasBinderVarAtoms_cons, Bool.or_eq_false_iff]
      exact ⟨hasBinderVar_derefAtomWith_false bv ρ x hnb.1 fun v vm => hρ v (List.mem_append_left _ vm),
             hasBinderVarAtoms_derefAtomsWith_false bv ρ xs' hnb.2 fun v vm => hρ v (List.mem_append_right _ vm)⟩
  | nil => rw [viewAtoms_eq_nil hv]; simp
  | other => rw [derefAtomsWith_of_viewAtoms_other hv]; exact hnb
termination_by sizeOf xs
end

/-- `bl'` is a `binderVar`-safe acyclic extension of `bl`. -/
def SafeExt (bv : Nat → Bool) (bl bl' : List (Tree × Tree)) (hb' : Acyclic bl') : Prop :=
  Extends bl bl' ∧
  ∀ v t, lookupList bl' v = some t →
    lookupList bl v = some t ∨
    (lookupList bl v = none ∧ hasBinderVar bv (derefAtomVal bl' hb' t) = false)

/-- `bl'` is a `binderVar`-safe acyclic unifier of atoms `a` and `c` extending `bl`. -/
def SafeUnifier (bv : Nat → Bool) (bl bl' : List (Tree × Tree)) (hb' : Acyclic bl') (a c : Tree) : Prop :=
  SafeExt bv bl bl' hb' ∧ derefAtomVal bl' hb' a = derefAtomVal bl' hb' c

/-- `bl'` is a `binderVar`-safe acyclic unifier of atom lists `xs` and `ys` extending `bl`. -/
def SafeListUnifier (bv : Nat → Bool) (bl bl' : List (Tree × Tree)) (hb' : Acyclic bl') (xs ys : Tree) : Prop :=
  SafeExt bv bl bl' hb' ∧ derefAtomsVal bl' hb' xs = derefAtomsVal bl' hb' ys

/-- A substitution `ρ : Tree → Tree` solves `bl` capture-avoidingly wrt `bv`. -/
def Solves (bv : Nat → Bool) (bl : List (Tree × Tree)) (ρ : Tree → Tree) : Prop :=
  (∀ v a, lookupList bl v = some a → ρ v = derefAtomWith ρ a) ∧
  (∀ v, lookupList bl v = none → hasBinderVar bv (ρ v) = false)

theorem safeExt_refl (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    SafeExt bv bl bl hb := ⟨extends_refl bl, fun _ _ h => Or.inl h⟩

theorem safeExt_cons {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {v t : Tree}
    (hnone : lookupList bl v = none) (hocc : occursVal bv bl hb v t = false)
    (hb' : Acyclic ((v, t) :: bl)) : SafeExt bv bl ((v, t) :: bl) hb' := by
  simp only [occursVal, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hocc
  refine ⟨extends_cons_of_none hnone, fun u s hlu => ?_⟩
  simp only [lookupList] at hlu
  split at hlu
  · rename_i heq; subst heq; cases hlu
    refine Or.inr ⟨hnone, ?_⟩
    rw [derefAtomVal_cons_of_not_mem hb hnone hb' hocc.1]; exact hocc.2
  · exact Or.inl hlu

theorem safeExt_trans {bv : Nat → Bool} {b1 b2 b3 : List (Tree × Tree)}
    {hb2 : Acyclic b2} {hb3 : Acyclic b3}
    (h12 : SafeExt bv b1 b2 hb2) (h23 : SafeExt bv b2 b3 hb3) : SafeExt bv b1 b3 hb3 := by
  refine ⟨extends_trans h12.1 h23.1, fun v t hlu3 => ?_⟩
  rcases h23.2 v t hlu3 with hlu2 | ⟨hnone2, hnb3⟩
  · rcases h12.2 v t hlu2 with hlu1 | ⟨hnone1, hnb2⟩
    · exact Or.inl hlu1
    · refine Or.inr ⟨hnone1, ?_⟩
      rw [← derefAtomVal_extends hb2 hb3 h23.1 t]
      refine hasBinderVar_derefAtomWith_false bv _ _ hnb2 fun w hw => ?_
      have hnonew := derefAtomVal_vars_unbound b2 hb2 t w hw
      rw [← derefAtomWith_var (derefVarFn b3 hb3) w]
      change hasBinderVar bv (derefAtomVal b3 hb3 (varT w)) = false
      cases hluw : lookupList b3 w with
      | none => rw [derefAtomVal_var_none hb3 hluw]; simp
      | some s =>
          rw [derefAtomVal_var_some hb3 hluw]
          rcases h23.2 w s hluw with h2 | ⟨_, hnb'⟩
          · rw [hnonew] at h2; cases h2
          · exact hnb'
  · refine Or.inr ⟨?_, hnb3⟩
    cases hlu1 : lookupList b1 v with
    | none => rfl
    | some s => have := h12.1 v s hlu1; rw [hnone2] at this; cases this

theorem solves_derefAtomVal {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {ρ : Tree → Tree} (hs : Solves bv bl ρ) (a : Tree) :
    derefAtomWith ρ (derefAtomVal bl hb a) = derefAtomWith ρ a := by
  have hvar : ∀ v, derefAtomWith ρ (derefVarFn bl hb v) = ρ v := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        rw [derefVarFn_eq]; unfold derefVarFnBody
        split
        · exact derefAtomWith_var ρ v
        · rename_i a0 hlu
          rw [derefAtomWith_comp, hs.1 v a0 hlu]
          refine derefAtomWith_congr a0 fun w hw => ?_
          simp only [dite_eq_left hw]
          exact ih w ⟨a0, hlu, hw⟩
  unfold derefAtomVal
  rw [derefAtomWith_comp]
  exact derefAtomWith_congr a fun v _ => hvar v

theorem solves_cons {bv : Nat → Bool} {bl : List (Tree × Tree)} {ρ : Tree → Tree}
    (hs : Solves bv bl ρ) {v t : Tree} (_hnone : lookupList bl v = none)
    (heq : ρ v = derefAtomWith ρ t) : Solves bv ((v, t) :: bl) ρ := by
  refine ⟨fun u a hlu => ?_, fun u hlu => ?_⟩
  · simp only [lookupList] at hlu
    split at hlu
    · rename_i hvu; subst hvu; cases hlu; exact heq
    · exact hs.1 u a hlu
  · simp only [lookupList] at hlu
    split at hlu
    · cases hlu
    · exact hs.2 u hlu

theorem solves_of_safeExt {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} {hb' : Acyclic bl'}
    (hse : SafeExt bv bl bl' hb') :
    Solves bv bl (derefVarFn bl' hb') := by
  refine ⟨fun v a hlu => ?_, fun v hnone => ?_⟩
  · rw [← derefAtomWith_var (derefVarFn bl' hb') v]
    exact derefAtomVal_var_some hb' (hse.1 v a hlu)
  · rw [← derefAtomWith_var (derefVarFn bl' hb') v]
    change hasBinderVar bv (derefAtomVal bl' hb' (varT v)) = false
    cases hlu' : lookupList bl' v with
    | none => rw [derefAtomVal_var_none hb' hlu']; simp
    | some s =>
        rw [derefAtomVal_var_some hb' hlu']
        rcases hse.2 v s hlu' with h1 | ⟨_, hnb⟩
        · rw [hnone] at h1; cases h1
        · exact hnb

theorem not_solves_of_occurs {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {ρ : Tree → Tree} (hs : Solves bv bl ρ) {v t : Tree}
    (hnone : lookupList bl v = none) (hnot_aLit : ∀ a', t ≠ aLitT a') (hne : ∀ w, t ≠ varT w)
    (hocc : occursVal bv bl hb v t = true) : ρ v ≠ derefAtomWith ρ t := by
  intro heq
  simp only [occursVal, Bool.or_eq_true, decide_eq_true_eq] at hocc
  rcases hocc with hmem | hbv
  · have hderef_ne_var : derefAtomVal bl hb t ≠ varT v := by
      cases hv : viewRawAtom t with
      | var w => exact absurd (viewRawAtom_eq_var hv) (hne w)
      | aLit u => exact absurd (viewRawAtom_eq_aLit hv) (hnot_aLit u)
      | consCell hd tl => rw [viewRawAtom_eq_consCell hv, derefAtomVal_consCell]; exact mkConsT_ne_var _ _ v
      | sym n => rw [viewRawAtom_eq_sym hv, derefAtomVal_sym]; intro hc; cases hc
      | val k => rw [viewRawAtom_eq_val hv, derefAtomVal_val]; intro hc; cases hc
      | expr xs => rw [viewRawAtom_eq_expr hv, derefAtomVal_expr]; intro hc; cases hc
      | other => unfold derefAtomVal; rw [derefAtomWith_of_viewRawAtom_other hv]; intro hc; rw [hc] at hv; cases hv
    have hlt := atomSize_derefAtomWith_gt_of_ne_var ρ (derefAtomVal_not_aLit bl hb t) hderef_ne_var hmem
    rw [solves_derefAtomVal hb hs t, ← heq] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hbv' : hasBinderVar bv (derefAtomWith ρ t) = true := by
      rw [← solves_derefAtomVal hb hs t]
      exact hasBinderVar_derefAtomWith_mono bv ρ _ hbv
    rw [← heq, hs.2 v hnone] at hbv'
    cases hbv'

/-- Number of distinct variables in `V` that are still unbound in `bl`. -/
def unboundCount (V : List Tree) (bl : List (Tree × Tree)) : Nat :=
  (V.eraseDups.filter fun v => (lookupList bl v).isNone).length

theorem filter_length_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl 0
  | a :: as, himp => by
      have hle := filter_length_le_of_imp fun y hy => himp y (List.mem_cons_of_mem _ hy)
      cases hp : p a with
      | false =>
          cases hq : q a with
          | false => simp [hp, hq]; exact hle
          | true => simp [hp, hq]; omega
      | true =>
          have hq := himp a List.mem_cons_self hp
          simp [hp, hq]; omega

theorem filter_length_lt_of_imp {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, hm, _⟩ => nomatch hm
  | a :: as, himp, ⟨x, hm, hqx, hpx⟩ => by
      rcases List.mem_cons.mp hm with rfl | hmem
      · have hle := filter_length_le_of_imp fun y hy => himp y (List.mem_cons_of_mem _ hy)
        simp [hqx, hpx]; omega
      · have hlt := filter_length_lt_of_imp (fun y hy => himp y (List.mem_cons_of_mem _ hy)) ⟨x, hmem, hqx, hpx⟩
        cases hp : p a with
        | false =>
            cases hq : q a with
            | false => simp [hp, hq]; exact hlt
            | true => simp [hp, hq]; omega
        | true =>
            have hq := himp a List.mem_cons_self hp
            simp [hp, hq]; omega

theorem unboundCount_cons_lt {V : List Tree} {bl : List (Tree × Tree)} {v a : Tree}
    (hv : v ∈ V) (hnone : lookupList bl v = none) :
    unboundCount V ((v, a) :: bl) < unboundCount V bl := by
  refine filter_length_lt_of_imp (fun u _ hu => ?_) ⟨v, List.mem_eraseDups.mpr hv, by simp [hnone], by simp [lookupList]⟩
  simp only [lookupList] at hu
  split at hu
  · cases hu
  · exact hu

theorem lookupList_vars_sub {bl : List (Tree × Tree)} {v a : Tree} (hlu : lookupList bl v = some a) :
    ∀ w ∈ atomVars a, w ∈ bindingsVars bl := by
  induction bl with
  | nil => cases hlu
  | cons p rest ih =>
      rcases p with ⟨u, t⟩
      simp only [lookupList] at hlu
      split at hlu
      · cases hlu; intro w hw; simp [bindingsVars, hw]
      · intro w hw; have := ih hlu w hw; simp [bindingsVars, this]

theorem walkVal_vars_sub {bl : List (Tree × Tree)} (hb : Acyclic bl) {a w : Tree}
    (hw : w ∈ atomVars (walkVal bl hb a)) : w ∈ atomVars a ∨ w ∈ bindingsVars bl := by
  have hvar : ∀ v, w ∈ atomVars (walkVarFn bl hb v) → w = v ∨ w ∈ bindingsVars bl := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        intro hmem
        rw [walkVarFn_eq] at hmem; unfold walkVarFnBody at hmem
        split at hmem
        · simp only [atomVars_var, List.mem_singleton] at hmem; exact Or.inl hmem
        · rename_i a0 hlu
          split at hmem
          · rename_i u hs
            have hweq := viewRawAtom_eq_var hs
            rcases ih u ⟨a0, hlu, mem_atomVars_of_stripALits_var hweq⟩ hmem with rfl | hbmem
            · exact Or.inr (lookupList_vars_sub hlu _ (mem_atomVars_of_stripALits_var hweq))
            · exact Or.inr hbmem
          · rw [atomVars_stripALits] at hmem
            exact Or.inr (lookupList_vars_sub hlu _ hmem)
  unfold walkVal at hw
  cases hs : viewRawAtom (stripALits a) with
  | var v =>
      simp only [hs] at hw
      rcases hvar v hw with rfl | hbmem
      · exact Or.inl (mem_atomVars_of_stripALits_var (viewRawAtom_eq_var hs))
      · exact Or.inr hbmem
  | _ =>
      simp only [hs, atomVars_stripALits] at hw
      exact Or.inl hw

/-- Tag classification of an `Atom` tree under `bv`. -/
def atomTagOf (bv : Nat → Bool) (a : Tree) : Option AtomTagVal :=
  match viewAtom bv a with
  | .sym _ => some .sym
  | .var _ => some .var
  | .val _ => some .val
  | .expr _ => some .expr
  | .consCell _ _ => some .cons
  | .aLit _ => some .lit
  | .binder _ => some .binder
  | .other => none

theorem viewAtom_other_not_wf {bv : Nat → Bool} {a : Tree} (hwf : WFAtom bv a) :
    viewAtom bv a ≠ .other := by
  cases hwf with
  | sym _ | var _ | val _ | expr _ | consCell _ _ | aLit _ => intro h; cases h
  | binder hk => simp [viewAtom, hk]

theorem viewAtoms_other_not_wf {bv : Nat → Bool} {xs : Tree} (hwf : WFAtoms bv xs) :
    viewAtoms xs ≠ .other := by
  cases hwf with
  | nil | cons _ _ => intro h; cases h

/-- Combined unification task: `.inl (a, c)` for `unify`, `.inr (xs, ys)` for `unifyList`. -/
abbrev UnifyTask := (Tree × Tree) ⊕ (Tree × Tree)

abbrev taskVars : UnifyTask → List Tree
  | .inl (a, c) => atomVars a ++ atomVars c
  | .inr (xs, ys) => atomsVars xs ++ atomsVars ys

def taskSize (bl : List (Tree × Tree)) (hb : Acyclic bl) : UnifyTask → Nat
  | .inl (a, c) => derefSize bl hb a + derefSize bl hb c
  | .inr (xs, ys) => derefListSize bl hb xs + derefListSize bl hb ys

/-- Packaged output of `unifyAux` carrying the invariants needed for well-founded recursion. -/
structure UnifyOut (V : List Tree) (bl : List (Tree × Tree)) where
  res : Option (List (Tree × Tree))
  acyclic : ∀ bl', res = some bl' → Acyclic bl'
  extends_ : ∀ bl', res = some bl' → Extends bl bl'
  vars_sub : ∀ bl', res = some bl' → ∀ v ∈ bindingsVars bl', v ∈ V
  unbound_le : ∀ bl', res = some bl' → bl' = bl ∨ unboundCount V bl' < unboundCount V bl

abbrev UnifyMeasure := Nat × Nat
abbrev unifyRel : UnifyMeasure → UnifyMeasure → Prop := Prod.Lex (· < ·) (· < ·)

theorem wf_unifyRel : WellFounded unifyRel :=
  WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf

/-- State of the well-founded Martelli–Montanari unification function. -/
structure UnifyState (V : List Tree) where
  bl : List (Tree × Tree)
  hb : Acyclic bl
  hblV : ∀ v ∈ bindingsVars bl, v ∈ V
  task : UnifyTask
  htaskV : ∀ v ∈ taskVars task, v ∈ V

def unifyStateMeasure {V : List Tree} (st : UnifyState V) : UnifyMeasure :=
  (unboundCount V st.bl, taskSize st.bl st.hb st.task)

theorem unifyMeasure_right {V : List Tree} {st1 st2 : UnifyState V}
    (hbl : st1.bl = st2.bl)
    (hsz : taskSize st2.bl st2.hb st1.task < taskSize st2.bl st2.hb st2.task) :
    InvImage unifyRel unifyStateMeasure st1 st2 := by
  rcases st1 with ⟨b1, hb1, _, t1, _⟩
  rcases st2 with ⟨b2, hb2, _, t2, _⟩
  dsimp only at hbl hsz
  subst hbl
  exact Prod.Lex.right _ hsz

/-- Compose two unification steps in sequence (matching `unifyThen` / `unifyListNext`). -/
def composeUnifyOut {V : List Tree} {bl : List (Tree × Tree)}
    (o1 : UnifyOut V bl)
    (k : ∀ bl1, o1.res = some bl1 → UnifyOut V bl1) : UnifyOut V bl :=
  match h1 : o1.res with
  | none => UnifyOut.mk none (fun _ h => (nomatch h)) (fun _ h => (nomatch h))
      (fun _ h => (nomatch h)) (fun _ h => (nomatch h))
  | some bl1 =>
      let o2 := k bl1 h1
      UnifyOut.mk o2.res o2.acyclic
        (fun bl2 h2 => extends_trans (o1.extends_ bl1 h1) (o2.extends_ bl2 h2))
        o2.vars_sub
        (fun bl2 h2 => by
          rcases o1.unbound_le bl1 h1 with rfl | hlt1
          · exact o2.unbound_le bl2 h2
          · rcases o2.unbound_le bl2 h2 with rfl | hlt2
            · exact Or.inr hlt1
            · exact Or.inr (Nat.lt_trans hlt2 hlt1))

theorem composeUnifyOut_res_some {V : List Tree} {bl bl2 : List (Tree × Tree)}
    {o1 : UnifyOut V bl} {k : ∀ b, o1.res = some b → UnifyOut V b}
    (h : (composeUnifyOut o1 k).res = some bl2) :
    ∃ bl1, ∃ h1 : o1.res = some bl1, (k bl1 h1).res = some bl2 := by
  unfold composeUnifyOut at h
  split at h
  · cases h
  · rename_i bl1 h1; exact ⟨bl1, h1, h⟩

theorem composeUnifyOut_res_none {V : List Tree} {bl : List (Tree × Tree)}
    {o1 : UnifyOut V bl} {k : ∀ b, o1.res = some b → UnifyOut V b}
    (h : (composeUnifyOut o1 k).res = none) :
    o1.res = none ∨ ∃ bl1, ∃ h1 : o1.res = some bl1, (k bl1 h1).res = none := by
  unfold composeUnifyOut at h
  split at h
  · rename_i h1; exact Or.inl h1
  · rename_i bl1 h1; exact Or.inr ⟨bl1, h1, h⟩

theorem composeUnifyOut_res_eq_none {V : List Tree} {bl : List (Tree × Tree)}
    {o1 : UnifyOut V bl} {k : ∀ b, o1.res = some b → UnifyOut V b}
    (h : o1.res = none) : (composeUnifyOut o1 k).res = none := by
  unfold composeUnifyOut
  split
  · rfl
  · rename_i _ h1; rw [h] at h1; cases h1

theorem composeUnifyOut_res_eq_some {V : List Tree} {bl bl1 : List (Tree × Tree)}
    {o1 : UnifyOut V bl} {k : ∀ b, o1.res = some b → UnifyOut V b}
    (h : o1.res = some bl1) : (composeUnifyOut o1 k).res = (k bl1 h).res := by
  unfold composeUnifyOut
  split
  · rename_i h1; rw [h] at h1; cases h1
  · rename_i b' h1
    have hbb' : bl1 = b' := Option.some.inj (h.symm.trans h1)
    subst hbb'
    rfl

def okSameOut {V : List Tree} (bl : List (Tree × Tree)) (hb : Acyclic bl)
    (hblV : ∀ v ∈ bindingsVars bl, v ∈ V) : UnifyOut V bl :=
  UnifyOut.mk (some bl) (fun _ h => Option.some.inj h ▸ hb) (fun _ h => Option.some.inj h ▸ extends_refl bl)
    (fun _ h => Option.some.inj h ▸ hblV) (fun _ h => Or.inl (Option.some.inj h).symm)

def failOut {V : List Tree} (bl : List (Tree × Tree)) : UnifyOut V bl :=
  UnifyOut.mk none (fun _ h => (nomatch h)) (fun _ h => (nomatch h))
    (fun _ h => (nomatch h)) (fun _ h => (nomatch h))

def bindVarOut (bv : Nat → Bool) {V : List Tree} (bl : List (Tree × Tree)) (hb : Acyclic bl)
    (hblV : ∀ v ∈ bindingsVars bl, v ∈ V) (v t : Tree) (hv : v ∈ V) (htV : ∀ u ∈ atomVars t, u ∈ V)
    (hnone : lookupList bl v = none) (hocc : occursVal bv bl hb v t = false) : UnifyOut V bl :=
  UnifyOut.mk (some ((v, t) :: bl))
    (fun _ h => Option.some.inj h ▸ acyclic_cons_of_not_occurs hb hnone hocc)
    (fun _ h => Option.some.inj h ▸ extends_cons_of_none hnone)
    (fun _ h u hu => by
      cases h
      simp only [bindingsVars, List.mem_cons, List.mem_append] at hu
      rcases hu with (rfl | ht) | hb'
      · exact hv
      · exact htV u ht
      · exact hblV u hb')
    (fun _ h => Or.inr (Option.some.inj h ▸ unboundCount_cons_lt hv hnone))

/-- `Tree`-indexed view of an `Atom` carrying its structural equality proof (eliminates dependent-match motives). -/
inductive AtomViewOf (bv : Nat → Bool) (a : Tree) where
  | sym (n : Tree) (h : a = symT n)
  | var (v : Tree) (h : a = varT v)
  | val (k : Tree) (h : a = valT k)
  | expr (xs : Tree) (h : a = exprT xs)
  | consCell (hd tl : Tree) (h : a = consCellT hd tl)
  | aLit (u : Tree) (h : a = aLitT u)
  | binder (k : Nat) (h : a = .idx k) (hbv : bv k = true)
  | other (h : viewAtom bv a = .other) (hnot : ¬ WFAtom bv a)

/-- `Tree`-indexed view of an `Atoms` list carrying its structural equality proof. -/
inductive AtomsViewOf (xs : Tree) where
  | nil (h : xs = aNilT)
  | cons (x xs' : Tree) (h : xs = aConsT x xs')
  | other (h : viewAtoms xs = .other) (hnot : ∀ {bv}, ¬ WFAtoms bv xs)

def viewAtomOf (bv : Nat → Bool) (a : Tree) : AtomViewOf bv a :=
  match h : viewAtom bv a with
  | .sym n => .sym n (viewAtom_eq_sym h)
  | .var v => .var v (viewAtom_eq_var h)
  | .val k => .val k (viewAtom_eq_val h)
  | .expr xs => .expr xs (viewAtom_eq_expr h)
  | .consCell hd tl => .consCell hd tl (viewAtom_eq_consCell h)
  | .aLit u => .aLit u (viewAtom_eq_aLit h)
  | .binder k => .binder k (viewAtom_eq_binder h).1 (viewAtom_eq_binder h).2
  | .other => .other h fun hwf => viewAtom_other_not_wf hwf h

def viewAtomsOf (xs : Tree) : AtomsViewOf xs :=
  match h : viewAtoms xs with
  | .nil => .nil (viewAtoms_eq_nil h)
  | .cons x xs' => .cons x xs' (viewAtoms_eq_cons h)
  | .other => .other h fun hwf => viewAtoms_other_not_wf hwf h

@[simp] theorem viewAtomOf_sym (bv : Nat → Bool) (n : Tree) :
    viewAtomOf bv (symT n) = .sym n rfl := rfl
@[simp] theorem viewAtomOf_var (bv : Nat → Bool) (v : Tree) :
    viewAtomOf bv (varT v) = .var v rfl := rfl
@[simp] theorem viewAtomOf_val (bv : Nat → Bool) (k : Tree) :
    viewAtomOf bv (valT k) = .val k rfl := rfl
@[simp] theorem viewAtomOf_expr (bv : Nat → Bool) (xs : Tree) :
    viewAtomOf bv (exprT xs) = .expr xs rfl := rfl
@[simp] theorem viewAtomOf_consCell (bv : Nat → Bool) (h t : Tree) :
    viewAtomOf bv (consCellT h t) = .consCell h t rfl := rfl
@[simp] theorem viewAtomOf_binder {bv : Nat → Bool} {k : Nat} (hbv : bv k = true) :
    viewAtomOf bv (.idx k) = .binder k rfl hbv := by
  unfold viewAtomOf
  split <;>
    first
    | (rename_i h; simp [viewAtom, hbv] at h; done)
    | (rename_i k' h; simp [viewAtom, hbv] at h; subst h; rfl)
@[simp] theorem viewAtomsOf_nil : viewAtomsOf aNilT = .nil rfl := rfl
@[simp] theorem viewAtomsOf_cons (x xs : Tree) : viewAtomsOf (aConsT x xs) = .cons x xs rfl := rfl

/-- Body of the well-founded Martelli–Montanari unification function (for clean 1-step unfolding). -/
def unifyAuxBody (bv : Nat → Bool) (V : List Tree) (st : UnifyState V)
    (rec : ∀ st', InvImage unifyRel unifyStateMeasure st' st → UnifyOut V st'.bl) : UnifyOut V st.bl :=
    let bl := st.bl
    let hb := st.hb
    let hblV := st.hblV
    let runPair (a1 c1 a2 c2 : Tree)
        (h1V : ∀ u ∈ atomVars a1 ++ atomVars c1, u ∈ V)
        (h2V : ∀ u ∈ atomVars a2 ++ atomVars c2, u ∈ V)
        (hsz1 : derefSize bl hb a1 + derefSize bl hb c1 < taskSize bl hb st.task)
        (hsz2 : derefSize bl hb a2 + derefSize bl hb c2 < taskSize bl hb st.task) : UnifyOut V bl :=
      let st1 : UnifyState V := ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩
      let o1 := rec st1 (Prod.Lex.right _ hsz1)
      composeUnifyOut o1 fun bl1 h1 =>
        let hb1 := o1.acyclic bl1 h1
        let st2 : UnifyState V := ⟨bl1, hb1, o1.vars_sub bl1 h1, .inl (a2, c2), h2V⟩
        rec st2 (by
          rcases o1.unbound_le bl1 h1 with heq | hlt
          · exact unifyMeasure_right heq hsz2
          · exact Prod.Lex.left _ _ hlt)
    match htask : st.task with
    | .inr (xs, ys) =>
        match viewAtomsOf xs, viewAtomsOf ys with
        | .nil _, .nil _ => okSameOut bl hb hblV
        | .cons x xs' hxsEq, .cons y ys' hysEq =>
            have htaskV' : ∀ u ∈ atomsVars (aConsT x xs') ++ atomsVars (aConsT y ys'), u ∈ V := by
              simpa [htask, hxsEq, hysEq, taskVars] using st.htaskV
            have hxyV : ∀ u ∈ atomVars x ++ atomVars y, u ∈ V := fun u hu =>
              htaskV' u (by simp only [atomsVars_cons, List.mem_append] at hu ⊢; tauto)
            have hxsysV : ∀ u ∈ atomsVars xs' ++ atomsVars ys', u ∈ V := fun u hu =>
              htaskV' u (by simp only [atomsVars_cons, List.mem_append] at hu ⊢; tauto)
            have hsz1 : derefSize bl hb x + derefSize bl hb y < taskSize bl hb st.task := by
              rw [htask, hxsEq, hysEq]; simp only [taskSize, derefListSize_cons]; omega
            have hsz2 : derefListSize bl hb xs' + derefListSize bl hb ys' < taskSize bl hb st.task := by
              rw [htask, hxsEq, hysEq]; simp only [taskSize, derefListSize_cons]; omega
            let st1 : UnifyState V := ⟨bl, hb, hblV, .inl (x, y), hxyV⟩
            let o1 := rec st1 (Prod.Lex.right _ hsz1)
            composeUnifyOut o1 fun bl1 h1 =>
              let hb1 := o1.acyclic bl1 h1
              let st2 : UnifyState V := ⟨bl1, hb1, o1.vars_sub bl1 h1, .inr (xs', ys'), hxsysV⟩
              rec st2 (by
                rcases o1.unbound_le bl1 h1 with heq | hlt
                · exact unifyMeasure_right heq hsz2
                · exact Prod.Lex.left _ _ hlt)
        | _, _ => failOut bl
    | .inl (a, c) =>
        have hacV : ∀ u ∈ atomVars a ++ atomVars c, u ∈ V := by
          simpa [htask, taskVars] using st.htaskV
        let a1 := walkVal bl hb a
        let c1 := walkVal bl hb c
        have hwaV : ∀ u ∈ atomVars a1, u ∈ V := fun u hu => by
          rcases walkVal_vars_sub hb hu with ha | hbv'
          · exact hacV u (List.mem_append_left _ ha)
          · exact hblV u hbv'
        have hwcV : ∀ u ∈ atomVars c1, u ∈ V := fun u hu => by
          rcases walkVal_vars_sub hb hu with hc | hbv'
          · exact hacV u (List.mem_append_right _ hc)
          · exact hblV u hbv'
        have hszW : taskSize bl hb st.task = derefSize bl hb a1 + derefSize bl hb c1 := by
          rw [htask]; simp [taskSize, derefSize_walkVal, a1, c1]
        match viewAtomOf bv a1, viewAtomOf bv c1 with
        | .var v haEq, .var w hcEq =>
            if hvw : v = w then okSameOut bl hb hblV
            else
              have hvV : v ∈ V := hwaV v (by rw [haEq, atomVars_var]; exact List.mem_cons_self)
              have hwV : ∀ u ∈ atomVars (varT w), u ∈ V := fun u hu =>
                hwcV u (by rw [hcEq]; exact hu)
              have hnoneV : lookupList bl v = none := walkVal_var_unbound hb haEq
              have hnoneW : lookupList bl w = none := walkVal_var_unbound hb hcEq
              have hocc : occursVal bv bl hb v (varT w) = false :=
                occursVal_var_diff hb (Ne.symm hvw) hnoneW
              bindVarOut bv bl hb hblV v (varT w) hvV hwV hnoneV hocc
        | .var v haEq, .sym _ _ | .var v haEq, .val _ _ | .var v haEq, .expr _ _
        | .var v haEq, .consCell _ _ _ | .var v haEq, .binder _ _ _ =>
            if hocc : occursVal bv bl hb v c1 then failOut bl
            else
              have hvV : v ∈ V := hwaV v (by rw [haEq, atomVars_var]; exact List.mem_cons_self)
              bindVarOut bv bl hb hblV v c1 hvV hwcV (walkVal_var_unbound hb haEq) (Bool.eq_false_iff.mpr hocc)
        | .sym _ _, .var w hcEq | .val _ _, .var w hcEq | .expr _ _, .var w hcEq
        | .consCell _ _ _, .var w hcEq | .binder _ _ _, .var w hcEq =>
            if hocc : occursVal bv bl hb w a1 then failOut bl
            else
              have hwV : w ∈ V := hwcV w (by rw [hcEq, atomVars_var]; exact List.mem_cons_self)
              bindVarOut bv bl hb hblV w a1 hwV hwaV (walkVal_var_unbound hb hcEq) (Bool.eq_false_iff.mpr hocc)
        | .sym n1 _, .sym n2 _ => if n1 = n2 then okSameOut bl hb hblV else failOut bl
        | .val k1 _, .val k2 _ => if k1 = k2 then okSameOut bl hb hblV else failOut bl
        | .binder k1 _ _, .binder k2 _ _ => if k1 = k2 then okSameOut bl hb hblV else failOut bl
        | .expr xs haEq, .expr ys hcEq =>
            have hxyV : ∀ u ∈ atomsVars xs ++ atomsVars ys, u ∈ V := fun u hu => by
              rcases List.mem_append.mp hu with hx | hy
              · exact hwaV u (by rw [haEq, atomVars_expr]; exact hx)
              · exact hwcV u (by rw [hcEq, atomVars_expr]; exact hy)
            have hsz : derefListSize bl hb xs + derefListSize bl hb ys < taskSize bl hb st.task := by
              rw [hszW, haEq, hcEq, derefSize_expr, derefSize_expr]; omega
            rec ⟨bl, hb, hblV, .inr (xs, ys), hxyV⟩ (Prod.Lex.right _ hsz)
        | .consCell h1 t1 haEq, .consCell h2 t2 hcEq =>
            have hhV : ∀ u ∈ atomVars h1 ++ atomVars h2, u ∈ V := fun u hu => by
              rcases List.mem_append.mp hu with h | h
              · exact hwaV u (by rw [haEq, atomVars_consCell]; exact List.mem_append_left _ h)
              · exact hwcV u (by rw [hcEq, atomVars_consCell]; exact List.mem_append_left _ h)
            have htV : ∀ u ∈ atomVars t1 ++ atomVars t2, u ∈ V := fun u hu => by
              rcases List.mem_append.mp hu with h | h
              · exact hwaV u (by rw [haEq, atomVars_consCell]; exact List.mem_append_right _ h)
              · exact hwcV u (by rw [hcEq, atomVars_consCell]; exact List.mem_append_right _ h)
            have hsz1 : derefSize bl hb h1 + derefSize bl hb h2 < taskSize bl hb st.task := by
              rw [hszW, haEq, hcEq, derefSize_consCell, derefSize_consCell]; omega
            have hsz2 : derefSize bl hb t1 + derefSize bl hb t2 < taskSize bl hb st.task := by
              rw [hszW, haEq, hcEq, derefSize_consCell, derefSize_consCell]; omega
            runPair h1 h2 t1 t2 hhV htV hsz1 hsz2
        | .consCell h t haEq, .expr ys hcEq0 =>
            match viewAtomsOf ys with
            | .cons y ys' hysEq =>
                have hcEq := hcEq0.trans (congrArg exprT hysEq)
                have hhV : ∀ u ∈ atomVars h ++ atomVars y, u ∈ V := fun u hu => by
                  rcases List.mem_append.mp hu with hu' | hu'
                  · exact hwaV u (by rw [haEq, atomVars_consCell]; exact List.mem_append_left _ hu')
                  · exact hwcV u (by rw [hcEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_left _ hu')
                have htV : ∀ u ∈ atomVars t ++ atomVars (exprT ys'), u ∈ V := fun u hu => by
                  rcases List.mem_append.mp hu with hu' | hu'
                  · exact hwaV u (by rw [haEq, atomVars_consCell]; exact List.mem_append_right _ hu')
                  · rw [atomVars_expr] at hu'
                    exact hwcV u (by rw [hcEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_right _ hu')
                have hsz1 : derefSize bl hb h + derefSize bl hb y < taskSize bl hb st.task := by
                  simp only [hszW, haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega
                have hsz2 : derefSize bl hb t + derefSize bl hb (exprT ys') < taskSize bl hb st.task := by
                  simp only [hszW, haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]
                  have := atomSize_pos (derefAtomVal bl hb h)
                  have := atomSize_pos (derefAtomVal bl hb y)
                  omega
                runPair h y t (exprT ys') hhV htV hsz1 hsz2
            | _ => failOut bl
        | .expr xs haEq0, .consCell h t hcEq =>
            match viewAtomsOf xs with
            | .cons x xs' hxsEq =>
                have haEq := haEq0.trans (congrArg exprT hxsEq)
                have hhV : ∀ u ∈ atomVars x ++ atomVars h, u ∈ V := fun u hu => by
                  rcases List.mem_append.mp hu with hu' | hu'
                  · exact hwaV u (by rw [haEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_left _ hu')
                  · exact hwcV u (by rw [hcEq, atomVars_consCell]; exact List.mem_append_left _ hu')
                have htV : ∀ u ∈ atomVars (exprT xs') ++ atomVars t, u ∈ V := fun u hu => by
                  rcases List.mem_append.mp hu with hu' | hu'
                  · rw [atomVars_expr] at hu'
                    exact hwaV u (by rw [haEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_right _ hu')
                  · exact hwcV u (by rw [hcEq, atomVars_consCell]; exact List.mem_append_right _ hu')
                have hsz1 : derefSize bl hb x + derefSize bl hb h < taskSize bl hb st.task := by
                  simp only [hszW, haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega
                have hsz2 : derefSize bl hb (exprT xs') + derefSize bl hb t < taskSize bl hb st.task := by
                  simp only [hszW, haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]
                  have := atomSize_pos (derefAtomVal bl hb x)
                  have := atomSize_pos (derefAtomVal bl hb h)
                  omega
                runPair x h (exprT xs') t hhV htV hsz1 hsz2
            | _ => failOut bl
        | _, _ => failOut bl

/-- Well-founded Martelli–Montanari unification over arbitrary `Tree` atoms/lists, matching
`unify` and `unifyList` of `HOClause.module` verbatim. -/
def unifyAux (bv : Nat → Bool) (V : List Tree) :
    ∀ st : UnifyState V, UnifyOut V st.bl :=
  (InvImage.wf unifyStateMeasure wf_unifyRel).fix (unifyAuxBody bv V)

theorem unifyAux_eq (bv : Nat → Bool) (V : List Tree) (st : UnifyState V) :
    unifyAux bv V st = unifyAuxBody bv V st (fun st' _ => unifyAux bv V st') :=
  WellFounded.fix_eq _ _ st

abbrev unifyPool (bl : List (Tree × Tree)) (task : UnifyTask) : List Tree :=
  bindingsVars bl ++ taskVars task

/-- Exact two-way unification function on acyclic `Bindings` (matching `unify`). -/
def unifyVal (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (a c : Tree) :
    Option (List (Tree × Tree)) :=
  (unifyAux bv (unifyPool bl (.inl (a, c)))
    ⟨bl, hb, fun _ hv => List.mem_append_left _ hv, .inl (a, c), fun _ hv => List.mem_append_right _ hv⟩).res

/-- Exact two-way list unification function on acyclic `Bindings` (matching `unifyList`). -/
def unifyListVal (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs ys : Tree) :
    Option (List (Tree × Tree)) :=
  (unifyAux bv (unifyPool bl (.inr (xs, ys)))
    ⟨bl, hb, fun _ hv => List.mem_append_left _ hv, .inr (xs, ys), fun _ hv => List.mem_append_right _ hv⟩).res

theorem composeUnifyOut_res_eq {V1 V2 : List Tree} {bl : List (Tree × Tree)}
    {o1 : UnifyOut V1 bl} {o2 : UnifyOut V2 bl}
    {k1 : ∀ b, o1.res = some b → UnifyOut V1 b} {k2 : ∀ b, o2.res = some b → UnifyOut V2 b}
    (heq : o1.res = o2.res) (hk : ∀ b h1 h2, (k1 b h1).res = (k2 b h2).res) :
    (composeUnifyOut o1 k1).res = (composeUnifyOut o2 k2).res := by
  unfold composeUnifyOut
  split
  · rename_i h1
    have h2 : o2.res = none := heq.symm.trans h1
    split
    · rfl
    · rename_i b hb; rw [h2] at hb; cases hb
  · rename_i b h1
    have h2 : o2.res = some b := heq.symm.trans h1
    split
    · rename_i hn; rw [h2] at hn; cases hn
    · rename_i b' hb'
      have hbb' : b = b' := Option.some.inj (h2.symm.trans hb')
      subst hbb'
      exact hk b h1 hb'

theorem unifyAux_res_irrel (bv : Nat → Bool) :
    ∀ {V1 V2 : List Tree} (st1 : UnifyState V1) (st2 : UnifyState V2),
      st1.bl = st2.bl → st1.task = st2.task →
      (unifyAux bv V1 st1).res = (unifyAux bv V2 st2).res := by
  intro V1 V2 st1
  induction st1 using (InvImage.wf (unifyStateMeasure (V := V1)) wf_unifyRel).induction with
  | h st1 ih =>
      intro st2 hbl htask
      rcases st1 with ⟨bl1, hb1, hblV1, t1, htV1⟩
      rcases st2 with ⟨bl2, hb2, hblV2, t2, htV2⟩
      simp only at hbl htask
      subst hbl htask
      have hcompose : ∀ (tA tB : UnifyTask)
          (hA1 : ∀ u ∈ taskVars tA, u ∈ V1) (hA2 : ∀ u ∈ taskVars tA, u ∈ V2)
          (hB1 : ∀ u ∈ taskVars tB, u ∈ V1) (hB2 : ∀ u ∈ taskVars tB, u ∈ V2)
          (hsz1 : taskSize bl1 hb1 tA < taskSize bl1 hb1 t1)
          (hsz2 : taskSize bl1 hb1 tB < taskSize bl1 hb1 t1),
          (composeUnifyOut (unifyAux bv V1 ⟨bl1, hb1, hblV1, tA, hA1⟩) fun b h1 =>
            unifyAux bv V1 ⟨b, (unifyAux bv V1 ⟨bl1, hb1, hblV1, tA, hA1⟩).acyclic b h1,
              (unifyAux bv V1 ⟨bl1, hb1, hblV1, tA, hA1⟩).vars_sub b h1, tB, hB1⟩).res =
          (composeUnifyOut (unifyAux bv V2 ⟨bl1, hb2, hblV2, tA, hA2⟩) fun b h2 =>
            unifyAux bv V2 ⟨b, (unifyAux bv V2 ⟨bl1, hb2, hblV2, tA, hA2⟩).acyclic b h2,
              (unifyAux bv V2 ⟨bl1, hb2, hblV2, tA, hA2⟩).vars_sub b h2, tB, hB2⟩).res := by
        intro tA tB hA1 hA2 hB1 hB2 hsz1 hsz2
        refine composeUnifyOut_res_eq
          (ih ⟨bl1, hb1, hblV1, tA, hA1⟩ (Prod.Lex.right _ hsz1) ⟨bl1, hb2, hblV2, tA, hA2⟩ rfl rfl)
          fun b h1 h2 => ih _ ?_ _ rfl rfl
        rcases (unifyAux bv V1 ⟨bl1, hb1, hblV1, tA, hA1⟩).unbound_le b h1 with heq | hlt
        · exact unifyMeasure_right heq hsz2
        · exact Prod.Lex.left _ _ hlt
      cases t1 with
      | inr p =>
          rcases p with ⟨xs, ys⟩
          rw [unifyAux_eq, unifyAux_eq]; unfold unifyAuxBody; dsimp only
          cases viewAtomsOf xs <;> cases viewAtomsOf ys <;> dsimp only
          all_goals try rfl
          rename_i x xs' hxsEq y ys' hysEq
          exact hcompose (.inl (x, y)) (.inr (xs', ys')) _ _ _ _
            (by rw [hxsEq, hysEq]; simp only [taskSize, derefListSize_cons]; omega)
            (by rw [hxsEq, hysEq]; simp only [taskSize, derefListSize_cons]; omega)
      | inl p =>
          rcases p with ⟨a, c⟩
          rw [unifyAux_eq, unifyAux_eq]; unfold unifyAuxBody; dsimp only
          cases viewAtomOf bv (walkVal bl1 hb1 a) <;> cases viewAtomOf bv (walkVal bl1 hb1 c) <;> dsimp only
          all_goals
            try rfl
            try (split <;> rfl)
          · rename_i xs haEq ys hcEq
            refine ih ⟨bl1, hb1, hblV1, .inr (xs, ys), _⟩ (Prod.Lex.right _ ?_) _ rfl rfl
            simp only [taskSize, ← derefSize_walkVal bl1 hb1 a, ← derefSize_walkVal bl1 hb1 c,
              haEq, hcEq, derefSize_expr]; omega
          · rename_i xs haEq0 h t hcEq
            cases viewAtomsOf xs <;> dsimp only
            · rfl
            · rename_i x xs' hxsEq
              have haEq := haEq0.trans (congrArg exprT hxsEq)
              exact hcompose (.inl (x, h)) (.inl (exprT xs', t)) _ _ _ _
                (by simp only [taskSize, ← derefSize_walkVal bl1 hb1 a, ← derefSize_walkVal bl1 hb1 c,
                      haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega)
                (by simp only [taskSize, ← derefSize_walkVal bl1 hb1 a, ← derefSize_walkVal bl1 hb1 c,
                      haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]
                    have := atomSize_pos (derefAtomVal bl1 hb1 x)
                    have := atomSize_pos (derefAtomVal bl1 hb1 h)
                    omega)
            · rfl
          · rename_i h t haEq ys hcEq0
            cases viewAtomsOf ys <;> dsimp only
            · rfl
            · rename_i y ys' hysEq
              have hcEq := hcEq0.trans (congrArg exprT hysEq)
              exact hcompose (.inl (h, y)) (.inl (t, exprT ys')) _ _ _ _
                (by simp only [taskSize, ← derefSize_walkVal bl1 hb1 a, ← derefSize_walkVal bl1 hb1 c,
                      haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega)
                (by simp only [taskSize, ← derefSize_walkVal bl1 hb1 a, ← derefSize_walkVal bl1 hb1 c,
                      haEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]
                    have := atomSize_pos (derefAtomVal bl1 hb1 h)
                    have := atomSize_pos (derefAtomVal bl1 hb1 y)
                    omega)
            · rfl
          · rename_i h1 t1 haEq h2 t2 hcEq
            exact hcompose (.inl (h1, h2)) (.inl (t1, t2)) _ _ _ _
              (by simp only [taskSize, ← derefSize_walkVal bl1 hb1 a, ← derefSize_walkVal bl1 hb1 c,
                    haEq, hcEq, derefSize_consCell]; omega)
              (by simp only [taskSize, ← derefSize_walkVal bl1 hb1 a, ← derefSize_walkVal bl1 hb1 c,
                    haEq, hcEq, derefSize_consCell]; omega)

theorem unifyVal_irrel {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (a c : Tree) :
    unifyVal bv bl hb1 a c = unifyVal bv bl hb2 a c := rfl
theorem unifyListVal_irrel {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb1 hb2 : Acyclic bl) (xs ys : Tree) :
    unifyListVal bv bl hb1 xs ys = unifyListVal bv bl hb2 xs ys := rfl
theorem unifyVal_acyclic {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (h : unifyVal bv bl hb a c = some bl') : Acyclic bl' := (unifyAux bv _ _).acyclic bl' h
theorem unifyListVal_acyclic {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {xs ys : Tree}
    (h : unifyListVal bv bl hb xs ys = some bl') : Acyclic bl' := (unifyAux bv _ _).acyclic bl' h
theorem unifyVal_extends {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (h : unifyVal bv bl hb a c = some bl') : Extends bl bl' := (unifyAux bv _ _).extends_ bl' h
theorem unifyListVal_extends {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {xs ys : Tree}
    (h : unifyListVal bv bl hb xs ys = some bl') : Extends bl bl' := (unifyAux bv _ _).extends_ bl' h

/-! ### Exact unfolding equations of `unifyVal` and `unifyListVal` -/

theorem unifyVal_var_var {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {v w : Tree}
    (hv : lookupList bl v = none) (hw : lookupList bl w = none) :
    unifyVal bv bl hb (varT v) (varT w) = if v = w then some bl else some ((v, varT w) :: bl) := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_var_none hb hv
  have hwc := walkVal_var_none hb hw
  cases viewAtomOf bv (walkVal bl hb (varT v)) with
  | var v' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (varT w)) with
      | var w' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          by_cases hvw : v = w <;> simp [hvw, okSameOut, bindVarOut]
      | sym _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwc] at h; cases h
      | other h _ => rw [hwc] at h; cases h
  | sym _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwa] at h; cases h
  | other h _ => rw [hwa] at h; cases h

theorem unifyVal_var_left {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {v c : Tree}
    (hv : lookupList bl v = none) (hc : walkVal bl hb c = c)
    (htag : ∃ t, atomTagOf bv c = some t ∧ t ≠ .var ∧ t ≠ .lit) :
    unifyVal bv bl hb (varT v) c = if occursVal bv bl hb v c then none else some ((v, c) :: bl) := by
  obtain ⟨t, ht, hnv, hnl⟩ := htag
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_var_none hb hv
  cases viewAtomOf bv (walkVal bl hb (varT v)) with
  | var v' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb c) with
      | sym _ _ | val _ _ | expr _ _ | consCell _ _ _ | binder _ _ _ =>
          dsimp only
          by_cases hocc : occursVal bv bl hb v (walkVal bl hb c) = true
          · simp only [hocc, dite_true, failOut]; rw [hc] at hocc; simp [hocc]
          · simp [hocc, bindVarOut]; rw [hc] at hocc ⊢; simp [hocc]
      | var _ heq => rw [hc] at heq; rw [heq] at ht; simp [atomTagOf, viewAtom] at ht; exact absurd ht.symm hnv
      | aLit _ heq => rw [hc] at heq; rw [heq] at ht; simp [atomTagOf, viewAtom] at ht; exact absurd ht.symm hnl
      | other h _ => rw [hc] at h; simp [atomTagOf, h] at ht
  | sym _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwa] at h; cases h
  | other h _ => rw [hwa] at h; cases h

theorem unifyVal_var_right {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {a w : Tree}
    (ha : walkVal bl hb a = a) (hw : lookupList bl w = none)
    (htag : ∃ t, atomTagOf bv a = some t ∧ t ≠ .var ∧ t ≠ .lit) :
    unifyVal bv bl hb a (varT w) = if occursVal bv bl hb w a then none else some ((w, a) :: bl) := by
  obtain ⟨t, ht, hnv, hnl⟩ := htag
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwc := walkVal_var_none hb hw
  cases viewAtomOf bv (walkVal bl hb a) with
  | sym _ _ | val _ _ | expr _ _ | consCell _ _ _ | binder _ _ _ =>
      cases viewAtomOf bv (walkVal bl hb (varT w)) with
      | var w' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          by_cases hocc : occursVal bv bl hb w (walkVal bl hb a) = true
          · simp only [hocc, dite_true, failOut]; rw [ha] at hocc; simp [hocc]
          · simp [hocc, bindVarOut]; rw [ha] at hocc ⊢; simp [hocc]
      | sym _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwc] at h; cases h
      | other h _ => rw [hwc] at h; cases h
  | var _ heq => rw [ha] at heq; rw [heq] at ht; simp [atomTagOf, viewAtom] at ht; exact absurd ht.symm hnv
  | aLit _ heq => rw [ha] at heq; rw [heq] at ht; simp [atomTagOf, viewAtom] at ht; exact absurd ht.symm hnl
  | other h _ => rw [ha] at h; simp [atomTagOf, h] at ht

theorem unifyVal_sym_sym (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (n1 n2 : Tree) :
    unifyVal bv bl hb (symT n1) (symT n2) = if n1 = n2 then some bl else none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_sym bl hb n1
  have hwc := walkVal_sym bl hb n2
  cases viewAtomOf bv (walkVal bl hb (symT n1)) with
  | sym m1 haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (symT n2)) with
      | sym m2 hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          by_cases h : n1 = n2 <;> simp [h, okSameOut, failOut]
      | var _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwc] at h; cases h
      | other h _ => rw [hwc] at h; cases h
  | var _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwa] at h; cases h
  | other h _ => rw [hwa] at h; cases h

theorem unifyVal_val_val (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (k1 k2 : Tree) :
    unifyVal bv bl hb (valT k1) (valT k2) = if k1 = k2 then some bl else none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_val bl hb k1
  have hwc := walkVal_val bl hb k2
  cases viewAtomOf bv (walkVal bl hb (valT k1)) with
  | val m1 haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (valT k2)) with
      | val m2 hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          by_cases h : k1 = k2 <;> simp [h, okSameOut, failOut]
      | sym _ h | var _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwc] at h; cases h
      | other h _ => rw [hwc] at h; cases h
  | sym _ h | var _ h | expr _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwa] at h; cases h
  | other h _ => rw [hwa] at h; cases h

theorem unifyVal_binder_binder {bv : Nat → Bool} (bl : List (Tree × Tree)) (hb : Acyclic bl) {k1 k2 : Nat}
    (h1 : bv k1 = true) (h2 : bv k2 = true) :
    unifyVal bv bl hb (.idx k1) (.idx k2) = if k1 = k2 then some bl else none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_idx bl hb k1
  have hwc := walkVal_idx bl hb k2
  cases viewAtomOf bv (walkVal bl hb (.idx k1)) with
  | binder m1 haEq _ =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (.idx k2)) with
      | binder m2 hcEq _ =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          by_cases h : k1 = k2 <;> simp [h, okSameOut, failOut]
      | sym _ h | var _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h => rw [hwc] at h; cases h
      | other h _ => rw [hwc] at h; simp [viewAtom, h2] at h
  | sym _ h | var _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h => rw [hwa] at h; cases h
  | other h _ => rw [hwa] at h; simp [viewAtom, h1] at h

theorem unifyVal_expr_expr (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs ys : Tree) :
    unifyVal bv bl hb (exprT xs) (exprT ys) = unifyListVal bv bl hb xs ys := by
  unfold unifyVal unifyListVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_expr bl hb xs
  have hwc := walkVal_expr bl hb ys
  cases viewAtomOf bv (walkVal bl hb (exprT xs)) with
  | expr xs' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (exprT ys)) with
      | expr ys' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | sym _ h | var _ h | val _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwc] at h; cases h
      | other h _ => rw [hwc] at h; cases h
  | sym _ h | var _ h | val _ h | consCell _ _ h | aLit _ h | binder _ h _ => rw [hwa] at h; cases h
  | other h _ => rw [hwa] at h; cases h

theorem unifyVal_cons_cons_none {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {h1 t1 h2 t2 : Tree} (h : unifyVal bv bl hb h1 h2 = none) :
    unifyVal bv bl hb (consCellT h1 t1) (consCellT h2 t2) = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_consCell bl hb h1 t1
  have hwc := walkVal_consCell bl hb h2 t2
  cases viewAtomOf bv (walkVal bl hb (consCellT h1 t1)) with
  | consCell h1' t1' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (consCellT h2 t2)) with
      | consCell h2' t2' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          refine composeUnifyOut_res_eq_none (Eq.trans ?_ h)
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_cons_cons_some {bv : Nat → Bool} {bl bl1 : List (Tree × Tree)} (hb : Acyclic bl)
    {h1 t1 h2 t2 : Tree} (h : unifyVal bv bl hb h1 h2 = some bl1) :
    unifyVal bv bl hb (consCellT h1 t1) (consCellT h2 t2) =
      unifyVal bv bl1 (unifyVal_acyclic hb h) t1 t2 := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_consCell bl hb h1 t1
  have hwc := walkVal_consCell bl hb h2 t2
  cases viewAtomOf bv (walkVal bl hb (consCellT h1 t1)) with
  | consCell h1' t1' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (consCellT h2 t2)) with
      | consCell h2' t2' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          refine (composeUnifyOut_res_eq_some (Eq.trans ?_ h)).trans (unifyAux_res_irrel bv _ _ rfl rfl)
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_cons_expr_nil (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (h t : Tree) :
    unifyVal bv bl hb (consCellT h t) (exprT aNilT) = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_consCell bl hb h t
  have hwc := walkVal_expr bl hb aNilT
  cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
  | consCell h' t' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (exprT aNilT)) with
      | expr ys hcEq =>
          rw [hwc] at hcEq; cases hcEq; rfl
      | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_cons_expr_cons_none {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {h t y ys : Tree} (h1 : unifyVal bv bl hb h y = none) :
    unifyVal bv bl hb (consCellT h t) (exprT (aConsT y ys)) = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_consCell bl hb h t
  have hwc := walkVal_expr bl hb (aConsT y ys)
  cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
  | consCell h' t' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (exprT (aConsT y ys))) with
      | expr ys' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only [viewAtomsOf_cons]
          refine composeUnifyOut_res_eq_none (Eq.trans ?_ h1)
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_cons_expr_cons_some {bv : Nat → Bool} {bl bl1 : List (Tree × Tree)} (hb : Acyclic bl)
    {h t y ys : Tree} (h1 : unifyVal bv bl hb h y = some bl1) :
    unifyVal bv bl hb (consCellT h t) (exprT (aConsT y ys)) =
      unifyVal bv bl1 (unifyVal_acyclic hb h1) t (exprT ys) := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_consCell bl hb h t
  have hwc := walkVal_expr bl hb (aConsT y ys)
  cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
  | consCell h' t' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (exprT (aConsT y ys))) with
      | expr ys' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only [viewAtomsOf_cons]
          refine (composeUnifyOut_res_eq_some (Eq.trans ?_ h1)).trans (unifyAux_res_irrel bv _ _ rfl rfl)
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_cons_expr_other {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {h t ys : Tree} (hother : viewAtoms ys = .other) :
    unifyVal bv bl hb (consCellT h t) (exprT ys) = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_consCell bl hb h t
  have hwc := walkVal_expr bl hb ys
  cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
  | consCell h' t' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (exprT ys)) with
      | expr ys' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          cases viewAtomsOf ys with
          | nil heq => rw [heq] at hother; cases hother
          | cons _ _ heq => rw [heq] at hother; cases hother
          | other _ _ => rfl
      | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_expr_cons_nil (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (h t : Tree) :
    unifyVal bv bl hb (exprT aNilT) (consCellT h t) = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_expr bl hb aNilT
  have hwc := walkVal_consCell bl hb h t
  cases viewAtomOf bv (walkVal bl hb (exprT aNilT)) with
  | expr xs haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
      | consCell h' t' hcEq =>
          rw [hwc] at hcEq; cases hcEq; rfl
      | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_expr_cons_cons_none {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {x xs h t : Tree} (h1 : unifyVal bv bl hb x h = none) :
    unifyVal bv bl hb (exprT (aConsT x xs)) (consCellT h t) = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_expr bl hb (aConsT x xs)
  have hwc := walkVal_consCell bl hb h t
  cases viewAtomOf bv (walkVal bl hb (exprT (aConsT x xs))) with
  | expr xs' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
      | consCell h' t' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only [viewAtomsOf_cons]
          refine composeUnifyOut_res_eq_none (Eq.trans ?_ h1)
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_expr_cons_cons_some {bv : Nat → Bool} {bl bl1 : List (Tree × Tree)} (hb : Acyclic bl)
    {x xs h t : Tree} (h1 : unifyVal bv bl hb x h = some bl1) :
    unifyVal bv bl hb (exprT (aConsT x xs)) (consCellT h t) =
      unifyVal bv bl1 (unifyVal_acyclic hb h1) (exprT xs) t := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_expr bl hb (aConsT x xs)
  have hwc := walkVal_consCell bl hb h t
  cases viewAtomOf bv (walkVal bl hb (exprT (aConsT x xs))) with
  | expr xs' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
      | consCell h' t' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only [viewAtomsOf_cons]
          refine (composeUnifyOut_res_eq_some (Eq.trans ?_ h1)).trans (unifyAux_res_irrel bv _ _ rfl rfl)
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_expr_cons_other {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {xs h t : Tree} (hother : viewAtoms xs = .other) :
    unifyVal bv bl hb (exprT xs) (consCellT h t) = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  have hwa := walkVal_expr bl hb xs
  have hwc := walkVal_consCell bl hb h t
  cases viewAtomOf bv (walkVal bl hb (exprT xs)) with
  | expr xs' haEq =>
      rw [hwa] at haEq; cases haEq
      cases viewAtomOf bv (walkVal bl hb (consCellT h t)) with
      | consCell h' t' hcEq =>
          rw [hwc] at hcEq; cases hcEq; dsimp only
          cases viewAtomsOf xs with
          | nil heq => rw [heq] at hother; cases hother
          | cons _ _ heq => rw [heq] at hother; cases hother
          | other _ _ => rfl
      | sym _ h' | var _ h' | val _ h' | expr _ h' | aLit _ h' | binder _ h' _ => rw [hwc] at h'; cases h'
      | other h' _ => rw [hwc] at h'; cases h'
  | sym _ h' | var _ h' | val _ h' | consCell _ _ h' | aLit _ h' | binder _ h' _ => rw [hwa] at h'; cases h'
  | other h' _ => rw [hwa] at h'; cases h'

theorem unifyVal_other_left {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (ha : walkVal bl hb a = a) (hother : viewAtom bv a = .other) :
    unifyVal bv bl hb a c = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  cases viewAtomOf bv (walkVal bl hb a) with
  | other _ _ => cases viewAtomOf bv (walkVal bl hb c) <;> rfl
  | sym _ h | var _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h =>
      rw [ha] at h; rw [h] at hother; cases hother
  | binder _ h hbv => rw [ha] at h; rw [h] at hother; simp [viewAtom, hbv] at hother

theorem unifyVal_other_right {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (hc : walkVal bl hb c = c) (hother : viewAtom bv c = .other) :
    unifyVal bv bl hb a c = none := by
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  cases viewAtomOf bv (walkVal bl hb c) with
  | other _ _ => cases viewAtomOf bv (walkVal bl hb a) <;> rfl
  | sym _ h | var _ h | val _ h | expr _ h | consCell _ _ h | aLit _ h =>
      rw [hc] at h; rw [h] at hother; cases hother
  | binder _ h hbv => rw [hc] at h; rw [h] at hother; simp [viewAtom, hbv] at hother

theorem unifyVal_diff {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (ha : walkVal bl hb a = a) (hc : walkVal bl hb c = c)
    {t1 t2 : AtomTagVal} (ht1 : atomTagOf bv a = some t1) (ht2 : atomTagOf bv c = some t2)
    (hpk : pairKindOf t1 t2 = .diff) :
    unifyVal bv bl hb a c = none := by
  have ht1' : atomTagOf bv (walkVal bl hb a) = some t1 := ha.symm ▸ ht1
  have ht2' : atomTagOf bv (walkVal bl hb c) = some t2 := hc.symm ▸ ht2
  clear ha hc ht1 ht2
  unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  cases viewAtomOf bv (walkVal bl hb a) <;> cases viewAtomOf bv (walkVal bl hb c) <;> dsimp only
  all_goals first | rfl | (simp [atomTagOf, viewAtom, *] at ht1' ht2'; cases ht1'; cases ht2'; cases hpk)

theorem unifyVal_walk_eq (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (a c : Tree) :
    unifyVal bv bl hb a c = unifyVal bv bl hb (walkVal bl hb a) (walkVal bl hb c) := by
  conv_lhs => unfold unifyVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
  cases viewAtomOf bv (walkVal bl hb a) with
  | aLit u haEq => exact (walkVal_not_aLit bl hb a u haEq).elim
  | other h _ =>
      rw [unifyVal_other_left hb (walkVal_idempotent bl hb a) h]
      cases viewAtomOf bv (walkVal bl hb c) <;> rfl
  | sym n1 haEq =>
      cases viewAtomOf bv (walkVal bl hb c) with
      | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
      | other h _ => rw [unifyVal_other_right hb (walkVal_idempotent bl hb c) h]; rfl
      | sym n2 hcEq =>
          dsimp only; conv_rhs => rw [haEq, hcEq, unifyVal_sym_sym]
          by_cases h : n1 = n2 <;> simp [h, okSameOut, failOut]
      | var w hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb w (walkVal bl hb a) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.sym, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.sym, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
      | val k2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_sym _ _ _) (walkVal_val _ _ _) (t1 := .sym) (t2 := .val) rfl rfl rfl]
          rfl
      | expr ys hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_sym _ _ _) (walkVal_expr _ _ _) (t1 := .sym) (t2 := .expr) rfl rfl rfl]
          rfl
      | consCell h2 t2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_sym _ _ _) (walkVal_consCell _ _ _ _) (t1 := .sym) (t2 := .cons) rfl rfl rfl]
          rfl
      | binder k2 hcEq hbv2 =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_sym _ _ _) (walkVal_idx _ _ _) (t1 := .sym) (t2 := .binder) rfl
            (by simp [atomTagOf, viewAtom, hbv2]) rfl]
          rfl
  | val k1 haEq =>
      cases viewAtomOf bv (walkVal bl hb c) with
      | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
      | other h _ => rw [unifyVal_other_right hb (walkVal_idempotent bl hb c) h]; rfl
      | val k2 hcEq =>
          dsimp only; conv_rhs => rw [haEq, hcEq, unifyVal_val_val]
          by_cases h : k1 = k2 <;> simp [h, okSameOut, failOut]
      | var w hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb w (walkVal bl hb a) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.val, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.val, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
      | sym n2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_val _ _ _) (walkVal_sym _ _ _) (t1 := .val) (t2 := .sym) rfl rfl rfl]
          rfl
      | expr ys hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_val _ _ _) (walkVal_expr _ _ _) (t1 := .val) (t2 := .expr) rfl rfl rfl]
          rfl
      | consCell h2 t2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_val _ _ _) (walkVal_consCell _ _ _ _) (t1 := .val) (t2 := .cons) rfl rfl rfl]
          rfl
      | binder k2 hcEq hbv2 =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_val _ _ _) (walkVal_idx _ _ _) (t1 := .val) (t2 := .binder) rfl
            (by simp [atomTagOf, viewAtom, hbv2]) rfl]
          rfl
  | binder k1 haEq hbv1 =>
      cases viewAtomOf bv (walkVal bl hb c) with
      | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
      | other h _ => rw [unifyVal_other_right hb (walkVal_idempotent bl hb c) h]; rfl
      | binder k2 hcEq hbv2 =>
          dsimp only; conv_rhs => rw [haEq, hcEq, unifyVal_binder_binder _ _ hbv1 hbv2]
          by_cases h : k1 = k2 <;> simp [h, okSameOut, failOut]
      | var w hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb w (walkVal bl hb a) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.binder, by rw [haEq]; simp [atomTagOf, viewAtom, hbv1], by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.binder, by rw [haEq]; simp [atomTagOf, viewAtom, hbv1], by decide, by decide⟩]
            simp [h]
      | sym n2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_idx _ _ _) (walkVal_sym _ _ _) (t1 := .binder) (t2 := .sym)
            (by simp [atomTagOf, viewAtom, hbv1]) rfl rfl]
          rfl
      | val k2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_idx _ _ _) (walkVal_val _ _ _) (t1 := .binder) (t2 := .val)
            (by simp [atomTagOf, viewAtom, hbv1]) rfl rfl]
          rfl
      | expr ys hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_idx _ _ _) (walkVal_expr _ _ _) (t1 := .binder) (t2 := .expr)
            (by simp [atomTagOf, viewAtom, hbv1]) rfl rfl]
          rfl
      | consCell h2 t2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_idx _ _ _) (walkVal_consCell _ _ _ _) (t1 := .binder) (t2 := .cons)
            (by simp [atomTagOf, viewAtom, hbv1]) rfl rfl]
          rfl
  | var v haEq =>
      cases viewAtomOf bv (walkVal bl hb c) with
      | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
      | other h _ => rw [unifyVal_other_right hb (walkVal_idempotent bl hb c) h]; rfl
      | var w hcEq =>
          dsimp only; conv_rhs => rw [haEq, hcEq, unifyVal_var_var hb (walkVal_var_unbound hb haEq) (walkVal_var_unbound hb hcEq)]
          by_cases h : v = w <;> simp [h, okSameOut, bindVarOut]
      | sym n2 hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb v (walkVal bl hb c) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.sym, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.sym, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
      | val k2 hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb v (walkVal bl hb c) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.val, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.val, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
      | expr ys hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb v (walkVal bl hb c) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.expr, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.expr, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
      | consCell h2 t2 hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb v (walkVal bl hb c) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.cons, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.cons, by rw [hcEq]; rfl, by decide, by decide⟩]
            simp [h]
      | binder k2 hcEq hbv2 =>
          dsimp only
          by_cases h : occursVal bv bl hb v (walkVal bl hb c) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.binder, by rw [hcEq]; simp [atomTagOf, viewAtom, hbv2], by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [haEq, unifyVal_var_left hb (walkVal_var_unbound hb haEq) (walkVal_idempotent bl hb c)
              ⟨.binder, by rw [hcEq]; simp [atomTagOf, viewAtom, hbv2], by decide, by decide⟩]
            simp [h]
  | expr xs haEq =>
      cases viewAtomOf bv (walkVal bl hb c) with
      | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
      | other h _ => rw [unifyVal_other_right hb (walkVal_idempotent bl hb c) h]; rfl
      | expr ys hcEq =>
          dsimp only; conv_rhs => rw [haEq, hcEq, unifyVal_expr_expr]
          exact unifyAux_res_irrel bv _ _ rfl rfl
      | var w hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb w (walkVal bl hb a) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.expr, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.expr, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
      | sym n2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_expr _ _ _) (walkVal_sym _ _ _) (t1 := .expr) (t2 := .sym) rfl rfl rfl]
          rfl
      | val k2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_expr _ _ _) (walkVal_val _ _ _) (t1 := .expr) (t2 := .val) rfl rfl rfl]
          rfl
      | binder k2 hcEq hbv2 =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_expr _ _ _) (walkVal_idx _ _ _) (t1 := .expr) (t2 := .binder) rfl
            (by simp [atomTagOf, viewAtom, hbv2]) rfl]
          rfl
      | consCell h2 t2 hcEq =>
          dsimp only; conv_rhs => rw [haEq, hcEq]
          cases viewAtomsOf xs with
          | nil hnil =>
              dsimp only
              conv_rhs => rw [hnil, unifyVal_expr_cons_nil]
              rfl
          | other hvo _ =>
              conv_rhs => rw [unifyVal_expr_cons_other hb hvo]
              rfl
          | cons x xs' hcons =>
              dsimp only; conv_rhs => rw [hcons]
              cases h1 : unifyVal bv bl hb x h2 with
              | none =>
                  conv_rhs => rw [unifyVal_expr_cons_cons_none hb h1]
                  refine composeUnifyOut_res_eq_none (Eq.trans ?_ h1)
                  exact unifyAux_res_irrel bv _ _ rfl rfl
              | some bl1 =>
                  conv_rhs => rw [unifyVal_expr_cons_cons_some hb h1]
                  refine (composeUnifyOut_res_eq_some (Eq.trans ?_ h1)).trans (unifyAux_res_irrel bv _ _ rfl rfl)
                  exact unifyAux_res_irrel bv _ _ rfl rfl
  | consCell h1 t1 haEq =>
      cases viewAtomOf bv (walkVal bl hb c) with
      | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
      | other h _ => rw [unifyVal_other_right hb (walkVal_idempotent bl hb c) h]; rfl
      | consCell h2 t2 hcEq =>
          dsimp only; conv_rhs => rw [haEq, hcEq]
          cases h1' : unifyVal bv bl hb h1 h2 with
          | none =>
              conv_rhs => rw [unifyVal_cons_cons_none hb h1']
              refine composeUnifyOut_res_eq_none (Eq.trans ?_ h1')
              exact unifyAux_res_irrel bv _ _ rfl rfl
          | some bl1 =>
              conv_rhs => rw [unifyVal_cons_cons_some hb h1']
              refine (composeUnifyOut_res_eq_some (Eq.trans ?_ h1')).trans (unifyAux_res_irrel bv _ _ rfl rfl)
              exact unifyAux_res_irrel bv _ _ rfl rfl
      | var w hcEq =>
          dsimp only
          by_cases h : occursVal bv bl hb w (walkVal bl hb a) = true
          · simp only [h, dite_true, failOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.cons, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
          · simp only [h, bindVarOut]
            conv_rhs => rw [hcEq, unifyVal_var_right hb (walkVal_idempotent bl hb a) (walkVal_var_unbound hb hcEq)
              ⟨.cons, by rw [haEq]; rfl, by decide, by decide⟩]
            simp [h]
      | sym n2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_consCell _ _ _ _) (walkVal_sym _ _ _) (t1 := .cons) (t2 := .sym) rfl rfl rfl]
          rfl
      | val k2 hcEq =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_consCell _ _ _ _) (walkVal_val _ _ _) (t1 := .cons) (t2 := .val) rfl rfl rfl]
          rfl
      | binder k2 hcEq hbv2 =>
          conv_rhs => rw [haEq, hcEq, unifyVal_diff hb (walkVal_consCell _ _ _ _) (walkVal_idx _ _ _) (t1 := .cons) (t2 := .binder) rfl
            (by simp [atomTagOf, viewAtom, hbv2]) rfl]
          rfl
      | expr ys hcEq =>
          dsimp only; conv_rhs => rw [haEq, hcEq]
          cases viewAtomsOf ys with
          | nil hnil =>
              dsimp only
              conv_rhs => rw [hnil, unifyVal_cons_expr_nil]
              rfl
          | other hvo _ =>
              conv_rhs => rw [unifyVal_cons_expr_other hb hvo]
              rfl
          | cons y ys' hcons =>
              dsimp only; conv_rhs => rw [hcons]
              cases h1' : unifyVal bv bl hb h1 y with
              | none =>
                  conv_rhs => rw [unifyVal_cons_expr_cons_none hb h1']
                  refine composeUnifyOut_res_eq_none (Eq.trans ?_ h1')
                  exact unifyAux_res_irrel bv _ _ rfl rfl
              | some bl1 =>
                  conv_rhs => rw [unifyVal_cons_expr_cons_some hb h1']
                  refine (composeUnifyOut_res_eq_some (Eq.trans ?_ h1')).trans (unifyAux_res_irrel bv _ _ rfl rfl)
                  exact unifyAux_res_irrel bv _ _ rfl rfl

theorem unifyListVal_nil_nil (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    unifyListVal bv bl hb aNilT aNilT = some bl := by
  unfold unifyListVal; rw [unifyAux_eq]; unfold unifyAuxBody; rfl

theorem unifyListVal_nil_cons (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (y ys : Tree) :
    unifyListVal bv bl hb aNilT (aConsT y ys) = none := by
  unfold unifyListVal; rw [unifyAux_eq]; unfold unifyAuxBody; rfl

theorem unifyListVal_cons_nil (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (x xs : Tree) :
    unifyListVal bv bl hb (aConsT x xs) aNilT = none := by
  unfold unifyListVal; rw [unifyAux_eq]; unfold unifyAuxBody; rfl

theorem unifyListVal_cons_cons_none {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {x xs y ys : Tree} (h1 : unifyVal bv bl hb x y = none) :
    unifyListVal bv bl hb (aConsT x xs) (aConsT y ys) = none := by
  unfold unifyListVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only [viewAtomsOf_cons]
  refine composeUnifyOut_res_eq_none (Eq.trans ?_ h1)
  exact unifyAux_res_irrel bv _ _ rfl rfl

theorem unifyListVal_cons_cons_some {bv : Nat → Bool} {bl bl1 : List (Tree × Tree)} (hb : Acyclic bl)
    {x xs y ys : Tree} (h1 : unifyVal bv bl hb x y = some bl1) :
    unifyListVal bv bl hb (aConsT x xs) (aConsT y ys) =
      unifyListVal bv bl1 (unifyVal_acyclic hb h1) xs ys := by
  unfold unifyListVal; rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only [viewAtomsOf_cons]
  refine (composeUnifyOut_res_eq_some (Eq.trans ?_ h1)).trans (unifyAux_res_irrel bv _ _ rfl rfl)
  exact unifyAux_res_irrel bv _ _ rfl rfl

/-- Specification predicate for a single `UnifyOut` (keeps `unifyAux_spec` single-occurrence). -/
abbrev UnifyOutSpec (bv : Nat → Bool) {V : List Tree} (bl : List (Tree × Tree)) (task : UnifyTask)
    (o : UnifyOut V bl) : Prop :=
  (∀ bl' (h : o.res = some bl'),
    let hb' := o.acyclic bl' h
    SafeExt bv bl bl' hb' ∧
    match task with
    | .inl (a, c) =>
        (WFAtom bv a → WFAtom bv c → WFBindings bv bl → WFBindings bv bl') ∧
        derefAtomVal bl' hb' a = derefAtomVal bl' hb' c ∧
        ∀ ρ, Solves bv bl ρ → derefAtomWith ρ a = derefAtomWith ρ c → Solves bv bl' ρ
    | .inr (xs, ys) =>
        (WFAtoms bv xs → WFAtoms bv ys → WFBindings bv bl → WFBindings bv bl') ∧
        derefAtomsVal bl' hb' xs = derefAtomsVal bl' hb' ys ∧
        ∀ ρ, Solves bv bl ρ → derefAtomsWith ρ xs = derefAtomsWith ρ ys → Solves bv bl' ρ) ∧
  (o.res = none →
    match task with
    | .inl (a, c) =>
        WFAtom bv a → WFAtom bv c → WFBindings bv bl →
        ∀ ρ, Solves bv bl ρ → derefAtomWith ρ a ≠ derefAtomWith ρ c
    | .inr (xs, ys) =>
        WFAtoms bv xs → WFAtoms bv ys → WFBindings bv bl →
        ∀ ρ, Solves bv bl ρ → derefAtomsWith ρ xs ≠ derefAtomsWith ρ ys)

/-- Combined soundness, `WFBindings` preservation, universal MGU property, and failure completeness
for `unifyAux` (both `unify` and `unifyList`), proved in one Martelli–Montanari induction. -/
theorem unifyAux_spec (bv : Nat → Bool) (V : List Tree) (st : UnifyState V) :
    UnifyOutSpec bv st.bl st.task (unifyAux bv V st) := by
  induction st using (InvImage.wf (unifyStateMeasure (V := V)) wf_unifyRel).induction with
  | h st ih =>
      rcases st with ⟨bl, hb, hblV, task, htaskV⟩
      have hpair_spec : ∀ (a1 c1 a2 c2 : Tree)
          (h1V : ∀ u ∈ atomVars a1 ++ atomVars c1, u ∈ V)
          (h2V : ∀ u ∈ atomVars a2 ++ atomVars c2, u ∈ V)
          (hsz1 : derefSize bl hb a1 + derefSize bl hb c1 < taskSize bl hb task)
          (hsz2 : derefSize bl hb a2 + derefSize bl hb c2 < taskSize bl hb task),
          let st1 : UnifyState V := ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩
          let o1 := unifyAux bv V st1
          let k : ∀ bl1, o1.res = some bl1 → UnifyOut V bl1 := fun bl1 h1 =>
            unifyAux bv V ⟨bl1, o1.acyclic bl1 h1, o1.vars_sub bl1 h1, .inl (a2, c2), h2V⟩
          (∀ bl2 (h2 : (composeUnifyOut o1 k).res = some bl2),
            let hb2 := (composeUnifyOut o1 k).acyclic bl2 h2
            SafeExt bv bl bl2 hb2 ∧
            (WFAtom bv a1 → WFAtom bv c1 → WFAtom bv a2 → WFAtom bv c2 → WFBindings bv bl → WFBindings bv bl2) ∧
            derefAtomVal bl2 hb2 a1 = derefAtomVal bl2 hb2 c1 ∧
            derefAtomVal bl2 hb2 a2 = derefAtomVal bl2 hb2 c2 ∧
            ∀ ρ, Solves bv bl ρ → derefAtomWith ρ a1 = derefAtomWith ρ c1 →
              derefAtomWith ρ a2 = derefAtomWith ρ c2 → Solves bv bl2 ρ) ∧
          ((composeUnifyOut o1 k).res = none →
            WFAtom bv a1 → WFAtom bv c1 → WFAtom bv a2 → WFAtom bv c2 → WFBindings bv bl →
            ∀ ρ, Solves bv bl ρ → derefAtomWith ρ a1 = derefAtomWith ρ c1 → derefAtomWith ρ a2 ≠ derefAtomWith ρ c2) := by
        intro a1 c1 a2 c2 h1V h2V hsz1 hsz2
        have ih1 := ih ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩ (Prod.Lex.right _ hsz1)
        dsimp only at ih1
        refine ⟨fun bl2 h2 => ?_, fun hnone ha1 hc1 ha2 hc2 hwf ρ hsol heq1 => ?_⟩
        · obtain ⟨bl1, h1, h2'⟩ := composeUnifyOut_res_some h2
          have hb1 := (unifyAux bv V ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩).acyclic bl1 h1
          have hlt2 : InvImage unifyRel unifyStateMeasure
              ⟨bl1, hb1, (unifyAux bv V ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩).vars_sub bl1 h1, .inl (a2, c2), h2V⟩
              ⟨bl, hb, hblV, task, htaskV⟩ := by
            rcases (unifyAux bv V ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩).unbound_le bl1 h1 with heq | hlt
            · exact unifyMeasure_right heq hsz2
            · exact Prod.Lex.left _ _ hlt
          have ih2 := ih _ hlt2
          dsimp only at ih2
          obtain ⟨hse1, hwf1, heq1, hmgu1⟩ := ih1.1 bl1 h1
          obtain ⟨hse2, hwf2, heq2, hmgu2⟩ := ih2.1 bl2 h2'
          refine ⟨safeExt_trans hse1 hse2,
            fun ha1 hc1 ha2 hc2 hwf => hwf2 ha2 hc2 (hwf1 ha1 hc1 hwf), ?_, heq2,
            fun ρ hsol h1' h2' => hmgu2 ρ (hmgu1 ρ hsol h1') h2'⟩
          rw [← derefAtomVal_extends hb1 _ hse2.1 a1, ← derefAtomVal_extends hb1 _ hse2.1 c1, heq1]
        · rcases composeUnifyOut_res_none hnone with h1 | ⟨bl1, h1, hnone2⟩
          · exact absurd heq1 (ih1.2 h1 ha1 hc1 hwf ρ hsol)
          · have hb1 := (unifyAux bv V ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩).acyclic bl1 h1
            have hlt2 : InvImage unifyRel unifyStateMeasure
                ⟨bl1, hb1, (unifyAux bv V ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩).vars_sub bl1 h1, .inl (a2, c2), h2V⟩
                ⟨bl, hb, hblV, task, htaskV⟩ := by
              rcases (unifyAux bv V ⟨bl, hb, hblV, .inl (a1, c1), h1V⟩).unbound_le bl1 h1 with heq | hlt
              · exact unifyMeasure_right heq hsz2
              · exact Prod.Lex.left _ _ hlt
            have ih2 := ih _ hlt2
            dsimp only at ih2
            obtain ⟨_, hwf1, _, hmgu1⟩ := ih1.1 bl1 h1
            exact ih2.2 hnone2 ha2 hc2 (hwf1 ha1 hc1 hwf) ρ (hmgu1 ρ hsol heq1)
      cases task with
      | inr p =>
          rcases p with ⟨xs, ys⟩
          rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
          cases viewAtomsOf xs <;> cases viewAtomsOf ys <;> dsimp only
          · rename_i hxsEq hysEq
            refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩
            cases h
            refine ⟨safeExt_refl bv bl hb, fun _ _ hwf => hwf, ?_, fun _ hs _ => hs⟩
            have hb0 : Acyclic bl := hb
            change derefAtomsVal bl hb0 xs = derefAtomsVal bl hb0 ys
            rw [hxsEq, hysEq]
          · rename_i hxsEq y ys' hysEq
            exact ⟨fun _ h => (by cases h), fun _ _ _ _ ρ _ heq => by rw [hxsEq, hysEq] at heq; simp at heq⟩
          · rename_i _ hnot
            exact ⟨fun _ h => (by cases h), fun _ _ hwf _ _ _ => (hnot hwf).elim⟩
          · rename_i x xs' hxsEq hysEq
            exact ⟨fun _ h => (by cases h), fun _ _ _ _ ρ _ heq => by rw [hxsEq, hysEq] at heq; simp at heq⟩
          · rename_i x xs' hxsEq y ys' hysEq
            have hxyV : ∀ u ∈ atomVars x ++ atomVars y, u ∈ V := fun u hu =>
              htaskV u (by rw [hxsEq, hysEq]; simp only [taskVars, atomsVars_cons, List.mem_append] at hu ⊢; tauto)
            have hxsysV : ∀ u ∈ atomsVars xs' ++ atomsVars ys', u ∈ V := fun u hu =>
              htaskV u (by rw [hxsEq, hysEq]; simp only [taskVars, atomsVars_cons, List.mem_append] at hu ⊢; tauto)
            have hsz1 : derefSize bl hb x + derefSize bl hb y < taskSize bl hb (.inr (xs, ys)) := by
              rw [hxsEq, hysEq]; simp only [taskSize, derefListSize_cons]; omega
            have hsz2 : derefListSize bl hb xs' + derefListSize bl hb ys' < taskSize bl hb (.inr (xs, ys)) := by
              rw [hxsEq, hysEq]; simp only [taskSize, derefListSize_cons]; omega
            have ih1 := ih ⟨bl, hb, hblV, .inl (x, y), hxyV⟩ (Prod.Lex.right _ hsz1)
            dsimp only at ih1
            constructor
            · intro bl2 h2
              obtain ⟨bl1, h1, h2'⟩ := composeUnifyOut_res_some h2
              have hb1 := (unifyAux bv V ⟨bl, hb, hblV, .inl (x, y), hxyV⟩).acyclic bl1 h1
              have hlt2 : InvImage unifyRel unifyStateMeasure
                  ⟨bl1, hb1, (unifyAux bv V ⟨bl, hb, hblV, .inl (x, y), hxyV⟩).vars_sub bl1 h1, .inr (xs', ys'), hxsysV⟩
                  ⟨bl, hb, hblV, .inr (xs, ys), htaskV⟩ := by
                rcases (unifyAux bv V ⟨bl, hb, hblV, .inl (x, y), hxyV⟩).unbound_le bl1 h1 with heq | hlt
                · exact unifyMeasure_right heq hsz2
                · exact Prod.Lex.left _ _ hlt
              have ih2 := ih _ hlt2
              dsimp only at ih2
              obtain ⟨hse1, hwf1, heq1, hmgu1⟩ := ih1.1 bl1 h1
              obtain ⟨hse2, hwf2, heq2, hmgu2⟩ := ih2.1 bl2 h2'
              refine ⟨safeExt_trans hse1 hse2, fun hx hy hwf => ?_, ?_, fun ρ hsol heq => ?_⟩
              · rw [hxsEq] at hx; rw [hysEq] at hy
                cases hx with | cons hwx hwxs => cases hy with | cons hwy hwys =>
                exact hwf2 hwxs hwys (hwf1 hwx hwy hwf)
              · have hb2 : Acyclic bl2 := (unifyAux bv V _).acyclic bl2 h2'
                change derefAtomsVal bl2 hb2 xs = derefAtomsVal bl2 hb2 ys
                rw [hxsEq, hysEq]; simp only [derefAtomsVal_cons]
                refine congrArg₂ aConsT ?_ heq2
                rw [← derefAtomVal_extends hb1 hb2 hse2.1 x, ← derefAtomVal_extends hb1 hb2 hse2.1 y, heq1]
              · rw [hxsEq, hysEq] at heq
                simp only [derefAtomsWith_cons, SignatureIndexedABT.Term.node.injEq,
                  Fields.cons.injEq, true_and, and_true] at heq
                exact hmgu2 ρ (hmgu1 ρ hsol heq.1) heq.2
            · intro hnone hx hy hwf ρ hsol heq
              rw [hxsEq] at hx; rw [hysEq] at hy; rw [hxsEq, hysEq] at heq
              cases hx with | cons hwx hwxs => cases hy with | cons hwy hwys =>
              simp only [derefAtomsWith_cons, SignatureIndexedABT.Term.node.injEq,
                Fields.cons.injEq, true_and, and_true] at heq
              rcases composeUnifyOut_res_none hnone with h1 | ⟨bl1, h1, hnone2⟩
              · exact ih1.2 h1 hwx hwy hwf ρ hsol heq.1
              · have hb1 := (unifyAux bv V ⟨bl, hb, hblV, .inl (x, y), hxyV⟩).acyclic bl1 h1
                have hlt2 : InvImage unifyRel unifyStateMeasure
                    ⟨bl1, hb1, (unifyAux bv V ⟨bl, hb, hblV, .inl (x, y), hxyV⟩).vars_sub bl1 h1, .inr (xs', ys'), hxsysV⟩
                    ⟨bl, hb, hblV, .inr (xs, ys), htaskV⟩ := by
                  rcases (unifyAux bv V ⟨bl, hb, hblV, .inl (x, y), hxyV⟩).unbound_le bl1 h1 with heq | hlt
                  · exact unifyMeasure_right heq hsz2
                  · exact Prod.Lex.left _ _ hlt
                have ih2 := ih _ hlt2
                dsimp only at ih2
                obtain ⟨_, hwf1, _, hmgu1⟩ := ih1.1 bl1 h1
                exact ih2.2 hnone2 hwxs hwys (hwf1 hwx hwy hwf) ρ (hmgu1 ρ hsol heq.1) heq.2
          · rename_i _ hnot
            exact ⟨fun _ h => (by cases h), fun _ _ hwf _ _ _ => (hnot hwf).elim⟩
          · rename_i _ hnot _
            exact ⟨fun _ h => (by cases h), fun _ hwf _ _ _ _ => (hnot hwf).elim⟩
          · rename_i _ hnot _ _ _
            exact ⟨fun _ h => (by cases h), fun _ hwf _ _ _ _ => (hnot hwf).elim⟩
          · rename_i _ hnot _ _
            exact ⟨fun _ h => (by cases h), fun _ hwf _ _ _ _ => (hnot hwf).elim⟩
      | inl p =>
          rcases p with ⟨a, c⟩
          rw [unifyAux_eq]; unfold unifyAuxBody; dsimp only
          have hwalk_deref : ∀ {bl' : List (Tree × Tree)} (hb' : Acyclic bl') (hext : Extends bl bl') (u : Tree),
              derefAtomVal bl' hb' (walkVal bl hb u) = derefAtomVal bl' hb' u := fun hb' hext u => by
            rw [← derefAtomVal_extends hb hb' hext (walkVal bl hb u), derefAtomVal_walkVal,
                derefAtomVal_extends hb hb' hext u]
          have hwalk_sol : ∀ {ρ : Tree → Tree} (hsol : Solves bv bl ρ) (u : Tree),
              derefAtomWith ρ (walkVal bl hb u) = derefAtomWith ρ u := fun hsol u => by
            rw [← solves_derefAtomVal hb hsol (walkVal bl hb u), derefAtomVal_walkVal,
                solves_derefAtomVal hb hsol u]
          have hbind_left : ∀ {v : Tree} (haEq : walkVal bl hb a = varT v)
              (hnot_aLit : ∀ a', walkVal bl hb c ≠ aLitT a') (hne_var : ∀ w, walkVal bl hb c ≠ varT w)
              (hvV : v ∈ V) (hc1V : ∀ u ∈ atomVars (walkVal bl hb c), u ∈ V),
              UnifyOutSpec bv bl (.inl (a, c))
                (if hocc : occursVal bv bl hb v (walkVal bl hb c) then failOut bl
                 else bindVarOut bv bl hb hblV v (walkVal bl hb c) hvV hc1V (walkVal_var_unbound hb haEq)
                   (Bool.eq_false_iff.mpr hocc)) := by
            intro v haEq hnot_aLit hne_var hvV hc1V
            by_cases hocc : occursVal bv bl hb v (walkVal bl hb c) = true
            · simp only [hocc, dite_true]
              refine ⟨fun _ h => (by cases h), fun _ _ _ _ ρ hsol heq => ?_⟩
              rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, derefAtomWith_var] at heq
              exact not_solves_of_occurs hb hsol (walkVal_var_unbound hb haEq) hnot_aLit hne_var hocc heq
            · simp only [hocc]
              refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩
              cases h
              have hnone := walkVal_var_unbound hb haEq
              have hoccF : occursVal bv bl hb v (walkVal bl hb c) = false := Bool.eq_false_iff.mpr hocc
              have hb' := acyclic_cons_of_not_occurs hb hnone hoccF
              refine ⟨safeExt_cons hb hnone hoccF hb', ?_, ?_, ?_⟩
              · intro _ hc hwf q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact walkVal_wfAtom hb hwf hc
                · exact hwf q hq'
              · rw [← hwalk_deref hb' (extends_cons_of_none hnone) a, haEq,
                    ← hwalk_deref hb' (extends_cons_of_none hnone) c]
                exact derefAtomVal_var_some hb' (by simp [lookupList])
              · intro ρ hsol heq
                rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, derefAtomWith_var] at heq
                exact solves_cons hsol hnone heq
          have hbind_right : ∀ {w : Tree} (hcEq : walkVal bl hb c = varT w)
              (hnot_aLit : ∀ a', walkVal bl hb a ≠ aLitT a') (hne_var : ∀ v, walkVal bl hb a ≠ varT v)
              (hwV : w ∈ V) (ha1V : ∀ u ∈ atomVars (walkVal bl hb a), u ∈ V),
              UnifyOutSpec bv bl (.inl (a, c))
                (if hocc : occursVal bv bl hb w (walkVal bl hb a) then failOut bl
                 else bindVarOut bv bl hb hblV w (walkVal bl hb a) hwV ha1V (walkVal_var_unbound hb hcEq)
                   (Bool.eq_false_iff.mpr hocc)) := by
            intro w hcEq hnot_aLit hne_var hwV ha1V
            by_cases hocc : occursVal bv bl hb w (walkVal bl hb a) = true
            · simp only [hocc, dite_true]
              refine ⟨fun _ h => (by cases h), fun _ _ _ _ ρ hsol heq => ?_⟩
              rw [← hwalk_sol hsol a, ← hwalk_sol hsol c, hcEq, derefAtomWith_var] at heq
              exact not_solves_of_occurs hb hsol (walkVal_var_unbound hb hcEq) hnot_aLit hne_var hocc heq.symm
            · simp only [hocc]
              refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩
              cases h
              have hnone := walkVal_var_unbound hb hcEq
              have hoccF : occursVal bv bl hb w (walkVal bl hb a) = false := Bool.eq_false_iff.mpr hocc
              have hb' := acyclic_cons_of_not_occurs hb hnone hoccF
              refine ⟨safeExt_cons hb hnone hoccF hb', ?_, ?_, ?_⟩
              · intro ha _ hwf q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact walkVal_wfAtom hb hwf ha
                · exact hwf q hq'
              · rw [← hwalk_deref hb' (extends_cons_of_none hnone) a,
                    ← hwalk_deref hb' (extends_cons_of_none hnone) c, hcEq]
                exact (derefAtomVal_var_some hb' (by simp [lookupList])).symm
              · intro ρ hsol heq
                rw [← hwalk_sol hsol a, ← hwalk_sol hsol c, hcEq, derefAtomWith_var] at heq
                exact solves_cons hsol hnone heq.symm
          have hfail_clash : ∀ {u1 u2 : Tree},
              (∀ ρ, Solves bv bl ρ → derefAtomWith ρ u1 ≠ derefAtomWith ρ u2) →
              walkVal bl hb a = u1 → walkVal bl hb c = u2 →
              UnifyOutSpec bv bl (.inl (a, c)) (failOut (V := V) bl) := by
            intro u1 u2 hne haEq hcEq
            refine ⟨fun _ h => (by cases h), fun _ _ _ _ ρ hsol heq => ?_⟩
            rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq] at heq
            exact hne ρ hsol heq
          cases viewAtomOf bv (walkVal bl hb a) with
          | aLit u haEq => exact (walkVal_not_aLit bl hb a u haEq).elim
          | other _ hnot =>
              cases viewAtomOf bv (walkVal bl hb c) <;> dsimp only
              all_goals exact ⟨fun _ h => (by cases h), fun _ ha _ hwf _ _ => (hnot (walkVal_wfAtom hb hwf ha)).elim⟩
          | sym n1 haEq =>
              cases viewAtomOf bv (walkVal bl hb c) with
              | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
              | other _ hnot => exact ⟨fun _ h => (by cases h), fun _ _ hc hwf _ _ => (hnot (walkVal_wfAtom hb hwf hc)).elim⟩
              | sym n2 hcEq =>
                  dsimp only
                  by_cases he : n1 = n2
                  · subst he; simp only [ite_true]
                    refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩; cases h
                    refine ⟨safeExt_refl bv bl hb, fun _ _ hwf => hwf, ?_, fun _ hs _ => hs⟩
                    rw [← derefAtomVal_walkVal bl hb a, ← derefAtomVal_walkVal bl hb c, haEq, hcEq]
                  · simp only [he, ite_false]
                    exact hfail_clash (fun ρ _ heq => by
                      simp only [derefAtomWith_sym, SignatureIndexedABT.Term.node.injEq,
                        Fields.cons.injEq, true_and, and_true] at heq; exact he heq) haEq hcEq
              | var w hcEq =>
                  dsimp only
                  exact hbind_right hcEq (by rw [haEq]; intro _ h; cases h) (by rw [haEq]; intro _ h; cases h) _ _
              | val _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_sym, derefAtomWith_val] at heq; cases heq) haEq hcEq
              | expr _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_sym, derefAtomWith_expr] at heq; cases heq) haEq hcEq
              | binder _ hcEq _ =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_sym, derefAtomWith_idx] at heq; cases heq) haEq hcEq
              | consCell _ _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_sym, derefAtomWith_consCell] at heq; exact mkConsT_ne_sym _ _ _ heq.symm) haEq hcEq
          | val k1 haEq =>
              cases viewAtomOf bv (walkVal bl hb c) with
              | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
              | other _ hnot => exact ⟨fun _ h => (by cases h), fun _ _ hc hwf _ _ => (hnot (walkVal_wfAtom hb hwf hc)).elim⟩
              | val k2 hcEq =>
                  dsimp only
                  by_cases he : k1 = k2
                  · subst he; simp only [ite_true]
                    refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩; cases h
                    refine ⟨safeExt_refl bv bl hb, fun _ _ hwf => hwf, ?_, fun _ hs _ => hs⟩
                    rw [← derefAtomVal_walkVal bl hb a, ← derefAtomVal_walkVal bl hb c, haEq, hcEq]
                  · simp only [he, ite_false]
                    exact hfail_clash (fun ρ _ heq => by
                      simp only [derefAtomWith_val, SignatureIndexedABT.Term.node.injEq,
                        Fields.cons.injEq, true_and, and_true] at heq; exact he heq) haEq hcEq
              | var w hcEq =>
                  dsimp only
                  exact hbind_right hcEq (by rw [haEq]; intro _ h; cases h) (by rw [haEq]; intro _ h; cases h) _ _
              | sym _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_val, derefAtomWith_sym] at heq; cases heq) haEq hcEq
              | expr _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_val, derefAtomWith_expr] at heq; cases heq) haEq hcEq
              | binder _ hcEq _ =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_val, derefAtomWith_idx] at heq; cases heq) haEq hcEq
              | consCell _ _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_val, derefAtomWith_consCell] at heq; exact mkConsT_ne_val _ _ _ heq.symm) haEq hcEq
          | binder k1 haEq _ =>
              cases viewAtomOf bv (walkVal bl hb c) with
              | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
              | other _ hnot => exact ⟨fun _ h => (by cases h), fun _ _ hc hwf _ _ => (hnot (walkVal_wfAtom hb hwf hc)).elim⟩
              | binder k2 hcEq _ =>
                  dsimp only
                  by_cases he : k1 = k2
                  · subst he; simp only [ite_true]
                    refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩; cases h
                    refine ⟨safeExt_refl bv bl hb, fun _ _ hwf => hwf, ?_, fun _ hs _ => hs⟩
                    rw [← derefAtomVal_walkVal bl hb a, ← derefAtomVal_walkVal bl hb c, haEq, hcEq]
                  · simp only [he, ite_false]
                    exact hfail_clash (fun _ _ heq => by
                      simp only [derefAtomWith_idx, SignatureIndexedABT.Term.idx.injEq] at heq; exact he heq) haEq hcEq
              | var w hcEq =>
                  dsimp only
                  exact hbind_right hcEq (by rw [haEq]; intro _ h; cases h) (by rw [haEq]; intro _ h; cases h) _ _
              | sym _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_idx, derefAtomWith_sym] at heq; cases heq) haEq hcEq
              | val _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_idx, derefAtomWith_val] at heq; cases heq) haEq hcEq
              | expr _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_idx, derefAtomWith_expr] at heq; cases heq) haEq hcEq
              | consCell _ _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_idx, derefAtomWith_consCell] at heq; exact mkConsT_ne_idx _ _ _ heq.symm) haEq hcEq
          | var v haEq =>
              cases viewAtomOf bv (walkVal bl hb c) with
              | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
              | other _ hnot => exact ⟨fun _ h => (by cases h), fun _ _ hc hwf _ _ => (hnot (walkVal_wfAtom hb hwf hc)).elim⟩
              | var w hcEq =>
                  dsimp only
                  by_cases hvw : v = w
                  · subst hvw; simp only [dite_true]
                    refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩; cases h
                    refine ⟨safeExt_refl bv bl hb, fun _ _ hwf => hwf, ?_, fun _ hs _ => hs⟩
                    rw [← derefAtomVal_walkVal bl hb a, ← derefAtomVal_walkVal bl hb c, haEq, hcEq]
                  · simp only [hvw]
                    refine ⟨fun bl' h => ?_, fun h => (by cases h)⟩; cases h
                    have hnv := walkVal_var_unbound hb haEq
                    have hnw := walkVal_var_unbound hb hcEq
                    have hoccF := occursVal_var_diff (bv := bv) hb (Ne.symm hvw) hnw
                    have hb' := acyclic_cons_of_not_occurs hb hnv hoccF
                    refine ⟨safeExt_cons hb hnv hoccF hb', ?_, ?_, ?_⟩
                    · intro _ _ hwf q hq
                      rcases List.mem_cons.mp hq with rfl | hq'
                      · exact .var w
                      · exact hwf q hq'
                    · have hb' : Acyclic ((v, varT w) :: bl) := acyclic_cons_of_not_occurs hb hnv hoccF
                      change derefAtomVal ((v, varT w) :: bl) hb' a = derefAtomVal ((v, varT w) :: bl) hb' c
                      rw [← hwalk_deref hb' (extends_cons_of_none hnv) a, haEq,
                          ← hwalk_deref hb' (extends_cons_of_none hnv) c, hcEq]
                      exact derefAtomVal_var_some hb' (by simp [lookupList])
                    · intro ρ hsol heq
                      rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq, derefAtomWith_var] at heq
                      exact solves_cons hsol hnv heq
              | sym _ hcEq => dsimp only; exact hbind_left haEq (by rw [hcEq]; intro _ h; cases h) (by rw [hcEq]; intro _ h; cases h) _ _
              | val _ hcEq => dsimp only; exact hbind_left haEq (by rw [hcEq]; intro _ h; cases h) (by rw [hcEq]; intro _ h; cases h) _ _
              | expr _ hcEq => dsimp only; exact hbind_left haEq (by rw [hcEq]; intro _ h; cases h) (by rw [hcEq]; intro _ h; cases h) _ _
              | consCell _ _ hcEq => dsimp only; exact hbind_left haEq (by rw [hcEq]; intro _ h; cases h) (by rw [hcEq]; intro _ h; cases h) _ _
              | binder _ hcEq _ => dsimp only; exact hbind_left haEq (by rw [hcEq]; intro _ h; cases h) (by rw [hcEq]; intro _ h; cases h) _ _
          | expr xs haEq =>
              cases viewAtomOf bv (walkVal bl hb c) with
              | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
              | other _ hnot => exact ⟨fun _ h => (by cases h), fun _ _ hc hwf _ _ => (hnot (walkVal_wfAtom hb hwf hc)).elim⟩
              | var w hcEq => dsimp only; exact hbind_right hcEq (by rw [haEq]; intro _ h; cases h) (by rw [haEq]; intro _ h; cases h) _ _
              | sym _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_expr, derefAtomWith_sym] at heq; cases heq) haEq hcEq
              | val _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_expr, derefAtomWith_val] at heq; cases heq) haEq hcEq
              | binder _ hcEq _ =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_expr, derefAtomWith_idx] at heq; cases heq) haEq hcEq
              | expr ys hcEq =>
                  dsimp only
                  have hxyV : ∀ u ∈ atomsVars xs ++ atomsVars ys, u ∈ V := fun u hu => by
                    rcases List.mem_append.mp hu with hx | hy
                    · rcases walkVal_vars_sub hb (by rw [haEq, atomVars_expr]; exact hx) with ha | hb'
                      · exact htaskV u (List.mem_append_left _ ha)
                      · exact hblV u hb'
                    · rcases walkVal_vars_sub hb (by rw [hcEq, atomVars_expr]; exact hy) with hc | hb'
                      · exact htaskV u (List.mem_append_right _ hc)
                      · exact hblV u hb'
                  have hsz : derefListSize bl hb xs + derefListSize bl hb ys < taskSize bl hb (.inl (a, c)) := by
                    simp only [taskSize, ← derefSize_walkVal bl hb a, ← derefSize_walkVal bl hb c,
                      haEq, hcEq, derefSize_expr]; omega
                  have ih1 := ih ⟨bl, hb, hblV, .inr (xs, ys), hxyV⟩ (Prod.Lex.right _ hsz)
                  dsimp only at ih1
                  refine ⟨fun bl' h => ?_, fun hnone ha hc hwf ρ hsol heq => ?_⟩
                  · obtain ⟨hse, hwf', heq, hmgu⟩ := ih1.1 bl' h
                    refine ⟨hse, fun ha hc hwf => ?_, ?_, fun ρ hsol heq' => ?_⟩
                    · have hwa := haEq ▸ walkVal_wfAtom hb hwf ha
                      have hwc := hcEq ▸ walkVal_wfAtom hb hwf hc
                      cases hwa with | expr hxs => cases hwc with | expr hys => exact hwf' hxs hys hwf
                    · have hb' : Acyclic bl' := (unifyAux bv V _).acyclic bl' h
                      change derefAtomVal bl' hb' a = derefAtomVal bl' hb' c
                      rw [← hwalk_deref hb' hse.1 a, haEq, ← hwalk_deref hb' hse.1 c, hcEq,
                          derefAtomVal_expr, derefAtomVal_expr, heq]
                    · rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq,
                          derefAtomWith_expr, derefAtomWith_expr] at heq'
                      simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at heq'
                      exact hmgu ρ hsol heq'
                  · have hwa := haEq ▸ walkVal_wfAtom hb hwf ha
                    have hwc := hcEq ▸ walkVal_wfAtom hb hwf hc
                    cases hwa with | expr hxs => cases hwc with | expr hys =>
                    rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq,
                        derefAtomWith_expr, derefAtomWith_expr] at heq
                    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at heq
                    exact ih1.2 hnone hxs hys hwf ρ hsol heq
              | consCell h2 t2 hcEq =>
                  dsimp only
                  cases viewAtomsOf xs with
                  | nil hxsEq =>
                      dsimp only
                      exact hfail_clash (fun _ _ heq => by
                        rw [hxsEq, derefAtomWith_expr, derefAtomsWith_nil, derefAtomWith_consCell] at heq
                        exact mkConsT_ne_expr_nil _ _ heq.symm) haEq hcEq
                  | other _ hnot =>
                      dsimp only
                      refine ⟨fun _ h => (by cases h), fun _ ha _ hwf _ _ => ?_⟩
                      have hwa := haEq ▸ walkVal_wfAtom hb hwf ha
                      cases hwa with | expr hwxs => exact (hnot hwxs).elim
                  | cons x xs' hxsEq =>
                      dsimp only
                      have hhV : ∀ u ∈ atomVars x ++ atomVars h2, u ∈ V := fun u hu => by
                        rcases List.mem_append.mp hu with h | h
                        · rcases walkVal_vars_sub hb (by rw [haEq, hxsEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_left _ h) with ha | hb'
                          · exact htaskV u (List.mem_append_left _ ha)
                          · exact hblV u hb'
                        · rcases walkVal_vars_sub hb (by rw [hcEq, atomVars_consCell]; exact List.mem_append_left _ h) with hc | hb'
                          · exact htaskV u (List.mem_append_right _ hc)
                          · exact hblV u hb'
                      have htV : ∀ u ∈ atomVars (exprT xs') ++ atomVars t2, u ∈ V := fun u hu => by
                        rcases List.mem_append.mp hu with h | h
                        · rw [atomVars_expr] at h
                          rcases walkVal_vars_sub hb (by rw [haEq, hxsEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_right _ h) with ha | hb'
                          · exact htaskV u (List.mem_append_left _ ha)
                          · exact hblV u hb'
                        · rcases walkVal_vars_sub hb (by rw [hcEq, atomVars_consCell]; exact List.mem_append_right _ h) with hc | hb'
                          · exact htaskV u (List.mem_append_right _ hc)
                          · exact hblV u hb'
                      have hsz1 : derefSize bl hb x + derefSize bl hb h2 < taskSize bl hb (.inl (a, c)) := by
                        simp only [taskSize, ← derefSize_walkVal bl hb a, ← derefSize_walkVal bl hb c,
                          haEq, hxsEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega
                      have hsz2 : derefSize bl hb (exprT xs') + derefSize bl hb t2 < taskSize bl hb (.inl (a, c)) := by
                        simp only [taskSize, ← derefSize_walkVal bl hb a, ← derefSize_walkVal bl hb c,
                          haEq, hxsEq, hcEq, derefSize_consCell, derefSize_expr, derefListSize_cons]
                        have := atomSize_pos (derefAtomVal bl hb x)
                        have := atomSize_pos (derefAtomVal bl hb h2)
                        omega
                      have hps := hpair_spec x h2 (exprT xs') t2 hhV htV hsz1 hsz2
                      refine ⟨fun bl2 h2' => ?_, fun hnone ha hc hwf ρ hsol heq => ?_⟩
                      · obtain ⟨hse, hwf', heq1, heq2, hmgu⟩ := hps.1 bl2 h2'
                        refine ⟨hse, fun ha hc hwf => ?_, ?_, fun ρ hsol heq => ?_⟩
                        · have hwa := (haEq.trans (congrArg exprT hxsEq)) ▸ walkVal_wfAtom hb hwf ha
                          have hwc := hcEq ▸ walkVal_wfAtom hb hwf hc
                          cases hwa with | expr hxs'' => cases hxs'' with | cons hx hwxs' =>
                          cases hwc with | consCell hh2 ht2 => exact hwf' hx hh2 (.expr hwxs') ht2 hwf
                        · have hb2 : Acyclic bl2 := (composeUnifyOut _ _).acyclic bl2 h2'
                          change derefAtomVal bl2 hb2 a = derefAtomVal bl2 hb2 c
                          rw [← hwalk_deref hb2 hse.1 a, haEq, hxsEq, ← hwalk_deref hb2 hse.1 c, hcEq,
                              derefAtomVal_consCell, derefAtomVal_expr, derefAtomsVal_cons, heq1, ← heq2,
                              derefAtomVal_expr]; rfl
                        · rw [← hwalk_sol hsol a, haEq, hxsEq, ← hwalk_sol hsol c, hcEq,
                              derefAtomWith_expr, derefAtomsWith_cons, derefAtomWith_consCell] at heq
                          obtain ⟨hh, ht⟩ := mkConsT_eq_expr_cons_iff.mp heq.symm
                          exact hmgu ρ hsol hh.symm (by simpa using ht.symm)
                      · have hwa := (haEq.trans (congrArg exprT hxsEq)) ▸ walkVal_wfAtom hb hwf ha
                        have hwc := hcEq ▸ walkVal_wfAtom hb hwf hc
                        cases hwa with | expr hxs'' => cases hxs'' with | cons hx hwxs' =>
                        cases hwc with | consCell hh2 ht2 =>
                        rw [← hwalk_sol hsol a, haEq, hxsEq, ← hwalk_sol hsol c, hcEq,
                            derefAtomWith_expr, derefAtomsWith_cons, derefAtomWith_consCell] at heq
                        obtain ⟨hh, ht⟩ := mkConsT_eq_expr_cons_iff.mp heq.symm
                        exact hps.2 hnone hx hh2 (.expr hwxs') ht2 hwf ρ hsol hh.symm (by simpa using ht.symm)
          | consCell h1 t1 haEq =>
              cases viewAtomOf bv (walkVal bl hb c) with
              | aLit u hcEq => exact (walkVal_not_aLit bl hb c u hcEq).elim
              | other _ hnot => exact ⟨fun _ h => (by cases h), fun _ _ hc hwf _ _ => (hnot (walkVal_wfAtom hb hwf hc)).elim⟩
              | var w hcEq => dsimp only; exact hbind_right hcEq (by rw [haEq]; intro _ h; cases h) (by rw [haEq]; intro _ h; cases h) _ _
              | sym _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_consCell, derefAtomWith_sym] at heq; exact mkConsT_ne_sym _ _ _ heq) haEq hcEq
              | val _ hcEq =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_consCell, derefAtomWith_val] at heq; exact mkConsT_ne_val _ _ _ heq) haEq hcEq
              | binder _ hcEq _ =>
                  exact hfail_clash (fun _ _ heq => by simp only [derefAtomWith_consCell, derefAtomWith_idx] at heq; exact mkConsT_ne_idx _ _ _ heq) haEq hcEq
              | consCell h2 t2 hcEq =>
                  dsimp only
                  have hhV : ∀ u ∈ atomVars h1 ++ atomVars h2, u ∈ V := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · rcases walkVal_vars_sub hb (by rw [haEq, atomVars_consCell]; exact List.mem_append_left _ h) with ha | hb'
                      · exact htaskV u (List.mem_append_left _ ha)
                      · exact hblV u hb'
                    · rcases walkVal_vars_sub hb (by rw [hcEq, atomVars_consCell]; exact List.mem_append_left _ h) with hc | hb'
                      · exact htaskV u (List.mem_append_right _ hc)
                      · exact hblV u hb'
                  have htV : ∀ u ∈ atomVars t1 ++ atomVars t2, u ∈ V := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · rcases walkVal_vars_sub hb (by rw [haEq, atomVars_consCell]; exact List.mem_append_right _ h) with ha | hb'
                      · exact htaskV u (List.mem_append_left _ ha)
                      · exact hblV u hb'
                    · rcases walkVal_vars_sub hb (by rw [hcEq, atomVars_consCell]; exact List.mem_append_right _ h) with hc | hb'
                      · exact htaskV u (List.mem_append_right _ hc)
                      · exact hblV u hb'
                  have hsz1 : derefSize bl hb h1 + derefSize bl hb h2 < taskSize bl hb (.inl (a, c)) := by
                    simp only [taskSize, ← derefSize_walkVal bl hb a, ← derefSize_walkVal bl hb c,
                      haEq, hcEq, derefSize_consCell]; omega
                  have hsz2 : derefSize bl hb t1 + derefSize bl hb t2 < taskSize bl hb (.inl (a, c)) := by
                    simp only [taskSize, ← derefSize_walkVal bl hb a, ← derefSize_walkVal bl hb c,
                      haEq, hcEq, derefSize_consCell]; omega
                  have hps := hpair_spec h1 h2 t1 t2 hhV htV hsz1 hsz2
                  refine ⟨fun bl2 h2 => ?_, fun hnone ha hc hwf ρ hsol heq => ?_⟩
                  · obtain ⟨hse, hwf', heq1, heq2, hmgu⟩ := hps.1 bl2 h2
                    refine ⟨hse, fun ha hc hwf => ?_, ?_, fun ρ hsol heq => ?_⟩
                    · have hwa := haEq ▸ walkVal_wfAtom hb hwf ha
                      have hwc := hcEq ▸ walkVal_wfAtom hb hwf hc
                      cases hwa with | consCell hh1 ht1 => cases hwc with | consCell hh2 ht2 =>
                      exact hwf' hh1 hh2 ht1 ht2 hwf
                    · have hb2 : Acyclic bl2 := (composeUnifyOut _ _).acyclic bl2 h2
                      change derefAtomVal bl2 hb2 a = derefAtomVal bl2 hb2 c
                      rw [← hwalk_deref hb2 hse.1 a, haEq, ← hwalk_deref hb2 hse.1 c, hcEq,
                          derefAtomVal_consCell, derefAtomVal_consCell, heq1, heq2]
                    · rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq,
                          derefAtomWith_consCell, derefAtomWith_consCell] at heq
                      obtain ⟨hh, ht⟩ := mkConsT_inj heq
                      exact hmgu ρ hsol hh ht
                  · have hwa := haEq ▸ walkVal_wfAtom hb hwf ha
                    have hwc := hcEq ▸ walkVal_wfAtom hb hwf hc
                    cases hwa with | consCell hh1 ht1 => cases hwc with | consCell hh2 ht2 =>
                    rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq,
                        derefAtomWith_consCell, derefAtomWith_consCell] at heq
                    obtain ⟨hh, ht⟩ := mkConsT_inj heq
                    exact hps.2 hnone hh1 hh2 ht1 ht2 hwf ρ hsol hh ht
              | expr ys hcEq =>
                  dsimp only
                  cases viewAtomsOf ys with
                  | nil hysEq =>
                      dsimp only
                      exact hfail_clash (fun _ _ heq => by
                        rw [hysEq, derefAtomWith_consCell, derefAtomWith_expr, derefAtomsWith_nil] at heq
                        exact mkConsT_ne_expr_nil _ _ heq) haEq hcEq
                  | other _ hnot =>
                      dsimp only
                      refine ⟨fun _ h => (by cases h), fun _ _ hc hwf _ _ => ?_⟩
                      have hwc := hcEq ▸ walkVal_wfAtom hb hwf hc
                      cases hwc with | expr hwys => exact (hnot hwys).elim
                  | cons y ys' hysEq =>
                      dsimp only
                      have hhV : ∀ u ∈ atomVars h1 ++ atomVars y, u ∈ V := fun u hu => by
                        rcases List.mem_append.mp hu with h | h
                        · rcases walkVal_vars_sub hb (by rw [haEq, atomVars_consCell]; exact List.mem_append_left _ h) with ha | hb'
                          · exact htaskV u (List.mem_append_left _ ha)
                          · exact hblV u hb'
                        · rcases walkVal_vars_sub hb (by rw [hcEq, hysEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_left _ h) with hc | hb'
                          · exact htaskV u (List.mem_append_right _ hc)
                          · exact hblV u hb'
                      have htV : ∀ u ∈ atomVars t1 ++ atomVars (exprT ys'), u ∈ V := fun u hu => by
                        rcases List.mem_append.mp hu with h | h
                        · rcases walkVal_vars_sub hb (by rw [haEq, atomVars_consCell]; exact List.mem_append_right _ h) with ha | hb'
                          · exact htaskV u (List.mem_append_left _ ha)
                          · exact hblV u hb'
                        · rw [atomVars_expr] at h
                          rcases walkVal_vars_sub hb (by rw [hcEq, hysEq, atomVars_expr, atomsVars_cons]; exact List.mem_append_right _ h) with hc | hb'
                          · exact htaskV u (List.mem_append_right _ hc)
                          · exact hblV u hb'
                      have hsz1 : derefSize bl hb h1 + derefSize bl hb y < taskSize bl hb (.inl (a, c)) := by
                        simp only [taskSize, ← derefSize_walkVal bl hb a, ← derefSize_walkVal bl hb c,
                          haEq, hcEq, hysEq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega
                      have hsz2 : derefSize bl hb t1 + derefSize bl hb (exprT ys') < taskSize bl hb (.inl (a, c)) := by
                        simp only [taskSize, ← derefSize_walkVal bl hb a, ← derefSize_walkVal bl hb c,
                          haEq, hcEq, hysEq, derefSize_consCell, derefSize_expr, derefListSize_cons]
                        have := atomSize_pos (derefAtomVal bl hb h1)
                        have := atomSize_pos (derefAtomVal bl hb y)
                        omega
                      have hps := hpair_spec h1 y t1 (exprT ys') hhV htV hsz1 hsz2
                      refine ⟨fun bl2 h2 => ?_, fun hnone ha hc hwf ρ hsol heq => ?_⟩
                      · obtain ⟨hse, hwf', heq1, heq2, hmgu⟩ := hps.1 bl2 h2
                        refine ⟨hse, fun ha hc hwf => ?_, ?_, fun ρ hsol heq => ?_⟩
                        · have hwa := haEq ▸ walkVal_wfAtom hb hwf ha
                          have hwc := (hcEq.trans (congrArg exprT hysEq)) ▸ walkVal_wfAtom hb hwf hc
                          cases hwa with | consCell hh1 ht1 => cases hwc with | expr hys'' =>
                          cases hys'' with | cons hy hwys' => exact hwf' hh1 hy ht1 (.expr hwys') hwf
                        · have hb2 : Acyclic bl2 := (composeUnifyOut _ _).acyclic bl2 h2
                          change derefAtomVal bl2 hb2 a = derefAtomVal bl2 hb2 c
                          rw [← hwalk_deref hb2 hse.1 a, haEq, ← hwalk_deref hb2 hse.1 c, hcEq, hysEq,
                              derefAtomVal_consCell, derefAtomVal_expr, derefAtomsVal_cons, heq1, heq2,
                              derefAtomVal_expr]; rfl
                        · rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq, hysEq,
                              derefAtomWith_consCell, derefAtomWith_expr, derefAtomsWith_cons] at heq
                          obtain ⟨hh, ht⟩ := mkConsT_eq_expr_cons_iff.mp heq
                          exact hmgu ρ hsol hh (by simpa using ht)
                      · have hwa := haEq ▸ walkVal_wfAtom hb hwf ha
                        have hwc := (hcEq.trans (congrArg exprT hysEq)) ▸ walkVal_wfAtom hb hwf hc
                        cases hwa with | consCell hh1 ht1 => cases hwc with | expr hys'' =>
                        cases hys'' with | cons hy hwys' =>
                        rw [← hwalk_sol hsol a, haEq, ← hwalk_sol hsol c, hcEq, hysEq,
                            derefAtomWith_consCell, derefAtomWith_expr, derefAtomsWith_cons] at heq
                        obtain ⟨hh, ht⟩ := mkConsT_eq_expr_cons_iff.mp heq
                        exact hps.2 hnone hh1 hy ht1 (.expr hwys') hwf ρ hsol hh (by simpa using ht)

theorem unifyVal_sound {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (h : unifyVal bv bl hb a c = some bl') :
    let hb' := unifyVal_acyclic hb h
    SafeExt bv bl bl' hb' ∧ derefAtomVal bl' hb' a = derefAtomVal bl' hb' c := by
  obtain ⟨hse, _, heq, _⟩ := (unifyAux_spec bv _ _).1 bl' h
  exact ⟨hse, heq⟩

theorem unifyVal_wf {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (ha : WFAtom bv a) (hc : WFAtom bv c) (hwf : WFBindings bv bl)
    (h : unifyVal bv bl hb a c = some bl') : WFBindings bv bl' :=
  ((unifyAux_spec bv _ _).1 bl' h).2.1 ha hc hwf

theorem unifyVal_mgu {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (h : unifyVal bv bl hb a c = some bl') {bl'' : List (Tree × Tree)} (hb'' : Acyclic bl'')
    (hu : SafeUnifier bv bl bl'' hb'' a c) :
    ∀ u, derefAtomVal bl'' hb'' (derefAtomVal bl' (unifyVal_acyclic hb h) u) = derefAtomVal bl'' hb'' u := by
  have hsol' := ((unifyAux_spec bv _ _).1 bl' h).2.2.2 _ (solves_of_safeExt hu.1) hu.2
  exact solves_derefAtomVal (unifyVal_acyclic hb h) hsol'

theorem unifyVal_none_iff {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {a c : Tree}
    (ha : WFAtom bv a) (hc : WFAtom bv c) (hwf : WFBindings bv bl) :
    unifyVal bv bl hb a c = none ↔ ¬ ∃ bl', ∃ hb' : Acyclic bl', SafeUnifier bv bl bl' hb' a c := by
  constructor
  · rintro hnone ⟨bl', hb', hse, heq⟩
    exact (unifyAux_spec bv _ _).2 hnone ha hc hwf _ (solves_of_safeExt hse) heq
  · intro hno
    cases h : unifyVal bv bl hb a c with
    | none => rfl
    | some bl' =>
        obtain ⟨hse, heq⟩ := unifyVal_sound hb h
        exact (hno ⟨bl', unifyVal_acyclic hb h, hse, heq⟩).elim

theorem unifyListVal_sound {bv : Nat → Bool} {bl bl' : List (Tree × Tree)} (hb : Acyclic bl) {xs ys : Tree}
    (h : unifyListVal bv bl hb xs ys = some bl') :
    let hb' := unifyListVal_acyclic hb h
    SafeExt bv bl bl' hb' ∧ derefAtomsVal bl' hb' xs = derefAtomsVal bl' hb' ys := by
  obtain ⟨hse, _, heq, _⟩ := (unifyAux_spec bv _ _).1 bl' h
  exact ⟨hse, heq⟩

theorem unifyListVal_none_iff {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {xs ys : Tree}
    (hxs : WFAtoms bv xs) (hys : WFAtoms bv ys) (hwf : WFBindings bv bl) :
    unifyListVal bv bl hb xs ys = none ↔ ¬ ∃ bl', ∃ hb' : Acyclic bl', SafeListUnifier bv bl bl' hb' xs ys := by
  constructor
  · rintro hnone ⟨bl', hb', hse, heq⟩
    exact (unifyAux_spec bv _ _).2 hnone hxs hys hwf _ (solves_of_safeExt hse) heq
  · intro hno
    cases h : unifyListVal bv bl hb xs ys with
    | none => rfl
    | some bl' =>
        obtain ⟨hse, heq⟩ := unifyListVal_sound hb h
        exact (hno ⟨bl', unifyListVal_acyclic hb h, hse, heq⟩).elim

/-! ### CBV value coercion (`wrapVal`), literal stripping (`stripLit`), substitution, elimination, ν-GC, and clause matching -/

/-- Exact CBV value coercion function (matching `wrapVal`). -/
def wrapValT (a : Tree) : Tree :=
  match viewRawAtom a with
  | .sym n => aLitT (symT n)
  | .var v => varT v
  | .val k => valT k
  | .expr xs => match viewAtoms xs with | .cons x xs' => aLitT (exprT (aConsT x xs')) | _ => exprT xs
  | .consCell h t => aLitT (consCellT h t)
  | .aLit u => aLitT u
  | .other => a

/-- Strip at most one top-level `aLit` wrapper (matching `stripLitTop`). -/
def stripLitTopT (a : Tree) : Tree :=
  match viewRawAtom a with
  | .aLit u => u
  | _ => a

mutual
/-- Recursively strip all `aLit` wrappers from an `Atom` tree (matching `stripLit`). -/
def stripLitT : Tree → Tree
  | .node (.operation 5 []) (.cons 0 u .nil) => stripLitT u
  | .node (.operation 3 []) (.cons 0 xs .nil) => exprT (stripLitAtomsT xs)
  | .node (.operation 4 []) (.cons 0 hd (.cons 0 tl .nil)) => consCellT (stripLitT hd) (stripLitT tl)
  | a => a
termination_by a => sizeOf a

/-- Recursively strip all `aLit` wrappers from an `Atoms` list tree (matching `stripLitAtoms`). -/
def stripLitAtomsT : Tree → Tree
  | .node (.operation 7 []) (.cons 0 x (.cons 0 xs' .nil)) => aConsT (stripLitT x) (stripLitAtomsT xs')
  | xs => xs
termination_by xs => sizeOf xs
end

@[simp] theorem stripLitT_sym (n : Tree) : stripLitT (symT n) = symT n := by simp [stripLitT]
@[simp] theorem stripLitT_var (v : Tree) : stripLitT (varT v) = varT v := by simp [stripLitT]
@[simp] theorem stripLitT_val (k : Tree) : stripLitT (valT k) = valT k := by simp [stripLitT]
@[simp] theorem stripLitT_idx (k : Nat) : stripLitT (.idx k) = .idx k := by simp [stripLitT]
@[simp] theorem stripLitT_aLit (a : Tree) : stripLitT (aLitT a) = stripLitT a := by conv_lhs => rw [stripLitT]
@[simp] theorem stripLitT_expr (xs : Tree) : stripLitT (exprT xs) = exprT (stripLitAtomsT xs) := by
  rw [stripLitT]
@[simp] theorem stripLitT_consCell (h t : Tree) : stripLitT (consCellT h t) = consCellT (stripLitT h) (stripLitT t) := by
  conv_lhs => rw [stripLitT]
@[simp] theorem stripLitAtomsT_nil : stripLitAtomsT aNilT = aNilT := by simp [stripLitAtomsT]
@[simp] theorem stripLitAtomsT_cons (x xs : Tree) :
    stripLitAtomsT (aConsT x xs) = aConsT (stripLitT x) (stripLitAtomsT xs) := by
  conv_lhs => rw [stripLitAtomsT]

theorem stripLitT_of_viewRawAtom_other {a : Tree} (h : viewRawAtom a = .other) : stripLitT a = a := by
  unfold stripLitT; split <;> first | rfl | (simp [viewRawAtom] at h)

theorem stripLitAtomsT_of_viewAtoms_other {xs : Tree} (h : viewAtoms xs = .other) : stripLitAtomsT xs = xs := by
  unfold stripLitAtomsT; split <;> first | rfl | (simp [viewAtoms] at h)

def stripLitBodyT (bd : Tree) : Tree :=
  match bd with
  | .node (.operation 8 []) (.cons 0 a .nil) => bodyT (stripLitT a)
  | .node (.operation 9 []) (.cons 1 b .nil) => bodyFreshT (stripLitBodyT b)
  | t => t
termination_by sizeOf bd

def stripLitClauseT (cl : Tree) : Tree :=
  match cl with
  | .node (.operation 10 []) (.cons 0 p (.cons 0 bd .nil)) => ruleT (stripLitT p) (stripLitBodyT bd)
  | .node (.operation 11 []) (.cons 1 c .nil) => bindT (stripLitClauseT c)
  | t => t
termination_by sizeOf cl

def stripLitConjT (cj : Tree) : Tree :=
  match cj with
  | .node (.operation 12 []) (.cons 0 a .nil) => cDoneT (stripLitT a)
  | .node (.operation 13 []) (.cons 0 p (.cons 0 rest .nil)) => cGoalT (stripLitT p) (stripLitConjT rest)
  | .node (.operation 14 []) (.cons 1 c .nil) => cBindT (stripLitConjT c)
  | t => t
termination_by sizeOf cj

theorem wrapValT_idempotent (a : Tree) : wrapValT (wrapValT a) = wrapValT a := by
  unfold wrapValT
  cases hv : viewRawAtom a with
  | expr xs => cases hxs : viewAtoms xs <;> simp [viewRawAtom, hxs]
  | other => simp [hv]
  | _ => rfl

mutual
theorem stripLitT_idempotent (a : Tree) : stripLitT (stripLitT a) = stripLitT a := by
  cases hv : viewRawAtom a with
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv, stripLitT_aLit, stripLitT_idempotent u]
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv]
      simp only [stripLitT_expr, stripLitAtomsT_idempotent xs]
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv]
      simp only [stripLitT_consCell, stripLitT_idempotent hd, stripLitT_idempotent tl]
  | sym n => rw [viewRawAtom_eq_sym hv]; simp
  | var v => rw [viewRawAtom_eq_var hv]; simp
  | val k => rw [viewRawAtom_eq_val hv]; simp
  | other => rw [stripLitT_of_viewRawAtom_other hv, stripLitT_of_viewRawAtom_other hv]
termination_by sizeOf a

theorem stripLitAtomsT_idempotent (xs : Tree) : stripLitAtomsT (stripLitAtomsT xs) = stripLitAtomsT xs := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv]
      simp only [stripLitAtomsT_cons, stripLitT_idempotent x, stripLitAtomsT_idempotent xs']
  | nil => rw [viewAtoms_eq_nil hv]; simp
  | other => rw [stripLitAtomsT_of_viewAtoms_other hv, stripLitAtomsT_of_viewAtoms_other hv]
termination_by sizeOf xs
end

theorem stripLitT_wrapValT (a : Tree) : stripLitT (wrapValT a) = stripLitT a := by
  unfold wrapValT
  cases hv : viewRawAtom a with
  | sym n => dsimp only; rw [viewRawAtom_eq_sym hv, stripLitT_aLit]
  | var v => dsimp only; rw [viewRawAtom_eq_var hv]
  | val k => dsimp only; rw [viewRawAtom_eq_val hv]
  | expr xs =>
      dsimp only; rw [viewRawAtom_eq_expr hv]
      cases hxs : viewAtoms xs with
      | cons x xs' => dsimp only; rw [viewAtoms_eq_cons hxs, stripLitT_aLit]
      | _ => rfl
  | consCell h t => dsimp only; rw [viewRawAtom_eq_consCell hv, stripLitT_aLit]
  | aLit u => dsimp only; rw [viewRawAtom_eq_aLit hv]
  | other => rfl

theorem stripLitTopT_wrapValT_of_not_aLit {a : Tree} (hna : ∀ u, a ≠ aLitT u) :
    stripLitTopT (wrapValT a) = a := by
  unfold wrapValT
  cases hv : viewRawAtom a with
  | sym n => dsimp only; rw [viewRawAtom_eq_sym hv]; rfl
  | var v => dsimp only; rw [viewRawAtom_eq_var hv]; rfl
  | val k => dsimp only; rw [viewRawAtom_eq_val hv]; rfl
  | expr xs =>
      dsimp only; rw [viewRawAtom_eq_expr hv]
      cases hxs : viewAtoms xs with
      | cons x xs' => dsimp only; rw [viewAtoms_eq_cons hxs]; rfl
      | _ => rfl
  | consCell h t => dsimp only; rw [viewRawAtom_eq_consCell hv]; rfl
  | aLit u => exact absurd (viewRawAtom_eq_aLit hv) (hna u)
  | other => dsimp only; unfold stripLitTopT; simp [hv]

theorem derefAtomVal_wrapValT (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefAtomVal bl hb (wrapValT a) = derefAtomVal bl hb a := by
  unfold wrapValT
  cases hv : viewRawAtom a with
  | sym n => dsimp only; rw [viewRawAtom_eq_sym hv, derefAtomVal_aLit]
  | var v => dsimp only; rw [viewRawAtom_eq_var hv]
  | val k => dsimp only; rw [viewRawAtom_eq_val hv]
  | expr xs =>
      dsimp only; rw [viewRawAtom_eq_expr hv]
      cases hxs : viewAtoms xs with
      | cons x xs' => dsimp only; rw [viewAtoms_eq_cons hxs, derefAtomVal_aLit]
      | _ => rfl
  | consCell h t => dsimp only; rw [viewRawAtom_eq_consCell hv, derefAtomVal_aLit]
  | aLit u => dsimp only; rw [viewRawAtom_eq_aLit hv]
  | other => rfl

mutual
theorem derefAtomVal_stripLitT (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefAtomVal bl hb (stripLitT a) = derefAtomVal bl hb a := by
  cases hv : viewRawAtom a with
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv, stripLitT_aLit, derefAtomVal_aLit, derefAtomVal_stripLitT bl hb u]
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv, stripLitT_expr, derefAtomVal_expr, derefAtomVal_expr,
          derefAtomsVal_stripLitAtomsT bl hb xs]
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv, stripLitT_consCell, derefAtomVal_consCell, derefAtomVal_consCell,
          derefAtomVal_stripLitT bl hb hd, derefAtomVal_stripLitT bl hb tl]
  | sym n => rw [viewRawAtom_eq_sym hv, stripLitT_sym]
  | var v => rw [viewRawAtom_eq_var hv, stripLitT_var]
  | val k => rw [viewRawAtom_eq_val hv, stripLitT_val]
  | other => rw [stripLitT_of_viewRawAtom_other hv]
termination_by sizeOf a

theorem derefAtomsVal_stripLitAtomsT (bl : List (Tree × Tree)) (hb : Acyclic bl) (xs : Tree) :
    derefAtomsVal bl hb (stripLitAtomsT xs) = derefAtomsVal bl hb xs := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv, stripLitAtomsT_cons, derefAtomsVal_cons, derefAtomsVal_cons,
          derefAtomVal_stripLitT bl hb x, derefAtomsVal_stripLitAtomsT bl hb xs']
  | nil => rw [viewAtoms_eq_nil hv, stripLitAtomsT_nil]
  | other => rw [stripLitAtomsT_of_viewAtoms_other hv]
termination_by sizeOf xs
end

theorem stripLitT_mkConsT {h t : Tree} (hh : stripLitT h = h) (ht : stripLitT t = t) :
    stripLitT (mkConsT h t) = mkConsT h t := by
  unfold mkConsT
  cases hv : viewRawAtom t with
  | expr ts =>
      rw [viewRawAtom_eq_expr hv, stripLitT_expr] at ht
      simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at ht
      simp only [stripLitT_expr, stripLitAtomsT_cons, hh, ht]
  | _ => simp only [stripLitT_consCell, hh, ht]

mutual
theorem stripLitT_derefAtomWith {ρ : Tree → Tree} (hρ : ∀ v, stripLitT (ρ v) = ρ v) (a : Tree) :
    stripLitT (derefAtomWith ρ a) = derefAtomWith ρ a := by
  cases hv : viewRawAtom a with
  | var v => rw [viewRawAtom_eq_var hv, derefAtomWith_var]; exact hρ v
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv, derefAtomWith_expr, stripLitT_expr, stripLitAtomsT_derefAtomsWith hρ xs]
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv, derefAtomWith_consCell]
      exact stripLitT_mkConsT (stripLitT_derefAtomWith hρ hd) (stripLitT_derefAtomWith hρ tl)
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv, derefAtomWith_aLit]
      exact stripLitT_derefAtomWith hρ u
  | sym n => rw [viewRawAtom_eq_sym hv]; simp
  | val k => rw [viewRawAtom_eq_val hv]; simp
  | other => rw [derefAtomWith_of_viewRawAtom_other hv, stripLitT_of_viewRawAtom_other hv]
termination_by sizeOf a

theorem stripLitAtomsT_derefAtomsWith {ρ : Tree → Tree} (hρ : ∀ v, stripLitT (ρ v) = ρ v) (xs : Tree) :
    stripLitAtomsT (derefAtomsWith ρ xs) = derefAtomsWith ρ xs := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv, derefAtomsWith_cons, stripLitAtomsT_cons,
          stripLitT_derefAtomWith hρ x, stripLitAtomsT_derefAtomsWith hρ xs']
  | nil => rw [viewAtoms_eq_nil hv]; simp
  | other => rw [derefAtomsWith_of_viewAtoms_other hv, stripLitAtomsT_of_viewAtoms_other hv]
termination_by sizeOf xs
end

theorem stripLitT_derefAtomVal (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    stripLitT (derefAtomVal bl hb a) = derefAtomVal bl hb a := by
  have hvar : ∀ v, stripLitT (derefVarFn bl hb v) = derefVarFn bl hb v := by
    intro v
    induction v using hb.induction with
    | h v ih =>
        rw [derefVarFn_eq]; unfold derefVarFnBody
        split
        · simp
        · rename_i a0 hlu
          refine stripLitT_derefAtomWith (fun w => ?_) a0
          split
          · rename_i hw; exact ih w ⟨a0, hlu, hw⟩
          · simp
  exact stripLitT_derefAtomWith hvar a

/-! ### Nominal variable substitution (`substVar*`) -/

mutual
/-- Nominal variable substitution on `Atom` trees, preserving non-nested `aLit` (matching `substVarAtom`). -/
def substVarAtomT (z r : Tree) : Tree → Tree
  | .node (.operation 1 []) (.cons 0 w .nil) => if w = z then r else varT w
  | .node (.operation 3 []) (.cons 0 xs .nil) => exprT (substVarAtomsT z r xs)
  | .node (.operation 4 []) (.cons 0 hd (.cons 0 tl .nil)) =>
      consCellT (substVarAtomT z r hd) (substVarAtomT z r tl)
  | .node (.operation 5 []) (.cons 0 u .nil) => aLitT (substVarAtomT z (stripLitTopT r) u)
  | a => a
termination_by a => sizeOf a

def substVarAtomsT (z r : Tree) : Tree → Tree
  | .node (.operation 7 []) (.cons 0 x (.cons 0 xs' .nil)) =>
      aConsT (substVarAtomT z r x) (substVarAtomsT z r xs')
  | xs => xs
termination_by xs => sizeOf xs
end

@[simp] theorem substVarAtomT_sym (z r n : Tree) : substVarAtomT z r (symT n) = symT n := by
  simp [substVarAtomT]
@[simp] theorem substVarAtomT_val (z r k : Tree) : substVarAtomT z r (valT k) = valT k := by
  simp [substVarAtomT]
@[simp] theorem substVarAtomT_idx (z r : Tree) (k : Nat) : substVarAtomT z r (.idx k) = .idx k := by
  simp [substVarAtomT]
@[simp] theorem substVarAtomT_var (z r w : Tree) : substVarAtomT z r (varT w) = if w = z then r else varT w := by
  rw [substVarAtomT]
@[simp] theorem substVarAtomT_expr (z r xs : Tree) : substVarAtomT z r (exprT xs) = exprT (substVarAtomsT z r xs) := by
  rw [substVarAtomT]
@[simp] theorem substVarAtomT_consCell (z r h t : Tree) :
    substVarAtomT z r (consCellT h t) = consCellT (substVarAtomT z r h) (substVarAtomT z r t) := by
  conv_lhs => rw [substVarAtomT]
@[simp] theorem substVarAtomT_aLit (z r a : Tree) :
    substVarAtomT z r (aLitT a) = aLitT (substVarAtomT z (stripLitTopT r) a) := by
  conv_lhs => rw [substVarAtomT]
@[simp] theorem substVarAtomsT_nil (z r : Tree) : substVarAtomsT z r aNilT = aNilT := by
  simp [substVarAtomsT]
@[simp] theorem substVarAtomsT_cons (z r x xs : Tree) :
    substVarAtomsT z r (aConsT x xs) = aConsT (substVarAtomT z r x) (substVarAtomsT z r xs) := by
  conv_lhs => rw [substVarAtomsT]

theorem substVarAtomT_of_viewRawAtom_other {z r a : Tree} (h : viewRawAtom a = .other) :
    substVarAtomT z r a = a := by
  unfold substVarAtomT; split <;> first | rfl | (simp [viewRawAtom] at h)

theorem substVarAtomsT_of_viewAtoms_other {z r xs : Tree} (h : viewAtoms xs = .other) :
    substVarAtomsT z r xs = xs := by
  unfold substVarAtomsT; split <;> first | rfl | (simp [viewAtoms] at h)

def substVarBodyT (z r bd : Tree) : Tree :=
  match bd with
  | .node (.operation 8 []) (.cons 0 a .nil) => bodyT (substVarAtomT z r a)
  | .node (.operation 9 []) (.cons 1 b .nil) => bodyFreshT (substVarBodyT (z.lift 0 1) (r.lift 0 1) b)
  | t => t
termination_by sizeOf bd

def substVarClauseT (z r cl : Tree) : Tree :=
  match cl with
  | .node (.operation 10 []) (.cons 0 p (.cons 0 b .nil)) =>
      ruleT (substVarAtomT z r p) (substVarBodyT z r b)
  | .node (.operation 11 []) (.cons 1 c .nil) => bindT (substVarClauseT (z.lift 0 1) (r.lift 0 1) c)
  | t => t
termination_by sizeOf cl

def substVarConjT (z r cj : Tree) : Tree :=
  match cj with
  | .node (.operation 12 []) (.cons 0 a .nil) => cDoneT (substVarAtomT z r a)
  | .node (.operation 13 []) (.cons 0 p (.cons 0 rest .nil)) =>
      cGoalT (substVarAtomT z r p) (substVarConjT z r rest)
  | .node (.operation 14 []) (.cons 1 c .nil) => cBindT (substVarConjT (z.lift 0 1) (r.lift 0 1) c)
  | t => t
termination_by sizeOf cj

def substEntryVarT (z r e : Tree) : Tree :=
  match e with
  | .node (.operation 15 []) (.cons 0 a .nil) => itemT (substVarAtomT z r a)
  | .node (.operation 16 []) (.cons 1 e' .nil) => itemBindT (substEntryVarT (z.lift 0 1) (r.lift 0 1) e')
  | t => t
termination_by sizeOf e

theorem atomVars_stripLitTopT (r : Tree) : atomVars (stripLitTopT r) = atomVars r := by
  unfold stripLitTopT
  cases hv : viewRawAtom r with
  | aLit u => rw [viewRawAtom_eq_aLit hv]; simp
  | _ => rfl

mutual
theorem atomVars_substVarAtomT (z r a : Tree) {w : Tree}
    (hw : w ∈ atomVars (substVarAtomT z r a)) : (w ∈ atomVars a ∧ w ≠ z) ∨ w ∈ atomVars r := by
  cases hv : viewRawAtom a with
  | var u =>
      rw [viewRawAtom_eq_var hv] at hw ⊢
      simp only [substVarAtomT_var] at hw
      split at hw
      · exact Or.inr hw
      · rename_i hne
        simp only [atomVars_var, List.mem_singleton] at hw ⊢
        exact Or.inl ⟨hw, hw ▸ hne⟩
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv] at hw ⊢
      simp only [substVarAtomT_expr, atomVars_expr] at hw ⊢
      exact atomsVars_substVarAtomsT z r xs hw
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv] at hw ⊢
      simp only [substVarAtomT_consCell, atomVars_consCell, List.mem_append] at hw ⊢
      rcases hw with hw | hw
      · rcases atomVars_substVarAtomT z r hd hw with ⟨hm, hne⟩ | hr
        · exact Or.inl ⟨Or.inl hm, hne⟩
        · exact Or.inr hr
      · rcases atomVars_substVarAtomT z r tl hw with ⟨hm, hne⟩ | hr
        · exact Or.inl ⟨Or.inr hm, hne⟩
        · exact Or.inr hr
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv] at hw ⊢
      simp only [substVarAtomT_aLit, atomVars_aLit] at hw ⊢
      rcases atomVars_substVarAtomT z (stripLitTopT r) u hw with h1 | h2
      · exact Or.inl h1
      · rw [atomVars_stripLitTopT] at h2; exact Or.inr h2
  | sym n => rw [viewRawAtom_eq_sym hv] at hw; simp at hw
  | val k => rw [viewRawAtom_eq_val hv] at hw; simp at hw
  | other => rw [substVarAtomT_of_viewRawAtom_other hv, atomVars_of_viewRawAtom_other hv] at hw; cases hw
termination_by sizeOf a

theorem atomsVars_substVarAtomsT (z r xs : Tree) {w : Tree}
    (hw : w ∈ atomsVars (substVarAtomsT z r xs)) : (w ∈ atomsVars xs ∧ w ≠ z) ∨ w ∈ atomVars r := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv] at hw ⊢
      simp only [substVarAtomsT_cons, atomsVars_cons, List.mem_append] at hw ⊢
      rcases hw with hw | hw
      · rcases atomVars_substVarAtomT z r x hw with ⟨hm, hne⟩ | hr
        · exact Or.inl ⟨Or.inl hm, hne⟩
        · exact Or.inr hr
      · rcases atomsVars_substVarAtomsT z r xs' hw with ⟨hm, hne⟩ | hr
        · exact Or.inl ⟨Or.inr hm, hne⟩
        · exact Or.inr hr
  | nil => rw [viewAtoms_eq_nil hv] at hw; simp at hw
  | other => rw [substVarAtomsT_of_viewAtoms_other hv, atomsVars_of_viewAtoms_other hv] at hw; cases hw
termination_by sizeOf xs
end

theorem derefAtomWith_stripLitTopT (ρ : Tree → Tree) (r : Tree) :
    derefAtomWith ρ (stripLitTopT r) = derefAtomWith ρ r := by
  unfold stripLitTopT
  cases hv : viewRawAtom r with
  | aLit u => rw [viewRawAtom_eq_aLit hv, derefAtomWith_aLit]
  | _ => rfl

mutual
theorem derefAtomWith_substVarAtomT (ρ : Tree → Tree) (z r a : Tree) :
    derefAtomWith ρ (substVarAtomT z r a) =
      derefAtomWith (fun w => if w = z then derefAtomWith ρ r else ρ w) a := by
  cases hv : viewRawAtom a with
  | var w => rw [viewRawAtom_eq_var hv]; simp only [substVarAtomT_var, derefAtomWith_var]; split <;> simp
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv]
      simp only [substVarAtomT_expr, derefAtomWith_expr, derefAtomsWith_substVarAtomsT ρ z r xs]
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv]
      simp only [substVarAtomT_consCell, derefAtomWith_consCell,
        derefAtomWith_substVarAtomT ρ z r hd, derefAtomWith_substVarAtomT ρ z r tl]
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv]
      simp only [substVarAtomT_aLit, derefAtomWith_aLit,
        derefAtomWith_substVarAtomT ρ z (stripLitTopT r) u, derefAtomWith_stripLitTopT]
  | sym n => rw [viewRawAtom_eq_sym hv]; simp
  | val k => rw [viewRawAtom_eq_val hv]; simp
  | other => rw [substVarAtomT_of_viewRawAtom_other hv, derefAtomWith_of_viewRawAtom_other hv, derefAtomWith_of_viewRawAtom_other hv]
termination_by sizeOf a

theorem derefAtomsWith_substVarAtomsT (ρ : Tree → Tree) (z r xs : Tree) :
    derefAtomsWith ρ (substVarAtomsT z r xs) =
      derefAtomsWith (fun w => if w = z then derefAtomWith ρ r else ρ w) xs := by
  cases hv : viewAtoms xs with
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv]
      simp only [substVarAtomsT_cons, derefAtomsWith_cons,
        derefAtomWith_substVarAtomT ρ z r x, derefAtomsWith_substVarAtomsT ρ z r xs']
  | nil => rw [viewAtoms_eq_nil hv]; simp
  | other => rw [substVarAtomsT_of_viewAtoms_other hv, derefAtomsWith_of_viewAtoms_other hv, derefAtomsWith_of_viewAtoms_other hv]
termination_by sizeOf xs
end

/-! ### Bound-variable elimination (`elimVarBindings`, `elimMatchRes`), ν-GC, and clause matching -/

/-- Eliminate variable `z` (with dereferenced value `r`) from a `Bindings` list (matching `elimVarBindings`). -/
def elimVarBindingsList (z r : Tree) : List (Tree × Tree) → List (Tree × Tree)
  | [] => []
  | (w, a) :: rest =>
      if w = z then elimVarBindingsList z r rest
      else (w, substVarAtomT z r a) :: elimVarBindingsList z r rest

theorem lookupList_elimVarBindings_hit (z r : Tree) (bl : List (Tree × Tree)) :
    lookupList (elimVarBindingsList z r bl) z = none := by
  induction bl with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨w, a⟩
      simp only [elimVarBindingsList]
      by_cases h : w = z
      · simp [h, ih]
      · simp [h, lookupList, ih]

theorem lookupList_elimVarBindings_miss {z w : Tree} (hne : w ≠ z) (r : Tree) (bl : List (Tree × Tree)) :
    lookupList (elimVarBindingsList z r bl) w = (lookupList bl w).map (substVarAtomT z r) := by
  induction bl with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨u, a⟩
      simp only [elimVarBindingsList, lookupList]
      by_cases huz : u = z
      · subst huz; simp [Ne.symm hne, ih]
      · simp only [huz, ite_false, lookupList]
        by_cases huw : u = w
        · subst huw; simp
        · simp [huw, ih]

/-- **Acyclicity Preservation of `elimVarBindings`.** -/
theorem acyclic_elimVarBindings {bl : List (Tree × Tree)} (hb : Acyclic bl) {z a : Tree}
    (hlu : lookupList bl z = some a) :
    Acyclic (elimVarBindingsList z (derefAtomVal bl hb a) bl) := by
  set valD := derefAtomVal bl hb a
  set b2 := elimVarBindingsList z valD bl
  have hvalD_unbound : ∀ u ∈ atomVars valD, lookupList b2 u = none := by
    intro u hu
    have hnone_bl := derefAtomVal_vars_unbound bl hb a u hu
    by_cases huz : u = z
    · rw [huz]; exact lookupList_elimVarBindings_hit z valD bl
    · rw [lookupList_elimVarBindings_miss huz valD bl, hnone_bl]; rfl
  refine ⟨fun u => ?_⟩
  induction u using hb.induction with
  | h u ih =>
      refine ⟨u, fun w ⟨t2, hlu2, hw⟩ => ?_⟩
      by_cases huz : u = z
      · subst huz; rw [lookupList_elimVarBindings_hit] at hlu2; cases hlu2
      · rw [lookupList_elimVarBindings_miss huz valD bl] at hlu2
        cases hlu_u : lookupList bl u with
        | none => rw [hlu_u] at hlu2; cases hlu2
        | some t =>
            rw [hlu_u] at hlu2; cases hlu2
            rcases atomVars_substVarAtomT z valD t hw with ⟨hwt, _⟩ | hwval
            · exact ih w ⟨t, hlu_u, hwt⟩
            · refine ⟨w, fun y ⟨_, hluy, _⟩ => ?_⟩
              rw [hvalD_unbound w hwval] at hluy; cases hluy

/-- **Denotation Preservation of `elimVarBindings`.** -/
theorem derefAtomVal_elimVarBindings {bl : List (Tree × Tree)} (hb : Acyclic bl) {z a : Tree}
    (hlu : lookupList bl z = some a)
    (hb2 : Acyclic (elimVarBindingsList z (derefAtomVal bl hb a) bl)) (t : Tree) :
    derefAtomVal (elimVarBindingsList z (derefAtomVal bl hb a) bl) hb2
      (substVarAtomT z (derefAtomVal bl hb a) t) =
    derefAtomVal bl hb t := by
  set valD := derefAtomVal bl hb a
  set b2 := elimVarBindingsList z valD bl
  have hvalD_fix : derefAtomVal b2 hb2 valD = valD := by
    have hcongr : derefAtomVal b2 hb2 valD = derefAtomVal bl hb valD := by
      refine derefAtomWith_congr valD fun u hu => ?_
      have hnone_bl := derefAtomVal_vars_unbound bl hb a u hu
      have hnone_b2 : lookupList b2 u = none := by
        by_cases huz : u = z
        · rw [huz]; exact lookupList_elimVarBindings_hit z valD bl
        · rw [lookupList_elimVarBindings_miss huz valD bl, hnone_bl]; rfl
      rw [← derefAtomWith_var (derefVarFn b2 hb2) u, ← derefAtomWith_var (derefVarFn bl hb) u]
      exact (derefAtomVal_var_none hb2 hnone_b2).trans (derefAtomVal_var_none hb hnone_bl).symm
    rw [hcongr, derefAtomVal_idempotent]
  have hvar : ∀ w, (if w = z then derefAtomVal b2 hb2 valD else derefVarFn b2 hb2 w) = derefVarFn bl hb w := by
    intro w
    induction w using hb.induction with
    | h w ih =>
        by_cases hwz : w = z
        · subst hwz
          simp only [ite_true, hvalD_fix]
          rw [← derefAtomWith_var (derefVarFn bl hb) w]
          exact (derefAtomVal_var_some hb hlu).symm
        · simp only [hwz, ite_false]
          conv_rhs => rw [derefVarFn_eq]; unfold derefVarFnBody
          split
          · rename_i hluw
            have hluw2 : lookupList b2 w = none := by
              rw [lookupList_elimVarBindings_miss hwz valD bl, hluw]; rfl
            rw [← derefAtomWith_var (derefVarFn b2 hb2) w]
            exact derefAtomVal_var_none hb2 hluw2
          · rename_i s hluw
            have hluw2 : lookupList b2 w = some (substVarAtomT z valD s) := by
              rw [lookupList_elimVarBindings_miss hwz valD bl, hluw]; rfl
            rw [← derefAtomWith_var (derefVarFn b2 hb2) w]
            change derefAtomVal b2 hb2 (varT w) = _
            rw [derefAtomVal_var_some hb2 hluw2]
            unfold derefAtomVal
            rw [derefAtomWith_substVarAtomT _ z valD s]
            refine derefAtomWith_congr s fun u hu => ?_
            simp only [dite_eq_left hu]
            exact ih u ⟨s, hluw, hu⟩
  change derefAtomWith (derefVarFn b2 hb2) (substVarAtomT z valD t) = derefAtomWith (derefVarFn bl hb) t
  rw [derefAtomWith_substVarAtomT _ z valD t]
  exact derefAtomWith_congr t fun w _ => hvar w

/-- Exact 2-rule ν-GC specification for `closeFresh`: drops unused `.idx 0`, preserves used `.idx 0`. -/
def closeFreshSpec (body : Tree) : Tree :=
  match body.dropAt? 0 with
  | some a => a
  | none => ansFreshT body

/-- Exact 2-rule ν-GC specification for `closeMatchRes`: drops unused `.idx 0`, preserves used `.idx 0`. -/
def closeMatchResSpec (body : Tree) : Tree :=
  match body.dropAt? 0 with
  | some r => r
  | none => mrFreshT body

theorem closeFreshSpec_lift (a : Tree) : closeFreshSpec (a.lift 0 1) = a := by
  simp [closeFreshSpec, dropAt?_lift_one]

theorem closeMatchResSpec_lift (r : Tree) : closeMatchResSpec (r.lift 0 1) = r := by
  simp [closeMatchResSpec, dropAt?_lift_one]

/-- Exact `elimMatchOk` on acyclic `Bindings` (matching `elimMatchOk`). -/
def elimMatchOkVal (z : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) (bd : Tree) : Tree :=
  match lookupList bl z with
  | none => mrOkT (encodeBindingsT bl) bd
  | some a =>
      let valD := derefAtomVal bl hb a
      let valW := wrapValT valD
      mrOkT (encodeBindingsT (elimVarBindingsList z valD bl)) (substVarBodyT z valW bd)

/-- Inductive predicate capturing acyclic `MatchRes` trees (possibly wrapped under `mrFresh`). -/
inductive AcyclicMatchRes : Tree → Prop where
  | none : AcyclicMatchRes mrNoneT
  | fresh {f : Tree} : AcyclicMatchRes f → AcyclicMatchRes (mrFreshT f)
  | ok {bl : List (Tree × Tree)} {bd : Tree} : Acyclic bl → AcyclicMatchRes (mrOkT (encodeBindingsT bl) bd)

theorem decode_encodeBindingsT_liftAt (c d : Nat) :
    ∀ {bl : List (Tree × Tree)} {b : Tree},
      encodeBindingsT bl = b.lift c d →
      ∃ bl0, b = encodeBindingsT bl0 ∧ bl = liftBindingsAt c d bl0
  | [], b, heq => by
      cases b with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at heq; split at heq <;> cases heq
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases heq
              | nil =>
                  cases fs with
                  | cons _ _ _ => cases heq
                  | nil =>
                      simp only [encodeBindingsT, SignatureIndexedABT.Term.lift,
                        SignatureIndexedABT.Term.Fields.lift, SignatureIndexedABT.Term.node.injEq,
                        HeadCode.operation.injEq, and_true] at heq
                      subst heq; exact ⟨[], rfl, rfl⟩
          | _ => cases heq
  | (v, a) :: rest, b, heq => by
      cases b with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at heq; split at heq <;> cases heq
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases heq
              | nil =>
                  cases fs with
                  | nil => cases heq
                  | cons n1 v0 r1 =>
                      cases r1 with
                      | nil => cases heq
                      | cons n2 a0 r2 =>
                          cases r2 with
                          | nil => cases heq
                          | cons n3 b0 r3 =>
                              cases r3 with
                              | cons _ _ _ => simp [encodeBindingsT, SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at heq
                              | nil =>
                                  simp only [encodeBindingsT, SignatureIndexedABT.Term.lift,
                                    SignatureIndexedABT.Term.Fields.lift,
                                    SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq,
                                    Fields.cons.injEq, and_true] at heq
                                  rcases heq with ⟨hi, hn1, hv, hn2, ha, hn3, hr⟩
                                  subst hi hn1 hn2 hn3
                                  simp only [Nat.add_zero] at hv ha hr
                                  subst hv ha
                                  obtain ⟨rest0, hb0, hrest⟩ := decode_encodeBindingsT_liftAt c d hr
                                  exact ⟨(v0, a0) :: rest0, congrArg (bConsT v0 a0) hb0,
                                    congrArg ((v0.lift c d, a0.lift c d) :: ·) hrest⟩
          | _ => cases heq

theorem acyclicMatchRes_of_liftAt (c d : Nat) :
    ∀ {u v : Tree}, u = v.lift c d → AcyclicMatchRes u → AcyclicMatchRes v := by
  intro u v heq hu
  induction hu generalizing c v with
  | none =>
      cases v with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at heq; split at heq <;> cases heq
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases heq
              | nil =>
                  cases fs with
                  | cons _ _ _ => cases heq
                  | nil =>
                      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                        SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq, and_true] at heq
                      subst heq; exact .none
          | _ => cases heq
  | fresh _ ih =>
      cases v with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at heq; split at heq <;> cases heq
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases heq
              | nil =>
                  cases fs with
                  | nil => cases heq
                  | cons n f' r =>
                      cases r with
                      | cons _ _ _ => cases heq
                      | nil =>
                          simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                            SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq,
                            Fields.cons.injEq, and_true] at heq
                          obtain ⟨rfl, rfl, hf'⟩ := heq
                          exact .fresh (ih (c + 1) hf')
          | _ => cases heq
  | ok hb =>
      cases v with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at heq; split at heq <;> cases heq
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases heq
              | nil =>
                  cases fs with
                  | nil => cases heq
                  | cons n1 b0 r1 =>
                      cases r1 with
                      | nil => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at heq
                      | cons n2 bd0 r2 =>
                          cases r2 with
                          | cons _ _ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at heq
                          | nil =>
                              simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                                SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq,
                                Fields.cons.injEq, and_true] at heq
                              rcases heq with ⟨hi, hn1, hb0, hn2, _⟩
                              subst hi hn1 hn2
                              simp only [Nat.add_zero] at hb0
                              obtain ⟨bl0, hbl0, hlift⟩ := decode_encodeBindingsT_liftAt c d hb0
                              rw [hbl0]
                              exact .ok (acyclic_of_liftAt (hlift ▸ hb))
          | _ => cases heq

theorem acyclic_closeMatchResSpec {f : Tree} (hf : AcyclicMatchRes f) :
    AcyclicMatchRes (closeMatchResSpec f) := by
  unfold closeMatchResSpec
  cases hd : f.dropAt? 0 with
  | none => exact .fresh hf
  | some r => exact acyclicMatchRes_of_liftAt 0 1 ((dropAt?_eq_some_iff_lift f r).mp hd) hf

/-- Structural decoder of `Bindings` trees (inverse of `encodeBindingsT`). -/
def decodeBindingsT : Tree → Option (List (Tree × Tree))
  | .node (.operation 26 []) .nil => some []
  | .node (.operation 27 []) (.cons 0 v (.cons 0 a (.cons 0 rest .nil))) =>
      (decodeBindingsT rest).map fun bl => (v, a) :: bl
  | _ => none

@[simp] theorem decodeBindingsT_encodeBindingsT :
    ∀ bl : List (Tree × Tree), decodeBindingsT (encodeBindingsT bl) = some bl
  | [] => rfl
  | (v, a) :: rest => by simp [encodeBindingsT, decodeBindingsT, decodeBindingsT_encodeBindingsT rest]

theorem encodeBindingsT_of_decode {b : Tree} {bl : List (Tree × Tree)}
    (h : decodeBindingsT b = some bl) : b = encodeBindingsT bl := by
  unfold decodeBindingsT at h
  split at h
  · cases h; rfl
  · rename_i v a rest
    cases hd : decodeBindingsT rest with
    | none => rw [hd] at h; cases h
    | some bl' =>
        rw [hd] at h; cases h
        exact congrArg (bConsT v a) (encodeBindingsT_of_decode hd)
  · cases h
termination_by sizeOf b

theorem acyclic_of_acyclicMatchRes_ok {bl : List (Tree × Tree)} {bd : Tree}
    (h : AcyclicMatchRes (mrOkT (encodeBindingsT bl) bd)) : Acyclic bl := by
  generalize hmr : mrOkT (encodeBindingsT bl) bd = mr at h
  cases h with
  | none => cases hmr
  | fresh _ => cases hmr
  | ok hb =>
      simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hmr
      exact encodeBindingsT_injective hmr.1 ▸ hb

theorem acyclicMatchRes_of_fresh {f : Tree} (h : AcyclicMatchRes (mrFreshT f)) :
    AcyclicMatchRes f := by
  generalize hmr : mrFreshT f = mr at h
  cases h with
  | none => cases hmr
  | ok _ => cases hmr
  | fresh hf =>
      simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hmr
      exact hmr ▸ hf

/-- Exact bound-variable elimination on acyclic `MatchRes` trees (matching `elimMatchRes`). -/
def elimMatchResAcc (mr : Tree) (h : AcyclicMatchRes mr) (z : Tree) : Tree :=
  match mr with
  | .node (.operation 41 []) .nil => mrNoneT
  | .node (.operation 42 []) (.cons 1 f .nil) =>
      mrFreshT (elimMatchResAcc f (acyclicMatchRes_of_fresh h) (z.lift 0 1))
  | .node (.operation 43 []) (.cons 0 b (.cons 0 bd .nil)) =>
      match hdec : decodeBindingsT b with
      | some bl =>
          have hok : AcyclicMatchRes (mrOkT (encodeBindingsT bl) bd) :=
            cast (congrArg (fun b' => AcyclicMatchRes (mrOkT b' bd)) (encodeBindingsT_of_decode hdec)) h
          elimMatchOkVal z bl (acyclic_of_acyclicMatchRes_ok hok) bd
      | none => mrNoneT
  | _ => mrNoneT
termination_by sizeOf mr
decreasing_by
  simp

@[simp] theorem elimMatchResAcc_none (h : AcyclicMatchRes mrNoneT) (z : Tree) :
    elimMatchResAcc mrNoneT h z = mrNoneT := by
  rw [elimMatchResAcc]

@[simp] theorem elimMatchResAcc_fresh {f : Tree} (hf : AcyclicMatchRes f)
    (h : AcyclicMatchRes (mrFreshT f)) (z : Tree) :
    elimMatchResAcc (mrFreshT f) h z = mrFreshT (elimMatchResAcc f hf (z.lift 0 1)) := by
  conv_lhs => rw [elimMatchResAcc]

@[simp] theorem elimMatchResAcc_ok {bl : List (Tree × Tree)} {bd : Tree} (hb : Acyclic bl)
    (h : AcyclicMatchRes (mrOkT (encodeBindingsT bl) bd)) (z : Tree) :
    elimMatchResAcc (mrOkT (encodeBindingsT bl) bd) h z = elimMatchOkVal z bl hb bd := by
  conv_lhs => rw [elimMatchResAcc]
  dsimp only
  split
  · rename_i bl' hdec
    have hbl : bl = bl' := Option.some.inj ((decodeBindingsT_encodeBindingsT bl).symm.trans hdec)
    subst hbl; rfl
  · rename_i hdec; rw [decodeBindingsT_encodeBindingsT] at hdec; cases hdec

theorem elimMatchResAcc_irrel {mr : Tree} (h1 h2 : AcyclicMatchRes mr) (z : Tree) :
    elimMatchResAcc mr h1 z = elimMatchResAcc mr h2 z := rfl

theorem acyclic_elimMatchResAcc {mr : Tree} (h : AcyclicMatchRes mr) (z : Tree) :
    AcyclicMatchRes (elimMatchResAcc mr h z) := by
  induction h generalizing z with
  | none => rw [elimMatchResAcc_none]; exact .none
  | fresh hf ih => rw [elimMatchResAcc_fresh hf]; exact .fresh (ih (z.lift 0 1))
  | ok hb =>
      rw [elimMatchResAcc_ok hb]
      unfold elimMatchOkVal
      cases hlu : lookupList _ z with
      | none => exact .ok hb
      | some a => exact .ok (acyclic_elimVarBindings hb hlu)

/-- Number of leading `bind ^x. ...` constructors on a `Clause` tree. -/
def clauseDepth : Tree → Nat
  | .node (.operation 11 []) (.cons 1 c .nil) => clauseDepth c + 1
  | _ => 0

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
theorem clauseDepth_substitute_nonBind (σ : Nat → Tree)
    (hσ : ∀ i c, σ i ≠ bindT c) (t : Tree) : clauseDepth (t.substituteMany σ) = clauseDepth t := by
  cases t with
  | idx i =>
      rw [SignatureIndexedABT.Term.substituteMany_idx]
      change clauseDepth (σ i) = 0
      unfold clauseDepth
      split
      · rename_i c heq; exact absurd heq (hσ i c)
      · rfl
  | node hd fs =>
      cases hd with
      | operation k ss =>
          cases ss with
          | cons _ _ => simp [substitute_node, clauseDepth]
          | nil =>
              cases fs with
              | nil => simp [substitute_node, substitute_fields_nil, clauseDepth]
              | cons n c r =>
                  cases r with
                  | cons _ _ _ => simp [substitute_node, substitute_fields_cons, clauseDepth]
                  | nil =>
                      match k, n with
                      | 11, 1 =>
                          simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, clauseDepth]
                          have hσ' : ∀ i u, underBinders 1 σ i ≠ bindT u := by
                            intro i u
                            cases i with
                            | zero => rw [SignatureIndexedABT.Scheme.underBinders_below _ (by omega)]; intro h; cases h
                            | succ j =>
                                rw [SignatureIndexedABT.Scheme.underBinders_above _ (by omega)]
                                simp only [Nat.add_sub_cancel]
                                intro heq
                                cases hs : σ j with
                                | idx _ => rw [hs] at heq; simp [SignatureIndexedABT.Term.lift] at heq
                                | node hd' fs' =>
                                    rw [hs] at heq
                                    cases hd' with
                                    | operation m ss' =>
                                        cases ss' with
                                        | cons _ _ => cases heq
                                        | nil =>
                                            cases fs' with
                                            | nil => cases heq
                                            | cons n' c0 r' =>
                                                cases r' with
                                                | cons _ _ _ => cases heq
                                                | nil =>
                                                    simp only [SignatureIndexedABT.Term.lift,
                                                      SignatureIndexedABT.Term.Fields.lift,
                                                      SignatureIndexedABT.Term.node.injEq,
                                                      HeadCode.operation.injEq, Fields.cons.injEq, and_true] at heq
                                                    rcases heq with ⟨hm, hn', _⟩
                                                    subst hm hn'
                                                    exact hσ j c0 hs
                                    | _ => cases heq
                          rw [clauseDepth_substitute_nonBind (underBinders 1 σ) hσ' c]
                      | 11, 0 | 11, _ + 2 =>
                          simp [substitute_node, substitute_fields_cons, substitute_fields_nil, clauseDepth]
                      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | _ + 12, _ =>
                          simp [substitute_node, clauseDepth]
      | _ => simp [substitute_node, clauseDepth]
termination_by sizeOf t

theorem clauseDepth_open0 (c : Tree) :
    clauseDepth (c.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)])) = clauseDepth c := by
  refine clauseDepth_substitute_nonBind _ (fun i u => ?_) c
  cases i with
  | zero => intro h; cases h
  | succ k => simp [SignatureIndexedABT.Scheme.supplied]

/-- Exact higher-order clause matching function (matching `matchClause`), returning an acyclic `MatchRes`. -/
def matchClauseAux (bv : Nat → Bool) (cl arg : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    { out : Tree // AcyclicMatchRes out } :=
  match cl with
  | .node (.operation 10 []) (.cons 0 pat (.cons 0 rhs .nil)) =>
      match h : unifyVal bv bl hb pat arg with
      | none => Subtype.mk mrNoneT .none
      | some bl' => Subtype.mk (mrOkT (encodeBindingsT bl') rhs) (.ok (unifyVal_acyclic hb h))
  | .node (.operation 11 []) (.cons 1 c .nil) =>
      let r := matchClauseAux (liftBV 1 bv)
        (c.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]))
        (arg.lift 0 1) (liftBindings 1 bl) (acyclic_lift 1 hb)
      let r2 := elimMatchResAcc r.1 r.2 (.idx 0)
      let hr2 := acyclic_elimMatchResAcc r.2 (.idx 0)
      Subtype.mk (closeMatchResSpec r2) (acyclic_closeMatchResSpec hr2)
  | _ => Subtype.mk mrNoneT .none
termination_by clauseDepth cl
decreasing_by
  rw [clauseDepth_open0]; simp [clauseDepth]

/-- Exact higher-order clause matching value (matching `matchClause`). -/
def matchClauseVal (bv : Nat → Bool) (cl arg : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) : Tree :=
  (matchClauseAux bv cl arg bl hb).1

theorem acyclic_matchClauseVal (bv : Nat → Bool) (cl arg : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    AcyclicMatchRes (matchClauseVal bv cl arg bl hb) :=
  (matchClauseAux bv cl arg bl hb).2

theorem matchClauseVal_irrel {bv : Nat → Bool} {cl arg : Tree} {bl : List (Tree × Tree)}
    (hb1 hb2 : Acyclic bl) :
    matchClauseVal bv cl arg bl hb1 = matchClauseVal bv cl arg bl hb2 := rfl

/-- Exact higher-order entry-clause matching function (matching `matchEntryClause`). -/
def matchEntryClauseAux (bv : Nat → Bool) (e cl : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    { out : Tree // AcyclicMatchRes out } :=
  match e with
  | .node (.operation 15 []) (.cons 0 a .nil) => matchClauseAux bv cl a bl hb
  | .node (.operation 16 []) (.cons 1 e' .nil) =>
      let r := matchEntryClauseAux (liftBV 1 bv) e' (cl.lift 0 1) (liftBindings 1 bl) (acyclic_lift 1 hb)
      let r2 := elimMatchResAcc r.1 r.2 (.idx 0)
      let hr2 := acyclic_elimMatchResAcc r.2 (.idx 0)
      Subtype.mk (closeMatchResSpec r2) (acyclic_closeMatchResSpec hr2)
  | _ => Subtype.mk mrNoneT .none
termination_by sizeOf e

def matchEntryClauseVal (bv : Nat → Bool) (e cl : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) : Tree :=
  (matchEntryClauseAux bv e cl bl hb).1

theorem acyclic_matchEntryClauseVal (bv : Nat → Bool) (e cl : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    AcyclicMatchRes (matchEntryClauseVal bv e cl bl hb) :=
  (matchEntryClauseAux bv e cl bl hb).2

theorem matchEntryClauseVal_irrel {bv : Nat → Bool} {e cl : Tree} {bl : List (Tree × Tree)}
    (hb1 hb2 : Acyclic bl) :
    matchEntryClauseVal bv e cl bl hb1 = matchEntryClauseVal bv e cl bl hb2 := rfl

/-! ### Auxiliary lemmas for `HoldsDecl` and binder-rule soundness -/

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
mutual
theorem substituteMany_underBinders_supplied_nil (c d : Nat) :
    ∀ t : Tree, t.substituteMany (underBinders c (SignatureIndexedABT.Scheme.supplied d [])) = t.lift c d
  | .idx i => by
      rw [SignatureIndexedABT.Term.substituteMany_idx]
      by_cases hi : i < c
      · simp [SignatureIndexedABT.Scheme.underBinders_below _ hi, SignatureIndexedABT.Term.lift, hi]
      · rw [SignatureIndexedABT.Scheme.underBinders_above _ (by omega)]
        simp only [SignatureIndexedABT.Scheme.supplied, List.getElem?_nil, Option.getD_none,
          List.length_nil, Nat.sub_zero, SignatureIndexedABT.Scheme.lift_idx,
          SignatureIndexedABT.Term.lift, hi, ite_false]
        congr 1; omega
  | .node k fs => by
      simp only [substitute_node, SignatureIndexedABT.Term.lift]
      exact congrArg (SignatureIndexedABT.Term.node k) (substituteFields_underBinders_supplied_nil c d fs)

theorem substituteFields_underBinders_supplied_nil (c d : Nat) :
    ∀ fs : Fields HeadCode,
      substituteFields (underBinders c (SignatureIndexedABT.Scheme.supplied d [])) fs =
        SignatureIndexedABT.Term.Fields.lift c d fs
  | .nil => by simp [substitute_fields_nil, SignatureIndexedABT.Term.Fields.lift]
  | .cons n t r => by
      simp only [substitute_fields_cons, SignatureIndexedABT.Scheme.underBinders_underBinders,
        SignatureIndexedABT.Term.Fields.lift]
      exact congrArg₂ (Fields.cons n)
        (substituteMany_underBinders_supplied_nil (c + n) d t)
        (substituteFields_underBinders_supplied_nil c d r)
end

theorem substituteMany_supplied_nil (d : Nat) (t : Tree) :
    t.substituteMany (SignatureIndexedABT.Scheme.supplied d []) = t.lift 0 d := by
  simpa [Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns.underBinders_zero] using
    substituteMany_underBinders_supplied_nil 0 d t

theorem map_lift_zero (hs : List Tree) : hs.map (·.lift 0 0) = hs :=
  (List.map_congr_left fun t _ => SignatureIndexedABT.Scheme.lift_nothing t).trans (List.map_id _)

theorem encodeBindingsT_eq_bNil_iff {bl : List (Tree × Tree)} :
    encodeBindingsT bl = bNilT ↔ bl = [] := by
  cases bl with
  | nil => simp [encodeBindingsT]
  | cons p r => cases p; constructor <;> (intro h; cases h)

theorem encodeBindingsT_eq_bCons_iff {bl : List (Tree × Tree)} {v a rest : Tree} :
    encodeBindingsT bl = bConsT v a rest ↔ ∃ r, bl = (v, a) :: r ∧ rest = encodeBindingsT r := by
  cases bl with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h, _⟩; cases h
  | cons p r =>
      rcases p with ⟨w, b⟩
      constructor
      · intro h
        simp only [encodeBindingsT, SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq,
          true_and, and_true] at h
        obtain ⟨rfl, rfl, hr⟩ := h
        exact ⟨r, rfl, hr.symm⟩
      · rintro ⟨r', h, hr⟩; cases h; rw [hr]; rfl

theorem walkVal_ne_lit_tag {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl) {c : Tree}
    (hc : walkVal bl hb c = c) (ht : atomTagOf bv c = some .lit) : False := by
  unfold atomTagOf at ht
  cases hv : viewAtom bv c with
  | aLit u => exact walkVal_not_aLit bl hb c u (hc.trans (viewAtom_eq_aLit hv))
  | _ => simp [hv] at ht

theorem atomTagOf_ne_lit_of_some {bv : Nat → Bool} {a : Tree} {t : AtomTagVal}
    (ht : atomTagOf bv a = some t) (hne : t ≠ .lit) : ∀ u, a ≠ aLitT u := by
  rintro u rfl
  simp [atomTagOf, viewAtom] at ht
  exact hne ht.symm

theorem stripLitTopT_of_ne_aLit {a : Tree} (h : ∀ u, a ≠ aLitT u) : stripLitTopT a = a := by
  unfold stripLitTopT
  cases hv : viewRawAtom a with
  | aLit u => exact (h u (viewRawAtom_eq_aLit hv)).elim
  | _ => rfl

theorem wrapValT_idx (k : Nat) : wrapValT (.idx k) = .idx k := rfl

theorem pairKindOf_eq_varLeft_ne_var {t1 t2 : AtomTagVal} (h : pairKindOf t1 t2 = .varLeft) :
    t1 = .var ∧ t2 ≠ .var := by
  cases t1 <;> cases t2 <;> simp [pairKindOf] at h ⊢

theorem pairKindOf_eq_varRight_ne_var {t1 t2 : AtomTagVal} (h : pairKindOf t1 t2 = .varRight) :
    t1 ≠ .var ∧ t2 = .var := by
  cases t1 <;> cases t2 <;> simp [pairKindOf] at h ⊢

theorem bvOf_lift_fun (d : Nat) (hs : List Tree) : bvOf (hs.map (·.lift 0 d)) = liftBV d (bvOf hs) :=
  funext (bvOf_lift d hs)

theorem exists_bindings_of_acyclicMatchRes_ok {b bd : Tree}
    (h : AcyclicMatchRes (mrOkT b bd)) : ∃ bl, b = encodeBindingsT bl ∧ Acyclic bl := by
  generalize hmr : mrOkT b bd = mr at h
  cases h with
  | none => cases hmr
  | fresh _ => cases hmr
  | ok hb =>
      simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hmr
      exact ⟨_, hmr.1, hb⟩

theorem unifyThen_cons_cons {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {h1 t1 h2 t2 mb1 out : Tree}
    (h1eq : mb1 = encodeMaybeBindingsT (unifyVal bv bl hb h1 h2))
    (h2eq : (mb1 = mbNoneT → out = mbNoneT) ∧
            ∀ bl1 (hb1 : Acyclic bl1), mb1 = mbSomeT (encodeBindingsT bl1) →
              out = encodeMaybeBindingsT (unifyVal bv bl1 hb1 t1 t2)) :
    out = encodeMaybeBindingsT (unifyVal bv bl hb (consCellT h1 t1) (consCellT h2 t2)) := by
  cases hu : unifyVal bv bl hb h1 h2 with
  | none => rw [unifyVal_cons_cons_none hb hu]; exact h2eq.1 (h1eq.trans (by rw [hu]; rfl))
  | some bl1 => rw [unifyVal_cons_cons_some hb hu]; exact h2eq.2 bl1 (unifyVal_acyclic hb hu) (h1eq.trans (by rw [hu]; rfl))

theorem unifyThen_cons_expr {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {h t y ys mb1 out : Tree}
    (h1eq : mb1 = encodeMaybeBindingsT (unifyVal bv bl hb h y))
    (h2eq : (mb1 = mbNoneT → out = mbNoneT) ∧
            ∀ bl1 (hb1 : Acyclic bl1), mb1 = mbSomeT (encodeBindingsT bl1) →
              out = encodeMaybeBindingsT (unifyVal bv bl1 hb1 t (exprT ys))) :
    out = encodeMaybeBindingsT (unifyVal bv bl hb (consCellT h t) (exprT (aConsT y ys))) := by
  cases hu : unifyVal bv bl hb h y with
  | none => rw [unifyVal_cons_expr_cons_none hb hu]; exact h2eq.1 (h1eq.trans (by rw [hu]; rfl))
  | some bl1 => rw [unifyVal_cons_expr_cons_some hb hu]; exact h2eq.2 bl1 (unifyVal_acyclic hb hu) (h1eq.trans (by rw [hu]; rfl))

theorem unifyThen_expr_cons {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {x xs h t mb1 out : Tree}
    (h1eq : mb1 = encodeMaybeBindingsT (unifyVal bv bl hb x h))
    (h2eq : (mb1 = mbNoneT → out = mbNoneT) ∧
            ∀ bl1 (hb1 : Acyclic bl1), mb1 = mbSomeT (encodeBindingsT bl1) →
              out = encodeMaybeBindingsT (unifyVal bv bl1 hb1 (exprT xs) t)) :
    out = encodeMaybeBindingsT (unifyVal bv bl hb (exprT (aConsT x xs)) (consCellT h t)) := by
  cases hu : unifyVal bv bl hb x h with
  | none => rw [unifyVal_expr_cons_cons_none hb hu]; exact h2eq.1 (h1eq.trans (by rw [hu]; rfl))
  | some bl1 => rw [unifyVal_expr_cons_cons_some hb hu]; exact h2eq.2 bl1 (unifyVal_acyclic hb hu) (h1eq.trans (by rw [hu]; rfl))

theorem unifyListNext_cons_cons {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {x xs y ys mb1 out : Tree}
    (h1eq : mb1 = encodeMaybeBindingsT (unifyVal bv bl hb x y))
    (h2eq : (mb1 = mbNoneT → out = mbNoneT) ∧
            ∀ bl1 (hb1 : Acyclic bl1), mb1 = mbSomeT (encodeBindingsT bl1) →
              out = encodeMaybeBindingsT (unifyListVal bv bl1 hb1 xs ys)) :
    out = encodeMaybeBindingsT (unifyListVal bv bl hb (aConsT x xs) (aConsT y ys)) := by
  cases hu : unifyVal bv bl hb x y with
  | none => rw [unifyListVal_cons_cons_none hb hu]; exact h2eq.1 (h1eq.trans (by rw [hu]; rfl))
  | some bl1 => rw [unifyListVal_cons_cons_some hb hu]; exact h2eq.2 bl1 (unifyVal_acyclic hb hu) (h1eq.trans (by rw [hu]; rfl))

theorem derefBodyVal_body (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefBodyVal bl hb (bodyT a) = bodyT (derefAtomVal bl hb a) := by
  conv_lhs => rw [derefBodyVal]
theorem derefBodyVal_fresh (bl : List (Tree × Tree)) (hb : Acyclic bl) (b : Tree) :
    derefBodyVal bl hb (bodyFreshT b) = bodyFreshT (derefBodyVal (liftBindings 1 bl) (acyclic_lift 1 hb) b) := by
  conv_lhs => rw [derefBodyVal]
theorem derefClauseVal_rule (bl : List (Tree × Tree)) (hb : Acyclic bl) (p r : Tree) :
    derefClauseVal bl hb (ruleT p r) = ruleT (derefAtomVal bl hb p) (derefBodyVal bl hb r) := by
  conv_lhs => rw [derefClauseVal]
theorem derefClauseVal_bind (bl : List (Tree × Tree)) (hb : Acyclic bl) (c : Tree) :
    derefClauseVal bl hb (bindT c) = bindT (derefClauseVal (liftBindings 1 bl) (acyclic_lift 1 hb) c) := by
  conv_lhs => rw [derefClauseVal]
theorem derefConjVal_done (bl : List (Tree × Tree)) (hb : Acyclic bl) (a : Tree) :
    derefConjVal bl hb (cDoneT a) = cDoneT (derefAtomVal bl hb a) := by
  conv_lhs => rw [derefConjVal]
theorem derefConjVal_goal (bl : List (Tree × Tree)) (hb : Acyclic bl) (p rest : Tree) :
    derefConjVal bl hb (cGoalT p rest) = cGoalT (derefAtomVal bl hb p) (derefConjVal bl hb rest) := by
  conv_lhs => rw [derefConjVal]
theorem derefConjVal_bind (bl : List (Tree × Tree)) (hb : Acyclic bl) (c : Tree) :
    derefConjVal bl hb (cBindT c) = cBindT (derefConjVal (liftBindings 1 bl) (acyclic_lift 1 hb) c) := by
  conv_lhs => rw [derefConjVal]

theorem stripLitBodyT_body (a : Tree) : stripLitBodyT (bodyT a) = bodyT (stripLitT a) := by
  conv_lhs => rw [stripLitBodyT]
theorem stripLitBodyT_fresh (b : Tree) : stripLitBodyT (bodyFreshT b) = bodyFreshT (stripLitBodyT b) := by
  conv_lhs => rw [stripLitBodyT]
theorem stripLitClauseT_rule (p bd : Tree) :
    stripLitClauseT (ruleT p bd) = ruleT (stripLitT p) (stripLitBodyT bd) := by
  conv_lhs => rw [stripLitClauseT]
theorem stripLitClauseT_bind (c : Tree) : stripLitClauseT (bindT c) = bindT (stripLitClauseT c) := by
  conv_lhs => rw [stripLitClauseT]
theorem stripLitConjT_done (a : Tree) : stripLitConjT (cDoneT a) = cDoneT (stripLitT a) := by
  conv_lhs => rw [stripLitConjT]
theorem stripLitConjT_goal (p rest : Tree) :
    stripLitConjT (cGoalT p rest) = cGoalT (stripLitT p) (stripLitConjT rest) := by
  conv_lhs => rw [stripLitConjT]
theorem stripLitConjT_bind (c : Tree) : stripLitConjT (cBindT c) = cBindT (stripLitConjT c) := by
  conv_lhs => rw [stripLitConjT]

theorem substVarBodyT_body (z r a : Tree) : substVarBodyT z r (bodyT a) = bodyT (substVarAtomT z r a) := by
  conv_lhs => rw [substVarBodyT]
theorem substVarBodyT_fresh (z r b : Tree) :
    substVarBodyT z r (bodyFreshT b) = bodyFreshT (substVarBodyT (z.lift 0 1) (r.lift 0 1) b) := by
  conv_lhs => rw [substVarBodyT]
theorem substVarClauseT_rule (z r p b : Tree) :
    substVarClauseT z r (ruleT p b) = ruleT (substVarAtomT z r p) (substVarBodyT z r b) := by
  conv_lhs => rw [substVarClauseT]
theorem substVarClauseT_bind (z r c : Tree) :
    substVarClauseT z r (bindT c) = bindT (substVarClauseT (z.lift 0 1) (r.lift 0 1) c) := by
  conv_lhs => rw [substVarClauseT]
theorem substVarConjT_done (z r a : Tree) : substVarConjT z r (cDoneT a) = cDoneT (substVarAtomT z r a) := by
  conv_lhs => rw [substVarConjT]
theorem substVarConjT_goal (z r p rest : Tree) :
    substVarConjT z r (cGoalT p rest) = cGoalT (substVarAtomT z r p) (substVarConjT z r rest) := by
  conv_lhs => rw [substVarConjT]
theorem substVarConjT_bind (z r c : Tree) :
    substVarConjT z r (cBindT c) = cBindT (substVarConjT (z.lift 0 1) (r.lift 0 1) c) := by
  conv_lhs => rw [substVarConjT]
theorem substEntryVarT_item (z r a : Tree) : substEntryVarT z r (itemT a) = itemT (substVarAtomT z r a) := by
  conv_lhs => rw [substEntryVarT]
theorem substEntryVarT_bind (z r e : Tree) :
    substEntryVarT z r (itemBindT e) = itemBindT (substEntryVarT (z.lift 0 1) (r.lift 0 1) e) := by
  conv_lhs => rw [substEntryVarT]

theorem matchClauseVal_rule (bv : Nat → Bool) (pat rhs arg : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    matchClauseVal bv (ruleT pat rhs) arg bl hb =
      match unifyVal bv bl hb pat arg with
      | none => mrNoneT
      | some bl' => mrOkT (encodeBindingsT bl') rhs := by
  unfold matchClauseVal
  conv_lhs => rw [matchClauseAux]
  split <;> rename_i h <;> simp [h]

theorem mkMatchRes_of_unifyVal {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {pat rhs arg mb out : Tree}
    (h1 : mb = encodeMaybeBindingsT (unifyVal bv bl hb pat arg))
    (h2 : (mb = mbNoneT → out = mrNoneT) ∧ ∀ b, mb = mbSomeT b → out = mrOkT b rhs) :
    out = matchClauseVal bv (ruleT pat rhs) arg bl hb := by
  rw [matchClauseVal_rule]
  cases hu : unifyVal bv bl hb pat arg with
  | none => exact h2.1 (h1.trans (by rw [hu]; rfl))
  | some bl' => exact h2.2 (encodeBindingsT bl') (h1.trans (by rw [hu]; rfl))

theorem matchClauseVal_bind (bv : Nat → Bool) (c arg : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    let r := matchClauseVal (liftBV 1 bv)
      (c.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]))
      (arg.lift 0 1) (liftBindings 1 bl) (acyclic_lift 1 hb)
    let hr := acyclic_matchClauseVal (liftBV 1 bv)
      (c.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]))
      (arg.lift 0 1) (liftBindings 1 bl) (acyclic_lift 1 hb)
    matchClauseVal bv (bindT c) arg bl hb = closeMatchResSpec (elimMatchResAcc r hr (.idx 0)) := by
  dsimp only
  unfold matchClauseVal
  conv_lhs => rw [matchClauseAux]

theorem matchEntryClauseVal_item (bv : Nat → Bool) (a cl : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    matchEntryClauseVal bv (itemT a) cl bl hb = matchClauseVal bv cl a bl hb := by
  unfold matchEntryClauseVal matchClauseVal
  conv_lhs => rw [matchEntryClauseAux]

theorem matchEntryClauseVal_itemBind (bv : Nat → Bool) (e cl : Tree) (bl : List (Tree × Tree)) (hb : Acyclic bl) :
    let r := matchEntryClauseVal (liftBV 1 bv) e (cl.lift 0 1) (liftBindings 1 bl) (acyclic_lift 1 hb)
    let hr := acyclic_matchEntryClauseVal (liftBV 1 bv) e (cl.lift 0 1) (liftBindings 1 bl) (acyclic_lift 1 hb)
    matchEntryClauseVal bv (itemBindT e) cl bl hb = closeMatchResSpec (elimMatchResAcc r hr (.idx 0)) := by
  dsimp only
  unfold matchEntryClauseVal
  conv_lhs => rw [matchEntryClauseAux]

/-! ### Exact mathematical semantics on `Tree` (`HoldsDecl`, `HoldsTree`, `ValidSeq`) -/

/-- Per-judgment semantic specification for all 53 declared judgments of `HOClause.module`,
dispatched via balanced binary branching for fast O(log 53) kernel reduction. -/
def HoldsDecl (hs : List Tree) (i : Nat) (args : Fields HeadCode) : Prop :=
  if i < 26 then
    if i < 13 then
      if i < 6 then
        if i = 0 then match args with | .cons 0 a .nil => ∃ k, a = .idx k ∧ bvOf hs k = true | _ => True
        else if i = 1 then match args with | .cons 0 a .nil => ∃ k, a = .idx k ∧ lvOf hs k = true | _ => True
        else if i = 2 then match args with | .cons 0 a .nil => ∀ xs, a ≠ exprT xs | _ => True
        else if i = 3 then match args with | .cons 0 a (.cons 0 tg .nil) => ∃ t, atomTagOf (bvOf hs) a = some t ∧ tg = atomTagT t | _ => True
        else if i = 4 then match args with | .cons 0 a (.cons 0 b .nil) => a ≠ b | _ => True
        else match args with | .cons 0 a (.cons 0 b .nil) => a ≠ b | _ => True
      else
        if i = 6 then match args with | .cons 0 b (.cons 0 v (.cons 0 out .nil)) => ∀ bl, b = encodeBindingsT bl → out = lookupT (lookupList bl v) | _ => True
        else if i = 7 then match args with | .cons 0 b (.cons 0 a (.cons 0 out .nil)) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = walkVal bl hb a | _ => True
        else if i = 8 then match args with | .cons 0 lu (.cons 0 b (.cons 0 v (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → lu = lookupT (lookupList bl v) → out = walkVal bl hb (varT v) | _ => True
        else if i = 9 then match args with | .cons 0 v (.cons 0 b (.cons 0 a (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = occursT (occursVal (bvOf hs) bl hb v a) | _ => True
        else if i = 10 then match args with | .cons 0 v (.cons 0 b (.cons 0 a (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → walkVal bl hb a = a → out = occursT (occursVal (bvOf hs) bl hb v a) | _ => True
        else if i = 11 then match args with | .cons 0 v (.cons 0 b (.cons 0 xs (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = occursT (occursListVal (bvOf hs) bl hb v xs) | _ => True
        else match args with | .cons 0 r (.cons 0 v (.cons 0 b (.cons 0 t (.cons 0 out .nil)))) => ∀ bl (hb : Acyclic bl) r0, r = occursT r0 → b = encodeBindingsT bl → out = occursT (r0 || occursVal (bvOf hs) bl hb v t) | _ => True
    else
      if i < 19 then
        if i = 13 then match args with | .cons 0 r (.cons 0 v (.cons 0 b (.cons 0 xs (.cons 0 out .nil)))) => ∀ bl (hb : Acyclic bl) r0, r = occursT r0 → b = encodeBindingsT bl → out = occursT (r0 || occursListVal (bvOf hs) bl hb v xs) | _ => True
        else if i = 14 then match args with | .cons 0 r (.cons 0 v (.cons 0 a (.cons 0 b (.cons 0 out .nil)))) => ∀ bl r0, r = occursT r0 → b = encodeBindingsT bl → out = encodeMaybeBindingsT (if r0 then none else some ((v, a) :: bl)) | _ => True
        else if i = 15 then match args with | .cons 0 t1 (.cons 0 t2 (.cons 0 pk .nil)) => ∀ a1 a2, t1 = atomTagT a1 → t2 = atomTagT a2 → pk = pairKindT (pairKindOf a1 a2) | _ => True
        else if i = 16 then match args with | .cons 0 a (.cons 0 c (.cons 0 b (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = encodeMaybeBindingsT (unifyVal (bvOf hs) bl hb a c) | _ => True
        else if i = 17 then match args with | .cons 0 pk (.cons 0 a (.cons 0 c (.cons 0 b (.cons 0 out .nil)))) => ∀ bl (hb : Acyclic bl) t1 t2, b = encodeBindingsT bl → walkVal bl hb a = a → walkVal bl hb c = c → atomTagOf (bvOf hs) a = some t1 → atomTagOf (bvOf hs) c = some t2 → pk = pairKindT (pairKindOf t1 t2) → out = encodeMaybeBindingsT (unifyVal (bvOf hs) bl hb a c) | _ => True
        else match args with | .cons 0 v (.cons 0 w (.cons 0 b (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → lookupList bl v = none → lookupList bl w = none → out = encodeMaybeBindingsT (unifyVal (bvOf hs) bl hb (varT v) (varT w)) | _ => True
      else
        if i = 19 then match args with | .cons 0 a (.cons 0 c (.cons 0 b (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → walkVal bl hb a = a → walkVal bl hb c = c → out = encodeMaybeBindingsT (unifyVal (bvOf hs) bl hb a c) | _ => True
        else if i = 20 then match args with | .cons 0 h (.cons 0 t (.cons 0 ys (.cons 0 b (.cons 0 out .nil)))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = encodeMaybeBindingsT (unifyVal (bvOf hs) bl hb (consCellT h t) (exprT ys)) | _ => True
        else if i = 21 then match args with | .cons 0 xs (.cons 0 h (.cons 0 t (.cons 0 b (.cons 0 out .nil)))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = encodeMaybeBindingsT (unifyVal (bvOf hs) bl hb (exprT xs) (consCellT h t)) | _ => True
        else if i = 22 then match args with | .cons 0 xs (.cons 0 ys (.cons 0 b (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = encodeMaybeBindingsT (unifyListVal (bvOf hs) bl hb xs ys) | _ => True
        else if i = 23 then match args with | .cons 0 mb (.cons 0 xs (.cons 0 ys (.cons 0 out .nil))) => (mb = mbNoneT → out = mbNoneT) ∧ ∀ bl (hb : Acyclic bl), mb = mbSomeT (encodeBindingsT bl) → out = encodeMaybeBindingsT (unifyListVal (bvOf hs) bl hb xs ys) | _ => True
        else if i = 24 then match args with | .cons 0 mb (.cons 0 a (.cons 0 c (.cons 0 out .nil))) => (mb = mbNoneT → out = mbNoneT) ∧ ∀ bl (hb : Acyclic bl), mb = mbSomeT (encodeBindingsT bl) → out = encodeMaybeBindingsT (unifyVal (bvOf hs) bl hb a c) | _ => True
        else match args with | .cons 0 h (.cons 0 t (.cons 0 out .nil)) => out = mkConsT h t | _ => True
  else
    if i < 39 then
      if i < 32 then
        if i = 26 then match args with | .cons 0 b (.cons 0 a (.cons 0 out .nil)) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = derefAtomVal bl hb a | _ => True
        else if i = 27 then match args with | .cons 0 lu (.cons 0 b (.cons 0 v (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → lu = lookupT (lookupList bl v) → out = derefAtomVal bl hb (varT v) | _ => True
        else if i = 28 then match args with | .cons 0 b (.cons 0 xs (.cons 0 ys .nil)) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → ys = derefAtomsVal bl hb xs | _ => True
        else if i = 29 then match args with | .cons 0 b (.cons 0 bd (.cons 0 bd2 .nil)) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → bd2 = derefBodyVal bl hb bd | _ => True
        else if i = 30 then match args with | .cons 0 b (.cons 0 cl (.cons 0 cl2 .nil)) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → cl2 = derefClauseVal bl hb cl | _ => True
        else match args with | .cons 0 b (.cons 0 cj (.cons 0 cj2 .nil)) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → cj2 = derefConjVal bl hb cj | _ => True
      else
        if i = 32 then match args with | .cons 0 a (.cons 0 out .nil) => out = wrapValT a | _ => True
        else if i = 33 then match args with | .cons 0 a (.cons 0 out .nil) => out = stripLitTopT a | _ => True
        else if i = 34 then match args with | .cons 0 a (.cons 0 out .nil) => out = stripLitT a | _ => True
        else if i = 35 then match args with | .cons 0 xs (.cons 0 ys .nil) => ys = stripLitAtomsT xs | _ => True
        else if i = 36 then match args with | .cons 0 bd (.cons 0 bd2 .nil) => bd2 = stripLitBodyT bd | _ => True
        else if i = 37 then match args with | .cons 0 cl (.cons 0 cl2 .nil) => cl2 = stripLitClauseT cl | _ => True
        else match args with | .cons 0 cj (.cons 0 cj2 .nil) => cj2 = stripLitConjT cj | _ => True
    else
      if i < 46 then
        if i = 39 then match args with | .cons 0 z (.cons 0 r (.cons 0 a (.cons 0 a2 .nil))) => a2 = substVarAtomT z r a | _ => True
        else if i = 40 then match args with | .cons 0 z (.cons 0 r (.cons 0 xs (.cons 0 ys .nil))) => ys = substVarAtomsT z r xs | _ => True
        else if i = 41 then match args with | .cons 0 z (.cons 0 r (.cons 0 bd (.cons 0 bd2 .nil))) => bd2 = substVarBodyT z r bd | _ => True
        else if i = 42 then match args with | .cons 0 z (.cons 0 r (.cons 0 cl (.cons 0 cl2 .nil))) => cl2 = substVarClauseT z r cl | _ => True
        else if i = 43 then match args with | .cons 0 z (.cons 0 r (.cons 0 cj (.cons 0 cj2 .nil))) => cj2 = substVarConjT z r cj | _ => True
        else if i = 44 then match args with | .cons 0 z (.cons 0 r (.cons 0 e (.cons 0 e2 .nil))) => e2 = substEntryVarT z r e | _ => True
        else match args with | .cons 0 z (.cons 0 r (.cons 0 b (.cons 0 b2 .nil))) => ∀ bl, b = encodeBindingsT bl → b2 = encodeBindingsT (elimVarBindingsList z r bl) | _ => True
      else
        if i = 46 then match args with | .cons 0 z (.cons 0 mr (.cons 0 out .nil)) => ∀ hmr : AcyclicMatchRes mr, out = elimMatchResAcc mr hmr z | _ => True
        else if i = 47 then match args with | .cons 0 lu (.cons 0 z (.cons 0 b (.cons 0 bd (.cons 0 out .nil)))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → lu = lookupT (lookupList bl z) → out = elimMatchOkVal z bl hb bd | _ => True
        else if i = 48 then match args with | .cons 0 arg (.cons 0 out .nil) => ∀ f, arg = varArrowMrT f → out = closeMatchResSpec f | _ => True
        else if i = 49 then match args with | .cons 0 mb (.cons 0 bd (.cons 0 out .nil)) => (mb = mbNoneT → out = mrNoneT) ∧ ∀ b, mb = mbSomeT b → out = mrOkT b bd | _ => True
        else if i = 50 then match args with | .cons 0 cl (.cons 0 arg (.cons 0 b (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = matchClauseVal (bvOf hs) cl arg bl hb | _ => True
        else if i = 51 then match args with | .cons 0 e (.cons 0 cl (.cons 0 b (.cons 0 out .nil))) => ∀ bl (hb : Acyclic bl), b = encodeBindingsT bl → out = matchEntryClauseVal (bvOf hs) e cl bl hb | _ => True
        else match args with | .cons 0 arg (.cons 0 out .nil) => ∀ f, arg = varArrowAnsT f → out = closeFreshSpec f | _ => True

/-- Exact mathematical specification for every judgment of `HOClause.module`, stated on `Tree`. -/
def HoldsTree (hs : List Tree) : Tree → Prop
  | .node (.judgment i sorts) args =>
      if i = 56 then
        match args with | .cons 0 l (.cons 0 r .nil) => l ≠ r | _ => True
      else if i < 53 then
        match sorts with | [] => HoldsDecl hs i args | _ => True
      else True
  | _ => True

/-- Coded-sequent validity: under binder-clean hypotheses, `HoldsTree` holds of the conclusion. -/
def ValidSeq (q : SequentCode) : Prop :=
  BinderClean q.hypotheses → HoldsTree q.hypotheses q.conclusion

theorem holdsTree_of_not_relevant (hs : List Tree) {t : Tree} (h : ¬ RelevantTree t) :
    HoldsTree hs t := by
  cases t with
  | idx _ => trivial
  | node head args =>
      cases head with
      | judgment i sorts =>
          have h56 : i ≠ 56 := fun he => h (Or.inr he)
          have h53 : ¬(i < 53) := fun hl => h (Or.inl hl)
          simp only [HoldsTree, ite_eq_right h56, ite_eq_right h53]
      | _ => trivial

theorem validSeq_assumed (Γ : List SortCode) (hs : List Tree) (t : Tree) (hmem : t ∈ hs) :
    ValidSeq ⟨Γ, hs, t⟩ := by
  intro hclean
  rcases hclean.1 t hmem with hnr | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact holdsTree_of_not_relevant hs hnr
  · change ∃ j, SignatureIndexedABT.Term.idx k = .idx j ∧ bvOf hs j = true
    exact ⟨k, rfl, (bvOf_eq_true_iff hs k).mpr hmem⟩
  · change ∃ j, SignatureIndexedABT.Term.idx k = .idx j ∧ lvOf hs j = true
    exact ⟨k, rfl, (lvOf_eq_true_iff hs k).mpr hmem⟩

/-- For any plain inference rule, `c.Keeps ValidSeq` reduces directly to `HoldsTree` on pure trees
with access to `hs` and `BinderClean hs`. -/
theorem keeps_validSeq_of_plain {c : InferenceCode} (hplain : c.isPlain = true)
    (h : ∀ (sorts : List SortCode) (values : List Tree) (hs : List Tree),
      BinderClean hs →
      (∀ a ∈ c.premises, HoldsTree hs (instanceOf sorts values 0 a.judgment)) →
      HoldsTree hs (instanceOf sorts values 0 c.conclusion)) :
    c.Keeps ValidSeq := by
  intro sorts values Γ hs hprem hclean
  apply h sorts values hs hclean
  intro a ha
  have hba := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hplain).2 a ha
  obtain ⟨hbind, hhyp⟩ := Bool.and_eq_true_iff.mp hba
  have hb0 : a.binders = [] := List.isEmpty_iff.mp hbind
  have hh0 : a.hypotheses = [] := List.isEmpty_iff.mp hhyp
  have hseq := hprem a ha
  unfold PremiseCode.sequent at hseq
  rw [hb0, hh0] at hseq
  simp only [List.length_nil, List.map_nil, List.nil_append, map_lift_zero] at hseq
  exact hseq hclean

theorem keeps_list_of_plain {cs : List InferenceCode} (hplain : ∀ c ∈ cs, c.isPlain = true)
    (h : ∀ c ∈ cs, ∀ (sorts : List SortCode) (values : List Tree) (hs : List Tree),
      BinderClean hs →
      (∀ a ∈ c.premises, HoldsTree hs (instanceOf sorts values 0 a.judgment)) →
      HoldsTree hs (instanceOf sorts values 0 c.conclusion)) :
    ∀ c ∈ cs, c.Keeps ValidSeq :=
  fun c hc => keeps_validSeq_of_plain (hplain c hc) (h c hc)

macro "expand_keeps" grp:ident : tactic => `(tactic| (
  refine keeps_list_of_plain (by decide +kernel) ?_
  simp only [$grp:ident, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_implies, instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
    SortCode.subst, List.map_nil, List.map_cons, here, Nat.reduceAdd]
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]))

macro "expand_keeps_general" grp:ident : tactic => `(tactic| (
  simp only [$grp:ident, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_implies, InferenceCode.Keeps, PremiseCode.sequent, ValidSeq,
    List.map_nil, List.map_cons, List.length_nil, List.length_cons, List.nil_append, List.cons_append,
    instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, SortCode.subst,
    Nat.reduceAdd, here, substituteMany_supplied_nil, SignatureIndexedABT.Scheme.lift_nothing,
    supplied_one_idx0, map_lift_zero, List.map_id']
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]))

/-! ### Soundness of all 168 rules in 8 modular groups -/

theorem valid_group1 : ∀ c ∈ group1Codes, c.Keeps ValidSeq := by
  expand_keeps group1Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 DifferentAtom
    intro _ _ _ _ hp; exact hp
  · -- 1 DistinctName
    intro _ _ _ _ hp; exact hp
  · -- 2 NonExprSym
    intro _ _ _ _ xs h; cases h
  · -- 3 NonExprVar
    intro _ _ _ _ xs h; cases h
  · -- 4 NonExprVal
    intro _ _ _ _ xs h; cases h
  · -- 5 NonExprCons
    intro _ _ _ _ xs h; cases h
  · -- 6 NonExprLit
    intro _ _ _ _ xs h; cases h
  · -- 7 NonExprBinder
    intro _ _ _ _ ⟨k, hk, _⟩ xs h; rw [hk] at h; cases h
  · -- 8 TagSym
    intro _ _ _ _; exact ⟨.sym, rfl, rfl⟩
  · -- 9 TagVar
    intro _ _ _ _; exact ⟨.var, rfl, rfl⟩
  · -- 10 TagVal
    intro _ _ _ _; exact ⟨.val, rfl, rfl⟩
  · -- 11 TagExpr
    intro _ _ _ _; exact ⟨.expr, rfl, rfl⟩
  · -- 12 TagCons
    intro _ _ _ _; exact ⟨.cons, rfl, rfl⟩
  · -- 13 TagLit
    intro _ _ _ _; exact ⟨.lit, rfl, rfl⟩
  · -- 14 TagBinder
    intro _ _ _ _ ⟨k, hk, hbv⟩
    exact ⟨.binder, by rw [hk]; simp [atomTagOf, viewAtom, hbv], rfl⟩
  · -- 15 LookupNil
    intro _ _ _ _ bl hbl; obtain rfl := encodeBindingsT_eq_bNil_iff.mp hbl.symm; rfl
  · -- 16 LookupHit
    intro _ _ _ _ bl hbl
    obtain ⟨r, rfl, _⟩ := encodeBindingsT_eq_bCons_iff.mp hbl.symm
    simp [lookupList, lookupT]
  · -- 17 LookupMiss
    intro _ _ _ _ ⟨hp, hne⟩ bl hbl
    obtain ⟨r, rfl, hr⟩ := encodeBindingsT_eq_bCons_iff.mp hbl.symm
    simp only [lookupList, hne, ite_false]
    exact hp r hr
  · -- 18 WalkVarNil
    intro _ _ _ _ bl hb hbl
    obtain rfl := encodeBindingsT_eq_bNil_iff.mp hbl.symm
    exact (walkVal_var_none hb rfl).symm
  · -- 19 WalkVarCons
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl
    exact hp2 bl hb hbl (hp1 bl hbl)
  · -- 20 WalkStepNone
    intro _ _ _ _ bl hb _ hlu
    exact (walkVal_var_none hb (lookupT_injective (a₂ := none) hlu.symm)).symm
  · -- 21 WalkStepSome
    intro _ _ _ _ hp bl hb hbl hlu
    rw [walkVal_var_some hb (lookupT_injective (a₂ := some _) hlu.symm)]
    exact hp bl hb hbl
  · -- 22 WalkSym
    intro _ _ _ _ bl hb _; exact (walkVal_sym bl hb _).symm
  · -- 23 WalkVal
    intro _ _ _ _ bl hb _; exact (walkVal_val bl hb _).symm
  · -- 24 WalkExpr
    intro _ _ _ _ bl hb _; exact (walkVal_expr bl hb _).symm
  · -- 25 WalkCons
    intro _ _ _ _ bl hb _; exact (walkVal_consCell bl hb _ _).symm
  · -- 26 WalkLit
    intro _ _ _ _ hp bl hb hbl; rw [walkVal_aLit]; exact hp bl hb hbl
  · -- 27 WalkBinder
    intro _ _ _ _ ⟨k, hk, _⟩ bl hb _; rw [hk, walkVal_idx]
  · -- 28 WalkLocal
    intro _ _ _ _ ⟨k, hk, _⟩ bl hb _; rw [hk, walkVal_idx]

theorem valid_group2 : ∀ c ∈ group2Codes, c.Keeps ValidSeq := by
  expand_keeps group2Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 29 OccursIn
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl
    have hwa := hp1 bl hb hbl
    rw [hp2 bl hb hbl (hwa ▸ walkVal_idempotent bl hb _), hwa, occursVal_walkVal]
  · -- 30 OccursWalkedHit
    intro _ _ _ _ bl hb _ hwalk
    rw [occursVal_var_hit hb (walkVal_var_unbound hb hwalk)]; rfl
  · -- 31 OccursWalkedDiffVar
    intro _ _ _ _ hne bl hb _ hwalk
    rw [occursVal_var_diff hb hne (walkVal_var_unbound hb hwalk)]; rfl
  · -- 32 OccursWalkedSym
    intro _ _ _ _ bl hb _ _; rw [occursVal_sym]; rfl
  · -- 33 OccursWalkedVal
    intro _ _ _ _ bl hb _ _; rw [occursVal_val]; rfl
  · -- 34 OccursWalkedBinder
    intro _ _ _ _ ⟨k, hk, hbv⟩ bl hb _ _
    rw [hk, occursVal_idx, hbv]; rfl
  · -- 35 OccursWalkedLocal
    intro _ _ _ hclean ⟨k, hk, hlv⟩ bl hb _ _
    rw [hk, occursVal_idx, bvOf_false_of_lvOf hclean hlv]; rfl
  · -- 36 OccursWalkedExpr
    intro _ _ _ _ hp bl hb hbl _
    rw [occursVal_expr]; exact hp bl hb hbl
  · -- 37 OccursWalkedCons
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl _
    rw [occursVal_consCell]; exact hp2 bl hb _ (hp1 bl hb hbl) hbl
  · -- 38 OccursListNil
    intro _ _ _ _ bl hb _; rw [occursListVal_nil]; rfl
  · -- 39 OccursListCons
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl
    rw [occursListVal_cons]; exact hp2 bl hb _ (hp1 bl hb hbl) hbl
  · -- 40 OccursNextYes
    intro _ _ _ _ bl hb r0 hr _
    obtain rfl := occursT_injective (a₂ := true) hr.symm; rfl
  · -- 41 OccursNextNo
    intro _ _ _ _ hp bl hb r0 hr hbl
    obtain rfl := occursT_injective (a₂ := false) hr.symm
    simpa using hp bl hb hbl
  · -- 42 OccursListNextYes
    intro _ _ _ _ bl hb r0 hr _
    obtain rfl := occursT_injective (a₂ := true) hr.symm; rfl
  · -- 43 OccursListNextNo
    intro _ _ _ _ hp bl hb r0 hr hbl
    obtain rfl := occursT_injective (a₂ := false) hr.symm
    simpa using hp bl hb hbl
  · -- 44 BindNoOccurs
    intro _ _ _ _ bl r0 hr hbl
    obtain rfl := occursT_injective (a₂ := false) hr.symm
    rw [hbl]; rfl
  · -- 45 BindYesOccurs
    intro _ _ _ _ bl r0 hr _
    obtain rfl := occursT_injective (a₂ := true) hr.symm; rfl

theorem valid_group3 : ∀ c ∈ group3Codes, c.Keeps ValidSeq := by
  expand_keeps group3Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 46 PairKindVarVar
    intro _ _ _ _ a1 a2 h1 h2
    obtain rfl := atomTagT_injective (a₂ := .var) h1.symm
    obtain rfl := atomTagT_injective (a₂ := .var) h2.symm; rfl
  · -- 47 PairKindVarLeft
    intro _ _ _ _ hne a1 a2 h1 h2
    obtain rfl := atomTagT_injective (a₂ := .var) h1.symm
    have h2' : a2 ≠ .var := fun he => hne (h2.trans (congrArg atomTagT he))
    cases a2 <;> simp [pairKindOf, pairKindT] at h2' ⊢
  · -- 48 PairKindVarRight
    intro _ _ _ _ hne a1 a2 h1 h2
    obtain rfl := atomTagT_injective (a₂ := .var) h2.symm
    have h1' : a1 ≠ .var := fun he => hne (h1.trans (congrArg atomTagT he))
    cases a1 <;> simp [pairKindOf, pairKindT] at h1' ⊢
  · -- 49 PairKindSame
    intro _ _ _ _ hne a1 a2 h1 h2
    obtain rfl := atomTagT_injective (h1.symm.trans h2)
    have h1' : a1 ≠ .var := fun he => hne (h1.trans (congrArg atomTagT he))
    cases a1 <;> simp [pairKindOf, pairKindT] at h1' ⊢
  · -- 50 PairKindConsExpr
    intro _ _ _ _ a1 a2 h1 h2
    obtain rfl := atomTagT_injective (a₂ := .cons) h1.symm
    obtain rfl := atomTagT_injective (a₂ := .expr) h2.symm; rfl
  · -- 51 PairKindExprCons
    intro _ _ _ _ a1 a2 h1 h2
    obtain rfl := atomTagT_injective (a₂ := .expr) h1.symm
    obtain rfl := atomTagT_injective (a₂ := .cons) h2.symm; rfl
  · -- 52 PairKindDiffOther
    intro _ _ _ _ ⟨hne12, hne1v, hne2v, hne1c, hne1e⟩ a1 a2 h1 h2
    have h12 : a1 ≠ a2 := fun he => hne12 (h1.trans ((congrArg atomTagT he).trans h2.symm))
    have h1v : a1 ≠ .var := fun he => hne1v (h1.trans (congrArg atomTagT he))
    have h2v : a2 ≠ .var := fun he => hne2v (h2.trans (congrArg atomTagT he))
    have h1c : a1 ≠ .cons := fun he => hne1c (h1.trans (congrArg atomTagT he))
    have h1e : a1 ≠ .expr := fun he => hne1e (h1.trans (congrArg atomTagT he))
    cases a1 <;> cases a2 <;> simp [pairKindOf, pairKindT] at h12 h1v h2v h1c h1e ⊢
  · -- 53 PairKindDiffCons
    intro _ _ _ _ ⟨hne2v, hne2c, hne2e⟩ a1 a2 h1 h2
    obtain rfl := atomTagT_injective (a₂ := .cons) h1.symm
    have h2v : a2 ≠ .var := fun he => hne2v (h2.trans (congrArg atomTagT he))
    have h2c : a2 ≠ .cons := fun he => hne2c (h2.trans (congrArg atomTagT he))
    have h2e : a2 ≠ .expr := fun he => hne2e (h2.trans (congrArg atomTagT he))
    cases a2 <;> simp [pairKindOf, pairKindT] at h2v h2c h2e ⊢
  · -- 54 PairKindDiffExpr
    intro _ _ _ _ ⟨hne2v, hne2e, hne2c⟩ a1 a2 h1 h2
    obtain rfl := atomTagT_injective (a₂ := .expr) h1.symm
    have h2v : a2 ≠ .var := fun he => hne2v (h2.trans (congrArg atomTagT he))
    have h2e : a2 ≠ .expr := fun he => hne2e (h2.trans (congrArg atomTagT he))
    have h2c : a2 ≠ .cons := fun he => hne2c (h2.trans (congrArg atomTagT he))
    cases a2 <;> simp [pairKindOf, pairKindT] at h2v h2e h2c ⊢
  · -- 55 Unify
    intro _ _ _ _ ⟨hp1, hp2, ⟨t1, ht1, ht1eq⟩, ⟨t2, ht2, ht2eq⟩, hp5, hp6⟩ bl hb hbl
    have ha1 := hp1 bl hb hbl
    have hc1 := hp2 bl hb hbl
    have hpk := hp5 t1 t2 ht1eq ht2eq
    have hout := hp6 bl hb t1 t2 hbl (ha1 ▸ walkVal_idempotent bl hb _) (hc1 ▸ walkVal_idempotent bl hb _) ht1 ht2 hpk
    rw [hout, ha1, hc1, ← unifyVal_walk_eq]
  · -- 56 UnifyByKindVarVar
    intro _ _ _ _ hp bl hb _ _ hbl hwa hwc _ _ _
    exact hp bl hb hbl (walkVal_var_unbound hb hwa) (walkVal_var_unbound hb hwc)
  · -- 57 UnifyByKindVarLeft
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb t1 t2 hbl hwa hwc ht1 ht2 hpk
    have hv := walkVal_var_unbound hb hwa
    have hpk' := pairKindT_injective (a₂ := .varLeft) hpk.symm
    have hnv : t2 ≠ .var := (pairKindOf_eq_varLeft_ne_var hpk').2
    have hnl : t2 ≠ .lit := fun he => walkVal_ne_lit_tag hb hwc (he ▸ ht2)
    rw [hp2 bl _ (hp1 bl hb hbl hwc) hbl, unifyVal_var_left hb hv hwc ⟨t2, ht2, hnv, hnl⟩]
  · -- 58 UnifyByKindVarRight
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb t1 t2 hbl hwa hwc ht1 ht2 hpk
    have hw := walkVal_var_unbound hb hwc
    have hpk' := pairKindT_injective (a₂ := .varRight) hpk.symm
    have hnv : t1 ≠ .var := (pairKindOf_eq_varRight_ne_var hpk').1
    have hnl : t1 ≠ .lit := fun he => walkVal_ne_lit_tag hb hwa (he ▸ ht1)
    rw [hp2 bl _ (hp1 bl hb hbl hwa) hbl, unifyVal_var_right hb hwa hw ⟨t1, ht1, hnv, hnl⟩]
  · -- 59 UnifyByKindSame
    intro _ _ _ _ hp bl hb _ _ hbl hwa hwc _ _ _; exact hp bl hb hbl hwa hwc
  · -- 60 UnifyByKindConsExpr
    intro _ _ _ _ hp bl hb _ _ hbl _ _ _ _ _; exact hp bl hb hbl
  · -- 61 UnifyByKindExprCons
    intro _ _ _ _ hp bl hb _ _ hbl _ _ _ _ _; exact hp bl hb hbl
  · -- 62 UnifyByKindDiff
    intro _ _ _ _ bl hb t1 t2 _ hwa hwc ht1 ht2 hpk
    rw [unifyVal_diff hb hwa hwc ht1 ht2 (pairKindT_injective (a₂ := .diff) hpk.symm)]; rfl
  · -- 63 UnifyVarVarSame
    intro _ _ _ _ bl hb hbl hv _
    rw [unifyVal_var_var hb hv hv]; simp [hbl, encodeMaybeBindingsT]
  · -- 64 UnifyVarVarDiff
    intro _ _ _ _ hne bl hb hbl hv hw
    rw [unifyVal_var_var hb hv hw]; simp [hne, hbl, encodeMaybeBindingsT, encodeBindingsT]

theorem valid_group4 : ∀ c ∈ group4Codes, c.Keeps ValidSeq := by
  expand_keeps group4Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 65 UnifySameSymEq
    intro _ _ _ _ bl hb hbl _ _
    rw [unifyVal_sym_sym]; simp [hbl, encodeMaybeBindingsT]
  · -- 66 UnifySameSymNeq
    intro _ _ _ _ hne bl hb _ _ _
    rw [unifyVal_sym_sym]; simp [hne, encodeMaybeBindingsT]
  · -- 67 UnifySameValEq
    intro _ _ _ _ bl hb hbl _ _
    rw [unifyVal_val_val]; simp [hbl, encodeMaybeBindingsT]
  · -- 68 UnifySameValNeq
    intro _ _ _ _ hne bl hb _ _ _
    rw [unifyVal_val_val]; simp [hne, encodeMaybeBindingsT]
  · -- 69 UnifySameExpr
    intro _ _ _ _ hp bl hb hbl _ _
    rw [unifyVal_expr_expr]; exact hp bl hb hbl
  · -- 70 UnifySameCons
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl _ _
    exact unifyThen_cons_cons hb (hp1 bl hb hbl) hp2
  · -- 71 UnifySameBinderEq
    intro _ _ _ _ ⟨k, hk, hbv⟩ bl hb hbl _ _
    rw [hk, unifyVal_binder_binder _ _ hbv hbv]; simp [hbl, encodeMaybeBindingsT]
  · -- 72 UnifySameBinderNeq
    intro _ _ _ _ ⟨⟨k1, hk1, hbv1⟩, ⟨k2, hk2, hbv2⟩, hne⟩ bl hb _ _ _
    have hne' : k1 ≠ k2 := fun he => hne (hk1.trans ((congrArg SignatureIndexedABT.Term.idx he).trans hk2.symm))
    rw [hk1, hk2, unifyVal_binder_binder _ _ hbv1 hbv2]; simp [hne', encodeMaybeBindingsT]
  · -- 73 UnifyConsExprNil
    intro _ _ _ _ bl hb _; rw [unifyVal_cons_expr_nil]; rfl
  · -- 74 UnifyConsExprCons
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl
    exact unifyThen_cons_expr hb (hp1 bl hb hbl) hp2
  · -- 75 UnifyExprConsNil
    intro _ _ _ _ bl hb _; rw [unifyVal_expr_cons_nil]; rfl
  · -- 76 UnifyExprConsCons
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl
    exact unifyThen_expr_cons hb (hp1 bl hb hbl) hp2
  · -- 77 UnifyListNilNil
    intro _ _ _ _ bl hb hbl
    rw [unifyListVal_nil_nil, hbl]; rfl
  · -- 78 UnifyListNilCons
    intro _ _ _ _ bl hb _; rw [unifyListVal_nil_cons]; rfl
  · -- 79 UnifyListConsNil
    intro _ _ _ _ bl hb _; rw [unifyListVal_cons_nil]; rfl
  · -- 80 UnifyListConsCons
    intro _ _ _ _ ⟨hp1, hp2⟩ bl hb hbl
    exact unifyListNext_cons_cons hb (hp1 bl hb hbl) hp2
  · -- 81 UnifyListNextNone
    intro _ _ _ _; exact ⟨fun _ => trivial, fun _ _ h => (by cases h)⟩
  · -- 82 UnifyListNextSome
    intro _ _ _ _ hp
    refine ⟨fun h => (by cases h), fun bl hb h => ?_⟩
    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at h
    exact hp bl hb h
  · -- 83 UnifyThenNone
    intro _ _ _ _; exact ⟨fun _ => trivial, fun _ _ h => (by cases h)⟩
  · -- 84 UnifyThenSome
    intro _ _ _ _ hp
    refine ⟨fun h => (by cases h), fun bl hb h => ?_⟩
    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at h
    exact hp bl hb h

theorem valid_group5 : ∀ c ∈ group5Codes, c.Keeps ValidSeq := by
  expand_keeps_general group5Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 85 MkConsExpr
    intro _ _ _ _ _; rfl
  · -- 86 MkConsOther
    intro _ _ _ _ hp hclean; exact (mkConsT_of_ne_expr (hp hclean)).symm
  · -- 87 DerefSym
    intro _ _ _ _ _ bl hb _; exact (derefAtomVal_sym bl hb _).symm
  · -- 88 DerefVal
    intro _ _ _ _ _ bl hb _; exact (derefAtomVal_val bl hb _).symm
  · -- 89 DerefBinder
    intro _ _ _ _ hp hclean bl hb _
    obtain ⟨k, hk, _⟩ := hp hclean
    rw [hk, derefAtomVal_idx]
  · -- 90 DerefVar
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean bl hb hbl
    exact hp2 hclean bl hb hbl (hp1 hclean bl hbl)
  · -- 91 DerefLookupNone
    intro _ _ _ _ _ bl hb _ hlu
    exact (derefAtomVal_var_none hb (lookupT_injective (a₂ := none) hlu.symm)).symm
  · -- 92 DerefLookupSome
    intro _ _ _ _ hp hclean bl hb hbl hlu
    rw [derefAtomVal_var_some hb (lookupT_injective (a₂ := some _) hlu.symm)]
    exact hp hclean bl hb hbl
  · -- 93 DerefExpr
    intro _ _ _ _ hp hclean bl hb hbl
    rw [derefAtomVal_expr, hp hclean bl hb hbl]
  · -- 94 DerefCons
    intro _ _ _ _ ⟨hp1, hp2, hp3⟩ hclean bl hb hbl
    rw [derefAtomVal_consCell, hp3 hclean, hp1 hclean bl hb hbl, hp2 hclean bl hb hbl]
  · -- 95 DerefLit
    intro _ _ _ _ hp hclean bl hb hbl
    rw [derefAtomVal_aLit]; exact hp hclean bl hb hbl
  · -- 96 DerefAtomsNil
    intro _ _ _ _ _ bl hb _; exact (derefAtomsVal_nil bl hb).symm
  · -- 97 DerefAtomsCons
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean bl hb hbl
    rw [derefAtomsVal_cons, hp1 hclean bl hb hbl, hp2 hclean bl hb hbl]
  · -- 98 DerefBodyAtom
    intro _ _ _ _ hp hclean bl hb hbl
    rw [derefBodyVal_body, hp hclean bl hb hbl]
  · -- 99 DerefBodyFresh (binder rule)
    intro _ _ _ _ hp hclean bl hb hbl
    rw [derefBodyVal_fresh,
        hp (binderClean_lift 1 hclean) (liftBindings 1 bl) (acyclic_lift 1 hb) (by rw [hbl, encodeBindingsT_lift])]
  · -- 100 DerefClauseRule
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean bl hb hbl
    rw [derefClauseVal_rule, hp1 hclean bl hb hbl, hp2 hclean bl hb hbl]
  · -- 101 DerefClauseBind (binder + hypothesis rule)
    intro _ _ _ _ hp hclean bl hb hbl
    rw [derefClauseVal_bind,
        hp (binderClean_cons_binderVar0 hclean) (liftBindings 1 bl) (acyclic_lift 1 hb)
          (by rw [hbl, encodeBindingsT_lift])]
  · -- 102 DerefConjDone
    intro _ _ _ _ hp hclean bl hb hbl
    rw [derefConjVal_done, hp hclean bl hb hbl]
  · -- 103 DerefConjGoal
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean bl hb hbl
    rw [derefConjVal_goal, hp1 hclean bl hb hbl, hp2 hclean bl hb hbl]
  · -- 104 DerefConjBind (binder + hypothesis rule)
    intro _ _ _ _ hp hclean bl hb hbl
    rw [derefConjVal_bind,
        hp (binderClean_cons_binderVar0 hclean) (liftBindings 1 bl) (acyclic_lift 1 hb)
          (by rw [hbl, encodeBindingsT_lift])]

theorem valid_group6 : ∀ c ∈ group6Codes, c.Keeps ValidSeq := by
  expand_keeps_general group6Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 105 WrapValSym
    intro _ _ _ _ _; rfl
  · -- 106 WrapValVar
    intro _ _ _ _ _; rfl
  · -- 107 WrapValVal
    intro _ _ _ _ _; rfl
  · -- 108 WrapValExprNil
    intro _ _ _ _ _; rfl
  · -- 109 WrapValExprCons
    intro _ _ _ _ _; rfl
  · -- 110 WrapValCons
    intro _ _ _ _ _; rfl
  · -- 111 WrapValLit
    intro _ _ _ _ _; rfl
  · -- 112 WrapValBinder
    intro _ _ _ _ hp hclean
    obtain ⟨k, hk, _⟩ := hp hclean
    rw [hk, wrapValT_idx]
  · -- 113 StripLitTopLit
    intro _ _ _ _ _; rfl
  · -- 114 StripLitTopOther
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean
    obtain ⟨t, ht, hteq⟩ := hp1 hclean
    have hne : t ≠ .lit := fun he => hp2 hclean (hteq.trans (congrArg atomTagT he))
    exact (stripLitTopT_of_ne_aLit (atomTagOf_ne_lit_of_some ht hne)).symm
  · -- 115 StripSym
    intro _ _ _ _ _; exact (stripLitT_sym _).symm
  · -- 116 StripVar
    intro _ _ _ _ _; exact (stripLitT_var _).symm
  · -- 117 StripVal
    intro _ _ _ _ _; exact (stripLitT_val _).symm
  · -- 118 StripBinder
    intro _ _ _ _ hp hclean
    obtain ⟨k, hk, _⟩ := hp hclean
    rw [hk, stripLitT_idx]
  · -- 119 StripLitWrap
    intro _ _ _ _ hp hclean; rw [stripLitT_aLit]; exact hp hclean
  · -- 120 StripExpr
    intro _ _ _ _ hp hclean; rw [stripLitT_expr, hp hclean]
  · -- 121 StripCons
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [stripLitT_consCell, hp1 hclean, hp2 hclean]
  · -- 122 StripAtomsNil
    intro _ _ _ _ _; exact stripLitAtomsT_nil.symm
  · -- 123 StripAtomsCons
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [stripLitAtomsT_cons, hp1 hclean, hp2 hclean]
  · -- 124 StripBodyAtom
    intro _ _ _ _ hp hclean; rw [stripLitBodyT_body, hp hclean]
  · -- 125 StripBodyFresh (binder rule)
    intro _ _ _ _ hp hclean; rw [stripLitBodyT_fresh, hp (binderClean_lift 1 hclean)]
  · -- 126 StripClauseRule
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [stripLitClauseT_rule, hp1 hclean, hp2 hclean]
  · -- 127 StripClauseBind (binder + hypothesis rule)
    intro _ _ _ _ hp hclean; rw [stripLitClauseT_bind, hp (binderClean_cons_binderVar0 hclean)]
  · -- 128 StripConjDone
    intro _ _ _ _ hp hclean; rw [stripLitConjT_done, hp hclean]
  · -- 129 StripConjGoal
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [stripLitConjT_goal, hp1 hclean, hp2 hclean]
  · -- 130 StripConjBind (binder + hypothesis rule)
    intro _ _ _ _ hp hclean; rw [stripLitConjT_bind, hp (binderClean_cons_binderVar0 hclean)]

theorem valid_group7 : ∀ c ∈ group7Codes, c.Keeps ValidSeq := by
  expand_keeps_general group7Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 131 SubstVarSym
    intro _ _ _ _ _; exact (substVarAtomT_sym _ _ _).symm
  · -- 132 SubstVarVal
    intro _ _ _ _ _; exact (substVarAtomT_val _ _ _).symm
  · -- 133 SubstVarBinder
    intro _ _ _ _ hp hclean
    obtain ⟨k, hk, _⟩ := hp hclean
    rw [hk, substVarAtomT_idx]
  · -- 134 SubstVarHit
    intro _ _ _ _ _; simp [substVarAtomT_var]
  · -- 135 SubstVarMiss
    intro _ _ _ _ hp hclean; simp [substVarAtomT_var, hp hclean]
  · -- 136 SubstVarExpr
    intro _ _ _ _ hp hclean; rw [substVarAtomT_expr, hp hclean]
  · -- 137 SubstVarCons
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [substVarAtomT_consCell, hp1 hclean, hp2 hclean]
  · -- 138 SubstVarLit
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [substVarAtomT_aLit, hp2 hclean, hp1 hclean]
  · -- 139 SubstVarListNil
    intro _ _ _ _ _; exact (substVarAtomsT_nil _ _).symm
  · -- 140 SubstVarListCons
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [substVarAtomsT_cons, hp1 hclean, hp2 hclean]
  · -- 141 SubstVarBodyAtom
    intro _ _ _ _ hp hclean; rw [substVarBodyT_body, hp hclean]
  · -- 142 SubstVarBodyFresh (binder rule)
    intro _ _ _ _ hp hclean; rw [substVarBodyT_fresh, hp (binderClean_lift 1 hclean)]
  · -- 143 SubstVarClauseRule
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [substVarClauseT_rule, hp1 hclean, hp2 hclean]
  · -- 144 SubstVarClauseBind (binder + hypothesis rule)
    intro _ _ _ _ hp hclean; rw [substVarClauseT_bind, hp (binderClean_cons_binderVar0 hclean)]
  · -- 145 SubstVarConjDone
    intro _ _ _ _ hp hclean; rw [substVarConjT_done, hp hclean]
  · -- 146 SubstVarConjGoal
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean; rw [substVarConjT_goal, hp1 hclean, hp2 hclean]
  · -- 147 SubstVarConjBind (binder + hypothesis rule)
    intro _ _ _ _ hp hclean; rw [substVarConjT_bind, hp (binderClean_cons_binderVar0 hclean)]
  · -- 148 SubstEntryItem
    intro _ _ _ _ hp hclean; rw [substEntryVarT_item, hp hclean]
  · -- 149 SubstEntryBind (binder rule)
    intro _ _ _ _ hp hclean; rw [substEntryVarT_bind, hp (binderClean_lift 1 hclean)]

theorem valid_group8 : ∀ c ∈ group8Codes, c.Keeps ValidSeq := by
  expand_keeps_general group8Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 150 ElimBindNil
    intro _ _ _ _ _ bl hbl
    obtain rfl := encodeBindingsT_eq_bNil_iff.mp hbl.symm; rfl
  · -- 151 ElimBindHit
    intro _ _ _ _ hp hclean bl hbl
    obtain ⟨r, rfl, hr⟩ := encodeBindingsT_eq_bCons_iff.mp hbl.symm
    simp only [elimVarBindingsList, ite_true]
    exact hp hclean r hr
  · -- 152 ElimBindMiss
    intro _ _ _ _ ⟨hp2, hp3, hp1⟩ hclean bl hbl
    obtain ⟨r, rfl, hr⟩ := encodeBindingsT_eq_bCons_iff.mp hbl.symm
    simp only [elimVarBindingsList, hp1 hclean, ite_false, encodeBindingsT]
    rw [hp2 hclean, hp3 hclean r hr]
  · -- 153 ElimMrNone
    intro _ _ _ _ _ hmr; exact (elimMatchResAcc_none hmr _).symm
  · -- 154 ElimMrFresh (binder rule)
    intro _ _ _ _ hp hclean hmr
    rw [elimMatchResAcc_fresh (acyclicMatchRes_of_fresh hmr) hmr,
        hp (binderClean_lift 1 hclean) (acyclicMatchRes_of_fresh hmr)]
  · -- 155 ElimMrOk
    intro _ values _ _ ⟨hp1, hp2⟩ hclean hmr
    obtain ⟨bl, hbl, hb⟩ := exists_bindings_of_acyclicMatchRes_ok hmr
    have hmr' : AcyclicMatchRes (mrOkT (encodeBindingsT bl) _) := hbl ▸ hmr
    rw [hp2 hclean bl hb hbl (hp1 hclean bl hbl)]
    have heq := elimMatchResAcc_ok hb hmr' (values[0]?.getD (.idx 0))
    revert hmr hmr' heq; rw [hbl]; intro hmr hmr' heq
    exact (elimMatchResAcc_irrel hmr hmr' _).trans heq |>.symm
  · -- 156 ElimMrOkNone
    intro _ _ _ _ _ bl hb hbl hlu
    have hnone := lookupT_injective (a₂ := none) hlu.symm
    simp [elimMatchOkVal, hnone, hbl]
  · -- 157 ElimMrOkSome
    intro _ _ _ _ ⟨hp1, hp2, hp3, hp4⟩ hclean bl hb hbl hlu
    have hsome := lookupT_injective (a₂ := some _) hlu.symm
    simp only [elimMatchOkVal, hsome]
    rw [hp3 hclean bl hbl, hp4 hclean, hp2 hclean, hp1 hclean bl hb hbl]
  · -- 158 CloseMatchDrop
    intro _ _ _ _ _ f hf
    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hf
    rw [← hf, closeMatchResSpec_lift]
  · -- 159 CloseMatchKeep (double-binder apartness rule)
    intro _ _ _ _ hp hclean f hf
    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hf
    have hne := hp (binderClean_lift 2 hclean)
    have hdrop : f.dropAt? 0 = none := by
      rw [← hf]
      exact (close_apart_iff_dropAt?_none _).mp hne
    simp [closeMatchResSpec, hdrop, hf]
  · -- 160 MkMatchNone
    intro _ _ _ _ _; exact ⟨fun _ => trivial, fun _ h => (by cases h)⟩
  · -- 161 MkMatchSome
    intro _ _ _ _ _
    refine ⟨fun h => (by cases h), fun b hb => ?_⟩
    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hb
    rw [hb]
  · -- 162 MatchClauseRule
    intro _ _ _ _ ⟨hp1, hp2⟩ hclean bl hb hbl
    exact mkMatchRes_of_unifyVal hb (hp1 hclean bl hb hbl) (hp2 hclean)
  · -- 163 MatchClauseBind (binder + elim + close rule)
    intro _ _ _ _ ⟨hp1, hp2, hp3⟩ hclean bl hb hbl
    have hclean1 := binderClean_lift 1 hclean
    have hr := hp1 hclean1 (liftBindings 1 bl) (acyclic_lift 1 hb) (by rw [hbl, encodeBindingsT_lift])
    rw [bvOf_lift_fun] at hr
    have hacyc : AcyclicMatchRes _ := hr.symm ▸ acyclic_matchClauseVal (liftBV 1 (bvOf _)) _ _ (liftBindings 1 bl) (acyclic_lift 1 hb)
    have hr2 := hp2 hclean1 hacyc
    have hout := hp3 hclean _ rfl
    rw [hout, hr2, matchClauseVal_bind]
    congr 1
    clear hr2
    revert hacyc
    rw [hr]
    intro hacyc
    exact elimMatchResAcc_irrel hacyc _ _
  · -- 164 MatchEntryItem
    intro _ _ _ _ hp hclean bl hb hbl
    rw [matchEntryClauseVal_item]; exact hp hclean bl hb hbl
  · -- 165 MatchEntryBind (binder + elim + close rule)
    intro _ _ _ _ ⟨hp1, hp2, hp3⟩ hclean bl hb hbl
    have hclean1 := binderClean_lift 1 hclean
    have hr := hp1 hclean1 (liftBindings 1 bl) (acyclic_lift 1 hb) (by rw [hbl, encodeBindingsT_lift])
    rw [bvOf_lift_fun] at hr
    have hacyc : AcyclicMatchRes _ := hr.symm ▸ acyclic_matchEntryClauseVal (liftBV 1 (bvOf _)) _ _ (liftBindings 1 bl) (acyclic_lift 1 hb)
    have hr2 := hp2 hclean1 hacyc
    have hout := hp3 hclean _ rfl
    rw [hout, hr2, matchEntryClauseVal_itemBind]
    congr 1
    clear hr2
    revert hacyc
    rw [hr]
    intro hacyc
    exact elimMatchResAcc_irrel hacyc _ _
  · -- 166 CloseFreshDrop
    intro _ _ _ _ _ f hf
    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hf
    rw [← hf, closeFreshSpec_lift]
  · -- 167 CloseFreshKeep (double-binder apartness rule)
    intro _ _ _ _ hp hclean f hf
    simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at hf
    have hne := hp (binderClean_lift 2 hclean)
    have hdrop : f.dropAt? 0 = none := by
      rw [← hf]
      exact (close_apart_iff_dropAt?_none _).mp hne
    simp [closeFreshSpec, hdrop, hf]

theorem validSeq_kept_all : ∀ c ∈ codes, c.Keeps ValidSeq := by
  rw [codes_eq_groups]
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with h | h | h | h | h | h | h | h
  · exact valid_group1 c h
  · exact valid_group2 c h
  · exact valid_group3 c h
  · exact valid_group4 c h
  · exact valid_group5 c h
  · exact valid_group6 c h
  · exact valid_group7 c h
  · exact valid_group8 c h

end TreeModel

/-! ## Bridging `ValidSeq` to `DerivesWith (reconstructed text)` -/

/-- De Bruijn index of a typed variable in a `HOClause` parameter frame. -/
abbrev varIdx {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)} {s : Ty H V}
    (v : Var Γ s) : Nat :=
  Mettapedia.OSLF.Binding.CommonABT.index (S := ParametricSource.ParameterTerms Terms B) v

section SoundnessBridge
set_option smartUnfolding false
variable {V : Type} {B : Frame (Constructor.signature Terms V)}

/-- Syntactic apartness law: two syntactically distinct terms of the same sort satisfy `[s] l /= r`. -/
inductive ApartLaw : Instances Judged B
  | neq {Γ : List (Ty H V)} (hs : Facts Judged B Γ) {s : Ty H V}
      (l r : T B Γ s) (hne : l ≠ r) : ApartLaw [] ⟨Γ, hs, apartJ l r⟩

/-- Whether a judgment is relevant to `HOClause` (any of the 53 declared judgments or apartness). -/
def Relevant {Γ : List (Ty H V)} (j : J B Γ) : Prop :=
  match j.head.index with
  | .inl _ => True
  | .inr .apart => True
  | .inr _ => False

/-- Typed hypotheses are binder-clean if every `HOClause`-relevant entry is a disjoint
`binderVar(.var v)` or `localBinder(.var v)` declaration. -/
def BinderCleanFacts {Γ : List (Ty H V)} (hs : Facts Judged B Γ) : Prop :=
  (∀ h ∈ hs, ¬ Relevant h ∨
    (∃ v : Var Γ atomTy, h = binderVarJ (.var v)) ∨
    (∃ v : Var Γ atomTy, h = localBinderJ (.var v))) ∧
  (∀ v : Var Γ atomTy, ¬ (binderVarJ (.var v) ∈ hs ∧ localBinderJ (.var v) ∈ hs))

theorem binderCleanFacts_nil {Γ : List (Ty H V)} : BinderCleanFacts (B := B) (Γ := Γ) [] :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h.1)⟩

/-- Semantic validity of a query via its tree encoding. -/
def Valid (X : Places V) (M : Places B.Names) (q : Query Judged B) : Prop :=
  ValidSeq (codeSequent X M numbers (allProved q))

theorem relevantTree_codeJudgment (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)} (j : J B Γ) :
    RelevantTree (codeJudgment numbers X M (plain j)) ↔ Relevant j := by
  have hlen : text.judgments.length = 53 := counts.2.2.1
  obtain ⟨⟨idx, σ⟩, args⟩ := j
  cases idx with
  | inl i =>
      have hi : i.val < 53 := hlen ▸ i.isLt
      change (i.val < 53 ∨ i.val = 56) ↔ True
      simp [hi]
  | inr c =>
      cases c with
      | holds r =>
          cases r
          · change (text.judgments.length + 0 < 53 ∨ text.judgments.length + 0 = 56) ↔ False
            rw [hlen]; decide
          · change (text.judgments.length + 1 < 53 ∨ text.judgments.length + 1 = 56) ↔ False
            rw [hlen]; decide
      | path =>
          change (text.judgments.length + 2 < 53 ∨ text.judgments.length + 2 = 56) ↔ False
          rw [hlen]; decide
      | apart =>
          change (text.judgments.length + 3 < 53 ∨ text.judgments.length + 3 = 56) ↔ True
          rw [hlen]; decide

theorem codeJudgment_binderVar_var (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)}
    (v : Var Γ atomTy) :
    codeJudgment numbers X M (plain (binderVarJ (F := B) (.var v))) = binderVarT (.idx (varIdx (B := B) v)) := rfl

theorem codeJudgment_localBinder_var (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)}
    (v : Var Γ atomTy) :
    codeJudgment numbers X M (plain (localBinderJ (F := B) (.var v))) = localBinderT (.idx (varIdx (B := B) v)) := rfl

theorem binderClean_of_facts (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)}
    {hs : Facts Judged B Γ} (hclean : BinderCleanFacts hs) :
    BinderClean ((hs.map plain).map (codeJudgment numbers X M)) := by
  refine ⟨fun t ht => ?_, fun k ⟨hb, hl⟩ => ?_⟩
  · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
    rcases hclean.1 j hj with hnr | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl (mt (relevantTree_codeJudgment X M j).mp hnr)
    · exact Or.inr (Or.inl ⟨varIdx (B := B) v, rfl⟩)
    · exact Or.inr (Or.inr ⟨varIdx (B := B) v, rfl⟩)
  · obtain ⟨j1', hj1', heq1⟩ := List.mem_map.mp hb
    obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp hj1'
    obtain ⟨j2', hj2', heq2⟩ := List.mem_map.mp hl
    obtain ⟨j2, hj2, rfl⟩ := List.mem_map.mp hj2'
    rcases hclean.1 j1 hj1 with hnr1 | ⟨v1, rfl⟩ | ⟨v1, rfl⟩
    · have : RelevantTree (codeJudgment numbers X M (plain j1)) := by rw [heq1]; exact Or.inl (by decide)
      exact hnr1 ((relevantTree_codeJudgment X M j1).mp this)
    · rcases hclean.1 j2 hj2 with hnr2 | ⟨v2, rfl⟩ | ⟨v2, rfl⟩
      · have : RelevantTree (codeJudgment numbers X M (plain j2)) := by rw [heq2]; exact Or.inl (by decide)
        exact hnr2 ((relevantTree_codeJudgment X M j2).mp this)
      · rw [codeJudgment_binderVar_var] at heq2; cases heq2
      · rw [codeJudgment_binderVar_var] at heq1
        rw [codeJudgment_localBinder_var] at heq2
        simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq,
          SignatureIndexedABT.Term.idx.injEq, true_and, and_true] at heq1 heq2
        have hv : (Term.var v1 : T B Γ atomTy) = .var v2 :=
          (coding numbers X M).tree_injective (congrArg SignatureIndexedABT.Term.idx (heq1.trans heq2.symm))
        cases hv
        exact hclean.2 v1 ⟨hj1, hj2⟩
    · rw [codeJudgment_localBinder_var] at heq1; cases heq1

/-- **`Valid` is closed under all 168 inferences of `HOClause.module`.** -/
theorem valid_closed (X : Places V) (M : Places B.Names) :
    (pageOf text).Closed B (Valid X M) := by
  refine closed_text_of_keeps (F := formers) (readings_found text_coded.1) validSeq_assumed ?_
  rw [text_coded.2]
  exact validSeq_kept_all

theorem valid_apartLaw (X : Places V) (M : Places B.Names) :
    Instances.Holds (ApartLaw (B := B)) (Valid X M) := by
  intro ps q h _ _
  cases h with
  | neq hs l r hne =>
      change (coding numbers X M).tree l ≠ (coding numbers X M).tree r
      exact fun heq => hne ((coding numbers X M).tree_injective heq)

theorem valid_equalityLaw (X : Places V) (M : Places B.Names) :
    Instances.Holds (EqualityLaw (js := text.judgments) (B := B)) (Valid X M) := by
  intro ps q h _ _
  cases h <;> trivial

/-- Any law set `I` that supplies `ApartLaw` and respects `Valid` (for instance `ApartLaw` or
`EqualityLaw ⊔ ApartLaw`) is admissible for `HOClause` adequacy. -/
structure AdmissibleLaws (X : Places V) (M : Places B.Names) (I : Instances Judged B) : Prop where
  hasApart : ApartLaw ≤ I
  sound : Instances.Holds I (Valid X M)

theorem admissible_apartLaw (X : Places V) (M : Places B.Names) :
    AdmissibleLaws X M ApartLaw :=
  ⟨le_rfl, valid_apartLaw X M⟩

theorem admissible_equality_apartLaw (X : Places V) (M : Places B.Names) :
    AdmissibleLaws X M (EqualityLaw ⊔ ApartLaw) :=
  ⟨le_sup_right, (Instances.holds_sup _ _ _).mpr ⟨valid_equalityLaw X M, valid_apartLaw X M⟩⟩

/-- **Master Soundness Theorem:** anything derived by `HOClause.module` under binder-clean
hypotheses satisfies `HoldsTree` on its coded judgment tree. -/
theorem holdsTree_of_derives [DecidableEq V] (X : Places V) (M : Places B.Names)
    (C : GuardedPremises.Interpretation B) {I : Instances Judged B} (hadm : AdmissibleLaws X M I)
    {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (hclean : BinderCleanFacts hs) {j : J B Γ}
    (hder : DerivesWith (reconstructed text) B C I ⟨Γ, hs, j⟩) :
    HoldsTree ((hs.map plain).map (codeJudgment numbers X M)) (codeJudgment numbers X M (plain j)) := by
  have hcl : ClosedOf (reconstructed text) B C (fun _ _ => True) (Valid X M) :=
    (closedOf_split (inferences text) C ofClaims_text _).mp
      (((pageOf text).closed_logic B C _).mpr (valid_closed X M))
  exact hder (Valid X M) hcl hadm.sound (binderClean_of_facts X M hclean)

end SoundnessBridge

/-! ## Typed Coding Bridges, Term Inversion, & Unpacking All 168 Rules -/

section Completeness
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {X : Places V} {M : Places B.Names}
  {Γ : List (Ty H V)} {D : Query Judged B → Prop}

/-- Coded hypotheses list corresponding to typed facts `hs`. -/
abbrev codeFacts (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)} (hs : Facts Judged B Γ) :
    List Tree :=
  (hs.map plain).map (codeJudgment numbers X M)

/-- Weaken a list of typed hypotheses past a prefix of fresh binder sorts `bs`. -/
abbrev weakenFacts (bs : List (Ty H V)) (hs : Facts Judged B Γ) : Facts Judged B (bs ++ Γ) :=
  hs.map (·.weaken bs)

/-- Pure-`Tree` association list encoded by typed `Bindings` pairs. -/
def treeBindings (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)}
    (bl : List (T B Γ varTy × T B Γ atomTy)) : List (Tree × Tree) :=
  bl.map fun p => ((coding numbers X M).tree p.1, (coding numbers X M).tree p.2)

theorem tree_atomTagTerm (X : Places V) (M : Places B.Names) (t : AtomTagVal) :
    (coding numbers X M).tree (atomTagTerm t : T B Γ atomTagTy) = atomTagT t := by
  cases t <;> rfl

theorem tree_pairKindTerm (X : Places V) (M : Places B.Names) (pk : PairKindVal) :
    (coding numbers X M).tree (pairKindTerm pk : T B Γ pairKindTy) = pairKindT pk := by
  cases pk <;> rfl

theorem tree_occursTerm (X : Places V) (M : Places B.Names) (b : Bool) :
    (coding numbers X M).tree (occursTerm b : T B Γ occursResTy) = occursT b := by
  cases b <;> rfl

theorem tree_lookupTerm (X : Places V) (M : Places B.Names) (o : Option (T B Γ atomTy)) :
    (coding numbers X M).tree (lookupTerm o) = lookupT (o.map (coding numbers X M).tree) := by
  cases o <;> rfl

theorem tree_encodeBindings (X : Places V) (M : Places B.Names)
    (bl : List (T B Γ varTy × T B Γ atomTy)) :
    (coding numbers X M).tree (encodeBindings bl) = encodeBindingsT (treeBindings X M bl) := by
  induction bl with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨v, a⟩
      exact congrArg (bConsT ((coding numbers X M).tree v) ((coding numbers X M).tree a)) ih

theorem tree_maybeBindingsTerm (X : Places V) (M : Places B.Names) (o : Option (T B Γ bindingsTy)) :
    (coding numbers X M).tree (maybeBindingsTerm o) =
      match o with | none => mbNoneT | some b => mbSomeT ((coding numbers X M).tree b) := by
  cases o <;> rfl

theorem tree_weaken1 (X : Places V) (M : Places B.Names) {t s : Ty H V} (u : T B Γ s) :
    (coding numbers X M).tree (weaken1 (t := t) u) = ((coding numbers X M).tree u).lift 0 1 := by
  unfold weaken1 Mettapedia.OSLF.Binding.CommonABT.Coding.tree
  rw [← Mettapedia.OSLF.Binding.bind_var_eq_rename]
  rw [Mettapedia.OSLF.Binding.CommonABT.lower_bind _ (SignatureIndexedABT.Scheme.supplied 1 []) (fun _ _ => rfl) u]
  rw [SignatureIndexedABT.mapHeads_substitute]
  have hsup : (fun i => SignatureIndexedABT.mapHeads (coding numbers X M).head
      (SignatureIndexedABT.Scheme.supplied 1 [] i)) = SignatureIndexedABT.Scheme.supplied 1 [] := by
    funext i; rfl
  rw [hsup, substituteMany_supplied_nil]

theorem tree_openAtomAsVar (X : Places V) (M : Places B.Names) {s : Ty H V} (c : T B (atomTy :: Γ) s) :
    (coding numbers X M).tree (openAtomAsVar c) =
      ((coding numbers X M).tree c).substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]) := by
  unfold openAtomAsVar Mettapedia.OSLF.Binding.CommonABT.Coding.tree
  dsimp only
  rw [Mettapedia.OSLF.Binding.CommonABT.lower_bind _
    (SignatureIndexedABT.Scheme.supplied 1
      [Mettapedia.OSLF.Binding.CommonABT.lower (varTerm (F := B) (Γ := varTy :: Γ) (.var .zero))])
    (fun _ v => by
      cases v with
      | zero => rfl
      | succ w => simp only [SignatureIndexedABT.Scheme.supplied, CommonABT.index]; rfl) c]
  rw [SignatureIndexedABT.mapHeads_substitute]
  congr 1; funext i
  cases i with
  | zero =>
      change (coding numbers X M).tree (varTerm (F := B) (Γ := varTy :: Γ) (.var .zero)) = varT (.idx 0)
      rfl
  | succ _ => rfl

theorem tree_atVarOuter (X : Places V) (M : Places B.Names) {s : Ty H V} (f : T B (varTy :: Γ) s) :
    (coding numbers X M).tree (atVarOuter f) =
      ((coding numbers X M).tree f).substituteMany (SignatureIndexedABT.Scheme.supplied 2 [.idx 1]) := by
  unfold atVarOuter Mettapedia.OSLF.Binding.CommonABT.Coding.tree
  dsimp only
  rw [← Mettapedia.OSLF.Binding.bind_var_eq_rename]
  rw [Mettapedia.OSLF.Binding.CommonABT.lower_bind _
    (SignatureIndexedABT.Scheme.supplied 2 [.idx 1])
    (fun _ v => by cases v <;> rfl) f]
  rw [SignatureIndexedABT.mapHeads_substitute]
  congr 1; funext i; cases i <;> rfl

theorem tree_atVarInner (X : Places V) (M : Places B.Names) {s : Ty H V} (f : T B (varTy :: Γ) s) :
    (coding numbers X M).tree (atVarInner f) =
      ((coding numbers X M).tree f).substituteMany (SignatureIndexedABT.Scheme.supplied 2 [.idx 0]) := by
  unfold atVarInner Mettapedia.OSLF.Binding.CommonABT.Coding.tree
  dsimp only
  rw [← Mettapedia.OSLF.Binding.bind_var_eq_rename]
  rw [Mettapedia.OSLF.Binding.CommonABT.lower_bind _
    (SignatureIndexedABT.Scheme.supplied 2 [.idx 0])
    (fun _ v => by cases v <;> rfl) f]
  rw [SignatureIndexedABT.mapHeads_substitute]
  congr 1; funext i; cases i <;> rfl

theorem code_weaken_facts (X : Places V) (M : Places B.Names) (bs : List (Ty H V))
    {Γ : List (Ty H V)} (hs : Facts Judged B Γ) :
    codeFacts X M (weakenFacts bs hs) = (codeFacts X M hs).map (·.lift 0 bs.length) := by
  simp only [codeFacts, weakenFacts, List.map_map]
  exact List.map_congr_left fun h _ => code_weaken bs (plain h)

theorem exists_args_of_tree_op (X : Places V) (M : Places B.Names) {s : Ty H V} {a : T B Γ s}
    (o : (ParametricSource.ParameterTerms Terms B).Op s) {fs : Fields HeadCode}
    (heq : (coding numbers X M).tree a = .node ((coding numbers X M).head ⟨s, o⟩) fs) :
    ∃ xs : Args (ParametricSource.ParameterTerms Terms B) ((ParametricSource.ParameterTerms Terms B).arity o) Γ,
      a = .op o xs ∧ (coding numbers X M).trees xs = fs := by
  have hsorted := (coding numbers X M).sorted_tree (coding numbers X M).fieldsOf_head a
  rw [heq] at hsorted
  unfold SignatureIndexedABT.Term.sorted at hsorted
  rw [(coding numbers X M).fieldsOf_head ⟨s, o⟩] at hsorted
  have hfs := (Bool.and_eq_true_iff.mp hsorted).2
  obtain ⟨xs, hxs⟩ := (coding numbers X M).exists_args (coding numbers X M).exists_head fs Γ _ hfs
  exact ⟨xs, (coding numbers X M).tree_injective (heq.trans (congrArg _ hxs.symm)), hxs⟩

theorem exists_var_of_tree_idx (X : Places V) (M : Places B.Names) {s : Ty H V} {a : T B Γ s} {k : Nat}
    (heq : (coding numbers X M).tree a = .idx k) :
    ∃ v : Var Γ s, a = .var v ∧ varIdx (B := B) v = k := by
  have hsorted := (coding numbers X M).sorted_tree (coding numbers X M).fieldsOf_head a
  rw [heq] at hsorted
  unfold SignatureIndexedABT.Term.sorted at hsorted
  split at hsorted
  · rename_i q hq
    obtain rfl := of_decide_eq_true hsorted
    obtain ⟨v, hv⟩ := (coding numbers X M).exists_variable hq
    exact ⟨v, (coding numbers X M).tree_injective (heq.trans (congrArg SignatureIndexedABT.Term.idx hv.symm)), hv⟩
  · cases hsorted

theorem mem_binderVar_of_bvOf (X : Places V) (M : Places B.Names) {hs : Facts Judged B Γ}
    {x : Var Γ atomTy}
    (hbv : bvOf (codeFacts X M hs) (varIdx (B := B) x) = true) :
    binderVarJ (.var x) ∈ hs := by
  have hmem := (bvOf_eq_true_iff _ _).mp hbv
  obtain ⟨j', hj', heq⟩ := List.mem_map.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
  have hsame : codeJudgment numbers X M (plain j) = codeJudgment numbers X M (plain (binderVarJ (F := B) (.var x))) :=
    heq
  have hjx : j = binderVarJ (.var x) := congrArg alone (codeJudgment_injective numbers X M hsame)
  exact hjx ▸ hj

theorem mem_localBinder_of_lvOf (X : Places V) (M : Places B.Names) {hs : Facts Judged B Γ}
    {x : Var Γ atomTy}
    (hlv : lvOf (codeFacts X M hs) (varIdx (B := B) x) = true) :
    localBinderJ (.var x) ∈ hs := by
  have hmem := (lvOf_eq_true_iff _ _).mp hlv
  obtain ⟨j', hj', heq⟩ := List.mem_map.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
  have hsame : codeJudgment numbers X M (plain j) = codeJudgment numbers X M (plain (localBinderJ (F := B) (.var x))) :=
    heq
  have hjx : j = localBinderJ (.var x) := congrArg alone (codeJudgment_injective numbers X M hsame)
  exact hjx ▸ hj

mutual
theorem sorted_of_lift_one {Q K : Type} [DecidableEq Q]
    (arity : K → Option (List (List Q × Q) × Q)) (q0 : Q) :
    ∀ (t : SignatureIndexedABT.Term K) (Δ Γ : List Q) (q : Q),
      (t.lift Δ.length 1).sorted arity (Δ ++ q0 :: Γ) q = true →
      t.sorted arity (Δ ++ Γ) q = true
  | .idx i, Δ, Γ, q, h => by
      simp only [SignatureIndexedABT.Term.lift] at h
      by_cases hi : i < Δ.length
      · simp only [hi, ite_true, SignatureIndexedABT.Term.sorted] at h ⊢
        rw [List.getElem?_append_left hi] at h ⊢
        exact h
      · simp only [hi, ite_false, SignatureIndexedABT.Term.sorted] at h ⊢
        have hge : Δ.length ≤ i := Nat.le_of_not_lt hi
        have hge1 : Δ.length ≤ i + 1 := by omega
        rw [List.getElem?_append_right hge1] at h
        rw [List.getElem?_append_right hge]
        have hsub : i + 1 - Δ.length = (i - Δ.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at h
        exact h
  | .node k fs, Δ, Γ, q, h => by
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.sorted] at h ⊢
      split at h
      · rename_i as q' heq
        obtain ⟨hq, hfs⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hq, fields_sorted_of_lift_one arity q0 fs Δ Γ as hfs⟩
      · cases h

theorem fields_sorted_of_lift_one {Q K : Type} [DecidableEq Q]
    (arity : K → Option (List (List Q × Q) × Q)) (q0 : Q) :
    ∀ (fs : Fields K) (Δ Γ : List Q) (as : List (List Q × Q)),
      (SignatureIndexedABT.Term.Fields.lift Δ.length 1 fs).sorted arity (Δ ++ q0 :: Γ) as = true →
      fs.sorted arity (Δ ++ Γ) as = true
  | .nil, _, _, [], _ => rfl
  | .nil, _, _, _ :: _, h => by cases h
  | .cons _ _ _, _, _, [], h => by cases h
  | .cons n t r, Δ, Γ, (bs, q) :: as, h => by
      simp only [SignatureIndexedABT.Term.Fields.lift, SignatureIndexedABT.Fields.sorted] at h ⊢
      obtain ⟨hn, hrest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ht, hr⟩ := Bool.and_eq_true_iff.mp hrest
      obtain rfl : n = bs.length := of_decide_eq_true hn
      refine Bool.and_eq_true_iff.mpr ⟨hn, Bool.and_eq_true_iff.mpr ⟨?_, fields_sorted_of_lift_one arity q0 r Δ Γ as hr⟩⟩
      have ht' : (t.lift (bs ++ Δ).length 1).sorted arity ((bs ++ Δ) ++ q0 :: Γ) q = true := by
        rw [List.length_append, Nat.add_comm, List.append_assoc]; exact ht
      simpa [List.append_assoc] using sorted_of_lift_one arity q0 t (bs ++ Δ) Γ q ht'
end

/-- **Exact Typed Binder-Drop Inversion:** a 1-binder typed term drops its bound variable cleanly
at the `Tree` level iff it is `weaken1 a` for a unique outer-scope typed term `a`. -/
theorem exists_weaken1_of_dropAt?_eq_some (X : Places V) (M : Places B.Names) {t s : Ty H V}
    {f : T B (t :: Γ) s} {u : Tree} (hdrop : ((coding numbers X M).tree f).dropAt? 0 = some u) :
    ∃ a : T B Γ s, f = weaken1 a ∧ (coding numbers X M).tree a = u := by
  have hlift : (coding numbers X M).tree f = u.lift 0 1 := (dropAt?_eq_some_iff_lift _ _).mp hdrop
  have hsorted : (u.lift 0 1).sorted (coding numbers X M).fieldsOf
      ((t :: Γ).map (coding numbers X M).sort) ((coding numbers X M).sort s) = true :=
    hlift ▸ (coding numbers X M).sorted_tree (coding numbers X M).fieldsOf_head f
  have hu_sorted := sorted_of_lift_one (coding numbers X M).fieldsOf
    ((coding numbers X M).sort t) u [] (Γ.map (coding numbers X M).sort)
    ((coding numbers X M).sort s) hsorted
  obtain ⟨a, ha⟩ := (coding numbers X M).exists_term (coding numbers X M).exists_head u Γ s hu_sorted
  refine ⟨a, (coding numbers X M).tree_injective ?_, ha⟩
  rw [hlift, tree_weaken1, ha]

/-! ### `ForValues` specialization for all 17 base sorts & 6 higher-order unknown arities -/

theorem forValues_var {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 0 []) :: fields) ↔
      ∀ a : T B Γ varTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], varTy)
theorem forValues_name {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 1 []) :: fields) ↔
      ∀ a : T B Γ nameTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], nameTy)
theorem forValues_value {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 2 []) :: fields) ↔
      ∀ a : T B Γ valueTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], valueTy)
theorem forValues_atom {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 3 []) :: fields) ↔
      ∀ a : T B Γ atomTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], atomTy)
theorem forValues_atoms {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 4 []) :: fields) ↔
      ∀ a : T B Γ atomsTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], atomsTy)
theorem forValues_body {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 5 []) :: fields) ↔
      ∀ a : T B Γ bodyTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], bodyTy)
theorem forValues_clause {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 6 []) :: fields) ↔
      ∀ a : T B Γ clauseTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], clauseTy)
theorem forValues_conjClause {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 7 []) :: fields) ↔
      ∀ a : T B Γ conjClauseTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], conjClauseTy)
theorem forValues_entry {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 8 []) :: fields) ↔
      ∀ a : T B Γ entryTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], entryTy)
theorem forValues_answer {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 9 []) :: fields) ↔
      ∀ a : T B Γ answerTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], answerTy)
theorem forValues_atomTag {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 10 []) :: fields) ↔
      ∀ a : T B Γ atomTagTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], atomTagTy)
theorem forValues_bindings {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 11 []) :: fields) ↔
      ∀ a : T B Γ bindingsTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], bindingsTy)
theorem forValues_lookupRes {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 12 []) :: fields) ↔
      ∀ a : T B Γ lookupResTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], lookupResTy)
theorem forValues_maybeBindings {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 13 []) :: fields) ↔
      ∀ a : T B Γ maybeBindingsTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], maybeBindingsTy)
theorem forValues_occursRes {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 14 []) :: fields) ↔
      ∀ a : T B Γ occursResTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], occursResTy)
theorem forValues_pairKind {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 15 []) :: fields) ↔
      ∀ a : T B Γ pairKindTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], pairKindTy)
theorem forValues_matchRes {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 16 []) :: fields) ↔
      ∀ a : T B Γ matchResTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], matchResTy)

theorem forValues_varBody {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([.former 0 []], .former 5 []) :: fields) ↔
      ∀ f : T B (varTy :: Γ) bodyTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree f :: us)) fields :=
  forValues_cons ([varTy], bodyTy)
theorem forValues_atomClause {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([.former 3 []], .former 6 []) :: fields) ↔
      ∀ c : T B (atomTy :: Γ) clauseTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree c :: us)) fields :=
  forValues_cons ([atomTy], clauseTy)
theorem forValues_atomConj {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([.former 3 []], .former 7 []) :: fields) ↔
      ∀ c : T B (atomTy :: Γ) conjClauseTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree c :: us)) fields :=
  forValues_cons ([atomTy], conjClauseTy)
theorem forValues_varEntry {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([.former 0 []], .former 8 []) :: fields) ↔
      ∀ e : T B (varTy :: Γ) entryTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree e :: us)) fields :=
  forValues_cons ([varTy], entryTy)
theorem forValues_varAnswer {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([.former 0 []], .former 9 []) :: fields) ↔
      ∀ f : T B (varTy :: Γ) answerTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree f :: us)) fields :=
  forValues_cons ([varTy], answerTy)
theorem forValues_varMatchRes {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([.former 0 []], .former 16 []) :: fields) ↔
      ∀ f : T B (varTy :: Γ) matchResTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree f :: us)) fields :=
  forValues_cons ([varTy], matchResTy)

theorem kept_sub_iff {cs : List InferenceCode} (hplain : ∀ c ∈ cs, c.isPlain = true) :
    (∀ c ∈ cs, c.KeptBy numbers X M (Recorded D)) ↔
    ∀ {Ω : List (Ty H V)} (hs : Facts Judged B Ω), ∀ c ∈ cs, ForValues numbers X M Ω
      (fun us => (∀ a ∈ c.premises, HasTree numbers X M D hs (instanceOf [] us 0 a.judgment)) →
        HasTree numbers X M D hs (instanceOf [] us 0 c.conclusion)) (c.unknowns.map (fieldAt [])) :=
  ⟨fun kept _ hs c mem => (keptBy_iff_plain (hplain c mem)).mp (kept c mem) hs,
   fun kept c mem => (keptBy_iff_plain (hplain c mem)).mpr fun hs => kept hs c mem⟩

theorem keptBy_iff_zero_params {c : InferenceCode} (h0 : c.parameters = 0) :
    c.KeptBy numbers X M (Recorded D) ↔
      ∀ {Ω : List (Ty H V)} (hs : Facts Judged B Ω),
        ForValues numbers X M Ω
          (fun us =>
            (∀ a ∈ c.premises,
              InNumbers X M numbers (Recorded D)
                (a.sequent [] us (Ω.map (codeTy numbers.formers X.number)) (codeFacts X M hs))) →
            HasTree numbers X M D hs (instanceOf [] us 0 c.conclusion))
          (c.unknowns.map (fieldAt [])) := by
  constructor
  · intro kept Ω hs us fields given
    exact (inNumbers_recorded _).mp (kept (hs.map plain) [] us h0.symm fields given)
  · intro all Ω hs τ us count fields given
    obtain rfl := List.length_eq_zero_iff.mp (count.trans h0)
    obtain ⟨hs, rfl⟩ : ∃ is : Facts Judged B Ω, is.map plain = hs := ⟨hs.map alone, by
      rw [List.map_map]
      exact (List.map_congr_left fun j _ => plain_alone j).trans (List.map_id _)⟩
    exact (inNumbers_recorded _).mpr (all hs us fields given)

theorem kept_sub_zero_params_iff {cs : List InferenceCode} (h0 : ∀ c ∈ cs, c.parameters = 0) :
    (∀ c ∈ cs, c.KeptBy numbers X M (Recorded D)) ↔
    ∀ {Ω : List (Ty H V)} (hs : Facts Judged B Ω), ∀ c ∈ cs,
      ForValues numbers X M Ω
        (fun us =>
          (∀ a ∈ c.premises,
            InNumbers X M numbers (Recorded D)
              (a.sequent [] us (Ω.map (codeTy numbers.formers X.number)) (codeFacts X M hs))) →
          HasTree numbers X M D hs (instanceOf [] us 0 c.conclusion))
        (c.unknowns.map (fieldAt [])) :=
  ⟨fun kept _ hs c mem => (keptBy_iff_zero_params (h0 c mem)).mp (kept c mem) hs,
   fun kept c mem => (keptBy_iff_zero_params (h0 c mem)).mpr fun hs => kept hs c mem⟩

theorem inNumbers_plain_iff {hs : Facts Judged B Γ} {j : J B Γ} :
    InNumbers X M numbers (Recorded D)
      ⟨Γ.map (codeTy numbers.formers X.number), codeFacts X M hs,
        codeJudgment numbers X M (plain j)⟩ ↔ D ⟨Γ, hs, j⟩ :=
  (inNumbers_recorded _).trans (hasTree_iff j)

theorem inNumbers_freshVar_iff {hs : Facts Judged B Γ} {j : J B (varTy :: Γ)} :
    InNumbers X M numbers (Recorded D)
      ⟨.former 0 [] :: Γ.map (codeTy numbers.formers X.number),
        (codeFacts X M hs).map (·.lift 0 1),
        codeJudgment numbers X M (plain j)⟩ ↔
      D ⟨varTy :: Γ, weakenFacts [varTy] hs, j⟩ := by
  have hctx : .former 0 [] :: Γ.map (codeTy numbers.formers X.number) =
      (varTy :: Γ).map (codeTy numbers.formers X.number) := rfl
  have hhyps : (codeFacts X M hs).map (·.lift 0 1) = codeFacts X M (weakenFacts [varTy] hs) :=
    (code_weaken_facts X M [varTy] hs).symm
  rw [hctx, hhyps]
  exact (inNumbers_recorded _).trans (hasTree_iff j)

theorem inNumbers_freshBinderAtom_iff {hs : Facts Judged B Γ} {j : J B (atomTy :: Γ)} :
    InNumbers X M numbers (Recorded D)
      ⟨.former 3 [] :: Γ.map (codeTy numbers.formers X.number),
        binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1),
        codeJudgment numbers X M (plain j)⟩ ↔
      D ⟨atomTy :: Γ, binderVarJ (.var .zero) :: weakenFacts [atomTy] hs, j⟩ := by
  have hctx : .former 3 [] :: Γ.map (codeTy numbers.formers X.number) =
      (atomTy :: Γ).map (codeTy numbers.formers X.number) := rfl
  have hhyps : binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1) =
      codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs) := by
    have h1 : (codeFacts X M hs).map (·.lift 0 1) = codeFacts X M (weakenFacts [atomTy] hs) :=
      (code_weaken_facts X M [atomTy] hs).symm
    rw [h1]; rfl
  rw [hctx, hhyps]
  exact (inNumbers_recorded _).trans (hasTree_iff j)

theorem inNumbers_freshVar2_iff {hs : Facts Judged B Γ} {j : J B (varTy :: varTy :: Γ)} :
    InNumbers X M numbers (Recorded D)
      ⟨.former 0 [] :: .former 0 [] :: Γ.map (codeTy numbers.formers X.number),
        (codeFacts X M hs).map (·.lift 0 2),
        codeJudgment numbers X M (plain j)⟩ ↔
      D ⟨varTy :: varTy :: Γ, weakenFacts [varTy, varTy] hs, j⟩ := by
  have hctx : .former 0 [] :: .former 0 [] :: Γ.map (codeTy numbers.formers X.number) =
      (varTy :: varTy :: Γ).map (codeTy numbers.formers X.number) := rfl
  have hhyps : (codeFacts X M hs).map (·.lift 0 2) = codeFacts X M (weakenFacts [varTy, varTy] hs) :=
    (code_weaken_facts X M [varTy, varTy] hs).symm
  rw [hctx, hhyps]
  exact (inNumbers_recorded _).trans (hasTree_iff j)

macro "written_out_group" grp:ident : tactic => `(tactic| (
  simp only [$grp:ident, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_implies, List.map_cons, List.map_nil, fieldAt, SortCode.substAll, SortCode.subst,
    forValues_var, forValues_name, forValues_value, forValues_atom, forValues_atoms,
    forValues_body, forValues_clause, forValues_conjClause, forValues_entry, forValues_answer,
    forValues_atomTag, forValues_bindings, forValues_lookupRes, forValues_maybeBindings,
    forValues_occursRes, forValues_pairKind, forValues_matchRes,
    forValues_varBody, forValues_atomClause, forValues_atomConj, forValues_varEntry,
    forValues_varAnswer, forValues_varMatchRes, forValues_nil,
    PremiseCode.sequent, List.length_nil, List.length_cons, List.nil_append, List.cons_append,
    instanceOf, fill, fillFields, children, HeadCode.subst,
    Nat.reduceAdd, here, substituteMany_supplied_nil, SignatureIndexedABT.Scheme.lift_nothing,
    supplied_one_idx0, map_lift_zero, List.map_id',
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at *))

/-! ### Typed closure records for all 8 rule groups (all 168 inferences) -/

structure Group1Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  differentAtom : ∀ a b, D ⟨Γ, hs, apartJ a b⟩ → D ⟨Γ, hs, differentJ a b⟩
  distinctName : ∀ a b, D ⟨Γ, hs, apartJ a b⟩ → D ⟨Γ, hs, distinctJ a b⟩
  nonExprSym : ∀ n, D ⟨Γ, hs, nonExprJ (symTerm n)⟩
  nonExprVar : ∀ v, D ⟨Γ, hs, nonExprJ (varTerm v)⟩
  nonExprVal : ∀ k, D ⟨Γ, hs, nonExprJ (valTerm k)⟩
  nonExprCons : ∀ h t, D ⟨Γ, hs, nonExprJ (consCellTerm h t)⟩
  nonExprLit : ∀ a, D ⟨Γ, hs, nonExprJ (aLitTerm a)⟩
  nonExprBinder : ∀ b, D ⟨Γ, hs, binderVarJ b⟩ → D ⟨Γ, hs, nonExprJ b⟩
  tagSym : ∀ n, D ⟨Γ, hs, atomTagJ (symTerm n) tgSymTerm⟩
  tagVar : ∀ v, D ⟨Γ, hs, atomTagJ (varTerm v) tgVarTerm⟩
  tagVal : ∀ k, D ⟨Γ, hs, atomTagJ (valTerm k) tgValTerm⟩
  tagExpr : ∀ xs, D ⟨Γ, hs, atomTagJ (exprTerm xs) tgExprTerm⟩
  tagCons : ∀ h t, D ⟨Γ, hs, atomTagJ (consCellTerm h t) tgConsTerm⟩
  tagLit : ∀ a, D ⟨Γ, hs, atomTagJ (aLitTerm a) tgLitTerm⟩
  tagBinder : ∀ b, D ⟨Γ, hs, binderVarJ b⟩ → D ⟨Γ, hs, atomTagJ b tgBinderTerm⟩
  lookupNil : ∀ v, D ⟨Γ, hs, lookupVarJ bNilTerm v luNoneTerm⟩
  lookupHit : ∀ v a rest, D ⟨Γ, hs, lookupVarJ (bConsTerm v a rest) v (luSomeTerm a)⟩
  lookupMiss : ∀ w a rest v out, D ⟨Γ, hs, lookupVarJ rest v out⟩ → D ⟨Γ, hs, apartJ w v⟩ →
    D ⟨Γ, hs, lookupVarJ (bConsTerm w a rest) v out⟩
  walkVarNil : ∀ v, D ⟨Γ, hs, walkJ bNilTerm (varTerm v) (varTerm v)⟩
  walkVarCons : ∀ w a rest v lu out,
    D ⟨Γ, hs, lookupVarJ (bConsTerm w a rest) v lu⟩ →
    D ⟨Γ, hs, walkStepJ lu (bConsTerm w a rest) v out⟩ →
    D ⟨Γ, hs, walkJ (bConsTerm w a rest) (varTerm v) out⟩
  walkStepNone : ∀ b v, D ⟨Γ, hs, walkStepJ luNoneTerm b v (varTerm v)⟩
  walkStepSome : ∀ a b v out, D ⟨Γ, hs, walkJ b a out⟩ → D ⟨Γ, hs, walkStepJ (luSomeTerm a) b v out⟩
  walkSym : ∀ b n, D ⟨Γ, hs, walkJ b (symTerm n) (symTerm n)⟩
  walkVal : ∀ b k, D ⟨Γ, hs, walkJ b (valTerm k) (valTerm k)⟩
  walkExpr : ∀ b xs, D ⟨Γ, hs, walkJ b (exprTerm xs) (exprTerm xs)⟩
  walkCons : ∀ b h t, D ⟨Γ, hs, walkJ b (consCellTerm h t) (consCellTerm h t)⟩
  walkLit : ∀ b a out, D ⟨Γ, hs, walkJ b a out⟩ → D ⟨Γ, hs, walkJ b (aLitTerm a) out⟩
  walkBinder : ∀ b x, D ⟨Γ, hs, binderVarJ x⟩ → D ⟨Γ, hs, walkJ b x x⟩
  walkLocal : ∀ b x, D ⟨Γ, hs, localBinderJ x⟩ → D ⟨Γ, hs, walkJ b x x⟩

structure Group2Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  occursIn : ∀ v b a wa out, D ⟨Γ, hs, walkJ b a wa⟩ → D ⟨Γ, hs, occursWalkedJ v b wa out⟩ →
    D ⟨Γ, hs, occursInJ v b a out⟩
  occursWalkedHit : ∀ v b, D ⟨Γ, hs, occursWalkedJ v b (varTerm v) occYesTerm⟩
  occursWalkedDiffVar : ∀ v b w, D ⟨Γ, hs, apartJ w v⟩ → D ⟨Γ, hs, occursWalkedJ v b (varTerm w) occNoTerm⟩
  occursWalkedSym : ∀ v b n, D ⟨Γ, hs, occursWalkedJ v b (symTerm n) occNoTerm⟩
  occursWalkedVal : ∀ v b k, D ⟨Γ, hs, occursWalkedJ v b (valTerm k) occNoTerm⟩
  occursWalkedBinder : ∀ v b x, D ⟨Γ, hs, binderVarJ x⟩ → D ⟨Γ, hs, occursWalkedJ v b x occYesTerm⟩
  occursWalkedLocal : ∀ v b x, D ⟨Γ, hs, localBinderJ x⟩ → D ⟨Γ, hs, occursWalkedJ v b x occNoTerm⟩
  occursWalkedExpr : ∀ v b xs out, D ⟨Γ, hs, occursInListJ v b xs out⟩ →
    D ⟨Γ, hs, occursWalkedJ v b (exprTerm xs) out⟩
  occursWalkedCons : ∀ v b h t r1 out, D ⟨Γ, hs, occursInJ v b h r1⟩ → D ⟨Γ, hs, occursNextJ r1 v b t out⟩ →
    D ⟨Γ, hs, occursWalkedJ v b (consCellTerm h t) out⟩
  occursListNil : ∀ v b, D ⟨Γ, hs, occursInListJ v b aNilTerm occNoTerm⟩
  occursListCons : ∀ v b x xs r1 out, D ⟨Γ, hs, occursInJ v b x r1⟩ → D ⟨Γ, hs, occursListNextJ r1 v b xs out⟩ →
    D ⟨Γ, hs, occursInListJ v b (aConsTerm x xs) out⟩
  occursNextYes : ∀ v b t, D ⟨Γ, hs, occursNextJ occYesTerm v b t occYesTerm⟩
  occursNextNo : ∀ v b t out, D ⟨Γ, hs, occursInJ v b t out⟩ → D ⟨Γ, hs, occursNextJ occNoTerm v b t out⟩
  occursListNextYes : ∀ v b xs, D ⟨Γ, hs, occursListNextJ occYesTerm v b xs occYesTerm⟩
  occursListNextNo : ∀ v b xs out, D ⟨Γ, hs, occursInListJ v b xs out⟩ →
    D ⟨Γ, hs, occursListNextJ occNoTerm v b xs out⟩
  bindNoOccurs : ∀ v a b, D ⟨Γ, hs, bindIfNoOccursJ occNoTerm v a b (mbSomeTerm (bConsTerm v a b))⟩
  bindYesOccurs : ∀ v a b, D ⟨Γ, hs, bindIfNoOccursJ occYesTerm v a b mbNoneTerm⟩

structure Group3Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  pairKindVarVar : D ⟨Γ, hs, unifyPairKindJ tgVarTerm tgVarTerm pkVarVarTerm⟩
  pairKindVarLeft : ∀ t2, D ⟨Γ, hs, apartJ t2 tgVarTerm⟩ →
    D ⟨Γ, hs, unifyPairKindJ tgVarTerm t2 pkVarLeftTerm⟩
  pairKindVarRight : ∀ t1, D ⟨Γ, hs, apartJ t1 tgVarTerm⟩ →
    D ⟨Γ, hs, unifyPairKindJ t1 tgVarTerm pkVarRightTerm⟩
  pairKindSame : ∀ t, D ⟨Γ, hs, apartJ t tgVarTerm⟩ → D ⟨Γ, hs, unifyPairKindJ t t pkSameTerm⟩
  pairKindConsExpr : D ⟨Γ, hs, unifyPairKindJ tgConsTerm tgExprTerm pkConsExprTerm⟩
  pairKindExprCons : D ⟨Γ, hs, unifyPairKindJ tgExprTerm tgConsTerm pkExprConsTerm⟩
  pairKindDiffOther : ∀ t1 t2, D ⟨Γ, hs, apartJ t1 t2⟩ → D ⟨Γ, hs, apartJ t1 tgVarTerm⟩ →
    D ⟨Γ, hs, apartJ t2 tgVarTerm⟩ → D ⟨Γ, hs, apartJ t1 tgConsTerm⟩ → D ⟨Γ, hs, apartJ t1 tgExprTerm⟩ →
    D ⟨Γ, hs, unifyPairKindJ t1 t2 pkDiffTerm⟩
  pairKindDiffCons : ∀ t2, D ⟨Γ, hs, apartJ t2 tgVarTerm⟩ → D ⟨Γ, hs, apartJ t2 tgConsTerm⟩ →
    D ⟨Γ, hs, apartJ t2 tgExprTerm⟩ → D ⟨Γ, hs, unifyPairKindJ tgConsTerm t2 pkDiffTerm⟩
  pairKindDiffExpr : ∀ t2, D ⟨Γ, hs, apartJ t2 tgVarTerm⟩ → D ⟨Γ, hs, apartJ t2 tgExprTerm⟩ →
    D ⟨Γ, hs, apartJ t2 tgConsTerm⟩ → D ⟨Γ, hs, unifyPairKindJ tgExprTerm t2 pkDiffTerm⟩
  unify : ∀ a c b a1 c1 t1 t2 pk out,
    D ⟨Γ, hs, walkJ b a a1⟩ → D ⟨Γ, hs, walkJ b c c1⟩ →
    D ⟨Γ, hs, atomTagJ a1 t1⟩ → D ⟨Γ, hs, atomTagJ c1 t2⟩ →
    D ⟨Γ, hs, unifyPairKindJ t1 t2 pk⟩ → D ⟨Γ, hs, unifyByKindJ pk a1 c1 b out⟩ →
    D ⟨Γ, hs, unifyJ a c b out⟩
  unifyByKindVarVar : ∀ v w b out, D ⟨Γ, hs, unifyVarVarJ v w b out⟩ →
    D ⟨Γ, hs, unifyByKindJ pkVarVarTerm (varTerm v) (varTerm w) b out⟩
  unifyByKindVarLeft : ∀ v c b occ out, D ⟨Γ, hs, occursWalkedJ v b c occ⟩ →
    D ⟨Γ, hs, bindIfNoOccursJ occ v c b out⟩ →
    D ⟨Γ, hs, unifyByKindJ pkVarLeftTerm (varTerm v) c b out⟩
  unifyByKindVarRight : ∀ a w b occ out, D ⟨Γ, hs, occursWalkedJ w b a occ⟩ →
    D ⟨Γ, hs, bindIfNoOccursJ occ w a b out⟩ →
    D ⟨Γ, hs, unifyByKindJ pkVarRightTerm a (varTerm w) b out⟩
  unifyByKindSame : ∀ a c b out, D ⟨Γ, hs, unifySameJ a c b out⟩ →
    D ⟨Γ, hs, unifyByKindJ pkSameTerm a c b out⟩
  unifyByKindConsExpr : ∀ h t ys b out, D ⟨Γ, hs, unifyConsExprJ h t ys b out⟩ →
    D ⟨Γ, hs, unifyByKindJ pkConsExprTerm (consCellTerm h t) (exprTerm ys) b out⟩
  unifyByKindExprCons : ∀ xs h t b out, D ⟨Γ, hs, unifyExprConsJ xs h t b out⟩ →
    D ⟨Γ, hs, unifyByKindJ pkExprConsTerm (exprTerm xs) (consCellTerm h t) b out⟩
  unifyByKindDiff : ∀ a c b, D ⟨Γ, hs, unifyByKindJ pkDiffTerm a c b mbNoneTerm⟩
  unifyVarVarSame : ∀ v b, D ⟨Γ, hs, unifyVarVarJ v v b (mbSomeTerm b)⟩
  unifyVarVarDiff : ∀ v w b, D ⟨Γ, hs, apartJ v w⟩ →
    D ⟨Γ, hs, unifyVarVarJ v w b (mbSomeTerm (bConsTerm v (varTerm w) b))⟩

structure Group4Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  unifySameSymEq : ∀ n b, D ⟨Γ, hs, unifySameJ (symTerm n) (symTerm n) b (mbSomeTerm b)⟩
  unifySameSymNeq : ∀ n1 n2 b, D ⟨Γ, hs, apartJ n1 n2⟩ →
    D ⟨Γ, hs, unifySameJ (symTerm n1) (symTerm n2) b mbNoneTerm⟩
  unifySameValEq : ∀ k b, D ⟨Γ, hs, unifySameJ (valTerm k) (valTerm k) b (mbSomeTerm b)⟩
  unifySameValNeq : ∀ k1 k2 b, D ⟨Γ, hs, apartJ k1 k2⟩ →
    D ⟨Γ, hs, unifySameJ (valTerm k1) (valTerm k2) b mbNoneTerm⟩
  unifySameExpr : ∀ xs ys b out, D ⟨Γ, hs, unifyListJ xs ys b out⟩ →
    D ⟨Γ, hs, unifySameJ (exprTerm xs) (exprTerm ys) b out⟩
  unifySameCons : ∀ h1 t1 h2 t2 b mb1 out, D ⟨Γ, hs, unifyJ h1 h2 b mb1⟩ →
    D ⟨Γ, hs, unifyThenJ mb1 t1 t2 out⟩ →
    D ⟨Γ, hs, unifySameJ (consCellTerm h1 t1) (consCellTerm h2 t2) b out⟩
  unifySameBinderEq : ∀ x b, D ⟨Γ, hs, binderVarJ x⟩ → D ⟨Γ, hs, unifySameJ x x b (mbSomeTerm b)⟩
  unifySameBinderNeq : ∀ x y b, D ⟨Γ, hs, binderVarJ x⟩ → D ⟨Γ, hs, binderVarJ y⟩ →
    D ⟨Γ, hs, apartJ x y⟩ → D ⟨Γ, hs, unifySameJ x y b mbNoneTerm⟩
  unifyConsExprNil : ∀ h t b, D ⟨Γ, hs, unifyConsExprJ h t aNilTerm b mbNoneTerm⟩
  unifyConsExprCons : ∀ h t y ys b mb1 out, D ⟨Γ, hs, unifyJ h y b mb1⟩ →
    D ⟨Γ, hs, unifyThenJ mb1 t (exprTerm ys) out⟩ →
    D ⟨Γ, hs, unifyConsExprJ h t (aConsTerm y ys) b out⟩
  unifyExprConsNil : ∀ h t b, D ⟨Γ, hs, unifyExprConsJ aNilTerm h t b mbNoneTerm⟩
  unifyExprConsCons : ∀ x xs h t b mb1 out, D ⟨Γ, hs, unifyJ x h b mb1⟩ →
    D ⟨Γ, hs, unifyThenJ mb1 (exprTerm xs) t out⟩ →
    D ⟨Γ, hs, unifyExprConsJ (aConsTerm x xs) h t b out⟩
  unifyListNilNil : ∀ b, D ⟨Γ, hs, unifyListJ aNilTerm aNilTerm b (mbSomeTerm b)⟩
  unifyListNilCons : ∀ y ys b, D ⟨Γ, hs, unifyListJ aNilTerm (aConsTerm y ys) b mbNoneTerm⟩
  unifyListConsNil : ∀ x xs b, D ⟨Γ, hs, unifyListJ (aConsTerm x xs) aNilTerm b mbNoneTerm⟩
  unifyListConsCons : ∀ x xs y ys b mb1 out, D ⟨Γ, hs, unifyJ x y b mb1⟩ →
    D ⟨Γ, hs, unifyListNextJ mb1 xs ys out⟩ →
    D ⟨Γ, hs, unifyListJ (aConsTerm x xs) (aConsTerm y ys) b out⟩
  unifyListNextNone : ∀ xs ys, D ⟨Γ, hs, unifyListNextJ mbNoneTerm xs ys mbNoneTerm⟩
  unifyListNextSome : ∀ b1 xs ys out, D ⟨Γ, hs, unifyListJ xs ys b1 out⟩ →
    D ⟨Γ, hs, unifyListNextJ (mbSomeTerm b1) xs ys out⟩
  unifyThenNone : ∀ a c, D ⟨Γ, hs, unifyThenJ mbNoneTerm a c mbNoneTerm⟩
  unifyThenSome : ∀ b1 a c out, D ⟨Γ, hs, unifyJ a c b1 out⟩ →
    D ⟨Γ, hs, unifyThenJ (mbSomeTerm b1) a c out⟩

structure Group5Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  mkConsExpr : ∀ h ts, D ⟨Γ, hs, mkConsJ h (exprTerm ts) (exprTerm (aConsTerm h ts))⟩
  mkConsOther : ∀ h t, D ⟨Γ, hs, nonExprJ t⟩ → D ⟨Γ, hs, mkConsJ h t (consCellTerm h t)⟩
  derefSym : ∀ b n, D ⟨Γ, hs, derefAtomJ b (symTerm n) (symTerm n)⟩
  derefVal : ∀ b k, D ⟨Γ, hs, derefAtomJ b (valTerm k) (valTerm k)⟩
  derefBinder : ∀ b x, D ⟨Γ, hs, binderVarJ x⟩ → D ⟨Γ, hs, derefAtomJ b x x⟩
  derefVar : ∀ b v lu out, D ⟨Γ, hs, lookupVarJ b v lu⟩ → D ⟨Γ, hs, derefLookupJ lu b v out⟩ →
    D ⟨Γ, hs, derefAtomJ b (varTerm v) out⟩
  derefLookupNone : ∀ b v, D ⟨Γ, hs, derefLookupJ luNoneTerm b v (varTerm v)⟩
  derefLookupSome : ∀ a b v out, D ⟨Γ, hs, derefAtomJ b a out⟩ →
    D ⟨Γ, hs, derefLookupJ (luSomeTerm a) b v out⟩
  derefExpr : ∀ b xs ys, D ⟨Γ, hs, derefAtomsJ b xs ys⟩ →
    D ⟨Γ, hs, derefAtomJ b (exprTerm xs) (exprTerm ys)⟩
  derefCons : ∀ b h t h2 t2 out, D ⟨Γ, hs, derefAtomJ b h h2⟩ → D ⟨Γ, hs, derefAtomJ b t t2⟩ →
    D ⟨Γ, hs, mkConsJ h2 t2 out⟩ → D ⟨Γ, hs, derefAtomJ b (consCellTerm h t) out⟩
  derefLit : ∀ b a out, D ⟨Γ, hs, derefAtomJ b a out⟩ → D ⟨Γ, hs, derefAtomJ b (aLitTerm a) out⟩
  derefAtomsNil : ∀ b, D ⟨Γ, hs, derefAtomsJ b aNilTerm aNilTerm⟩
  derefAtomsCons : ∀ b x xs y ys, D ⟨Γ, hs, derefAtomJ b x y⟩ → D ⟨Γ, hs, derefAtomsJ b xs ys⟩ →
    D ⟨Γ, hs, derefAtomsJ b (aConsTerm x xs) (aConsTerm y ys)⟩
  derefBodyAtom : ∀ b a a2, D ⟨Γ, hs, derefAtomJ b a a2⟩ →
    D ⟨Γ, hs, derefBodyJ b (bodyTerm a) (bodyTerm a2)⟩
  derefBodyFresh : ∀ b f f2,
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, derefBodyJ (weaken1 b) f f2⟩ →
    D ⟨Γ, hs, derefBodyJ b (bodyFreshTerm f) (bodyFreshTerm f2)⟩
  derefClauseRule : ∀ b p p2 r r2, D ⟨Γ, hs, derefAtomJ b p p2⟩ → D ⟨Γ, hs, derefBodyJ b r r2⟩ →
    D ⟨Γ, hs, derefClauseJ b (ruleTerm p r) (ruleTerm p2 r2)⟩
  derefClauseBind : ∀ b c c2,
    D ⟨atomTy :: Γ, binderVarJ (.var .zero) :: weakenFacts [atomTy] hs, derefClauseJ (weaken1 b) c c2⟩ →
    D ⟨Γ, hs, derefClauseJ b (bindTerm c) (bindTerm c2)⟩
  derefConjDone : ∀ b a a2, D ⟨Γ, hs, derefAtomJ b a a2⟩ →
    D ⟨Γ, hs, derefConjJ b (cDoneTerm a) (cDoneTerm a2)⟩
  derefConjGoal : ∀ b p p2 rest rest2, D ⟨Γ, hs, derefAtomJ b p p2⟩ → D ⟨Γ, hs, derefConjJ b rest rest2⟩ →
    D ⟨Γ, hs, derefConjJ b (cGoalTerm p rest) (cGoalTerm p2 rest2)⟩
  derefConjBind : ∀ b c c2,
    D ⟨atomTy :: Γ, binderVarJ (.var .zero) :: weakenFacts [atomTy] hs, derefConjJ (weaken1 b) c c2⟩ →
    D ⟨Γ, hs, derefConjJ b (cBindTerm c) (cBindTerm c2)⟩

structure Group6Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  wrapValSym : ∀ n, D ⟨Γ, hs, wrapValJ (symTerm n) (aLitTerm (symTerm n))⟩
  wrapValVar : ∀ v, D ⟨Γ, hs, wrapValJ (varTerm v) (varTerm v)⟩
  wrapValVal : ∀ k, D ⟨Γ, hs, wrapValJ (valTerm k) (valTerm k)⟩
  wrapValExprNil : D ⟨Γ, hs, wrapValJ (exprTerm aNilTerm) (exprTerm aNilTerm)⟩
  wrapValExprCons : ∀ x xs, D ⟨Γ, hs, wrapValJ (exprTerm (aConsTerm x xs)) (aLitTerm (exprTerm (aConsTerm x xs)))⟩
  wrapValCons : ∀ h t, D ⟨Γ, hs, wrapValJ (consCellTerm h t) (aLitTerm (consCellTerm h t))⟩
  wrapValLit : ∀ a, D ⟨Γ, hs, wrapValJ (aLitTerm a) (aLitTerm a)⟩
  wrapValBinder : ∀ b, D ⟨Γ, hs, binderVarJ b⟩ → D ⟨Γ, hs, wrapValJ b b⟩
  stripLitTopLit : ∀ a, D ⟨Γ, hs, stripLitTopJ (aLitTerm a) a⟩
  stripLitTopOther : ∀ a tg, D ⟨Γ, hs, atomTagJ a tg⟩ → D ⟨Γ, hs, apartJ tg tgLitTerm⟩ →
    D ⟨Γ, hs, stripLitTopJ a a⟩
  stripSym : ∀ n, D ⟨Γ, hs, stripLitJ (symTerm n) (symTerm n)⟩
  stripVar : ∀ v, D ⟨Γ, hs, stripLitJ (varTerm v) (varTerm v)⟩
  stripVal : ∀ k, D ⟨Γ, hs, stripLitJ (valTerm k) (valTerm k)⟩
  stripBinder : ∀ x, D ⟨Γ, hs, binderVarJ x⟩ → D ⟨Γ, hs, stripLitJ x x⟩
  stripLitWrap : ∀ a a2, D ⟨Γ, hs, stripLitJ a a2⟩ → D ⟨Γ, hs, stripLitJ (aLitTerm a) a2⟩
  stripExpr : ∀ xs ys, D ⟨Γ, hs, stripLitAtomsJ xs ys⟩ → D ⟨Γ, hs, stripLitJ (exprTerm xs) (exprTerm ys)⟩
  stripCons : ∀ h t h2 t2, D ⟨Γ, hs, stripLitJ h h2⟩ → D ⟨Γ, hs, stripLitJ t t2⟩ →
    D ⟨Γ, hs, stripLitJ (consCellTerm h t) (consCellTerm h2 t2)⟩
  stripAtomsNil : D ⟨Γ, hs, stripLitAtomsJ aNilTerm aNilTerm⟩
  stripAtomsCons : ∀ x xs y ys, D ⟨Γ, hs, stripLitJ x y⟩ → D ⟨Γ, hs, stripLitAtomsJ xs ys⟩ →
    D ⟨Γ, hs, stripLitAtomsJ (aConsTerm x xs) (aConsTerm y ys)⟩
  stripBodyAtom : ∀ a a2, D ⟨Γ, hs, stripLitJ a a2⟩ → D ⟨Γ, hs, stripLitBodyJ (bodyTerm a) (bodyTerm a2)⟩
  stripBodyFresh : ∀ f f2,
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, stripLitBodyJ f f2⟩ →
    D ⟨Γ, hs, stripLitBodyJ (bodyFreshTerm f) (bodyFreshTerm f2)⟩
  stripClauseRule : ∀ p p2 bd bd2, D ⟨Γ, hs, stripLitJ p p2⟩ → D ⟨Γ, hs, stripLitBodyJ bd bd2⟩ →
    D ⟨Γ, hs, stripLitClauseJ (ruleTerm p bd) (ruleTerm p2 bd2)⟩
  stripClauseBind : ∀ c c2,
    D ⟨atomTy :: Γ, binderVarJ (.var .zero) :: weakenFacts [atomTy] hs, stripLitClauseJ c c2⟩ →
    D ⟨Γ, hs, stripLitClauseJ (bindTerm c) (bindTerm c2)⟩
  stripConjDone : ∀ a a2, D ⟨Γ, hs, stripLitJ a a2⟩ → D ⟨Γ, hs, stripLitConjJ (cDoneTerm a) (cDoneTerm a2)⟩
  stripConjGoal : ∀ p p2 rest rest2, D ⟨Γ, hs, stripLitJ p p2⟩ → D ⟨Γ, hs, stripLitConjJ rest rest2⟩ →
    D ⟨Γ, hs, stripLitConjJ (cGoalTerm p rest) (cGoalTerm p2 rest2)⟩
  stripConjBind : ∀ c c2,
    D ⟨atomTy :: Γ, binderVarJ (.var .zero) :: weakenFacts [atomTy] hs, stripLitConjJ c c2⟩ →
    D ⟨Γ, hs, stripLitConjJ (cBindTerm c) (cBindTerm c2)⟩

structure Group7Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  substVarSym : ∀ z r n, D ⟨Γ, hs, substVarAtomJ z r (symTerm n) (symTerm n)⟩
  substVarVal : ∀ z r k, D ⟨Γ, hs, substVarAtomJ z r (valTerm k) (valTerm k)⟩
  substVarBinder : ∀ z r b, D ⟨Γ, hs, binderVarJ b⟩ → D ⟨Γ, hs, substVarAtomJ z r b b⟩
  substVarHit : ∀ z r, D ⟨Γ, hs, substVarAtomJ z r (varTerm z) r⟩
  substVarMiss : ∀ z r w, D ⟨Γ, hs, apartJ w z⟩ → D ⟨Γ, hs, substVarAtomJ z r (varTerm w) (varTerm w)⟩
  substVarExpr : ∀ z r xs ys, D ⟨Γ, hs, substVarAtomsJ z r xs ys⟩ →
    D ⟨Γ, hs, substVarAtomJ z r (exprTerm xs) (exprTerm ys)⟩
  substVarCons : ∀ z r h t h2 t2, D ⟨Γ, hs, substVarAtomJ z r h h2⟩ → D ⟨Γ, hs, substVarAtomJ z r t t2⟩ →
    D ⟨Γ, hs, substVarAtomJ z r (consCellTerm h t) (consCellTerm h2 t2)⟩
  substVarLit : ∀ z r r0 a a2, D ⟨Γ, hs, stripLitTopJ r r0⟩ → D ⟨Γ, hs, substVarAtomJ z r0 a a2⟩ →
    D ⟨Γ, hs, substVarAtomJ z r (aLitTerm a) (aLitTerm a2)⟩
  substVarListNil : ∀ z r, D ⟨Γ, hs, substVarAtomsJ z r aNilTerm aNilTerm⟩
  substVarListCons : ∀ z r x xs y ys, D ⟨Γ, hs, substVarAtomJ z r x y⟩ → D ⟨Γ, hs, substVarAtomsJ z r xs ys⟩ →
    D ⟨Γ, hs, substVarAtomsJ z r (aConsTerm x xs) (aConsTerm y ys)⟩
  substVarBodyAtom : ∀ z r a a2, D ⟨Γ, hs, substVarAtomJ z r a a2⟩ →
    D ⟨Γ, hs, substVarBodyJ z r (bodyTerm a) (bodyTerm a2)⟩
  substVarBodyFresh : ∀ z r b b2,
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, substVarBodyJ (weaken1 z) (weaken1 r) b b2⟩ →
    D ⟨Γ, hs, substVarBodyJ z r (bodyFreshTerm b) (bodyFreshTerm b2)⟩
  substVarClauseRule : ∀ z r p p2 b b2, D ⟨Γ, hs, substVarAtomJ z r p p2⟩ → D ⟨Γ, hs, substVarBodyJ z r b b2⟩ →
    D ⟨Γ, hs, substVarClauseJ z r (ruleTerm p b) (ruleTerm p2 b2)⟩
  substVarClauseBind : ∀ z r c c2,
    D ⟨atomTy :: Γ, binderVarJ (.var .zero) :: weakenFacts [atomTy] hs,
      substVarClauseJ (weaken1 z) (weaken1 r) c c2⟩ →
    D ⟨Γ, hs, substVarClauseJ z r (bindTerm c) (bindTerm c2)⟩
  substVarConjDone : ∀ z r a a2, D ⟨Γ, hs, substVarAtomJ z r a a2⟩ →
    D ⟨Γ, hs, substVarConjJ z r (cDoneTerm a) (cDoneTerm a2)⟩
  substVarConjGoal : ∀ z r p p2 rest rest2, D ⟨Γ, hs, substVarAtomJ z r p p2⟩ →
    D ⟨Γ, hs, substVarConjJ z r rest rest2⟩ →
    D ⟨Γ, hs, substVarConjJ z r (cGoalTerm p rest) (cGoalTerm p2 rest2)⟩
  substVarConjBind : ∀ z r c c2,
    D ⟨atomTy :: Γ, binderVarJ (.var .zero) :: weakenFacts [atomTy] hs,
      substVarConjJ (weaken1 z) (weaken1 r) c c2⟩ →
    D ⟨Γ, hs, substVarConjJ z r (cBindTerm c) (cBindTerm c2)⟩
  substEntryItem : ∀ z r a a2, D ⟨Γ, hs, substVarAtomJ z r a a2⟩ →
    D ⟨Γ, hs, substEntryVarJ z r (itemTerm a) (itemTerm a2)⟩
  substEntryBind : ∀ z r e e2,
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, substEntryVarJ (weaken1 z) (weaken1 r) e e2⟩ →
    D ⟨Γ, hs, substEntryVarJ z r (itemBindTerm e) (itemBindTerm e2)⟩

structure Group8Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  elimBindNil : ∀ z r, D ⟨Γ, hs, elimVarBindingsJ z r bNilTerm bNilTerm⟩
  elimBindHit : ∀ z r a rest b2, D ⟨Γ, hs, elimVarBindingsJ z r rest b2⟩ →
    D ⟨Γ, hs, elimVarBindingsJ z r (bConsTerm z a rest) b2⟩
  elimBindMiss : ∀ z r w a a2 rest b2,
    D ⟨Γ, hs, substVarAtomJ z r a a2⟩ → D ⟨Γ, hs, elimVarBindingsJ z r rest b2⟩ →
    D ⟨Γ, hs, apartJ w z⟩ →
    D ⟨Γ, hs, elimVarBindingsJ z r (bConsTerm w a rest) (bConsTerm w a2 b2)⟩
  elimMrNone : ∀ z, D ⟨Γ, hs, elimMatchResJ z mrNoneTerm mrNoneTerm⟩
  elimMrFresh : ∀ z f f2,
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, elimMatchResJ (weaken1 z) f f2⟩ →
    D ⟨Γ, hs, elimMatchResJ z (mrFreshTerm f) (mrFreshTerm f2)⟩
  elimMrOk : ∀ z b bd lu out, D ⟨Γ, hs, lookupVarJ b z lu⟩ → D ⟨Γ, hs, elimMatchOkJ lu z b bd out⟩ →
    D ⟨Γ, hs, elimMatchResJ z (mrOkTerm b bd) out⟩
  elimMrOkNone : ∀ z b bd, D ⟨Γ, hs, elimMatchOkJ luNoneTerm z b bd (mrOkTerm b bd)⟩
  elimMrOkSome : ∀ a z b bd valD valW b2 bd2,
    D ⟨Γ, hs, derefAtomJ b a valD⟩ → D ⟨Γ, hs, wrapValJ valD valW⟩ →
    D ⟨Γ, hs, elimVarBindingsJ z valD b b2⟩ → D ⟨Γ, hs, substVarBodyJ z valW bd bd2⟩ →
    D ⟨Γ, hs, elimMatchOkJ (luSomeTerm a) z b bd (mrOkTerm b2 bd2)⟩
  closeMatchDrop : ∀ r, D ⟨Γ, hs, closeMatchResJ (lamTerm (weaken1 r)) r⟩
  closeMatchKeep : ∀ f,
    D ⟨varTy :: varTy :: Γ, weakenFacts [varTy, varTy] hs, apartJ (atVarOuter f) (atVarInner f)⟩ →
    D ⟨Γ, hs, closeMatchResJ (lamTerm f) (mrFreshTerm f)⟩
  mkMatchNone : ∀ bd, D ⟨Γ, hs, mkMatchResJ mbNoneTerm bd mrNoneTerm⟩
  mkMatchSome : ∀ b bd, D ⟨Γ, hs, mkMatchResJ (mbSomeTerm b) bd (mrOkTerm b bd)⟩
  matchClauseRule : ∀ pat rhs arg b mb out,
    D ⟨Γ, hs, unifyJ pat arg b mb⟩ → D ⟨Γ, hs, mkMatchResJ mb rhs out⟩ →
    D ⟨Γ, hs, matchClauseJ (ruleTerm pat rhs) arg b out⟩
  matchClauseBind : ∀ c arg b r r2 out,
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, matchClauseJ (openAtomAsVar c) (weaken1 arg) (weaken1 b) r⟩ →
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, elimMatchResJ (.var .zero) r r2⟩ →
    D ⟨Γ, hs, closeMatchResJ (lamTerm r2) out⟩ →
    D ⟨Γ, hs, matchClauseJ (bindTerm c) arg b out⟩
  matchEntryItem : ∀ a cl b out, D ⟨Γ, hs, matchClauseJ cl a b out⟩ →
    D ⟨Γ, hs, matchEntryClauseJ (itemTerm a) cl b out⟩
  matchEntryBind : ∀ e cl b r r2 out,
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, matchEntryClauseJ e (weaken1 cl) (weaken1 b) r⟩ →
    D ⟨varTy :: Γ, weakenFacts [varTy] hs, elimMatchResJ (.var .zero) r r2⟩ →
    D ⟨Γ, hs, closeMatchResJ (lamTerm r2) out⟩ →
    D ⟨Γ, hs, matchEntryClauseJ (itemBindTerm e) cl b out⟩
  closeFreshDrop : ∀ a, D ⟨Γ, hs, closeFreshJ (lamTerm (weaken1 a)) a⟩
  closeFreshKeep : ∀ f,
    D ⟨varTy :: varTy :: Γ, weakenFacts [varTy, varTy] hs, apartJ (atVarOuter f) (atVarInner f)⟩ →
    D ⟨Γ, hs, closeFreshJ (lamTerm f) (ansFreshTerm f)⟩

/-! ### Unpacking `KeptBy` into typed rule closures for all 8 groups -/

theorem group1Closed_of_kept (kept : ∀ c ∈ group1Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group1Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) plain_group1).mp kept hs
  clear kept
  written_out_group group1Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
          r20, r21, r22, r23, r24, r25, r26, r27, r28⟩ := all
  exact
    { differentAtom := fun a b p => ht.mp (r0 a b (ht.mpr p))
      distinctName := fun a b p => ht.mp (r1 a b (ht.mpr p))
      nonExprSym := fun n => ht.mp (r2 n)
      nonExprVar := fun v => ht.mp (r3 v)
      nonExprVal := fun k => ht.mp (r4 k)
      nonExprCons := fun h t => ht.mp (r5 h t)
      nonExprLit := fun a => ht.mp (r6 a)
      nonExprBinder := fun b p => ht.mp (r7 b (ht.mpr p))
      tagSym := fun n => ht.mp (r8 n)
      tagVar := fun v => ht.mp (r9 v)
      tagVal := fun k => ht.mp (r10 k)
      tagExpr := fun xs => ht.mp (r11 xs)
      tagCons := fun h t => ht.mp (r12 h t)
      tagLit := fun a => ht.mp (r13 a)
      tagBinder := fun b p => ht.mp (r14 b (ht.mpr p))
      lookupNil := fun v => ht.mp (r15 v)
      lookupHit := fun v a rest => ht.mp (r16 v a rest)
      lookupMiss := fun w a rest v out p1 p2 => ht.mp (r17 w a rest v out ⟨ht.mpr p1, ht.mpr p2⟩)
      walkVarNil := fun v => ht.mp (r18 v)
      walkVarCons := fun w a rest v lu out p1 p2 => ht.mp (r19 w a rest v lu out ⟨ht.mpr p1, ht.mpr p2⟩)
      walkStepNone := fun b v => ht.mp (r20 b v)
      walkStepSome := fun a b v out p => ht.mp (r21 a b v out (ht.mpr p))
      walkSym := fun b n => ht.mp (r22 b n)
      walkVal := fun b k => ht.mp (r23 b k)
      walkExpr := fun b xs => ht.mp (r24 b xs)
      walkCons := fun b h t => ht.mp (r25 b h t)
      walkLit := fun b a out p => ht.mp (r26 b a out (ht.mpr p))
      walkBinder := fun b x p => ht.mp (r27 b x (ht.mpr p))
      walkLocal := fun b x p => ht.mp (r28 b x (ht.mpr p)) }

theorem group2Closed_of_kept (kept : ∀ c ∈ group2Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group2Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) plain_group2).mp kept hs
  clear kept
  written_out_group group2Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := all
  exact
    { occursIn := fun v b a wa out p1 p2 => ht.mp (r0 v b a wa out ⟨ht.mpr p1, ht.mpr p2⟩)
      occursWalkedHit := fun v b => ht.mp (r1 v b)
      occursWalkedDiffVar := fun v b w p => ht.mp (r2 v b w (ht.mpr p))
      occursWalkedSym := fun v b n => ht.mp (r3 v b n)
      occursWalkedVal := fun v b k => ht.mp (r4 v b k)
      occursWalkedBinder := fun v b x p => ht.mp (r5 v b x (ht.mpr p))
      occursWalkedLocal := fun v b x p => ht.mp (r6 v b x (ht.mpr p))
      occursWalkedExpr := fun v b xs out p => ht.mp (r7 v b xs out (ht.mpr p))
      occursWalkedCons := fun v b h t r1 out p1 p2 => ht.mp (r8 v b h t r1 out ⟨ht.mpr p1, ht.mpr p2⟩)
      occursListNil := fun v b => ht.mp (r9 v b)
      occursListCons := fun v b x xs r1 out p1 p2 => ht.mp (r10 v b x xs r1 out ⟨ht.mpr p1, ht.mpr p2⟩)
      occursNextYes := fun v b t => ht.mp (r11 v b t)
      occursNextNo := fun v b t out p => ht.mp (r12 v b t out (ht.mpr p))
      occursListNextYes := fun v b xs => ht.mp (r13 v b xs)
      occursListNextNo := fun v b xs out p => ht.mp (r14 v b xs out (ht.mpr p))
      bindNoOccurs := fun v a b => ht.mp (r15 v a b)
      bindYesOccurs := fun v a b => ht.mp (r16 v a b) }

theorem group3Closed_of_kept (kept : ∀ c ∈ group3Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group3Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) plain_group3).mp kept hs
  clear kept
  written_out_group group3Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18⟩ := all
  exact
    { pairKindVarVar := ht.mp r0
      pairKindVarLeft := fun t2 p => ht.mp (r1 t2 (ht.mpr p))
      pairKindVarRight := fun t1 p => ht.mp (r2 t1 (ht.mpr p))
      pairKindSame := fun t p => ht.mp (r3 t (ht.mpr p))
      pairKindConsExpr := ht.mp r4
      pairKindExprCons := ht.mp r5
      pairKindDiffOther := fun t1 t2 p1 p2 p3 p4 p5 =>
        ht.mp (r6 t1 t2 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3, ht.mpr p4, ht.mpr p5⟩)
      pairKindDiffCons := fun t2 p1 p2 p3 => ht.mp (r7 t2 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      pairKindDiffExpr := fun t2 p1 p2 p3 => ht.mp (r8 t2 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      unify := fun a c b a1 c1 t1 t2 pk out p1 p2 p3 p4 p5 p6 =>
        ht.mp (r9 a c b a1 c1 t1 t2 pk out ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3, ht.mpr p4, ht.mpr p5, ht.mpr p6⟩)
      unifyByKindVarVar := fun v w b out p => ht.mp (r10 v w b out (ht.mpr p))
      unifyByKindVarLeft := fun v c b occ out p1 p2 => ht.mp (r11 v c b occ out ⟨ht.mpr p1, ht.mpr p2⟩)
      unifyByKindVarRight := fun a w b occ out p1 p2 => ht.mp (r12 a w b occ out ⟨ht.mpr p1, ht.mpr p2⟩)
      unifyByKindSame := fun a c b out p => ht.mp (r13 a c b out (ht.mpr p))
      unifyByKindConsExpr := fun h t ys b out p => ht.mp (r14 h t ys b out (ht.mpr p))
      unifyByKindExprCons := fun xs h t b out p => ht.mp (r15 xs h t b out (ht.mpr p))
      unifyByKindDiff := fun a c b => ht.mp (r16 a c b)
      unifyVarVarSame := fun v b => ht.mp (r17 v b)
      unifyVarVarDiff := fun v w b p => ht.mp (r18 v w b (ht.mpr p)) }

theorem group4Closed_of_kept (kept : ∀ c ∈ group4Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group4Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) plain_group4).mp kept hs
  clear kept
  written_out_group group4Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩ := all
  exact
    { unifySameSymEq := fun n b => ht.mp (r0 n b)
      unifySameSymNeq := fun n1 n2 b p => ht.mp (r1 n1 n2 b (ht.mpr p))
      unifySameValEq := fun k b => ht.mp (r2 k b)
      unifySameValNeq := fun k1 k2 b p => ht.mp (r3 k1 k2 b (ht.mpr p))
      unifySameExpr := fun xs ys b out p => ht.mp (r4 xs ys b out (ht.mpr p))
      unifySameCons := fun h1 t1 h2 t2 b mb1 out p1 p2 =>
        ht.mp (r5 h1 t1 h2 t2 b mb1 out ⟨ht.mpr p1, ht.mpr p2⟩)
      unifySameBinderEq := fun x b p => ht.mp (r6 x b (ht.mpr p))
      unifySameBinderNeq := fun x y b p1 p2 p3 => ht.mp (r7 x y b ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      unifyConsExprNil := fun h t b => ht.mp (r8 h t b)
      unifyConsExprCons := fun h t y ys b mb1 out p1 p2 =>
        ht.mp (r9 h t y ys b mb1 out ⟨ht.mpr p1, ht.mpr p2⟩)
      unifyExprConsNil := fun h t b => ht.mp (r10 h t b)
      unifyExprConsCons := fun x xs h t b mb1 out p1 p2 =>
        ht.mp (r11 x xs h t b mb1 out ⟨ht.mpr p1, ht.mpr p2⟩)
      unifyListNilNil := fun b => ht.mp (r12 b)
      unifyListNilCons := fun y ys b => ht.mp (r13 y ys b)
      unifyListConsNil := fun x xs b => ht.mp (r14 x xs b)
      unifyListConsCons := fun x xs y ys b mb1 out p1 p2 =>
        ht.mp (r15 x xs y ys b mb1 out ⟨ht.mpr p1, ht.mpr p2⟩)
      unifyListNextNone := fun xs ys => ht.mp (r16 xs ys)
      unifyListNextSome := fun b1 xs ys out p => ht.mp (r17 b1 xs ys out (ht.mpr p))
      unifyThenNone := fun a c => ht.mp (r18 a c)
      unifyThenSome := fun b1 a c out p => ht.mp (r19 b1 a c out (ht.mpr p)) }

theorem group5Closed_of_kept (kept : ∀ c ∈ group5Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group5Closed D hs := by
  have all := (kept_sub_zero_params_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group5Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  have hp {j : J B Γ} := inNumbers_plain_iff (X := X) (M := M) (D := D) (hs := hs) (j := j)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩ := all
  exact
    { mkConsExpr := fun h ts => ht.mp (r0 h ts)
      mkConsOther := fun h t p => ht.mp (r1 h t (hp.mpr p))
      derefSym := fun b n => ht.mp (r2 b n)
      derefVal := fun b k => ht.mp (r3 b k)
      derefBinder := fun b x p => ht.mp (r4 b x (hp.mpr p))
      derefVar := fun b v lu out p1 p2 => ht.mp (r5 b v lu out ⟨hp.mpr p1, hp.mpr p2⟩)
      derefLookupNone := fun b v => ht.mp (r6 b v)
      derefLookupSome := fun a b v out p => ht.mp (r7 a b v out (hp.mpr p))
      derefExpr := fun b xs ys p => ht.mp (r8 b xs ys (hp.mpr p))
      derefCons := fun b h t h2 t2 out p1 p2 p3 => ht.mp (r9 b h t h2 t2 out ⟨hp.mpr p1, hp.mpr p2, hp.mpr p3⟩)
      derefLit := fun b a out p => ht.mp (r10 b a out (hp.mpr p))
      derefAtomsNil := fun b => ht.mp (r11 b)
      derefAtomsCons := fun b x xs y ys p1 p2 => ht.mp (r12 b x xs y ys ⟨hp.mpr p1, hp.mpr p2⟩)
      derefBodyAtom := fun b a a2 p => ht.mp (r13 b a a2 (hp.mpr p))
      derefBodyFresh := fun b f f2 p => ht.mp (r14 b f f2 (by
        rw [← tree_weaken1 (t := varTy) X M b]; exact inNumbers_freshVar_iff.mpr p))
      derefClauseRule := fun b p p2 r r2 p1 p2' => ht.mp (r15 b p p2 r r2 ⟨hp.mpr p1, hp.mpr p2'⟩)
      derefClauseBind := fun b c c2 p => ht.mp (r16 b c c2 (by
        rw [← tree_weaken1 (t := atomTy) X M b]; exact inNumbers_freshBinderAtom_iff.mpr p))
      derefConjDone := fun b a a2 p => ht.mp (r17 b a a2 (hp.mpr p))
      derefConjGoal := fun b p p2 rest rest2 p1 p2' => ht.mp (r18 b p p2 rest rest2 ⟨hp.mpr p1, hp.mpr p2'⟩)
      derefConjBind := fun b c c2 p => ht.mp (r19 b c c2 (by
        rw [← tree_weaken1 (t := atomTy) X M b]; exact inNumbers_freshBinderAtom_iff.mpr p)) }

theorem group6Closed_of_kept (kept : ∀ c ∈ group6Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group6Closed D hs := by
  have all := (kept_sub_zero_params_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group6Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  have hp {j : J B Γ} := inNumbers_plain_iff (X := X) (M := M) (D := D) (hs := hs) (j := j)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
          r20, r21, r22, r23, r24, r25⟩ := all
  exact
    { wrapValSym := fun n => ht.mp (r0 n)
      wrapValVar := fun v => ht.mp (r1 v)
      wrapValVal := fun k => ht.mp (r2 k)
      wrapValExprNil := ht.mp r3
      wrapValExprCons := fun x xs => ht.mp (r4 x xs)
      wrapValCons := fun h t => ht.mp (r5 h t)
      wrapValLit := fun a => ht.mp (r6 a)
      wrapValBinder := fun b p => ht.mp (r7 b (hp.mpr p))
      stripLitTopLit := fun a => ht.mp (r8 a)
      stripLitTopOther := fun a tg p1 p2 => ht.mp (r9 a tg ⟨hp.mpr p1, hp.mpr p2⟩)
      stripSym := fun n => ht.mp (r10 n)
      stripVar := fun v => ht.mp (r11 v)
      stripVal := fun k => ht.mp (r12 k)
      stripBinder := fun x p => ht.mp (r13 x (hp.mpr p))
      stripLitWrap := fun a a2 p => ht.mp (r14 a a2 (hp.mpr p))
      stripExpr := fun xs ys p => ht.mp (r15 xs ys (hp.mpr p))
      stripCons := fun h t h2 t2 p1 p2 => ht.mp (r16 h t h2 t2 ⟨hp.mpr p1, hp.mpr p2⟩)
      stripAtomsNil := ht.mp r17
      stripAtomsCons := fun x xs y ys p1 p2 => ht.mp (r18 x xs y ys ⟨hp.mpr p1, hp.mpr p2⟩)
      stripBodyAtom := fun a a2 p => ht.mp (r19 a a2 (hp.mpr p))
      stripBodyFresh := fun f f2 p => ht.mp (r20 f f2 (inNumbers_freshVar_iff.mpr p))
      stripClauseRule := fun p p2 bd bd2 p1 p2' => ht.mp (r21 p p2 bd bd2 ⟨hp.mpr p1, hp.mpr p2'⟩)
      stripClauseBind := fun c c2 p => ht.mp (r22 c c2 (inNumbers_freshBinderAtom_iff.mpr p))
      stripConjDone := fun a a2 p => ht.mp (r23 a a2 (hp.mpr p))
      stripConjGoal := fun p p2 rest rest2 p1 p2' => ht.mp (r24 p p2 rest rest2 ⟨hp.mpr p1, hp.mpr p2'⟩)
      stripConjBind := fun c c2 p => ht.mp (r25 c c2 (inNumbers_freshBinderAtom_iff.mpr p)) }

theorem group7Closed_of_kept (kept : ∀ c ∈ group7Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group7Closed D hs := by
  have all := (kept_sub_zero_params_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group7Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  have hp {j : J B Γ} := inNumbers_plain_iff (X := X) (M := M) (D := D) (hs := hs) (j := j)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18⟩ := all
  exact
    { substVarSym := fun z r n => ht.mp (r0 z r n)
      substVarVal := fun z r k => ht.mp (r1 z r k)
      substVarBinder := fun z r b p => ht.mp (r2 z r b (hp.mpr p))
      substVarHit := fun z r => ht.mp (r3 z r)
      substVarMiss := fun z r w p => ht.mp (r4 z r w (hp.mpr p))
      substVarExpr := fun z r xs ys p => ht.mp (r5 z r xs ys (hp.mpr p))
      substVarCons := fun z r h t h2 t2 p1 p2 => ht.mp (r6 z r h t h2 t2 ⟨hp.mpr p1, hp.mpr p2⟩)
      substVarLit := fun z r r0 a a2 p1 p2 => ht.mp (r7 z r r0 a a2 ⟨hp.mpr p1, hp.mpr p2⟩)
      substVarListNil := fun z r => ht.mp (r8 z r)
      substVarListCons := fun z r x xs y ys p1 p2 => ht.mp (r9 z r x xs y ys ⟨hp.mpr p1, hp.mpr p2⟩)
      substVarBodyAtom := fun z r a a2 p => ht.mp (r10 z r a a2 (hp.mpr p))
      substVarBodyFresh := fun z r b b2 p => ht.mp (r11 z r b b2 (by
        rw [← tree_weaken1 (t := varTy) X M z, ← tree_weaken1 (t := varTy) X M r]
        exact inNumbers_freshVar_iff.mpr p))
      substVarClauseRule := fun z r p p2 b b2 p1 p2' => ht.mp (r12 z r p p2 b b2 ⟨hp.mpr p1, hp.mpr p2'⟩)
      substVarClauseBind := fun z r c c2 p => ht.mp (r13 z r c c2 (by
        rw [← tree_weaken1 (t := atomTy) X M z, ← tree_weaken1 (t := atomTy) X M r]
        exact inNumbers_freshBinderAtom_iff.mpr p))
      substVarConjDone := fun z r a a2 p => ht.mp (r14 z r a a2 (hp.mpr p))
      substVarConjGoal := fun z r p p2 rest rest2 p1 p2' => ht.mp (r15 z r p p2 rest rest2 ⟨hp.mpr p1, hp.mpr p2'⟩)
      substVarConjBind := fun z r c c2 p => ht.mp (r16 z r c c2 (by
        rw [← tree_weaken1 (t := atomTy) X M z, ← tree_weaken1 (t := atomTy) X M r]
        exact inNumbers_freshBinderAtom_iff.mpr p))
      substEntryItem := fun z r a a2 p => ht.mp (r17 z r a a2 (hp.mpr p))
      substEntryBind := fun z r e e2 p => ht.mp (r18 z r e e2 (by
        rw [← tree_weaken1 (t := varTy) X M z, ← tree_weaken1 (t := varTy) X M r]
        exact inNumbers_freshVar_iff.mpr p)) }

theorem group8Closed_of_kept (kept : ∀ c ∈ group8Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group8Closed D hs := by
  have all := (kept_sub_zero_params_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group8Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  have hp {j : J B Γ} := inNumbers_plain_iff (X := X) (M := M) (D := D) (hs := hs) (j := j)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩ := all
  exact
    { elimBindNil := fun z r => ht.mp (r0 z r)
      elimBindHit := fun z r a rest b2 p => ht.mp (r1 z r a rest b2 (hp.mpr p))
      elimBindMiss := fun z r w a a2 rest b2 p1 p2 p3 =>
        ht.mp (r2 z r w a a2 rest b2 ⟨hp.mpr p1, hp.mpr p2, hp.mpr p3⟩)
      elimMrNone := fun z => ht.mp (r3 z)
      elimMrFresh := fun z f f2 p => ht.mp (r4 z f f2 (by
        rw [← tree_weaken1 (t := varTy) X M z]; exact inNumbers_freshVar_iff.mpr p))
      elimMrOk := fun z b bd lu out p1 p2 => ht.mp (r5 z b bd lu out ⟨hp.mpr p1, hp.mpr p2⟩)
      elimMrOkNone := fun z b bd => ht.mp (r6 z b bd)
      elimMrOkSome := fun a z b bd valD valW b2 bd2 p1 p2 p3 p4 =>
        ht.mp (r7 a z b bd valD valW b2 bd2 ⟨hp.mpr p1, hp.mpr p2, hp.mpr p3, hp.mpr p4⟩)
      closeMatchDrop := fun r => by
        have h := r8 r; rw [← tree_weaken1 (t := varTy) X M r] at h; exact ht.mp h
      closeMatchKeep := fun f p => ht.mp (r9 f (by
        rw [← tree_atVarOuter X M f, ← tree_atVarInner X M f]
        exact inNumbers_freshVar2_iff.mpr p))
      mkMatchNone := fun bd => ht.mp (r10 bd)
      mkMatchSome := fun b bd => ht.mp (r11 b bd)
      matchClauseRule := fun pat rhs arg b mb out p1 p2 => ht.mp (r12 pat rhs arg b mb out ⟨hp.mpr p1, hp.mpr p2⟩)
      matchClauseBind := fun c arg b r r2 out p1 p2 p3 =>
        ht.mp (r13 c arg b r r2 out ⟨by
          rw [← tree_openAtomAsVar X M c, ← tree_weaken1 (t := varTy) X M arg, ← tree_weaken1 (t := varTy) X M b]
          exact inNumbers_freshVar_iff.mpr p1,
          inNumbers_freshVar_iff.mpr p2, hp.mpr p3⟩)
      matchEntryItem := fun a cl b out p => ht.mp (r14 a cl b out (hp.mpr p))
      matchEntryBind := fun e cl b r r2 out p1 p2 p3 =>
        ht.mp (r15 e cl b r r2 out ⟨by
          rw [← tree_weaken1 (t := varTy) X M cl, ← tree_weaken1 (t := varTy) X M b]
          exact inNumbers_freshVar_iff.mpr p1,
          inNumbers_freshVar_iff.mpr p2, hp.mpr p3⟩)
      closeFreshDrop := fun a => by
        have h := r16 a; rw [← tree_weaken1 (t := varTy) X M a] at h; exact ht.mp h
      closeFreshKeep := fun f p => ht.mp (r17 f (by
        rw [← tree_atVarOuter X M f, ← tree_atVarInner X M f]
        exact inNumbers_freshVar2_iff.mpr p)) }

/-- Combined rule & hypothesis closure of `D` across ALL contexts `Γ` and hypothesis lists `hs`,
plus syntactic apartness (supplied by `ApartLaw`). -/
structure AllGroupsClosed (D : Query Judged B → Prop) : Prop where
  hyp : ∀ {Γ} {hs : Facts Judged B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩
  apart : ∀ {Γ} {hs : Facts Judged B Γ} {s : Ty H V} {l r : T B Γ s}, l ≠ r → D ⟨Γ, hs, apartJ l r⟩
  g1 : ∀ {Γ} (hs : Facts Judged B Γ), Group1Closed D hs
  g2 : ∀ {Γ} (hs : Facts Judged B Γ), Group2Closed D hs
  g3 : ∀ {Γ} (hs : Facts Judged B Γ), Group3Closed D hs
  g4 : ∀ {Γ} (hs : Facts Judged B Γ), Group4Closed D hs
  g5 : ∀ {Γ} (hs : Facts Judged B Γ), Group5Closed D hs
  g6 : ∀ {Γ} (hs : Facts Judged B Γ), Group6Closed D hs
  g7 : ∀ {Γ} (hs : Facts Judged B Γ), Group7Closed D hs
  g8 : ∀ {Γ} (hs : Facts Judged B Γ), Group8Closed D hs

theorem allGroupsClosed_of_closed (X : Places V) (M : Places B.Names)
    (hclosed : (pageOf text).Closed B D)
    (hapart : ∀ {Γ} {hs : Facts Judged B Γ} {s : Ty H V} {l r : T B Γ s}, l ≠ r → D ⟨Γ, hs, apartJ l r⟩) :
    AllGroupsClosed D := by
  obtain ⟨hhyp, hkept⟩ := (closed_text_iff (F := formers) (X := X) (M := M) (readings_found text_coded.1)).mp hclosed
  rw [text_coded.2, codes_eq_groups] at hkept
  exact
    { hyp := hhyp
      apart := hapart
      g1 := fun hs => group1Closed_of_kept (fun c hc => hkept c (List.mem_append_left _ hc)) hs
      g2 := fun hs => group2Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_left _ hc))) hs
      g3 := fun hs => group3Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))) hs
      g4 := fun hs => group4Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))))) hs
      g5 := fun hs => group5Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))))) hs
      g6 := fun hs => group6Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))))))) hs
      g7 := fun hs => group7Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))))))) hs
      g8 := fun hs => group8Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hc)))))))) hs }

/-! ### Typed constructor unpacking helpers via `exists_args_of_tree_op` -/

section Unpackers
variable (X : Places V) (M : Places B.Names)

private theorem args_eq1 {a : List (Ty H V) × Ty H V} {Γ : List (Ty H V)}
    {P : Args (ParametricSource.ParameterTerms Terms B) [a] Γ → Prop}
    (h : ∀ x, P (.cons x .nil)) :
    ∀ xs : Args (ParametricSource.ParameterTerms Terms B) [a] Γ, P xs
  | .cons x .nil => h x

private theorem args_eq2 {a b : List (Ty H V) × Ty H V} {Γ : List (Ty H V)}
    {P : Args (ParametricSource.ParameterTerms Terms B) [a, b] Γ → Prop}
    (h : ∀ x y, P (.cons x (.cons y .nil))) :
    ∀ xs : Args (ParametricSource.ParameterTerms Terms B) [a, b] Γ, P xs
  | .cons x (.cons y .nil) => h x y

private theorem args_eq3 {a b c : List (Ty H V) × Ty H V} {Γ : List (Ty H V)}
    {P : Args (ParametricSource.ParameterTerms Terms B) [a, b, c] Γ → Prop}
    (h : ∀ x y z, P (.cons x (.cons y (.cons z .nil)))) :
    ∀ xs : Args (ParametricSource.ParameterTerms Terms B) [a, b, c] Γ, P xs
  | .cons x (.cons y (.cons z .nil)) => h x y z

theorem unpack_sym {a : T B Γ atomTy} {n0 : Tree}
    (heq : (coding numbers X M).tree a = symT n0) :
    ∃ n : T B Γ nameTy, a = symTerm n ∧ (coding numbers X M).tree n = n0 := by
  obtain ⟨xs, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (0 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert xs
  refine args_eq1 (a := ([], nameTy)) ?_
  intro n hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨n, rfl, h1⟩

theorem unpack_var {a : T B Γ atomTy} {v0 : Tree}
    (heq : (coding numbers X M).tree a = varT v0) :
    ∃ v : T B Γ varTy, a = varTerm v ∧ (coding numbers X M).tree v = v0 := by
  obtain ⟨xs, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (1 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert xs
  refine args_eq1 (a := ([], varTy)) ?_
  intro v hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨v, rfl, h1⟩

theorem unpack_val {a : T B Γ atomTy} {k0 : Tree}
    (heq : (coding numbers X M).tree a = valT k0) :
    ∃ k : T B Γ valueTy, a = valTerm k ∧ (coding numbers X M).tree k = k0 := by
  obtain ⟨xs, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (2 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert xs
  refine args_eq1 (a := ([], valueTy)) ?_
  intro k hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨k, rfl, h1⟩

theorem unpack_expr {a : T B Γ atomTy} {xs0 : Tree}
    (heq : (coding numbers X M).tree a = exprT xs0) :
    ∃ xs : T B Γ atomsTy, a = exprTerm xs ∧ (coding numbers X M).tree xs = xs0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (3 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([], atomsTy)) ?_
  intro xs hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨xs, rfl, h1⟩

theorem unpack_consCell {a : T B Γ atomTy} {h0 t0 : Tree}
    (heq : (coding numbers X M).tree a = consCellT h0 t0) :
    ∃ h t : T B Γ atomTy, a = consCellTerm h t ∧
      (coding numbers X M).tree h = h0 ∧ (coding numbers X M).tree t = t0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (4 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq2 (a := ([], atomTy)) (b := ([], atomTy)) ?_
  intro h t hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1, _, h2⟩
  exact ⟨h, t, rfl, h1, h2⟩

theorem unpack_aLit {a : T B Γ atomTy} {u0 : Tree}
    (heq : (coding numbers X M).tree a = aLitT u0) :
    ∃ u : T B Γ atomTy, a = aLitTerm u ∧ (coding numbers X M).tree u = u0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (5 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([], atomTy)) ?_
  intro u hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨u, rfl, h1⟩

theorem unpack_aNil {xs : T B Γ atomsTy} (heq : (coding numbers X M).tree xs = aNilT) :
    xs = aNilTerm := (coding numbers X M).tree_injective heq

theorem unpack_aCons {xs : T B Γ atomsTy} {x0 xs0 : Tree}
    (heq : (coding numbers X M).tree xs = aConsT x0 xs0) :
    ∃ (x : T B Γ atomTy) (xs' : T B Γ atomsTy), xs = aConsTerm x xs' ∧
      (coding numbers X M).tree x = x0 ∧ (coding numbers X M).tree xs' = xs0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (7 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq2 (a := ([], atomTy)) (b := ([], atomsTy)) ?_
  intro x xs' hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1, _, h2⟩
  exact ⟨x, xs', rfl, h1, h2⟩

theorem unpack_body {bd : T B Γ bodyTy} {a0 : Tree}
    (heq : (coding numbers X M).tree bd = bodyT a0) :
    ∃ a : T B Γ atomTy, bd = bodyTerm a ∧ (coding numbers X M).tree a = a0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (8 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([], atomTy)) ?_
  intro a hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨a, rfl, h1⟩

theorem unpack_bodyFresh {bd : T B Γ bodyTy} {b0 : Tree}
    (heq : (coding numbers X M).tree bd = bodyFreshT b0) :
    ∃ b : T B (varTy :: Γ) bodyTy, bd = bodyFreshTerm b ∧ (coding numbers X M).tree b = b0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (9 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([varTy], bodyTy)) ?_
  intro b hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨b, rfl, h1⟩

theorem unpack_rule {cl : T B Γ clauseTy} {p0 r0 : Tree}
    (heq : (coding numbers X M).tree cl = ruleT p0 r0) :
    ∃ (p : T B Γ atomTy) (r : T B Γ bodyTy), cl = ruleTerm p r ∧
      (coding numbers X M).tree p = p0 ∧ (coding numbers X M).tree r = r0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (10 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq2 (a := ([], atomTy)) (b := ([], bodyTy)) ?_
  intro p r hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1, _, h2⟩
  exact ⟨p, r, rfl, h1, h2⟩

theorem unpack_bind {cl : T B Γ clauseTy} {c0 : Tree}
    (heq : (coding numbers X M).tree cl = bindT c0) :
    ∃ c : T B (atomTy :: Γ) clauseTy, cl = bindTerm c ∧ (coding numbers X M).tree c = c0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (11 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([atomTy], clauseTy)) ?_
  intro c hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨c, rfl, h1⟩

theorem unpack_cDone {cj : T B Γ conjClauseTy} {a0 : Tree}
    (heq : (coding numbers X M).tree cj = cDoneT a0) :
    ∃ a : T B Γ atomTy, cj = cDoneTerm a ∧ (coding numbers X M).tree a = a0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (12 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([], atomTy)) ?_
  intro a hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨a, rfl, h1⟩

theorem unpack_cGoal {cj : T B Γ conjClauseTy} {p0 r0 : Tree}
    (heq : (coding numbers X M).tree cj = cGoalT p0 r0) :
    ∃ (p : T B Γ atomTy) (r : T B Γ conjClauseTy), cj = cGoalTerm p r ∧
      (coding numbers X M).tree p = p0 ∧ (coding numbers X M).tree r = r0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (13 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq2 (a := ([], atomTy)) (b := ([], conjClauseTy)) ?_
  intro p r hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1, _, h2⟩
  exact ⟨p, r, rfl, h1, h2⟩

theorem unpack_cBind {cj : T B Γ conjClauseTy} {c0 : Tree}
    (heq : (coding numbers X M).tree cj = cBindT c0) :
    ∃ c : T B (atomTy :: Γ) conjClauseTy, cj = cBindTerm c ∧ (coding numbers X M).tree c = c0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (14 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([atomTy], conjClauseTy)) ?_
  intro c hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨c, rfl, h1⟩

theorem unpack_item {e : T B Γ entryTy} {a0 : Tree}
    (heq : (coding numbers X M).tree e = itemT a0) :
    ∃ a : T B Γ atomTy, e = itemTerm a ∧ (coding numbers X M).tree a = a0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (15 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([], atomTy)) ?_
  intro a hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨a, rfl, h1⟩

theorem unpack_itemBind {e : T B Γ entryTy} {e0 : Tree}
    (heq : (coding numbers X M).tree e = itemBindT e0) :
    ∃ e' : T B (varTy :: Γ) entryTy, e = itemBindTerm e' ∧ (coding numbers X M).tree e' = e0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (16 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([varTy], entryTy)) ?_
  intro e' hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨e', rfl, h1⟩

theorem unpack_bNil {b : T B Γ bindingsTy} (heq : (coding numbers X M).tree b = bNilT) :
    b = bNilTerm := (coding numbers X M).tree_injective heq

theorem unpack_bCons {b : T B Γ bindingsTy} {v0 a0 r0 : Tree}
    (heq : (coding numbers X M).tree b = bConsT v0 a0 r0) :
    ∃ (v : T B Γ varTy) (a : T B Γ atomTy) (r : T B Γ bindingsTy), b = bConsTerm v a r ∧
      (coding numbers X M).tree v = v0 ∧ (coding numbers X M).tree a = a0 ∧
      (coding numbers X M).tree r = r0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (27 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq3 (a := ([], varTy)) (b := ([], atomTy)) (c := ([], bindingsTy)) ?_
  intro v a r hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1, _, h2, _, h3⟩
  exact ⟨v, a, r, rfl, h1, h2, h3⟩

theorem unpack_mbSome {mb : T B Γ maybeBindingsTy} {b0 : Tree}
    (heq : (coding numbers X M).tree mb = mbSomeT b0) :
    ∃ b : T B Γ bindingsTy, mb = mbSomeTerm b ∧ (coding numbers X M).tree b = b0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (31 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([], bindingsTy)) ?_
  intro b hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨b, rfl, h1⟩

theorem unpack_mrNone {mr : T B Γ matchResTy} (heq : (coding numbers X M).tree mr = mrNoneT) :
    mr = mrNoneTerm := (coding numbers X M).tree_injective heq

theorem unpack_mrFresh {mr : T B Γ matchResTy} {f0 : Tree}
    (heq : (coding numbers X M).tree mr = mrFreshT f0) :
    ∃ f : T B (varTy :: Γ) matchResTy, mr = mrFreshTerm f ∧ (coding numbers X M).tree f = f0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (42 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq1 (a := ([varTy], matchResTy)) ?_
  intro f hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1⟩
  exact ⟨f, rfl, h1⟩

theorem unpack_mrOk {mr : T B Γ matchResTy} {b0 bd0 : Tree}
    (heq : (coding numbers X M).tree mr = mrOkT b0 bd0) :
    ∃ (b : T B Γ bindingsTy) (bd : T B Γ bodyTy), mr = mrOkTerm b bd ∧
      (coding numbers X M).tree b = b0 ∧ (coding numbers X M).tree bd = bd0 := by
  obtain ⟨as, rfl, hfs⟩ :=
    exists_args_of_tree_op X M (.inl ⟨.declared ⟨.inl (43 : Fin 44), noSorts⟩, rfl⟩) heq
  clear heq; revert hfs; revert as
  refine args_eq2 (a := ([], bindingsTy)) (b := ([], bodyTy)) ?_
  intro b bd hfs
  simp only [Mettapedia.OSLF.Binding.CommonABT.Coding.trees, Mettapedia.OSLF.Binding.CommonABT.lowerArgs,
    SignatureIndexedABT.mapFieldHeads, Fields.cons.injEq, and_true] at hfs
  rcases hfs with ⟨_, h1, _, h2⟩
  exact ⟨b, bd, rfl, h1, h2⟩

end Unpackers

/-! ### Well-formedness of `MatchRes` and preservation under `liftAt`, `wrapVal`, `stripLit`, `substVar`, `elim` -/

inductive WFMatchRes : (Nat → Bool) → Tree → Prop where
  | none {bv} : WFMatchRes bv mrNoneT
  | fresh {bv f} : WFMatchRes (liftBV 1 bv) f → WFMatchRes bv (mrFreshT f)
  | ok {bv bl bd} : WFBindings bv bl → WFBody bv bd → WFMatchRes bv (mrOkT (encodeBindingsT bl) bd)

theorem liftBV_at_shift {bv : Nat → Bool} (c : Nat) :
    liftBV 1 (fun k => if k < c then bv k else bv (k + 1)) =
      fun k => if k < c + 1 then (liftBV 1 bv) k else (liftBV 1 bv) (k + 1) := by
  funext k
  cases k with
  | zero => simp [liftBV]
  | succ j =>
      simp only [liftBV, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      split <;> split <;> first | rfl | omega

/-- Helper predicate for lifting a `binderVar` predicate at an arbitrary cutoff `c`. -/
def liftBVAt (c : Nat) (bv : Nat → Bool) (k : Nat) : Bool :=
  if k < c then bv k else if k = c then false else bv (k - 1)

theorem liftBVAt_zero (bv : Nat → Bool) : liftBVAt 0 bv = liftBV 1 bv := by
  funext k; cases k <;> simp [liftBVAt, liftBV]

theorem liftBVAt_succ_liftBV (c : Nat) (bv : Nat → Bool) :
    liftBV 1 (liftBVAt c bv) = liftBVAt (c + 1) (liftBV 1 bv) := by
  funext k
  cases k with
  | zero => simp [liftBV, liftBVAt]
  | succ j =>
      simp only [liftBV, liftBVAt, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      by_cases h1 : j < c
      · have h1' : j + 1 < c + 1 := by omega
        simp [h1, h1']
      · by_cases h2 : j = c
        · subst h2; simp
        · have h1' : ¬(j + 1 < c + 1) := by omega
          have h2' : j + 1 ≠ c + 1 := by omega
          simp only [h1, h2, h1', h2', ite_false]
          have hge : 1 ≤ j := by omega
          simp [hge]

mutual
theorem wfAtom_of_liftAt (c : Nat) {bv : Nat → Bool} (a : Tree)
    (h : WFAtom (liftBVAt c bv) (a.lift c 1)) : WFAtom bv a := by
  cases hv : viewRawAtom a with
  | sym n => rw [viewRawAtom_eq_sym hv]; exact .sym n
  | var v => rw [viewRawAtom_eq_var hv]; exact .var v
  | val k => rw [viewRawAtom_eq_val hv]; exact .val k
  | expr xs =>
      have : sizeOf xs < sizeOf a := sizeOf_lt_of_viewRawAtom_expr hv
      rw [viewRawAtom_eq_expr hv] at h ⊢
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero] at h
      cases h with | expr hxs => exact .expr (wfAtoms_of_liftAt c xs hxs)
  | consCell hd tl =>
      have : sizeOf hd < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).1
      have : sizeOf tl < sizeOf a := (sizeOf_lt_of_viewRawAtom_consCell hv).2
      rw [viewRawAtom_eq_consCell hv] at h ⊢
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero] at h
      cases h with | consCell hh ht => exact .consCell (wfAtom_of_liftAt c hd hh) (wfAtom_of_liftAt c tl ht)
  | aLit u =>
      have : sizeOf u < sizeOf a := sizeOf_lt_of_viewRawAtom_aLit hv
      rw [viewRawAtom_eq_aLit hv] at h ⊢
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero] at h
      cases h with | aLit hu => exact .aLit (wfAtom_of_liftAt c u hu)
  | other =>
      cases a with
      | idx i =>
          simp only [SignatureIndexedABT.Term.lift] at h
          by_cases hi : i < c
          · simp only [hi, ite_true] at h
            cases h with | binder hk => exact .binder (by simpa [liftBVAt, hi] using hk)
          · simp only [hi, ite_false] at h
            cases h with | binder hk =>
              have h1 : ¬(i + 1 < c) := by omega
              have h2 : i + 1 ≠ c := by omega
              exact .binder (by simpa [liftBVAt, h1, h2] using hk)
      | node hd fs =>
          have hv' : viewRawAtom ((SignatureIndexedABT.Term.node hd fs).lift c 1) = .other := by
            rw [viewRawAtom_lift, hv]
          generalize hlt : (SignatureIndexedABT.Term.node hd fs).lift c 1 = t' at h hv'
          cases h with
          | sym _ | var _ | val _ | expr _ | consCell _ _ | aLit _ => simp [viewRawAtom] at hv'
          | binder _ => simp [SignatureIndexedABT.Term.lift] at hlt
termination_by sizeOf a

theorem wfAtoms_of_liftAt (c : Nat) {bv : Nat → Bool} (xs : Tree)
    (h : WFAtoms (liftBVAt c bv) (xs.lift c 1)) : WFAtoms bv xs := by
  cases hv : viewAtoms xs with
  | nil => rw [viewAtoms_eq_nil hv]; exact .nil
  | cons x xs' =>
      have : sizeOf x < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).1
      have : sizeOf xs' < sizeOf xs := (sizeOf_lt_of_viewAtoms_cons hv).2
      rw [viewAtoms_eq_cons hv] at h ⊢
      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift, Nat.add_zero] at h
      cases h with | cons hx hxs => exact .cons (wfAtom_of_liftAt c x hx) (wfAtoms_of_liftAt c xs' hxs)
  | other =>
      have hv' : viewAtoms (xs.lift c 1) = .other := by rw [viewAtoms_lift, hv]
      generalize hlt : xs.lift c 1 = xs' at h hv'
      cases h <;> simp [viewAtoms] at hv'
termination_by sizeOf xs
end

theorem wfBody_of_liftAt (c : Nat) {bv : Nat → Bool} (bd : Tree)
    (h : WFBody (liftBVAt c bv) (bd.lift c 1)) : WFBody bv bd := by
  generalize hm : bd.lift c 1 = m at h
  cases h with
  | body ha =>
      cases bd with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at hm; split at hm <;> cases hm
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases hm
              | nil =>
                  cases fs with
                  | nil => cases hm
                  | cons n t r =>
                      cases r with
                      | cons _ _ _ => cases hm
                      | nil =>
                          simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                            SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq,
                            Fields.cons.injEq, and_true] at hm
                          obtain ⟨rfl, rfl, rfl⟩ := hm
                          exact .body (wfAtom_of_liftAt c t ha)
          | _ => cases hm
  | bodyFresh hb =>
      cases bd with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at hm; split at hm <;> cases hm
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases hm
              | nil =>
                  cases fs with
                  | nil => cases hm
                  | cons n t r =>
                      cases r with
                      | cons _ _ _ => cases hm
                      | nil =>
                          simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                            SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq,
                            Fields.cons.injEq, and_true] at hm
                          obtain ⟨rfl, rfl, rfl⟩ := hm
                          rw [liftBVAt_succ_liftBV] at hb
                          exact .bodyFresh (wfBody_of_liftAt (c + 1) t hb)
          | _ => cases hm
termination_by sizeOf bd

theorem wfMatchRes_of_liftAt (c : Nat) {bv : Nat → Bool} (mr : Tree)
    (h : WFMatchRes (liftBVAt c bv) (mr.lift c 1)) : WFMatchRes bv mr := by
  generalize hm : mr.lift c 1 = m at h
  cases h with
  | none =>
      cases mr with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at hm; split at hm <;> cases hm
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases hm
              | nil =>
                  cases fs with
                  | cons _ _ _ => cases hm
                  | nil =>
                      simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                        SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq, and_true] at hm
                      subst hm; exact .none
          | _ => cases hm
  | fresh hf =>
      cases mr with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at hm; split at hm <;> cases hm
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases hm
              | nil =>
                  cases fs with
                  | nil => cases hm
                  | cons n t r =>
                      cases r with
                      | cons _ _ _ => cases hm
                      | nil =>
                          simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                            SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq,
                            Fields.cons.injEq, and_true] at hm
                          obtain ⟨rfl, rfl, rfl⟩ := hm
                          rw [liftBVAt_succ_liftBV] at hf
                          exact .fresh (wfMatchRes_of_liftAt (c + 1) t hf)
          | _ => cases hm
  | ok hwfB hwfBd =>
      cases mr with
      | idx _ => simp only [SignatureIndexedABT.Term.lift] at hm; split at hm <;> cases hm
      | node hd fs =>
          cases hd with
          | operation i ss =>
              cases ss with
              | cons _ _ => cases hm
              | nil =>
                  cases fs with
                  | nil => cases hm
                  | cons n1 t1 r1 =>
                      cases r1 with
                      | nil => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at hm
                      | cons n2 t2 r2 =>
                          cases r2 with
                          | cons _ _ _ => simp [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift] at hm
                          | nil =>
                              simp only [SignatureIndexedABT.Term.lift, SignatureIndexedABT.Term.Fields.lift,
                                SignatureIndexedABT.Term.node.injEq, HeadCode.operation.injEq,
                                Fields.cons.injEq, and_true] at hm
                              rcases hm with ⟨hi, hn1, hb1, hn2, hbd1⟩
                              subst hi hn1 hn2
                              simp only [Nat.add_zero] at hb1 hbd1
                              obtain ⟨bl0, ht1, hbl⟩ := decode_encodeBindingsT_liftAt c 1 hb1.symm
                              rw [ht1]
                              refine .ok (fun p hp => wfAtom_of_liftAt c p.2 (hwfB (p.1.lift c 1, p.2.lift c 1)
                                (by rw [hbl]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))) ?_
                              exact wfBody_of_liftAt c t2 (hbd1 ▸ hwfBd)
          | _ => cases hm
termination_by sizeOf mr

theorem wfMatchRes_closeMatchResSpec {bv : Nat → Bool} {f : Tree} (hf : WFMatchRes (liftBV 1 bv) f) :
    WFMatchRes bv (closeMatchResSpec f) := by
  unfold closeMatchResSpec
  cases hd : f.dropAt? 0 with
  | none => exact .fresh hf
  | some r =>
      have hlift : f = r.lift 0 1 := (dropAt?_eq_some_iff_lift f r).mp hd
      exact wfMatchRes_of_liftAt 0 r (by rw [liftBVAt_zero, ← hlift]; exact hf)

theorem wrapValT_wfAtom {bv : Nat → Bool} {a : Tree} (ha : WFAtom bv a) : WFAtom bv (wrapValT a) := by
  cases ha with
  | sym n => exact .aLit (.sym n)
  | var v => exact .var v
  | val k => exact .val k
  | expr hxs =>
      cases hxs with
      | nil => exact .expr .nil
      | cons hx hxs' => exact .aLit (.expr (.cons hx hxs'))
  | consCell hh ht => exact .aLit (.consCell hh ht)
  | aLit hu => exact .aLit hu
  | binder hk => exact .binder hk

theorem stripLitTopT_wfAtom {bv : Nat → Bool} {a : Tree} (ha : WFAtom bv a) : WFAtom bv (stripLitTopT a) := by
  cases ha with
  | aLit hu => exact hu
  | sym n => exact .sym n
  | var v => exact .var v
  | val k => exact .val k
  | expr hxs => exact .expr hxs
  | consCell hh ht => exact .consCell hh ht
  | binder hk => exact .binder hk

theorem stripLitT_wfAtom {bv : Nat → Bool} : ∀ {t : Tree}, WFAtom bv t → WFAtom bv (stripLitT t)
  | _, .sym n => by rw [stripLitT_sym]; exact .sym n
  | _, .var v => by rw [stripLitT_var]; exact .var v
  | _, .val k => by rw [stripLitT_val]; exact .val k
  | _, .binder hk => by rw [stripLitT_idx]; exact .binder hk
  | _, .aLit ha' => by rw [stripLitT_aLit]; exact stripLitT_wfAtom ha'
  | _, .consCell hh ht => by rw [stripLitT_consCell]; exact .consCell (stripLitT_wfAtom hh) (stripLitT_wfAtom ht)
  | _, .expr hxs => by rw [stripLitT_expr]; exact .expr (stripLitAtomsT_wfAtoms hxs)
where
  stripLitAtomsT_wfAtoms {bv : Nat → Bool} : ∀ {xs : Tree}, WFAtoms bv xs → WFAtoms bv (stripLitAtomsT xs)
    | _, .nil => by rw [stripLitAtomsT_nil]; exact .nil
    | _, .cons hx hxs => by rw [stripLitAtomsT_cons]; exact .cons (stripLitT_wfAtom hx) (stripLitAtomsT_wfAtoms hxs)

theorem substVarAtomT_wfAtom {bv : Nat → Bool} {z r : Tree} (hr : WFAtom bv r) :
    ∀ {a : Tree}, WFAtom bv a → WFAtom bv (substVarAtomT z r a)
  | _, .sym n => by rw [substVarAtomT_sym]; exact .sym n
  | _, .var w => by rw [substVarAtomT_var]; split <;> [exact hr; exact .var w]
  | _, .val k => by rw [substVarAtomT_val]; exact .val k
  | _, .expr hxs => by rw [substVarAtomT_expr]; exact .expr (substVarAtomsT_wfAtoms hr hxs)
  | _, .consCell hh ht => by
      rw [substVarAtomT_consCell]; exact .consCell (substVarAtomT_wfAtom hr hh) (substVarAtomT_wfAtom hr ht)
  | _, .aLit hu => by
      rw [substVarAtomT_aLit]; exact .aLit (substVarAtomT_wfAtom (stripLitTopT_wfAtom hr) hu)
  | _, .binder hk => by rw [substVarAtomT_idx]; exact .binder hk
where
  substVarAtomsT_wfAtoms {bv : Nat → Bool} {z r : Tree} (hr : WFAtom bv r) :
      ∀ {xs : Tree}, WFAtoms bv xs → WFAtoms bv (substVarAtomsT z r xs)
    | _, .nil => by rw [substVarAtomsT_nil]; exact .nil
    | _, .cons hx hxs => by
        rw [substVarAtomsT_cons]; exact .cons (substVarAtomT_wfAtom hr hx) (substVarAtomsT_wfAtoms hr hxs)

theorem substVarBodyT_wfBody {bv : Nat → Bool} {z r bd : Tree} (hr : WFAtom bv r) (hbd : WFBody bv bd) :
    WFBody bv (substVarBodyT z r bd) := by
  induction hbd generalizing z r with
  | body ha => rw [substVarBodyT_body]; exact .body (substVarAtomT_wfAtom hr ha)
  | bodyFresh _ ih => rw [substVarBodyT_fresh]; exact .bodyFresh (ih (wfAtom_lift 1 hr))

theorem wfBindings_elimVarBindingsList {bv : Nat → Bool} {z r : Tree} (hr : WFAtom bv r)
    {bl : List (Tree × Tree)} (hwf : WFBindings bv bl) : WFBindings bv (elimVarBindingsList z r bl) := by
  induction bl with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
      rcases p with ⟨w, a⟩
      simp only [elimVarBindingsList]
      have ha : WFAtom bv a := hwf (w, a) List.mem_cons_self
      have hrest : WFBindings bv rest := fun q hq => hwf q (List.mem_cons_of_mem _ hq)
      by_cases hwz : w = z
      · simp only [hwz, ite_true]; exact ih hrest
      · simp only [hwz, ite_false]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact substVarAtomT_wfAtom hr ha
        · exact ih hrest q hq'

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
theorem wfAtom_substituteMany {bv1 bv2 : Nat → Bool} {σ : Nat → Tree}
    (hσ : ∀ k, bv1 k = true → WFAtom bv2 (σ k)) :
    ∀ {a : Tree}, WFAtom bv1 a → WFAtom bv2 (a.substituteMany σ)
  | _, .sym _ => by simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]; exact .sym _
  | _, .var _ => by simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]; exact .var _
  | _, .val _ => by simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]; exact .val _
  | _, .expr hxs => by
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .expr (wfAtoms_substituteMany hσ hxs)
  | _, .consCell hh ht => by
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .consCell (wfAtom_substituteMany hσ hh) (wfAtom_substituteMany hσ ht)
  | _, .aLit hu => by
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .aLit (wfAtom_substituteMany hσ hu)
  | _, .binder hk => by rw [SignatureIndexedABT.Term.substituteMany_idx]; exact hσ _ hk
where
  wfAtoms_substituteMany {bv1 bv2 : Nat → Bool} {σ : Nat → Tree}
      (hσ : ∀ k, bv1 k = true → WFAtom bv2 (σ k)) :
      ∀ {xs : Tree}, WFAtoms bv1 xs → WFAtoms bv2 (xs.substituteMany σ)
    | _, .nil => by simp only [substitute_node, substitute_fields_nil]; exact .nil
    | _, .cons hx hxs => by
        simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
        exact .cons (wfAtom_substituteMany hσ hx) (wfAtoms_substituteMany hσ hxs)

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
theorem wfBody_substituteMany {bv1 bv2 : Nat → Bool} {σ : Nat → Tree}
    (hσ : ∀ k, bv1 k = true → WFAtom bv2 (σ k)) {bd : Tree} (hbd : WFBody bv1 bd) :
    WFBody bv2 (bd.substituteMany σ) := by
  induction hbd generalizing bv2 σ with
  | body ha =>
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .body (wfAtom_substituteMany hσ ha)
  | bodyFresh _ ih =>
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil]
      refine .bodyFresh (ih fun k hk => ?_)
      cases k with
      | zero => simp [liftBV] at hk
      | succ j =>
          rw [SignatureIndexedABT.Scheme.underBinders_above _ (by omega)]
          simp only [Nat.add_sub_cancel]
          exact wfAtom_lift 1 (hσ j (by simpa [liftBV] using hk))

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns in
theorem wfClause_substituteMany {bv1 bv2 : Nat → Bool} {σ : Nat → Tree}
    (hσ : ∀ k, bv1 k = true → WFAtom bv2 (σ k)) {cl : Tree} (hcl : WFClause bv1 cl) :
    WFClause bv2 (cl.substituteMany σ) := by
  induction hcl generalizing bv2 σ with
  | rule hp hr =>
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil, underBinders_zero]
      exact .rule (wfAtom_substituteMany hσ hp) (wfBody_substituteMany hσ hr)
  | bind _ ih =>
      simp only [substitute_node, substitute_fields_cons, substitute_fields_nil]
      refine .bind (ih fun k hk => ?_)
      cases k with
      | zero =>
          rw [SignatureIndexedABT.Scheme.underBinders_below _ (by omega)]
          exact .binder rfl
      | succ j =>
          rw [SignatureIndexedABT.Scheme.underBinders_above _ (by omega)]
          simp only [Nat.add_sub_cancel]
          exact wfAtom_mono (fun m hm => by cases m with | zero => simp [liftBV] at hm | succ n => simpa [liftBV, shiftBV] using hm)
            (wfAtom_lift 1 (hσ j (by simpa [shiftBV] using hk)))

theorem wfClause_open0 {bv : Nat → Bool} {c : Tree} (hc : WFClause (shiftBV bv) c) :
    WFClause (liftBV 1 bv) (c.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)])) := by
  refine wfClause_substituteMany (fun k hk => ?_) hc
  cases k with
  | zero => exact .var (.idx 0)
  | succ j => exact .binder (by simpa [SignatureIndexedABT.Scheme.supplied, liftBV, shiftBV] using hk)

theorem wfClause_lift {bv : Nat → Bool} (d : Nat) {cl : Tree} (hcl : WFClause bv cl) :
    WFClause (liftBV d bv) (cl.lift 0 d) := by
  rw [← substituteMany_supplied_nil d cl]
  refine wfClause_substituteMany (fun k hk => ?_) hcl
  exact .binder (by simp [liftBV, hk])

theorem liftBV_one_le_shiftBV {bv : Nat → Bool} :
    ∀ k, liftBV 1 bv k = true → shiftBV bv k = true
  | 0, h => by simp [liftBV] at h
  | k + 1, h => by simpa [liftBV, shiftBV] using h

theorem wfBindings_lift_shift {bv : Nat → Bool} {bl : List (Tree × Tree)}
    (hwf : WFBindings bv bl) : WFBindings (shiftBV bv) (liftBindings 1 bl) :=
  fun p hp => wfAtom_mono liftBV_one_le_shiftBV (wfBindings_lift 1 hwf p hp)

def unifyThenVal (bv : Nat → Bool) (bl : List (Tree × Tree)) (hb : Acyclic bl) (a1 c1 a2 c2 : Tree) :
    Option (List (Tree × Tree)) :=
  match hu : unifyVal bv bl hb a1 c1 with
  | none => none
  | some bl1 => unifyVal bv bl1 (unifyVal_acyclic hb hu) a2 c2

theorem unifyThenVal_none {bv : Nat → Bool} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {a1 c1 a2 c2 : Tree} (hu : unifyVal bv bl hb a1 c1 = none) :
    unifyThenVal bv bl hb a1 c1 a2 c2 = none := by
  unfold unifyThenVal
  split
  · rfl
  · rename_i heq; rw [hu] at heq; cases heq

theorem unifyThenVal_some {bv : Nat → Bool} {bl bl1 : List (Tree × Tree)} (hb : Acyclic bl)
    {a1 c1 a2 c2 : Tree} (hu : unifyVal bv bl hb a1 c1 = some bl1) :
    unifyThenVal bv bl hb a1 c1 a2 c2 = unifyVal bv bl1 (unifyVal_acyclic hb hu) a2 c2 := by
  unfold unifyThenVal
  split
  · rename_i heq; rw [hu] at heq; cases heq
  · rename_i bl2 heq
    have hbl : bl2 = bl1 := Option.some.inj (heq.symm.trans hu)
    subst hbl
    rfl

theorem atomTagOf_eq_var {bv : Nat → Bool} {t : Tree} (h : atomTagOf bv t = some .var) :
    ∃ v0, t = varT v0 := by
  unfold atomTagOf at h
  cases hv : viewAtom bv t with
  | var _ => exact ⟨_, viewAtom_eq_var hv⟩
  | _ => rw [hv] at h; cases h

theorem atomTagOf_eq_sym {bv : Nat → Bool} {t : Tree} (h : atomTagOf bv t = some .sym) :
    ∃ n0, t = symT n0 := by
  unfold atomTagOf at h
  cases hv : viewAtom bv t with
  | sym _ => exact ⟨_, viewAtom_eq_sym hv⟩
  | _ => rw [hv] at h; cases h

theorem atomTagOf_eq_val {bv : Nat → Bool} {t : Tree} (h : atomTagOf bv t = some .val) :
    ∃ k0, t = valT k0 := by
  unfold atomTagOf at h
  cases hv : viewAtom bv t with
  | val _ => exact ⟨_, viewAtom_eq_val hv⟩
  | _ => rw [hv] at h; cases h

theorem atomTagOf_eq_expr {bv : Nat → Bool} {t : Tree} (h : atomTagOf bv t = some .expr) :
    ∃ xs0, t = exprT xs0 := by
  unfold atomTagOf at h
  cases hv : viewAtom bv t with
  | expr _ => exact ⟨_, viewAtom_eq_expr hv⟩
  | _ => rw [hv] at h; cases h

theorem atomTagOf_eq_cons {bv : Nat → Bool} {t : Tree} (h : atomTagOf bv t = some .cons) :
    ∃ h0 t0, t = consCellT h0 t0 := by
  unfold atomTagOf at h
  cases hv : viewAtom bv t with
  | consCell _ _ => exact ⟨_, _, viewAtom_eq_consCell hv⟩
  | _ => rw [hv] at h; cases h

theorem atomTagOf_eq_binder {bv : Nat → Bool} {t : Tree} (h : atomTagOf bv t = some .binder) :
    ∃ k, t = .idx k ∧ bv k = true := by
  unfold atomTagOf at h
  cases hv : viewAtom bv t with
  | binder _ => exact ⟨_, viewAtom_eq_binder hv⟩
  | _ => rw [hv] at h; cases h

/-! ### Totality & Completeness proofs for all core judgments of `HOClause.module` -/

section ClosedCompleteness
variable (X : Places V) (M : Places B.Names) (G : AllGroupsClosed D)
include G

theorem closed_nonExpr {hs : Facts Judged B Γ} {a : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hne : ∀ xs, (coding numbers X M).tree a ≠ exprT xs) :
    D ⟨Γ, hs, nonExprJ a⟩ := by
  generalize ht : (coding numbers X M).tree a = t at ha hne
  cases ha with
  | sym n0 => obtain ⟨n, rfl, _⟩ := unpack_sym X M ht; exact (G.g1 hs).nonExprSym n
  | var v0 => obtain ⟨v, rfl, _⟩ := unpack_var X M ht; exact (G.g1 hs).nonExprVar v
  | val k0 => obtain ⟨k, rfl, _⟩ := unpack_val X M ht; exact (G.g1 hs).nonExprVal k
  | expr _ => exact (hne _ rfl).elim
  | consCell _ _ => obtain ⟨h, t', rfl, _, _⟩ := unpack_consCell X M ht; exact (G.g1 hs).nonExprCons h t'
  | aLit _ => obtain ⟨u, rfl, _⟩ := unpack_aLit X M ht; exact (G.g1 hs).nonExprLit u
  | binder hk =>
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M ht
      exact (G.g1 hs).nonExprBinder (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))

theorem closed_atomTag {hs : Facts Judged B Γ} {a : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃ t : AtomTagVal, atomTagOf (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a) = some t ∧
      D ⟨Γ, hs, atomTagJ a (atomTagTerm t)⟩ := by
  generalize ht : (coding numbers X M).tree a = tr at ha
  cases ha with
  | sym n0 =>
      obtain ⟨n, rfl, _⟩ := unpack_sym X M ht
      exact ⟨.sym, rfl, (G.g1 hs).tagSym n⟩
  | var v0 =>
      obtain ⟨v, rfl, _⟩ := unpack_var X M ht
      exact ⟨.var, rfl, (G.g1 hs).tagVar v⟩
  | val k0 =>
      obtain ⟨k, rfl, _⟩ := unpack_val X M ht
      exact ⟨.val, rfl, (G.g1 hs).tagVal k⟩
  | expr _ =>
      obtain ⟨xs, rfl, _⟩ := unpack_expr X M ht
      exact ⟨.expr, rfl, (G.g1 hs).tagExpr xs⟩
  | consCell _ _ =>
      obtain ⟨h, t', rfl, _, _⟩ := unpack_consCell X M ht
      exact ⟨.cons, rfl, (G.g1 hs).tagCons h t'⟩
  | aLit _ =>
      obtain ⟨u, rfl, _⟩ := unpack_aLit X M ht
      exact ⟨.lit, rfl, (G.g1 hs).tagLit u⟩
  | binder hk =>
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M ht
      exact ⟨.binder, by simp only [atomTagOf, viewAtom, hk, ite_true],
        (G.g1 hs).tagBinder (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))⟩

theorem closed_lookupVar_typed {hs : Facts Judged B Γ} :
    ∀ (bl : List (Tree × Tree)) {b : T B Γ bindingsTy},
      (coding numbers X M).tree b = encodeBindingsT bl →
      ∀ v : T B Γ varTy,
        (lookupList bl ((coding numbers X M).tree v) = none ∧ D ⟨Γ, hs, lookupVarJ b v luNoneTerm⟩) ∨
        (∃ a : T B Γ atomTy, lookupList bl ((coding numbers X M).tree v) = some ((coding numbers X M).tree a) ∧
          D ⟨Γ, hs, lookupVarJ b v (luSomeTerm a)⟩)
  | [], b, hbl, v => by
      obtain rfl := unpack_bNil X M hbl
      exact Or.inl ⟨rfl, (G.g1 hs).lookupNil v⟩
  | (w0, a0) :: rest, b, hbl, v => by
      obtain ⟨w, a, r, rfl, hw, ha, hr⟩ := unpack_bCons X M hbl
      by_cases hwv : w = v
      · subst hwv
        refine Or.inr ⟨a, ?_, (G.g1 hs).lookupHit w a r⟩
        simp [lookupList, hw, ha]
      · have hne : w0 ≠ (coding numbers X M).tree v := fun h =>
          hwv ((coding numbers X M).tree_injective (hw.trans h))
        rcases closed_lookupVar_typed (hs := hs) rest hr v with ⟨hnone, hder⟩ | ⟨a', hsome, hder⟩
        · exact Or.inl ⟨by simp [lookupList, hne, hnone], (G.g1 hs).lookupMiss w a r v luNoneTerm hder (G.apart hwv)⟩
        · exact Or.inr ⟨a', by simp [lookupList, hne, hsome], (G.g1 hs).lookupMiss w a r v (luSomeTerm a') hder (G.apart hwv)⟩

theorem closed_lookupVar {hs : Facts Judged B Γ} (bl : List (Tree × Tree)) {b : T B Γ bindingsTy}
    (hbl : (coding numbers X M).tree b = encodeBindingsT bl) (v : T B Γ varTy) :
    ∃ out : T B Γ lookupResTy,
      (coding numbers X M).tree out = lookupT (lookupList bl ((coding numbers X M).tree v)) ∧
      D ⟨Γ, hs, lookupVarJ b v out⟩ := by
  rcases closed_lookupVar_typed X M G bl hbl v with ⟨hnone, hder⟩ | ⟨a, hsome, hder⟩
  · exact ⟨luNoneTerm, by rw [hnone]; rfl, hder⟩
  · exact ⟨luSomeTerm a, by rw [hsome]; rfl, hder⟩

theorem closed_walk_with {hs : Facts Judged B Γ} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    {b : T B Γ bindingsTy} :
    ∀ {at0 : Tree}, WFAtom (bvOf (codeFacts X M hs)) at0 →
      ∀ {a : T B Γ atomTy}, (coding numbers X M).tree a = at0 →
      (∀ (v : T B Γ varTy), (coding numbers X M).tree v ∈ atomVars at0 →
        ∃ out : T B Γ atomTy,
          (coding numbers X M).tree out = walkVal bl hb (varT ((coding numbers X M).tree v)) ∧
          D ⟨Γ, hs, walkJ b (varTerm v) out⟩) →
      ∃ out : T B Γ atomTy,
        (coding numbers X M).tree out = walkVal bl hb at0 ∧
        D ⟨Γ, hs, walkJ b a out⟩
  | _, .sym n0, _, hat, _ => by
      obtain ⟨n, rfl, hn⟩ := unpack_sym X M hat
      exact ⟨symTerm n, by rw [walkVal_sym, ← hn]; rfl, (G.g1 hs).walkSym b n⟩
  | _, .val k0, _, hat, _ => by
      obtain ⟨k, rfl, hk⟩ := unpack_val X M hat
      exact ⟨valTerm k, by rw [walkVal_val, ← hk]; rfl, (G.g1 hs).walkVal b k⟩
  | _, .expr _, _, hat, _ => by
      obtain ⟨xs, rfl, hxs⟩ := unpack_expr X M hat
      exact ⟨exprTerm xs, by rw [walkVal_expr, ← hxs]; rfl, (G.g1 hs).walkExpr b xs⟩
  | _, .consCell _ _, _, hat, _ => by
      obtain ⟨h1, t1, rfl, hh, ht⟩ := unpack_consCell X M hat
      exact ⟨consCellTerm h1 t1, by rw [walkVal_consCell, ← hh, ← ht]; rfl, (G.g1 hs).walkCons b h1 t1⟩
  | _, .binder hk, _, hat, _ => by
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hat
      exact ⟨.var x, by rw [walkVal_idx, ← hx]; rfl,
        (G.g1 hs).walkBinder b (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))⟩
  | _, .var v0, _, hat, hv_ok => by
      obtain ⟨v, rfl, hv⟩ := unpack_var X M hat
      obtain ⟨out, hout, hder⟩ := hv_ok v (by rw [atomVars_var, hv]; exact List.mem_cons_self)
      exact ⟨out, by rw [← hv]; exact hout, hder⟩
  | _, .aLit ha', _, hat, hv_ok => by
      obtain ⟨u, rfl, hu⟩ := unpack_aLit X M hat
      obtain ⟨out, hout, hder⟩ := closed_walk_with hb ha' hu fun v vm =>
        hv_ok v (by rw [atomVars_aLit]; exact vm)
      exact ⟨out, by rw [walkVal_aLit]; exact hout, (G.g1 hs).walkLit b u out hder⟩

theorem closed_walk {hs : Facts Judged B Γ} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a : T B Γ atomTy} (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃ out : T B Γ atomTy,
      (coding numbers X M).tree out = walkVal bl hb ((coding numbers X M).tree a) ∧
      D ⟨Γ, hs, walkJ b a out⟩ := by
  have hvar : ∀ (v0 : Tree) (v : T B Γ varTy), (coding numbers X M).tree v = v0 →
      ∃ out : T B Γ atomTy,
        (coding numbers X M).tree out = walkVal bl hb (varT v0) ∧
        D ⟨Γ, hs, walkJ b (varTerm v) out⟩ := by
    intro v0
    induction v0 using hb.induction with
    | h v0 ih =>
        intro v hv
        cases bl with
        | nil =>
            obtain rfl := unpack_bNil X M hbl
            exact ⟨varTerm v, by rw [walkVal_var_none hb rfl, ← hv]; rfl, (G.g1 hs).walkVarNil v⟩
        | cons p rest =>
            rcases p with ⟨w0, t0⟩
            obtain ⟨w, t, r, rfl, hw, ht, hr⟩ := unpack_bCons X M hbl
            rcases closed_lookupVar_typed X M G ((w0, t0) :: rest) hbl v with ⟨hnone, hlu⟩ | ⟨a', hsome, hlu⟩
            · rw [hv] at hnone
              exact ⟨varTerm v, by rw [walkVal_var_none hb hnone, ← hv]; rfl,
                (G.g1 hs).walkVarCons w t r v luNoneTerm (varTerm v) hlu ((G.g1 hs).walkStepNone _ v)⟩
            · rw [hv] at hsome
              have hwa' : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a') :=
                lookupList_wfAtom hwfB hsome
              obtain ⟨out, hout, hder⟩ := closed_walk_with X M G hb hwa' rfl
                fun z hz => ih ((coding numbers X M).tree z) ⟨_, hsome, hz⟩ z rfl
              exact ⟨out, by rw [walkVal_var_some hb hsome]; exact hout,
                (G.g1 hs).walkVarCons w t r v (luSomeTerm a') out hlu ((G.g1 hs).walkStepSome a' _ v out hder)⟩
  generalize hat : (coding numbers X M).tree a = at0 at ha
  cases ha with
  | local_ hlv =>
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hat
      exact ⟨.var x, by rw [walkVal_idx, ← hx]; rfl,
        (G.g1 hs).walkLocal b (.var x) (G.hyp (mem_localBinder_of_lvOf X M (hx ▸ hlv)))⟩
  | ofAtom hwa =>
      exact closed_walk_with X M G hb hwa hat fun v _ => hvar _ v rfl

theorem closed_occurs_aux {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl) (v : T B Γ varTy) :
    ∀ n : Nat,
      (∀ (a : T B Γ atomTy), WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a) →
        derefSize bl hb ((coding numbers X M).tree a) ≤ n →
        D ⟨Γ, hs, occursInJ v b a (occursTerm (occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree a)))⟩) ∧
      (∀ (xs : T B Γ atomsTy), WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs) →
        derefListSize bl hb ((coding numbers X M).tree xs) ≤ n →
        D ⟨Γ, hs, occursInListJ v b xs (occursTerm (occursListVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree xs)))⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      constructor
      · intro a ha hsz
        obtain ⟨wa, hwa_eq, hwalk⟩ := closed_walk X M G hb hwfB hbl ha
        have hwa_wf : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree wa) := by
          rw [hwa_eq]
          generalize hat0 : (coding numbers X M).tree a = at0 at ha
          cases ha with
          | ofAtom h => exact .ofAtom (walkVal_wfAtom hb hwfB h)
          | local_ hlv => rw [walkVal_idx]; exact .local_ hlv
        have hocc_eq : occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree a) =
            occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree wa) := by
          rw [hwa_eq, occursVal_walkVal]
        rw [hocc_eq]
        refine (G.g2 hs).occursIn v b a wa _ hwalk ?_
        have hsz_wa : derefSize bl hb ((coding numbers X M).tree wa) ≤ n := by
          rw [hwa_eq, derefSize_walkVal]; exact hsz
        generalize hwat : (coding numbers X M).tree wa = wat at hwa_wf hwa_eq hsz_wa
        cases hwa_wf with
        | local_ hlv =>
            obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hwat
            have hbvF := bvOf_false_of_lvOf hclean hlv
            rw [occursVal_idx, hbvF]
            exact (G.g2 hs).occursWalkedLocal v b (.var x) (G.hyp (mem_localBinder_of_lvOf X M (hx ▸ hlv)))
        | ofAtom hwf =>
            cases hwf with
            | sym n0 =>
                obtain ⟨m, rfl, _⟩ := unpack_sym X M hwat
                rw [occursVal_sym]; exact (G.g2 hs).occursWalkedSym v b m
            | val k0 =>
                obtain ⟨k, rfl, _⟩ := unpack_val X M hwat
                rw [occursVal_val]; exact (G.g2 hs).occursWalkedVal v b k
            | binder hk =>
                obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hwat
                rw [occursVal_idx, hk]
                exact (G.g2 hs).occursWalkedBinder v b (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))
            | aLit _ => exact (walkVal_not_aLit bl hb _ _ hwa_eq.symm).elim
            | var w0 =>
                obtain ⟨w, rfl, hw⟩ := unpack_var X M hwat
                have hnone : lookupList bl w0 = none := walkVal_var_unbound hb hwa_eq.symm
                by_cases hwv : w = v
                · subst hwv; rw [← hw, occursVal_var_hit hb (hw ▸ hnone)]
                  exact (G.g2 hs).occursWalkedHit w b
                · have hne : w0 ≠ (coding numbers X M).tree v := fun h => hwv ((coding numbers X M).tree_injective (hw.trans h))
                  rw [occursVal_var_diff hb hne hnone]
                  exact (G.g2 hs).occursWalkedDiffVar v b w (G.apart hwv)
            | expr hxs =>
                obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M hwat
                have hlt : derefListSize bl hb ((coding numbers X M).tree xs) < n := by
                  rw [hxs_eq]; rw [derefSize_expr] at hsz_wa; omega
                rw [occursVal_expr, ← hxs_eq]
                exact (G.g2 hs).occursWalkedExpr v b xs _
                  ((ih _ hlt).2 xs (hxs_eq.symm ▸ hxs) (Nat.le_refl _))
            | consCell hh ht =>
                obtain ⟨h1, t1, rfl, hh_eq, ht_eq⟩ := unpack_consCell X M hwat
                have hlt1 : derefSize bl hb ((coding numbers X M).tree h1) < n := by
                  rw [hh_eq]; rw [derefSize_consCell] at hsz_wa; omega
                have hlt2 : derefSize bl hb ((coding numbers X M).tree t1) < n := by
                  rw [ht_eq]; rw [derefSize_consCell] at hsz_wa; omega
                have hd1 := (ih _ hlt1).1 h1 (.ofAtom (hh_eq.symm ▸ hh)) (Nat.le_refl _)
                have hd2 := (ih _ hlt2).1 t1 (.ofAtom (ht_eq.symm ▸ ht)) (Nat.le_refl _)
                rw [occursVal_consCell, ← hh_eq, ← ht_eq]
                refine (G.g2 hs).occursWalkedCons v b h1 t1 _ _ hd1 ?_
                cases ho1 : occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree h1)
                · simpa [occursTerm] using (G.g2 hs).occursNextNo v b t1 _ hd2
                · simpa [occursTerm] using (G.g2 hs).occursNextYes v b t1
      · intro xs hxs hsz
        generalize hxst : (coding numbers X M).tree xs = xst at hxs hsz
        cases hxs with
        | nil =>
            obtain rfl := unpack_aNil X M hxst
            rw [occursListVal_nil]; exact (G.g2 hs).occursListNil v b
        | cons hx hxs' =>
            obtain ⟨x, xs', rfl, hx_eq, hxs'_eq⟩ := unpack_aCons X M hxst
            have hlt1 : derefSize bl hb ((coding numbers X M).tree x) < n := by
              rw [hx_eq]; rw [derefListSize_cons] at hsz; omega
            have hlt2 : derefListSize bl hb ((coding numbers X M).tree xs') < n := by
              rw [hxs'_eq]; rw [derefListSize_cons] at hsz; omega
            have hd1 := (ih _ hlt1).1 x (.ofAtom (hx_eq.symm ▸ hx)) (Nat.le_refl _)
            have hd2 := (ih _ hlt2).2 xs' (hxs'_eq.symm ▸ hxs') (Nat.le_refl _)
            rw [occursListVal_cons, ← hx_eq, ← hxs'_eq]
            refine (G.g2 hs).occursListCons v b x xs' _ _ hd1 ?_
            cases ho1 : occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree x)
            · simpa [occursTerm] using (G.g2 hs).occursListNextNo v b xs' _ hd2
            · simpa [occursTerm] using (G.g2 hs).occursListNextYes v b xs'

theorem closed_occursIn {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl) (v : T B Γ varTy)
    {a : T B Γ atomTy} (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    D ⟨Γ, hs, occursInJ v b a (occursTerm (occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree a)))⟩ :=
  (closed_occurs_aux X M G hclean hb hwfB hbl v _).1 a ha (Nat.le_refl _)

theorem closed_occursWalked {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl) (v : T B Γ varTy)
    {a : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hwalk : walkVal bl hb ((coding numbers X M).tree a) = (coding numbers X M).tree a) :
    D ⟨Γ, hs, occursWalkedJ v b a (occursTerm (occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree a)))⟩ := by
  generalize hat : (coding numbers X M).tree a = at0 at ha hwalk
  cases ha with
  | sym n0 => obtain ⟨m, rfl, _⟩ := unpack_sym X M hat; rw [occursVal_sym]; exact (G.g2 hs).occursWalkedSym v b m
  | val k0 => obtain ⟨k, rfl, _⟩ := unpack_val X M hat; rw [occursVal_val]; exact (G.g2 hs).occursWalkedVal v b k
  | binder hk =>
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hat
      rw [occursVal_idx, hk]
      exact (G.g2 hs).occursWalkedBinder v b (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))
  | aLit _ => exact (walkVal_not_aLit bl hb _ _ hwalk).elim
  | var w0 =>
      obtain ⟨w, rfl, hw⟩ := unpack_var X M hat
      have hnone : lookupList bl w0 = none := walkVal_var_unbound hb hwalk
      by_cases hwv : w = v
      · subst hwv; rw [← hw, occursVal_var_hit hb (hw ▸ hnone)]; exact (G.g2 hs).occursWalkedHit w b
      · have hne : w0 ≠ (coding numbers X M).tree v := fun h => hwv ((coding numbers X M).tree_injective (hw.trans h))
        rw [occursVal_var_diff hb hne hnone]
        exact (G.g2 hs).occursWalkedDiffVar v b w (G.apart hwv)
  | expr hxs =>
      obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M hat
      rw [occursVal_expr, ← hxs_eq]
      exact (G.g2 hs).occursWalkedExpr v b xs _
        ((closed_occurs_aux X M G hclean hb hwfB hbl v _).2 xs (hxs_eq.symm ▸ hxs) (Nat.le_refl _))
  | consCell hh ht =>
      obtain ⟨h1, t1, rfl, hh_eq, ht_eq⟩ := unpack_consCell X M hat
      have hd1 := closed_occursIn X M G hclean hb hwfB hbl v (.ofAtom (hh_eq.symm ▸ hh))
      have hd2 := closed_occursIn X M G hclean hb hwfB hbl v (.ofAtom (ht_eq.symm ▸ ht))
      rw [occursVal_consCell, ← hh_eq, ← ht_eq]
      refine (G.g2 hs).occursWalkedCons v b h1 t1 _ _ hd1 ?_
      cases ho1 : occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree h1)
      · simpa [occursTerm] using (G.g2 hs).occursNextNo v b t1 _ hd2
      · simpa [occursTerm] using (G.g2 hs).occursNextYes v b t1

include X M in
theorem closed_pairKind {hs : Facts Judged B Γ} (t1 t2 : AtomTagVal) :
    D ⟨Γ, hs, unifyPairKindJ (atomTagTerm t1) (atomTagTerm t2) (pairKindTerm (pairKindOf t1 t2))⟩ := by
  have hap : ∀ {a b : T B Γ atomTagTy},
      ((coding numbers X M).tree a = (coding numbers X M).tree b → False) → D ⟨Γ, hs, apartJ a b⟩ :=
    fun h => G.apart (fun heq => h (congrArg _ heq))
  cases t1 <;> cases t2 <;>
    first
    | exact (G.g3 hs).pairKindVarVar
    | exact (G.g3 hs).pairKindConsExpr
    | exact (G.g3 hs).pairKindExprCons
    | exact (G.g3 hs).pairKindVarLeft _ (hap fun h => by cases h)
    | exact (G.g3 hs).pairKindVarRight _ (hap fun h => by cases h)
    | exact (G.g3 hs).pairKindSame _ (hap fun h => by cases h)
    | exact (G.g3 hs).pairKindDiffCons _ (hap fun h => by cases h) (hap fun h => by cases h) (hap fun h => by cases h)
    | exact (G.g3 hs).pairKindDiffExpr _ (hap fun h => by cases h) (hap fun h => by cases h) (hap fun h => by cases h)
    | exact (G.g3 hs).pairKindDiffOther _ _ (hap fun h => by cases h) (hap fun h => by cases h) (hap fun h => by cases h) (hap fun h => by cases h) (hap fun h => by cases h)

theorem closed_unify_aux {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    (Pool : List Tree) (st : UnifyState Pool) :
    let bv := bvOf (codeFacts X M hs)
    WFBindings bv st.bl →
    ∀ {b : T B Γ bindingsTy}, (coding numbers X M).tree b = encodeBindingsT st.bl →
    match st.task with
    | .inl (a0, c0) =>
        ∀ (a c : T B Γ atomTy),
          (coding numbers X M).tree a = a0 → (coding numbers X M).tree c = c0 →
          WFAtom bv a0 → WFAtom bv c0 →
          ∃ mb : T B Γ maybeBindingsTy,
            (coding numbers X M).tree mb = encodeMaybeBindingsT (unifyVal bv st.bl st.hb a0 c0) ∧
            D ⟨Γ, hs, unifyJ a c b mb⟩
    | .inr (xs0, ys0) =>
        ∀ (xs ys : T B Γ atomsTy),
          (coding numbers X M).tree xs = xs0 → (coding numbers X M).tree ys = ys0 →
          WFAtoms bv xs0 → WFAtoms bv ys0 →
          ∃ mb : T B Γ maybeBindingsTy,
            (coding numbers X M).tree mb = encodeMaybeBindingsT (unifyListVal bv st.bl st.hb xs0 ys0) ∧
            D ⟨Γ, hs, unifyListJ xs ys b mb⟩ := by
  induction st using (InvImage.wf (unifyStateMeasure (V := Pool)) wf_unifyRel).induction with
  | h st ih =>
      rcases st with ⟨bl, hb, hblV, task, htaskV⟩
      intro bv hwfB b hbl
      have hstep : ∀ (a1 c1 a2 c2 : T B Γ atomTy)
          (ha1 : WFAtom bv ((coding numbers X M).tree a1)) (hc1 : WFAtom bv ((coding numbers X M).tree c1))
          (ha2 : WFAtom bv ((coding numbers X M).tree a2)) (hc2 : WFAtom bv ((coding numbers X M).tree c2))
          (h1V : ∀ u ∈ atomVars ((coding numbers X M).tree a1) ++ atomVars ((coding numbers X M).tree c1), u ∈ Pool)
          (h2V : ∀ u ∈ atomVars ((coding numbers X M).tree a2) ++ atomVars ((coding numbers X M).tree c2), u ∈ Pool)
          (hsz1 : derefSize bl hb ((coding numbers X M).tree a1) + derefSize bl hb ((coding numbers X M).tree c1) < taskSize bl hb task)
          (hsz2 : derefSize bl hb ((coding numbers X M).tree a2) + derefSize bl hb ((coding numbers X M).tree c2) < taskSize bl hb task),
          ∃ (mb1 out : T B Γ maybeBindingsTy),
            D ⟨Γ, hs, unifyJ a1 c1 b mb1⟩ ∧ D ⟨Γ, hs, unifyThenJ mb1 a2 c2 out⟩ ∧
            (coding numbers X M).tree out = encodeMaybeBindingsT
              (unifyThenVal bv bl hb ((coding numbers X M).tree a1) ((coding numbers X M).tree c1)
                ((coding numbers X M).tree a2) ((coding numbers X M).tree c2)) := by
        intro a1 c1 a2 c2 ha1 hc1 ha2 hc2 h1V h2V hsz1 hsz2
        let st1 : UnifyState Pool := ⟨bl, hb, hblV, .inl ((coding numbers X M).tree a1, (coding numbers X M).tree c1), h1V⟩
        obtain ⟨mb1, hmb1_eq, hd1⟩ := ih st1 (Prod.Lex.right _ hsz1) hwfB hbl a1 c1 rfl rfl ha1 hc1
        cases hu : unifyVal bv bl hb ((coding numbers X M).tree a1) ((coding numbers X M).tree c1) with
        | none =>
            rw [hu] at hmb1_eq
            have hmb1 : mb1 = mbNoneTerm := (coding numbers X M).tree_injective hmb1_eq
            subst hmb1
            exact ⟨mbNoneTerm, mbNoneTerm, hd1, (G.g4 hs).unifyThenNone a2 c2,
              by rw [unifyThenVal_none hb hu]; rfl⟩
        | some bl1 =>
            rw [hu] at hmb1_eq
            obtain ⟨b1, rfl, hb1_eq⟩ := unpack_mbSome X M hmb1_eq
            have hres1 : (unifyAux bv Pool st1).res = some bl1 :=
              (unifyAux_res_irrel bv st1
                ⟨bl, hb, fun _ hv => List.mem_append_left _ hv,
                  .inl ((coding numbers X M).tree a1, (coding numbers X M).tree c1),
                  fun _ hv => List.mem_append_right _ hv⟩ rfl rfl).trans hu
            have hb1 : Acyclic bl1 := unifyVal_acyclic hb hu
            have hbl1V : ∀ v ∈ bindingsVars bl1, v ∈ Pool := (unifyAux bv Pool st1).vars_sub bl1 hres1
            have hwfB1 : WFBindings bv bl1 := unifyVal_wf hb ha1 hc1 hwfB hu
            let st2 : UnifyState Pool := ⟨bl1, hb1, hbl1V, .inl ((coding numbers X M).tree a2, (coding numbers X M).tree c2), h2V⟩
            have hlt2 : InvImage unifyRel unifyStateMeasure st2 ⟨bl, hb, hblV, task, htaskV⟩ := by
              rcases (unifyAux bv Pool st1).unbound_le bl1 hres1 with heq | hlt
              · exact unifyMeasure_right heq hsz2
              · exact Prod.Lex.left _ _ hlt
            obtain ⟨out, hout_eq, hd2⟩ := ih st2 hlt2 hwfB1 hb1_eq a2 c2 rfl rfl ha2 hc2
            exact ⟨mbSomeTerm b1, out, hd1, (G.g4 hs).unifyThenSome b1 a2 c2 out hd2,
              by rw [unifyThenVal_some hb hu]; exact hout_eq⟩
      cases task with
      | inr p =>
          rcases p with ⟨xs0, ys0⟩
          intro xs ys hxs_eq hys_eq hxs_wf hys_wf
          cases hxs_wf with
          | nil =>
              obtain rfl := unpack_aNil X M hxs_eq
              cases hys_wf with
              | nil =>
                  obtain rfl := unpack_aNil X M hys_eq
                  exact ⟨mbSomeTerm b, by rw [unifyListVal_nil_nil]; exact congrArg mbSomeT hbl,
                    (G.g4 hs).unifyListNilNil b⟩
              | cons _ _ =>
                  obtain ⟨y, ys', rfl, _, _⟩ := unpack_aCons X M hys_eq
                  exact ⟨mbNoneTerm, by rw [unifyListVal_nil_cons]; rfl, (G.g4 hs).unifyListNilCons y ys' b⟩
          | @cons x0 xs0' hx_wf hxs'_wf =>
              obtain ⟨x, xs', rfl, hx_eq, hxs'_eq⟩ := unpack_aCons X M hxs_eq
              cases hys_wf with
              | nil =>
                  obtain rfl := unpack_aNil X M hys_eq
                  exact ⟨mbNoneTerm, by rw [unifyListVal_cons_nil]; rfl, (G.g4 hs).unifyListConsNil x xs' b⟩
              | @cons y0 ys0' hy_wf hys'_wf =>
                  obtain ⟨y, ys', rfl, hy_eq, hys'_eq⟩ := unpack_aCons X M hys_eq
                  have hxyV : ∀ u ∈ atomVars ((coding numbers X M).tree x) ++ atomVars ((coding numbers X M).tree y), u ∈ Pool := fun u hu =>
                    htaskV u (by rw [hx_eq, hy_eq] at hu; simp only [taskVars, atomsVars_cons, List.mem_append] at hu ⊢; tauto)
                  have hxsysV : ∀ u ∈ atomsVars ((coding numbers X M).tree xs') ++ atomsVars ((coding numbers X M).tree ys'), u ∈ Pool := fun u hu =>
                    htaskV u (by rw [hxs'_eq, hys'_eq] at hu; simp only [taskVars, atomsVars_cons, List.mem_append] at hu ⊢; tauto)
                  have hsz1 : derefSize bl hb ((coding numbers X M).tree x) + derefSize bl hb ((coding numbers X M).tree y) <
                      taskSize bl hb (.inr (aConsT x0 xs0', aConsT y0 ys0')) := by
                    rw [hx_eq, hy_eq]; simp only [taskSize, derefListSize_cons]; omega
                  have hsz2 : derefListSize bl hb ((coding numbers X M).tree xs') + derefListSize bl hb ((coding numbers X M).tree ys') <
                      taskSize bl hb (.inr (aConsT x0 xs0', aConsT y0 ys0')) := by
                    rw [hxs'_eq, hys'_eq]; simp only [taskSize, derefListSize_cons]; omega
                  let st1 : UnifyState Pool := ⟨bl, hb, hblV, .inl ((coding numbers X M).tree x, (coding numbers X M).tree y), hxyV⟩
                  obtain ⟨mb1, hmb1_eq, hd1⟩ := ih st1 (Prod.Lex.right _ hsz1) hwfB hbl x y rfl rfl (hx_eq.symm ▸ hx_wf) (hy_eq.symm ▸ hy_wf)
                  cases hu : unifyVal bv bl hb ((coding numbers X M).tree x) ((coding numbers X M).tree y) with
                  | none =>
                      rw [hu] at hmb1_eq
                      have hmb1 : mb1 = mbNoneTerm := (coding numbers X M).tree_injective hmb1_eq
                      subst hmb1
                      exact ⟨mbNoneTerm, by
                          rw [hx_eq, hy_eq] at hu
                          rw [unifyListVal_cons_cons_none hb hu]; rfl,
                        (G.g4 hs).unifyListConsCons x xs' y ys' b mbNoneTerm mbNoneTerm hd1 ((G.g4 hs).unifyListNextNone xs' ys')⟩
                  | some bl1 =>
                      rw [hu] at hmb1_eq
                      obtain ⟨b1, rfl, hb1_eq⟩ := unpack_mbSome X M hmb1_eq
                      have hres1 : (unifyAux bv Pool st1).res = some bl1 :=
                        (unifyAux_res_irrel bv st1
                          ⟨bl, hb, fun _ hv => List.mem_append_left _ hv,
                            .inl ((coding numbers X M).tree x, (coding numbers X M).tree y),
                            fun _ hv => List.mem_append_right _ hv⟩ rfl rfl).trans hu
                      have hb1 : Acyclic bl1 := unifyVal_acyclic hb hu
                      have hbl1V : ∀ v ∈ bindingsVars bl1, v ∈ Pool := (unifyAux bv Pool st1).vars_sub bl1 hres1
                      have hwfB1 : WFBindings bv bl1 := unifyVal_wf hb (hx_eq.symm ▸ hx_wf) (hy_eq.symm ▸ hy_wf) hwfB hu
                      let st2 : UnifyState Pool := ⟨bl1, hb1, hbl1V, .inr ((coding numbers X M).tree xs', (coding numbers X M).tree ys'), hxsysV⟩
                      have hlt2 : InvImage unifyRel unifyStateMeasure st2 ⟨bl, hb, hblV, .inr (aConsT _ _, aConsT _ _), htaskV⟩ := by
                        rcases (unifyAux bv Pool st1).unbound_le bl1 hres1 with heq | hlt
                        · exact unifyMeasure_right heq hsz2
                        · exact Prod.Lex.left _ _ hlt
                      obtain ⟨out, hout_eq, hd2⟩ := ih st2 hlt2 hwfB1 hb1_eq xs' ys' rfl rfl (hxs'_eq.symm ▸ hxs'_wf) (hys'_eq.symm ▸ hys'_wf)
                      exact ⟨out, by
                          rw [hx_eq, hy_eq] at hu
                          rw [unifyListVal_cons_cons_some hb hu, ← hxs'_eq, ← hys'_eq]
                          exact hout_eq,
                        (G.g4 hs).unifyListConsCons x xs' y ys' b (mbSomeTerm b1) out hd1 ((G.g4 hs).unifyListNextSome b1 xs' ys' out hd2)⟩
      | inl p =>
          rcases p with ⟨a0, c0⟩
          intro a c ha_eq hc_eq ha_wf hc_wf
          obtain ⟨a1, ha1_eq, hwalkA⟩ := closed_walk X M G hb hwfB hbl (.ofAtom (ha_eq.symm ▸ ha_wf))
          obtain ⟨c1, hc1_eq, hwalkC⟩ := closed_walk X M G hb hwfB hbl (.ofAtom (hc_eq.symm ▸ hc_wf))
          have ha1_wf : WFAtom bv ((coding numbers X M).tree a1) := by
            rw [ha1_eq, ha_eq]; exact walkVal_wfAtom hb hwfB ha_wf
          have hc1_wf : WFAtom bv ((coding numbers X M).tree c1) := by
            rw [hc1_eq, hc_eq]; exact walkVal_wfAtom hb hwfB hc_wf
          obtain ⟨t1, ht1_eq, htag1⟩ := closed_atomTag X M G ha1_wf
          obtain ⟨t2, ht2_eq, htag2⟩ := closed_atomTag X M G hc1_wf
          have hpk := closed_pairKind (X := X) (M := M) (hs := hs) G t1 t2
          have hwalkA_fix : walkVal bl hb ((coding numbers X M).tree a1) = (coding numbers X M).tree a1 := by
            rw [ha1_eq, walkVal_idempotent]
          have hwalkC_fix : walkVal bl hb ((coding numbers X M).tree c1) = (coding numbers X M).tree c1 := by
            rw [hc1_eq, walkVal_idempotent]
          have hwaV : ∀ u ∈ atomVars ((coding numbers X M).tree a1), u ∈ Pool := fun u hu => by
            rw [ha1_eq, ha_eq] at hu
            rcases walkVal_vars_sub hb hu with h | h
            · exact htaskV u (List.mem_append_left _ h)
            · exact hblV u h
          have hwcV : ∀ u ∈ atomVars ((coding numbers X M).tree c1), u ∈ Pool := fun u hu => by
            rw [hc1_eq, hc_eq] at hu
            rcases walkVal_vars_sub hb hu with h | h
            · exact htaskV u (List.mem_append_right _ h)
            · exact hblV u h
          have hszW : taskSize bl hb (.inl (a0, c0)) =
              derefSize bl hb ((coding numbers X M).tree a1) + derefSize bl hb ((coding numbers X M).tree c1) := by
            rw [ha1_eq, hc1_eq, ha_eq, hc_eq]; simp [taskSize, derefSize_walkVal]
          have hunify_eq : unifyVal bv bl hb a0 c0 =
              unifyVal bv bl hb ((coding numbers X M).tree a1) ((coding numbers X M).tree c1) := by
            rw [ha1_eq, hc1_eq, ha_eq, hc_eq]; exact unifyVal_walk_eq bv bl hb a0 c0
          suffices ∃ mb : T B Γ maybeBindingsTy,
              (coding numbers X M).tree mb = encodeMaybeBindingsT (unifyVal bv bl hb ((coding numbers X M).tree a1) ((coding numbers X M).tree c1)) ∧
              D ⟨Γ, hs, unifyByKindJ (pairKindTerm (pairKindOf t1 t2)) a1 c1 b mb⟩ by
            obtain ⟨mb, hmb_eq, hbk⟩ := this
            exact ⟨mb, by rw [hunify_eq]; exact hmb_eq,
              (G.g3 hs).unify a c b a1 c1 (atomTagTerm t1) (atomTagTerm t2) (pairKindTerm (pairKindOf t1 t2)) mb
                hwalkA hwalkC htag1 htag2 hpk hbk⟩
          have ht1_nlit : t1 ≠ .lit := fun he => walkVal_ne_lit_tag hb hwalkA_fix (he ▸ ht1_eq)
          have ht2_nlit : t2 ≠ .lit := fun he => walkVal_ne_lit_tag hb hwalkC_fix (he ▸ ht2_eq)
          cases hpk_val : pairKindOf t1 t2 with
          | diff =>
              exact ⟨mbNoneTerm, by rw [unifyVal_diff hb hwalkA_fix hwalkC_fix ht1_eq ht2_eq hpk_val]; rfl,
                (G.g3 hs).unifyByKindDiff a1 c1 b⟩
          | varVar =>
              have ht1v : t1 = .var := by cases t1 <;> cases t2 <;> simp [pairKindOf] at hpk_val ⊢
              have ht2v : t2 = .var := by cases t1 <;> cases t2 <;> simp [pairKindOf] at hpk_val ⊢
              subst ht1v ht2v
              obtain ⟨v0, hv0⟩ := atomTagOf_eq_var ht1_eq
              obtain ⟨w0, hw0⟩ := atomTagOf_eq_var ht2_eq
              obtain ⟨v, rfl, hv⟩ := unpack_var X M hv0; obtain ⟨w, rfl, hw⟩ := unpack_var X M hw0
              have hnv : lookupList bl ((coding numbers X M).tree v) = none := walkVal_var_unbound hb hwalkA_fix
              have hnw : lookupList bl ((coding numbers X M).tree w) = none := walkVal_var_unbound hb hwalkC_fix
              by_cases hvw : v = w
              · subst hvw
                exact ⟨mbSomeTerm b, by
                    rw [hv0, ← hv, unifyVal_var_var hb hnv hnv]
                    split
                    · change mbSomeT ((coding numbers X M).tree b) = _; rw [hbl]; rfl
                    · rename_i h; exact (h rfl).elim,
                  (G.g3 hs).unifyByKindVarVar v v b _ ((G.g3 hs).unifyVarVarSame v b)⟩
              · have hne : (coding numbers X M).tree v ≠ (coding numbers X M).tree w := fun h =>
                  hvw ((coding numbers X M).tree_injective h)
                exact ⟨mbSomeTerm (bConsTerm v (varTerm w) b), by
                    rw [hv0, hw0, ← hv, ← hw, unifyVal_var_var hb hnv hnw]
                    split
                    · rename_i h; exact (hne h).elim
                    · change mbSomeT (bConsT _ _ ((coding numbers X M).tree b)) = _; rw [hbl]; rfl,
                  (G.g3 hs).unifyByKindVarVar v w b _ ((G.g3 hs).unifyVarVarDiff v w b (G.apart hvw))⟩
          | varLeft =>
              obtain ⟨rfl, hnv2⟩ := pairKindOf_eq_varLeft_ne_var hpk_val
              obtain ⟨v0, hv0⟩ := atomTagOf_eq_var ht1_eq
              obtain ⟨v, rfl, hv⟩ := unpack_var X M hv0
              have hnv : lookupList bl ((coding numbers X M).tree v) = none := walkVal_var_unbound hb hwalkA_fix
              have hocc := closed_occursWalked X M G hclean hb hwfB hbl v hc1_wf hwalkC_fix
              rw [hv0, ← hv, unifyVal_var_left hb hnv hwalkC_fix ⟨t2, ht2_eq, hnv2, ht2_nlit⟩]
              cases ho : occursVal bv bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree c1)
              · rw [ho] at hocc
                exact ⟨mbSomeTerm (bConsTerm v c1 b),
                  by change mbSomeT (bConsT _ _ ((coding numbers X M).tree b)) = _; rw [hbl]; rfl,
                  (G.g3 hs).unifyByKindVarLeft v c1 b occNoTerm _ hocc ((G.g2 hs).bindNoOccurs v c1 b)⟩
              · rw [ho] at hocc
                exact ⟨mbNoneTerm, rfl,
                  (G.g3 hs).unifyByKindVarLeft v c1 b occYesTerm _ hocc ((G.g2 hs).bindYesOccurs v c1 b)⟩
          | varRight =>
              obtain ⟨hnv1, rfl⟩ := pairKindOf_eq_varRight_ne_var hpk_val
              obtain ⟨w0, hw0⟩ := atomTagOf_eq_var ht2_eq
              obtain ⟨w, rfl, hw⟩ := unpack_var X M hw0
              have hnw : lookupList bl ((coding numbers X M).tree w) = none := walkVal_var_unbound hb hwalkC_fix
              have hocc := closed_occursWalked X M G hclean hb hwfB hbl w ha1_wf hwalkA_fix
              rw [hw0, ← hw, unifyVal_var_right hb hwalkA_fix hnw ⟨t1, ht1_eq, hnv1, ht1_nlit⟩]
              cases ho : occursVal bv bl hb ((coding numbers X M).tree w) ((coding numbers X M).tree a1)
              · rw [ho] at hocc
                exact ⟨mbSomeTerm (bConsTerm w a1 b),
                  by change mbSomeT (bConsT _ _ ((coding numbers X M).tree b)) = _; rw [hbl]; rfl,
                  (G.g3 hs).unifyByKindVarRight a1 w b occNoTerm _ hocc ((G.g2 hs).bindNoOccurs w a1 b)⟩
              · rw [ho] at hocc
                exact ⟨mbNoneTerm, rfl,
                  (G.g3 hs).unifyByKindVarRight a1 w b occYesTerm _ hocc ((G.g2 hs).bindYesOccurs w a1 b)⟩
          | consExpr =>
              have ht1c : t1 = .cons := by cases t1 <;> cases t2 <;> simp [pairKindOf] at hpk_val ⊢
              have ht2e : t2 = .expr := by cases t1 <;> cases t2 <;> simp [pairKindOf] at hpk_val ⊢
              subst ht1c ht2e
              obtain ⟨h0, t0, ha1c_eq⟩ := atomTagOf_eq_cons ht1_eq
              obtain ⟨ys0, hc1e_eq⟩ := atomTagOf_eq_expr ht2_eq
              obtain ⟨h1, t1', rfl, hh1_eq, ht1'_eq⟩ := unpack_consCell X M ha1c_eq
              obtain ⟨ys, rfl, hys_eq⟩ := unpack_expr X M hc1e_eq
              rw [ha1c_eq] at ha1_wf; rw [hc1e_eq] at hc1_wf
              cases ha1_wf with | consCell hh1_wf ht1'_wf =>
              cases hc1_wf with | expr hys_wf =>
              cases hys_wf with
              | nil =>
                  obtain rfl := unpack_aNil X M hys_eq
                  exact ⟨mbNoneTerm, by rw [ha1c_eq, hc1e_eq, unifyVal_cons_expr_nil]; rfl,
                    (G.g3 hs).unifyByKindConsExpr h1 t1' aNilTerm b mbNoneTerm ((G.g4 hs).unifyConsExprNil h1 t1' b)⟩
              | cons hy_wf hys'_wf =>
                  obtain ⟨y, ys', rfl, hy_eq, hys'_eq⟩ := unpack_aCons X M hys_eq
                  have h1V : ∀ u ∈ atomVars ((coding numbers X M).tree h1) ++ atomVars ((coding numbers X M).tree y), u ∈ Pool := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · exact hwaV u (by rw [ha1c_eq, atomVars_consCell, ← hh1_eq]; exact List.mem_append_left _ h)
                    · exact hwcV u (by rw [hc1e_eq, atomVars_expr, atomsVars_cons, ← hy_eq]; exact List.mem_append_left _ h)
                  have h2V : ∀ u ∈ atomVars ((coding numbers X M).tree t1') ++ atomVars ((coding numbers X M).tree (exprTerm ys')), u ∈ Pool := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · exact hwaV u (by rw [ha1c_eq, atomVars_consCell, ← ht1'_eq]; exact List.mem_append_right _ h)
                    · change u ∈ atomVars (exprT ((coding numbers X M).tree ys')) at h
                      rw [atomVars_expr] at h
                      exact hwcV u (by rw [hc1e_eq, atomVars_expr, atomsVars_cons, ← hys'_eq]; exact List.mem_append_right _ h)
                  have hsz1 : derefSize bl hb ((coding numbers X M).tree h1) + derefSize bl hb ((coding numbers X M).tree y) < taskSize bl hb (.inl (a0, c0)) := by
                    rw [hszW, ha1c_eq, hc1e_eq, ← hh1_eq, ← hy_eq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega
                  have hsz2 : derefSize bl hb ((coding numbers X M).tree t1') + derefSize bl hb ((coding numbers X M).tree (exprTerm ys')) < taskSize bl hb (.inl (a0, c0)) := by
                    change derefSize bl hb ((coding numbers X M).tree t1') + derefSize bl hb (exprT ((coding numbers X M).tree ys')) < _
                    rw [hszW, ha1c_eq, hc1e_eq, ← ht1'_eq, ← hys'_eq, derefSize_consCell, derefSize_expr, derefSize_expr, derefListSize_cons]
                    omega
                  have hys'_wf' : WFAtoms bv ((coding numbers X M).tree ys') := hys'_eq.symm ▸ hys'_wf
                  obtain ⟨mb1, out, hd1, hd2, hout_eq⟩ := hstep h1 y t1' (exprTerm ys')
                    (hh1_eq.symm ▸ hh1_wf) (hy_eq.symm ▸ hy_wf) (ht1'_eq.symm ▸ ht1'_wf)
                    (.expr hys'_wf') h1V h2V hsz1 hsz2
                  refine ⟨out, ?_, (G.g3 hs).unifyByKindConsExpr h1 t1' (aConsTerm y ys') b out
                    ((G.g4 hs).unifyConsExprCons h1 t1' y ys' b mb1 out hd1 hd2)⟩
                  rw [hout_eq, ha1c_eq, hc1e_eq, ← hh1_eq, ← ht1'_eq, ← hy_eq, ← hys'_eq]
                  cases hu : unifyVal bv bl hb ((coding numbers X M).tree h1) ((coding numbers X M).tree y) with
                  | none => rw [unifyThenVal_none hb hu, unifyVal_cons_expr_cons_none hb hu]
                  | some bl1 => rw [unifyThenVal_some hb hu, unifyVal_cons_expr_cons_some hb hu]; rfl
          | exprCons =>
              have ht1e : t1 = .expr := by cases t1 <;> cases t2 <;> simp [pairKindOf] at hpk_val ⊢
              have ht2c : t2 = .cons := by cases t1 <;> cases t2 <;> simp [pairKindOf] at hpk_val ⊢
              subst ht1e ht2c
              obtain ⟨xs0, ha1e_eq⟩ := atomTagOf_eq_expr ht1_eq
              obtain ⟨h0, t0, hc1c_eq⟩ := atomTagOf_eq_cons ht2_eq
              obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M ha1e_eq
              obtain ⟨h2, t2', rfl, hh2_eq, ht2'_eq⟩ := unpack_consCell X M hc1c_eq
              rw [ha1e_eq] at ha1_wf; rw [hc1c_eq] at hc1_wf
              cases ha1_wf with | expr hxs_wf =>
              cases hc1_wf with | consCell hh2_wf ht2'_wf =>
              cases hxs_wf with
              | nil =>
                  obtain rfl := unpack_aNil X M hxs_eq
                  exact ⟨mbNoneTerm, by rw [ha1e_eq, hc1c_eq, unifyVal_expr_cons_nil]; rfl,
                    (G.g3 hs).unifyByKindExprCons aNilTerm h2 t2' b mbNoneTerm ((G.g4 hs).unifyExprConsNil h2 t2' b)⟩
              | cons hx_wf hxs'_wf =>
                  obtain ⟨x, xs', rfl, hx_eq, hxs'_eq⟩ := unpack_aCons X M hxs_eq
                  have h1V : ∀ u ∈ atomVars ((coding numbers X M).tree x) ++ atomVars ((coding numbers X M).tree h2), u ∈ Pool := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · exact hwaV u (by rw [ha1e_eq, atomVars_expr, atomsVars_cons, ← hx_eq]; exact List.mem_append_left _ h)
                    · exact hwcV u (by rw [hc1c_eq, atomVars_consCell, ← hh2_eq]; exact List.mem_append_left _ h)
                  have h2V : ∀ u ∈ atomVars ((coding numbers X M).tree (exprTerm xs')) ++ atomVars ((coding numbers X M).tree t2'), u ∈ Pool := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · change u ∈ atomVars (exprT ((coding numbers X M).tree xs')) at h
                      rw [atomVars_expr] at h
                      exact hwaV u (by rw [ha1e_eq, atomVars_expr, atomsVars_cons, ← hxs'_eq]; exact List.mem_append_right _ h)
                    · exact hwcV u (by rw [hc1c_eq, atomVars_consCell, ← ht2'_eq]; exact List.mem_append_right _ h)
                  have hsz1 : derefSize bl hb ((coding numbers X M).tree x) + derefSize bl hb ((coding numbers X M).tree h2) < taskSize bl hb (.inl (a0, c0)) := by
                    rw [hszW, ha1e_eq, hc1c_eq, ← hx_eq, ← hh2_eq, derefSize_consCell, derefSize_expr, derefListSize_cons]; omega
                  have hsz2 : derefSize bl hb ((coding numbers X M).tree (exprTerm xs')) + derefSize bl hb ((coding numbers X M).tree t2') < taskSize bl hb (.inl (a0, c0)) := by
                    change derefSize bl hb (exprT ((coding numbers X M).tree xs')) + derefSize bl hb ((coding numbers X M).tree t2') < _
                    rw [hszW, ha1e_eq, hc1c_eq, ← hxs'_eq, ← ht2'_eq, derefSize_consCell, derefSize_expr, derefSize_expr, derefListSize_cons]
                    omega
                  have hxs'_wf' : WFAtoms bv ((coding numbers X M).tree xs') := hxs'_eq.symm ▸ hxs'_wf
                  obtain ⟨mb1, out, hd1, hd2, hout_eq⟩ := hstep x h2 (exprTerm xs') t2'
                    (hx_eq.symm ▸ hx_wf) (hh2_eq.symm ▸ hh2_wf) (.expr hxs'_wf')
                    (ht2'_eq.symm ▸ ht2'_wf) h1V h2V hsz1 hsz2
                  refine ⟨out, ?_, (G.g3 hs).unifyByKindExprCons (aConsTerm x xs') h2 t2' b out
                    ((G.g4 hs).unifyExprConsCons x xs' h2 t2' b mb1 out hd1 hd2)⟩
                  rw [hout_eq, ha1e_eq, hc1c_eq, ← hx_eq, ← hxs'_eq, ← hh2_eq, ← ht2'_eq]
                  cases hu : unifyVal bv bl hb ((coding numbers X M).tree x) ((coding numbers X M).tree h2) with
                  | none => rw [unifyThenVal_none hb hu, unifyVal_expr_cons_cons_none hb hu]
                  | some bl1 => rw [unifyThenVal_some hb hu, unifyVal_expr_cons_cons_some hb hu]; rfl
          | same =>
              have ht12 : t1 = t2 ∧ t1 ≠ .var := by cases t1 <;> cases t2 <;> simp [pairKindOf] at hpk_val ⊢
              obtain ⟨rfl, hnv1⟩ := ht12
              cases t1 with
              | var => exact (hnv1 rfl).elim
              | lit => exact (ht1_nlit rfl).elim
              | sym =>
                  obtain ⟨n10, hn10⟩ := atomTagOf_eq_sym ht1_eq
                  obtain ⟨n20, hn20⟩ := atomTagOf_eq_sym ht2_eq
                  obtain ⟨n1, rfl, hn1⟩ := unpack_sym X M hn10; obtain ⟨n2, rfl, hn2⟩ := unpack_sym X M hn20
                  by_cases he : n1 = n2
                  · subst he
                    exact ⟨mbSomeTerm b, by
                        rw [hn10, ← hn1, unifyVal_sym_sym]
                        split
                        · change mbSomeT ((coding numbers X M).tree b) = _; rw [hbl]; rfl
                        · rename_i h; exact (h rfl).elim,
                      (G.g3 hs).unifyByKindSame _ _ b _ ((G.g4 hs).unifySameSymEq n1 b)⟩
                  · have hne : n10 ≠ n20 := fun h => he ((coding numbers X M).tree_injective (hn1.trans (h.trans hn2.symm)))
                    exact ⟨mbNoneTerm, by
                        rw [hn10, hn20, unifyVal_sym_sym]
                        split
                        · rename_i h; exact (hne h).elim
                        · rfl,
                      (G.g3 hs).unifyByKindSame _ _ b _ ((G.g4 hs).unifySameSymNeq n1 n2 b (G.apart he))⟩
              | val =>
                  obtain ⟨k10, hk10⟩ := atomTagOf_eq_val ht1_eq
                  obtain ⟨k20, hk20⟩ := atomTagOf_eq_val ht2_eq
                  obtain ⟨k1, rfl, hk1⟩ := unpack_val X M hk10; obtain ⟨k2, rfl, hk2⟩ := unpack_val X M hk20
                  by_cases he : k1 = k2
                  · subst he
                    exact ⟨mbSomeTerm b, by
                        rw [hk10, ← hk1, unifyVal_val_val]
                        split
                        · change mbSomeT ((coding numbers X M).tree b) = _; rw [hbl]; rfl
                        · rename_i h; exact (h rfl).elim,
                      (G.g3 hs).unifyByKindSame _ _ b _ ((G.g4 hs).unifySameValEq k1 b)⟩
                  · have hne : k10 ≠ k20 := fun h => he ((coding numbers X M).tree_injective (hk1.trans (h.trans hk2.symm)))
                    exact ⟨mbNoneTerm, by
                        rw [hk10, hk20, unifyVal_val_val]
                        split
                        · rename_i h; exact (hne h).elim
                        · rfl,
                      (G.g3 hs).unifyByKindSame _ _ b _ ((G.g4 hs).unifySameValNeq k1 k2 b (G.apart he))⟩
              | binder =>
                  obtain ⟨k1, hk1_eq, hbv1⟩ := atomTagOf_eq_binder ht1_eq
                  obtain ⟨k2, hk2_eq, hbv2⟩ := atomTagOf_eq_binder ht2_eq
                  obtain ⟨x1, rfl, hx1⟩ := exists_var_of_tree_idx X M hk1_eq
                  obtain ⟨x2, rfl, hx2⟩ := exists_var_of_tree_idx X M hk2_eq
                  have hbx1 : D ⟨Γ, hs, binderVarJ (.var x1)⟩ := G.hyp (mem_binderVar_of_bvOf X M (hx1 ▸ hbv1))
                  have hbx2 : D ⟨Γ, hs, binderVarJ (.var x2)⟩ := G.hyp (mem_binderVar_of_bvOf X M (hx2 ▸ hbv2))
                  by_cases he : x1 = x2
                  · subst he
                    exact ⟨mbSomeTerm b, by
                        rw [hk1_eq, unifyVal_binder_binder bl hb hbv1 hbv1]
                        split
                        · change mbSomeT ((coding numbers X M).tree b) = _; rw [hbl]; rfl
                        · rename_i h; exact (h rfl).elim,
                      (G.g3 hs).unifyByKindSame _ _ b _ ((G.g4 hs).unifySameBinderEq (.var x1) b hbx1)⟩
                  · have hne : k1 ≠ k2 := fun h => by
                      have := (coding numbers X M).tree_injective (hk1_eq.trans ((congrArg SignatureIndexedABT.Term.idx h).trans hk2_eq.symm))
                      cases this; exact he rfl
                    exact ⟨mbNoneTerm, by
                        rw [hk1_eq, hk2_eq, unifyVal_binder_binder bl hb hbv1 hbv2]
                        split
                        · rename_i h; exact (hne h).elim
                        · rfl,
                      (G.g3 hs).unifyByKindSame _ _ b _ ((G.g4 hs).unifySameBinderNeq (.var x1) (.var x2) b hbx1 hbx2 (G.apart (fun h => by cases h; exact he rfl)))⟩
              | expr =>
                  obtain ⟨xs0, ha1e_eq⟩ := atomTagOf_eq_expr ht1_eq
                  obtain ⟨ys0, hc1e_eq⟩ := atomTagOf_eq_expr ht2_eq
                  obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M ha1e_eq
                  obtain ⟨ys, rfl, hys_eq⟩ := unpack_expr X M hc1e_eq
                  rw [ha1e_eq] at ha1_wf; rw [hc1e_eq] at hc1_wf
                  cases ha1_wf with | expr hxs_wf =>
                  cases hc1_wf with | expr hys_wf =>
                  have hxyV : ∀ u ∈ atomsVars xs0 ++ atomsVars ys0, u ∈ Pool := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · exact hwaV u (by rw [ha1e_eq, atomVars_expr]; exact h)
                    · exact hwcV u (by rw [hc1e_eq, atomVars_expr]; exact h)
                  have hsz : derefListSize bl hb xs0 + derefListSize bl hb ys0 < taskSize bl hb (.inl (a0, c0)) := by
                    rw [hszW, ha1e_eq, hc1e_eq, derefSize_expr, derefSize_expr]; omega
                  obtain ⟨out, hout_eq, hd⟩ := ih ⟨bl, hb, hblV, .inr (xs0, ys0), hxyV⟩ (Prod.Lex.right _ hsz) hwfB hbl xs ys hxs_eq hys_eq hxs_wf hys_wf
                  exact ⟨out, by rw [ha1e_eq, hc1e_eq, unifyVal_expr_expr]; exact hout_eq,
                    (G.g3 hs).unifyByKindSame _ _ b out ((G.g4 hs).unifySameExpr xs ys b out hd)⟩
              | cons =>
                  obtain ⟨h10, t10, ha1c_eq⟩ := atomTagOf_eq_cons ht1_eq
                  obtain ⟨h20, t20, hc1c_eq⟩ := atomTagOf_eq_cons ht2_eq
                  obtain ⟨h1, t1', rfl, hh1_eq, ht1'_eq⟩ := unpack_consCell X M ha1c_eq
                  obtain ⟨h2, t2', rfl, hh2_eq, ht2'_eq⟩ := unpack_consCell X M hc1c_eq
                  rw [ha1c_eq] at ha1_wf; rw [hc1c_eq] at hc1_wf
                  cases ha1_wf with | consCell hh1_wf ht1'_wf =>
                  cases hc1_wf with | consCell hh2_wf ht2'_wf =>
                  have h1V : ∀ u ∈ atomVars ((coding numbers X M).tree h1) ++ atomVars ((coding numbers X M).tree h2), u ∈ Pool := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · exact hwaV u (by rw [ha1c_eq, atomVars_consCell, ← hh1_eq]; exact List.mem_append_left _ h)
                    · exact hwcV u (by rw [hc1c_eq, atomVars_consCell, ← hh2_eq]; exact List.mem_append_left _ h)
                  have h2V : ∀ u ∈ atomVars ((coding numbers X M).tree t1') ++ atomVars ((coding numbers X M).tree t2'), u ∈ Pool := fun u hu => by
                    rcases List.mem_append.mp hu with h | h
                    · exact hwaV u (by rw [ha1c_eq, atomVars_consCell, ← ht1'_eq]; exact List.mem_append_right _ h)
                    · exact hwcV u (by rw [hc1c_eq, atomVars_consCell, ← ht2'_eq]; exact List.mem_append_right _ h)
                  have hsz1 : derefSize bl hb ((coding numbers X M).tree h1) + derefSize bl hb ((coding numbers X M).tree h2) < taskSize bl hb (.inl (a0, c0)) := by
                    rw [hszW, ha1c_eq, hc1c_eq, ← hh1_eq, ← hh2_eq, derefSize_consCell, derefSize_consCell]; omega
                  have hsz2 : derefSize bl hb ((coding numbers X M).tree t1') + derefSize bl hb ((coding numbers X M).tree t2') < taskSize bl hb (.inl (a0, c0)) := by
                    rw [hszW, ha1c_eq, hc1c_eq, ← ht1'_eq, ← ht2'_eq, derefSize_consCell, derefSize_consCell]; omega
                  obtain ⟨mb1, out, hd1, hd2, hout_eq⟩ := hstep h1 h2 t1' t2'
                    (hh1_eq.symm ▸ hh1_wf) (hh2_eq.symm ▸ hh2_wf) (ht1'_eq.symm ▸ ht1'_wf) (ht2'_eq.symm ▸ ht2'_wf)
                    h1V h2V hsz1 hsz2
                  refine ⟨out, ?_, (G.g3 hs).unifyByKindSame _ _ b out ((G.g4 hs).unifySameCons h1 t1' h2 t2' b mb1 out hd1 hd2)⟩
                  rw [hout_eq, ha1c_eq, hc1c_eq, ← hh1_eq, ← ht1'_eq, ← hh2_eq, ← ht2'_eq]
                  cases hu : unifyVal bv bl hb ((coding numbers X M).tree h1) ((coding numbers X M).tree h2) with
                  | none => rw [unifyThenVal_none hb hu, unifyVal_cons_cons_none hb hu]
                  | some bl1 => rw [unifyThenVal_some hb hu, unifyVal_cons_cons_some hb hu]

theorem closed_unify {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a c : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hc : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree c)) :
    ∃ mb : T B Γ maybeBindingsTy,
      (coding numbers X M).tree mb = encodeMaybeBindingsT (unifyVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree a) ((coding numbers X M).tree c)) ∧
      D ⟨Γ, hs, unifyJ a c b mb⟩ :=
  closed_unify_aux X M G hclean (unifyPool bl (.inl ((coding numbers X M).tree a, (coding numbers X M).tree c)))
    ⟨bl, hb, fun _ h => List.mem_append_left _ h, .inl (_, _), fun _ h => List.mem_append_right _ h⟩
    hwfB hbl a c rfl rfl ha hc

theorem closed_unifyList {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {xs ys : T B Γ atomsTy}
    (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs))
    (hys : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree ys)) :
    ∃ mb : T B Γ maybeBindingsTy,
      (coding numbers X M).tree mb = encodeMaybeBindingsT (unifyListVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree xs) ((coding numbers X M).tree ys)) ∧
      D ⟨Γ, hs, unifyListJ xs ys b mb⟩ :=
  closed_unify_aux X M G hclean (unifyPool bl (.inr ((coding numbers X M).tree xs, (coding numbers X M).tree ys)))
    ⟨bl, hb, fun _ h => List.mem_append_left _ h, .inr (_, _), fun _ h => List.mem_append_right _ h⟩
    hwfB hbl xs ys rfl rfl hxs hys

theorem closed_mkCons {hs : Facts Judged B Γ} (h : T B Γ atomTy) {t : T B Γ atomTy}
    (ht : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree t)) :
    ∃ out : T B Γ atomTy,
      (coding numbers X M).tree out = mkConsT ((coding numbers X M).tree h) ((coding numbers X M).tree t) ∧
      D ⟨Γ, hs, mkConsJ h t out⟩ := by
  cases hv : viewRawAtom ((coding numbers X M).tree t) with
  | expr ts0 =>
      have hteq := viewRawAtom_eq_expr hv
      obtain ⟨ts, rfl, hts⟩ := unpack_expr X M hteq
      exact ⟨exprTerm (aConsTerm h ts), by rw [hteq, mkConsT_expr, ← hts]; rfl, (G.g5 hs).mkConsExpr h ts⟩
  | _ =>
      have hne : ∀ xs, (coding numbers X M).tree t ≠ exprT xs := fun xs heq => by rw [heq] at hv; cases hv
      exact ⟨consCellTerm h t, by rw [mkConsT_of_ne_expr hne]; rfl,
        (G.g5 hs).mkConsOther h t (closed_nonExpr X M G ht hne)⟩

mutual
theorem closed_derefAtom_with {hs : Facts Judged B Γ} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl) {b : T B Γ bindingsTy} :
    ∀ {at0 : Tree}, WFAtom (bvOf (codeFacts X M hs)) at0 →
      ∀ {a : T B Γ atomTy}, (coding numbers X M).tree a = at0 →
      (∀ (v : T B Γ varTy), (coding numbers X M).tree v ∈ atomVars at0 →
        ∃ out : T B Γ atomTy,
          (coding numbers X M).tree out = derefVarFn bl hb ((coding numbers X M).tree v) ∧
          D ⟨Γ, hs, derefAtomJ b (varTerm v) out⟩) →
      ∃ out : T B Γ atomTy,
        (coding numbers X M).tree out = derefAtomVal bl hb at0 ∧
        D ⟨Γ, hs, derefAtomJ b a out⟩
  | _, .sym n0, _, hat, _ => by
      obtain ⟨n, rfl, hn⟩ := unpack_sym X M hat
      exact ⟨symTerm n, by rw [derefAtomVal_sym, ← hn]; rfl, (G.g5 hs).derefSym b n⟩
  | _, .val k0, _, hat, _ => by
      obtain ⟨k, rfl, hk⟩ := unpack_val X M hat
      exact ⟨valTerm k, by rw [derefAtomVal_val, ← hk]; rfl, (G.g5 hs).derefVal b k⟩
  | _, .binder hk, _, hat, _ => by
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hat
      exact ⟨.var x, by rw [derefAtomVal_idx, ← hx]; rfl,
        (G.g5 hs).derefBinder b (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))⟩
  | _, .var v0, _, hat, hv_ok => by
      obtain ⟨v, rfl, hv⟩ := unpack_var X M hat
      obtain ⟨out, hout, hder⟩ := hv_ok v (by rw [atomVars_var, hv]; exact List.mem_cons_self)
      exact ⟨out, by rw [← hv, derefAtomVal, derefAtomWith_var]; exact hout, hder⟩
  | _, .aLit ha', _, hat, hv_ok => by
      obtain ⟨u, rfl, hu⟩ := unpack_aLit X M hat
      obtain ⟨out, hout, hder⟩ := closed_derefAtom_with hb hwfB ha' hu fun v vm =>
        hv_ok v (by rw [atomVars_aLit]; exact vm)
      exact ⟨out, by rw [derefAtomVal_aLit]; exact hout, (G.g5 hs).derefLit b u out hder⟩
  | _, .consCell hh ht, _, hat, hv_ok => by
      obtain ⟨h1, t1, rfl, hh_eq, ht_eq⟩ := unpack_consCell X M hat
      obtain ⟨h2, hh2, hdh⟩ := closed_derefAtom_with hb hwfB hh hh_eq fun v vm =>
        hv_ok v (by rw [atomVars_consCell]; exact List.mem_append_left _ vm)
      obtain ⟨t2, ht2, hdt⟩ := closed_derefAtom_with hb hwfB ht ht_eq fun v vm =>
        hv_ok v (by rw [atomVars_consCell]; exact List.mem_append_right _ vm)
      have ht2_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree t2) := by
        rw [ht2]; exact derefAtomVal_wfAtom hb hwfB ht
      obtain ⟨out, hout, hmk⟩ := closed_mkCons X M G h2 ht2_wf
      exact ⟨out, by rw [derefAtomVal_consCell, ← hh2, ← ht2]; exact hout,
        (G.g5 hs).derefCons b h1 t1 h2 t2 out hdh hdt hmk⟩
  | _, .expr hxs, _, hat, hv_ok => by
      obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M hat
      obtain ⟨ys, hys, hder⟩ := closed_derefAtoms_with hb hwfB hxs hxs_eq fun v vm =>
        hv_ok v (by rw [atomVars_expr]; exact vm)
      exact ⟨exprTerm ys, by rw [derefAtomVal_expr, ← hys]; rfl, (G.g5 hs).derefExpr b xs ys hder⟩

theorem closed_derefAtoms_with {hs : Facts Judged B Γ} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl) {b : T B Γ bindingsTy} :
    ∀ {xs0 : Tree}, WFAtoms (bvOf (codeFacts X M hs)) xs0 →
      ∀ {xs : T B Γ atomsTy}, (coding numbers X M).tree xs = xs0 →
      (∀ (v : T B Γ varTy), (coding numbers X M).tree v ∈ atomsVars xs0 →
        ∃ out : T B Γ atomTy,
          (coding numbers X M).tree out = derefVarFn bl hb ((coding numbers X M).tree v) ∧
          D ⟨Γ, hs, derefAtomJ b (varTerm v) out⟩) →
      ∃ ys : T B Γ atomsTy,
        (coding numbers X M).tree ys = derefAtomsVal bl hb xs0 ∧
        D ⟨Γ, hs, derefAtomsJ b xs ys⟩
  | _, .nil, _, hxs_eq, _ => by
      obtain rfl := unpack_aNil X M hxs_eq
      exact ⟨aNilTerm, by rw [derefAtomsVal_nil]; rfl, (G.g5 hs).derefAtomsNil b⟩
  | _, .cons hx hxs', _, hxs_eq, hv_ok => by
      obtain ⟨x, xs', rfl, hx_eq, hxs'_eq⟩ := unpack_aCons X M hxs_eq
      obtain ⟨y, hy, hdx⟩ := closed_derefAtom_with hb hwfB hx hx_eq fun v vm =>
        hv_ok v (by rw [atomsVars_cons]; exact List.mem_append_left _ vm)
      obtain ⟨ys, hys, hdxs⟩ := closed_derefAtoms_with hb hwfB hxs' hxs'_eq fun v vm =>
        hv_ok v (by rw [atomsVars_cons]; exact List.mem_append_right _ vm)
      exact ⟨aConsTerm y ys, by rw [derefAtomsVal_cons, ← hy, ← hys]; rfl,
        (G.g5 hs).derefAtomsCons b x xs' y ys hdx hdxs⟩
end

theorem closed_derefVar_all {hs : Facts Judged B Γ} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl) :
    ∀ (v0 : Tree) (v : T B Γ varTy), (coding numbers X M).tree v = v0 →
      ∃ out : T B Γ atomTy,
        (coding numbers X M).tree out = derefVarFn bl hb v0 ∧
        D ⟨Γ, hs, derefAtomJ b (varTerm v) out⟩ := by
  intro v0
  induction v0 using hb.induction with
  | h v0 ih =>
      intro v hv
      rcases closed_lookupVar_typed X M G bl hbl v with ⟨hnone, hlu⟩ | ⟨a', hsome, hlu⟩
      · rw [hv] at hnone
        exact ⟨varTerm v, by
            change varT ((coding numbers X M).tree v) = derefVarFn bl hb v0
            rw [hv]
            have h0 := derefAtomVal_var_none hb hnone
            simp only [derefAtomVal, derefAtomWith_var] at h0
            exact h0.symm,
          (G.g5 hs).derefVar b v luNoneTerm (varTerm v) hlu ((G.g5 hs).derefLookupNone b v)⟩
      · rw [hv] at hsome
        have ha'_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a') :=
          lookupList_wfAtom hwfB hsome
        obtain ⟨out, hout, hd⟩ := closed_derefAtom_with X M G hb hwfB ha'_wf rfl
          fun w hw => ih ((coding numbers X M).tree w) ⟨_, hsome, hw⟩ w rfl
        exact ⟨out, by
            have hvs := derefAtomVal_var_some hb hsome
            simpa [derefAtomVal] using hout.trans hvs.symm,
          (G.g5 hs).derefVar b v (luSomeTerm a') out hlu ((G.g5 hs).derefLookupSome a' b v out hd)⟩

theorem closed_derefAtom {hs : Facts Judged B Γ} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃ out : T B Γ atomTy,
      (coding numbers X M).tree out = derefAtomVal bl hb ((coding numbers X M).tree a) ∧
      D ⟨Γ, hs, derefAtomJ b a out⟩ :=
  closed_derefAtom_with X M G hb hwfB ha rfl fun w _ => closed_derefVar_all X M G hb hwfB hbl _ w rfl

theorem closed_derefAtoms {hs : Facts Judged B Γ} {bl : List (Tree × Tree)} (hb : Acyclic bl)
    (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {xs : T B Γ atomsTy} (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs)) :
    ∃ ys : T B Γ atomsTy,
      (coding numbers X M).tree ys = derefAtomsVal bl hb ((coding numbers X M).tree xs) ∧
      D ⟨Γ, hs, derefAtomsJ b xs ys⟩ :=
  closed_derefAtoms_with X M G hb hwfB hxs rfl fun w _ => closed_derefVar_all X M G hb hwfB hbl _ w rfl

theorem closed_derefBody {bv : Nat → Bool} {bd0 : Tree} (hbd : WFBody bv bd0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      {bl : List (Tree × Tree)} (hb : Acyclic bl) (_hwfB : WFBindings bv bl)
      {b : T B Γ bindingsTy} (_hbl : (coding numbers X M).tree b = encodeBindingsT bl)
      {bd : T B Γ bodyTy} (_hbd_eq : (coding numbers X M).tree bd = bd0),
      ∃ out : T B Γ bodyTy,
        (coding numbers X M).tree out = derefBodyVal bl hb bd0 ∧
        D ⟨Γ, hs, derefBodyJ b bd out⟩ := by
  induction hbd with
  | body ha =>
      intro Γ hs hbv bl hb hwfB b hbl bd hbd_eq
      subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_body X M hbd_eq
      obtain ⟨a2, ha2_eq, hda⟩ := closed_derefAtom X M G hb hwfB hbl (ha_eq.symm ▸ ha)
      exact ⟨bodyTerm a2, by rw [derefBodyVal_body, ← ha_eq, ← ha2_eq]; rfl,
        (G.g5 hs).derefBodyAtom b a a2 hda⟩
  | bodyFresh _ ih =>
      intro Γ hs hbv bl hb hwfB b hbl bd hbd_eq
      subst hbv
      obtain ⟨f, rfl, hf_eq⟩ := unpack_bodyFresh X M hbd_eq
      have hbv1 : liftBV 1 (bvOf (codeFacts X M hs)) = bvOf (codeFacts X M (weakenFacts [varTy] hs)) := by
        rw [code_weaken_facts X M [varTy] hs, List.length_singleton, bvOf_lift_fun]
      have hbl1 : (coding numbers X M).tree (weaken1 (t := varTy) b) = encodeBindingsT (liftBindings 1 bl) := by
        rw [tree_weaken1, hbl, encodeBindingsT_lift]
      obtain ⟨f2, hf2_eq, hdf⟩ := ih hbv1 (acyclic_lift 1 hb) (wfBindings_lift 1 hwfB) hbl1 hf_eq
      exact ⟨bodyFreshTerm f2, by rw [derefBodyVal_fresh, ← hf2_eq]; rfl,
        (G.g5 hs).derefBodyFresh b f f2 hdf⟩

theorem closed_derefClause {bv : Nat → Bool} {cl0 : Tree} (hcl : WFClause bv cl0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      {bl : List (Tree × Tree)} (hb : Acyclic bl) (_hwfB : WFBindings bv bl)
      {b : T B Γ bindingsTy} (_hbl : (coding numbers X M).tree b = encodeBindingsT bl)
      {cl : T B Γ clauseTy} (_hcl_eq : (coding numbers X M).tree cl = cl0),
      ∃ out : T B Γ clauseTy,
        (coding numbers X M).tree out = derefClauseVal bl hb cl0 ∧
        D ⟨Γ, hs, derefClauseJ b cl out⟩ := by
  induction hcl with
  | rule hp hr =>
      intro Γ hs hbv bl hb hwfB b hbl cl hcl_eq
      subst hbv
      obtain ⟨p, r, rfl, hp_eq, hr_eq⟩ := unpack_rule X M hcl_eq
      obtain ⟨p2, hp2_eq, hdp⟩ := closed_derefAtom X M G hb hwfB hbl (hp_eq.symm ▸ hp)
      obtain ⟨r2, hr2_eq, hdr⟩ := closed_derefBody X M G hr rfl hb hwfB hbl hr_eq
      exact ⟨ruleTerm p2 r2, by rw [derefClauseVal_rule, ← hp_eq, ← hp2_eq, ← hr2_eq]; rfl,
        (G.g5 hs).derefClauseRule b p p2 r r2 hdp hdr⟩
  | bind _ ih =>
      intro Γ hs hbv bl hb hwfB b hbl cl hcl_eq
      subst hbv
      obtain ⟨c, rfl, hc_eq⟩ := unpack_bind X M hcl_eq
      have hbv1 : shiftBV (bvOf (codeFacts X M hs)) =
          bvOf (codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs)) := by
        have hcf : codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs) =
            binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1) :=
          congrArg (binderVarT (.idx 0) :: ·) (code_weaken_facts X M [atomTy] hs)
        rw [hcf]; funext k; rw [bvOf_cons_binderVar0]
      have hbl1 : (coding numbers X M).tree (weaken1 (t := atomTy) b) = encodeBindingsT (liftBindings 1 bl) := by
        rw [tree_weaken1, hbl, encodeBindingsT_lift]
      obtain ⟨c2, hc2_eq, hdc⟩ := ih hbv1 (acyclic_lift 1 hb) (wfBindings_lift_shift hwfB) hbl1 hc_eq
      exact ⟨bindTerm c2, by rw [derefClauseVal_bind, ← hc2_eq]; rfl,
        (G.g5 hs).derefClauseBind b c c2 hdc⟩

theorem closed_derefConj {bv : Nat → Bool} {cj0 : Tree} (hcj : WFConj bv cj0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      {bl : List (Tree × Tree)} (hb : Acyclic bl) (_hwfB : WFBindings bv bl)
      {b : T B Γ bindingsTy} (_hbl : (coding numbers X M).tree b = encodeBindingsT bl)
      {cj : T B Γ conjClauseTy} (_hcj_eq : (coding numbers X M).tree cj = cj0),
      ∃ out : T B Γ conjClauseTy,
        (coding numbers X M).tree out = derefConjVal bl hb cj0 ∧
        D ⟨Γ, hs, derefConjJ b cj out⟩ := by
  induction hcj with
  | done ha =>
      intro Γ hs hbv bl hb hwfB b hbl cj hcj_eq
      subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_cDone X M hcj_eq
      obtain ⟨a2, ha2_eq, hda⟩ := closed_derefAtom X M G hb hwfB hbl (ha_eq.symm ▸ ha)
      exact ⟨cDoneTerm a2, by rw [derefConjVal_done, ← ha_eq, ← ha2_eq]; rfl,
        (G.g5 hs).derefConjDone b a a2 hda⟩
  | goal hp _ ih =>
      intro Γ hs hbv bl hb hwfB b hbl cj hcj_eq
      subst hbv
      obtain ⟨p, rest, rfl, hp_eq, hrest_eq⟩ := unpack_cGoal X M hcj_eq
      obtain ⟨p2, hp2_eq, hdp⟩ := closed_derefAtom X M G hb hwfB hbl (hp_eq.symm ▸ hp)
      obtain ⟨rest2, hrest2_eq, hdrest⟩ := ih rfl hb hwfB hbl hrest_eq
      exact ⟨cGoalTerm p2 rest2, by rw [derefConjVal_goal, ← hp_eq, ← hp2_eq, ← hrest2_eq]; rfl,
        (G.g5 hs).derefConjGoal b p p2 rest rest2 hdp hdrest⟩
  | bind _ ih =>
      intro Γ hs hbv bl hb hwfB b hbl cj hcj_eq
      subst hbv
      obtain ⟨c, rfl, hc_eq⟩ := unpack_cBind X M hcj_eq
      have hbv1 : shiftBV (bvOf (codeFacts X M hs)) =
          bvOf (codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs)) := by
        have hcf : codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs) =
            binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1) :=
          congrArg (binderVarT (.idx 0) :: ·) (code_weaken_facts X M [atomTy] hs)
        rw [hcf]; funext k; rw [bvOf_cons_binderVar0]
      have hbl1 : (coding numbers X M).tree (weaken1 (t := atomTy) b) = encodeBindingsT (liftBindings 1 bl) := by
        rw [tree_weaken1, hbl, encodeBindingsT_lift]
      obtain ⟨c2, hc2_eq, hdc⟩ := ih hbv1 (acyclic_lift 1 hb) (wfBindings_lift_shift hwfB) hbl1 hc_eq
      exact ⟨cBindTerm c2, by rw [derefConjVal_bind, ← hc2_eq]; rfl,
        (G.g5 hs).derefConjBind b c c2 hdc⟩

theorem closed_wrapVal {hs : Facts Judged B Γ} {a : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃ out : T B Γ atomTy,
      (coding numbers X M).tree out = wrapValT ((coding numbers X M).tree a) ∧
      D ⟨Γ, hs, wrapValJ a out⟩ := by
  generalize hat : (coding numbers X M).tree a = at0 at ha
  cases ha with
  | sym n0 =>
      obtain ⟨n, rfl, hn⟩ := unpack_sym X M hat
      exact ⟨aLitTerm (symTerm n), by rw [← hn]; rfl, (G.g6 hs).wrapValSym n⟩
  | var v0 =>
      obtain ⟨v, rfl, hv⟩ := unpack_var X M hat
      exact ⟨varTerm v, by rw [← hv]; rfl, (G.g6 hs).wrapValVar v⟩
  | val k0 =>
      obtain ⟨k, rfl, hk⟩ := unpack_val X M hat
      exact ⟨valTerm k, by rw [← hk]; rfl, (G.g6 hs).wrapValVal k⟩
  | expr hxs =>
      obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M hat
      cases hxs with
      | nil =>
          obtain rfl := unpack_aNil X M hxs_eq
          exact ⟨exprTerm aNilTerm, rfl, (G.g6 hs).wrapValExprNil⟩
      | cons _ _ =>
          obtain ⟨x, xs', rfl, hx, hxs'⟩ := unpack_aCons X M hxs_eq
          exact ⟨aLitTerm (exprTerm (aConsTerm x xs')), by rw [← hx, ← hxs']; rfl,
            (G.g6 hs).wrapValExprCons x xs'⟩
  | consCell _ _ =>
      obtain ⟨h1, t1, rfl, hh, ht⟩ := unpack_consCell X M hat
      exact ⟨aLitTerm (consCellTerm h1 t1), by rw [← hh, ← ht]; rfl, (G.g6 hs).wrapValCons h1 t1⟩
  | aLit _ =>
      obtain ⟨u, rfl, hu⟩ := unpack_aLit X M hat
      exact ⟨aLitTerm u, by rw [← hu]; rfl, (G.g6 hs).wrapValLit u⟩
  | binder hk =>
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hat
      exact ⟨.var x, by rw [wrapValT_idx, ← hx]; rfl,
        (G.g6 hs).wrapValBinder (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))⟩

theorem closed_stripLitTop {hs : Facts Judged B Γ} {a : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃ out : T B Γ atomTy,
      (coding numbers X M).tree out = stripLitTopT ((coding numbers X M).tree a) ∧
      D ⟨Γ, hs, stripLitTopJ a out⟩ := by
  generalize hat : (coding numbers X M).tree a = at0 at ha
  cases ha with
  | aLit _ =>
      obtain ⟨u, rfl, hu⟩ := unpack_aLit X M hat
      exact ⟨u, by rw [← hu]; rfl, (G.g6 hs).stripLitTopLit u⟩
  | binder hk =>
      have ha' : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a) := by
        rw [hat]; exact .binder hk
      obtain ⟨t, ht_eq, htag⟩ := closed_atomTag X M G ha'
      have hne_lit : t ≠ .lit := by
        intro he; subst he
        rw [hat] at ht_eq
        simp only [atomTagOf, viewAtom, hk, ite_true] at ht_eq
        cases ht_eq
      have hne_term : atomTagTerm t ≠ (tgLitTerm : T B Γ atomTagTy) := fun h => by
        have := congrArg (coding numbers X M).tree h
        rw [tree_atomTagTerm] at this
        exact hne_lit (atomTagT_injective (a₂ := .lit) this)
      have hstrip : stripLitTopT ((coding numbers X M).tree a) = (coding numbers X M).tree a :=
        stripLitTopT_of_ne_aLit (atomTagOf_ne_lit_of_some ht_eq hne_lit)
      exact ⟨a, by rw [← hat, hstrip], (G.g6 hs).stripLitTopOther a (atomTagTerm t) htag (G.apart hne_term)⟩
  | _ =>
      have ha' : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a) := by
        rw [hat]; first | exact .sym _ | exact .var _ | exact .val _ | exact .expr ‹_› | exact .consCell ‹_› ‹_›
      obtain ⟨t, ht_eq, htag⟩ := closed_atomTag X M G ha'
      have hne_lit : t ≠ .lit := by
        intro he; subst he
        rw [hat] at ht_eq
        simp only [atomTagOf, viewAtom] at ht_eq
        cases ht_eq
      have hne_term : atomTagTerm t ≠ (tgLitTerm : T B Γ atomTagTy) := fun h => by
        have := congrArg (coding numbers X M).tree h
        rw [tree_atomTagTerm] at this
        exact hne_lit (atomTagT_injective (a₂ := .lit) this)
      have hstrip : stripLitTopT ((coding numbers X M).tree a) = (coding numbers X M).tree a :=
        stripLitTopT_of_ne_aLit (atomTagOf_ne_lit_of_some ht_eq hne_lit)
      exact ⟨a, by rw [← hat, hstrip], (G.g6 hs).stripLitTopOther a (atomTagTerm t) htag (G.apart hne_term)⟩

mutual
theorem closed_stripLit_aux {hs : Facts Judged B Γ} :
    ∀ {at0 : Tree}, WFAtom (bvOf (codeFacts X M hs)) at0 →
      ∀ {a : T B Γ atomTy}, (coding numbers X M).tree a = at0 →
      ∃ out : T B Γ atomTy,
        (coding numbers X M).tree out = stripLitT at0 ∧
        D ⟨Γ, hs, stripLitJ a out⟩
  | _, .sym n0, _, hat => by
      obtain ⟨n, rfl, hn⟩ := unpack_sym X M hat
      exact ⟨symTerm n, by rw [stripLitT_sym, ← hn]; rfl, (G.g6 hs).stripSym n⟩
  | _, .var v0, _, hat => by
      obtain ⟨v, rfl, hv⟩ := unpack_var X M hat
      exact ⟨varTerm v, by rw [stripLitT_var, ← hv]; rfl, (G.g6 hs).stripVar v⟩
  | _, .val k0, _, hat => by
      obtain ⟨k, rfl, hk⟩ := unpack_val X M hat
      exact ⟨valTerm k, by rw [stripLitT_val, ← hk]; rfl, (G.g6 hs).stripVal k⟩
  | _, .binder hk, _, hat => by
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hat
      exact ⟨.var x, by rw [stripLitT_idx, ← hx]; rfl,
        (G.g6 hs).stripBinder (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))⟩
  | _, .aLit ha', _, hat => by
      obtain ⟨u, rfl, hu⟩ := unpack_aLit X M hat
      obtain ⟨out, hout, hdu⟩ := closed_stripLit_aux ha' hu
      exact ⟨out, by rw [stripLitT_aLit]; exact hout, (G.g6 hs).stripLitWrap u out hdu⟩
  | _, .consCell hh ht, _, hat => by
      obtain ⟨h1, t1, rfl, hh_eq, ht_eq⟩ := unpack_consCell X M hat
      obtain ⟨h2, hh2, hdh⟩ := closed_stripLit_aux hh hh_eq
      obtain ⟨t2, ht2, hdt⟩ := closed_stripLit_aux ht ht_eq
      exact ⟨consCellTerm h2 t2, by rw [stripLitT_consCell, ← hh2, ← ht2]; rfl,
        (G.g6 hs).stripCons h1 t1 h2 t2 hdh hdt⟩
  | _, .expr hxs, _, hat => by
      obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M hat
      obtain ⟨ys, hys, hdxs⟩ := closed_stripLitAtoms_aux hxs hxs_eq
      exact ⟨exprTerm ys, by rw [stripLitT_expr, ← hys]; rfl, (G.g6 hs).stripExpr xs ys hdxs⟩

theorem closed_stripLitAtoms_aux {hs : Facts Judged B Γ} :
    ∀ {xs0 : Tree}, WFAtoms (bvOf (codeFacts X M hs)) xs0 →
      ∀ {xs : T B Γ atomsTy}, (coding numbers X M).tree xs = xs0 →
      ∃ ys : T B Γ atomsTy,
        (coding numbers X M).tree ys = stripLitAtomsT xs0 ∧
        D ⟨Γ, hs, stripLitAtomsJ xs ys⟩
  | _, .nil, _, hxs_eq => by
      obtain rfl := unpack_aNil X M hxs_eq
      exact ⟨aNilTerm, by rw [stripLitAtomsT_nil]; rfl, (G.g6 hs).stripAtomsNil⟩
  | _, .cons hx hxs', _, hxs_eq => by
      obtain ⟨x, xs', rfl, hx_eq, hxs'_eq⟩ := unpack_aCons X M hxs_eq
      obtain ⟨y, hy, hdx⟩ := closed_stripLit_aux hx hx_eq
      obtain ⟨ys, hys, hdxs⟩ := closed_stripLitAtoms_aux hxs' hxs'_eq
      exact ⟨aConsTerm y ys, by rw [stripLitAtomsT_cons, ← hy, ← hys]; rfl,
        (G.g6 hs).stripAtomsCons x xs' y ys hdx hdxs⟩
end

theorem closed_stripLit {hs : Facts Judged B Γ} {a : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃ out : T B Γ atomTy,
      (coding numbers X M).tree out = stripLitT ((coding numbers X M).tree a) ∧
      D ⟨Γ, hs, stripLitJ a out⟩ :=
  closed_stripLit_aux X M G ha rfl

theorem closed_stripLitAtoms {hs : Facts Judged B Γ} {xs : T B Γ atomsTy}
    (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs)) :
    ∃ ys : T B Γ atomsTy,
      (coding numbers X M).tree ys = stripLitAtomsT ((coding numbers X M).tree xs) ∧
      D ⟨Γ, hs, stripLitAtomsJ xs ys⟩ :=
  closed_stripLitAtoms_aux X M G hxs rfl

theorem closed_stripLitBody {bv : Nat → Bool} {bd0 : Tree} (hbd : WFBody bv bd0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      {bd : T B Γ bodyTy} (_hbd_eq : (coding numbers X M).tree bd = bd0),
      ∃ out : T B Γ bodyTy,
        (coding numbers X M).tree out = stripLitBodyT bd0 ∧
        D ⟨Γ, hs, stripLitBodyJ bd out⟩ := by
  induction hbd with
  | body ha =>
      intro Γ hs hbv bd hbd_eq; subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_body X M hbd_eq
      obtain ⟨a2, ha2, hda⟩ := closed_stripLit X M G (ha_eq.symm ▸ ha)
      exact ⟨bodyTerm a2, by rw [stripLitBodyT_body, ← ha_eq, ← ha2]; rfl, (G.g6 hs).stripBodyAtom a a2 hda⟩
  | bodyFresh _ ih =>
      intro Γ hs hbv bd hbd_eq
      subst hbv
      obtain ⟨f, rfl, hf_eq⟩ := unpack_bodyFresh X M hbd_eq
      have hbv1 : liftBV 1 (bvOf (codeFacts X M hs)) = bvOf (codeFacts X M (weakenFacts [varTy] hs)) := by
        rw [code_weaken_facts X M [varTy] hs, List.length_singleton, bvOf_lift_fun]
      obtain ⟨f2, hf2, hdf⟩ := ih hbv1 hf_eq
      exact ⟨bodyFreshTerm f2, by rw [stripLitBodyT_fresh, ← hf2]; rfl, (G.g6 hs).stripBodyFresh f f2 hdf⟩

theorem closed_stripLitClause {bv : Nat → Bool} {cl0 : Tree} (hcl : WFClause bv cl0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      {cl : T B Γ clauseTy} (_hcl_eq : (coding numbers X M).tree cl = cl0),
      ∃ out : T B Γ clauseTy,
        (coding numbers X M).tree out = stripLitClauseT cl0 ∧
        D ⟨Γ, hs, stripLitClauseJ cl out⟩ := by
  induction hcl with
  | rule hp hbd =>
      intro Γ hs hbv cl hcl_eq; subst hbv
      obtain ⟨p, bd, rfl, hp_eq, hbd_eq⟩ := unpack_rule X M hcl_eq
      obtain ⟨p2, hp2, hdp⟩ := closed_stripLit X M G (hp_eq.symm ▸ hp)
      obtain ⟨bd2, hbd2, hdbd⟩ := closed_stripLitBody X M G hbd rfl hbd_eq
      exact ⟨ruleTerm p2 bd2, by rw [stripLitClauseT_rule, ← hp_eq, ← hp2, ← hbd2]; rfl,
        (G.g6 hs).stripClauseRule p p2 bd bd2 hdp hdbd⟩
  | bind _ ih =>
      intro Γ hs hbv cl hcl_eq
      subst hbv
      obtain ⟨c, rfl, hc_eq⟩ := unpack_bind X M hcl_eq
      have hbv1 : shiftBV (bvOf (codeFacts X M hs)) =
          bvOf (codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs)) := by
        have hcf : codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs) =
            binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1) :=
          congrArg (binderVarT (.idx 0) :: ·) (code_weaken_facts X M [atomTy] hs)
        rw [hcf]; funext k; rw [bvOf_cons_binderVar0]
      obtain ⟨c2, hc2, hdc⟩ := ih hbv1 hc_eq
      exact ⟨bindTerm c2, by rw [stripLitClauseT_bind, ← hc2]; rfl, (G.g6 hs).stripClauseBind c c2 hdc⟩

theorem closed_stripLitConj {bv : Nat → Bool} {cj0 : Tree} (hcj : WFConj bv cj0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      {cj : T B Γ conjClauseTy} (_hcj_eq : (coding numbers X M).tree cj = cj0),
      ∃ out : T B Γ conjClauseTy,
        (coding numbers X M).tree out = stripLitConjT cj0 ∧
        D ⟨Γ, hs, stripLitConjJ cj out⟩ := by
  induction hcj with
  | done ha =>
      intro Γ hs hbv cj hcj_eq; subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_cDone X M hcj_eq
      obtain ⟨a2, ha2, hda⟩ := closed_stripLit X M G (ha_eq.symm ▸ ha)
      exact ⟨cDoneTerm a2, by rw [stripLitConjT_done, ← ha_eq, ← ha2]; rfl, (G.g6 hs).stripConjDone a a2 hda⟩
  | goal hp _ ih =>
      intro Γ hs hbv cj hcj_eq; subst hbv
      obtain ⟨p, rest, rfl, hp_eq, hrest_eq⟩ := unpack_cGoal X M hcj_eq
      obtain ⟨p2, hp2, hdp⟩ := closed_stripLit X M G (hp_eq.symm ▸ hp)
      obtain ⟨rest2, hrest2, hdrest⟩ := ih rfl hrest_eq
      exact ⟨cGoalTerm p2 rest2, by rw [stripLitConjT_goal, ← hp_eq, ← hp2, ← hrest2]; rfl,
        (G.g6 hs).stripConjGoal p p2 rest rest2 hdp hdrest⟩
  | bind _ ih =>
      intro Γ hs hbv cj hcj_eq
      subst hbv
      obtain ⟨c, rfl, hc_eq⟩ := unpack_cBind X M hcj_eq
      have hbv1 : shiftBV (bvOf (codeFacts X M hs)) =
          bvOf (codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs)) := by
        have hcf : codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs) =
            binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1) :=
          congrArg (binderVarT (.idx 0) :: ·) (code_weaken_facts X M [atomTy] hs)
        rw [hcf]; funext k; rw [bvOf_cons_binderVar0]
      obtain ⟨c2, hc2, hdc⟩ := ih hbv1 hc_eq
      exact ⟨cBindTerm c2, by rw [stripLitConjT_bind, ← hc2]; rfl, (G.g6 hs).stripConjBind c c2 hdc⟩

mutual
theorem closed_substVarAtom_aux {hs : Facts Judged B Γ} (z : T B Γ varTy) :
    ∀ {at0 : Tree}, WFAtom (bvOf (codeFacts X M hs)) at0 →
      ∀ {r : T B Γ atomTy}, WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r) →
      ∀ {a : T B Γ atomTy}, (coding numbers X M).tree a = at0 →
      ∃ out : T B Γ atomTy,
        (coding numbers X M).tree out = substVarAtomT ((coding numbers X M).tree z) ((coding numbers X M).tree r) at0 ∧
        D ⟨Γ, hs, substVarAtomJ z r a out⟩
  | _, .sym n0, r, _, _, hat => by
      obtain ⟨n, rfl, hn⟩ := unpack_sym X M hat
      exact ⟨symTerm n, by rw [substVarAtomT_sym, ← hn]; rfl, (G.g7 hs).substVarSym z r n⟩
  | _, .val k0, r, _, _, hat => by
      obtain ⟨k, rfl, hk⟩ := unpack_val X M hat
      exact ⟨valTerm k, by rw [substVarAtomT_val, ← hk]; rfl, (G.g7 hs).substVarVal z r k⟩
  | _, .binder hk, r, _, _, hat => by
      obtain ⟨x, rfl, hx⟩ := exists_var_of_tree_idx X M hat
      exact ⟨.var x, by rw [substVarAtomT_idx, ← hx]; rfl,
        (G.g7 hs).substVarBinder z r (.var x) (G.hyp (mem_binderVar_of_bvOf X M (hx ▸ hk)))⟩
  | _, .var w0, r, _, _, hat => by
      obtain ⟨w, rfl, hw⟩ := unpack_var X M hat
      by_cases hwz : w = z
      · subst hwz
        exact ⟨r, by rw [substVarAtomT_var, ← hw]; simp, (G.g7 hs).substVarHit w r⟩
      · have hne : w0 ≠ (coding numbers X M).tree z := fun h =>
          hwz ((coding numbers X M).tree_injective (hw.trans h))
        exact ⟨varTerm w, by rw [substVarAtomT_var]; simp only [hne, ite_false]; rw [← hw]; rfl,
          (G.g7 hs).substVarMiss z r w (G.apart hwz)⟩
  | _, .aLit ha', r, hr, _, hat => by
      obtain ⟨u, rfl, hu⟩ := unpack_aLit X M hat
      obtain ⟨r0, hr0_eq, hstrip⟩ := closed_stripLitTop X M G hr
      have hr0_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r0) := by
        rw [hr0_eq]; exact stripLitTopT_wfAtom hr
      obtain ⟨u2, hu2, hdu⟩ := closed_substVarAtom_aux z ha' hr0_wf hu
      exact ⟨aLitTerm u2, by rw [substVarAtomT_aLit, ← hr0_eq, ← hu2]; rfl,
        (G.g7 hs).substVarLit z r r0 u u2 hstrip hdu⟩
  | _, .consCell hh ht, r, hr, _, hat => by
      obtain ⟨h1, t1, rfl, hh_eq, ht_eq⟩ := unpack_consCell X M hat
      obtain ⟨h2, hh2, hdh⟩ := closed_substVarAtom_aux z hh hr hh_eq
      obtain ⟨t2, ht2, hdt⟩ := closed_substVarAtom_aux z ht hr ht_eq
      exact ⟨consCellTerm h2 t2, by rw [substVarAtomT_consCell, ← hh2, ← ht2]; rfl,
        (G.g7 hs).substVarCons z r h1 t1 h2 t2 hdh hdt⟩
  | _, .expr hxs, r, hr, _, hat => by
      obtain ⟨xs, rfl, hxs_eq⟩ := unpack_expr X M hat
      obtain ⟨ys, hys, hdxs⟩ := closed_substVarAtoms_aux z hxs hr hxs_eq
      exact ⟨exprTerm ys, by rw [substVarAtomT_expr, ← hys]; rfl,
        (G.g7 hs).substVarExpr z r xs ys hdxs⟩

theorem closed_substVarAtoms_aux {hs : Facts Judged B Γ} (z : T B Γ varTy) :
    ∀ {xs0 : Tree}, WFAtoms (bvOf (codeFacts X M hs)) xs0 →
      ∀ {r : T B Γ atomTy}, WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r) →
      ∀ {xs : T B Γ atomsTy}, (coding numbers X M).tree xs = xs0 →
      ∃ ys : T B Γ atomsTy,
        (coding numbers X M).tree ys = substVarAtomsT ((coding numbers X M).tree z) ((coding numbers X M).tree r) xs0 ∧
        D ⟨Γ, hs, substVarAtomsJ z r xs ys⟩
  | _, .nil, r, _, _, hxs_eq => by
      obtain rfl := unpack_aNil X M hxs_eq
      exact ⟨aNilTerm, by rw [substVarAtomsT_nil]; rfl, (G.g7 hs).substVarListNil z r⟩
  | _, .cons hx hxs', r, hr, _, hxs_eq => by
      obtain ⟨x, xs', rfl, hx_eq, hxs'_eq⟩ := unpack_aCons X M hxs_eq
      obtain ⟨y, hy, hdx⟩ := closed_substVarAtom_aux z hx hr hx_eq
      obtain ⟨ys, hys, hdxs⟩ := closed_substVarAtoms_aux z hxs' hr hxs'_eq
      exact ⟨aConsTerm y ys, by rw [substVarAtomsT_cons, ← hy, ← hys]; rfl,
        (G.g7 hs).substVarListCons z r x xs' y ys hdx hdxs⟩
end

theorem closed_substVarAtom {hs : Facts Judged B Γ} (z : T B Γ varTy)
    {r a : T B Γ atomTy}
    (hr : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r))
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃ out : T B Γ atomTy,
      (coding numbers X M).tree out = substVarAtomT ((coding numbers X M).tree z) ((coding numbers X M).tree r) ((coding numbers X M).tree a) ∧
      D ⟨Γ, hs, substVarAtomJ z r a out⟩ :=
  closed_substVarAtom_aux X M G z ha hr rfl

theorem closed_substVarAtoms {hs : Facts Judged B Γ} (z : T B Γ varTy)
    {r : T B Γ atomTy} {xs : T B Γ atomsTy}
    (hr : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r))
    (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs)) :
    ∃ ys : T B Γ atomsTy,
      (coding numbers X M).tree ys = substVarAtomsT ((coding numbers X M).tree z) ((coding numbers X M).tree r) ((coding numbers X M).tree xs) ∧
      D ⟨Γ, hs, substVarAtomsJ z r xs ys⟩ :=
  closed_substVarAtoms_aux X M G z hxs hr rfl

theorem closed_substVarBody {bv : Nat → Bool} {bd0 : Tree} (hbd : WFBody bv bd0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      (z : T B Γ varTy) {r : T B Γ atomTy} (_hr : WFAtom bv ((coding numbers X M).tree r))
      {bd : T B Γ bodyTy} (_hbd_eq : (coding numbers X M).tree bd = bd0),
      ∃ out : T B Γ bodyTy,
        (coding numbers X M).tree out = substVarBodyT ((coding numbers X M).tree z) ((coding numbers X M).tree r) bd0 ∧
        D ⟨Γ, hs, substVarBodyJ z r bd out⟩ := by
  induction hbd with
  | body ha =>
      intro Γ hs hbv z r hr bd hbd_eq; subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_body X M hbd_eq
      obtain ⟨a2, ha2, hda⟩ := closed_substVarAtom X M G z hr (ha_eq.symm ▸ ha)
      exact ⟨bodyTerm a2, by rw [substVarBodyT_body, ← ha_eq, ← ha2]; rfl, (G.g7 hs).substVarBodyAtom z r a a2 hda⟩
  | bodyFresh _ ih =>
      intro Γ hs hbv z r hr bd hbd_eq
      subst hbv
      obtain ⟨f, rfl, hf_eq⟩ := unpack_bodyFresh X M hbd_eq
      have hbv1 : liftBV 1 (bvOf (codeFacts X M hs)) = bvOf (codeFacts X M (weakenFacts [varTy] hs)) := by
        rw [code_weaken_facts X M [varTy] hs, List.length_singleton, bvOf_lift_fun]
      have hr1 : WFAtom (liftBV 1 (bvOf (codeFacts X M hs))) ((coding numbers X M).tree (weaken1 (t := varTy) r)) := by
        rw [tree_weaken1]; exact wfAtom_lift 1 hr
      obtain ⟨f2, hf2, hdf⟩ := ih hbv1 (weaken1 z) hr1 hf_eq
      rw [tree_weaken1, tree_weaken1] at hf2
      exact ⟨bodyFreshTerm f2, by rw [substVarBodyT_fresh, ← hf2]; rfl, (G.g7 hs).substVarBodyFresh z r f f2 hdf⟩

theorem closed_substVarClause {bv : Nat → Bool} {cl0 : Tree} (hcl : WFClause bv cl0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      (z : T B Γ varTy) {r : T B Γ atomTy} (_hr : WFAtom bv ((coding numbers X M).tree r))
      {cl : T B Γ clauseTy} (_hcl_eq : (coding numbers X M).tree cl = cl0),
      ∃ out : T B Γ clauseTy,
        (coding numbers X M).tree out = substVarClauseT ((coding numbers X M).tree z) ((coding numbers X M).tree r) cl0 ∧
        D ⟨Γ, hs, substVarClauseJ z r cl out⟩ := by
  induction hcl with
  | rule hp hbd =>
      intro Γ hs hbv z r hr cl hcl_eq; subst hbv
      obtain ⟨p, bd, rfl, hp_eq, hbd_eq⟩ := unpack_rule X M hcl_eq
      obtain ⟨p2, hp2, hdp⟩ := closed_substVarAtom X M G z hr (hp_eq.symm ▸ hp)
      obtain ⟨bd2, hbd2, hdbd⟩ := closed_substVarBody X M G hbd rfl z hr hbd_eq
      exact ⟨ruleTerm p2 bd2, by rw [substVarClauseT_rule, ← hp_eq, ← hp2, ← hbd2]; rfl,
        (G.g7 hs).substVarClauseRule z r p p2 bd bd2 hdp hdbd⟩
  | bind _ ih =>
      intro Γ hs hbv z r hr cl hcl_eq
      subst hbv
      obtain ⟨c, rfl, hc_eq⟩ := unpack_bind X M hcl_eq
      have hbv1 : shiftBV (bvOf (codeFacts X M hs)) =
          bvOf (codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs)) := by
        have hcf : codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs) =
            binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1) :=
          congrArg (binderVarT (.idx 0) :: ·) (code_weaken_facts X M [atomTy] hs)
        rw [hcf]; funext k; rw [bvOf_cons_binderVar0]
      have hr1 : WFAtom (shiftBV (bvOf (codeFacts X M hs))) ((coding numbers X M).tree (weaken1 (t := atomTy) r)) := by
        rw [tree_weaken1]; exact wfAtom_mono liftBV_one_le_shiftBV (wfAtom_lift 1 hr)
      obtain ⟨c2, hc2, hdc⟩ := ih hbv1 (weaken1 z) hr1 hc_eq
      rw [tree_weaken1, tree_weaken1] at hc2
      exact ⟨bindTerm c2, by rw [substVarClauseT_bind, ← hc2]; rfl, (G.g7 hs).substVarClauseBind z r c c2 hdc⟩

theorem closed_substVarConj {bv : Nat → Bool} {cj0 : Tree} (hcj : WFConj bv cj0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      (z : T B Γ varTy) {r : T B Γ atomTy} (_hr : WFAtom bv ((coding numbers X M).tree r))
      {cj : T B Γ conjClauseTy} (_hcj_eq : (coding numbers X M).tree cj = cj0),
      ∃ out : T B Γ conjClauseTy,
        (coding numbers X M).tree out = substVarConjT ((coding numbers X M).tree z) ((coding numbers X M).tree r) cj0 ∧
        D ⟨Γ, hs, substVarConjJ z r cj out⟩ := by
  induction hcj with
  | done ha =>
      intro Γ hs hbv z r hr cj hcj_eq; subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_cDone X M hcj_eq
      obtain ⟨a2, ha2, hda⟩ := closed_substVarAtom X M G z hr (ha_eq.symm ▸ ha)
      exact ⟨cDoneTerm a2, by rw [substVarConjT_done, ← ha_eq, ← ha2]; rfl, (G.g7 hs).substVarConjDone z r a a2 hda⟩
  | goal hp _ ih =>
      intro Γ hs hbv z r hr cj hcj_eq; subst hbv
      obtain ⟨p, rest, rfl, hp_eq, hrest_eq⟩ := unpack_cGoal X M hcj_eq
      obtain ⟨p2, hp2, hdp⟩ := closed_substVarAtom X M G z hr (hp_eq.symm ▸ hp)
      obtain ⟨rest2, hrest2, hdrest⟩ := ih rfl z hr hrest_eq
      exact ⟨cGoalTerm p2 rest2, by rw [substVarConjT_goal, ← hp_eq, ← hp2, ← hrest2]; rfl,
        (G.g7 hs).substVarConjGoal z r p p2 rest rest2 hdp hdrest⟩
  | bind _ ih =>
      intro Γ hs hbv z r hr cj hcj_eq
      subst hbv
      obtain ⟨c, rfl, hc_eq⟩ := unpack_cBind X M hcj_eq
      have hbv1 : shiftBV (bvOf (codeFacts X M hs)) =
          bvOf (codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs)) := by
        have hcf : codeFacts X M (binderVarJ (.var .zero) :: weakenFacts [atomTy] hs) =
            binderVarT (.idx 0) :: (codeFacts X M hs).map (·.lift 0 1) :=
          congrArg (binderVarT (.idx 0) :: ·) (code_weaken_facts X M [atomTy] hs)
        rw [hcf]; funext k; rw [bvOf_cons_binderVar0]
      have hr1 : WFAtom (shiftBV (bvOf (codeFacts X M hs))) ((coding numbers X M).tree (weaken1 (t := atomTy) r)) := by
        rw [tree_weaken1]; exact wfAtom_mono liftBV_one_le_shiftBV (wfAtom_lift 1 hr)
      obtain ⟨c2, hc2, hdc⟩ := ih hbv1 (weaken1 z) hr1 hc_eq
      rw [tree_weaken1, tree_weaken1] at hc2
      exact ⟨cBindTerm c2, by rw [substVarConjT_bind, ← hc2]; rfl, (G.g7 hs).substVarConjBind z r c c2 hdc⟩

theorem closed_substEntryVar {bv : Nat → Bool} {e0 : Tree} (he : WFEntry bv e0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      (z : T B Γ varTy) {r : T B Γ atomTy} (_hr : WFAtom bv ((coding numbers X M).tree r))
      {e : T B Γ entryTy} (_he_eq : (coding numbers X M).tree e = e0),
      ∃ out : T B Γ entryTy,
        (coding numbers X M).tree out = substEntryVarT ((coding numbers X M).tree z) ((coding numbers X M).tree r) e0 ∧
        D ⟨Γ, hs, substEntryVarJ z r e out⟩ := by
  induction he with
  | item ha =>
      intro Γ hs hbv z r hr e he_eq; subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_item X M he_eq
      obtain ⟨a2, ha2, hda⟩ := closed_substVarAtom X M G z hr (ha_eq.symm ▸ ha)
      exact ⟨itemTerm a2, by rw [substEntryVarT_item, ← ha_eq, ← ha2]; rfl, (G.g7 hs).substEntryItem z r a a2 hda⟩
  | itemBind _ ih =>
      intro Γ hs hbv z r hr e he_eq
      subst hbv
      obtain ⟨e', rfl, he'_eq⟩ := unpack_itemBind X M he_eq
      have hbv1 : liftBV 1 (bvOf (codeFacts X M hs)) = bvOf (codeFacts X M (weakenFacts [varTy] hs)) := by
        rw [code_weaken_facts X M [varTy] hs, List.length_singleton, bvOf_lift_fun]
      have hr1 : WFAtom (liftBV 1 (bvOf (codeFacts X M hs))) ((coding numbers X M).tree (weaken1 (t := varTy) r)) := by
        rw [tree_weaken1]; exact wfAtom_lift 1 hr
      obtain ⟨e2, he2, hde⟩ := ih hbv1 (weaken1 z) hr1 he'_eq
      rw [tree_weaken1, tree_weaken1] at he2
      exact ⟨itemBindTerm e2, by rw [substEntryVarT_bind, ← he2]; rfl, (G.g7 hs).substEntryBind z r e' e2 hde⟩

theorem closed_elimVarBindings {hs : Facts Judged B Γ} (z : T B Γ varTy)
    {r : T B Γ atomTy} (hr : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r)) :
    ∀ {bl : List (Tree × Tree)}, WFBindings (bvOf (codeFacts X M hs)) bl →
      ∀ {b : T B Γ bindingsTy}, (coding numbers X M).tree b = encodeBindingsT bl →
      ∃ b2 : T B Γ bindingsTy,
        (coding numbers X M).tree b2 = encodeBindingsT (elimVarBindingsList ((coding numbers X M).tree z) ((coding numbers X M).tree r) bl) ∧
        D ⟨Γ, hs, elimVarBindingsJ z r b b2⟩
  | [], _, _, hbl => by
      obtain rfl := unpack_bNil X M hbl
      exact ⟨bNilTerm, rfl, (G.g8 hs).elimBindNil z r⟩
  | (w0, a0) :: rest, hwfB, _, hbl => by
      obtain ⟨w, a, rest', rfl, hw, ha, hrest⟩ := unpack_bCons X M hbl
      have ha_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a) := by
        rw [ha]; exact hwfB (w0, a0) List.mem_cons_self
      have hrest_wf : WFBindings (bvOf (codeFacts X M hs)) rest :=
        fun q hq => hwfB q (List.mem_cons_of_mem _ hq)
      obtain ⟨b2, hb2, hdb2⟩ := closed_elimVarBindings z hr hrest_wf hrest
      by_cases hwz : w = z
      · subst hwz
        exact ⟨b2, by simp [elimVarBindingsList, hw, hb2], (G.g8 hs).elimBindHit w r a rest' b2 hdb2⟩
      · have hne : w0 ≠ (coding numbers X M).tree z := fun h =>
          hwz ((coding numbers X M).tree_injective (hw.trans h))
        obtain ⟨a2, ha2, hda2⟩ := closed_substVarAtom X M G z hr ha_wf
        exact ⟨bConsTerm w a2 b2, by
            simp only [elimVarBindingsList, hne, ite_false, encodeBindingsT]
            rw [← hw, ← ha, ← ha2, ← hb2]; rfl,
          (G.g8 hs).elimBindMiss z r w a a2 rest' b2 hda2 hdb2 (G.apart hwz)⟩

theorem closed_elimMatchRes {bv : Nat → Bool} {mr0 : Tree} (hmr_wf : WFMatchRes bv mr0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (_hbv : bv = bvOf (codeFacts X M hs))
      (z : T B Γ varTy) {mr : T B Γ matchResTy} (_hmr_eq : (coding numbers X M).tree mr = mr0)
      (hmr_ac : AcyclicMatchRes mr0),
      ∃ out : T B Γ matchResTy,
        (coding numbers X M).tree out = elimMatchResAcc mr0 hmr_ac ((coding numbers X M).tree z) ∧
        WFMatchRes bv ((coding numbers X M).tree out) ∧
        D ⟨Γ, hs, elimMatchResJ z mr out⟩ := by
  induction hmr_wf with
  | none =>
      intro Γ hs _ z mr hmr_eq hmr_ac
      obtain rfl := unpack_mrNone X M hmr_eq
      exact ⟨mrNoneTerm, by rw [elimMatchResAcc_none]; rfl, .none, (G.g8 hs).elimMrNone z⟩
  | fresh _ ih =>
      intro Γ hs hbv z mr hmr_eq hmr_ac
      subst hbv
      obtain ⟨f, rfl, hf_eq⟩ := unpack_mrFresh X M hmr_eq
      have hbv1 : liftBV 1 (bvOf (codeFacts X M hs)) = bvOf (codeFacts X M (weakenFacts [varTy] hs)) := by
        rw [code_weaken_facts X M [varTy] hs, List.length_singleton, bvOf_lift_fun]
      have hf_ac := acyclicMatchRes_of_fresh hmr_ac
      obtain ⟨f2, hf2_eq, hf2_wf, hdf⟩ := ih hbv1 (weaken1 z) hf_eq hf_ac
      rw [tree_weaken1] at hf2_eq
      exact ⟨mrFreshTerm f2, by rw [elimMatchResAcc_fresh hf_ac, ← hf2_eq]; rfl,
        .fresh hf2_wf, (G.g8 hs).elimMrFresh z f f2 hdf⟩
  | ok hwfB hwfBd =>
      intro Γ hs hbv z mr hmr_eq hmr_ac
      subst hbv
      obtain ⟨b, bd, rfl, hbl, hbd_eq⟩ := unpack_mrOk X M hmr_eq
      have hb := acyclic_of_acyclicMatchRes_ok hmr_ac
      rcases closed_lookupVar_typed X M G _ hbl z with ⟨hnone, hlu⟩ | ⟨a, hsome, hlu⟩
      · refine ⟨mrOkTerm b bd, ?_, by rw [hmr_eq]; exact .ok hwfB hwfBd,
          (G.g8 hs).elimMrOk z b bd luNoneTerm (mrOkTerm b bd) hlu ((G.g8 hs).elimMrOkNone z b bd)⟩
        rw [elimMatchResAcc_ok hb]; unfold elimMatchOkVal; rw [hnone, ← hbl, ← hbd_eq]; rfl
      · have ha_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a) :=
          lookupList_wfAtom hwfB hsome
        obtain ⟨valD, hvalD_eq, hderD⟩ := closed_derefAtom X M G hb hwfB hbl ha_wf
        have hvalD_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree valD) := by
          rw [hvalD_eq]; exact derefAtomVal_wfAtom hb hwfB ha_wf
        obtain ⟨valW, hvalW_eq, hderW⟩ := closed_wrapVal X M G hvalD_wf
        have hvalW_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree valW) := by
          rw [hvalW_eq]; exact wrapValT_wfAtom hvalD_wf
        obtain ⟨b2, hb2_eq, hderB2⟩ := closed_elimVarBindings X M G z hvalD_wf hwfB hbl
        obtain ⟨bd2, hbd2_eq, hderBd2⟩ := closed_substVarBody X M G hwfBd rfl z hvalW_wf hbd_eq
        refine ⟨mrOkTerm b2 bd2, ?_, ?_,
          (G.g8 hs).elimMrOk z b bd (luSomeTerm a) (mrOkTerm b2 bd2) hlu
            ((G.g8 hs).elimMrOkSome a z b bd valD valW b2 bd2 hderD hderW hderB2 hderBd2)⟩
        · rw [elimMatchResAcc_ok hb]; unfold elimMatchOkVal
          rw [hsome]; dsimp only
          rw [← hvalD_eq, ← hvalW_eq, ← hb2_eq, ← hbd2_eq]; rfl
        · change WFMatchRes _ (mrOkT ((coding numbers X M).tree b2) ((coding numbers X M).tree bd2))
          rw [hb2_eq, hbd2_eq]
          exact .ok (wfBindings_elimVarBindingsList hvalD_wf hwfB) (substVarBodyT_wfBody hvalW_wf hwfBd)

/-- **Exact 2-rule ν-GC Completeness for `closeFresh`:** total for EVERY typed `f` with zero
well-formedness restrictions. -/
theorem closed_closeFresh {hs : Facts Judged B Γ} (f : T B (varTy :: Γ) answerTy) :
    ∃ out : T B Γ answerTy,
      (coding numbers X M).tree out = closeFreshSpec ((coding numbers X M).tree f) ∧
      D ⟨Γ, hs, closeFreshJ (lamTerm f) out⟩ := by
  cases hdrop : ((coding numbers X M).tree f).dropAt? 0 with
  | some u =>
      obtain ⟨a, rfl, ha⟩ := exists_weaken1_of_dropAt?_eq_some X M hdrop
      exact ⟨a, by simp [closeFreshSpec, hdrop, ha], (G.g8 hs).closeFreshDrop a⟩
  | none =>
      have hne_tree : (coding numbers X M).tree (atVarOuter f) ≠ (coding numbers X M).tree (atVarInner f) := by
        rw [tree_atVarOuter, tree_atVarInner]
        exact (close_apart_iff_dropAt?_none _).mpr hdrop
      have hne : atVarOuter f ≠ atVarInner f := fun h => hne_tree (congrArg _ h)
      exact ⟨ansFreshTerm f, by simp [closeFreshSpec, hdrop]; rfl,
        (G.g8 hs).closeFreshKeep f (G.apart hne)⟩

/-- **Exact 2-rule ν-GC Completeness for `closeMatchRes`:** total for EVERY typed `f` with zero
well-formedness restrictions. -/
theorem closed_closeMatchRes {hs : Facts Judged B Γ} (f : T B (varTy :: Γ) matchResTy) :
    ∃ out : T B Γ matchResTy,
      (coding numbers X M).tree out = closeMatchResSpec ((coding numbers X M).tree f) ∧
      D ⟨Γ, hs, closeMatchResJ (lamTerm f) out⟩ := by
  cases hdrop : ((coding numbers X M).tree f).dropAt? 0 with
  | some u =>
      obtain ⟨r, rfl, hr⟩ := exists_weaken1_of_dropAt?_eq_some X M hdrop
      exact ⟨r, by simp [closeMatchResSpec, hdrop, hr], (G.g8 hs).closeMatchDrop r⟩
  | none =>
      have hne_tree : (coding numbers X M).tree (atVarOuter f) ≠ (coding numbers X M).tree (atVarInner f) := by
        rw [tree_atVarOuter, tree_atVarInner]
        exact (close_apart_iff_dropAt?_none _).mpr hdrop
      have hne : atVarOuter f ≠ atVarInner f := fun h => hne_tree (congrArg _ h)
      exact ⟨mrFreshTerm f, by simp [closeMatchResSpec, hdrop]; rfl,
        (G.g8 hs).closeMatchKeep f (G.apart hne)⟩

theorem closed_matchClause_aux :
    ∀ n : Nat, ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ}
      (_hclean : BinderClean (codeFacts X M hs))
      {bl : List (Tree × Tree)} (hb : Acyclic bl) (_hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
      {b : T B Γ bindingsTy} (_hbl : (coding numbers X M).tree b = encodeBindingsT bl)
      {cl : T B Γ clauseTy} {arg : T B Γ atomTy}
      (_hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
      (_harg : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree arg))
      (_hd : clauseDepth ((coding numbers X M).tree cl) = n),
      ∃ out : T B Γ matchResTy,
        (coding numbers X M).tree out =
          matchClauseVal (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl) ((coding numbers X M).tree arg) bl hb ∧
        WFMatchRes (bvOf (codeFacts X M hs)) ((coding numbers X M).tree out) ∧
        D ⟨Γ, hs, matchClauseJ cl arg b out⟩ := by
  intro n
  induction n with
  | zero =>
      intro Γ hs hclean bl hb hwfB b hbl cl arg hcl harg hd
      generalize hclt : (coding numbers X M).tree cl = cl0 at hcl hd
      cases hcl with
      | bind _ => simp [clauseDepth] at hd
      | rule hp hbd =>
          obtain ⟨pat, rhs, rfl, hpat, hrhs⟩ := unpack_rule X M hclt
          obtain ⟨mb, hmb_eq, hdu⟩ := closed_unify X M G hclean hb hwfB hbl (hpat.symm ▸ hp) harg
          cases hu : unifyVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree pat) ((coding numbers X M).tree arg) with
          | none =>
              have hmb_none : mb = mbNoneTerm := (coding numbers X M).tree_injective (by rw [hmb_eq, hu]; rfl)
              subst hmb_none
              exact ⟨mrNoneTerm, by rw [matchClauseVal_rule, ← hpat, hu]; rfl, .none,
                (G.g8 hs).matchClauseRule pat rhs arg b mbNoneTerm mrNoneTerm hdu ((G.g8 hs).mkMatchNone rhs)⟩
          | some bl' =>
              have hmb_some : (coding numbers X M).tree mb = mbSomeT (encodeBindingsT bl') := by
                rw [hmb_eq, hu]; rfl
              obtain ⟨b', rfl, hb'⟩ := unpack_mbSome X M hmb_some
              have hwfB' := unifyVal_wf hb (hpat.symm ▸ hp) harg hwfB hu
              exact ⟨mrOkTerm b' rhs, by rw [matchClauseVal_rule, ← hpat, hu]; dsimp only; rw [← hb', ← hrhs]; rfl,
                by change WFMatchRes _ (mrOkT ((coding numbers X M).tree b') ((coding numbers X M).tree rhs))
                   rw [hb', hrhs]; exact .ok hwfB' hbd,
                (G.g8 hs).matchClauseRule pat rhs arg b (mbSomeTerm b') (mrOkTerm b' rhs) hdu ((G.g8 hs).mkMatchSome b' rhs)⟩
  | succ k ih =>
      intro Γ hs hclean bl hb hwfB b hbl cl arg hcl harg hd
      generalize hclt : (coding numbers X M).tree cl = cl0 at hcl hd
      cases hcl with
      | rule _ _ => simp [clauseDepth] at hd
      | bind hc =>
          obtain ⟨c, rfl, hc_eq⟩ := unpack_bind X M hclt
          have hd_c : clauseDepth ((coding numbers X M).tree (openAtomAsVar c)) = k := by
            rw [tree_openAtomAsVar, clauseDepth_open0, hc_eq]
            simp only [clauseDepth, Nat.succ.injEq] at hd
            exact hd
          have hclean1 : BinderClean (codeFacts X M (weakenFacts [varTy] hs)) := by
            rw [code_weaken_facts X M [varTy] hs, List.length_singleton]; exact binderClean_lift 1 hclean
          have hbv1 : bvOf (codeFacts X M (weakenFacts [varTy] hs)) = liftBV 1 (bvOf (codeFacts X M hs)) := by
            rw [code_weaken_facts X M [varTy] hs, List.length_singleton, bvOf_lift_fun]
          have hwfB1 : WFBindings (bvOf (codeFacts X M (weakenFacts [varTy] hs))) (liftBindings 1 bl) :=
            hbv1.symm ▸ wfBindings_lift 1 hwfB
          have hbl1 : (coding numbers X M).tree (weaken1 (t := varTy) b) = encodeBindingsT (liftBindings 1 bl) := by
            rw [tree_weaken1, hbl, encodeBindingsT_lift]
          have hc1 : WFClause (bvOf (codeFacts X M (weakenFacts [varTy] hs))) ((coding numbers X M).tree (openAtomAsVar c)) := by
            rw [hbv1, tree_openAtomAsVar, hc_eq]; exact wfClause_open0 hc
          have harg1 : WFAtom (bvOf (codeFacts X M (weakenFacts [varTy] hs))) ((coding numbers X M).tree (weaken1 (t := varTy) arg)) := by
            rw [hbv1, tree_weaken1]; exact wfAtom_lift 1 harg
          obtain ⟨r, hr_eq, hr_wf, hdr⟩ := ih hclean1 (acyclic_lift 1 hb) hwfB1 hbl1 hc1 harg1 hd_c
          have hr_ac : AcyclicMatchRes ((coding numbers X M).tree r) :=
            hr_eq.symm ▸ acyclic_matchClauseVal _ _ _ _ (acyclic_lift 1 hb)
          obtain ⟨r2, hr2_eq, hr2_wf, hdr2⟩ :=
            closed_elimMatchRes X M G hr_wf rfl (.var .zero) rfl hr_ac
          obtain ⟨out, hout_eq, hdout⟩ := closed_closeMatchRes X M G r2
          refine ⟨out, ?_, ?_, (G.g8 hs).matchClauseBind c arg b r r2 out hdr hdr2 hdout⟩
          · rw [matchClauseVal_bind, hout_eq, hr2_eq]
            congr 1
            have htree_open : (coding numbers X M).tree (openAtomAsVar c) =
                ((coding numbers X M).tree c).substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]) :=
              tree_openAtomAsVar X M c
            have htree_arg : (coding numbers X M).tree (weaken1 (t := varTy) arg) =
                ((coding numbers X M).tree arg).lift 0 1 := tree_weaken1 X M arg
            have hr_eq' : (coding numbers X M).tree r =
                matchClauseVal (liftBV 1 (bvOf (codeFacts X M hs)))
                  ((coding numbers X M).tree c |>.substituteMany (SignatureIndexedABT.Scheme.supplied 1 [varT (.idx 0)]))
                  (((coding numbers X M).tree arg).lift 0 1) (liftBindings 1 bl) (acyclic_lift 1 hb) := by
              rw [hr_eq, hbv1, htree_open, htree_arg]
            rw [← hc_eq]
            clear hr2_eq
            revert hr_ac
            rw [hr_eq']
            intro hr_ac
            exact elimMatchResAcc_irrel hr_ac _ (.idx 0)
          · rw [hout_eq]
            exact wfMatchRes_closeMatchResSpec (hbv1 ▸ hr2_wf)

theorem closed_matchClause {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {cl : T B Γ clauseTy} {arg : T B Γ atomTy}
    (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
    (harg : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree arg)) :
    ∃ out : T B Γ matchResTy,
      (coding numbers X M).tree out =
        matchClauseVal (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl) ((coding numbers X M).tree arg) bl hb ∧
      D ⟨Γ, hs, matchClauseJ cl arg b out⟩ := by
  obtain ⟨out, hout, _, hder⟩ := closed_matchClause_aux X M G _ hclean hb hwfB hbl hcl harg rfl
  exact ⟨out, hout, hder⟩

theorem closed_matchEntryClause_aux {bv : Nat → Bool} {e0 : Tree} (he : WFEntry bv e0) :
    ∀ {Γ : List (Ty H V)} {hs : Facts Judged B Γ}
      (_hbv : bv = bvOf (codeFacts X M hs))
      (_hclean : BinderClean (codeFacts X M hs))
      {bl : List (Tree × Tree)} (hb : Acyclic bl) (_hwfB : WFBindings bv bl)
      {b : T B Γ bindingsTy} (_hbl : (coding numbers X M).tree b = encodeBindingsT bl)
      {e : T B Γ entryTy} (_he_eq : (coding numbers X M).tree e = e0)
      {cl : T B Γ clauseTy} (_hcl : WFClause bv ((coding numbers X M).tree cl)),
      ∃ out : T B Γ matchResTy,
        (coding numbers X M).tree out =
          matchEntryClauseVal bv e0 ((coding numbers X M).tree cl) bl hb ∧
        WFMatchRes bv ((coding numbers X M).tree out) ∧
        D ⟨Γ, hs, matchEntryClauseJ e cl b out⟩ := by
  induction he with
  | item ha =>
      intro Γ hs hbv hclean bl hb hwfB b hbl e he_eq cl hcl
      subst hbv
      obtain ⟨a, rfl, ha_eq⟩ := unpack_item X M he_eq
      obtain ⟨out, hout, hwfOut, hder⟩ :=
        closed_matchClause_aux X M G _ hclean hb hwfB hbl hcl (ha_eq.symm ▸ ha) rfl
      exact ⟨out, by rw [matchEntryClauseVal_item, ← ha_eq]; exact hout, hwfOut,
        (G.g8 hs).matchEntryItem a cl b out hder⟩
  | itemBind _ ih =>
      intro Γ hs hbv hclean bl hb hwfB b hbl e he_eq cl hcl
      subst hbv
      obtain ⟨e', rfl, he'_eq⟩ := unpack_itemBind X M he_eq
      have hclean1 : BinderClean (codeFacts X M (weakenFacts [varTy] hs)) := by
        rw [code_weaken_facts X M [varTy] hs, List.length_singleton]; exact binderClean_lift 1 hclean
      have hbv1 : liftBV 1 (bvOf (codeFacts X M hs)) = bvOf (codeFacts X M (weakenFacts [varTy] hs)) := by
        rw [code_weaken_facts X M [varTy] hs, List.length_singleton, bvOf_lift_fun]
      have hbl1 : (coding numbers X M).tree (weaken1 (t := varTy) b) = encodeBindingsT (liftBindings 1 bl) := by
        rw [tree_weaken1, hbl, encodeBindingsT_lift]
      have hcl1 : WFClause (liftBV 1 (bvOf (codeFacts X M hs))) ((coding numbers X M).tree (weaken1 (t := varTy) cl)) := by
        rw [tree_weaken1]; exact wfClause_lift 1 hcl
      obtain ⟨r, hr_eq, hr_wf, hdr⟩ := ih hbv1 hclean1 (acyclic_lift 1 hb) (wfBindings_lift 1 hwfB) hbl1 he'_eq hcl1
      have hr_ac : AcyclicMatchRes ((coding numbers X M).tree r) :=
        hr_eq.symm ▸ acyclic_matchEntryClauseVal _ _ _ _ (acyclic_lift 1 hb)
      obtain ⟨r2, hr2_eq, hr2_wf, hdr2⟩ := closed_elimMatchRes X M G hr_wf hbv1 (.var .zero) rfl hr_ac
      obtain ⟨out, hout_eq, hdout⟩ := closed_closeMatchRes X M G r2
      refine ⟨out, ?_, ?_, (G.g8 hs).matchEntryBind e' cl b r r2 out hdr hdr2 hdout⟩
      · rw [matchEntryClauseVal_itemBind, hout_eq, hr2_eq]
        congr 1
        have htree_cl : (coding numbers X M).tree (weaken1 (t := varTy) cl) =
            ((coding numbers X M).tree cl).lift 0 1 := tree_weaken1 X M cl
        rw [htree_cl] at hr_eq
        clear hr2_eq
        revert hr_ac
        rw [hr_eq]
        intro hr_ac
        exact elimMatchResAcc_irrel hr_ac _ (.idx 0)
      · rw [hout_eq]
        exact wfMatchRes_closeMatchResSpec hr2_wf

theorem closed_matchEntryClause {hs : Facts Judged B Γ} (hclean : BinderClean (codeFacts X M hs))
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {e : T B Γ entryTy} {cl : T B Γ clauseTy}
    (he : WFEntry (bvOf (codeFacts X M hs)) ((coding numbers X M).tree e))
    (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl)) :
    ∃ out : T B Γ matchResTy,
      (coding numbers X M).tree out =
        matchEntryClauseVal (bvOf (codeFacts X M hs)) ((coding numbers X M).tree e) ((coding numbers X M).tree cl) bl hb ∧
      D ⟨Γ, hs, matchEntryClauseJ e cl b out⟩ := by
  obtain ⟨out, hout, _, hder⟩ := closed_matchEntryClause_aux X M G he rfl hclean hb hwfB hbl rfl hcl
  exact ⟨out, hout, hder⟩

end ClosedCompleteness

end Completeness

/-! ## General Mathematical Adequacy: Soundness, Totality, and Uniqueness on `DerivesWith (reconstructed text)` -/

section Adequacy
set_option smartUnfolding false

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
  (X : Places V) (M : Places B.Names) (C : GuardedPremises.Interpretation B)
  {I : Instances Judged B} {Γ : List (Ty H V)} {hs : Facts Judged B Γ}

/-- Derivability in `HOClause.module` under inference laws `I` and hypotheses `hs`. -/
abbrev Derives (C : GuardedPremises.Interpretation B) (I : Instances Judged B)
    (hs : Facts Judged B Γ) (j : J B Γ) : Prop :=
  DerivesWith (reconstructed text) B C I ⟨Γ, hs, j⟩

include X M

theorem allGroupsClosed_derives (hadm : AdmissibleLaws X M I) :
    AllGroupsClosed (DerivesWith (reconstructed text) B C I) := by
  have hclosed : (pageOf text).Closed B (DerivesWith (reconstructed text) B C I) :=
    ((pageOf text).closed_logic B C _).mp
      ((closedOf_split (inferences text) C ofClaims_text _).mpr (derivesWith_closed (reconstructed text) B C I).1)
  have hapart : ∀ {Ω} {hs' : Facts Judged B Ω} {s : Ty H V} {l r : T B Ω s}, l ≠ r →
      DerivesWith (reconstructed text) B C I ⟨Ω, hs', apartJ l r⟩ := fun hne =>
    (derivesWith_closed (reconstructed text) B C I).2 [] _
      (hadm.hasApart [] _ (.neq _ _ _ hne)) (fun _ hm => (nomatch hm))
  exact allGroupsClosed_of_closed X M hclosed hapart

theorem derives_apart_of_ne (hadm : AdmissibleLaws X M I) {s : Ty H V} {l r : T B Γ s} (hne : l ≠ r) :
    Derives C I hs (apartJ l r) :=
  (allGroupsClosed_derives X M C hadm).apart hne

/-! ### Association-List Lookup (`lookupVar`) -/

theorem derives_lookupVar_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} {b : T B Γ bindingsTy}
    (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (v : T B Γ varTy) (out : T B Γ lookupResTy) :
    Derives C I hs (lookupVarJ b v out) ↔
      (coding numbers X M).tree out = lookupT (lookupList bl ((coding numbers X M).tree v)) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 6 [])
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree v)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_lookupVar X M (allGroupsClosed_derives X M C hadm) bl hbl v
    have heq : out = out' := (coding numbers X M).tree_injective (hout.trans hout'.symm)
    exact heq ▸ hder'

theorem lookupVar_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} {b : T B Γ bindingsTy}
    (hbl : (coding numbers X M).tree b = encodeBindingsT bl) (v : T B Γ varTy) :
    ∃! out : T B Γ lookupResTy, Derives C I hs (lookupVarJ b v out) := by
  obtain ⟨out, hout, hder⟩ := closed_lookupVar X M (allGroupsClosed_derives X M C hadm) bl hbl v
  refine ⟨out, hder, fun out' hder' => ?_⟩
  have h1 := (derives_lookupVar_iff X M C hadm hclean hbl v out').mp hder'
  exact (coding numbers X M).tree_injective (h1.trans hout.symm)

/-! ### Dereference Chain (`walk`) -/

theorem derives_walk_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a : T B Γ atomTy}
    (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (out : T B Γ atomTy) :
    Derives C I hs (walkJ b a out) ↔
      (coding numbers X M).tree out = walkVal bl hb ((coding numbers X M).tree a) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 7 [])
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree a)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_walk X M (allGroupsClosed_derives X M C hadm) hb hwfB hbl ha
    have heq : out = out' := (coding numbers X M).tree_injective (hout.trans hout'.symm)
    exact heq ▸ hder'

theorem walk_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a : T B Γ atomTy}
    (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃! out : T B Γ atomTy, Derives C I hs (walkJ b a out) := by
  obtain ⟨out, hout, hder⟩ := closed_walk X M (allGroupsClosed_derives X M C hadm) hb hwfB hbl ha
  refine ⟨out, hder, fun out' hder' => ?_⟩
  have h1 := (derives_walk_iff X M C hadm hclean hb hwfB hbl ha out').mp hder'
  exact (coding numbers X M).tree_injective (h1.trans hout.symm)

theorem derives_walk_idempotent (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a out : T B Γ atomTy}
    (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hder : Derives C I hs (walkJ b a out)) :
    Derives C I hs (walkJ b out out) := by
  have hout := (derives_walk_iff X M C hadm hclean hb hwfB hbl ha out).mp hder
  have hout_wf : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree out) := by
    rw [hout]
    generalize hat : (coding numbers X M).tree a = at0 at ha ⊢
    cases ha with
    | ofAtom h => exact .ofAtom (walkVal_wfAtom hb hwfB h)
    | local_ hl => rw [walkVal_idx]; exact .local_ hl
  exact (derives_walk_iff X M C hadm hclean hb hwfB hbl hout_wf out).mpr
    (by rw [hout, walkVal_idempotent])

/-! ### Occurs Check (`occursIn`) -/

theorem derives_occursIn_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (v : T B Γ varTy) {a : T B Γ atomTy}
    (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (out : T B Γ occursResTy) :
    Derives C I hs (occursInJ v b a out) ↔
      out = occursTerm (occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree a)) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 9 [])
      (.cons 0 ((coding numbers X M).tree v)
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree a)
      (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    have ht := h bl hb hbl
    rw [← tree_occursTerm X M] at ht
    exact (coding numbers X M).tree_injective ht
  · intro hout
    rw [hout]
    exact closed_occursIn X M (allGroupsClosed_derives X M C hadm) (binderClean_of_facts X M hclean) hb hwfB hbl v ha

/-- Exact characterization of `occursIn = occYes`: either `v` occurs free in `derefAtomVal bl a`,
or `derefAtomVal bl a` contains a rigid `binderVar` (preventing capture). -/
theorem derives_occursIn_yes_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (v : T B Γ varTy) {a : T B Γ atomTy}
    (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    Derives C I hs (occursInJ v b a occYesTerm) ↔
      (coding numbers X M).tree v ∈ atomVars (derefAtomVal bl hb ((coding numbers X M).tree a)) ∨
        hasBinderVar (bvOf (codeFacts X M hs)) (derefAtomVal bl hb ((coding numbers X M).tree a)) = true := by
  rw [derives_occursIn_iff X M C hadm hclean hb hwfB hbl v ha occYesTerm]
  constructor
  · intro heq
    have htree := congrArg (coding numbers X M).tree heq
    rw [tree_occursTerm] at htree
    have htrue : occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree a) = true :=
      (occursT_injective (a₂ := true) htree.symm)
    simpa [occursVal, Bool.or_eq_true, decide_eq_true_eq] using htrue
  · intro h
    have htrue : occursVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree v) ((coding numbers X M).tree a) = true := by
      simpa [occursVal, Bool.or_eq_true, decide_eq_true_eq] using h
    rw [htrue]; rfl

/-- When `occursIn v b a occNo` is derived on an unbound variable `v`, prepending `(v, a)`
strictly preserves acyclicity of `Bindings`. -/
theorem derives_occursIn_no_preserves_acyclic (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (v : T B Γ varTy) {a : T B Γ atomTy}
    (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hnone : lookupList bl ((coding numbers X M).tree v) = none)
    (hno : Derives C I hs (occursInJ v b a occNoTerm)) :
    Acyclic (((coding numbers X M).tree v, (coding numbers X M).tree a) :: bl) := by
  have heq := (derives_occursIn_iff X M C hadm hclean hb hwfB hbl v ha occNoTerm).mp hno
  have htree := congrArg (coding numbers X M).tree heq
  rw [tree_occursTerm] at htree
  have hfalse := occursT_injective (a₂ := false) htree.symm
  exact acyclic_cons_of_not_occurs hb hnone hfalse

theorem occursIn_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (v : T B Γ varTy) {a : T B Γ atomTy}
    (ha : WFAtomLoc (bvOf (codeFacts X M hs)) (lvOf (codeFacts X M hs)) ((coding numbers X M).tree a)) :
    ∃! out : T B Γ occursResTy, Derives C I hs (occursInJ v b a out) := by
  refine ⟨_, (derives_occursIn_iff X M C hadm hclean hb hwfB hbl v ha _).mpr rfl,
    fun _ h => (derives_occursIn_iff X M C hadm hclean hb hwfB hbl v ha _).mp h⟩

/-! ### Higher-Order Nominal Unification (`unify` & `unifyList`) -/

theorem derives_unify_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a c : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hc : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree c))
    (mb : T B Γ maybeBindingsTy) :
    Derives C I hs (unifyJ a c b mb) ↔
      (coding numbers X M).tree mb =
        encodeMaybeBindingsT (unifyVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree a) ((coding numbers X M).tree c)) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 16 [])
      (.cons 0 ((coding numbers X M).tree a)
      (.cons 0 ((coding numbers X M).tree c)
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree mb) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hmb
    obtain ⟨mb', hmb', hder'⟩ := closed_unify X M (allGroupsClosed_derives X M C hadm)
      (binderClean_of_facts X M hclean) hb hwfB hbl ha hc
    have heq : mb = mb' := (coding numbers X M).tree_injective (hmb.trans hmb'.symm)
    exact heq ▸ hder'

theorem unify_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a c : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hc : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree c)) :
    ∃! mb : T B Γ maybeBindingsTy, Derives C I hs (unifyJ a c b mb) := by
  obtain ⟨mb, hmb, hder⟩ := closed_unify X M (allGroupsClosed_derives X M C hadm)
    (binderClean_of_facts X M hclean) hb hwfB hbl ha hc
  refine ⟨mb, hder, fun mb' hder' => ?_⟩
  have h1 := (derives_unify_iff X M C hadm hclean hb hwfB hbl ha hc mb').mp hder'
  exact (coding numbers X M).tree_injective (h1.trans hmb.symm)

/-- **Master Soundness & MGU Theorem for `unify`:** whenever `unify a c b (mbSome b')` is derived
on acyclic well-formed inputs, `b'` encodes an acyclic, well-formed, capture-safe extension `bl'` of `bl`
that unifies `a` and `c` under `derefAtomVal`, AND is a most general unifier (every other safe unifier
`bl''` factors through `bl'`). -/
theorem derives_unify_sound (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b b' : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a c : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hc : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree c))
    (hder : Derives C I hs (unifyJ a c b (mbSomeTerm b'))) :
    ∃ (bl' : List (Tree × Tree)) (hb' : Acyclic bl'),
      (coding numbers X M).tree b' = encodeBindingsT bl' ∧
      Extends bl bl' ∧
      SafeExt (bvOf (codeFacts X M hs)) bl bl' hb' ∧
      WFBindings (bvOf (codeFacts X M hs)) bl' ∧
      derefAtomVal bl' hb' ((coding numbers X M).tree a) =
        derefAtomVal bl' hb' ((coding numbers X M).tree c) ∧
      ∀ (bl'' : List (Tree × Tree)) (hb'' : Acyclic bl''),
        SafeUnifier (bvOf (codeFacts X M hs)) bl bl'' hb'' ((coding numbers X M).tree a) ((coding numbers X M).tree c) →
        ∀ u, derefAtomVal bl'' hb'' (derefAtomVal bl' hb' u) = derefAtomVal bl'' hb'' u := by
  have htree := (derives_unify_iff X M C hadm hclean hb hwfB hbl ha hc (mbSomeTerm b')).mp hder
  cases hu : unifyVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree a) ((coding numbers X M).tree c) with
  | none => rw [hu] at htree; cases htree
  | some bl' =>
      rw [hu] at htree
      change mbSomeT ((coding numbers X M).tree b') = mbSomeT (encodeBindingsT bl') at htree
      simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at htree
      obtain ⟨hse, heq⟩ := unifyVal_sound hb hu
      exact ⟨bl', unifyVal_acyclic hb hu, htree, hse.1, hse, unifyVal_wf hb ha hc hwfB hu, heq,
        fun bl'' hb'' hsu => unifyVal_mgu hb hu hb'' hsu⟩

/-- **Exact Failure Completeness for `unify`:** `unify a c b mbNone` is derivable if and only if
no acyclic capture-safe unifier extending `bl` exists (covering tag mismatches, `consCell` vs `expr`
mismatch, occurs-check cycles, and `binderVar` capture rejection). -/
theorem derives_unify_none_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a c : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hc : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree c)) :
    Derives C I hs (unifyJ a c b mbNoneTerm) ↔
      ¬ ∃ (bl' : List (Tree × Tree)) (hb' : Acyclic bl'),
        SafeUnifier (bvOf (codeFacts X M hs)) bl bl' hb' ((coding numbers X M).tree a) ((coding numbers X M).tree c) := by
  rw [derives_unify_iff X M C hadm hclean hb hwfB hbl ha hc mbNoneTerm, ← unifyVal_none_iff hb ha hc hwfB]
  cases unifyVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree a) ((coding numbers X M).tree c) with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some bl' =>
      constructor
      · intro h; cases h
      · intro h; cases h

theorem derives_unifyList_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {xs ys : T B Γ atomsTy}
    (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs))
    (hys : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree ys))
    (mb : T B Γ maybeBindingsTy) :
    Derives C I hs (unifyListJ xs ys b mb) ↔
      (coding numbers X M).tree mb =
        encodeMaybeBindingsT (unifyListVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree xs) ((coding numbers X M).tree ys)) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 22 [])
      (.cons 0 ((coding numbers X M).tree xs)
      (.cons 0 ((coding numbers X M).tree ys)
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree mb) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hmb
    obtain ⟨mb', hmb', hder'⟩ := closed_unifyList X M (allGroupsClosed_derives X M C hadm)
      (binderClean_of_facts X M hclean) hb hwfB hbl hxs hys
    have heq : mb = mb' := (coding numbers X M).tree_injective (hmb.trans hmb'.symm)
    exact heq ▸ hder'

theorem derives_unifyList_sound (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b b' : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {xs ys : T B Γ atomsTy}
    (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs))
    (hys : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree ys))
    (hder : Derives C I hs (unifyListJ xs ys b (mbSomeTerm b'))) :
    ∃ (bl' : List (Tree × Tree)) (hb' : Acyclic bl'),
      (coding numbers X M).tree b' = encodeBindingsT bl' ∧
      SafeExt (bvOf (codeFacts X M hs)) bl bl' hb' ∧
      derefAtomsVal bl' hb' ((coding numbers X M).tree xs) =
        derefAtomsVal bl' hb' ((coding numbers X M).tree ys) := by
  have htree := (derives_unifyList_iff X M C hadm hclean hb hwfB hbl hxs hys (mbSomeTerm b')).mp hder
  cases hu : unifyListVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree xs) ((coding numbers X M).tree ys) with
  | none => rw [hu] at htree; cases htree
  | some bl' =>
      rw [hu] at htree
      change mbSomeT ((coding numbers X M).tree b') = mbSomeT (encodeBindingsT bl') at htree
      simp only [SignatureIndexedABT.Term.node.injEq, Fields.cons.injEq, true_and, and_true] at htree
      obtain ⟨hse, heq⟩ := unifyListVal_sound hb hu
      exact ⟨bl', unifyListVal_acyclic hb hu, htree, hse, heq⟩

theorem derives_unifyList_none_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {xs ys : T B Γ atomsTy}
    (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs))
    (hys : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree ys)) :
    Derives C I hs (unifyListJ xs ys b mbNoneTerm) ↔
      ¬ ∃ (bl' : List (Tree × Tree)) (hb' : Acyclic bl'),
        SafeListUnifier (bvOf (codeFacts X M hs)) bl bl' hb' ((coding numbers X M).tree xs) ((coding numbers X M).tree ys) := by
  rw [derives_unifyList_iff X M C hadm hclean hb hwfB hbl hxs hys mbNoneTerm, ← unifyListVal_none_iff hb hxs hys hwfB]
  cases unifyListVal (bvOf (codeFacts X M hs)) bl hb ((coding numbers X M).tree xs) ((coding numbers X M).tree ys) with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ =>
      constructor
      · intro h; cases h
      · intro h; cases h

/-! ### Cons Normalization (`mkCons`) & Deep Dereferencing (`derefAtom`, `derefBody`, `derefClause`, `derefConj`) -/

theorem derives_mkCons_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (h : T B Γ atomTy) {t : T B Γ atomTy}
    (ht : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree t))
    (out : T B Γ atomTy) :
    Derives C I hs (mkConsJ h t out) ↔
      (coding numbers X M).tree out = mkConsT ((coding numbers X M).tree h) ((coding numbers X M).tree t) := by
  constructor
  · intro hder
    have hm := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 25 [])
      (.cons 0 ((coding numbers X M).tree h)
      (.cons 0 ((coding numbers X M).tree t)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at hm
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at hm
    exact hm
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_mkCons X M (allGroupsClosed_derives X M C hadm) h ht
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_derefAtom_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (out : T B Γ atomTy) :
    Derives C I hs (derefAtomJ b a out) ↔
      (coding numbers X M).tree out = derefAtomVal bl hb ((coding numbers X M).tree a) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 26 [])
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree a)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_derefAtom X M (allGroupsClosed_derives X M C hadm) hb hwfB hbl ha
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

/-- Idempotence of `derefAtom`: dereferencing an already-dereferenced atom returns it unchanged. -/
theorem derives_derefAtom_idempotent (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a out : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hder : Derives C I hs (derefAtomJ b a out)) :
    Derives C I hs (derefAtomJ b out out) := by
  have hout := (derives_derefAtom_iff X M C hadm hclean hb hwfB hbl ha out).mp hder
  have hout_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree out) := by
    rw [hout]; exact derefAtomVal_wfAtom hb hwfB ha
  exact (derives_derefAtom_iff X M C hadm hclean hb hwfB hbl hout_wf out).mpr
    (by rw [hout, derefAtomVal_idempotent])

theorem derives_derefAtoms_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {xs : T B Γ atomsTy} (hxs : WFAtoms (bvOf (codeFacts X M hs)) ((coding numbers X M).tree xs))
    (ys : T B Γ atomsTy) :
    Derives C I hs (derefAtomsJ b xs ys) ↔
      (coding numbers X M).tree ys = derefAtomsVal bl hb ((coding numbers X M).tree xs) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 28 [])
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree xs)
      (.cons 0 ((coding numbers X M).tree ys) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hys
    obtain ⟨ys', hys', hder'⟩ := closed_derefAtoms X M (allGroupsClosed_derives X M C hadm) hb hwfB hbl hxs
    exact ((coding numbers X M).tree_injective (hys.trans hys'.symm)) ▸ hder'

theorem derives_derefBody_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {bd : T B Γ bodyTy} (hbd : WFBody (bvOf (codeFacts X M hs)) ((coding numbers X M).tree bd))
    (out : T B Γ bodyTy) :
    Derives C I hs (derefBodyJ b bd out) ↔
      (coding numbers X M).tree out = derefBodyVal bl hb ((coding numbers X M).tree bd) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 29 [])
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree bd)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_derefBody X M (allGroupsClosed_derives X M C hadm) hbd rfl hb hwfB hbl rfl
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_derefClause_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {cl : T B Γ clauseTy} (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
    (out : T B Γ clauseTy) :
    Derives C I hs (derefClauseJ b cl out) ↔
      (coding numbers X M).tree out = derefClauseVal bl hb ((coding numbers X M).tree cl) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 30 [])
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree cl)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_derefClause X M (allGroupsClosed_derives X M C hadm) hcl rfl hb hwfB hbl rfl
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_derefConj_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {cj : T B Γ conjClauseTy} (hcj : WFConj (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cj))
    (out : T B Γ conjClauseTy) :
    Derives C I hs (derefConjJ b cj out) ↔
      (coding numbers X M).tree out = derefConjVal bl hb ((coding numbers X M).tree cj) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 31 [])
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree cj)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_derefConj X M (allGroupsClosed_derives X M C hadm) hcj rfl hb hwfB hbl rfl
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

/-! ### Value Coercion (`wrapVal`) & Literal Stripping (`stripLitTop`, `stripLit*`) -/

theorem derives_wrapVal_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {a : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (out : T B Γ atomTy) :
    Derives C I hs (wrapValJ a out) ↔
      (coding numbers X M).tree out = wrapValT ((coding numbers X M).tree a) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 32 [])
      (.cons 0 ((coding numbers X M).tree a) (.cons 0 ((coding numbers X M).tree out) .nil))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_wrapVal X M (allGroupsClosed_derives X M C hadm) ha
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_stripLitTop_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {a : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (out : T B Γ atomTy) :
    Derives C I hs (stripLitTopJ a out) ↔
      (coding numbers X M).tree out = stripLitTopT ((coding numbers X M).tree a) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 33 [])
      (.cons 0 ((coding numbers X M).tree a) (.cons 0 ((coding numbers X M).tree out) .nil))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_stripLitTop X M (allGroupsClosed_derives X M C hadm) ha
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_stripLit_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {a : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (out : T B Γ atomTy) :
    Derives C I hs (stripLitJ a out) ↔
      (coding numbers X M).tree out = stripLitT ((coding numbers X M).tree a) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 34 [])
      (.cons 0 ((coding numbers X M).tree a) (.cons 0 ((coding numbers X M).tree out) .nil))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_stripLit X M (allGroupsClosed_derives X M C hadm) ha
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

/-- **Exact Round-Trip (`stripLitTop ∘ wrapVal = id` on non-`aLit` atoms).** -/
theorem derives_stripLitTop_wrapVal_roundtrip (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {a w : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hna : ∀ u, (coding numbers X M).tree a ≠ aLitT u)
    (hw : Derives C I hs (wrapValJ a w)) :
    Derives C I hs (stripLitTopJ w a) := by
  have hwt := (derives_wrapVal_iff X M C hadm hclean ha w).mp hw
  have hw_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree w) := by
    rw [hwt]; exact wrapValT_wfAtom ha
  exact (derives_stripLitTop_iff X M C hadm hclean hw_wf a).mpr
    (by rw [hwt, stripLitTopT_wrapValT_of_not_aLit hna])

/-- **Exact Round-Trip (`stripLit ∘ wrapVal = stripLit`) & Idempotence of `wrapVal` and `stripLit`.** -/
theorem derives_stripLit_wrapVal_roundtrip (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {a w out : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hw : Derives C I hs (wrapValJ a w)) (hs' : Derives C I hs (stripLitJ w out)) :
    Derives C I hs (stripLitJ a out) := by
  have hwt := (derives_wrapVal_iff X M C hadm hclean ha w).mp hw
  have hw_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree w) := by
    rw [hwt]; exact wrapValT_wfAtom ha
  have hst := (derives_stripLit_iff X M C hadm hclean hw_wf out).mp hs'
  exact (derives_stripLit_iff X M C hadm hclean ha out).mpr (by rw [hst, hwt, stripLitT_wrapValT])

theorem derives_wrapVal_idempotent (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {a w : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hw : Derives C I hs (wrapValJ a w)) :
    Derives C I hs (wrapValJ w w) := by
  have hwt := (derives_wrapVal_iff X M C hadm hclean ha w).mp hw
  have hw_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree w) := by
    rw [hwt]; exact wrapValT_wfAtom ha
  exact (derives_wrapVal_iff X M C hadm hclean hw_wf w).mpr (by rw [hwt, wrapValT_idempotent])

theorem derives_stripLit_idempotent (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {a out : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hder : Derives C I hs (stripLitJ a out)) :
    Derives C I hs (stripLitJ out out) := by
  have hst := (derives_stripLit_iff X M C hadm hclean ha out).mp hder
  have hout_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree out) := by
    rw [hst]; exact stripLitT_wfAtom ha
  exact (derives_stripLit_iff X M C hadm hclean hout_wf out).mpr (by rw [hst, stripLitT_idempotent])

/-- Exact round-trip on dereferenced values: `stripLit` of `derefAtom b a` equals `derefAtom b a`. -/
theorem derives_stripLit_derefAtom_fix (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {a out : T B Γ atomTy} (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hder : Derives C I hs (derefAtomJ b a out)) :
    Derives C I hs (stripLitJ out out) := by
  have hout := (derives_derefAtom_iff X M C hadm hclean hb hwfB hbl ha out).mp hder
  have hout_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree out) := by
    rw [hout]; exact derefAtomVal_wfAtom hb hwfB ha
  exact (derives_stripLit_iff X M C hadm hclean hout_wf out).mpr
    (by rw [hout, stripLitT_derefAtomVal])

/-! ### Nominal Substitution (`substVar*`) & Bound-Variable Elimination (`elimVarBindings`, `elimMatchRes`) -/

theorem derives_substVarAtom_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (z : T B Γ varTy) {r a : T B Γ atomTy}
    (hr : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r))
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (out : T B Γ atomTy) :
    Derives C I hs (substVarAtomJ z r a out) ↔
      (coding numbers X M).tree out =
        substVarAtomT ((coding numbers X M).tree z) ((coding numbers X M).tree r) ((coding numbers X M).tree a) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 39 [])
      (.cons 0 ((coding numbers X M).tree z)
      (.cons 0 ((coding numbers X M).tree r)
      (.cons 0 ((coding numbers X M).tree a)
      (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_substVarAtom X M (allGroupsClosed_derives X M C hadm) z hr ha
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_substVarBody_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (z : T B Γ varTy) {r : T B Γ atomTy} {bd : T B Γ bodyTy}
    (hr : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r))
    (hbd : WFBody (bvOf (codeFacts X M hs)) ((coding numbers X M).tree bd))
    (out : T B Γ bodyTy) :
    Derives C I hs (substVarBodyJ z r bd out) ↔
      (coding numbers X M).tree out =
        substVarBodyT ((coding numbers X M).tree z) ((coding numbers X M).tree r) ((coding numbers X M).tree bd) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 41 [])
      (.cons 0 ((coding numbers X M).tree z)
      (.cons 0 ((coding numbers X M).tree r)
      (.cons 0 ((coding numbers X M).tree bd)
      (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_substVarBody X M (allGroupsClosed_derives X M C hadm) hbd rfl z hr rfl
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_substEntryVar_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (z : T B Γ varTy) {r : T B Γ atomTy} {e : T B Γ entryTy}
    (hr : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r))
    (he : WFEntry (bvOf (codeFacts X M hs)) ((coding numbers X M).tree e))
    (out : T B Γ entryTy) :
    Derives C I hs (substEntryVarJ z r e out) ↔
      (coding numbers X M).tree out =
        substEntryVarT ((coding numbers X M).tree z) ((coding numbers X M).tree r) ((coding numbers X M).tree e) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 44 [])
      (.cons 0 ((coding numbers X M).tree z)
      (.cons 0 ((coding numbers X M).tree r)
      (.cons 0 ((coding numbers X M).tree e)
      (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_substEntryVar X M (allGroupsClosed_derives X M C hadm) he rfl z hr rfl
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_elimVarBindings_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (z : T B Γ varTy) {r : T B Γ atomTy}
    (hr : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree r))
    {bl : List (Tree × Tree)} (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (b2 : T B Γ bindingsTy) :
    Derives C I hs (elimVarBindingsJ z r b b2) ↔
      (coding numbers X M).tree b2 =
        encodeBindingsT (elimVarBindingsList ((coding numbers X M).tree z) ((coding numbers X M).tree r) bl) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 45 [])
      (.cons 0 ((coding numbers X M).tree z)
      (.cons 0 ((coding numbers X M).tree r)
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree b2) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hbl
  · intro hb2
    obtain ⟨b2', hb2', hder'⟩ := closed_elimVarBindings X M (allGroupsClosed_derives X M C hadm) z hr hwfB hbl
    exact ((coding numbers X M).tree_injective (hb2.trans hb2'.symm)) ▸ hder'

/-- Eliminating a bound variable `z` with its dereferenced value `valD` preserves acyclicity
and leaves every term's dereferenced denotation invariant under `substVarAtomT z valD`. -/
theorem derives_elimVarBindings_sound (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b b2 : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (z : T B Γ varTy) {a valD : T B Γ atomTy}
    (hlu : lookupList bl ((coding numbers X M).tree z) = some ((coding numbers X M).tree a))
    (hvalD : (coding numbers X M).tree valD = derefAtomVal bl hb ((coding numbers X M).tree a))
    (hder : Derives C I hs (elimVarBindingsJ z valD b b2)) :
    ∃ (bl2 : List (Tree × Tree)) (hb2 : Acyclic bl2),
      (coding numbers X M).tree b2 = encodeBindingsT bl2 ∧
      lookupList bl2 ((coding numbers X M).tree z) = none ∧
      ∀ t, derefAtomVal bl2 hb2 (substVarAtomT ((coding numbers X M).tree z) ((coding numbers X M).tree valD) t) =
        derefAtomVal bl hb t := by
  have ha_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a) := lookupList_wfAtom hwfB hlu
  have hvalD_wf : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree valD) := by
    rw [hvalD]; exact derefAtomVal_wfAtom hb hwfB ha_wf
  have hb2_eq := (derives_elimVarBindings_iff X M C hadm hclean z hvalD_wf hwfB hbl b2).mp hder
  rw [hvalD] at hb2_eq ⊢
  refine ⟨elimVarBindingsList ((coding numbers X M).tree z) (derefAtomVal bl hb ((coding numbers X M).tree a)) bl,
    acyclic_elimVarBindings hb hlu, hb2_eq, lookupList_elimVarBindings_hit _ _ bl,
    fun t => derefAtomVal_elimVarBindings hb hlu (acyclic_elimVarBindings hb hlu) t⟩

theorem derives_elimMatchRes_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (z : T B Γ varTy) {mr : T B Γ matchResTy}
    (hmr_wf : WFMatchRes (bvOf (codeFacts X M hs)) ((coding numbers X M).tree mr))
    (hmr_ac : AcyclicMatchRes ((coding numbers X M).tree mr))
    (out : T B Γ matchResTy) :
    Derives C I hs (elimMatchResJ z mr out) ↔
      (coding numbers X M).tree out = elimMatchResAcc ((coding numbers X M).tree mr) hmr_ac ((coding numbers X M).tree z) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 46 [])
      (.cons 0 ((coding numbers X M).tree z)
      (.cons 0 ((coding numbers X M).tree mr)
      (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h hmr_ac
  · intro hout
    obtain ⟨out', hout', _, hder'⟩ := closed_elimMatchRes X M (allGroupsClosed_derives X M C hadm) hmr_wf rfl z rfl hmr_ac
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

/-! ### Exact 2-Rule ν-GC (`closeFresh` & `closeMatchRes`) — Total for ALL Typed Binders -/

theorem derives_closeFresh_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (f : T B (varTy :: Γ) answerTy) (out : T B Γ answerTy) :
    Derives C I hs (closeFreshJ (lamTerm f) out) ↔
      (coding numbers X M).tree out = closeFreshSpec ((coding numbers X M).tree f) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 52 [])
      (.cons 0 (varArrowAnsT ((coding numbers X M).tree f))
      (.cons 0 ((coding numbers X M).tree out) .nil))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h ((coding numbers X M).tree f) rfl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_closeFresh X M (allGroupsClosed_derives X M C hadm) f
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_closeFresh_drop_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (a out : T B Γ answerTy) :
    Derives C I hs (closeFreshJ (lamTerm (weaken1 a)) out) ↔ out = a := by
  rw [derives_closeFresh_iff X M C hadm hclean, tree_weaken1, closeFreshSpec_lift]
  exact ⟨fun h => (coding numbers X M).tree_injective h, fun h => congrArg _ h⟩

theorem derives_closeFresh_keep_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {f : T B (varTy :: Γ) answerTy} (hused : ((coding numbers X M).tree f).dropAt? 0 = none)
    (out : T B Γ answerTy) :
    Derives C I hs (closeFreshJ (lamTerm f) out) ↔ out = ansFreshTerm f := by
  rw [derives_closeFresh_iff X M C hadm hclean]
  simp only [closeFreshSpec, hused]
  exact ⟨fun h => (coding numbers X M).tree_injective h, fun h => congrArg _ h⟩

theorem closeFresh_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (f : T B (varTy :: Γ) answerTy) :
    ∃! out : T B Γ answerTy, Derives C I hs (closeFreshJ (lamTerm f) out) := by
  obtain ⟨out, hout, hder⟩ := closed_closeFresh X M (allGroupsClosed_derives X M C hadm) f
  refine ⟨out, hder, fun out' hder' => ?_⟩
  have h1 := (derives_closeFresh_iff X M C hadm hclean f out').mp hder'
  exact (coding numbers X M).tree_injective (h1.trans hout.symm)

theorem derives_closeMatchRes_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (f : T B (varTy :: Γ) matchResTy) (out : T B Γ matchResTy) :
    Derives C I hs (closeMatchResJ (lamTerm f) out) ↔
      (coding numbers X M).tree out = closeMatchResSpec ((coding numbers X M).tree f) := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 48 [])
      (.cons 0 (varArrowMrT ((coding numbers X M).tree f))
      (.cons 0 ((coding numbers X M).tree out) .nil))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h ((coding numbers X M).tree f) rfl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_closeMatchRes X M (allGroupsClosed_derives X M C hadm) f
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem derives_closeMatchRes_drop_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (r out : T B Γ matchResTy) :
    Derives C I hs (closeMatchResJ (lamTerm (weaken1 r)) out) ↔ out = r := by
  rw [derives_closeMatchRes_iff X M C hadm hclean, tree_weaken1, closeMatchResSpec_lift]
  exact ⟨fun h => (coding numbers X M).tree_injective h, fun h => congrArg _ h⟩

theorem derives_closeMatchRes_keep_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {f : T B (varTy :: Γ) matchResTy} (hused : ((coding numbers X M).tree f).dropAt? 0 = none)
    (out : T B Γ matchResTy) :
    Derives C I hs (closeMatchResJ (lamTerm f) out) ↔ out = mrFreshTerm f := by
  rw [derives_closeMatchRes_iff X M C hadm hclean]
  simp only [closeMatchResSpec, hused]
  exact ⟨fun h => (coding numbers X M).tree_injective h, fun h => congrArg _ h⟩

theorem closeMatchRes_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    (f : T B (varTy :: Γ) matchResTy) :
    ∃! out : T B Γ matchResTy, Derives C I hs (closeMatchResJ (lamTerm f) out) := by
  obtain ⟨out, hout, hder⟩ := closed_closeMatchRes X M (allGroupsClosed_derives X M C hadm) f
  refine ⟨out, hder, fun out' hder' => ?_⟩
  have h1 := (derives_closeMatchRes_iff X M C hadm hclean f out').mp hder'
  exact (coding numbers X M).tree_injective (h1.trans hout.symm)

/-! ### Higher-Order Clause & Entry Matching (`matchClause` & `matchEntryClause`) -/

theorem derives_matchClause_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {cl : T B Γ clauseTy} {arg : T B Γ atomTy}
    (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
    (harg : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree arg))
    (out : T B Γ matchResTy) :
    Derives C I hs (matchClauseJ cl arg b out) ↔
      (coding numbers X M).tree out =
        matchClauseVal (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl) ((coding numbers X M).tree arg) bl hb := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 50 [])
      (.cons 0 ((coding numbers X M).tree cl)
      (.cons 0 ((coding numbers X M).tree arg)
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_matchClause X M (allGroupsClosed_derives X M C hadm)
      (binderClean_of_facts X M hclean) hb hwfB hbl hcl harg
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem matchClause_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {cl : T B Γ clauseTy} {arg : T B Γ atomTy}
    (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
    (harg : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree arg)) :
    ∃! out : T B Γ matchResTy, Derives C I hs (matchClauseJ cl arg b out) := by
  obtain ⟨out, hout, hder⟩ := closed_matchClause X M (allGroupsClosed_derives X M C hadm)
    (binderClean_of_facts X M hclean) hb hwfB hbl hcl harg
  refine ⟨out, hder, fun out' hder' => ?_⟩
  have h1 := (derives_matchClause_iff X M C hadm hclean hb hwfB hbl hcl harg out').mp hder'
  exact (coding numbers X M).tree_injective (h1.trans hout.symm)

theorem derives_matchClause_acyclic (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {cl : T B Γ clauseTy} {arg : T B Γ atomTy}
    (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
    (harg : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree arg))
    {out : T B Γ matchResTy} (hder : Derives C I hs (matchClauseJ cl arg b out)) :
    AcyclicMatchRes ((coding numbers X M).tree out) := by
  rw [(derives_matchClause_iff X M C hadm hclean hb hwfB hbl hcl harg out).mp hder]
  exact acyclic_matchClauseVal _ _ _ _ hb

theorem derives_matchEntryClause_iff (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {e : T B Γ entryTy} {cl : T B Γ clauseTy}
    (he : WFEntry (bvOf (codeFacts X M hs)) ((coding numbers X M).tree e))
    (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
    (out : T B Γ matchResTy) :
    Derives C I hs (matchEntryClauseJ e cl b out) ↔
      (coding numbers X M).tree out =
        matchEntryClauseVal (bvOf (codeFacts X M hs)) ((coding numbers X M).tree e) ((coding numbers X M).tree cl) bl hb := by
  constructor
  · intro hder
    have h := holdsTree_of_derives X M C hadm hclean hder
    change HoldsTree (codeFacts X M hs) (.node (.judgment 51 [])
      (.cons 0 ((coding numbers X M).tree e)
      (.cons 0 ((coding numbers X M).tree cl)
      (.cons 0 ((coding numbers X M).tree b)
      (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
    simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
    exact h bl hb hbl
  · intro hout
    obtain ⟨out', hout', hder'⟩ := closed_matchEntryClause X M (allGroupsClosed_derives X M C hadm)
      (binderClean_of_facts X M hclean) hb hwfB hbl he hcl
    exact ((coding numbers X M).tree_injective (hout.trans hout'.symm)) ▸ hder'

theorem matchEntryClause_total_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    {e : T B Γ entryTy} {cl : T B Γ clauseTy}
    (he : WFEntry (bvOf (codeFacts X M hs)) ((coding numbers X M).tree e))
    (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl)) :
    ∃! out : T B Γ matchResTy, Derives C I hs (matchEntryClauseJ e cl b out) := by
  obtain ⟨out, hout, hder⟩ := closed_matchEntryClause X M (allGroupsClosed_derives X M C hadm)
    (binderClean_of_facts X M hclean) hb hwfB hbl he hcl
  refine ⟨out, hder, fun out' hder' => ?_⟩
  have h1 := (derives_matchEntryClause_iff X M C hadm hclean hb hwfB hbl he hcl out').mp hder'
  exact (coding numbers X M).tree_injective (h1.trans hout.symm)

/-- **Master Totality & Determinism Summary:** every core judgment of `HOClause.module` has a
unique derivable output under `ApartLaw` (and under `EqualityLaw ⊔ ApartLaw`) over arbitrary
nominal `Var`/`Name`/`Value` frames. -/
theorem core_judgments_total_and_unique (hadm : AdmissibleLaws X M I) (hclean : BinderCleanFacts hs)
    {bl : List (Tree × Tree)} (hb : Acyclic bl) (hwfB : WFBindings (bvOf (codeFacts X M hs)) bl)
    {b : T B Γ bindingsTy} (hbl : (coding numbers X M).tree b = encodeBindingsT bl)
    (v : T B Γ varTy) {a c : T B Γ atomTy}
    (ha : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree a))
    (hc : WFAtom (bvOf (codeFacts X M hs)) ((coding numbers X M).tree c))
    {cl : T B Γ clauseTy} (hcl : WFClause (bvOf (codeFacts X M hs)) ((coding numbers X M).tree cl))
    {e : T B Γ entryTy} (he : WFEntry (bvOf (codeFacts X M hs)) ((coding numbers X M).tree e))
    (fAns : T B (varTy :: Γ) answerTy) (fMr : T B (varTy :: Γ) matchResTy) :
    (∃! out, Derives C I hs (lookupVarJ b v out)) ∧
    (∃! out, Derives C I hs (walkJ b a out)) ∧
    (∃! out, Derives C I hs (occursInJ v b a out)) ∧
    (∃! out, Derives C I hs (unifyJ a c b out)) ∧
    (∃! out, Derives C I hs (derefAtomJ b a out)) ∧
    (∃! out, Derives C I hs (wrapValJ a out)) ∧
    (∃! out, Derives C I hs (stripLitJ a out)) ∧
    (∃! out, Derives C I hs (closeFreshJ (lamTerm fAns) out)) ∧
    (∃! out, Derives C I hs (closeMatchResJ (lamTerm fMr) out)) ∧
    (∃! out, Derives C I hs (matchClauseJ cl a b out)) ∧
    (∃! out, Derives C I hs (matchEntryClauseJ e cl b out)) := by
  refine ⟨lookupVar_total_unique X M C hadm hclean hbl v,
          walk_total_unique X M C hadm hclean hb hwfB hbl (.ofAtom ha),
          occursIn_total_unique X M C hadm hclean hb hwfB hbl v (.ofAtom ha),
          unify_total_unique X M C hadm hclean hb hwfB hbl ha hc,
          ?_, ?_, ?_,
          closeFresh_total_unique X M C hadm hclean fAns,
          closeMatchRes_total_unique X M C hadm hclean fMr,
          matchClause_total_unique X M C hadm hclean hb hwfB hbl hcl ha,
          matchEntryClause_total_unique X M C hadm hclean hb hwfB hbl he hcl⟩
  · obtain ⟨out, hout, hder⟩ := closed_derefAtom X M (allGroupsClosed_derives X M C hadm) hb hwfB hbl ha
    exact ⟨out, hder, fun out' h' => (coding numbers X M).tree_injective
      (((derives_derefAtom_iff X M C hadm hclean hb hwfB hbl ha out').mp h').trans hout.symm)⟩
  · obtain ⟨out, hout, hder⟩ := closed_wrapVal X M (allGroupsClosed_derives X M C hadm) ha
    exact ⟨out, hder, fun out' h' => (coding numbers X M).tree_injective
      (((derives_wrapVal_iff X M C hadm hclean ha out').mp h').trans hout.symm)⟩
  · obtain ⟨out, hout, hder⟩ := closed_stripLit X M (allGroupsClosed_derives X M C hadm) ha
    exact ⟨out, hder, fun out' h' => (coding numbers X M).tree_injective
      (((derives_stripLit_iff X M C hadm hclean ha out').mp h').trans hout.symm)⟩

end Adequacy

/-! ## Concrete Non-Vacuity: Positive & Negative Witnesses under `ApartLaw` and `EqualityLaw ⊔ ApartLaw` -/

section ConcreteNonVacuity

/-- Concrete carrier frame with 3 distinct `Var`s, 3 distinct `Name`s, and 3 distinct `Value`s. -/
def B0 : Frame (Constructor.signature Terms Empty) where
  Names := Fin 9
  arity
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => ([], varTy)
    | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => ([], nameTy)
    | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => ([], valueTy)

def X0 : Places Empty where
  all := []
  number e := e.elim
  found e := e.elim
  once _ e _ := e.elim

def M0 : Places B0.Names := Places.fin 9

def decEqTermB0 {Γ : List (Ty H Empty)} {s : Ty H Empty} : DecidableEq (T B0 Γ s) :=
  fun x y =>
    if h : (coding numbers X0 M0).tree x = (coding numbers X0 M0).tree y then
      isTrue ((coding numbers X0 M0).tree_injective h)
    else
      isFalse (fun heq => h (congrArg _ heq))

def C0 : GuardedPremises.Interpretation B0 where
  elements _ _ := @PremiseValues.Classes.equality _ decEqTermB0
  atom _ := none

def vx {Γ : List (Ty H Empty)} : T B0 Γ varTy := .op (.inr (.mk (⟨0, by decide⟩ : Fin 9))) .nil
def vy {Γ : List (Ty H Empty)} : T B0 Γ varTy := .op (.inr (.mk (⟨1, by decide⟩ : Fin 9))) .nil
def vz {Γ : List (Ty H Empty)} : T B0 Γ varTy := .op (.inr (.mk (⟨2, by decide⟩ : Fin 9))) .nil
def nf {Γ : List (Ty H Empty)} : T B0 Γ nameTy := .op (.inr (.mk (⟨3, by decide⟩ : Fin 9))) .nil
def ng {Γ : List (Ty H Empty)} : T B0 Γ nameTy := .op (.inr (.mk (⟨4, by decide⟩ : Fin 9))) .nil
def na {Γ : List (Ty H Empty)} : T B0 Γ nameTy := .op (.inr (.mk (⟨5, by decide⟩ : Fin 9))) .nil
def vk1 {Γ : List (Ty H Empty)} : T B0 Γ valueTy := .op (.inr (.mk (⟨6, by decide⟩ : Fin 9))) .nil
def vk2 {Γ : List (Ty H Empty)} : T B0 Γ valueTy := .op (.inr (.mk (⟨7, by decide⟩ : Fin 9))) .nil
def vk3 {Γ : List (Ty H Empty)} : T B0 Γ valueTy := .op (.inr (.mk (⟨8, by decide⟩ : Fin 9))) .nil

theorem vx_ne_vy {Γ : List (Ty H Empty)} : (vx : T B0 Γ varTy) ≠ vy := by
  intro h; have ht := congrArg (coding numbers X0 M0).tree h; cases ht

theorem nf_ne_ng {Γ : List (Ty H Empty)} : (nf : T B0 Γ nameTy) ≠ ng := by
  intro h; have ht := congrArg (coding numbers X0 M0).tree h; cases ht

theorem tgVar_ne_tgSym {Γ : List (Ty H Empty)} : (tgVarTerm : T B0 Γ atomTagTy) ≠ tgSymTerm := by
  intro h; have := congrArg (coding numbers X0 M0).tree h; cases this

theorem tgVar_ne_tgVal {Γ : List (Ty H Empty)} : (tgVarTerm : T B0 Γ atomTagTy) ≠ tgValTerm := by
  intro h; have := congrArg (coding numbers X0 M0).tree h; cases this

theorem tgVar_ne_tgExpr {Γ : List (Ty H Empty)} : (tgVarTerm : T B0 Γ atomTagTy) ≠ tgExprTerm := by
  intro h; have := congrArg (coding numbers X0 M0).tree h; cases this

theorem tgSym_ne_tgVar {Γ : List (Ty H Empty)} : (tgSymTerm : T B0 Γ atomTagTy) ≠ tgVarTerm :=
  Ne.symm tgVar_ne_tgSym

theorem tgVal_ne_tgVar {Γ : List (Ty H Empty)} : (tgValTerm : T B0 Γ atomTagTy) ≠ tgVarTerm :=
  Ne.symm tgVar_ne_tgVal

theorem tgExpr_ne_tgVar {Γ : List (Ty H Empty)} : (tgExprTerm : T B0 Γ atomTagTy) ≠ tgVarTerm :=
  Ne.symm tgVar_ne_tgExpr

theorem tgBinder_ne_tgVar {Γ : List (Ty H Empty)} : (tgBinderTerm : T B0 Γ atomTagTy) ≠ tgVarTerm := by
  intro h; have := congrArg (coding numbers X0 M0).tree h; cases this

theorem ansVar_outer_ne_inner :
    atVarOuter (ansValTerm (varTerm (.var .zero)) : T B0 [varTy] answerTy) ≠
    atVarInner (ansValTerm (varTerm (.var .zero)) : T B0 [varTy] answerTy) := by
  intro h; have ht := congrArg (coding numbers X0 M0).tree h
  rw [tree_atVarOuter, tree_atVarInner] at ht
  cases ht

set_option smartUnfolding false in
/-- **Concrete Positive Witnesses** (under any admissible law set `I`, e.g. `ApartLaw` or
`EqualityLaw ⊔ ApartLaw`):
1. `consCell (var vx) (var vy)` unifies with `expr [sym nf, val vk1]` producing
   `[(vy, expr [val vk1]), (vx, sym nf)]`;
2. `wrapVal`/`stripLit` round-trip and `aLit` unification transparency;
3. Occurs-check rejection (`unify (var vx) (expr [var vx]) bNil mbNone`);
4. Nominal `binderVar` capture rejection (`occursIn vx bNil x occYes` & `unify (var vx) x bNil mbNone`);
5. Exact 2-rule ν-GC `closeFresh` drop vs keep;
6. Higher-order `matchClause` opening `bind ^x. rule (expr [sym nf, x]) (body x)` against
   `expr [sym nf, val vk1]`, eliminating the fresh binder and closing cleanly to `mrOk bNil (body (val vk1))`. -/
theorem concrete_positive_witnesses {I : Instances Judged B0} (hadm : AdmissibleLaws X0 M0 I) :
    Derives C0 I ([] : Facts Judged B0 [])
      (unifyJ (consCellTerm (varTerm vx) (varTerm vy))
        (exprTerm (aConsTerm (symTerm nf) (aConsTerm (valTerm vk1) aNilTerm))) bNilTerm
        (mbSomeTerm (bConsTerm vy (exprTerm (aConsTerm (valTerm vk1) aNilTerm)) (bConsTerm vx (symTerm nf) bNilTerm)))) ∧
    Derives C0 I ([] : Facts Judged B0 []) (wrapValJ (symTerm nf) (aLitTerm (symTerm nf))) ∧
    Derives C0 I ([] : Facts Judged B0 []) (stripLitJ (aLitTerm (symTerm nf)) (symTerm nf)) ∧
    Derives C0 I ([] : Facts Judged B0 []) (unifyJ (aLitTerm (symTerm nf)) (symTerm nf) bNilTerm (mbSomeTerm bNilTerm)) ∧
    Derives C0 I ([] : Facts Judged B0 [])
      (unifyJ (varTerm vx) (exprTerm (aConsTerm (varTerm vx) aNilTerm)) bNilTerm mbNoneTerm) ∧
    Derives C0 I ([binderVarJ (.var .zero)] : Facts Judged B0 [atomTy])
      (occursInJ vx bNilTerm (.var .zero) occYesTerm) ∧
    Derives C0 I ([binderVarJ (.var .zero)] : Facts Judged B0 [atomTy])
      (unifyJ (varTerm vx) (.var .zero) bNilTerm mbNoneTerm) ∧
    Derives C0 I ([] : Facts Judged B0 [])
      (closeFreshJ (lamTerm (weaken1 (ansValTerm (symTerm nf)))) (ansValTerm (symTerm nf))) ∧
    Derives C0 I ([] : Facts Judged B0 [])
      (closeFreshJ (lamTerm (ansValTerm (varTerm (.var .zero)))) (ansFreshTerm (ansValTerm (varTerm (.var .zero))))) ∧
    Derives C0 I ([] : Facts Judged B0 [])
      (matchClauseJ
        (bindTerm (ruleTerm (exprTerm (aConsTerm (symTerm nf) (aConsTerm (.var .zero) aNilTerm))) (bodyTerm (.var .zero))))
        (exprTerm (aConsTerm (symTerm nf) (aConsTerm (valTerm vk1) aNilTerm)))
        bNilTerm
        (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))) := by
  have G := allGroupsClosed_derives X0 M0 C0 hadm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. consCell (var vx) (var vy) ↔ expr [sym nf, val vk1]
    have hu1 : Derives C0 I ([] : Facts Judged B0 [])
        (unifyJ (varTerm vx) (symTerm nf) bNilTerm (mbSomeTerm (bConsTerm vx (symTerm nf) bNilTerm))) :=
      (G.g3 []).unify _ _ _ _ _ _ _ _ _
        ((G.g1 []).walkVarNil vx) ((G.g1 []).walkSym _ nf)
        ((G.g1 []).tagVar vx) ((G.g1 []).tagSym nf)
        ((G.g3 []).pairKindVarLeft _ (G.apart tgSym_ne_tgVar))
        ((G.g3 []).unifyByKindVarLeft _ _ _ _ _ ((G.g2 []).occursWalkedSym vx _ nf) ((G.g2 []).bindNoOccurs _ _ _))
    have hu2 : Derives C0 I ([] : Facts Judged B0 [])
        (unifyJ (varTerm vy) (exprTerm (aConsTerm (valTerm vk1) aNilTerm)) (bConsTerm vx (symTerm nf) bNilTerm)
          (mbSomeTerm (bConsTerm vy (exprTerm (aConsTerm (valTerm vk1) aNilTerm)) (bConsTerm vx (symTerm nf) bNilTerm)))) := by
      let bx : T B0 [] bindingsTy := bConsTerm vx (symTerm nf) bNilTerm
      have hlu_vy : Derives C0 I ([] : Facts Judged B0 []) (lookupVarJ bx vy luNoneTerm) :=
        (G.g1 []).lookupMiss vx (symTerm nf) bNilTerm vy luNoneTerm ((G.g1 []).lookupNil vy) (G.apart vx_ne_vy)
      have hwalk_vy : Derives C0 I ([] : Facts Judged B0 []) (walkJ bx (varTerm vy) (varTerm vy)) :=
        (G.g1 []).walkVarCons vx (symTerm nf) bNilTerm vy luNoneTerm (varTerm vy) hlu_vy
          ((G.g1 []).walkStepNone bx vy)
      have hocc_k1 : Derives C0 I ([] : Facts Judged B0 []) (occursInJ vy bx (valTerm vk1) occNoTerm) :=
        (G.g2 []).occursIn vy bx (valTerm vk1) (valTerm vk1) occNoTerm
          ((G.g1 []).walkVal bx vk1) ((G.g2 []).occursWalkedVal vy bx vk1)
      have hocc_list : Derives C0 I ([] : Facts Judged B0 [])
          (occursInListJ vy bx (aConsTerm (valTerm vk1) aNilTerm) occNoTerm) :=
        (G.g2 []).occursListCons vy bx (valTerm vk1) aNilTerm occNoTerm occNoTerm
          hocc_k1 ((G.g2 []).occursListNextNo vy bx aNilTerm occNoTerm ((G.g2 []).occursListNil vy bx))
      exact (G.g3 []).unify _ _ _ _ _ _ _ _ _
        hwalk_vy ((G.g1 []).walkExpr _ _) ((G.g1 []).tagVar vy) ((G.g1 []).tagExpr _)
        ((G.g3 []).pairKindVarLeft _ (G.apart tgExpr_ne_tgVar))
        ((G.g3 []).unifyByKindVarLeft _ _ _ _ _ ((G.g2 []).occursWalkedExpr vy _ _ occNoTerm hocc_list)
          ((G.g2 []).bindNoOccurs _ _ _))
    exact (G.g3 []).unify _ _ _ _ _ _ _ _ _
      ((G.g1 []).walkCons _ _ _) ((G.g1 []).walkExpr _ _)
      ((G.g1 []).tagCons _ _) ((G.g1 []).tagExpr _)
      (G.g3 []).pairKindConsExpr
      ((G.g3 []).unifyByKindConsExpr _ _ _ _ _
        ((G.g4 []).unifyConsExprCons _ _ _ _ _ _ _ hu1 ((G.g4 []).unifyThenSome _ _ _ _ hu2)))
  · -- 2a. wrapVal sym
    exact (G.g6 ([] : Facts Judged B0 [])).wrapValSym nf
  · -- 2b. stripLit aLit
    exact (G.g6 ([] : Facts Judged B0 [])).stripLitWrap _ _ ((G.g6 ([] : Facts Judged B0 [])).stripSym nf)
  · -- 2c. aLit transparency in unify
    exact (G.g3 []).unify _ _ _ _ _ _ _ _ _
      ((G.g1 []).walkLit _ _ _ ((G.g1 []).walkSym _ nf)) ((G.g1 []).walkSym _ nf)
      ((G.g1 []).tagSym nf) ((G.g1 []).tagSym nf)
      ((G.g3 []).pairKindSame _ (G.apart tgSym_ne_tgVar))
      ((G.g3 []).unifyByKindSame _ _ _ _ ((G.g4 []).unifySameSymEq nf _))
  · -- 3. occurs-check rejection
    have hocc_x : Derives C0 I ([] : Facts Judged B0 []) (occursInJ vx bNilTerm (varTerm vx) occYesTerm) :=
      (G.g2 []).occursIn vx bNilTerm (varTerm vx) (varTerm vx) occYesTerm
        ((G.g1 []).walkVarNil vx) ((G.g2 []).occursWalkedHit vx bNilTerm)
    have hocc_list : Derives C0 I ([] : Facts Judged B0 [])
        (occursInListJ vx bNilTerm (aConsTerm (varTerm vx) aNilTerm) occYesTerm) :=
      (G.g2 []).occursListCons vx bNilTerm (varTerm vx) aNilTerm occYesTerm occYesTerm
        hocc_x ((G.g2 []).occursListNextYes vx bNilTerm aNilTerm)
    exact (G.g3 []).unify _ _ _ _ _ _ _ _ _
      ((G.g1 []).walkVarNil vx) ((G.g1 []).walkExpr _ _)
      ((G.g1 []).tagVar vx) ((G.g1 []).tagExpr _)
      ((G.g3 []).pairKindVarLeft _ (G.apart tgExpr_ne_tgVar))
      ((G.g3 []).unifyByKindVarLeft _ _ _ _ _ ((G.g2 []).occursWalkedExpr vx _ _ occYesTerm hocc_list)
        ((G.g2 []).bindYesOccurs _ _ _))
  · -- 4a. binderVar occurs check
    have hbv : Derives C0 I ([binderVarJ (.var .zero)] : Facts Judged B0 [atomTy]) (binderVarJ (.var .zero)) :=
      G.hyp List.mem_cons_self
    exact (G.g2 _).occursIn vx bNilTerm (.var .zero) (.var .zero) occYesTerm
      ((G.g1 _).walkBinder _ _ hbv) ((G.g2 _).occursWalkedBinder vx _ _ hbv)
  · -- 4b. binderVar capture rejection in unify
    have hbv : Derives C0 I ([binderVarJ (.var .zero)] : Facts Judged B0 [atomTy]) (binderVarJ (.var .zero)) :=
      G.hyp List.mem_cons_self
    exact (G.g3 _).unify _ _ _ _ _ _ _ _ _
      ((G.g1 _).walkVarNil vx) ((G.g1 _).walkBinder _ _ hbv)
      ((G.g1 _).tagVar vx) ((G.g1 _).tagBinder _ hbv)
      ((G.g3 _).pairKindVarLeft _ (G.apart tgBinder_ne_tgVar))
      ((G.g3 _).unifyByKindVarLeft _ _ _ _ _ ((G.g2 _).occursWalkedBinder vx _ _ hbv)
        ((G.g2 _).bindYesOccurs _ _ _))
  · -- 5a. closeFresh drop (unused binder)
    exact (G.g8 ([] : Facts Judged B0 [])).closeFreshDrop (ansValTerm (symTerm nf))
  · -- 5b. closeFresh keep (used binder)
    exact (G.g8 []).closeFreshKeep _ (G.apart ansVar_outer_ne_inner)
  · -- 6. Higher-order matchClause opening bind ^x, unifying, eliminating x, and ν-GC dropping x
    let pat1 : T B0 [varTy] atomTy := exprTerm (aConsTerm (symTerm nf) (aConsTerm (varTerm (.var .zero)) aNilTerm))
    let rhs1 : T B0 [varTy] bodyTy := bodyTerm (varTerm (.var .zero))
    let arg1 : T B0 [varTy] atomTy := exprTerm (aConsTerm (symTerm nf) (aConsTerm (valTerm vk1) aNilTerm))
    let b1 : T B0 [varTy] bindingsTy := bConsTerm (.var .zero) (valTerm vk1) bNilTerm
    have hu_nf : Derives C0 I ([] : Facts Judged B0 [varTy]) (unifyJ (symTerm nf) (symTerm nf) bNilTerm (mbSomeTerm bNilTerm)) :=
      (G.g3 []).unify _ _ _ _ _ _ _ _ _ ((G.g1 []).walkSym _ nf) ((G.g1 []).walkSym _ nf)
        ((G.g1 []).tagSym nf) ((G.g1 []).tagSym nf)
        ((G.g3 []).pairKindSame _ (G.apart tgSym_ne_tgVar))
        ((G.g3 []).unifyByKindSame _ _ _ _ ((G.g4 []).unifySameSymEq nf _))
    have hu_k1 : Derives C0 I ([] : Facts Judged B0 [varTy]) (unifyJ (varTerm (.var .zero)) (valTerm vk1) bNilTerm (mbSomeTerm b1)) :=
      (G.g3 []).unify _ _ _ _ _ _ _ _ _ ((G.g1 []).walkVarNil (.var .zero)) ((G.g1 []).walkVal _ vk1)
        ((G.g1 []).tagVar (.var .zero)) ((G.g1 []).tagVal vk1)
        ((G.g3 []).pairKindVarLeft _ (G.apart tgVal_ne_tgVar))
        ((G.g3 []).unifyByKindVarLeft _ _ _ _ _ ((G.g2 []).occursWalkedVal _ _ vk1) ((G.g2 []).bindNoOccurs _ _ _))
    have hu_list : Derives C0 I ([] : Facts Judged B0 [varTy])
        (unifyListJ (aConsTerm (symTerm nf) (aConsTerm (varTerm (.var .zero)) aNilTerm))
          (aConsTerm (symTerm nf) (aConsTerm (valTerm vk1) aNilTerm)) bNilTerm (mbSomeTerm b1)) :=
      (G.g4 []).unifyListConsCons _ _ _ _ _ _ _ hu_nf
        ((G.g4 []).unifyListNextSome _ _ _ _
          ((G.g4 []).unifyListConsCons _ _ _ _ _ _ _ hu_k1
            ((G.g4 []).unifyListNextSome _ _ _ _ ((G.g4 []).unifyListNilNil b1))))
    have hu_pat : Derives C0 I ([] : Facts Judged B0 [varTy]) (unifyJ pat1 arg1 bNilTerm (mbSomeTerm b1)) :=
      (G.g3 []).unify _ _ _ _ _ _ _ _ _ ((G.g1 []).walkExpr _ _) ((G.g1 []).walkExpr _ _)
        ((G.g1 []).tagExpr _) ((G.g1 []).tagExpr _)
        ((G.g3 []).pairKindSame _ (G.apart tgExpr_ne_tgVar))
        ((G.g3 []).unifyByKindSame _ _ _ _ ((G.g4 []).unifySameExpr _ _ _ _ hu_list))
    have hmc1 : Derives C0 I ([] : Facts Judged B0 [varTy]) (matchClauseJ (ruleTerm pat1 rhs1) arg1 bNilTerm (mrOkTerm b1 rhs1)) :=
      (G.g8 []).matchClauseRule pat1 rhs1 arg1 bNilTerm (mbSomeTerm b1) (mrOkTerm b1 rhs1) hu_pat
        ((G.g8 []).mkMatchSome b1 rhs1)
    have helim : Derives C0 I ([] : Facts Judged B0 [varTy])
        (elimMatchResJ (.var .zero) (mrOkTerm b1 rhs1) (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))) :=
      (G.g8 []).elimMrOk (.var .zero) b1 rhs1 (luSomeTerm (valTerm vk1)) _
        ((G.g1 []).lookupHit (.var .zero) (valTerm vk1) bNilTerm)
        ((G.g8 []).elimMrOkSome (valTerm vk1) (.var .zero) b1 rhs1 (valTerm vk1) (valTerm vk1) bNilTerm (bodyTerm (valTerm vk1))
          ((G.g5 []).derefVal b1 vk1) ((G.g6 []).wrapValVal vk1)
          ((G.g8 []).elimBindHit (.var .zero) (valTerm vk1) (valTerm vk1) bNilTerm bNilTerm ((G.g8 []).elimBindNil _ _))
          ((G.g7 []).substVarBodyAtom _ _ _ _ ((G.g7 []).substVarHit (.var .zero) (valTerm vk1))))
    have hclose : Derives C0 I ([] : Facts Judged B0 [])
        (closeMatchResJ (lamTerm (weaken1 (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))))
          (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))) :=
      (G.g8 []).closeMatchDrop (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))
    exact (G.g8 []).matchClauseBind
      (ruleTerm (exprTerm (aConsTerm (symTerm nf) (aConsTerm (.var .zero) aNilTerm))) (bodyTerm (.var .zero)))
      (exprTerm (aConsTerm (symTerm nf) (aConsTerm (valTerm vk1) aNilTerm)))
      bNilTerm (mrOkTerm b1 rhs1) (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))
      (mrOkTerm bNilTerm (bodyTerm (valTerm vk1))) hmc1 helim hclose

/-- **Concrete Negative Witnesses** (under any admissible law set `I`):
1. Occurs-check cycle cannot produce any `mbSome b'`;
2. Distinct symbols `nf ≠ ng` cannot produce any `mbSome b'`;
3. `binderVar` capture cannot produce any `mbSome b'`;
4. `closeFresh` on a genuinely used binder cannot drop it to `ansVal (sym nf)`;
5. Lookup in empty `Bindings` cannot produce any `luSome a`. -/
theorem concrete_negative_witnesses {I : Instances Judged B0} (hadm : AdmissibleLaws X0 M0 I) :
    (∀ b' : T B0 [] bindingsTy,
      ¬ Derives C0 I ([] : Facts Judged B0 [])
        (unifyJ (varTerm vx) (exprTerm (aConsTerm (varTerm vx) aNilTerm)) bNilTerm (mbSomeTerm b'))) ∧
    (∀ b' : T B0 [] bindingsTy,
      ¬ Derives C0 I ([] : Facts Judged B0 [])
        (unifyJ (symTerm nf) (symTerm ng) bNilTerm (mbSomeTerm b'))) ∧
    (∀ b' : T B0 [atomTy] bindingsTy,
      ¬ Derives C0 I ([binderVarJ (.var .zero)] : Facts Judged B0 [atomTy])
        (unifyJ (varTerm vx) (.var .zero) bNilTerm (mbSomeTerm b'))) ∧
    ¬ Derives C0 I ([] : Facts Judged B0 [])
        (closeFreshJ (lamTerm (ansValTerm (varTerm (.var .zero)))) (ansValTerm (symTerm nf))) ∧
    (∀ a : T B0 [] atomTy,
      ¬ Derives C0 I ([] : Facts Judged B0 []) (lookupVarJ bNilTerm vx (luSomeTerm a))) := by
  have hpos := concrete_positive_witnesses hadm
  have hwf_nil : ∀ {Γ} {hs : Facts Judged B0 Γ}, WFBindings (bvOf (codeFacts X0 M0 hs)) [] := fun _ h => (nomatch h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Occurs-check cycle cannot unify
    intro b' hder
    have hwf_vx : WFAtom (bvOf (codeFacts X0 M0 ([] : Facts Judged B0 [])))
        ((coding numbers X0 M0).tree (varTerm vx : T B0 [] atomTy)) :=
      .var ((coding numbers X0 M0).tree (vx : T B0 [] varTy))
    have hwf_ex : WFAtom (bvOf (codeFacts X0 M0 ([] : Facts Judged B0 [])))
        ((coding numbers X0 M0).tree (exprTerm (aConsTerm (varTerm vx) aNilTerm) : T B0 [] atomTy)) :=
      .expr (.cons (.var ((coding numbers X0 M0).tree (vx : T B0 [] varTy))) .nil)
    have hu := unify_total_unique X0 M0 C0 hadm binderCleanFacts_nil acyclic_nil hwf_nil (b := bNilTerm) rfl
      hwf_vx hwf_ex
    have h1 := hu.unique hder hpos.2.2.2.2.1
    have ht := congrArg (coding numbers X0 M0).tree h1
    cases ht
  · -- 2. Distinct symbols cannot unify
    intro b' hder
    have h := (derives_unify_iff X0 M0 C0 hadm binderCleanFacts_nil acyclic_nil hwf_nil (b := bNilTerm) rfl
      (a := symTerm nf) (c := symTerm ng) (.sym _) (.sym _) (mbSomeTerm b')).mp hder
    have hne : (coding numbers X0 M0).tree (nf : T B0 [] nameTy) ≠ (coding numbers X0 M0).tree (ng : T B0 [] nameTy) :=
      fun heq => nf_ne_ng ((coding numbers X0 M0).tree_injective heq)
    change mbSomeT ((coding numbers X0 M0).tree b') =
      encodeMaybeBindingsT (unifyVal _ [] acyclic_nil
        (symT ((coding numbers X0 M0).tree (nf : T B0 [] nameTy)))
        (symT ((coding numbers X0 M0).tree (ng : T B0 [] nameTy)))) at h
    rw [unifyVal_sym_sym] at h
    simp only [hne, ite_false] at h
    cases h
  · -- 3. binderVar capture cannot unify
    intro b' hder
    have hclean1 : BinderCleanFacts ([binderVarJ (.var .zero)] : Facts Judged B0 [atomTy]) :=
      ⟨fun h hm => by rcases List.mem_singleton.mp hm with rfl; exact Or.inr (Or.inl ⟨.zero, rfl⟩),
       fun v ⟨_, hl⟩ => by cases List.mem_singleton.mp hl⟩
    have hbv0 : bvOf (codeFacts X0 M0 ([binderVarJ (.var .zero)] : Facts Judged B0 [atomTy])) 0 = true := rfl
    have hu := unify_total_unique X0 M0 C0 hadm hclean1 acyclic_nil hwf_nil (b := bNilTerm) rfl
      (a := varTerm vx) (c := .var .zero) (.var _) (.binder hbv0)
    have h1 := hu.unique hder hpos.2.2.2.2.2.2.1
    have ht := congrArg (coding numbers X0 M0).tree h1
    cases ht
  · -- 4. closeFresh cannot drop used binder
    intro hder
    have hcf := closeFresh_total_unique X0 M0 C0 hadm (binderCleanFacts_nil (B := B0) (Γ := []))
      (ansValTerm (varTerm (.var .zero)) : T B0 [varTy] answerTy)
    have h1 := hcf.unique hder hpos.2.2.2.2.2.2.2.2.1
    have ht := congrArg (coding numbers X0 M0).tree h1
    cases ht
  · -- 5. lookupVar in empty Bindings cannot return luSome
    intro a hder
    have h := (derives_lookupVar_iff X0 M0 C0 hadm binderCleanFacts_nil (bl := []) rfl vx (luSomeTerm a)).mp hder
    cases h

set_option smartUnfolding false in
/-- Non-vacuity instantiation under `ApartLaw`. -/
theorem concrete_nonvacuity_apartLaw :
    Derives C0 ApartLaw ([] : Facts Judged B0 [])
      (matchClauseJ
        (bindTerm (ruleTerm (exprTerm (aConsTerm (symTerm nf) (aConsTerm (.var .zero) aNilTerm))) (bodyTerm (.var .zero))))
        (exprTerm (aConsTerm (symTerm nf) (aConsTerm (valTerm vk1) aNilTerm)))
        bNilTerm (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))) ∧
    (∀ b' : T B0 [] bindingsTy,
      ¬ Derives C0 ApartLaw ([] : Facts Judged B0 [])
        (unifyJ (varTerm vx) (exprTerm (aConsTerm (varTerm vx) aNilTerm)) bNilTerm (mbSomeTerm b'))) :=
  ⟨(concrete_positive_witnesses (admissible_apartLaw X0 M0)).2.2.2.2.2.2.2.2.2,
   (concrete_negative_witnesses (admissible_apartLaw X0 M0)).1⟩

set_option smartUnfolding false in
/-- Non-vacuity instantiation under `EqualityLaw ⊔ ApartLaw`. -/
theorem concrete_nonvacuity_equality_apartLaw :
    Derives C0 (EqualityLaw (js := text.judgments) (B := B0) ⊔ ApartLaw) ([] : Facts Judged B0 [])
      (matchClauseJ
        (bindTerm (ruleTerm (exprTerm (aConsTerm (symTerm nf) (aConsTerm (.var .zero) aNilTerm))) (bodyTerm (.var .zero))))
        (exprTerm (aConsTerm (symTerm nf) (aConsTerm (valTerm vk1) aNilTerm)))
        bNilTerm (mrOkTerm bNilTerm (bodyTerm (valTerm vk1)))) ∧
    (∀ b' : T B0 [] bindingsTy,
      ¬ Derives C0 (EqualityLaw (js := text.judgments) (B := B0) ⊔ ApartLaw) ([] : Facts Judged B0 [])
        (unifyJ (varTerm vx) (exprTerm (aConsTerm (varTerm vx) aNilTerm)) bNilTerm (mbSomeTerm b'))) :=
  ⟨(concrete_positive_witnesses (admissible_equality_apartLaw X0 M0)).2.2.2.2.2.2.2.2.2,
   (concrete_negative_witnesses (admissible_equality_apartLaw X0 M0)).1⟩

end ConcreteNonVacuity

end Mettapedia.Languages.MeTTa.HOClauseAdequacy
