module

public import Mettapedia.GSLT.Compilation.Hosting.FlatRoot
public import Mettapedia.GSLT.Compilation.Hosting.Limits.Undecidable
public import Mettapedia.OSLF.MeTTaIL.PatternCoded

/-!
# The flat root hosting meets every hypothesis of the decision theorem

The hypotheses of `Limits.decidable_of_weak` hold together on a concrete language: the flat root hosting
(`FlatRoot.rowsWeak`, the hosting `rows` of the index's flat root entry) of the ground program `A ~> B` of
`Limits.groundProgram`, which the flat root compiler accepts (`groundProgram_compiles`), on rewriting of bags of atoms by
its compiled rules (`flatRoot_computable`). So the theorem is not vacuous.

**Codes.** An atom is coded structurally (`exprCode`: its constructor's tag paired with the codes of its fields), a bag
of atoms by the sorted list of the codes of its atoms (`bagCode`); both codes are injective. The atom of a pattern
(`RootRewritesOnTheStep.encode`) is computable on codes (`encode_codeComputable`), by structural recursion on
patterns: labels, numerals, optional names, lists of names and lists of atoms are computable on codes.

**The hypotheses.** A term `a` is hosted by the one-atom bag `{encode a}`, the only state related to it, so the host
is computable on codes, and `related` and `shows` are decidable on codes by comparing codes; the potential is zero.
The source steps of the ground program are exactly `A` to `B` (`groundProgram_step_iff`), so at a one-atom bag the
successors of rewriting by the compiled rules are listed by comparing the bag with the atom of `A`
(`groundNext_spec`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Limits

open Mettapedia.Computability
open Mettapedia.GSLT
open Mettapedia.GSLT.ComputabilityClasses
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises sides_of_step step_of_instance)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep

/-! ## Codes of atoms and bags -/

/-- **The structural code of an atom**: its constructor's tag paired with the codes of its fields. -/
def exprCode : Expr → ℕ
  | .sym k => Nat.pair 0 k
  | .app f a => Nat.pair 1 (Nat.pair (exprCode f) (exprCode a))
  | .name n => Nat.pair 2 n
  | .code e => Nat.pair 3 (exprCode e)

theorem exprCode_injective : Function.Injective exprCode := by
  intro left
  induction left with
  | sym k => intro right same; cases right <;> simp_all [exprCode]
  | app f a ihf iha =>
      intro right same
      cases right with
      | app g b =>
          simp only [exprCode, Nat.pair_eq_pair, true_and] at same
          rw [ihf same.1, iha same.2]
      | _ => simp [exprCode] at same
  | name n => intro right same; cases right <;> simp_all [exprCode]
  | code e ih =>
      intro right same
      cases right with
      | code e' =>
          simp only [exprCode, Nat.pair_eq_pair, true_and] at same
          rw [ih same]
      | _ => simp [exprCode] at same

/-- Atoms, coded structurally. -/
@[instance_reducible] def exprCoded : Coded Expr := ⟨exprCode⟩

attribute [local instance] exprCoded

/-- **The code of a bag of atoms**: the sorted list of the codes of its atoms. -/
def bagCode (M : Multiset Expr) : ℕ := Encodable.encode ((M.map exprCode).sort)

theorem bagCode_injective : Function.Injective bagCode := by
  intro M N same
  have sorted : (M.map exprCode).sort = (N.map exprCode).sort := Encodable.encode_injective same
  have mapped : M.map exprCode = N.map exprCode := by
    have := congrArg (fun l : List ℕ => (l : Multiset ℕ)) sorted
    simpa only [Multiset.sort_eq] using this
  exact Multiset.map_injective exprCode_injective mapped

theorem bagCode_singleton (e : Expr) : bagCode {e} = Nat.succ (Nat.pair (exprCode e) 0) := by
  simp [bagCode, Multiset.sort_singleton, Encodable.encode_list_cons, Encodable.encode_list_nil]

/-- Bags of atoms under rewriting, coded by `bagCode`, scoped to `Hosting.Limits`. -/
scoped instance rewritingCoded (rules : List SRule) : Coded (rewriting rules).Term := ⟨bagCode⟩

/-- The terms of the flat root source, coded as patterns, scoped to `Hosting.Limits`. -/
scoped instance rootSourceCoded (relEnv : RelationEnv) (language : LanguageDef.Source) :
    Coded (sourceSystem relEnv language).Term :=
  inferInstanceAs (Coded Pattern)

/-! ## Atoms are computable on codes -/

section Atoms

variable {α : Type*} [Coded α]

private theorem tagged_atom {β : Type*} [Coded β] (tag : ℕ) {fields : α → β} {build : α → Expr}
    (computable : CodeComputable fields) (built : ∀ x, exprCode (build x) = Nat.pair tag (code (fields x))) :
    CodeComputable build := by
  obtain ⟨track, trackComputable, tracks⟩ := computable
  exact ⟨fun n => Nat.pair tag (track n), Primrec₂.natPair.to_comp.comp (Computable.const tag) trackComputable,
    fun x => by
      show Nat.pair tag (track (code x)) = exprCode (build x)
      rw [tracks, built]⟩

theorem sym_codeComputable {k : α → ℕ} (computable : CodeComputable k) :
    CodeComputable fun x => Expr.sym (k x) :=
  tagged_atom 0 computable fun _ => rfl

theorem app_codeComputable {f g : α → Expr} (hf : CodeComputable f) (hg : CodeComputable g) :
    CodeComputable fun x => Expr.app (f x) (g x) :=
  tagged_atom 1 (hf.pair hg) fun _ => rfl

theorem charListCode_eq_encode (chars : List Char) :
    charListCode chars = Encodable.encode (chars.map Char.toNat) := by
  induction chars with
  | nil => rfl
  | cons c cs ih => simp [charListCode, ih, Encodable.encode_list_cons]

theorem charsCode_eq_foldr (chars : List Char) :
    charsCode chars = (chars.map Char.toNat).foldr (fun k rest => k + 1 + 1114113 * rest) 0 := by
  induction chars with
  | nil => rfl
  | cons c cs ih => simp [charsCode, ih]

theorem labelCode_codeComputable : CodeComputable labelCode := by
  have chars : CodeComputable fun s : String => s.toList.map Char.toNat :=
    ⟨id, Computable.id, fun s => by
      show stringCode s = code (s.toList.map Char.toNat)
      rw [code_list, list_map_code_nat, stringCode, charListCode_eq_encode]⟩
  have step : CodeComputable fun input : String × ℕ × ℕ => input.2.1 + 1 + 1114113 * input.2.2 :=
    CodeComputable.nat_add (CodeComputable.nat_add (CodeComputable.fst.comp CodeComputable.snd)
      (CodeComputable.const 1)) (CodeComputable.nat_mul (CodeComputable.const 1114113)
        (CodeComputable.snd.comp CodeComputable.snd))
  exact (CodeComputable.list_foldr (step := fun _ k rest => k + 1 + 1114113 * rest) chars (CodeComputable.const 0)
    step).of_eq fun s => by
    simp only [labelCode, charsCode_eq_foldr]

theorem numeral_eq_iterate (n : ℕ) : numeral n = (Expr.app (.sym 1))^[n] (.sym 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem numeral_codeComputable {count : α → ℕ} (computable : CodeComputable count) :
    CodeComputable fun x => numeral (count x) :=
  (CodeComputable.iterate computable (sym_codeComputable (CodeComputable.const 0))
    (app_codeComputable (sym_codeComputable (CodeComputable.const 1)) CodeComputable.snd)).of_eq
    fun x => (numeral_eq_iterate (count x)).symm

theorem optionRow_codeComputable : CodeComputable optionRow := by
  obtain ⟨label, labelComputable, labels⟩ := labelCode_codeComputable
  refine ⟨fun n => _root_.cond (n.unpair.1 == 0) (Nat.pair 0 0) (Nat.pair 3 (Nat.pair 0 (label n.unpair.2))), ?_,
    fun binder => ?_⟩
  · exact Computable.cond ((Primrec.beq.to_comp).comp (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
      (Computable.const 0)) (Computable.const _)
      (Primrec₂.natPair.to_comp.comp (Computable.const 3) (Primrec₂.natPair.to_comp.comp (Computable.const 0)
        (labelComputable.comp (Primrec.snd.to_comp.comp Primrec.unpair.to_comp))))
  · cases binder with
    | none => rfl
    | some name =>
        have tracked : label (code name) = labelCode name := labels name
        simp only [code_optionString, optionStringCode, Nat.unpair_pair]
        show _root_.cond ((1 : ℕ) == 0) _ _ = exprCode (optionRow (some name))
        simp only [optionRow, exprCode]
        rw [← tracked]
        rfl

theorem namesRow_eq_foldr (names : List String) :
    namesRow names = names.foldr (fun name row => .app (.sym (labelCode name)) row) (.sym 0) := by
  induction names <;> simp_all [namesRow]

theorem namesRow_codeComputable : CodeComputable namesRow :=
  (CodeComputable.list_foldr CodeComputable.id (CodeComputable.const (Expr.sym 0))
    (app_codeComputable (sym_codeComputable (labelCode_codeComputable.comp
      (CodeComputable.fst.comp CodeComputable.snd))) (CodeComputable.snd.comp CodeComputable.snd))).of_eq
    fun names => (namesRow_eq_foldr names).symm

/-- A list of atoms as one atom. -/
def listAtom (atoms : List Expr) : Expr := atoms.foldr (fun atom rest => .app atom rest) (.sym 0)

theorem listAtom_map_encode (patterns : List Pattern) : listAtom (patterns.map encode) = encodeList patterns := by
  induction patterns with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, listAtom, List.foldr_cons] at ih ⊢; rw [ih]; rfl

theorem listAtom_codeComputable {atoms : α → List Expr} (computable : CodeComputable atoms) :
    CodeComputable fun x => listAtom (atoms x) :=
  CodeComputable.list_foldr computable (CodeComputable.const (Expr.sym 0))
    (app_codeComputable (CodeComputable.fst.comp CodeComputable.snd) (CodeComputable.snd.comp CodeComputable.snd))

theorem collectionCode_codeComputable : CodeComputable fun kind : CollType => collectionCode kind :=
  ⟨id, Computable.id, fun _ => rfl⟩

end Atoms

/-- **The atom of a pattern from the atoms of its parts.** -/
def encodeNode : Pattern → List Expr → Expr
  | .bvar index, _ => .app (.sym 0) (numeral index)
  | .fvar name, _ => .app (.sym 1) (.sym (labelCode name))
  | .apply label _, atoms => .app (.sym 2) (.app (.sym (labelCode label)) (listAtom atoms))
  | .lambda binder _, atoms => .app (.sym 3) (.app (optionRow binder) (atoms.getD 0 (.sym 0)))
  | .multiLambda arity binders _, atoms =>
      .app (.sym 4) (.app (numeral arity) (.app (namesRow binders) (atoms.getD 0 (.sym 0))))
  | .subst _ _, atoms => .app (.sym 5) (.app (atoms.getD 0 (.sym 0)) (atoms.getD 1 (.sym 0)))
  | .collection kind _ rest, atoms =>
      .app (.sym 6) (.app (.sym (collectionCode kind)) (.app (listAtom atoms) (optionRow rest)))

theorem encode_eq_node (p : Pattern) : encode p = encodeNode p ((parts p).map encode) := by
  cases p <;> simp [encode, encodeNode, parts, listAtom_map_encode]

theorem underCalls_map (q : ℕ) (p : Pattern) (f : Pattern → Expr) :
    (underCalls (fun q _ => q) q p).map (fun call => f call.2) = (parts p).map f := by
  simp only [underCalls, List.map_map]
  have composed : ((fun call : ℕ × Pattern => f call.2) ∘ fun part : ℕ × Pattern => (q, part.2)) =
      f ∘ Prod.snd := rfl
  rw [composed, ← List.map_map, List.map_snd_zip (le_of_eq (partBinders_length p).symm)]

theorem encodeNode_codeComputable :
    CodeComputable fun input : ℕ × Pattern × List Expr => encodeNode input.2.1 input.2.2 := by
  have cases := CodeComputable'.casesOn (α := ℕ × Pattern × List Expr) (β := Expr)
    (pattern := fun input => input.2.1)
    (onBVar := fun _ index => Expr.app (.sym 0) (numeral index))
    (onFVar := fun _ name => Expr.app (.sym 1) (.sym (labelCode name)))
    (onApply := fun input label _ => Expr.app (.sym 2) (.app (.sym (labelCode label)) (listAtom input.2.2)))
    (onLambda := fun input binder _ => Expr.app (.sym 3) (.app (optionRow binder) (input.2.2.getD 0 (.sym 0))))
    (onMultiLambda := fun input arity binders _ =>
      Expr.app (.sym 4) (.app (numeral arity) (.app (namesRow binders) (input.2.2.getD 0 (.sym 0)))))
    (onSubst := fun input _ _ => Expr.app (.sym 5) (.app (input.2.2.getD 0 (.sym 0)) (input.2.2.getD 1 (.sym 0))))
    (onCollection := fun input kind _ rest =>
      Expr.app (.sym 6) (.app (.sym (collectionCode kind)) (.app (listAtom input.2.2) (optionRow rest))))
    (CodeComputable.fst.comp CodeComputable.snd)
    (app_codeComputable (sym_codeComputable (CodeComputable.const 0)) (numeral_codeComputable CodeComputable.snd))
    (app_codeComputable (sym_codeComputable (CodeComputable.const 1))
      (sym_codeComputable (labelCode_codeComputable.comp CodeComputable.snd)))
    (app_codeComputable (sym_codeComputable (CodeComputable.const 2))
      (app_codeComputable (sym_codeComputable (labelCode_codeComputable.comp
        (CodeComputable.fst.comp CodeComputable.snd)))
        (listAtom_codeComputable (CodeComputable.snd.comp (CodeComputable.snd.comp CodeComputable.fst)))))
    (app_codeComputable (sym_codeComputable (CodeComputable.const 3))
      (app_codeComputable (optionRow_codeComputable.comp (CodeComputable.fst.comp CodeComputable.snd))
        (CodeComputable.list_getD (Expr.sym 0) (CodeComputable.snd.comp (CodeComputable.snd.comp CodeComputable.fst))
          (CodeComputable.const 0))))
    (app_codeComputable (sym_codeComputable (CodeComputable.const 4))
      (app_codeComputable (numeral_codeComputable (CodeComputable.fst.comp CodeComputable.snd))
        (app_codeComputable (namesRow_codeComputable.comp
          (CodeComputable.fst.comp (CodeComputable.snd.comp CodeComputable.snd)))
          (CodeComputable.list_getD (Expr.sym 0)
            (CodeComputable.snd.comp (CodeComputable.snd.comp CodeComputable.fst)) (CodeComputable.const 0)))))
    (app_codeComputable (sym_codeComputable (CodeComputable.const 5))
      (app_codeComputable
        (CodeComputable.list_getD (Expr.sym 0) (CodeComputable.snd.comp (CodeComputable.snd.comp CodeComputable.fst))
          (CodeComputable.const 0))
        (CodeComputable.list_getD (Expr.sym 0) (CodeComputable.snd.comp (CodeComputable.snd.comp CodeComputable.fst))
          (CodeComputable.const 1))))
    (app_codeComputable (sym_codeComputable (CodeComputable.const 6))
      (app_codeComputable (sym_codeComputable (collectionCode_codeComputable.comp
        (CodeComputable.fst.comp CodeComputable.snd)))
        (app_codeComputable (listAtom_codeComputable (CodeComputable.snd.comp
          (CodeComputable.snd.comp CodeComputable.fst)))
          (optionRow_codeComputable.comp (CodeComputable.snd.comp (CodeComputable.snd.comp CodeComputable.snd))))))
  exact cases.of_eq fun input => by
    rcases input with ⟨q, p, atoms⟩
    cases p <;> rfl

/-- **The atom of a pattern is computable on codes.** -/
theorem encode_codeComputable : CodeComputable encode := by
  have value : CodeComputable₂ fun (_ : ℕ) (p : Pattern) => encode p :=
    CodeComputable'.structural (calls := underCalls (fun q _ => q))
      (combine := fun _ p atoms => encodeNode p atoms)
      (fun q p => by rw [underCalls_map]; exact encode_eq_node p)
      (underCalls_smaller _)
      (CodeComputable'.underCalls_codeComputable (Computable.fst : Computable₂ fun (q _ : ℕ) => q))
      encodeNode_codeComputable
  exact (value.comp ((CodeComputable.const 0).pair CodeComputable.id)).of_eq fun _ => rfl

/-! ## The ground program on the flat root compiler -/

/-- **The flat root compiler accepts the ground program.** -/
theorem groundProgram_compiles : ∃ schemas, compile groundProgram = .ok schemas := by
  simp [compile, groundProgram, groundRule, LanguageDef.Source.hasAlgebraDeclarations, lowerRules, lowerRule, lower?,
    lowerList?, freeVars, ruleDepthAligned, depthAligned, depthAlignedList]

/-- **The steps of the ground program**: `A` steps to `B`, and nothing else steps. -/
theorem groundProgram_step_iff (relEnv : RelationEnv) (a b : Pattern) :
    Step (engineBasePremises relEnv) groundProgram a b ↔ a = .apply "A" [] ∧ b = .apply "B" [] := by
  obtain ⟨schemas, compiled⟩ := groundProgram_compiles
  have plain := compile_plain compiled
  constructor
  · intro stepped
    obtain ⟨rule, member, bindings, sourceIs, targetIs⟩ := sides_of_step plain
      (fun rule member => by
        obtain ⟨schema, _, origin⟩ := exists_schema (compile_origins compiled) member
        exact matchCorrect_of_lower _ _ origin.left) stepped
    simp only [groundProgram, List.mem_singleton] at member
    subst member
    simp only [groundRule, applyBindings] at sourceIs targetIs
    exact ⟨by simpa using sourceIs, by simpa using targetIs⟩
  · rintro ⟨rfl, rfl⟩
    simpa [groundRule, applyBindings] using
      step_of_instance (relEnv := relEnv) plain (rule := groundRule) (by simp [groundProgram])
        (by simp [groundRule, isMatchCorrectAux, isMatchCorrectListAux])
        (by simp [groundRule, isMatchCorrectAux, isMatchCorrectListAux]) (by simp [groundRule, freeVars]) []

/-- The successors of a one-atom bag under the compiled rules of the ground program. -/
def groundNext (M : Multiset Expr) : List (Multiset Expr) :=
  if M = {encode (.apply "A" [])} then [{encode (.apply "B" [])}] else []

theorem groundNext_codeComputable (schemas : List (Tm × Tm)) :
    CodeComputable (α := (rewriting (rootRules schemas)).Term) (β := List (rewriting (rootRules schemas)).Term)
      groundNext := by
  refine ⟨fun n => _root_.cond (n == bagCode {encode (.apply "A" [])})
      (Encodable.encode [bagCode {encode (.apply "B" [])}]) 0,
    Computable.cond ((Primrec.beq.to_comp).comp Computable.id (Computable.const _)) (Computable.const _)
      (Computable.const _), fun M => ?_⟩
  show _root_.cond (bagCode M == bagCode {encode (.apply "A" [])}) _ _ = Encodable.encode ((groundNext M).map bagCode)
  by_cases same : @Eq (Multiset Expr) M {encode (.apply "A" [])}
  · subst same
    simp [groundNext]
  · have different : bagCode M ≠ bagCode {encode (.apply "A" [])} := fun equal => same (bagCode_injective equal)
    have test : (bagCode M == bagCode {encode (.apply "A" [])}) = false := by simpa using different
    rw [test]
    simp [groundNext, same]

theorem groundNext_spec (relEnv : RelationEnv) {schemas : List (Tm × Tm)}
    (compiled : compile groundProgram = .ok schemas) (a : Pattern) (t' : Multiset Expr) :
    t' ∈ groundNext {encode a} ↔ Rewrites (rootRules schemas) {encode a} t' := by
  rw [rewrites_rootRules_iff]
  constructor
  · intro member
    unfold groundNext at member
    split_ifs at member with isA
    · have aIs : a = .apply "A" [] := encode_injective (Multiset.singleton_inj.mp isA)
      subst aIs
      rw [List.mem_singleton.mp member]
      exact ⟨_, rootStep_of_step compiled ((groundProgram_step_iff relEnv _ _).mpr ⟨rfl, rfl⟩), rfl⟩
    · exact absurd member List.not_mem_nil
  · rintro ⟨e', rooted, rfl⟩
    obtain ⟨b, stepped, rfl⟩ := rootStep_image (relEnv := relEnv) compiled rooted
    obtain ⟨rfl, rfl⟩ := (groundProgram_step_iff relEnv a b).mp stepped
    simp [groundNext]

/-! ## Every hypothesis, on the flat root hosting -/

/-- **The flat root hosting of the ground program meets every hypothesis of `decidable_of_weak`**: the successors of
rewriting by the compiled rules are listed at every related state by a function computable on codes, and the data of
the hosting are computable on codes; so the theorem applies, and decides the steps of the ground program. -/
theorem flatRoot_computable (relEnv : RelationEnv) :
    ∃ (schemas : List (Tm × Tm)) (compiled : compile groundProgram = .ok schemas),
      (∃ next : (rewriting (rootRules schemas)).Term → List (rewriting (rootRules schemas)).Term,
        CodeComputable next ∧ ∀ ⦃a : (sourceSystem relEnv groundProgram).Term⦄
          ⦃t : (rewriting (rootRules schemas)).Term⦄, (FlatRoot.rowsWeak relEnv compiled).related a t →
            ∀ t', t' ∈ next t ↔ (rewriting (rootRules schemas)).Step t t') ∧
      ComputableData (FlatRoot.rowsWeak relEnv compiled) ∧
      DecidableSteps (sourceSystem relEnv groundProgram) := by
  obtain ⟨schemas, compiled⟩ := groundProgram_compiles
  obtain ⟨encodeTrack, encodeComputable, encodeTracks⟩ := encode_codeComputable
  let host : (sourceSystem relEnv groundProgram).Term → (rewriting (rootRules schemas)).Term :=
    fun a => ({encode a} : Multiset Expr)
  have hostComputable : CodeComputable host :=
    ⟨fun n => Nat.succ (Nat.pair (encodeTrack n) 0),
      Primrec.succ.to_comp.comp (Primrec₂.natPair.to_comp.comp encodeComputable (Computable.const 0)),
      fun a => by
        show Nat.succ (Nat.pair (encodeTrack (code a)) 0) = bagCode {encode a}
        rw [bagCode_singleton]
        exact congrArg (fun n => Nat.succ (Nat.pair n 0)) (encodeTracks a)⟩
  have hosted : ∀ a, (FlatRoot.rowsWeak relEnv compiled).related a (host a) := fun _ => rfl
  have rowDecidable : DecidableOnCodes (fun (a : (sourceSystem relEnv groundProgram).Term)
      (M : (rewriting (rootRules schemas)).Term) => @Eq (Multiset Expr) M {encode a}) := by
    obtain ⟨hostTrack, hostTrackComputable, hostTracks⟩ := hostComputable
    refine ⟨fun pair => pair.2 == hostTrack pair.1,
      (Primrec.beq.to_comp).comp Computable.snd (hostTrackComputable.comp Computable.fst), fun a M => ?_⟩
    show (bagCode M == hostTrack (code a)) = true ↔ @Eq (Multiset Expr) M {encode a}
    rw [hostTracks a, beq_iff_eq]
    exact ⟨fun same => bagCode_injective same, fun same => congrArg bagCode same⟩
  have data : ComputableData (FlatRoot.rowsWeak relEnv compiled) :=
    ⟨⟨host, hostComputable, hosted⟩, rowDecidable, rowDecidable, CodeComputable.const 0⟩
  have lists : ∀ ⦃a : (sourceSystem relEnv groundProgram).Term⦄ ⦃t : (rewriting (rootRules schemas)).Term⦄,
      (FlatRoot.rowsWeak relEnv compiled).related a t →
        ∀ t', t' ∈ groundNext t ↔ (rewriting (rootRules schemas)).Step t t' := by
    intro a t related t'
    have isAtom : @Eq (Multiset Expr) t {encode a} := related
    rw [isAtom]
    exact groundNext_spec relEnv compiled a t'
  exact ⟨schemas, compiled, ⟨groundNext, groundNext_codeComputable schemas, lists⟩, data,
    decidable_of_weak _ (groundNext_codeComputable schemas) lists hostComputable hosted rowDecidable rowDecidable
      (CodeComputable.const 0)⟩

#print axioms exprCode_injective
#print axioms bagCode_injective
#print axioms encode_codeComputable
#print axioms groundProgram_compiles
#print axioms groundProgram_step_iff
#print axioms groundNext_spec
#print axioms flatRoot_computable

end Mettapedia.GSLT.Compilation.Hosting.Limits
