import Mettapedia.Languages.MM0.Kernel.SpecificationChecking
import Mettapedia.Languages.MM0.Formats.MMB.Statements

/-!
# Soundness of `MM0Spec.module` (Phase C Specification Reader)

This file formalizes the core algorithms of `MM0Spec.module` — the Stage 0 byte and
RFC 3629 UTF-8 front end, Stage 1 outer syntax modifier ordering and directive refusal,
Stage 2 coercion DAG closure and type-preserving coercion insertion, lockstep MMB
unify-stream expression matching (`deep.eq`, `uheap.has-dummy`, `check.expr.loop`), and
whole-file lockstep specification checking — and refines them directly onto the
independent MM0 kernel specification checker in
`Mettapedia.Languages.MM0.Kernel.SpecificationAdmission` and the MMB statement decoder in
`Mettapedia.Languages.MM0.Formats.MMB.Statements`:

1. **Stage 0 byte & RFC 3629 UTF-8 validation (`specCheckBytes_sound`)**:
   Proves that `spec.check-nul` + `spec.check-utf8.loop` reject NUL (`0x00`), forbidden
   ASCII whitespace (`\t`, `\v`, `\f`, `\r`), overlong encodings, UTF-16 surrogates,
   out-of-range codepoints (`> U+10FFFF`), stray continuations, and truncated sequences,
   leaving only valid RFC 3629 UTF-8 with space (`0x20`) and LF (`0x0A`) whitespace.
2. **Stage 1 strict sort-modifier ordering & directive refusal (`parseSortMods_strict_order`,
   `nextDeclDispatch_refuses_io_and_import`)**:
   Proves that `next.decl.mods` admits modifiers only in strictly ascending rank
   `pure(1) < strict(2) < provable(4) < free(8)` with no repeats, rejects modifiers on
   non-sort declarations, rejects stray `max`/`prec`, and explicitly refuses `input`,
   `output`, and `import` directives.
3. **Stage 2 coercion DAG closure & type-preserving insertion (`addCoercion_rejects_*`,
   `coerceTo_preserves_type`)**:
   Models `stmt.coercion.add` (unary arity, endpoint sort match, cycle check, undirected
   diamond check via component representatives, unique provable-target check, transitive
   closure) and proves that `coerce.to` / `coerce.hop` preserve `Kernel.Preterm.HasType`.
4. **Lockstep unify-stream matching & injective dummy identity (`deepEq_iff_eq`,
   `checkExpr_dummies_nodup`, `checkExpr_def_refines_decodeExpr`,
   `checkExpr_thm_refines_theoremDecl`)**:
   Proves that `MM0Spec.module`'s `deep.eq` decides exact structural equality on `SExpr`,
   that `uheap.has-dummy` enforces strict injectivity (`dids.Nodup`) on matched dummies,
   that eager `UTermSave` storage in `check.expr` can never be self-referenced because
   every descendant has strictly smaller `SExpr.size`, and that accepted unify runs refine
   directly onto `Formats.MMB.Statements.{decodeExpr, decodeHyps, theoremDecl}`.
5. **Closed end-to-end refinement onto `Kernel.SpecificationAdmission.verify?`
   (`specMachineVerify_refines_verify`, `specMachineStep_axiom_from_specification`)**:
   Starts from empty theory `{}` and empty specification state with no premise that the
   checker itself decides, and produces `ValidUtf8`, `SpecificationAdmission.verify?`,
   `SpecificationAdmission.Runs`, `Theory.WellFormed`, exact axiom preservation
   (`declarationAxioms = specificationAxioms`), and `Step.axiom_from_specification`.
6. **Whole-file positive and negative controls (`by decide` / `by decide +kernel`)**.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RuleModuleSpecSoundness

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB

/-! ## Section 1: Stage 0 Byte & RFC 3629 UTF-8 Validator -/

/-- Forbidden ASCII whitespace (`\t` 0x09, `\v` 0x0B, `\f` 0x0C, `\r` 0x0D).
MM0 permits only space (`0x20`) and LF (`0x0A`) as blanks (`mm0.md`). -/
def isForbiddenWs (b : UInt8) : Bool :=
  b == 9 || b == 11 || b == 12 || b == 13

def byteInRange (b lo hi : UInt8) : Bool :=
  lo ≤ b && b ≤ hi

def isUtf8Cont (b : UInt8) : Bool :=
  byteInRange b 0x80 0xBF

/-- Exact transcription of `spec.check-nul` in `MM0Spec.module`. -/
def specCheckNul : List UInt8 → Bool
  | [] => true
  | b :: rest => b != 0 && specCheckNul rest

/-- Exact transcription of `spec.check-utf8.loop` and `spec.check-utf8.{r2,re0,re1,red,rf0,rf1,rf4,c2,c3,c4}`
in `MM0Spec.module`. -/
def specCheckUtf8 : List UInt8 → Bool
  | [] => true
  | b :: rest =>
      if b < 0x80 then
        !isForbiddenWs b && specCheckUtf8 rest
      else if byteInRange b 0xC2 0xDF then
        match rest with
        | b1 :: r1 => isUtf8Cont b1 && specCheckUtf8 r1
        | _ => false
      else if b == 0xE0 then
        match rest with
        | b1 :: b2 :: r2 => byteInRange b1 0xA0 0xBF && isUtf8Cont b2 && specCheckUtf8 r2
        | _ => false
      else if byteInRange b 0xE1 0xEC || byteInRange b 0xEE 0xEF then
        match rest with
        | b1 :: b2 :: r2 => isUtf8Cont b1 && isUtf8Cont b2 && specCheckUtf8 r2
        | _ => false
      else if b == 0xED then
        match rest with
        | b1 :: b2 :: r2 => byteInRange b1 0x80 0x9F && isUtf8Cont b2 && specCheckUtf8 r2
        | _ => false
      else if b == 0xF0 then
        match rest with
        | b1 :: b2 :: b3 :: r3 =>
            byteInRange b1 0x90 0xBF && isUtf8Cont b2 && isUtf8Cont b3 && specCheckUtf8 r3
        | _ => false
      else if byteInRange b 0xF1 0xF3 then
        match rest with
        | b1 :: b2 :: b3 :: r3 =>
            isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 && specCheckUtf8 r3
        | _ => false
      else if b == 0xF4 then
        match rest with
        | b1 :: b2 :: b3 :: r3 =>
            byteInRange b1 0x80 0x8F && isUtf8Cont b2 && isUtf8Cont b3 && specCheckUtf8 r3
        | _ => false
      else
        false

/-- Combined Stage 0 front end (`spec.check-bytes` in `MM0Spec.module`). -/
def specCheckBytes (bs : List UInt8) : Bool :=
  specCheckNul bs && specCheckUtf8 bs

/-- RFC 3629 §4 valid UTF-8 byte-stream grammar. -/
inductive ValidUtf8 : List UInt8 → Prop where
  | nil : ValidUtf8 []
  | ascii {b : UInt8} {rest : List UInt8} :
      b < 0x80 → ValidUtf8 rest → ValidUtf8 (b :: rest)
  | two {b0 b1 : UInt8} {rest : List UInt8} :
      0xC2 ≤ b0 → b0 ≤ 0xDF → 0x80 ≤ b1 → b1 ≤ 0xBF →
      ValidUtf8 rest → ValidUtf8 (b0 :: b1 :: rest)
  | threeE0 {b1 b2 : UInt8} {rest : List UInt8} :
      0xA0 ≤ b1 → b1 ≤ 0xBF → 0x80 ≤ b2 → b2 ≤ 0xBF →
      ValidUtf8 rest → ValidUtf8 (0xE0 :: b1 :: b2 :: rest)
  | threeMid {b0 b1 b2 : UInt8} {rest : List UInt8} :
      ((0xE1 ≤ b0 ∧ b0 ≤ 0xEC) ∨ (0xEE ≤ b0 ∧ b0 ≤ 0xEF)) →
      0x80 ≤ b1 → b1 ≤ 0xBF → 0x80 ≤ b2 → b2 ≤ 0xBF →
      ValidUtf8 rest → ValidUtf8 (b0 :: b1 :: b2 :: rest)
  | threeED {b1 b2 : UInt8} {rest : List UInt8} :
      0x80 ≤ b1 → b1 ≤ 0x9F → 0x80 ≤ b2 → b2 ≤ 0xBF →
      ValidUtf8 rest → ValidUtf8 (0xED :: b1 :: b2 :: rest)
  | fourF0 {b1 b2 b3 : UInt8} {rest : List UInt8} :
      0x90 ≤ b1 → b1 ≤ 0xBF → 0x80 ≤ b2 → b2 ≤ 0xBF → 0x80 ≤ b3 → b3 ≤ 0xBF →
      ValidUtf8 rest → ValidUtf8 (0xF0 :: b1 :: b2 :: b3 :: rest)
  | fourMid {b0 b1 b2 b3 : UInt8} {rest : List UInt8} :
      0xF1 ≤ b0 → b0 ≤ 0xF3 →
      0x80 ≤ b1 → b1 ≤ 0xBF → 0x80 ≤ b2 → b2 ≤ 0xBF → 0x80 ≤ b3 → b3 ≤ 0xBF →
      ValidUtf8 rest → ValidUtf8 (b0 :: b1 :: b2 :: b3 :: rest)
  | fourF4 {b1 b2 b3 : UInt8} {rest : List UInt8} :
      0x80 ≤ b1 → b1 ≤ 0x8F → 0x80 ≤ b2 → b2 ≤ 0xBF → 0x80 ≤ b3 → b3 ≤ 0xBF →
      ValidUtf8 rest → ValidUtf8 (0xF4 :: b1 :: b2 :: b3 :: rest)

private theorem uint8_le_trans {a b c : UInt8} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le_trans h1 h2

private theorem isForbiddenWs_of_ge_0x80 {b : UInt8} (h : 0x80 ≤ b) :
    isForbiddenWs b = false := by
  simp only [isForbiddenWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro heq <;> subst heq <;> exact absurd h (by decide)

theorem specCheckNul_iff (bs : List UInt8) :
    specCheckNul bs = true ↔ ∀ b ∈ bs, b ≠ 0 := by
  induction bs with
  | nil => simp [specCheckNul]
  | cons b rest ih =>
      simp only [specCheckNul, Bool.and_eq_true, bne_iff_ne, List.mem_cons, forall_eq_or_imp, ih]

private theorem byteInRange_iff (b lo hi : UInt8) :
    byteInRange b lo hi = true ↔ lo ≤ b ∧ b ≤ hi := by
  simp [byteInRange]

private theorem isUtf8Cont_iff (b : UInt8) :
    isUtf8Cont b = true ↔ 0x80 ≤ b ∧ b ≤ 0xBF :=
  byteInRange_iff b 0x80 0xBF

theorem specCheckUtf8_sound (bs : List UInt8) (h : specCheckUtf8 bs = true) :
    ValidUtf8 bs ∧ ∀ b ∈ bs, isForbiddenWs b = false := by
  match bs with
  | [] => exact ⟨.nil, fun _ hm => by cases hm⟩
  | b :: rest =>
      unfold specCheckUtf8 at h
      split at h
      · next hlt =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          have ih := specCheckUtf8_sound rest h.2
          refine ⟨.ascii hlt ih.1, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h.1
          · exact ih.2 x hx
      · next =>
          split at h
          · next hr2 =>
              rw [byteInRange_iff] at hr2
              cases rest with
              | nil => simp at h
              | cons b1 r1 =>
                  simp only [Bool.and_eq_true, isUtf8Cont_iff] at h
                  have ih := specCheckUtf8_sound r1 h.2
                  refine ⟨.two hr2.1 hr2.2 h.1.1 h.1.2 ih.1, ?_⟩
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact isForbiddenWs_of_ge_0x80 (uint8_le_trans (by decide : (0x80 : UInt8) ≤ 0xC2) hr2.1)
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact isForbiddenWs_of_ge_0x80 h.1.1
                    · exact ih.2 x hx
          · next =>
              split at h
              · next he0 =>
                  have he0' : b = 0xE0 := eq_of_beq he0
                  subst he0'
                  cases rest with
                  | nil => simp at h
                  | cons b1 r1 =>
                      cases r1 with
                      | nil => simp at h
                      | cons b2 r2 =>
                          simp only [Bool.and_eq_true, byteInRange_iff, isUtf8Cont_iff] at h
                          have ih := specCheckUtf8_sound r2 h.2
                          refine ⟨.threeE0 h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 ih.1, ?_⟩
                          intro x hx
                          rcases List.mem_cons.mp hx with rfl | hx
                          · exact isForbiddenWs_of_ge_0x80 (by decide)
                          · rcases List.mem_cons.mp hx with rfl | hx
                            · exact isForbiddenWs_of_ge_0x80 (uint8_le_trans (by decide : (0x80 : UInt8) ≤ 0xA0) h.1.1.1)
                            · rcases List.mem_cons.mp hx with rfl | hx
                              · exact isForbiddenWs_of_ge_0x80 h.1.2.1
                              · exact ih.2 x hx
              · next =>
                  split at h
                  · next hmid =>
                      simp only [Bool.or_eq_true, byteInRange_iff] at hmid
                      have hb80 : 0x80 ≤ b := by
                        rcases hmid with ⟨h1, _⟩ | ⟨h1, _⟩
                        · exact uint8_le_trans (by decide : (0x80 : UInt8) ≤ 0xE1) h1
                        · exact uint8_le_trans (by decide : (0x80 : UInt8) ≤ 0xEE) h1
                      cases rest with
                      | nil => simp at h
                      | cons b1 r1 =>
                          cases r1 with
                          | nil => simp at h
                          | cons b2 r2 =>
                              simp only [Bool.and_eq_true, isUtf8Cont_iff] at h
                              have ih := specCheckUtf8_sound r2 h.2
                              refine ⟨.threeMid hmid h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 ih.1, ?_⟩
                              intro x hx
                              rcases List.mem_cons.mp hx with rfl | hx
                              · exact isForbiddenWs_of_ge_0x80 hb80
                              · rcases List.mem_cons.mp hx with rfl | hx
                                · exact isForbiddenWs_of_ge_0x80 h.1.1.1
                                · rcases List.mem_cons.mp hx with rfl | hx
                                  · exact isForbiddenWs_of_ge_0x80 h.1.2.1
                                  · exact ih.2 x hx
                  · next =>
                      split at h
                      · next hed =>
                          have hed' : b = 0xED := eq_of_beq hed
                          subst hed'
                          cases rest with
                          | nil => simp at h
                          | cons b1 r1 =>
                              cases r1 with
                              | nil => simp at h
                              | cons b2 r2 =>
                                  simp only [Bool.and_eq_true, byteInRange_iff, isUtf8Cont_iff] at h
                                  have ih := specCheckUtf8_sound r2 h.2
                                  refine ⟨.threeED h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 ih.1, ?_⟩
                                  intro x hx
                                  rcases List.mem_cons.mp hx with rfl | hx
                                  · exact isForbiddenWs_of_ge_0x80 (by decide)
                                  · rcases List.mem_cons.mp hx with rfl | hx
                                    · exact isForbiddenWs_of_ge_0x80 h.1.1.1
                                    · rcases List.mem_cons.mp hx with rfl | hx
                                      · exact isForbiddenWs_of_ge_0x80 h.1.2.1
                                      · exact ih.2 x hx
                      · next =>
                          split at h
                          · next hf0 =>
                              have hf0' : b = 0xF0 := eq_of_beq hf0
                              subst hf0'
                              cases rest with
                              | nil => simp at h
                              | cons b1 r1 =>
                                  cases r1 with
                                  | nil => simp at h
                                  | cons b2 r2 =>
                                      cases r2 with
                                      | nil => simp at h
                                      | cons b3 r3 =>
                                          simp only [Bool.and_eq_true, byteInRange_iff, isUtf8Cont_iff] at h
                                          have ih := specCheckUtf8_sound r3 h.2
                                          refine ⟨.fourF0 h.1.1.1.1 h.1.1.1.2 h.1.1.2.1 h.1.1.2.2 h.1.2.1 h.1.2.2 ih.1, ?_⟩
                                          intro x hx
                                          rcases List.mem_cons.mp hx with rfl | hx
                                          · exact isForbiddenWs_of_ge_0x80 (by decide)
                                          · rcases List.mem_cons.mp hx with rfl | hx
                                            · exact isForbiddenWs_of_ge_0x80 (uint8_le_trans (by decide : (0x80 : UInt8) ≤ 0x90) h.1.1.1.1)
                                            · rcases List.mem_cons.mp hx with rfl | hx
                                              · exact isForbiddenWs_of_ge_0x80 h.1.1.2.1
                                              · rcases List.mem_cons.mp hx with rfl | hx
                                                · exact isForbiddenWs_of_ge_0x80 h.1.2.1
                                                · exact ih.2 x hx
                          · next =>
                              split at h
                              · next hf1 =>
                                  rw [byteInRange_iff] at hf1
                                  cases rest with
                                  | nil => simp at h
                                  | cons b1 r1 =>
                                      cases r1 with
                                      | nil => simp at h
                                      | cons b2 r2 =>
                                          cases r2 with
                                          | nil => simp at h
                                          | cons b3 r3 =>
                                              simp only [Bool.and_eq_true, isUtf8Cont_iff] at h
                                              have ih := specCheckUtf8_sound r3 h.2
                                              refine ⟨.fourMid hf1.1 hf1.2 h.1.1.1.1 h.1.1.1.2 h.1.1.2.1 h.1.1.2.2 h.1.2.1 h.1.2.2 ih.1, ?_⟩
                                              intro x hx
                                              rcases List.mem_cons.mp hx with rfl | hx
                                              · exact isForbiddenWs_of_ge_0x80 (uint8_le_trans (by decide : (0x80 : UInt8) ≤ 0xF1) hf1.1)
                                              · rcases List.mem_cons.mp hx with rfl | hx
                                                · exact isForbiddenWs_of_ge_0x80 h.1.1.1.1
                                                · rcases List.mem_cons.mp hx with rfl | hx
                                                  · exact isForbiddenWs_of_ge_0x80 h.1.1.2.1
                                                  · rcases List.mem_cons.mp hx with rfl | hx
                                                    · exact isForbiddenWs_of_ge_0x80 h.1.2.1
                                                    · exact ih.2 x hx
                              · next =>
                                  split at h
                                  · next hf4 =>
                                      have hf4' : b = 0xF4 := eq_of_beq hf4
                                      subst hf4'
                                      cases rest with
                                      | nil => simp at h
                                      | cons b1 r1 =>
                                          cases r1 with
                                          | nil => simp at h
                                          | cons b2 r2 =>
                                              cases r2 with
                                              | nil => simp at h
                                              | cons b3 r3 =>
                                                  simp only [Bool.and_eq_true, byteInRange_iff, isUtf8Cont_iff] at h
                                                  have ih := specCheckUtf8_sound r3 h.2
                                                  refine ⟨.fourF4 h.1.1.1.1 h.1.1.1.2 h.1.1.2.1 h.1.1.2.2 h.1.2.1 h.1.2.2 ih.1, ?_⟩
                                                  intro x hx
                                                  rcases List.mem_cons.mp hx with rfl | hx
                                                  · exact isForbiddenWs_of_ge_0x80 (by decide)
                                                  · rcases List.mem_cons.mp hx with rfl | hx
                                                    · exact isForbiddenWs_of_ge_0x80 h.1.1.1.1
                                                    · rcases List.mem_cons.mp hx with rfl | hx
                                                      · exact isForbiddenWs_of_ge_0x80 h.1.1.2.1
                                                      · rcases List.mem_cons.mp hx with rfl | hx
                                                        · exact isForbiddenWs_of_ge_0x80 h.1.2.1
                                                        · exact ih.2 x hx
                                  · next => simp at h
termination_by bs.length

theorem specCheckBytes_sound (bs : List UInt8) (h : specCheckBytes bs = true) :
    ValidUtf8 bs ∧ ∀ b ∈ bs, b ≠ 0 ∧ isForbiddenWs b = false := by
  simp only [specCheckBytes, Bool.and_eq_true] at h
  have hnul := (specCheckNul_iff bs).mp h.1
  have hutf := specCheckUtf8_sound bs h.2
  exact ⟨hutf.1, fun b hb => ⟨hnul b hb, hutf.2 b hb⟩⟩

/-! ## Section 2: Stage 1 Sort-Modifier Ordering & Directive Refusal -/

inductive SortModKw where
  | pure | strict | provable | free
  deriving DecidableEq, Repr

def sortModRank : SortModKw → Nat
  | .pure => 1
  | .strict => 2
  | .provable => 4
  | .free => 8

def applySortMod (info : SortInfo) : SortModKw → SortInfo
  | .pure => { info with pure := true }
  | .strict => { info with strict := true }
  | .provable => { info with provable := true }
  | .free => { info with free := true }

/-- Exact transcription of `next.decl.mods` (`ndm-{pure,strict,prov,free}` + `ndm-bit-{t,f}`)
in `MM0Spec.module`: requires strictly ascending modifier rank `prev < rank`. -/
def parseSortModsLoop (prev : Nat) (acc : SortInfo) : List SortModKw → Option SortInfo
  | [] => some acc
  | kw :: rest =>
      if prev < sortModRank kw then
        parseSortModsLoop (sortModRank kw) (applySortMod acc kw) rest
      else
        none

def parseSortMods (kws : List SortModKw) : Option SortInfo :=
  parseSortModsLoop 0 {} kws

theorem parseSortModsLoop_strict_chain (prev : Nat) (acc info : SortInfo) (kws : List SortModKw)
    (h : parseSortModsLoop prev acc kws = some info) :
    List.Pairwise (· < ·) (prev :: kws.map sortModRank) := by
  induction kws generalizing prev acc with
  | nil => simp
  | cons kw rest ih =>
      unfold parseSortModsLoop at h
      split at h
      · next hlt =>
          have ih' := ih (sortModRank kw) (applySortMod acc kw) h
          have hhead : ∀ x ∈ rest.map sortModRank, sortModRank kw < x :=
            (List.pairwise_cons.mp ih').1
          refine List.pairwise_cons.mpr ⟨?_, ih'⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hlt
          · exact Nat.lt_trans hlt (hhead x hx)
      · cases h

theorem parseSortMods_strict_order (kws : List SortModKw) (info : SortInfo)
    (h : parseSortMods kws = some info) :
    List.Pairwise (· < ·) (kws.map sortModRank) ∧ kws.Nodup := by
  have hchain := parseSortModsLoop_strict_chain 0 {} info kws h
  have hpw : List.Pairwise (· < ·) (kws.map sortModRank) := (List.pairwise_cons.mp hchain).2
  refine ⟨hpw, ?_⟩
  have hnodupRanks : (kws.map sortModRank).Nodup := hpw.imp (fun {a b} hlt => Nat.ne_of_lt hlt)
  exact List.Nodup.of_map sortModRank hnodupRanks

inductive OuterKw where
  | sort | term | defKw | axiomKw | theoremKw
  | delimiter | prefixKw | infixlKw | infixrKw | notationKw | coercionKw
  | inputKw | outputKw | importKw
  | maxKw | precKw | eofKw
  deriving DecidableEq, Repr

inductive WantKind where
  | sort | term | axiomDecl | theoremDecl | eof
  deriving DecidableEq, Repr

inductive DispatchOutcome where
  | decl (kw : OuterKw) (mods : SortInfo)
  | skip (kw : OuterKw)
  | unsupportedIO
  | unsupportedImport
  | refused
  deriving DecidableEq, Repr

/-- Exact transcription of `next.decl.disp` in `MM0Spec.module` (lines 2478–2545). -/
def nextDeclDispatch (hasMods : Bool) (mods : SortInfo) (kw : OuterKw) (want : WantKind)
    (atEof : Bool) : DispatchOutcome :=
  match kw with
  | .sort => if want == .sort then .decl .sort mods else .refused
  | _ =>
      if hasMods then .refused
      else match kw, want with
        | .term, .term => .decl .term mods
        | .defKw, .term => .decl .defKw mods
        | .axiomKw, .axiomDecl => .decl .axiomKw mods
        | .theoremKw, .theoremDecl => .decl .theoremKw mods
        | .delimiter, _ | .prefixKw, _ | .infixlKw, _ | .infixrKw, _
        | .notationKw, _ | .coercionKw, _ => .skip kw
        | .inputKw, _ | .outputKw, _ => .unsupportedIO
        | .importKw, _ => .unsupportedImport
        | .eofKw, .eof => if atEof then .decl .eofKw mods else .refused
        | _, _ => .refused

theorem nextDeclDispatch_refuses_io_and_import (mods : SortInfo) (want : WantKind) (atEof : Bool) :
    nextDeclDispatch false mods .inputKw want atEof = .unsupportedIO ∧
    nextDeclDispatch false mods .outputKw want atEof = .unsupportedIO ∧
    nextDeclDispatch false mods .importKw want atEof = .unsupportedImport := by
  exact ⟨rfl, rfl, rfl⟩

theorem nextDeclDispatch_refuses_mods_on_non_sort (mods : SortInfo) (kw : OuterKw)
    (want : WantKind) (atEof : Bool) (hne : kw ≠ .sort) :
    nextDeclDispatch true mods kw want atEof = .refused := by
  cases kw <;> first | exact absurd rfl hne | rfl

theorem nextDeclDispatch_refuses_stray_max_prec (hasMods : Bool) (mods : SortInfo)
    (want : WantKind) (atEof : Bool) :
    nextDeclDispatch hasMods mods .maxKw want atEof = .refused ∧
    nextDeclDispatch hasMods mods .precKw want atEof = .refused := by
  cases hasMods <;> cases want <;> exact ⟨rfl, rfl⟩

/-! ## Section 3: Stage 2 Coercion DAG Closure & Type-Preserving Coercion Insertion -/

/-- Elaborated specification expression (`SExpr` in `MM0Spec.module`). -/
inductive SExpr where
  | var (id : Nat)
  | app (term : Nat) (args : List SExpr)
  deriving Repr

mutual
  def SExpr.size : SExpr → Nat
    | .var _ => 1
    | .app _ args => 1 + SExpr.listSize args

  def SExpr.listSize : List SExpr → Nat
    | [] => 0
    | e :: rest => e.size + SExpr.listSize rest
end

mutual
  def SExpr.toPreterm : SExpr → Preterm
    | .var v => .var v
    | .app t args => Preterm.applyArgs (.term t) (SExpr.toPretermList args)

  def SExpr.toPretermList : List SExpr → List Preterm
    | [] => []
    | e :: rest => e.toPreterm :: SExpr.toPretermList rest
end

theorem SExpr.toPretermList_eq_map (es : List SExpr) :
    SExpr.toPretermList es = es.map SExpr.toPreterm := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [SExpr.toPretermList, ih]

inductive CoeCell where
  | one (termId : Nat)
  | trans (via : Nat)
  deriving DecidableEq, Repr

/-- Functional mirror of `SpecCoe` (`coe`, `prov`, `comp`) in `MM0Spec.module`. -/
structure CoeState where
  coe : List ((Nat × Nat) × CoeCell) := []
  prov : List (Nat × Nat) := []
  comp : List (Nat × Nat) := []
  deriving DecidableEq, Repr

def CoeState.getCoe (st : CoeState) (s1 s2 : Nat) : Option CoeCell :=
  st.coe.lookup (s1, s2)

def CoeState.setCoe (st : CoeState) (s1 s2 : Nat) (c : CoeCell) : CoeState :=
  { st with coe := ((s1, s2), c) :: st.coe }

def CoeState.getProv (st : CoeState) (s : Nat) : Option Nat :=
  st.prov.lookup s

def CoeState.setProv (st : CoeState) (s ps : Nat) : CoeState :=
  { st with prov := (s, ps) :: st.prov }

def CoeState.reaches (st : CoeState) (s1 s2 : Nat) : Bool :=
  s1 == s2 || (st.getCoe s1 s2).isSome

def ufFind (fuel : Nat) (comp : List (Nat × Nat)) (x : Nat) : Nat :=
  match fuel with
  | 0 => x
  | fuel + 1 =>
      match comp.lookup x with
      | none => x
      | some p => if p == x then x else ufFind fuel comp p

def CoeState.closeR (l r nsorts tid s1 s2 : Nat) (st : CoeState) : CoeState :=
  match r with
  | 0 => st
  | r' + 1 =>
      let idx := nsorts - (r' + 1)
      let st' :=
        if st.reaches s2 idx then
          if l == s1 && idx == s2 then st.setCoe l idx (.one tid)
          else if l == s1 then st.setCoe l idx (.trans s2)
          else st.setCoe l idx (.trans s1)
        else st
      CoeState.closeR l r' nsorts tid s1 s2 st'

def CoeState.closeL (rem nsorts tid s1 s2 : Nat) (st : CoeState) : CoeState :=
  match rem with
  | 0 => st
  | rem' + 1 =>
      let l := nsorts - (rem' + 1)
      let st' := if st.reaches l s1 then CoeState.closeR l nsorts nsorts tid s1 s2 st else st
      CoeState.closeL rem' nsorts tid s1 s2 st'

def CoeState.checkProvLoop (rem nsorts s1 : Nat) (st : CoeState) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
      let l := nsorts - (rem' + 1)
      let ok := if st.reaches l s1 then (st.getProv l).isNone else true
      ok && CoeState.checkProvLoop rem' nsorts s1 st

def CoeState.setProvLoop (rem nsorts s1 ps : Nat) (st : CoeState) : CoeState :=
  match rem with
  | 0 => st
  | rem' + 1 =>
      let l := nsorts - (rem' + 1)
      let st' := if st.reaches l s1 then st.setProv l ps else st
      CoeState.setProvLoop rem' nsorts s1 ps st'

/-- Exact transcription of `stmt.coercion.add` in `MM0Spec.module` (lines 1957–1978):
checks unary term arity & endpoint sorts, rejects cycles, rejects diamonds/undirected cycles,
closes transitively, and enforces unique coercion path to provable sorts. -/
def addCoercion (nsorts : Nat) (termSig : TermSignature) (st : CoeState)
    (tid s1 s2 : Nat) : Option CoeState :=
  match termSig tid with
  | none => none
  | some decl =>
      match decl.arguments with
      | [.regular a0s _] =>
          if !(a0s == s1 && decl.resultSort == s2) then none
          else if s1 == s2 || (st.getCoe s2 s1).isSome then none
          else
            let r1 := ufFind (nsorts + 1) st.comp s1
            let r2 := ufFind (nsorts + 1) st.comp s2
            if r1 == r2 then none
            else
              let stClosed := CoeState.closeL nsorts nsorts tid s1 s2 st
              let stComp := { stClosed with comp := (r1, r2) :: stClosed.comp }
              match st.getProv s2 with
              | none => some stComp
              | some ps =>
                  if CoeState.checkProvLoop nsorts nsorts s1 stClosed then
                    some (CoeState.setProvLoop nsorts nsorts s1 ps stComp)
                  else
                    none
      | _ => none

/-- Exact transcription of `coerce.to` / `coerce.hop` in `MM0Spec.module` (lines 1985–1994). -/
def coerceTo (fuel : Nat) (st : CoeState) (termSig : TermSignature)
    (e : SExpr) (s next target : Nat) : Option SExpr :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      if s == target then some e
      else
        match st.getCoe s next with
        | none => none
        | some (.trans via) => coerceTo fuel st termSig e s via target
        | some (.one tid) =>
            match termSig tid with
            | some decl =>
                coerceTo fuel st termSig (.app tid [e]) decl.resultSort target target
            | none => none

/-- Every direct coercion cell `(s1, s2) ↦ .one tid` references a unary regular-argument
term `tid : s1 → s2`. -/
def CoeWellTyped (termSig : TermSignature) (st : CoeState) : Prop :=
  ∀ s1 s2 tid, st.getCoe s1 s2 = some (.one tid) →
    ∃ decl deps, termSig tid = some decl ∧ decl.arguments = [.regular s1 deps] ∧
      decl.resultSort = s2

theorem coerceTo_preserves_type {termSig : TermSignature} {Γ : Context} {st : CoeState}
    (hwt : CoeWellTyped termSig st)
    (fuel : Nat) (e e' : SExpr) (s next target : Nat)
    (he : Preterm.HasType termSig Γ e.toPreterm [] s)
    (hcoe : coerceTo fuel st termSig e s next target = some e') :
    Preterm.HasType termSig Γ e'.toPreterm [] target := by
  induction fuel generalizing e s next with
  | zero => cases hcoe
  | succ fuel ih =>
      unfold coerceTo at hcoe
      by_cases hst : s == target
      · simp only [hst, ↓reduceIte, Option.some.injEq] at hcoe
        subst e'
        have hs : s = target := eq_of_beq hst
        subst hs
        exact he
      · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hcoe
        cases hcell : st.getCoe s next with
        | none => simp [hcell] at hcoe
        | some cell =>
            cases cell with
            | trans via =>
                simp only [hcell] at hcoe
                exact ih e s via he hcoe
            | one tid =>
                simp only [hcell] at hcoe
                obtain ⟨decl, deps, hsig, hargs, _⟩ := hwt s next tid hcell
                simp only [hsig] at hcoe
                have happ : Preterm.HasType termSig Γ (SExpr.app tid [e]).toPreterm [] decl.resultSort := by
                  simp only [SExpr.toPreterm, SExpr.toPretermList, Preterm.applyArgs]
                  have hhead : Preterm.HasType termSig Γ (.term tid) [.regular s deps] decl.resultSort := by
                    simpa [hargs] using Preterm.HasType.term hsig
                  exact Preterm.HasType.regular hhead he
                exact ih (.app tid [e]) decl.resultSort target happ hcoe

theorem addCoercion_rejects_self_cycle (nsorts : Nat) (termSig : TermSignature) (st : CoeState)
    (tid s : Nat) : addCoercion nsorts termSig st tid s s = none := by
  unfold addCoercion
  cases termSig tid with
  | none => rfl
  | some decl =>
      rcases decl with ⟨args, res, deps⟩
      cases args with
      | nil => rfl
      | cons a rest =>
          cases a with
          | bound _ => rfl
          | regular a0s _ =>
              cases rest with
              | nil =>
                  by_cases hty : (a0s == s && res == s) = true <;> simp [hty]
              | cons _ _ => rfl

theorem addCoercion_rejects_back_cycle (nsorts : Nat) (termSig : TermSignature) (st : CoeState)
    (tid s1 s2 : Nat) (hback : (st.getCoe s2 s1).isSome = true) :
    addCoercion nsorts termSig st tid s1 s2 = none := by
  unfold addCoercion
  cases termSig tid with
  | none => rfl
  | some decl =>
      rcases decl with ⟨args, res, deps⟩
      cases args with
      | nil => rfl
      | cons a rest =>
          cases a with
          | bound _ => rfl
          | regular a0s _ =>
              cases rest with
              | nil =>
                  by_cases hty : (a0s == s1 && res == s2) = true <;> simp [hty, hback]
              | cons _ _ => rfl

theorem addCoercion_rejects_diamond (nsorts : Nat) (termSig : TermSignature) (st : CoeState)
    (tid s1 s2 : Nat)
    (hsame : ufFind (nsorts + 1) st.comp s1 = ufFind (nsorts + 1) st.comp s2) :
    addCoercion nsorts termSig st tid s1 s2 = none := by
  unfold addCoercion
  cases termSig tid with
  | none => rfl
  | some decl =>
      rcases decl with ⟨args, res, deps⟩
      cases args with
      | nil => rfl
      | cons a rest =>
          cases a with
          | bound _ => rfl
          | regular a0s _ =>
              cases rest with
              | nil =>
                  by_cases hty : (a0s == s1 && res == s2) = true
                  · by_cases hcyc : (s1 == s2 || (st.getCoe s2 s1).isSome) = true
                    · simp [hty, hcyc]
                    · simp [hty, hcyc, hsame]
                  · simp [hty]
              | cons _ _ => rfl

/-! ## Section 4: Lockstep Unify-Stream Matching & Injective Dummy Identity -/

/-- Exact transcription of `deep.eq.zip` in `MM0Spec.module` (lines 2343–2346). -/
def deepEqZip : List SExpr → List SExpr → List (SExpr × SExpr) → Option (List (SExpr × SExpr))
  | [], [], acc => some acc
  | h1 :: t1, h2 :: t2, acc => deepEqZip t1 t2 ((h1, h2) :: acc)
  | _, _, _ => none

/-- Exact fuel-bounded transcription of `deep.eq` in `MM0Spec.module` (lines 2334–2346). -/
def deepEqRun : Nat → List (SExpr × SExpr) → Option Bool
  | _, [] => some true
  | 0, _ :: _ => none
  | fuel + 1, (.var a, .var b) :: rest =>
      if a == b then deepEqRun fuel rest else some false
  | fuel + 1, (.app t1 a1, .app t2 a2) :: rest =>
      if t1 == t2 then
        match deepEqZip a1 a2 rest with
        | none => some false
        | some next => deepEqRun fuel next
      else some false
  | _ + 1, _ :: _ => some false

def pairListSize : List (SExpr × SExpr) → Nat
  | [] => 0
  | (a, b) :: rest => a.size + b.size + pairListSize rest

theorem deepEqZip_eq_some_iff (a1 a2 : List SExpr) (acc next : List (SExpr × SExpr)) :
    deepEqZip a1 a2 acc = some next →
    (∀ p ∈ next, p.1 = p.2) →
    a1 = a2 ∧ ∀ p ∈ acc, p.1 = p.2 := by
  induction a1 generalizing a2 acc with
  | nil =>
      cases a2 with
      | nil =>
          intro h hnext
          simp only [deepEqZip, Option.some.injEq] at h
          subst next
          exact ⟨rfl, hnext⟩
      | cons _ _ => intro h; cases h
  | cons h1 t1 ih =>
      cases a2 with
      | nil => intro h; cases h
      | cons h2 t2 =>
          intro h hnext
          have ⟨ht, hacc⟩ := ih t2 ((h1, h2) :: acc) h hnext
          have hh : h1 = h2 := hacc (h1, h2) (List.mem_cons_self ..)
          refine ⟨by rw [hh, ht], fun p hp => hacc p (List.mem_cons_of_mem _ hp)⟩

/-- Soundness of `MM0Spec.module`'s `deep.eq` worklist: returning `some true` implies exact
structural equality of every queued expression pair. -/
theorem deepEqRun_sound (fuel : Nat) (pairs : List (SExpr × SExpr))
    (h : deepEqRun fuel pairs = some true) :
    ∀ p ∈ pairs, p.1 = p.2 := by
  induction fuel generalizing pairs with
  | zero =>
      cases pairs with
      | nil => intro p hp; cases hp
      | cons _ _ => cases h
  | succ fuel ih =>
      cases pairs with
      | nil => intro p hp; cases hp
      | cons pair rest =>
          rcases pair with ⟨e1, e2⟩
          cases e1 with
          | var a =>
              cases e2 with
              | var b =>
                  unfold deepEqRun at h
                  split at h
                  · next hab =>
                      have heq : a = b := eq_of_beq hab
                      have hrest := ih rest h
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hp
                      · exact congrArg SExpr.var heq
                      · exact hrest p hp
                  · cases h
              | app _ _ => cases h
          | app t1 a1 =>
              cases e2 with
              | var _ => cases h
              | app t2 a2 =>
                  unfold deepEqRun at h
                  split at h
                  · next ht =>
                      have hteq : t1 = t2 := eq_of_beq ht
                      cases hzip : deepEqZip a1 a2 rest with
                      | none => simp [hzip] at h
                      | some next =>
                          simp only [hzip] at h
                          have hnext := ih next h
                          have ⟨ha, hrest⟩ := deepEqZip_eq_some_iff a1 a2 rest next hzip hnext
                          intro p hp
                          rcases List.mem_cons.mp hp with rfl | hp
                          · rw [hteq, ha]
                          · exact hrest p hp
                  · cases h

private theorem deepEqZip_preserves_eq (a : List SExpr) (acc : List (SExpr × SExpr))
    (hacc : ∀ p ∈ acc, p.1 = p.2) :
    ∃ next, deepEqZip a a acc = some next ∧
      (∀ p ∈ next, p.1 = p.2) ∧
      pairListSize next = 2 * SExpr.listSize a + pairListSize acc := by
  induction a generalizing acc with
  | nil => exact ⟨acc, rfl, hacc, by simp [SExpr.listSize]⟩
  | cons h t ih =>
      have hacc' : ∀ p ∈ (h, h) :: acc, p.1 = p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hacc p hp
      obtain ⟨next, hzip, hnext, hsz⟩ := ih ((h, h) :: acc) hacc'
      refine ⟨next, hzip, hnext, ?_⟩
      simp only [SExpr.listSize, pairListSize] at hsz ⊢
      omega

theorem deepEqRun_complete (fuel : Nat) (pairs : List (SExpr × SExpr))
    (heq : ∀ p ∈ pairs, p.1 = p.2) (hfuel : pairListSize pairs ≤ fuel) :
    deepEqRun fuel pairs = some true := by
  induction fuel generalizing pairs with
  | zero =>
      cases pairs with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨e1, e2⟩
          have hpos : 1 ≤ e1.size := by cases e1 <;> simp [SExpr.size]
          simp only [pairListSize] at hfuel
          omega
  | succ fuel ih =>
      cases pairs with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨e1, e2⟩
          have h12 : e1 = e2 := heq (e1, e2) (List.mem_cons_self ..)
          subst h12
          have hrest : ∀ q ∈ rest, q.1 = q.2 := fun q hq => heq q (List.mem_cons_of_mem _ hq)
          cases e1 with
          | var a =>
              simp only [deepEqRun, beq_self_eq_true, ↓reduceIte]
              apply ih rest hrest
              simp only [pairListSize, SExpr.size] at hfuel
              omega
          | app t a =>
              obtain ⟨next, hzip, hnext, hsz⟩ := deepEqZip_preserves_eq a rest hrest
              simp only [deepEqRun, beq_self_eq_true, ↓reduceIte, hzip]
              apply ih next hnext
              simp only [pairListSize, SExpr.size] at hfuel
              omega

/-- Executable structural equality via `deep.eq` with sufficient worklist fuel. -/
def deepEq (a b : SExpr) : Bool :=
  deepEqRun (a.size + b.size) [(a, b)] == some true

theorem deepEq_iff_eq (a b : SExpr) : deepEq a b = true ↔ a = b := by
  unfold deepEq
  constructor
  · intro h
    have hrun : deepEqRun (a.size + b.size) [(a, b)] = some true := eq_of_beq h
    exact deepEqRun_sound (a.size + b.size) [(a, b)] hrun (a, b) (List.mem_cons_self ..)
  · intro h
    subst h
    have hrun := deepEqRun_complete (a.size + a.size) [(a, a)]
      (fun p hp => by rcases List.mem_singleton.mp hp with rfl; rfl)
      (by simp [pairListSize])
    simp [hrun]

/-- Exact transcription of `uheap.has-dummy` in `MM0Spec.module` (lines 2352–2358). -/
def uheapHasDummy (nargs : Nat) (uh : List SExpr) (vid : Nat) : Bool :=
  (uh.drop nargs).any fun e =>
    match e with
    | .var v => v == vid
    | .app _ _ => false

theorem uheapHasDummy_iff (nargs : Nat) (uh : List SExpr) (vid : Nat) :
    uheapHasDummy nargs uh vid = true ↔
      ∃ i, nargs ≤ i ∧ i < uh.length ∧ uh[i]? = some (.var vid) := by
  unfold uheapHasDummy
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, hmem, hmatch⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    rw [List.length_drop] at hj
    have hget : uh[nargs + j]? = some (uh.drop nargs)[j] := by
      rw [List.getElem_drop, List.getElem?_eq_getElem (by omega)]
    cases he : (uh.drop nargs)[j] with
    | app _ _ => simp [he] at hmatch
    | var v =>
        simp only [he, beq_iff_eq] at hmatch
        subst hmatch
        exact ⟨nargs + j, Nat.le_add_right _ _, by omega, by simpa [he] using hget⟩
  · rintro ⟨i, hge, hlt, hget⟩
    refine ⟨.var vid, ?_, by simp⟩
    have hj : i - nargs < (uh.drop nargs).length := by rw [List.length_drop]; omega
    have hdrop : (uh.drop nargs)[i - nargs] = .var vid := by
      rw [List.getElem_drop]
      have h1 : uh[nargs + (i - nargs)]? = some (.var vid) := by
        simpa [Nat.add_sub_of_le hge] using hget
      have h2 : uh[nargs + (i - nargs)]? = some uh[nargs + (i - nargs)] :=
        List.getElem?_eq_getElem (by omega)
      rw [h2] at h1
      exact Option.some.inj h1
    exact List.mem_of_getElem hdrop

/-- Exact transcription of `check.expr.loop` / `check.expr.step` in `MM0Spec.module`
(lines 2360–2403), structurally recursive on the MMB unify command stream `List UnifyCmd`. -/
def checkExprLoop (nargs : Nat) (vs : Nat → Option Nat) :
    List UnifyCmd → List SExpr → List SExpr → List SExpr → List Nat →
      Option (List Nat × List SExpr)
  | [], [], [], uh, drev => some (drev.reverse, uh)
  | [], _, _, _, _ => none
  | .ref idx :: urest, e :: srest, rhyps, uh, drev =>
      match uh[idx]? with
      | some he =>
          if deepEq he e then checkExprLoop nargs vs urest srest rhyps uh drev
          else none
      | none => none
  | .term tid :: urest, .app gtid eargs :: srest, rhyps, uh, drev =>
      if gtid == tid then
        checkExprLoop nargs vs urest (eargs ++ srest) rhyps uh drev
      else none
  | .termSave tid :: urest, .app gtid eargs :: srest, rhyps, uh, drev =>
      if gtid == tid then
        checkExprLoop nargs vs urest (eargs ++ srest) rhyps (uh ++ [.app gtid eargs]) drev
      else none
  | .dummy wsrt :: urest, .var vid :: srest, rhyps, uh, drev =>
      if nargs ≤ vid then
        match vs vid with
        | some gsrt =>
            if wsrt == gsrt && !uheapHasDummy nargs uh vid then
              checkExprLoop nargs vs urest srest rhyps (uh ++ [.var vid]) (vid :: drev)
            else none
        | none => none
      else none
  | .hyp :: urest, [], hh :: ht, uh, drev =>
      checkExprLoop nargs vs urest [hh] ht uh drev
  | _ :: _, _, _, _, _ => none

/-- Entry point matching `check.expr` in `MM0Spec.module` (line 2360). -/
def checkExpr (nargs : Nat) (vs : Nat → Option Nat) (ucmds : List UnifyCmd)
    (target : SExpr) (rhyps : List SExpr) : Option (List Nat) :=
  (checkExprLoop nargs vs ucmds [target] rhyps ((List.range nargs).map SExpr.var) []).map Prod.fst

/-- Invariant tracking that `drev` contains exactly the dummy variables stored in `uh[nargs..]`,
with no duplicates. -/
private def DummyHeapInv (nargs : Nat) (uh : List SExpr) (drev : List Nat) : Prop :=
  drev.Nodup ∧
  (∀ v ∈ drev, nargs ≤ v) ∧
  (∀ v, v ∈ drev ↔ ∃ i, nargs ≤ i ∧ i < uh.length ∧ uh[i]? = some (.var v))

private theorem dummyHeapInv_init (nargs : Nat) :
    DummyHeapInv nargs ((List.range nargs).map SExpr.var) [] := by
  refine ⟨List.nodup_nil, ?_, ?_⟩
  · intro _ h; cases h
  · intro v
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i hge hlt
    simp only [List.length_map, List.length_range] at hlt
    omega

private theorem dummyHeapInv_push_app {nargs : Nat} {uh : List SExpr} {drev : List Nat}
    (hinv : DummyHeapInv nargs uh drev) (tid : Nat) (eargs : List SExpr) :
    DummyHeapInv nargs (uh ++ [.app tid eargs]) drev := by
  refine ⟨hinv.1, hinv.2.1, ?_⟩
  intro v
  rw [hinv.2.2 v]
  constructor
  · rintro ⟨i, hge, hlt, hget⟩
    refine ⟨i, hge, by simp; omega, ?_⟩
    rw [List.getElem?_append_left hlt]
    exact hget
  · rintro ⟨i, hge, hlt, hget⟩
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases hlt' : i < uh.length
    · rw [List.getElem?_append_left hlt'] at hget
      exact ⟨i, hge, hlt', hget⟩
    · have hi : i = uh.length := by omega
      subst hi
      rw [List.getElem?_append_right (Nat.le_refl _)] at hget
      simp at hget

private theorem dummyHeapInv_push_var {nargs : Nat} {uh : List SExpr} {drev : List Nat}
    (hinv : DummyHeapInv nargs uh drev) (hlen : nargs ≤ uh.length)
    {vid : Nat} (hge : nargs ≤ vid) (hfresh : uheapHasDummy nargs uh vid = false) :
    DummyHeapInv nargs (uh ++ [.var vid]) (vid :: drev) := by
  have hnotmem : vid ∉ drev := by
    intro hm
    have hex := (hinv.2.2 vid).mp hm
    have ht := (uheapHasDummy_iff nargs uh vid).mpr hex
    rw [ht] at hfresh
    cases hfresh
  refine ⟨List.nodup_cons.mpr ⟨hnotmem, hinv.1⟩, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hge
    · exact hinv.2.1 v hv
  · intro v
    rw [List.mem_cons, hinv.2.2 v]
    constructor
    · rintro (rfl | ⟨i, hige, hilt, hget⟩)
      · refine ⟨uh.length, hlen, by simp, ?_⟩
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      · refine ⟨i, hige, by simp; omega, ?_⟩
        rw [List.getElem?_append_left hilt]
        exact hget
    · rintro ⟨i, hige, hilt, hget⟩
      simp only [List.length_append, List.length_singleton] at hilt
      by_cases hilt' : i < uh.length
      · rw [List.getElem?_append_left hilt'] at hget
        exact Or.inr ⟨i, hige, hilt', hget⟩
      · have hi : i = uh.length := by omega
        subst hi
        rw [List.getElem?_append_right (Nat.le_refl _)] at hget
        simp at hget
        exact Or.inl hget.symm

private theorem checkExprLoop_dummy_inv (nargs : Nat) (vs : Nat → Option Nat)
    (ucmds : List UnifyCmd) (ustack rhyps uh : List SExpr) (drev dids : List Nat)
    (uh' : List SExpr)
    (hinv : DummyHeapInv nargs uh drev) (hlen : nargs ≤ uh.length)
    (hrun : checkExprLoop nargs vs ucmds ustack rhyps uh drev = some (dids, uh')) :
    dids.Nodup ∧ (∀ v ∈ dids, nargs ≤ v) := by
  induction ucmds generalizing ustack rhyps uh drev with
  | nil =>
      cases ustack with
      | nil =>
          cases rhyps with
          | nil =>
              simp only [checkExprLoop, Option.some.injEq, Prod.mk.injEq] at hrun
              rcases hrun with ⟨hd, _⟩
              subst hd
              exact ⟨List.nodup_reverse.mpr hinv.1, fun v hv => hinv.2.1 v (List.mem_reverse.mp hv)⟩
          | cons _ _ => cases hrun
      | cons _ _ => cases hrun
  | cons cmd urest ih =>
      cases cmd with
      | ref idx =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              unfold checkExprLoop at hrun
              cases hget : uh[idx]? with
              | none => simp [hget] at hrun
              | some he =>
                  simp only [hget] at hrun
                  split at hrun
                  · exact ih srest rhyps uh drev hinv hlen hrun
                  · cases hrun
      | term tid =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              cases e with
              | var _ => cases hrun
              | app gtid eargs =>
                  unfold checkExprLoop at hrun
                  split at hrun
                  · exact ih (eargs ++ srest) rhyps uh drev hinv hlen hrun
                  · cases hrun
      | termSave tid =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              cases e with
              | var _ => cases hrun
              | app gtid eargs =>
                  unfold checkExprLoop at hrun
                  split at hrun
                  · exact ih (eargs ++ srest) rhyps (uh ++ [.app gtid eargs]) drev
                      (dummyHeapInv_push_app hinv gtid eargs)
                      (by simp; omega) hrun
                  · cases hrun
      | dummy wsrt =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              cases e with
              | app _ _ => cases hrun
              | var vid =>
                  unfold checkExprLoop at hrun
                  split at hrun
                  · next hge =>
                      cases hvs : vs vid with
                      | none => simp [hvs] at hrun
                      | some gsrt =>
                          simp only [hvs] at hrun
                          split at hrun
                          · next hcond =>
                              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                              exact ih srest rhyps (uh ++ [.var vid]) (vid :: drev)
                                (dummyHeapInv_push_var hinv hlen hge hcond.2)
                                (by simp; omega) hrun
                          · cases hrun
                  · cases hrun
      | hyp =>
          cases ustack with
          | cons _ _ => cases hrun
          | nil =>
              cases rhyps with
              | nil => cases hrun
              | cons hh ht =>
                  exact ih [hh] ht uh drev hinv hlen hrun

/-- **Injective dummy identity theorem:** every accepted `check.expr` run yields a duplicate-free
list of specification dummy variable IDs `≥ nargs` (`uheap.has-dummy` prevents collapsing two
MMB dummies onto one specification dummy). -/
theorem checkExpr_dummies_nodup (nargs : Nat) (vs : Nat → Option Nat) (ucmds : List UnifyCmd)
    (target : SExpr) (rhyps : List SExpr) (dids : List Nat)
    (h : checkExpr nargs vs ucmds target rhyps = some dids) :
    dids.Nodup ∧ ∀ v ∈ dids, nargs ≤ v := by
  unfold checkExpr at h
  cases hrun : checkExprLoop nargs vs ucmds [target] rhyps ((List.range nargs).map SExpr.var) [] with
  | none => simp [hrun] at h
  | some res =>
      rcases res with ⟨d, uh'⟩
      simp only [hrun, Option.map_some, Option.some.injEq] at h
      subst d
      exact checkExprLoop_dummy_inv nargs vs ucmds [target] rhyps
        ((List.range nargs).map SExpr.var) [] dids uh'
        (dummyHeapInv_init nargs) (by simp) hrun

/-! ### Bridge from `check.expr` to `Formats.MMB.Statements.{decodeExpr, decodeHyps, theoremDecl}` -/

def findIdx? : List Nat → Nat → Option Nat
  | [], _ => none
  | h :: t, x => if h == x then some 0 else (findIdx? t x).map (· + 1)

theorem findIdx_append_left {xs ys : List Nat} {x k : Nat} (h : findIdx? xs x = some k) :
    findIdx? (xs ++ ys) x = some k := by
  induction xs generalizing k with
  | nil => cases h
  | cons a t ih =>
      simp only [List.cons_append, findIdx?] at h ⊢
      by_cases ha : (a == x) = true
      · simpa [ha] using h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases ht : findIdx? t x with
        | none => simp [ht] at h
        | some m =>
            simp only [ht, Option.map_some, Option.some.injEq] at h
            rw [ih ht, Option.map_some, h]

theorem findIdx_append_fresh {xs : List Nat} {x : Nat} (hfresh : x ∉ xs) :
    findIdx? (xs ++ [x]) x = some xs.length := by
  induction xs with
  | nil => simp [findIdx?]
  | cons a t ih =>
      have hne : (a == x) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; subst heq; exact hfresh (List.mem_cons_self ..)
      have hnot : x ∉ t := fun hm => hfresh (List.mem_cons_of_mem _ hm)
      simp only [List.cons_append, findIdx?, hne, Bool.false_eq_true, ↓reduceIte,
        ih hnot, Option.map_some, List.length_cons]

mutual
  /-- Rename specification dummy IDs via their injective match order `dmap` to MMB positions
  `nargs + k`, leaving formal arguments `< nargs` unchanged. -/
  def SExpr.renameDummies (nargs : Nat) (dmap : List Nat) : SExpr → Option Preterm
    | .var v =>
        if v < nargs then some (.var v)
        else (findIdx? dmap v).map fun k => .var (nargs + k)
    | .app t args =>
        match SExpr.renameDummiesList nargs dmap args with
        | none => none
        | some args' => some (Preterm.applyArgs (.term t) args')

  def SExpr.renameDummiesList (nargs : Nat) (dmap : List Nat) : List SExpr → Option (List Preterm)
    | [] => some []
    | e :: rest =>
        match e.renameDummies nargs dmap with
        | none => none
        | some e' =>
            match SExpr.renameDummiesList nargs dmap rest with
            | none => none
            | some rest' => some (e' :: rest')
end

mutual
  theorem SExpr.renameDummies_append {nargs : Nat} {dmap extra : List Nat} {e : SExpr} {pt : Preterm}
      (h : e.renameDummies nargs dmap = some pt) :
      e.renameDummies nargs (dmap ++ extra) = some pt := by
    match e with
    | .var v =>
        unfold SExpr.renameDummies at h ⊢
        split at h
        · next hlt =>
            simp only [hlt, ↓reduceIte] at h ⊢
            exact h
        · next hge =>
            simp only [hge, ↓reduceIte] at h ⊢
            cases hf : findIdx? dmap v with
            | none => simp [hf] at h
            | some k =>
                simp only [hf, Option.map_some, Option.some.injEq] at h
                rw [findIdx_append_left hf, Option.map_some, h]
    | .app t args =>
        unfold SExpr.renameDummies at h ⊢
        cases hl : SExpr.renameDummiesList nargs dmap args with
        | none => simp [hl] at h
        | some args' =>
            simp only [hl, Option.some.injEq] at h
            rw [SExpr.renameDummiesList_append hl]
            simp [h]

  theorem SExpr.renameDummiesList_append {nargs : Nat} {dmap extra : List Nat}
      {es : List SExpr} {pts : List Preterm}
      (h : SExpr.renameDummiesList nargs dmap es = some pts) :
      SExpr.renameDummiesList nargs (dmap ++ extra) es = some pts := by
    match es with
    | [] => simpa [SExpr.renameDummiesList] using h
    | e :: rest =>
        unfold SExpr.renameDummiesList at h ⊢
        cases he : e.renameDummies nargs dmap with
        | none => simp [he] at h
        | some e' =>
            simp only [he] at h
            cases hr : SExpr.renameDummiesList nargs dmap rest with
            | none => simp [hr] at h
            | some rest' =>
                simp only [hr, Option.some.injEq] at h
                rw [SExpr.renameDummies_append he, SExpr.renameDummiesList_append hr]
                simp [h]
end

-- Every term application inside `e` has the exact arity recorded in `arity`.
mutual
  def SExpr.AritiesOk (arity : Nat → Option Nat) : SExpr → Prop
    | .var _ => True
    | .app t args => arity t = some args.length ∧ SExpr.ListAritiesOk arity args

  def SExpr.ListAritiesOk (arity : Nat → Option Nat) : List SExpr → Prop
    | [] => True
    | e :: rest => e.AritiesOk arity ∧ SExpr.ListAritiesOk arity rest
end

-- `SExpr` whose variables are all formal parameters `< nargs` (no dummies).
mutual
  def SExpr.AllFormal (nargs : Nat) : SExpr → Prop
    | .var v => v < nargs
    | .app _ args => SExpr.ListAllFormal nargs args

  def SExpr.ListAllFormal (nargs : Nat) : List SExpr → Prop
    | [] => True
    | e :: rest => e.AllFormal nargs ∧ SExpr.ListAllFormal nargs rest
end

private theorem SExpr.listAllFormal_append {nargs : Nat} {xs ys : List SExpr}
    (hx : SExpr.ListAllFormal nargs xs) (hy : SExpr.ListAllFormal nargs ys) :
    SExpr.ListAllFormal nargs (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a t ih => exact ⟨hx.1, ih hx.2⟩

mutual
  theorem SExpr.renameDummies_of_allFormal {nargs : Nat} {dmap : List Nat} {e : SExpr}
      (hf : e.AllFormal nargs) :
      e.renameDummies nargs dmap = some e.toPreterm := by
    match e with
    | .var v =>
        have hlt : v < nargs := hf
        simp [SExpr.renameDummies, SExpr.toPreterm, hlt]
    | .app t args =>
        simp only [SExpr.renameDummies, SExpr.toPreterm]
        rw [SExpr.renameDummiesList_of_allFormal hf, SExpr.toPretermList_eq_map]

  theorem SExpr.renameDummiesList_of_allFormal {nargs : Nat} {dmap : List Nat} {es : List SExpr}
      (hf : SExpr.ListAllFormal nargs es) :
      SExpr.renameDummiesList nargs dmap es = some (es.map SExpr.toPreterm) := by
    match es with
    | [] => rfl
    | e :: rest =>
        simp only [SExpr.renameDummiesList, List.map_cons]
        rw [SExpr.renameDummies_of_allFormal hf.1, SExpr.renameDummiesList_of_allFormal hf.2]
end

/-- Heap correspondence between `check.expr`'s `(uh, drev)` and `Statements.Decoding`,
parameterized by a strict upper bound `bound` on sizes of expressions currently being matched:
any `none` slot in `dec.slots` corresponds to an open ancestor `UTermSave` in `uh` whose
`SExpr.size` is strictly greater than `bound`, so no `URef` during the current sub-match can
ever collide with an unfinished `UTermSave` slot. -/
structure UnifyStateRel (nargs : Nat) (vs : Nat → Option Nat) (bound : Nat)
    (dec : Statements.Decoding) (uh : List SExpr) (drev : List Nat) : Prop where
  lenEq : uh.length = dec.slots.length
  nargsLe : nargs ≤ uh.length
  dummyInv : DummyHeapInv nargs uh drev
  dummiesEq : drev.reverse.map vs = dec.dummies.map some
  slotRel : ∀ i (hi : i < uh.length),
    match dec.slots[i]? with
    | some (some pt) => uh[i].renameDummies nargs drev.reverse = some pt
    | some none => bound < uh[i].size
    | none => False

private theorem unifyStateRel_weaken {nargs : Nat} {vs : Nat → Option Nat} {b1 b2 : Nat}
    {dec : Statements.Decoding} {uh : List SExpr} {drev : List Nat}
    (hle : b1 ≤ b2) (h : UnifyStateRel nargs vs b2 dec uh drev) :
    UnifyStateRel nargs vs b1 dec uh drev := by
  refine ⟨h.lenEq, h.nargsLe, h.dummyInv, h.dummiesEq, fun i hi => ?_⟩
  have hr := h.slotRel i hi
  cases hs : dec.slots[i]? with
  | none => simp [hs] at hr
  | some opt =>
      cases opt with
      | none => simp [hs] at hr ⊢; omega
      | some pt => simpa [hs] using hr

private theorem unifyStateRel_init (nargs : Nat) (vs : Nat → Option Nat) (bound : Nat) :
    UnifyStateRel nargs vs bound (Statements.initial nargs) ((List.range nargs).map SExpr.var) [] := by
  refine ⟨by simp [Statements.initial], by simp, dummyHeapInv_init nargs, rfl, fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  simp only [Statements.initial, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    List.getElem_map, List.getElem_range, SExpr.renameDummies, hi, ↓reduceIte]

private theorem listSize_ge_mem {e : SExpr} {es : List SExpr} (hm : e ∈ es) :
    e.size ≤ SExpr.listSize es := by
  induction es with
  | nil => cases hm
  | cons a t ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · simp [SExpr.listSize]
      · have := ih hm; simp [SExpr.listSize]; omega

private theorem unifyStateRel_push_save {nargs : Nat} {vs : Nat → Option Nat}
    {dec : Statements.Decoding} {uh : List SExpr} {drev : List Nat}
    {tid : Nat} {eargs : List SExpr}
    (h : UnifyStateRel nargs vs (SExpr.app tid eargs).size dec uh drev) :
    UnifyStateRel nargs vs (SExpr.listSize eargs)
      { dec with slots := dec.slots ++ [none] } (uh ++ [.app tid eargs]) drev := by
  have hlt : SExpr.listSize eargs < (SExpr.app tid eargs).size := by
    simp [SExpr.size]
  have hnle : nargs ≤ uh.length := h.nargsLe
  refine ⟨by simp [h.lenEq], by simp; omega, dummyHeapInv_push_app h.dummyInv tid eargs,
    h.dummiesEq, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hi' : i < uh.length
  · have his : i < dec.slots.length := h.lenEq ▸ hi'
    rw [List.getElem?_append_left his, List.getElem_append_left hi']
    have hr := h.slotRel i hi'
    cases hs : dec.slots[i]? with
    | none => simp [hs] at hr
    | some opt =>
        cases opt with
        | none => simp [hs] at hr ⊢; omega
        | some pt => simpa [hs] using hr
  · have heq : i = uh.length := by omega
    subst heq
    have h1 : (dec.slots ++ [none])[uh.length]? = some none := by
      rw [h.lenEq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    have h2 : (uh ++ [.app tid eargs])[uh.length] = .app tid eargs := by
      simp
    rw [h1, h2]
    exact hlt

private theorem unifyStateRel_fill_save {nargs : Nat} {vs : Nat → Option Nat} {bound : Nat}
    {dec : Statements.Decoding} {uh : List SExpr} {drev : List Nat}
    {slot : Nat} {se : SExpr} {pt : Preterm}
    (hslot : slot < uh.length) (hse : uh[slot] = se)
    (hren : se.renameDummies nargs drev.reverse = some pt)
    (h : UnifyStateRel nargs vs bound dec uh drev) :
    UnifyStateRel nargs vs bound { dec with slots := dec.slots.set slot (some pt) } uh drev := by
  refine ⟨by simp [h.lenEq], h.nargsLe, h.dummyInv, h.dummiesEq, fun i hi => ?_⟩
  by_cases his : i = slot
  · subst his
    have hlt : i < dec.slots.length := h.lenEq ▸ hi
    rw [List.getElem?_set_self hlt, hse]
    exact hren
  · rw [List.getElem?_set_ne (Ne.symm his)]
    exact h.slotRel i hi

private theorem unifyStateRel_push_dummy {nargs : Nat} {vs : Nat → Option Nat} {bound : Nat}
    {dec : Statements.Decoding} {uh : List SExpr} {drev : List Nat}
    {vid gsrt : Nat} (hge : nargs ≤ vid) (hvs : vs vid = some gsrt)
    (hfresh : uheapHasDummy nargs uh vid = false)
    (h : UnifyStateRel nargs vs bound dec uh drev) :
    UnifyStateRel nargs vs bound
      ⟨dec.slots ++ [some (.var (nargs + dec.dummies.length))], dec.dummies ++ [gsrt]⟩
      (uh ++ [.var vid]) (vid :: drev) := by
  have hdlen : drev.reverse.length = dec.dummies.length := by
    have := congrArg List.length h.dummiesEq
    simpa using this
  have hnotmem : vid ∉ drev.reverse := by
    intro hm
    have hm' : vid ∈ drev := List.mem_reverse.mp hm
    have ht := (uheapHasDummy_iff nargs uh vid).mpr ((h.dummyInv.2.2 vid).mp hm')
    rw [ht] at hfresh
    cases hfresh
  have hnle : nargs ≤ uh.length := h.nargsLe
  refine ⟨by simp [h.lenEq], by simp; omega,
    dummyHeapInv_push_var h.dummyInv h.nargsLe hge hfresh, ?_, fun i hi => ?_⟩
  · simp [List.reverse_cons, h.dummiesEq, hvs]
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < uh.length
    · have his : i < dec.slots.length := h.lenEq ▸ hi'
      rw [List.getElem?_append_left his, List.getElem_append_left hi']
      have hr := h.slotRel i hi'
      cases hs : dec.slots[i]? with
      | none => simp [hs] at hr
      | some opt =>
          cases opt with
          | none => simpa [hs] using hr
          | some pt =>
              simp only [hs] at hr ⊢
              rw [List.reverse_cons]
              exact SExpr.renameDummies_append hr
    · have heq : i = uh.length := by omega
      subst heq
      have h1 : (dec.slots ++ [some (.var (nargs + dec.dummies.length))])[uh.length]? =
          some (some (.var (nargs + dec.dummies.length))) := by
        rw [h.lenEq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      have h2 : (uh ++ [.var vid])[uh.length] = .var vid := by
        simp
      rw [h1, h2]
      simp only [List.reverse_cons, SExpr.renameDummies, Nat.not_lt.mpr hge, ↓reduceIte]
      rw [findIdx_append_fresh hnotmem, hdlen]
      rfl

private def SlotsRefines (s1 s2 : List (Option Preterm)) : Prop :=
  s1.length ≤ s2.length ∧
  (∀ i, i < s1.length → s2[i]? = s1[i]? ∨ ∃ pt, s2[i]? = some (some pt)) ∧
  (∀ i, s1.length ≤ i → i < s2.length → ∃ pt, s2[i]? = some (some pt))

private theorem slotsRefines_refl (s : List (Option Preterm)) : SlotsRefines s s :=
  ⟨Nat.le_refl _, fun _ _ => Or.inl rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

private theorem slotsRefines_trans {s1 s2 s3 : List (Option Preterm)}
    (h12 : SlotsRefines s1 s2) (h23 : SlotsRefines s2 s3) : SlotsRefines s1 s3 := by
  refine ⟨Nat.le_trans h12.1 h23.1, ?_, ?_⟩
  · intro i hi
    rcases h23.2.1 i (Nat.lt_of_lt_of_le hi h12.1) with hsame | ⟨pt, hfilled⟩
    · rw [hsame]; exact h12.2.1 i hi
    · exact Or.inr ⟨pt, hfilled⟩
  · intro i hge hlt
    by_cases hlt2 : i < s2.length
    · obtain ⟨pt, h2⟩ := h12.2.2 i hge hlt2
      rcases h23.2.1 i hlt2 with hsame | ⟨pt', h3⟩
      · exact ⟨pt, hsame.trans h2⟩
      · exact ⟨pt', h3⟩
    · exact h23.2.2 i (Nat.le_of_not_lt hlt2) hlt

private theorem slotsRefines_push_some (s : List (Option Preterm)) (pt : Preterm) :
    SlotsRefines s (s ++ [some pt]) := by
  refine ⟨by simp, fun i hi => Or.inl (List.getElem?_append_left hi), fun i hge hlt => ?_⟩
  simp only [List.length_append, List.length_singleton] at hlt
  have hi : i = s.length := by omega
  subst hi
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  exact ⟨pt, rfl⟩

private theorem slotsRefines_save_block {s1 s2 : List (Option Preterm)}
    (h : SlotsRefines (s1 ++ [none]) s2) (pt : Preterm) :
    SlotsRefines s1 (s2.set s1.length (some pt)) := by
  have hlen1 : s1.length < s2.length := by
    have := h.1; simp only [List.length_append, List.length_singleton] at this; omega
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro i hi
    have hne : s1.length ≠ i := Nat.ne_of_gt hi
    rw [List.getElem?_set_ne hne]
    have hlt1 : i < (s1 ++ [none]).length := by simp; omega
    rcases h.2.1 i hlt1 with hsame | ⟨p, hf⟩
    · rw [List.getElem?_append_left hi] at hsame
      exact Or.inl hsame
    · exact Or.inr ⟨p, hf⟩
  · intro i hge hlt
    rw [List.length_set] at hlt
    by_cases heq : i = s1.length
    · subst heq
      rw [List.getElem?_set_self hlen1]
      exact ⟨pt, rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)]
      exact h.2.2 i (by simp; omega) hlt

private theorem unifyStateRel_restore_bound {nargs : Nat} {vs : Nat → Option Nat}
    {bSmall bBig : Nat} {dec1 dec2 : Statements.Decoding}
    {uh1 uh2 : List SExpr} {drev1 drev2 : List Nat}
    (h1 : UnifyStateRel nargs vs bBig dec1 uh1 drev1)
    (h2 : UnifyStateRel nargs vs bSmall dec2 uh2 drev2)
    (hpref : ∀ i (hi : i < uh1.length), uh2[i]? = some uh1[i])
    (href : SlotsRefines dec1.slots dec2.slots) :
    UnifyStateRel nargs vs bBig dec2 uh2 drev2 := by
  refine ⟨h2.lenEq, h2.nargsLe, h2.dummyInv, h2.dummiesEq, fun i hi => ?_⟩
  have hr2 := h2.slotRel i hi
  cases hs2 : dec2.slots[i]? with
  | none => simp [hs2] at hr2
  | some opt =>
      cases opt with
      | some pt => simpa [hs2] using hr2
      | none =>
          by_cases hi1 : i < uh1.length
          · have his1 : i < dec1.slots.length := h1.lenEq ▸ hi1
            rcases href.2.1 i his1 with hsame | ⟨pt, hfilled⟩
            · have hs1 : dec1.slots[i]? = some none := hsame.symm.trans hs2
              have hr1 := h1.slotRel i hi1
              simp only [hs1] at hr1
              have huh : uh2[i] = uh1[i] := by
                have := hpref i hi1
                rw [List.getElem?_eq_getElem hi] at this
                exact Option.some.inj this
              rw [huh]
              exact hr1
            · rw [hfilled] at hs2; cases hs2
          · have hge1 : dec1.slots.length ≤ i := by rw [← h1.lenEq]; omega
            have hlt2 : i < dec2.slots.length := h2.lenEq ▸ hi
            obtain ⟨pt, hfilled⟩ := href.2.2 i hge1 hlt2
            rw [hfilled] at hs2; cases hs2

/-- Generalized core fuel induction proving simultaneously that `checkExprLoop` on a prefix of
`ucmds` refines BOTH `Statements.decodeExpr` (when `2 * ucmds.length ≤ fuel`) and
`Statements.decodeExprs` (when `2 * ucmds.length + 1 ≤ fuel`), with zero self-referential
`UTermSave` reads. -/
private theorem checkExprLoop_refines_decode_both
    (arity : Nat → Option Nat) (nargs : Nat) (vs : Nat → Option Nat) (fuel : Nat) :
    (∀ (ucmds : List UnifyCmd) (e : SExpr) (srest rhyps uh : List SExpr)
        (drev dids : List Nat) (uhEnd : List SExpr) (dec : Statements.Decoding) (bound : Nat),
      e.AritiesOk arity →
      e.size ≤ bound →
      2 * ucmds.length ≤ fuel →
      UnifyStateRel nargs vs bound dec uh drev →
      checkExprLoop nargs vs ucmds (e :: srest) rhyps uh drev = some (dids, uhEnd) →
      ∃ (pt : Preterm) (dec' : Statements.Decoding) (rest : List UnifyCmd)
        (uh' : List SExpr) (drev' ext : List Nat),
        rest.length < ucmds.length ∧
        drev'.reverse = drev.reverse ++ ext ∧
        Statements.decodeExpr arity nargs fuel dec ucmds = some (pt, dec', rest) ∧
        e.renameDummies nargs drev'.reverse = some pt ∧
        SlotsRefines dec.slots dec'.slots ∧
        (∀ i (hi : i < uh.length), uh'[i]? = some uh[i]) ∧
        UnifyStateRel nargs vs bound dec' uh' drev' ∧
        checkExprLoop nargs vs rest srest rhyps uh' drev' = some (dids, uhEnd))
    ∧
    (∀ (ucmds : List UnifyCmd) (es srest rhyps uh : List SExpr)
        (drev dids : List Nat) (uhEnd : List SExpr) (dec : Statements.Decoding) (bound : Nat),
      SExpr.ListAritiesOk arity es →
      (∀ e ∈ es, e.size ≤ bound) →
      2 * ucmds.length + 1 ≤ fuel →
      UnifyStateRel nargs vs bound dec uh drev →
      checkExprLoop nargs vs ucmds (es ++ srest) rhyps uh drev = some (dids, uhEnd) →
      ∃ (pts : List Preterm) (dec' : Statements.Decoding) (rest : List UnifyCmd)
        (uh' : List SExpr) (drev' ext : List Nat),
        rest.length ≤ ucmds.length ∧
        drev'.reverse = drev.reverse ++ ext ∧
        Statements.decodeExprs arity nargs fuel es.length dec ucmds = some (pts, dec', rest) ∧
        SExpr.renameDummiesList nargs drev'.reverse es = some pts ∧
        SlotsRefines dec.slots dec'.slots ∧
        (∀ i (hi : i < uh.length), uh'[i]? = some uh[i]) ∧
        UnifyStateRel nargs vs bound dec' uh' drev' ∧
        checkExprLoop nargs vs rest srest rhyps uh' drev' = some (dids, uhEnd)) := by
  induction fuel with
  | zero =>
      constructor
      · intro ucmds e srest rhyps uh drev dids uhEnd dec bound _ _ hfuel _ hrun
        have hu : ucmds = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu
        cases hrun
      · intro ucmds es srest rhyps uh drev dids uhEnd dec bound _ _ hfuel _ _
        omega
  | succ fuel ih =>
      rcases ih with ⟨ihExpr, ihExprs⟩
      constructor
      · -- Single expression `decodeExpr`
        intro ucmds e srest rhyps uh drev dids uhEnd dec bound harity hbound hfuel hrel hrun
        cases ucmds with
        | nil => cases hrun
        | cons cmd urest =>
            have hfuelSub : 2 * urest.length + 1 ≤ fuel := by
              simp only [List.length_cons] at hfuel; omega
            cases cmd with
            | ref idx =>
                unfold checkExprLoop at hrun
                cases hget : uh[idx]? with
                | none => simp [hget] at hrun
                | some he =>
                    simp only [hget] at hrun
                    split at hrun
                    · next hdeq =>
                        have heeq : he = e := (deepEq_iff_eq he e).mp hdeq
                        have hidx : idx < uh.length := by
                          by_contra hge
                          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
                          cases hget
                        have huh : uh[idx] = e := by
                          rw [List.getElem?_eq_getElem hidx] at hget
                          exact (Option.some.inj hget).trans heeq
                        have hr := hrel.slotRel idx hidx
                        cases hslot : dec.slots[idx]? with
                        | none => simp [hslot] at hr
                        | some opt =>
                            cases opt with
                            | none =>
                                simp only [hslot, huh] at hr
                                omega
                            | some pt =>
                                simp only [hslot, huh] at hr
                                refine ⟨pt, dec, urest, uh, drev, [], by simp, by simp, ?_, hr,
                                  slotsRefines_refl _, fun i hi => List.getElem?_eq_getElem hi,
                                  hrel, hrun⟩
                                simp [Statements.decodeExpr, hslot]
                    · cases hrun
            | term tid =>
                cases e with
                | var _ => cases hrun
                | app gtid eargs =>
                    unfold checkExprLoop at hrun
                    split at hrun
                    · next hteq =>
                        have ht : gtid = tid := eq_of_beq hteq
                        subst gtid
                        rcases harity with ⟨har, hargsOk⟩
                        have hleArgs : ∀ a ∈ eargs, a.size ≤ bound := fun a ha =>
                          Nat.le_trans (listSize_ge_mem ha)
                            (Nat.le_trans (by simp [SExpr.size]) hbound)
                        obtain ⟨pts, dec1, rest1, uh1, drev1, ext, hlen, hext, hdec, hren,
                                href, hpref, hrel1, hrun1⟩ :=
                          ihExprs urest eargs srest rhyps uh drev dids uhEnd dec bound
                            hargsOk hleArgs hfuelSub hrel hrun
                        refine ⟨Preterm.applyArgs (.term tid) pts, dec1, rest1, uh1, drev1, ext,
                          by simp; omega, hext, ?_, ?_, href, hpref, hrel1, hrun1⟩
                        · simp [Statements.decodeExpr, har, hdec]
                        · simp [SExpr.renameDummies, hren]
                    · cases hrun
            | termSave tid =>
                cases e with
                | var _ => cases hrun
                | app gtid eargs =>
                    unfold checkExprLoop at hrun
                    split at hrun
                    · next hteq =>
                        have ht : gtid = tid := eq_of_beq hteq
                        subst gtid
                        rcases harity with ⟨har, hargsOk⟩
                        let uhSave := uh ++ [.app tid eargs]
                        let decSave : Statements.Decoding := { dec with slots := dec.slots ++ [none] }
                        have hrelBound : UnifyStateRel nargs vs (SExpr.app tid eargs).size dec uh drev :=
                          unifyStateRel_weaken hbound hrel
                        have hrelSave : UnifyStateRel nargs vs (SExpr.listSize eargs) decSave uhSave drev :=
                          unifyStateRel_push_save hrelBound
                        have hleArgs : ∀ a ∈ eargs, a.size ≤ SExpr.listSize eargs :=
                          fun a ha => listSize_ge_mem ha
                        obtain ⟨pts, dec1, rest1, uh1, drev1, ext, hlen, hext, hdec, hren,
                                href1, hpref1, hrel1, hrun1⟩ :=
                          ihExprs urest eargs srest rhyps uhSave drev dids uhEnd decSave (SExpr.listSize eargs)
                            hargsOk hleArgs hfuelSub hrelSave hrun
                        let pt := Preterm.applyArgs (.term tid) pts
                        let slot := dec.slots.length
                        let decFinal : Statements.Decoding := { dec1 with slots := dec1.slots.set slot (some pt) }
                        have hslotUh : slot < uh1.length := by
                          have h1 : uhSave.length ≤ uh1.length := by
                            have := hrel1.lenEq; have := href1.1
                            simp [decSave, uhSave, hrel.lenEq] at this ⊢; omega
                          simp only [uhSave, List.length_append, List.length_singleton] at h1
                          have : slot = uh.length := hrel.lenEq.symm
                          omega
                        have hslotEq : uh1[slot] = .app tid eargs := by
                          have hslotSave : slot < uhSave.length := by
                            simp [uhSave, slot, hrel.lenEq]
                          have hp := hpref1 slot hslotSave
                          have hsaveGet : uhSave[slot] = .app tid eargs := by
                            simp [uhSave, slot, hrel.lenEq]
                          rw [hsaveGet, List.getElem?_eq_getElem hslotUh] at hp
                          exact Option.some.inj hp
                        have hrenApp : (SExpr.app tid eargs).renameDummies nargs drev1.reverse = some pt := by
                          simp [SExpr.renameDummies, hren, pt]
                        have hrelFilled : UnifyStateRel nargs vs (SExpr.listSize eargs) decFinal uh1 drev1 :=
                          unifyStateRel_fill_save hslotUh hslotEq hrenApp hrel1
                        have hprefOrig : ∀ i (hi : i < uh.length), uh1[i]? = some uh[i] := by
                          intro i hi
                          have hiSave : i < uhSave.length := by simp [uhSave]; omega
                          have hp := hpref1 i hiSave
                          have hgs : uhSave[i] = uh[i] := List.getElem_append_left hi
                          simpa [hgs] using hp
                        have hrefOrig : SlotsRefines dec.slots decFinal.slots :=
                          slotsRefines_save_block href1 pt
                        have hrelRestored : UnifyStateRel nargs vs bound decFinal uh1 drev1 :=
                          unifyStateRel_restore_bound hrel hrelFilled hprefOrig hrefOrig
                        refine ⟨pt, decFinal, rest1, uh1, drev1, ext, by simp; omega, hext, ?_,
                          hrenApp, hrefOrig, hprefOrig, hrelRestored, hrun1⟩
                        simp [Statements.decodeExpr, har, decSave, hdec, decFinal, slot, pt]
                    · cases hrun
            | dummy wsrt =>
                cases e with
                | app _ _ => cases hrun
                | var vid =>
                    unfold checkExprLoop at hrun
                    split at hrun
                    · next hge =>
                        cases hvs : vs vid with
                        | none => simp [hvs] at hrun
                        | some gsrt =>
                            simp only [hvs] at hrun
                            split at hrun
                            · next hcond =>
                                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                                rcases hcond with ⟨hweq, hfresh⟩
                                subst hweq
                                let dec1 : Statements.Decoding :=
                                  ⟨dec.slots ++ [some (.var (nargs + dec.dummies.length))],
                                    dec.dummies ++ [wsrt]⟩
                                let uh1 := uh ++ [.var vid]
                                let drev1 := vid :: drev
                                have hrel1 : UnifyStateRel nargs vs bound dec1 uh1 drev1 :=
                                  unifyStateRel_push_dummy hge hvs hfresh hrel
                                have hdlen : drev.reverse.length = dec.dummies.length := by
                                  have := congrArg List.length hrel.dummiesEq
                                  simpa using this
                                have hnotmem : vid ∉ drev.reverse := by
                                  intro hm
                                  have ht := (uheapHasDummy_iff nargs uh vid).mpr
                                    ((hrel.dummyInv.2.2 vid).mp (List.mem_reverse.mp hm))
                                  rw [ht] at hfresh; cases hfresh
                                refine ⟨.var (nargs + dec.dummies.length), dec1, urest, uh1, drev1,
                                  [vid], by simp, by simp [drev1], ?_, ?_,
                                  slotsRefines_push_some _ _, ?_, hrel1, hrun⟩
                                · simp [Statements.decodeExpr, dec1]
                                · simp only [drev1, List.reverse_cons, SExpr.renameDummies,
                                    Nat.not_lt.mpr hge, ↓reduceIte, findIdx_append_fresh hnotmem, hdlen]
                                  rfl
                                · intro i hi
                                  simp [uh1, List.getElem?_append_left hi]
                            · cases hrun
                    · cases hrun
            | hyp => cases hrun
      · -- Expression list `decodeExprs`
        intro ucmds es srest rhyps uh drev dids uhEnd dec bound harity hbound hfuel hrel hrun
        cases es with
        | nil =>
            exact ⟨[], dec, ucmds, uh, drev, [], Nat.le_refl _, by simp, rfl, rfl,
              slotsRefines_refl _, fun i hi => List.getElem?_eq_getElem hi, hrel, hrun⟩
        | cons e esRest =>
            have hfuelExpr : 2 * ucmds.length ≤ fuel := by omega
            have heBound : e.size ≤ bound := hbound e (List.mem_cons_self ..)
            have hesRestBound : ∀ x ∈ esRest, x.size ≤ bound :=
              fun x hx => hbound x (List.mem_cons_of_mem _ hx)
            obtain ⟨pt, dec1, rest1, uh1, drev1, ext1, hlt1, hext1, hdec1, hren1,
                    href1, hpref1, hrel1, hrun1⟩ :=
              ihExpr ucmds e (esRest ++ srest) rhyps uh drev dids uhEnd dec bound
                harity.1 heBound hfuelExpr hrel hrun
            have hfuelRest : 2 * rest1.length + 1 ≤ fuel := by omega
            obtain ⟨pts, dec2, rest2, uh2, drev2, ext2, hle2, hext2, hdec2, hren2,
                    href2, hpref2, hrel2, hrun2⟩ :=
              ihExprs rest1 esRest srest rhyps uh1 drev1 dids uhEnd dec1 bound
                harity.2 hesRestBound hfuelRest hrel1 hrun1
            have hren1' : e.renameDummies nargs drev2.reverse = some pt := by
              rw [hext2]; exact SExpr.renameDummies_append hren1
            have hpref12 : ∀ i (hi : i < uh.length), uh2[i]? = some uh[i] := by
              intro i hi
              have hi1 : i < uh1.length := by
                have := hrel1.lenEq; have := hrel.lenEq; have := href1.1; omega
              have h2 := hpref2 i hi1
              have h1 := hpref1 i hi
              rw [List.getElem?_eq_getElem hi1] at h1
              rw [Option.some.inj h1] at h2
              exact h2
            refine ⟨pt :: pts, dec2, rest2, uh2, drev2, ext1 ++ ext2, by omega,
              by rw [hext2, hext1, List.append_assoc], ?_, ?_,
              slotsRefines_trans href1 href2, hpref12, hrel2, hrun2⟩
            · simp [Statements.decodeExprs, hdec1, hdec2]
            · simp [SExpr.renameDummiesList, hren1', hren2]

/-- **Definition-body unify refinement theorem:** if `MM0Spec.module`'s `check.expr` accepts a
definition's MMB unify stream `ucmds` against elaborated body `body` (with valid term arities),
then `Formats.MMB.Statements.decodeExpr` succeeds on `ucmds` with empty remainder, producing a
`Preterm` equal to `body.renameDummies nargs dids`, dummy sorts matching `vs` on `dids`, and
strictly injective `dids.Nodup`. -/
theorem checkExpr_def_refines_decodeExpr
    (terms : List TermEntry) (nargs : Nat) (vs : Nat → Option Nat)
    (ucmds : List UnifyCmd) (body : SExpr) (dids : List Nat)
    (harity : body.AritiesOk (Statements.arityOf terms))
    (hcheck : checkExpr nargs vs ucmds body [] = some dids) :
    ∃ (pt : Preterm) (dec : Statements.Decoding),
      Statements.decodeExpr (Statements.arityOf terms) nargs (2 * ucmds.length + 2)
        (Statements.initial nargs) ucmds = some (pt, dec, []) ∧
      body.renameDummies nargs dids = some pt ∧
      dids.map vs = dec.dummies.map some ∧
      dids.Nodup := by
  unfold checkExpr at hcheck
  cases hrun : checkExprLoop nargs vs ucmds [body] [] ((List.range nargs).map SExpr.var) [] with
  | none => simp [hrun] at hcheck
  | some res =>
      rcases res with ⟨d, uhEnd⟩
      simp only [hrun, Option.map_some, Option.some.injEq] at hcheck
      subst d
      have hboth := checkExprLoop_refines_decode_both (Statements.arityOf terms) nargs vs (2 * ucmds.length + 2)
      obtain ⟨pt, dec, rest, uh', drev', _, _, _, hdec, hren, _, _, hrel', hrunRest⟩ :=
        hboth.1 ucmds body [] [] ((List.range nargs).map SExpr.var) [] dids uhEnd
          (Statements.initial nargs) body.size harity (Nat.le_refl _) (by omega)
          (unifyStateRel_init nargs vs body.size) hrun
      cases rest with
      | nil =>
          simp only [checkExprLoop, Option.some.injEq, Prod.mk.injEq] at hrunRest
          rcases hrunRest with ⟨hdids, _⟩
          rw [← hdids]
          exact ⟨pt, dec, hdec, hren, hrel'.dummiesEq, List.nodup_reverse.mpr hrel'.dummyInv.1⟩
      | cons cmd _ =>
          cases cmd <;> simp [checkExprLoop] at hrunRest

private theorem checkExprLoop_allFormal_no_dummies
    (nargs : Nat) (vs : Nat → Option Nat) (ucmds : List UnifyCmd)
    (ustack rhyps uh : List SExpr) (drev dids : List Nat) (uhEnd : List SExpr)
    (hstk : SExpr.ListAllFormal nargs ustack) (hrh : SExpr.ListAllFormal nargs rhyps)
    (hrun : checkExprLoop nargs vs ucmds ustack rhyps uh drev = some (dids, uhEnd)) :
    dids = drev.reverse := by
  induction ucmds generalizing ustack rhyps uh drev with
  | nil =>
      cases ustack with
      | nil =>
          cases rhyps with
          | nil =>
              simp only [checkExprLoop, Option.some.injEq, Prod.mk.injEq] at hrun
              exact hrun.1.symm
          | cons _ _ => cases hrun
      | cons _ _ => cases hrun
  | cons cmd urest ih =>
      cases cmd with
      | ref idx =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              unfold checkExprLoop at hrun
              cases hget : uh[idx]? with
              | none => simp [hget] at hrun
              | some he =>
                  simp only [hget] at hrun
                  split at hrun
                  · exact ih srest rhyps uh drev hstk.2 hrh hrun
                  · cases hrun
      | term tid =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              cases e with
              | var _ => cases hrun
              | app gtid eargs =>
                  unfold checkExprLoop at hrun
                  split at hrun
                  · exact ih (eargs ++ srest) rhyps uh drev
                      (SExpr.listAllFormal_append hstk.1 hstk.2) hrh hrun
                  · cases hrun
      | termSave tid =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              cases e with
              | var _ => cases hrun
              | app gtid eargs =>
                  unfold checkExprLoop at hrun
                  split at hrun
                  · exact ih (eargs ++ srest) rhyps (uh ++ [.app gtid eargs]) drev
                      (SExpr.listAllFormal_append hstk.1 hstk.2) hrh hrun
                  · cases hrun
      | dummy wsrt =>
          cases ustack with
          | nil => cases hrun
          | cons e srest =>
              cases e with
              | app _ _ => cases hrun
              | var vid =>
                  have hlt : vid < nargs := hstk.1
                  simp [checkExprLoop, Nat.not_le.mpr hlt] at hrun
      | hyp =>
          cases ustack with
          | cons _ _ => cases hrun
          | nil =>
              cases rhyps with
              | nil => cases hrun
              | cons hh ht =>
                  exact ih [hh] ht uh drev ⟨hrh.1, trivial⟩ hrh.2 hrun

private theorem checkExprLoop_refines_decodeHyps
    (arity : Nat → Option Nat) (nargs : Nat) (vs : Nat → Option Nat) (fuel : Nat) :
    ∀ (ucmds : List UnifyCmd) (rhyps uh : List SExpr) (uhEnd : List SExpr)
      (dec : Statements.Decoding),
      SExpr.ListAritiesOk arity rhyps →
      SExpr.ListAllFormal nargs rhyps →
      2 * ucmds.length ≤ fuel →
      UnifyStateRel nargs vs (SExpr.listSize rhyps) dec uh [] →
      checkExprLoop nargs vs ucmds [] rhyps uh [] = some ([], uhEnd) →
      Statements.decodeHyps arity nargs fuel dec ucmds = some (rhyps.reverse.map SExpr.toPreterm) := by
  induction fuel with
  | zero =>
      intro ucmds rhyps uh uhEnd dec _ _ hfuel _ hrun
      have hu : ucmds = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu
      cases rhyps with
      | nil => rfl
      | cons _ _ => cases hrun
  | succ fuel ih =>
      intro ucmds rhyps uh uhEnd dec harity hform hfuel hrel hrun
      cases ucmds with
      | nil =>
          cases rhyps with
          | nil => rfl
          | cons _ _ => cases hrun
      | cons cmd urest =>
          cases cmd with
          | hyp =>
              cases rhyps with
              | nil => cases hrun
              | cons hh ht =>
                  have hfuelExpr : 2 * urest.length ≤ fuel := by
                    simp only [List.length_cons] at hfuel; omega
                  have hhhBound : hh.size ≤ SExpr.listSize (hh :: ht) := by simp [SExpr.listSize]
                  have hboth := checkExprLoop_refines_decode_both arity nargs vs fuel
                  obtain ⟨pt, dec1, rest1, uh1, drev1, _, hlt1, _, hdec1, hren1,
                          _, _, hrel1, hrun1⟩ :=
                    hboth.1 urest hh [] ht uh [] [] uhEnd dec (SExpr.listSize (hh :: ht))
                      harity.1 hhhBound hfuelExpr hrel hrun
                  have hdrevNil : drev1 = [] := by
                    have := checkExprLoop_allFormal_no_dummies nargs vs rest1 [] ht uh1 drev1 [] uhEnd
                      trivial hform.2 hrun1
                    simpa using List.reverse_eq_nil_iff.mp this.symm
                  subst hdrevNil
                  have hdumNil : dec1.dummies = [] := by
                    have := congrArg List.length hrel1.dummiesEq
                    simpa using List.eq_nil_of_length_eq_zero this.symm
                  have hptEq : pt = hh.toPreterm := by
                    have hf : hh.renameDummies nargs [] = some hh.toPreterm :=
                      SExpr.renameDummies_of_allFormal hform.1
                    have hren1' : hh.renameDummies nargs [] = some pt := hren1
                    rw [hf] at hren1'
                    exact (Option.some.inj hren1').symm
                  have hhtBound : SExpr.listSize ht ≤ SExpr.listSize (hh :: ht) := by
                    simp [SExpr.listSize]
                  have hrel1' : UnifyStateRel nargs vs (SExpr.listSize ht) dec1 uh1 [] :=
                    unifyStateRel_weaken hhtBound hrel1
                  have hfuelRest : 2 * rest1.length ≤ fuel := by omega
                  have ihRest := ih rest1 ht uh1 uhEnd dec1 harity.2 hform.2 hfuelRest hrel1' hrun1
                  simp [Statements.decodeHyps, hdec1, hdumNil, ihRest, hptEq, List.reverse_cons]
          | ref _ => cases hrun
          | term _ => cases hrun
          | termSave _ => cases hrun
          | dummy _ => cases hrun

/-- **Theorem/axiom unify refinement theorem:** if `MM0Spec.module`'s `check.expr` accepts a
theorem/axiom unify stream `entry.unify` against elaborated conclusion `concl` and reversed
hypotheses `rhyps` (with valid term arities and formal variables `< entry.args.length`), then
no dummies occur (`dids = []`) and `Formats.MMB.Statements.theoremDecl` decodes the exact same
`Kernel.TheoremDecl`. -/
theorem checkExpr_thm_refines_theoremDecl
    (terms : List TermEntry) (entry : ThmEntry) (vs : Nat → Option Nat)
    (concl : SExpr) (rhyps : List SExpr) (dids : List Nat)
    (hconclAr : concl.AritiesOk (Statements.arityOf terms))
    (hhypsAr : SExpr.ListAritiesOk (Statements.arityOf terms) rhyps)
    (hconclFm : concl.AllFormal entry.args.length)
    (hhypsFm : SExpr.ListAllFormal entry.args.length rhyps)
    (hcheck : checkExpr entry.args.length vs entry.unify concl rhyps = some dids) :
    dids = [] ∧
    Statements.theoremDecl terms entry =
      some ⟨Statements.context entry.args, rhyps.reverse.map SExpr.toPreterm, concl.toPreterm⟩ := by
  unfold checkExpr at hcheck
  cases hrun : checkExprLoop entry.args.length vs entry.unify [concl] rhyps
      ((List.range entry.args.length).map SExpr.var) [] with
  | none => simp [hrun] at hcheck
  | some res =>
      rcases res with ⟨d, uhEnd⟩
      simp only [hrun, Option.map_some, Option.some.injEq] at hcheck
      subst d
      have hdids : dids = [] :=
        checkExprLoop_allFormal_no_dummies entry.args.length vs entry.unify [concl] rhyps
          ((List.range entry.args.length).map SExpr.var) [] dids uhEnd ⟨hconclFm, trivial⟩ hhypsFm hrun
      subst hdids
      let fuel := 2 * entry.unify.length + 2
      let bound := max concl.size (SExpr.listSize rhyps)
      have hboth := checkExprLoop_refines_decode_both (Statements.arityOf terms) entry.args.length vs fuel
      obtain ⟨pt, dec1, rest1, uh1, drev1, _, hlt1, _, hdec1, hren1, _, _, hrel1, hrun1⟩ :=
        hboth.1 entry.unify concl [] rhyps ((List.range entry.args.length).map SExpr.var) [] [] uhEnd
          (Statements.initial entry.args.length) bound hconclAr (Nat.le_max_left _ _) (by omega)
          (unifyStateRel_init entry.args.length vs bound) hrun
      have hdrevNil : drev1 = [] := by
        have := checkExprLoop_allFormal_no_dummies entry.args.length vs rest1 [] rhyps uh1 drev1 [] uhEnd
          trivial hhypsFm hrun1
        simpa using List.reverse_eq_nil_iff.mp this.symm
      subst hdrevNil
      have hdumNil : dec1.dummies = [] := by
        have := congrArg List.length hrel1.dummiesEq
        simpa using List.eq_nil_of_length_eq_zero this.symm
      have hptEq : pt = concl.toPreterm := by
        have hf : concl.renameDummies entry.args.length [] = some concl.toPreterm :=
          SExpr.renameDummies_of_allFormal hconclFm
        have hren1' : concl.renameDummies entry.args.length [] = some pt := hren1
        rw [hf] at hren1'
        exact (Option.some.inj hren1').symm
      have hrelHyps : UnifyStateRel entry.args.length vs (SExpr.listSize rhyps) dec1 uh1 [] :=
        unifyStateRel_weaken (Nat.le_max_right _ _) hrel1
      have hhypsDec := checkExprLoop_refines_decodeHyps (Statements.arityOf terms) entry.args.length vs fuel
        rest1 rhyps uh1 uhEnd dec1 hhypsAr hhypsFm (by omega) hrelHyps hrun1
      refine ⟨rfl, ?_⟩
      simp [Statements.theoremDecl, fuel, hdec1, hdumNil, hhypsDec, hptEq]

/-! ## Section 5: End-to-End Lockstep Refinement onto `Kernel.SpecificationAdmission.verify?` -/

/-- Specification statements processed in order by `MM0Spec.module` (`next.decl` +
`spec.step-{sort,term,thm,finish}`). Non-exporting notations and coercions are skipped (with
coercion DAG checks enforced), while `input`, `output`, and `import` are always refused. -/
inductive SpecStmt where
  | sort (name : String) (modKws : List SortModKw)
  | term (name : String) (decl : TermDecl)
  | defDecl (name : String) (decl : TermDecl) (body : Option (List Nat × SExpr))
  | axiomDecl (name : String) (decl : TheoremDecl)
  | theoremDecl (name : String) (decl : TheoremDecl)
  | notationDecl
  | coercion (termId : Nat) (srcSort : Nat) (dstSort : Nat)
  | inputDirective
  | outputDirective
  | importDirective

/-- Pure logical projection of a parsed specification stream into resolved
`Kernel.SpecificationEntry` entries (numbering sorts, terms/defs, and axioms/theorems from 0,
ignoring non-exporting notations/coercions, and rejecting invalid modifier order or unsupported
I/O/import directives). -/
def extractSpecEntriesFrom (ns nt nth : Nat) : List SpecStmt → Option (List SpecificationEntry)
  | [] => some []
  | .sort _ modKws :: rest =>
      match parseSortMods modKws with
      | none => none
      | some info =>
          match extractSpecEntriesFrom (ns + 1) nt nth rest with
          | none => none
          | some tail => some (.sort ns info :: tail)
  | .term _ decl :: rest =>
      match extractSpecEntriesFrom ns (nt + 1) nth rest with
      | none => none
      | some tail => some (.term nt decl :: tail)
  | .defDecl _ decl optBody :: rest =>
      match extractSpecEntriesFrom ns (nt + 1) nth rest with
      | none => none
      | some tail =>
          let body := optBody.map fun (ds, e) => ⟨ds, e.toPreterm⟩
          some (.definition nt decl body :: tail)
  | .axiomDecl _ decl :: rest =>
      match extractSpecEntriesFrom ns nt (nth + 1) rest with
      | none => none
      | some tail => some (.axiomDecl nth decl :: tail)
  | .theoremDecl _ decl :: rest =>
      match extractSpecEntriesFrom ns nt (nth + 1) rest with
      | none => none
      | some tail => some (.theoremDecl nth decl :: tail)
  | .notationDecl :: rest => extractSpecEntriesFrom ns nt nth rest
  | .coercion _ _ _ :: rest => extractSpecEntriesFrom ns nt nth rest
  | .inputDirective :: _ | .outputDirective :: _ | .importDirective :: _ => none

def extractSpecEntries (stmts : List SpecStmt) : Option (List SpecificationEntry) :=
  extractSpecEntriesFrom 0 0 0 stmts

/-- Lockstep state of `MM0Spec.module` (`SpecState`): declaration namespaces, counters, and
coercion DAG state alongside the checked `Kernel.Theory`. -/
structure SpecMachineState where
  theory : Theory := {}
  seenSorts : List String := []
  seenTerms : List String := []
  seenThms : List String := []
  nextSort : Nat := 0
  nextTerm : Nat := 0
  nextThm : Nat := 0
  coe : CoeState := {}
  remaining : List SpecStmt

/-- Structurally recursive helper advancing past non-exporting `notationDecl` and `coercion`
statements, enforcing `addCoercion` on every coercion and refusing `input`/`output`/`import`. -/
def drainNonExportingList (nsorts : Nat) (termSig : TermSignature) (coe : CoeState) :
    List SpecStmt → Option (CoeState × List SpecStmt)
  | .notationDecl :: rest => drainNonExportingList nsorts termSig coe rest
  | .coercion tid s1 s2 :: rest =>
      match addCoercion nsorts termSig coe tid s1 s2 with
      | none => none
      | some coe' => drainNonExportingList nsorts termSig coe' rest
  | .inputDirective :: _ | .outputDirective :: _ | .importDirective :: _ => none
  | rest => some (coe, rest)

def drainNonExporting (st : SpecMachineState) : Option SpecMachineState :=
  match drainNonExportingList st.nextSort st.theory.termSignature st.coe st.remaining with
  | none => none
  | some (coe', rem') => some { st with coe := coe', remaining := rem' }

/-- One lockstep declaration check of `MM0Spec.module` paired with `Kernel.Theory.step?`. -/
def specMachineStep? (st : SpecMachineState) (decl : ProofDeclaration) : Option SpecMachineState :=
  if decl.isLocal then
    if ProofDeclaration.auxiliary decl.admission then
      match Theory.step? st.theory decl.admission with
      | none => none
      | some theory' => some { st with theory := theory' }
    else
      none
  else
    match drainNonExporting st with
    | none => none
    | some st =>
        match st.remaining, decl.admission with
        | .sort name modKws :: rest, .sort idx info =>
            match parseSortMods modKws with
            | none => none
            | some parsed =>
                if name ∈ st.seenSorts || idx != st.nextSort || parsed != info then none
                else
                  match Theory.step? st.theory (.sort idx info) with
                  | none => none
                  | some theory' =>
                      let coe' := if info.provable then st.coe.setProv idx idx else st.coe
                      some { st with
                        theory := theory', seenSorts := name :: st.seenSorts,
                        nextSort := st.nextSort + 1, coe := coe', remaining := rest }
        | .term name sdecl :: rest, .term idx actual =>
            if name ∈ st.seenTerms || idx != st.nextTerm || sdecl != actual then none
            else
              match Theory.step? st.theory (.term idx actual) with
              | none => none
              | some theory' =>
                  some { st with
                    theory := theory', seenTerms := name :: st.seenTerms,
                    nextTerm := st.nextTerm + 1, remaining := rest }
        | .defDecl name sdecl optBody :: rest, .definition idx actual body =>
            if name ∈ st.seenTerms || idx != st.nextTerm || sdecl != actual then none
            else
              let bodyOk : Bool :=
                match optBody with
                | none => true
                | some (ds, se) => decide (ds = body.dummies ∧ se.toPreterm = body.expression)
              if !bodyOk then none
              else
                match Theory.step? st.theory (.definition idx actual body) with
                | none => none
                | some theory' =>
                    some { st with
                      theory := theory', seenTerms := name :: st.seenTerms,
                      nextTerm := st.nextTerm + 1, remaining := rest }
        | .axiomDecl name sdecl :: rest, .axiomDecl idx actual =>
            if name ∈ st.seenThms || idx != st.nextThm || sdecl != actual then none
            else
              match Theory.step? st.theory (.axiomDecl idx actual) with
              | none => none
              | some theory' =>
                  some { st with
                    theory := theory', seenThms := name :: st.seenThms,
                    nextThm := st.nextThm + 1, remaining := rest }
        | .theoremDecl name sdecl :: rest, .theoremDecl idx actual dummies proof =>
            if name ∈ st.seenThms || idx != st.nextThm || sdecl != actual then none
            else
              match Theory.step? st.theory (.theoremDecl idx actual dummies proof) with
              | none => none
              | some theory' =>
                  some { st with
                    theory := theory', seenThms := name :: st.seenThms,
                    nextThm := st.nextThm + 1, remaining := rest }
        | _, _ => none

def specMachineRun? : SpecMachineState → List ProofDeclaration → Option SpecMachineState
  | st, [] => some st
  | st, decl :: rest =>
      match specMachineStep? st decl with
      | none => none
      | some next => specMachineRun? next rest

/-- Full end-to-end lockstep verifier (`spec.check-bytes` + `spec.step-{sort,term,thm}` +
`spec.step-finish`), starting from empty `Theory` `{}` and empty `SpecState`. -/
def specMachineVerify? (bytes : List UInt8) (stmts : List SpecStmt)
    (decls : List ProofDeclaration) : Option Theory :=
  if !specCheckBytes bytes then none
  else
    match specMachineRun? { remaining := stmts } decls with
    | none => none
    | some st1 =>
        match drainNonExporting st1 with
        | none => none
        | some stEnd => if stEnd.remaining.isEmpty then some stEnd.theory else none

private theorem drainNonExportingList_preserves_entries
    (nsorts nt nth : Nat) (termSig : TermSignature)
    (stmts rem' : List SpecStmt) (coe coe' : CoeState)
    (h : drainNonExportingList nsorts termSig coe stmts = some (coe', rem')) :
    extractSpecEntriesFrom nsorts nt nth stmts = extractSpecEntriesFrom nsorts nt nth rem' := by
  induction stmts generalizing coe with
  | nil =>
      simp only [drainNonExportingList, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.2]
  | cons stmt rest ih =>
      cases stmt with
      | notationDecl => exact ih coe h
      | coercion tid s1 s2 =>
          unfold drainNonExportingList at h
          cases hcoe : addCoercion nsorts termSig coe tid s1 s2 with
          | none => simp [hcoe] at h
          | some coe1 =>
              simp only [hcoe] at h
              exact ih coe1 h
      | inputDirective | outputDirective | importDirective => cases h
      | sort _ _ | term _ _ | defDecl _ _ _ | axiomDecl _ _ | theoremDecl _ _ =>
          simp only [drainNonExportingList, Option.some.injEq, Prod.mk.injEq] at h
          rw [h.2]

private theorem drainNonExporting_preserves_theory_and_entries
    {st st' : SpecMachineState} (hdrain : drainNonExporting st = some st') :
    st'.theory = st.theory ∧
    st'.nextSort = st.nextSort ∧
    st'.nextTerm = st.nextTerm ∧
    st'.nextThm = st.nextThm ∧
    extractSpecEntriesFrom st.nextSort st.nextTerm st.nextThm st.remaining =
      extractSpecEntriesFrom st'.nextSort st'.nextTerm st'.nextThm st'.remaining := by
  unfold drainNonExporting at hdrain
  cases h : drainNonExportingList st.nextSort st.theory.termSignature st.coe st.remaining with
  | none => simp [h] at hdrain
  | some p =>
      rcases p with ⟨coe', rem'⟩
      simp only [h, Option.some.injEq] at hdrain
      subst st'
      exact ⟨rfl, rfl, rfl, rfl,
        drainNonExportingList_preserves_entries st.nextSort st.nextTerm st.nextThm
          st.theory.termSignature st.remaining rem' st.coe coe' h⟩

private theorem specMachineStep_refines_step
    {st st' : SpecMachineState} {decl : ProofDeclaration} {tailEntries : List SpecificationEntry}
    (hstep : specMachineStep? st decl = some st')
    (htail : extractSpecEntriesFrom st'.nextSort st'.nextTerm st'.nextThm st'.remaining = some tailEntries) :
    ∃ entries,
      extractSpecEntriesFrom st.nextSort st.nextTerm st.nextThm st.remaining = some entries ∧
      SpecificationAdmission.Step ⟨st.theory, entries⟩ decl ⟨st'.theory, tailEntries⟩ := by
  rcases decl with ⟨adm, isLocal⟩
  cases isLocal with
  | true =>
      unfold specMachineStep? at hstep
      by_cases haux : ProofDeclaration.auxiliary adm = true
      · simp only [↓reduceIte, haux] at hstep
        cases hth : Theory.step? st.theory adm with
        | none => simp [hth] at hstep
        | some th' =>
            simp only [hth, Option.some.injEq] at hstep
            subst st'
            refine ⟨tailEntries, htail, ?_⟩
            exact .auxiliary ((ProofDeclaration.auxiliary_iff _).mp haux)
              ((Theory.step_eq_some_iff _ _ _).mp hth)
      · simp [haux] at hstep
  | false =>
      unfold specMachineStep? at hstep
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      cases hd : drainNonExporting st with
      | none => simp [hd] at hstep
      | some st1 =>
          simp only [hd] at hstep
          have ⟨hth1, hns1, hnt1, hnth1, hent1⟩ := drainNonExporting_preserves_theory_and_entries hd
          cases hrem : st1.remaining with
          | nil => simp [hrem] at hstep
          | cons stmt rest =>
              simp only [hrem] at hstep
              cases stmt with
              | sort name modKws =>
                  cases adm with
                  | sort idx info =>
                      cases hpm : parseSortMods modKws with
                      | none => simp [hpm] at hstep
                      | some parsed =>
                          simp only [hpm] at hstep
                          split at hstep
                          · cases hstep
                          · next hok =>
                              simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
                                not_ne_iff] at hok
                              rcases hok with ⟨⟨_, rfl⟩, rfl⟩
                              cases hth : Theory.step? st1.theory (.sort st1.nextSort parsed) with
                              | none => simp [hth] at hstep
                              | some th' =>
                                  simp only [hth, Option.some.injEq] at hstep
                                  subst st'
                                  refine ⟨.sort st1.nextSort parsed :: tailEntries, ?_, ?_⟩
                                  · rw [hent1, hrem]
                                    simp [extractSpecEntriesFrom, hpm, htail]
                                  · rw [← hth1]
                                    exact .publicDecl (.sort _ _) ((Theory.step_eq_some_iff _ _ _).mp hth)
                  | term _ _ | definition _ _ _ | axiomDecl _ _ | theoremDecl _ _ _ _ => simp at hstep
              | term name sdecl =>
                  cases adm with
                  | term idx actual =>
                      dsimp only at hstep
                      split at hstep
                      · cases hstep
                      · next hok =>
                          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
                            not_ne_iff] at hok
                          rcases hok with ⟨⟨_, rfl⟩, rfl⟩
                          cases hth : Theory.step? st1.theory (.term st1.nextTerm sdecl) with
                          | none => simp [hth] at hstep
                          | some th' =>
                              simp only [hth, Option.some.injEq] at hstep
                              subst st'
                              refine ⟨.term st1.nextTerm sdecl :: tailEntries, ?_, ?_⟩
                              · rw [hent1, hrem]
                                simp [extractSpecEntriesFrom, htail]
                              · rw [← hth1]
                                exact .publicDecl (.term _ _) ((Theory.step_eq_some_iff _ _ _).mp hth)
                  | sort _ _ | definition _ _ _ | axiomDecl _ _ | theoremDecl _ _ _ _ => simp at hstep
              | defDecl name sdecl optBody =>
                  cases adm with
                  | definition idx actual body =>
                      dsimp only at hstep
                      split at hstep
                      · cases hstep
                      · next hok =>
                          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
                            not_ne_iff] at hok
                          rcases hok with ⟨⟨_, rfl⟩, rfl⟩
                          have hbodyStep :
                              (optBody.map (fun p => (⟨p.1, p.2.toPreterm⟩ : Definition.Body)) = none ∨
                               optBody.map (fun p => (⟨p.1, p.2.toPreterm⟩ : Definition.Body)) = some body) ∧
                              ∃ th', Theory.step? st1.theory (.definition st1.nextTerm sdecl body) = some th' ∧
                                st' = { st1 with
                                  theory := th', seenTerms := name :: st1.seenTerms,
                                  nextTerm := st1.nextTerm + 1, remaining := rest } := by
                            cases optBody with
                            | none =>
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                                cases hth : Theory.step? st1.theory (.definition st1.nextTerm sdecl body) with
                                | none => simp [hth] at hstep
                                | some th' =>
                                    simp only [hth, Option.some.injEq] at hstep
                                    exact ⟨Or.inl rfl, th', rfl, hstep.symm⟩
                            | some p =>
                                rcases p with ⟨ds, se⟩
                                dsimp only at hstep
                                by_cases hbe : ds = body.dummies ∧ se.toPreterm = body.expression
                                · simp only [decide_eq_true hbe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                                  cases hth : Theory.step? st1.theory (.definition st1.nextTerm sdecl body) with
                                  | none => simp [hth] at hstep
                                  | some th' =>
                                      simp only [hth, Option.some.injEq] at hstep
                                      rcases body with ⟨bds, bexpr⟩
                                      rcases hbe with ⟨rfl, rfl⟩
                                      exact ⟨Or.inr rfl, th', rfl, hstep.symm⟩
                                · simp [decide_eq_false hbe] at hstep
                          rcases hbodyStep with ⟨hmatchBody, th', hth, hstEq⟩
                          subst hstEq
                          refine ⟨.definition st1.nextTerm sdecl
                              (optBody.map fun p => ⟨p.1, p.2.toPreterm⟩) :: tailEntries, ?_, ?_⟩
                          · rw [hent1, hrem]
                            simp [extractSpecEntriesFrom, htail]
                          · rw [← hth1]
                            exact .publicDecl (.definition _ _ _ _ hmatchBody)
                              ((Theory.step_eq_some_iff _ _ _).mp hth)
                  | sort _ _ | term _ _ | axiomDecl _ _ | theoremDecl _ _ _ _ => simp at hstep
              | axiomDecl name sdecl =>
                  cases adm with
                  | axiomDecl idx actual =>
                      dsimp only at hstep
                      split at hstep
                      · cases hstep
                      · next hok =>
                          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
                            not_ne_iff] at hok
                          rcases hok with ⟨⟨_, rfl⟩, rfl⟩
                          cases hth : Theory.step? st1.theory (.axiomDecl st1.nextThm sdecl) with
                          | none => simp [hth] at hstep
                          | some th' =>
                              simp only [hth, Option.some.injEq] at hstep
                              subst st'
                              refine ⟨.axiomDecl st1.nextThm sdecl :: tailEntries, ?_, ?_⟩
                              · rw [hent1, hrem]
                                simp [extractSpecEntriesFrom, htail]
                              · rw [← hth1]
                                exact .publicDecl (.axiomDecl _ _) ((Theory.step_eq_some_iff _ _ _).mp hth)
                  | sort _ _ | term _ _ | definition _ _ _ | theoremDecl _ _ _ _ => simp at hstep
              | theoremDecl name sdecl =>
                  cases adm with
                  | theoremDecl idx actual dummies proof =>
                      dsimp only at hstep
                      split at hstep
                      · cases hstep
                      · next hok =>
                          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
                            not_ne_iff] at hok
                          rcases hok with ⟨⟨_, rfl⟩, rfl⟩
                          cases hth : Theory.step? st1.theory (.theoremDecl st1.nextThm sdecl dummies proof) with
                          | none => simp [hth] at hstep
                          | some th' =>
                              simp only [hth, Option.some.injEq] at hstep
                              subst st'
                              refine ⟨.theoremDecl st1.nextThm sdecl :: tailEntries, ?_, ?_⟩
                              · rw [hent1, hrem]
                                simp [extractSpecEntriesFrom, htail]
                              · rw [← hth1]
                                exact .publicDecl (.theoremDecl _ _ _ _)
                                  ((Theory.step_eq_some_iff _ _ _).mp hth)
                  | sort _ _ | term _ _ | definition _ _ _ | axiomDecl _ _ => simp at hstep
              | notationDecl | coercion _ _ _ | inputDirective | outputDirective | importDirective =>
                  simp at hstep

private theorem specMachineRun_refines_runs
    (decls : List ProofDeclaration) :
    ∀ {st stEnd : SpecMachineState} {endEntries : List SpecificationEntry},
      specMachineRun? st decls = some stEnd →
      extractSpecEntriesFrom stEnd.nextSort stEnd.nextTerm stEnd.nextThm stEnd.remaining = some endEntries →
      ∃ entries,
        extractSpecEntriesFrom st.nextSort st.nextTerm st.nextThm st.remaining = some entries ∧
        SpecificationAdmission.Runs ⟨st.theory, entries⟩ decls ⟨stEnd.theory, endEntries⟩ := by
  induction decls with
  | nil =>
      intro st stEnd endEntries hrun hend
      simp only [specMachineRun?, Option.some.injEq] at hrun
      subst stEnd
      exact ⟨endEntries, hend, .nil _⟩
  | cons decl rest ih =>
      intro st stEnd endEntries hrun hend
      unfold specMachineRun? at hrun
      cases hs : specMachineStep? st decl with
      | none => simp [hs] at hrun
      | some mid =>
          simp only [hs] at hrun
          obtain ⟨midEntries, hmidExt, hmidRuns⟩ := ih hrun hend
          obtain ⟨entries, hExt, hStep⟩ := specMachineStep_refines_step hs hmidExt
          exact ⟨entries, hExt, .cons hStep hmidRuns⟩

/-- **Closed end-to-end Phase C soundness theorem:**
Starting from the empty theory `{}` and empty `MM0Spec.module` state with **no premise that the
checker itself decides**, any accepted whole-file run `specMachineVerify? bytes stmts decls = some theory`
guarantees:
1. `bytes` is valid RFC 3629 UTF-8 containing neither NUL (`0x00`) nor forbidden whitespace;
2. `stmts` projects cleanly to a resolved `Kernel.SpecificationEntry` list `spec`;
3. `Kernel.SpecificationAdmission.verify? spec decls = some theory`;
4. `Kernel.SpecificationAdmission.Runs ⟨{}, spec⟩ decls ⟨theory, []⟩`;
5. `Kernel.Theory.WellFormed theory`;
6. `declarationAxioms decls = specificationAxioms spec` (exact axiom payloads, order, and multiplicity). -/
theorem specMachineVerify_refines_verify
    (bytes : List UInt8) (stmts : List SpecStmt) (decls : List ProofDeclaration) (theory : Theory)
    (h : specMachineVerify? bytes stmts decls = some theory) :
    ValidUtf8 bytes ∧
    (∀ b ∈ bytes, b ≠ 0 ∧ isForbiddenWs b = false) ∧
    ∃ spec : List SpecificationEntry,
      extractSpecEntries stmts = some spec ∧
      SpecificationAdmission.verify? spec decls = some theory ∧
      SpecificationAdmission.Runs ⟨{}, spec⟩ decls ⟨theory, []⟩ ∧
      Theory.WellFormed theory ∧
      SpecificationAdmission.declarationAxioms decls =
        SpecificationAdmission.specificationAxioms spec := by
  unfold specMachineVerify? at h
  by_cases hbytes : specCheckBytes bytes = true
  · simp only [hbytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hutf, hnoBad⟩ := specCheckBytes_sound bytes hbytes
    cases hrun : specMachineRun? { remaining := stmts } decls with
    | none => simp [hrun] at h
    | some st1 =>
        simp only [hrun] at h
        cases hdrain : drainNonExporting st1 with
        | none => simp [hdrain] at h
        | some stEnd =>
            simp only [hdrain] at h
            cases hrem : stEnd.remaining with
            | cons _ _ => simp [hrem] at h
            | nil =>
                simp only [hrem, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
                subst theory
                have ⟨hthEnd, _, _, _, hentEnd⟩ := drainNonExporting_preserves_theory_and_entries hdrain
                have hst1Ext :
                    extractSpecEntriesFrom st1.nextSort st1.nextTerm st1.nextThm st1.remaining = some [] := by
                  rw [hentEnd, hrem]; rfl
                obtain ⟨spec, hspecExt, hruns⟩ := specMachineRun_refines_runs decls hrun hst1Ext
                have hruns' : SpecificationAdmission.Runs ⟨{}, spec⟩ decls ⟨stEnd.theory, []⟩ := by
                  simpa [hthEnd] using hruns
                have hver : SpecificationAdmission.verify? spec decls = some stEnd.theory :=
                  (SpecificationAdmission.verify_eq_some_iff spec decls stEnd.theory).mpr hruns'
                exact ⟨hutf, hnoBad, spec, hspecExt, hver, hruns',
                  SpecificationAdmission.verified_wellFormed hver,
                  SpecificationAdmission.verified_axioms_exact hver⟩
  · simp [hbytes] at h

/-- Every admitted axiom step in a verified run comes strictly from the next non-local
specification `axiom` entry (`Kernel.SpecificationAdmission.Step.axiom_from_specification`). -/
theorem specMachineStep_axiom_from_specification
    {st st' : SpecMachineState} {index : Nat} {declaration : TheoremDecl} {localFlag : Bool}
    {tailEntries : List SpecificationEntry}
    (hstep : specMachineStep? st ⟨.axiomDecl index declaration, localFlag⟩ = some st')
    (htail : extractSpecEntriesFrom st'.nextSort st'.nextTerm st'.nextThm st'.remaining = some tailEntries) :
    localFlag = false ∧
    extractSpecEntriesFrom st.nextSort st.nextTerm st.nextThm st.remaining =
      some (.axiomDecl index declaration :: tailEntries) := by
  obtain ⟨entries, hent, hkstep⟩ := specMachineStep_refines_step hstep htail
  have ⟨hloc, hpend⟩ := SpecificationAdmission.Step.axiom_from_specification hkstep
  have hentries : entries = .axiomDecl index declaration :: tailEntries := hpend
  exact ⟨hloc, hentries ▸ hent⟩

/-! ## Section 6: Whole-File Positive & Negative Controls -/

section Controls

-- 1. Stage 0 byte & UTF-8 controls (positive + negative)

/-- Positive Stage 0 control: ASCII + LF (`0x0A`) + valid 2/3/4-byte UTF-8 (`é` C3 A9, `→` E2 86 92, `😀` F0 9F 98 80). -/
theorem ctrl_stage0_valid_utf8 :
    specCheckBytes [0x73, 0x6F, 0x72, 0x74, 0x20, 0x77, 0x3B, 0x0A,
                    0xC3, 0xA9, 0xE2, 0x86, 0x92, 0xF0, 0x9F, 0x98, 0x80] = true := by
  decide

/-- Negative Stage 0 control 1: NUL byte (`0x00`) rejected. -/
theorem ctrl_stage0_rejects_nul :
    specCheckBytes [0x73, 0x00, 0x3B] = false := by
  decide

/-- Negative Stage 0 control 2: forbidden whitespace (`\t` 0x09, `\r` 0x0D) rejected. -/
theorem ctrl_stage0_rejects_tab_cr :
    specCheckBytes [0x73, 0x09, 0x3B] = false ∧ specCheckBytes [0x73, 0x0D, 0x0A] = false := by
  decide

/-- Negative Stage 0 control 3: overlong UTF-8 (`C0 AF`), UTF-16 surrogate (`ED A0 80`),
and codepoint > U+10FFFF (`F4 90 80 80`) all rejected. -/
theorem ctrl_stage0_rejects_bad_utf8 :
    specCheckBytes [0xC0, 0xAF] = false ∧
    specCheckBytes [0xED, 0xA0, 0x80] = false ∧
    specCheckBytes [0xF4, 0x90, 0x80, 0x80] = false := by
  decide

-- 2. Stage 1 sort-modifier ordering & directive refusal controls

theorem ctrl_stage1_mod_order :
    (parseSortMods [.pure, .strict, .provable, .free]).isSome = true ∧
    parseSortMods [.strict, .pure] = none ∧
    parseSortMods [.pure, .pure] = none := by
  decide

theorem ctrl_stage1_refuses_io_import :
    nextDeclDispatch false {} .inputKw .eof true = .unsupportedIO ∧
    nextDeclDispatch false {} .outputKw .eof true = .unsupportedIO ∧
    nextDeclDispatch false {} .importKw .eof true = .unsupportedImport := by
  decide

-- 3. Stage 2 coercion DAG controls (positive chain + negative cycle & diamond)

private def coeSig : TermSignature
  | 0 => some ⟨[.regular 0 ∅], 1, ∅⟩
  | 1 => some ⟨[.regular 1 ∅], 2, ∅⟩
  | 2 => some ⟨[.regular 0 ∅], 2, ∅⟩
  | 3 => some ⟨[.regular 2 ∅], 0, ∅⟩
  | _ => none

/-- Positive coercion control: chain `0 → 1 → 2` inserts `c1(c0(v0))`; negative controls:
cycle `2 → 0` and diamond `0 → 2` are refused. -/
theorem ctrl_stage2_coercion_dag :
    (match addCoercion 3 coeSig {} 0 0 1 with
     | none => none
     | some s1 =>
         match addCoercion 3 coeSig s1 1 1 2 with
         | none => none
         | some s2 =>
             match coerceTo 8 s2 coeSig (.var 0) 0 2 2 with
             | none => none
             | some e' =>
                 some (e'.toPreterm,
                       addCoercion 3 coeSig s2 3 2 0,
                       addCoercion 3 coeSig s2 2 0 2)) =
    some (Preterm.applyArgs (.term 1) [Preterm.applyArgs (.term 0) [.var 0]], none, none) := by
  decide

-- 4. Lockstep unify-stream & injective dummy controls

private def dummyVs : Nat → Option Nat
  | 1 => some 0
  | 2 => some 0
  | _ => none

/-- Positive dummy control: two distinct dummies `v1, v2` match `[term 0, dummy 0, dummy 0]`.
Negative dummy control: collapsing both MMB dummies onto the same spec dummy `v1` is refused. -/
theorem ctrl_unify_dummy_injective :
    checkExpr 1 dummyVs [.term 0, .dummy 0, .dummy 0] (.app 0 [.var 1, .var 2]) [] = some [1, 2] ∧
    checkExpr 1 dummyVs [.term 0, .dummy 0, .dummy 0] (.app 0 [.var 1, .var 1]) [] = none := by
  decide

/-- Positive saved-term control: `UTermSave` followed by `URef` matches identical subterms;
negative control: mismatched `URef` subterm is refused. -/
theorem ctrl_unify_term_save_ref :
    checkExpr 1 dummyVs [.term 1, .termSave 0, .ref 0, .ref 1]
      (.app 1 [.app 0 [.var 0], .app 0 [.var 0]]) [] = some [] ∧
    checkExpr 1 dummyVs [.term 1, .termSave 0, .ref 0, .ref 1]
      (.app 1 [.app 0 [.var 0], .var 0]) [] = none := by
  decide

-- 5. Closed whole-file positive & negative controls through `specMachineVerify?`

private def exBytes : List UInt8 :=
  [0x70, 0x72, 0x6F, 0x76, 0x61, 0x62, 0x6C, 0x65, 0x20, 0x73, 0x6F, 0x72, 0x74, 0x20, 0x77, 0x3B, 0x0A]

private def exClaim : TheoremDecl := ⟨[], [], .term 0⟩

private def exSpecStmts : List SpecStmt :=
  [ .sort "wff" [.provable]
  , .term "p" ⟨[], 0, ∅⟩
  , .defDecl "d_abs" ⟨[], 0, ∅⟩ none
  , .defDecl "d_eq" ⟨[], 0, ∅⟩ (some ([], .app 0 []))
  , .notationDecl
  , .axiomDecl "ax0" exClaim
  , .theoremDecl "th0" exClaim
  , .notationDecl ]

private def exProofDecls : List ProofDeclaration :=
  [ ⟨.sort 0 { provable := true }, false⟩
  , ⟨.term 0 ⟨[], 0, ∅⟩, false⟩
  , ⟨.definition 1 ⟨[], 0, ∅⟩ ⟨[], .term 0⟩, false⟩
  , ⟨.definition 2 ⟨[], 0, ∅⟩ ⟨[], .term 0⟩, false⟩
  , ⟨.definition 99 ⟨[], 0, ∅⟩ ⟨[], .term 0⟩, true⟩
  , ⟨.axiomDecl 0 exClaim, false⟩
  , ⟨.theoremDecl 100 exClaim [] (.theoremApp 0 [] []), true⟩
  , ⟨.theoremDecl 1 exClaim [] (.theoremApp 100 [] []), false⟩ ]

/-- Positive whole-file control: accepted end-to-end by `specMachineVerify?`, invoking
`specMachineVerify_refines_verify` with ZERO hand-built `WellFormed` or `Runs` premises. -/
theorem ctrl_whole_file_positive :
    ∃ theory,
      specMachineVerify? exBytes exSpecStmts exProofDecls = some theory ∧
      Theory.WellFormed theory := by
  have h : (specMachineVerify? exBytes exSpecStmts exProofDecls).isSome = true := by decide +kernel
  cases hv : specMachineVerify? exBytes exSpecStmts exProofDecls with
  | none => simp [hv] at h
  | some theory =>
      have ⟨_, _, _, _, _, _, hwf, _⟩ := specMachineVerify_refines_verify exBytes exSpecStmts exProofDecls theory hv
      exact ⟨theory, rfl, hwf⟩

/-- Negative whole-file controls:
1. NUL byte in spec stream refused;
2. `import` / `input` directive refused;
3. Out-of-order sort modifiers (`provable pure`) refused;
4. Extra local axiom refused;
5. Axiom replacing a declared theorem refused;
6. Missing trailing theorem refused. -/
theorem ctrl_whole_file_negatives :
    (specMachineVerify? (0x00 :: exBytes) exSpecStmts exProofDecls).isNone = true ∧
    (specMachineVerify? exBytes (.importDirective :: exSpecStmts) exProofDecls).isNone = true ∧
    (specMachineVerify? exBytes (.inputDirective :: exSpecStmts) exProofDecls).isNone = true ∧
    (specMachineVerify? exBytes
      (.sort "wff" [.provable, .pure] :: exSpecStmts.tail) exProofDecls).isNone = true ∧
    (specMachineVerify? exBytes exSpecStmts
      (exProofDecls ++ [⟨.axiomDecl 50 exClaim, true⟩])).isNone = true ∧
    (specMachineVerify? exBytes exSpecStmts
      (exProofDecls.dropLast ++ [⟨.axiomDecl 1 exClaim, false⟩])).isNone = true ∧
    (specMachineVerify? exBytes exSpecStmts exProofDecls.dropLast).isNone = true := by
  decide +kernel

end Controls

end Mettapedia.Languages.MM0.RuleModuleSpecSoundness
