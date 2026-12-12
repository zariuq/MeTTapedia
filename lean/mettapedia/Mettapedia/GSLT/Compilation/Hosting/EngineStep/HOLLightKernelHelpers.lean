module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.Logic.TierZero.Adequacy.HOLEnc
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Soundness

/-!
# Total Encoding Translation and Binder Lemmas for `HOLLightKernel.tcalc`

Provides the total, unconditionally injective translation from `TCalcSpec.Term` (in the encoding of
`Mettapedia/metta/gslt/module/HOLLightKernel.tcalc`) to
`Mettapedia.Logic.TierZero.LogicalFramework.Tm` (in the encoding of `HOLPres.holRules`), bridging
all five encoding differences:

1. **Names**: `(g s)` and `(q s)` (and any fallback term) map via the total injective tag function
   `encTag : TCalcSpec.Term → String`, which is the identity on ordinary global strings `(g "s")`
   not starting with `'\x00'` (in particular `"bool"`, `"fun"`, `"="`).
2. **Type applications**: binary `(tyapp op (cons a₁ (cons … nil)))` maps to variadic
   `(hol:tyapp op a₁ …)` via `toLFTy` / `toLFTySpine`.
3. **Lambda abstractions**: `(abs A (lam b))` maps to `LogicalFramework`'s `(bind A b)` via
   `toLFTm`.
4. **Spines vs sets**: `cons`/`nil` spine lists map to `LogicalFramework` `(set m₁ …)` via
   `toLFSet`, and substitution spines map to `LogicalFramework` `(p₁ … pₖ)`.
5. **Type pairs**: `(pair a tau)` maps to `((hol:tyvar a) tau)` via `toLFTypePair`, matching
   `HOLPres.typePairRule`; term pairs `(pair v u)` map to `(v u)` via `toLFInstPair`.

Also establishes the pure `TCalcSpec.HigherOrder` and `LogicalFramework` binder commutation laws
needed to verify every Part 5 helper rule (capture-avoiding `is-subst`, `is-abstract`,
`is-ty-subst`, `is-ty-subst-tm`, `sch-subst`, `mk-sch`, `inst-scheme`, `nfv`, `absent-from`,
`closed`, and finite set operations) without axioms or `sorry`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelHelpers

open TCalcSpec.HigherOrder
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.HOL

/-- Alias for `TCalcSpec.Term` to avoid clashing with `SignatureIndexedABT.Term`. -/
abbrev TTerm := TCalcSpec.Term

/-! ## Prefix-free injective tag encoding `encTag : TTerm → String` -/

def lp (s : List Char) : List Char :=
  List.replicate s.length '1' ++ '0' :: s

private theorem replicate_zero_inj : ∀ {n m : Nat} {t₁ t₂ : List Char},
    List.replicate n '1' ++ '0' :: t₁ = List.replicate m '1' ++ '0' :: t₂ →
    n = m ∧ t₁ = t₂
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h => by simp [List.replicate] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate] at h
  | n + 1, m + 1, _, _, h => by
      simp only [List.replicate, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hnm, ht⟩ := replicate_zero_inj h
      exact ⟨congrArg Nat.succ hnm, ht⟩

private theorem lp_inj {s₁ s₂ r₁ r₂ : List Char}
    (h : lp s₁ ++ r₁ = lp s₂ ++ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  simp only [lp, List.append_assoc, List.cons_append] at h
  obtain ⟨hlen, hrest⟩ := replicate_zero_inj h
  exact List.append_inj hrest hlen

def natChars (n : Nat) : List Char :=
  List.replicate n 'a'

private theorem natChars_inj {n m : Nat} (h : natChars n = natChars m) : n = m := by
  have := congrArg List.length h
  simpa [natChars] using this

def intChars : Int → List Char
  | .ofNat n => '+' :: natChars n
  | .negSucc n => '-' :: natChars n

private theorem intChars_inj {a b : Int} (h : intChars a = intChars b) : a = b := by
  cases a <;> cases b <;> simp [intChars] at h
  · exact congrArg Int.ofNat (natChars_inj h)
  · exact congrArg Int.negSucc (natChars_inj h)

mutual
def termChars : TTerm → List Char
  | .app f args => 'A' :: (lp f.toList ++ termListChars args)
  | .code n => 'C' :: intChars n
  | .str s => 'S' :: s.toList
  | .name k => 'N' :: natChars k
  | .var k => 'V' :: natChars k
  | .loc k => 'L' :: natChars k
  | .fresh k => 'F' :: natChars k
  | .bvar k => 'B' :: natChars k
  | .lam b => 'M' :: termChars b

def termListChars : List TTerm → List Char
  | [] => ['E']
  | t :: ts => 'K' :: (lp (termChars t) ++ termListChars ts)
end

private theorem string_toList_inj {s₁ s₂ : String} (h : s₁.toList = s₂.toList) : s₁ = s₂ := by
  have h1 := congrArg String.ofList h
  simpa using h1

mutual
theorem termChars_inj : ∀ {a b : TTerm}, termChars a = termChars b → a = b
  | .app f₁ as₁, .app f₂ as₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      obtain ⟨hf, has⟩ := lp_inj h
      exact congrArg₂ TCalcSpec.Term.app (string_toList_inj hf) (termListChars_inj has)
  | .code n₁, .code n₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.code (intChars_inj h)
  | .str s₁, .str s₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.str (string_toList_inj h)
  | .name k₁, .name k₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.name (natChars_inj h)
  | .var k₁, .var k₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.var (natChars_inj h)
  | .loc k₁, .loc k₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.loc (natChars_inj h)
  | .fresh k₁, .fresh k₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.fresh (natChars_inj h)
  | .bvar k₁, .bvar k₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.bvar (natChars_inj h)
  | .lam b₁, .lam b₂, h => by
      simp only [termChars, List.cons.injEq, true_and] at h
      exact congrArg TCalcSpec.Term.lam (termChars_inj h)
  | .app _ _, .code _, h | .app _ _, .str _, h | .app _ _, .name _, h | .app _ _, .var _, h
  | .app _ _, .loc _, h | .app _ _, .fresh _, h | .app _ _, .bvar _, h | .app _ _, .lam _, h
  | .code _, .app _ _, h | .code _, .str _, h | .code _, .name _, h | .code _, .var _, h
  | .code _, .loc _, h | .code _, .fresh _, h | .code _, .bvar _, h | .code _, .lam _, h
  | .str _, .app _ _, h | .str _, .code _, h | .str _, .name _, h | .str _, .var _, h
  | .str _, .loc _, h | .str _, .fresh _, h | .str _, .bvar _, h | .str _, .lam _, h
  | .name _, .app _ _, h | .name _, .code _, h | .name _, .str _, h | .name _, .var _, h
  | .name _, .loc _, h | .name _, .fresh _, h | .name _, .bvar _, h | .name _, .lam _, h
  | .var _, .app _ _, h | .var _, .code _, h | .var _, .str _, h | .var _, .name _, h
  | .var _, .loc _, h | .var _, .fresh _, h | .var _, .bvar _, h | .var _, .lam _, h
  | .loc _, .app _ _, h | .loc _, .code _, h | .loc _, .str _, h | .loc _, .name _, h
  | .loc _, .var _, h | .loc _, .fresh _, h | .loc _, .bvar _, h | .loc _, .lam _, h
  | .fresh _, .app _ _, h | .fresh _, .code _, h | .fresh _, .str _, h | .fresh _, .name _, h
  | .fresh _, .var _, h | .fresh _, .loc _, h | .fresh _, .bvar _, h | .fresh _, .lam _, h
  | .bvar _, .app _ _, h | .bvar _, .code _, h | .bvar _, .str _, h | .bvar _, .name _, h
  | .bvar _, .var _, h | .bvar _, .loc _, h | .bvar _, .fresh _, h | .bvar _, .lam _, h
  | .lam _, .app _ _, h | .lam _, .code _, h | .lam _, .str _, h | .lam _, .name _, h
  | .lam _, .var _, h | .lam _, .loc _, h | .lam _, .fresh _, h | .lam _, .bvar _, h => by
      simp [termChars] at h

private theorem termListChars_inj : ∀ {as bs : List TTerm},
    termListChars as = termListChars bs → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [termListChars] at h
  | _ :: _, [], h => by simp [termListChars] at h
  | a :: as, b :: bs, h => by
      simp only [termListChars, List.cons.injEq, true_and] at h
      obtain ⟨ht, hts⟩ := lp_inj h
      exact congrArg₂ List.cons (termChars_inj ht) (termListChars_inj hts)
end

/-- Total, injective encoding of `TCalcSpec.Term` names (including `(g s)`, `(q s)`, and fallback
    non-string terms) into `String`. Ordinary global strings `(g s)` without a leading NUL byte
    map to `s` verbatim. -/
def encTag : TTerm → String
  | .app "g" [.str s] =>
      match s.toList with
      | '\x00' :: cs => String.ofList ('\x00' :: 'g' :: '\x00' :: cs)
      | _ => s
  | t => String.ofList ('\x00' :: 't' :: termChars t)

private inductive EncTagView (t : TTerm) (out : List Char) : Prop where
  | plain (s : String) (ht : t = .app "g" [.str s]) (ho : out = s.toList)
      (h : s.toList.head? ≠ some '\x00')
  | escaped (s : String) (cs : List Char) (ht : t = .app "g" [.str s])
      (ho : out = '\x00' :: 'g' :: '\x00' :: cs) (h : s.toList = '\x00' :: cs)
  | other (ho : out = '\x00' :: 't' :: termChars t)

private theorem encTag_view (t : TTerm) : EncTagView t (encTag t).toList := by
  cases t with
  | app f args =>
      by_cases hf : f = "g"
      · subst hf
        cases args with
        | cons a rest =>
            cases a with
            | str s =>
                cases rest with
                | nil =>
                    cases hs : s.toList with
                    | nil =>
                        exact .plain s rfl (by simp [encTag, hs]) (by simp [hs])
                    | cons c cs =>
                        by_cases hc : c = '\x00'
                        · subst hc
                          exact .escaped s cs rfl (by simp [encTag, hs]) hs
                        · exact .plain s rfl (by simp [encTag, hs, hc]) (by simp [hs, hc])
                | cons _ _ => exact .other (by simp [encTag])
            | _ => exact .other (by simp [encTag])
        | nil => exact .other (by simp [encTag])
      · exact .other (by simp [encTag, hf])
  | _ => exact .other (by simp [encTag])

/-- **`encTag` is unconditionally injective on all `TCalcSpec.Term`.** -/
theorem encTag_inj {a b : TTerm} (h : encTag a = encTag b) : a = b := by
  have hc : (encTag a).toList = (encTag b).toList := congrArg String.toList h
  have va := encTag_view a
  have vb := encTag_view b
  cases va with
  | plain s₁ ha hoa h₁ =>
      cases vb with
      | plain s₂ hb hob _ =>
          rw [ha, hb]
          exact congrArg (fun x => TCalcSpec.Term.app "g" [TCalcSpec.Term.str x])
            (string_toList_inj (hoa.symm.trans (hc.trans hob)))
      | escaped _ _ _ hob _ =>
          have he := hoa.symm.trans (hc.trans hob)
          rw [he] at h₁; exact absurd rfl h₁
      | other hob =>
          have he := hoa.symm.trans (hc.trans hob)
          rw [he] at h₁; exact absurd rfl h₁
  | escaped s₁ cs₁ ha hoa h₁ =>
      cases vb with
      | plain _ _ hob h₂ =>
          have he := hob.symm.trans (hc.symm.trans hoa)
          rw [he] at h₂; exact absurd rfl h₂
      | escaped s₂ cs₂ hb hob h₂ =>
          have he := hoa.symm.trans (hc.trans hob)
          simp only [List.cons.injEq, true_and] at he
          rw [ha, hb]
          exact congrArg (fun x => TCalcSpec.Term.app "g" [TCalcSpec.Term.str x])
            (string_toList_inj (by rw [h₁, h₂, he]))
      | other hob =>
          have he := hoa.symm.trans (hc.trans hob); simp at he
  | other hoa =>
      cases vb with
      | plain _ _ hob h₂ =>
          have he := hob.symm.trans (hc.symm.trans hoa)
          rw [he] at h₂; exact absurd rfl h₂
      | escaped _ _ _ hob _ =>
          have he := hoa.symm.trans (hc.trans hob); simp at he
      | other hob =>
          have he := hoa.symm.trans (hc.trans hob)
          simp only [List.cons.injEq, true_and] at he
          exact termChars_inj he

@[simp] theorem encTag_bool : encTag (.app "g" [.str "bool"]) = "bool" := rfl
@[simp] theorem encTag_fun : encTag (.app "g" [.str "fun"]) = "fun" := rfl
@[simp] theorem encTag_eq : encTag (.app "g" [.str "="]) = "=" := rfl

theorem encTag_plain {s : String} (h : s.toList.head? ≠ some '\x00') :
    encTag (.app "g" [.str s]) = s := by
  simp only [encTag]
  cases hs : s.toList with
  | nil => rfl
  | cons c cs =>
      have hc : c ≠ '\x00' := by intro he; rw [hs, he] at h; exact h rfl
      simp [hc]

/-! ## Spine lists and unary naturals -/

/-- Decode a `cons`/`nil` spine into a Lean `List TTerm`. -/
def spineList? : TTerm → Option (List TTerm)
  | .app "nil" [] => some []
  | .app "cons" [x, r] => (spineList? r).map (x :: ·)
  | _ => none

/-- Build a `cons`/`nil` spine from a Lean `List TTerm`. -/
def spineOf : List TTerm → TTerm
  | [] => .app "nil" []
  | x :: xs => .app "cons" [x, spineOf xs]

@[simp] theorem spineList?_nil : spineList? (.app "nil" []) = some [] := rfl

@[simp] theorem spineList?_cons (x r : TTerm) :
    spineList? (.app "cons" [x, r]) = (spineList? r).map (x :: ·) := rfl

theorem spineList?_spineOf : ∀ xs : List TTerm, spineList? (spineOf xs) = some xs
  | [] => rfl
  | x :: xs => by simp [spineOf, spineList?_spineOf xs]

theorem spineOf_of_spineList? : ∀ {t : TTerm} {xs : List TTerm},
    spineList? t = some xs → t = spineOf xs
  | .app f args, xs, h => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; simp at h; subst h; rfl
          · simp [spineList?, hf] at h
      | cons x rest =>
          cases rest with
          | nil => simp [spineList?] at h
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [spineList?, Option.map_eq_some_iff] at h
                    obtain ⟨ys, hys, rfl⟩ := h
                    rw [spineOf_of_spineList? hys]; rfl
                  · simp [spineList?, hf] at h
              | cons _ _ => simp [spineList?] at h
  | .code _, _, h | .str _, _, h | .name _, _, h | .var _, _, h
  | .loc _, _, h | .fresh _, _, h | .bvar _, _, h | .lam _, _, h => by
      simp [spineList?] at h

theorem spineList?_inj {a b : TTerm} {xs : List TTerm}
    (ha : spineList? a = some xs) (hb : spineList? b = some xs) : a = b :=
  (spineOf_of_spineList? ha).trans (spineOf_of_spineList? hb).symm

/-- `spineList?` agrees with `TCalcSpec.Sets.members (.spine "cons" "nil")`. -/
theorem spineList?_eq_members : ∀ t : TTerm,
    TCalcSpec.Sets.members (.spine "cons" "nil") t = spineList? t
  | .app f args => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; rfl
          · simp [TCalcSpec.Sets.members, TCalcSpec.Sets.spineMembers, spineList?, hf]
      | cons x rest =>
          cases rest with
          | nil => simp [TCalcSpec.Sets.members, TCalcSpec.Sets.spineMembers, spineList?]
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    have ih := spineList?_eq_members r
                    simp only [TCalcSpec.Sets.members] at ih
                    simp [TCalcSpec.Sets.members, TCalcSpec.Sets.spineMembers, ih]
                  · simp [TCalcSpec.Sets.members, TCalcSpec.Sets.spineMembers, spineList?, hf]
              | cons _ _ =>
                  simp [TCalcSpec.Sets.members, TCalcSpec.Sets.spineMembers, spineList?]
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ | .bvar _ | .lam _ => rfl

/-- Decode a unary natural number (`z` / `s k`). -/
def unaryNat? : TTerm → Option Nat
  | .app "z" [] => some 0
  | .app "s" [k] => (unaryNat? k).map (· + 1)
  | _ => none

/-! ## Total, injective term translation to `LogicalFramework.Tm` -/

mutual
/-- Total translation of a HOL type term into `LogicalFramework.Tm`.
    Handles `(tyvar n)`, `(tyapp op spine)`, opened generative binder `(fv (lv (name k)))`,
    de Bruijn `.bvar i`, and maps any unrecognized term injectively under sentinel `hl:raw-ty`. -/
def toLFTy : TTerm → Tm
  | .app "tyvar" [n] => tyvarT (encTag n)
  | .app "tyapp" [op, args] =>
      match toLFTySpine args with
      | some ks => tyappT (encTag op) ks
      | none => ex [sym "hl:raw-ty", str (encTag (.app "tyapp" [op, args]))]
  | .app "fv" [.app "lv" [.name k]] => fvar k
  | .bvar i => .idx i
  | t => ex [sym "hl:raw-ty", str (encTag t)]

/-- Translate a `cons`/`nil` spine of type terms into a `List Tm`. -/
def toLFTySpine : TTerm → Option (List Tm)
  | .app "nil" [] => some []
  | .app "cons" [a, r] => (toLFTySpine r).map (toLFTy a :: ·)
  | _ => none
end

theorem toLFTySpine_eq_map : ∀ t : TTerm,
    toLFTySpine t = (spineList? t).map (List.map toLFTy)
  | .app f args => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; rfl
          · simp [toLFTySpine, spineList?, hf]
      | cons a rest =>
          cases rest with
          | nil => simp [toLFTySpine, spineList?]
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [toLFTySpine, spineList?, toLFTySpine_eq_map r]
                    cases spineList? r <;> rfl
                  · simp [toLFTySpine, spineList?, hf]
              | cons _ _ => simp [toLFTySpine, spineList?]
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ | .bvar _ | .lam _ => rfl

@[simp] theorem toLFTy_tyvar (n : TTerm) : toLFTy (.app "tyvar" [n]) = tyvarT (encTag n) := rfl
@[simp] theorem toLFTy_bool :
    toLFTy (.app "tyapp" [.app "g" [.str "bool"], .app "nil" []]) = boolT := rfl
@[simp] theorem toLFTy_fun (a b : TTerm) :
    toLFTy (.app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [b, .app "nil" []]]]) =
      funT (toLFTy a) (toLFTy b) := rfl
@[simp] theorem toLFTy_freshAtom (k : Nat) : toLFTy (freshAtom k) = fvar k := rfl
@[simp] theorem toLFTy_bvar (i : Nat) : toLFTy (.bvar i) = .idx i := rfl

theorem toLFTy_tyapp_of_spine {op args : TTerm} {as : List TTerm}
    (h : spineList? args = some as) :
    toLFTy (.app "tyapp" [op, args]) = tyappT (encTag op) (as.map toLFTy) := by
  simp [toLFTy, toLFTySpine_eq_map, h]

/-- Total translation of a HOL term into `LogicalFramework.Tm`.
    Handles `(var n ty)`, `(const c ty)`, `(comb f x)`, `(abs ty (lam b))`,
    opened generative binder `(fv (lv (name k)))`, de Bruijn `.bvar i`, and maps any unrecognized
    term injectively under sentinel `hl:raw-tm`. -/
def toLFTm : TTerm → Tm
  | .app "var" [n, ty] => varT (encTag n) (toLFTy ty)
  | .app "const" [c, ty] => constT (encTag c) (toLFTy ty)
  | .app "comb" [f, x] => combT (toLFTm f) (toLFTm x)
  | .app "abs" [ty, .lam b] => bnd (toLFTy ty) (toLFTm b)
  | .app "fv" [.app "lv" [.name k]] => fvar k
  | .bvar i => .idx i
  | t => ex [sym "hl:raw-tm", str (encTag t)]

@[simp] theorem toLFTm_var (n ty : TTerm) :
    toLFTm (.app "var" [n, ty]) = varT (encTag n) (toLFTy ty) := rfl
@[simp] theorem toLFTm_const (c ty : TTerm) :
    toLFTm (.app "const" [c, ty]) = constT (encTag c) (toLFTy ty) := rfl
@[simp] theorem toLFTm_comb (f x : TTerm) :
    toLFTm (.app "comb" [f, x]) = combT (toLFTm f) (toLFTm x) := rfl
@[simp] theorem toLFTm_abs (ty b : TTerm) :
    toLFTm (.app "abs" [ty, .lam b]) = bnd (toLFTy ty) (toLFTm b) := rfl
@[simp] theorem toLFTm_freshAtom (k : Nat) : toLFTm (freshAtom k) = fvar k := rfl
@[simp] theorem toLFTm_bvar (i : Nat) : toLFTm (.bvar i) = .idx i := rfl

theorem toLFTm_eq_form (a s t : TTerm) :
    toLFTm (.app "comb" [.app "comb" [.app "const" [.app "g" [.str "="],
      .app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [
        .app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [
          .app "tyapp" [.app "g" [.str "bool"], .app "nil" []], .app "nil" []]]], .app "nil" []]]]],
      s], t]) = eqT (toLFTy a) (toLFTm s) (toLFTm t) := rfl

/-- Total translation of a polymorphic type scheme into `LogicalFramework.Tm` (reusing
    `LogicalFramework.Tm` binders for `sch-subst`, `mk-sch`, and `inst-scheme`). -/
def toLFSch : TTerm → Tm
  | .app "sch-body" [ty] => ex [sym "hl:sch-body", toLFTy ty]
  | .app "sch-lam" [.lam b] => bnd (sym "hl:sch") (toLFSch b)
  | t => ex [sym "hl:raw-sch", str (encTag t)]

/-- Total translation of a hypothesis spine `cons`/`nil` into `(set m₁ …)`. -/
def toLFSet (g : TTerm) : Tm :=
  match spineList? g with
  | some gs => setT (gs.map toLFTm)
  | none => ex [sym "hl:raw-set", str (encTag g)]

/-- Total translation of a term instantiation pair `(pair v u)` into `(v u)`. -/
def toLFInstPair : TTerm → Tm
  | .app "pair" [v, u] => ex [toLFTm v, toLFTm u]
  | t => ex [sym "hl:raw-ip", str (encTag t)]

/-- Total translation of a type instantiation pair `(pair a tau)` into `((hol:tyvar a) tau)`. -/
def toLFTypePair : TTerm → Tm
  | .app "pair" [a, tau] => ex [tyvarT (encTag a), toLFTy tau]
  | t => ex [sym "hl:raw-tp", str (encTag t)]

/-- Total translation of a term substitution spine into `((v₁ u₁) … (vₖ uₖ))`. -/
def toLFTermSubst (s : TTerm) : Tm :=
  match spineList? s with
  | some ps => ex (ps.map toLFInstPair)
  | none => ex [sym "hl:raw-ts", str (encTag s)]

/-- Total translation of a type substitution spine into
    `(((hol:tyvar a₁) tau₁) … ((hol:tyvar aₖ) tauₖ))`. -/
def toLFTypeSubst (s : TTerm) : Tm :=
  match spineList? s with
  | some ps => ex (ps.map toLFTypePair)
  | none => ex [sym "hl:raw-tys", str (encTag s)]

/-- Single total translation of the five `HOLLightKernel.tcalc` core judgments to `HOLPres`'s
    judgment encoding (`hol.ty`, `hol.tm`, `hol.thm`, `hol.inst-pair`, `hol.type-pair`). -/
def toLFCore : TTerm → Tm
  | .app "ty" [t] => jd "hol.ty" [toLFTy t]
  | .app "tm" [m, t] => jd "hol.tm" [toLFTm m, toLFTy t]
  | .app "thm" [g, p] => jd "hol.thm" [toLFSet g, toLFTm p]
  | .app "inst-pair" [e] => jd "hol.inst-pair" [toLFInstPair e]
  | .app "type-pair" [e] => jd "hol.type-pair" [toLFTypePair e]
  | t => ex [sym "hl:aux", str (encTag t)]

/-! ### Unconditional injectivity of `toLFTy`, `toLFTm`, and `toLFSch` -/

private theorem ex_inj {xs ys : List Tm} (h : ex xs = ex ys) : xs = ys := by
  simp only [ex, Term.node.injEq, true_and] at h
  exact flds_inj h

private theorem str_inj {a b : String} (h : str a = str b) : a = b := by
  simp only [str, Term.node.injEq, Head.str.injEq, and_true] at h
  exact h

private theorem fvar_inj {a b : Nat} (h : fvar a = fvar b) : a = b := by
  simp only [fvar, Term.node.injEq, Head.fv.injEq, and_true] at h
  exact h

private inductive TyView (t : TTerm) (w : Tm) : Prop where
  | tyvar (n : TTerm) (ht : t = .app "tyvar" [n]) (hw : w = tyvarT (encTag n))
  | tyapp (op args : TTerm) (ks : List Tm) (ht : t = .app "tyapp" [op, args])
      (h : toLFTySpine args = some ks) (hw : w = tyappT (encTag op) ks)
  | fv (k : Nat) (ht : t = .app "fv" [.app "lv" [.name k]]) (hw : w = fvar k)
  | bvar (i : Nat) (ht : t = .bvar i) (hw : w = .idx i)
  | raw (hw : w = ex [sym "hl:raw-ty", str (encTag t)])

private theorem toLFTy_view (t : TTerm) : TyView t (toLFTy t) := by
  unfold toLFTy
  split
  · exact .tyvar _ rfl rfl
  · rename_i op args
    cases h : toLFTySpine args with
    | some ks => exact .tyapp op args ks rfl h (by simp)
    | none => exact .raw (by simp)
  · exact .fv _ rfl rfl
  · exact .bvar _ rfl rfl
  · exact .raw rfl

private theorem toLFTy_inj_aux : ∀ (n : Nat) {a b : TTerm},
    termDepth a ≤ n → toLFTy a = toLFTy b → a = b
  | 0, a, _, hlen, _ => by cases a <;> simp [termDepth] at hlen
  | n + 1, a, b, hlen, h => by
      have va := toLFTy_view a
      have vb := toLFTy_view b
      cases va with
      | tyvar n₁ ha hwa =>
          cases vb with
          | tyvar n₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [tyvarT, ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
                Head.str.injEq, true_and, and_true] at he
              rw [ha, hb, encTag_inj he]
          | tyapp _ _ _ _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, tyappT, ex, flds, sym] at he
          | fv _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, fvar, ex, flds, sym] at he
          | bvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, ex] at he
          | raw hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, ex, flds, sym] at he
      | tyapp op₁ args₁ ks₁ ha h₁ hwa =>
          cases vb with
          | tyapp op₂ args₂ ks₂ hb h₂ hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              have hl := ex_inj he
              simp only [List.cons.injEq, true_and] at hl
              have hop : op₁ = op₂ := encTag_inj (str_inj hl.1)
              rw [ha] at hlen
              have hda : termDepth args₁ ≤ n := by
                simp [termDepth, termDepthList] at hlen; omega
              rw [toLFTySpine_eq_map, Option.map_eq_some_iff] at h₁ h₂
              obtain ⟨l₁, hl₁, hlm₁⟩ := h₁
              obtain ⟨l₂, hl₂, hlm₂⟩ := h₂
              have h1eq := spineOf_of_spineList? hl₁
              have h2eq := spineOf_of_spineList? hl₂
              subst h1eq; subst h2eq
              have hmap : l₁.map toLFTy = l₂.map toLFTy := (hlm₁.trans hl.2).trans hlm₂.symm
              have rec_list : ∀ (u v : List TTerm),
                  termDepth (spineOf u) ≤ n → u.map toLFTy = v.map toLFTy → u = v := by
                intro u
                induction u with
                | nil => intro v _ hv; cases v <;> simp at hv ⊢
                | cons u0 ur ihu =>
                    intro v hdu hv
                    cases v with
                    | nil => simp at hv
                    | cons v0 vr =>
                        simp only [List.map_cons, List.cons.injEq] at hv
                        have hdu0 : termDepth u0 ≤ n := by
                          simp [spineOf, termDepth, termDepthList] at hdu; omega
                        have hdur : termDepth (spineOf ur) ≤ n := by
                          simp [spineOf, termDepth, termDepthList] at hdu; omega
                        exact congrArg₂ List.cons
                          (toLFTy_inj_aux n hdu0 hv.1) (ihu vr hdur hv.2)
              rw [ha, hb, hop, rec_list l₁ l₂ hda hmap]
          | tyvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, tyappT, ex, flds, sym] at he
          | fv _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyappT, fvar, ex, flds, sym] at he
          | bvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyappT, ex] at he
          | raw hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyappT, ex, flds, sym] at he
      | fv k₁ ha hwa =>
          cases vb with
          | fv k₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              rw [ha, hb, fvar_inj he]
          | tyvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, fvar, ex, flds, sym] at he
          | tyapp _ _ _ _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyappT, fvar, ex, flds, sym] at he
          | bvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [fvar] at he
          | raw hwb => have he := hwa.symm.trans (h.trans hwb); simp [fvar, ex, flds, sym] at he
      | bvar i₁ ha hwa =>
          cases vb with
          | bvar i₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [Term.idx.injEq] at he; rw [ha, hb, he]
          | tyvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, ex] at he
          | tyapp _ _ _ _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyappT, ex] at he
          | fv _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [fvar] at he
          | raw hwb => have he := hwa.symm.trans (h.trans hwb); simp [ex] at he
      | raw hwa =>
          cases vb with
          | raw hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
                Head.str.injEq, true_and, and_true] at he
              exact encTag_inj he
          | tyvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyvarT, ex, flds, sym] at he
          | tyapp _ _ _ _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [tyappT, ex, flds, sym] at he
          | fv _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [fvar, ex, flds, sym] at he
          | bvar _ _ hwb => have he := hwa.symm.trans (h.trans hwb); simp [ex] at he

/-- **`toLFTy` is unconditionally injective on all `TCalcSpec.Term`.** -/
theorem toLFTy_inj {a b : TTerm} (h : toLFTy a = toLFTy b) : a = b :=
  toLFTy_inj_aux (termDepth a) (Nat.le_refl _) h

private inductive TmView (t : TTerm) (w : Tm) : Prop where
  | var (n ty : TTerm) (ht : t = .app "var" [n, ty]) (hw : w = varT (encTag n) (toLFTy ty))
  | const (c ty : TTerm) (ht : t = .app "const" [c, ty]) (hw : w = constT (encTag c) (toLFTy ty))
  | comb (f x : TTerm) (ht : t = .app "comb" [f, x]) (hw : w = combT (toLFTm f) (toLFTm x))
  | abs (ty b : TTerm) (ht : t = .app "abs" [ty, .lam b]) (hw : w = bnd (toLFTy ty) (toLFTm b))
  | fv (k : Nat) (ht : t = .app "fv" [.app "lv" [.name k]]) (hw : w = fvar k)
  | bvar (i : Nat) (ht : t = .bvar i) (hw : w = .idx i)
  | raw (hw : w = ex [sym "hl:raw-tm", str (encTag t)])

private theorem toLFTm_view (t : TTerm) : TmView t (toLFTm t) := by
  unfold toLFTm
  split
  · exact .var _ _ rfl rfl
  · exact .const _ _ rfl rfl
  · exact .comb _ _ rfl rfl
  · exact .abs _ _ rfl rfl
  · exact .fv _ rfl rfl
  · exact .bvar _ rfl rfl
  · exact .raw rfl

private theorem toLFTm_inj_aux : ∀ (n : Nat) {a b : TTerm},
    termDepth a ≤ n → toLFTm a = toLFTm b → a = b
  | 0, a, _, hlen, _ => by cases a <;> simp [termDepth] at hlen
  | n + 1, a, b, hlen, h => by
      have va := toLFTm_view a
      have vb := toLFTm_view b
      cases va with
      | var n₁ t₁ ha hwa =>
          cases vb with
          | var n₂ t₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [varT, ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
                Head.str.injEq, true_and, and_true] at he
              rw [ha, hb, encTag_inj he.1, toLFTy_inj he.2]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [varT, constT, combT, bnd, fvar, ex, flds, sym] at he
      | const c₁ t₁ ha hwa =>
          cases vb with
          | const c₂ t₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [constT, ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
                Head.str.injEq, true_and, and_true] at he
              rw [ha, hb, encTag_inj he.1, toLFTy_inj he.2]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [varT, constT, combT, bnd, fvar, ex, flds, sym] at he
      | comb f₁ x₁ ha hwa =>
          cases vb with
          | comb f₂ x₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [combT, ex, flds, sym, Term.node.injEq, Fields.cons.injEq,
                true_and, and_true] at he
              rw [ha] at hlen
              have hdf : termDepth f₁ ≤ n := by simp [termDepth, termDepthList] at hlen; omega
              have hdx : termDepth x₁ ≤ n := by simp [termDepth, termDepthList] at hlen; omega
              rw [ha, hb, toLFTm_inj_aux n hdf he.1, toLFTm_inj_aux n hdx he.2]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [varT, constT, combT, bnd, fvar, ex, flds, sym] at he
      | abs t₁ b₁ ha hwa =>
          cases vb with
          | abs t₂ b₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [bnd, Term.node.injEq, Fields.cons.injEq, true_and, and_true] at he
              rw [ha] at hlen
              have hdb : termDepth b₁ ≤ n := by simp [termDepth, termDepthList] at hlen; omega
              rw [ha, hb, toLFTy_inj he.1, toLFTm_inj_aux n hdb he.2]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [varT, constT, combT, bnd, fvar, ex, flds, sym] at he
      | fv k₁ ha hwa =>
          cases vb with
          | fv k₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb); rw [ha, hb, fvar_inj he]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [varT, constT, combT, bnd, fvar, ex, flds, sym] at he
      | bvar i₁ ha hwa =>
          cases vb with
          | bvar i₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb); simp only [Term.idx.injEq] at he; rw [ha, hb, he]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [varT, constT, combT, bnd, fvar, ex, flds, sym] at he
      | raw hwa =>
          cases vb with
          | raw hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
                Head.str.injEq, true_and, and_true] at he
              exact encTag_inj he
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [varT, constT, combT, bnd, fvar, ex, flds, sym] at he

/-- **`toLFTm` is unconditionally injective on all `TCalcSpec.Term`.** -/
theorem toLFTm_inj {a b : TTerm} (h : toLFTm a = toLFTm b) : a = b :=
  toLFTm_inj_aux (termDepth a) (Nat.le_refl _) h

private inductive SchView (t : TTerm) (w : Tm) : Prop where
  | body (ty : TTerm) (ht : t = .app "sch-body" [ty]) (hw : w = ex [sym "hl:sch-body", toLFTy ty])
  | lam (b : TTerm) (ht : t = .app "sch-lam" [.lam b]) (hw : w = bnd (sym "hl:sch") (toLFSch b))
  | raw (hw : w = ex [sym "hl:raw-sch", str (encTag t)])

private theorem toLFSch_view (t : TTerm) : SchView t (toLFSch t) := by
  unfold toLFSch
  split
  · exact .body _ rfl rfl
  · exact .lam _ rfl rfl
  · exact .raw rfl

private theorem toLFSch_inj_aux : ∀ (n : Nat) {a b : TTerm},
    termDepth a ≤ n → toLFSch a = toLFSch b → a = b
  | 0, a, _, hlen, _ => by cases a <;> simp [termDepth] at hlen
  | n + 1, a, b, hlen, h => by
      have va := toLFSch_view a
      have vb := toLFSch_view b
      cases va with
      | body t₁ ha hwa =>
          cases vb with
          | body t₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [ex, flds, sym, Term.node.injEq, Fields.cons.injEq,
                true_and, and_true] at he
              rw [ha, hb, toLFTy_inj he]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [bnd, ex, flds, sym] at he
      | lam b₁ ha hwa =>
          cases vb with
          | lam b₂ hb hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [bnd, Term.node.injEq, Fields.cons.injEq, true_and, and_true] at he
              rw [ha] at hlen
              have hdb : termDepth b₁ ≤ n := by simp [termDepth, termDepthList] at hlen; omega
              rw [ha, hb, toLFSch_inj_aux n hdb he]
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [bnd, ex, flds, sym] at he
      | raw hwa =>
          cases vb with
          | raw hwb =>
              have he := hwa.symm.trans (h.trans hwb)
              simp only [ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
                Head.str.injEq, true_and, and_true] at he
              exact encTag_inj he
          | _ => rename_i hwb; have he := hwa.symm.trans (h.trans hwb); simp [bnd, ex, flds, sym] at he

/-- **`toLFSch` is unconditionally injective on all `TCalcSpec.Term`.** -/
theorem toLFSch_inj {a b : TTerm} (h : toLFSch a = toLFSch b) : a = b :=
  toLFSch_inj_aux (termDepth a) (Nat.le_refl _) h

/-! ## Grammatical predicates (`isHolTy`, `isOpenHolTy`, `isHolTm`, `isHolSch`) -/

mutual
/-- Closed HOL type syntax (no `fv` or `bvar`; name tags are locally closed). -/
def isHolTy : TTerm → Bool
  | .app f args =>
      match args with
      | [n] => match f with | "tyvar" => locallyClosed 0 n | _ => false
      | [op, a] =>
          match f with
          | "tyapp" => locallyClosed 0 op && isHolTySpine a
          | _ => false
      | _ => false
  | _ => false

def isHolTySpine : TTerm → Bool
  | .app f args =>
      match args with
      | [] => match f with | "nil" => true | _ => false
      | [a, r] => match f with | "cons" => isHolTy a && isHolTySpine r | _ => false
      | _ => false
  | _ => false
end

mutual
/-- Open HOL type syntax (allows `fv (lv (name k))` and `.bvar i` for scheme abstraction). -/
def isOpenHolTy : TTerm → Bool
  | .bvar _ => true
  | .app f args =>
      match args with
      | [n] =>
          match f with
          | "tyvar" => locallyClosed 0 n
          | "fv" => match n with | .app "lv" [.name _] => true | _ => false
          | _ => false
      | [op, a] =>
          match f with
          | "tyapp" => locallyClosed 0 op && isOpenHolTySpine a
          | _ => false
      | _ => false
  | _ => false

def isOpenHolTySpine : TTerm → Bool
  | .app f args =>
      match args with
      | [] => match f with | "nil" => true | _ => false
      | [a, r] => match f with | "cons" => isOpenHolTy a && isOpenHolTySpine r | _ => false
      | _ => false
  | _ => false
end

theorem isHolTy_eq_false_of_ne_tyvar {f : String} {n : TTerm} (h : f ≠ "tyvar") :
    isHolTy (.app f [n]) = false := by
  unfold isHolTy; dsimp only; split
  · exact absurd rfl h
  · rfl

theorem isHolTy_eq_false_of_ne_tyapp {f : String} {op a : TTerm} (h : f ≠ "tyapp") :
    isHolTy (.app f [op, a]) = false := by
  unfold isHolTy; dsimp only; split
  · exact absurd rfl h
  · rfl

theorem isHolTySpine_eq_false_of_ne_nil {f : String} (h : f ≠ "nil") :
    isHolTySpine (.app f []) = false := by
  unfold isHolTySpine; dsimp only; split
  · exact absurd rfl h
  · rfl

theorem isHolTySpine_eq_false_of_ne_cons {f : String} {a r : TTerm} (h : f ≠ "cons") :
    isHolTySpine (.app f [a, r]) = false := by
  unfold isHolTySpine; dsimp only; split
  · exact absurd rfl h
  · rfl

attribute [simp] isHolTy_eq_false_of_ne_tyvar isHolTy_eq_false_of_ne_tyapp
  isHolTySpine_eq_false_of_ne_nil isHolTySpine_eq_false_of_ne_cons

theorem isOpenHolTy_eq_false_of_ne1 {f : String} {n : TTerm}
    (h1 : f ≠ "tyvar") (h2 : f ≠ "fv") : isOpenHolTy (.app f [n]) = false := by
  unfold isOpenHolTy; dsimp only; split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rfl

theorem isOpenHolTy_eq_false_of_ne2 {f : String} {op a : TTerm} (h : f ≠ "tyapp") :
    isOpenHolTy (.app f [op, a]) = false := by
  unfold isOpenHolTy; dsimp only; split
  · exact absurd rfl h
  · rfl

theorem isOpenHolTySpine_eq_false_of_ne_nil {f : String} (h : f ≠ "nil") :
    isOpenHolTySpine (.app f []) = false := by
  unfold isOpenHolTySpine; dsimp only; split
  · exact absurd rfl h
  · rfl

theorem isOpenHolTySpine_eq_false_of_ne_cons {f : String} {a r : TTerm} (h : f ≠ "cons") :
    isOpenHolTySpine (.app f [a, r]) = false := by
  unfold isOpenHolTySpine; dsimp only; split
  · exact absurd rfl h
  · rfl

attribute [simp] isOpenHolTy_eq_false_of_ne1 isOpenHolTy_eq_false_of_ne2
  isOpenHolTySpine_eq_false_of_ne_nil isOpenHolTySpine_eq_false_of_ne_cons

/-- HOL term syntax (possibly with bound indices `.bvar i` and fresh atoms `fv (lv (name k))`;
    note `@apply` is excluded, forcing every higher-order binder metavariable to be `.lam`). -/
def isHolTm : TTerm → Bool
  | .app "var" [n, ty] => locallyClosed 0 n && isHolTy ty
  | .app "const" [c, ty] => locallyClosed 0 c && isHolTy ty
  | .app "comb" [f, x] => isHolTm f && isHolTm x
  | .app "abs" [ty, .lam b] => isHolTy ty && isHolTm b
  | .app "fv" [.app "lv" [.name _]] => true
  | .bvar _ => true
  | _ => false

/-- Polymorphic type scheme syntax (`sch-body T` / `sch-lam (lam s)`). -/
def isHolSch : TTerm → Bool
  | .app "sch-body" [ty] => isOpenHolTy ty
  | .app "sch-lam" [.lam b] => isHolSch b
  | _ => false

mutual
/-- Generative names occurring inside name-tag positions of a HOL type (excluding `fv` leaves). -/
def tyTagNames : TTerm → List Nat
  | .app f args =>
      match args with
      | [n] => match f with | "tyvar" => namesOf n | _ => []
      | [op, a] => match f with | "tyapp" => namesOf op ++ tySpineTagNames a | _ => []
      | _ => []
  | _ => []

def tySpineTagNames : TTerm → List Nat
  | .app f args =>
      match args with
      | [a, r] => match f with | "cons" => tyTagNames a ++ tySpineTagNames r | _ => []
      | _ => []
  | _ => []
end

/-- Generative names occurring inside name-tag positions of a HOL term (excluding `fv` leaves). -/
def tmTagNames : TTerm → List Nat
  | .app "var" [n, ty] => namesOf n ++ tyTagNames ty
  | .app "const" [c, ty] => namesOf c ++ tyTagNames ty
  | .app "comb" [f, x] => tmTagNames f ++ tmTagNames x
  | .app "abs" [ty, .lam b] => tyTagNames ty ++ tmTagNames b
  | _ => []

/-- Generative names occurring inside name-tag positions of a HOL scheme (excluding `fv` leaves). -/
def schTagNames : TTerm → List Nat
  | .app "sch-body" [ty] => tyTagNames ty
  | .app "sch-lam" [.lam b] => schTagNames b
  | _ => []

mutual
theorem tyTagNames_sub_namesOf : ∀ {t : TTerm} {k : Nat}, k ∈ tyTagNames t → k ∈ namesOf t
  | .app f args, k, hk => by
      cases args with
      | nil => simp [tyTagNames] at hk
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "tyvar"
              · subst hf; simpa [tyTagNames, namesOf, namesOfList] using hk
              · unfold tyTagNames at hk; dsimp only at hk; split at hk
                · exact absurd rfl hf
                · cases hk
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [tyTagNames, List.mem_append] at hk
                    simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                    exact hk.imp id tySpineTagNames_sub_namesOf
                  · unfold tyTagNames at hk; dsimp only at hk; split at hk
                    · exact absurd rfl hf
                    · cases hk
              | cons _ _ => simp [tyTagNames] at hk
  | .code _, _, hk | .str _, _, hk | .name _, _, hk | .var _, _, hk
  | .loc _, _, hk | .fresh _, _, hk | .bvar _, _, hk | .lam _, _, hk => by simp [tyTagNames] at hk

theorem tySpineTagNames_sub_namesOf : ∀ {t : TTerm} {k : Nat},
    k ∈ tySpineTagNames t → k ∈ namesOf t
  | .app f args, k, hk => by
      cases args with
      | cons a rest =>
          cases rest with
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [tySpineTagNames, List.mem_append] at hk
                    simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                    exact hk.imp tyTagNames_sub_namesOf tySpineTagNames_sub_namesOf
                  · unfold tySpineTagNames at hk; dsimp only at hk; split at hk
                    · exact absurd rfl hf
                    · cases hk
              | cons _ _ => simp [tySpineTagNames] at hk
          | nil => simp [tySpineTagNames] at hk
      | nil => simp [tySpineTagNames] at hk
  | .code _, _, hk | .str _, _, hk | .name _, _, hk | .var _, _, hk
  | .loc _, _, hk | .fresh _, _, hk | .bvar _, _, hk | .lam _, _, hk => by
      simp [tySpineTagNames] at hk
end

theorem tmTagNames_sub_namesOf : ∀ {t : TTerm} {k : Nat}, k ∈ tmTagNames t → k ∈ namesOf t
  | .app f args, k, hk => by
      cases args with
      | cons a rest =>
          cases rest with
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf1 : f = "var"
                  · subst hf1
                    simp only [tmTagNames, List.mem_append] at hk
                    simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                    exact hk.imp id tyTagNames_sub_namesOf
                  · by_cases hf2 : f = "const"
                    · subst hf2
                      simp only [tmTagNames, List.mem_append] at hk
                      simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                      exact hk.imp id tyTagNames_sub_namesOf
                    · by_cases hf3 : f = "comb"
                      · subst hf3
                        simp only [tmTagNames, List.mem_append] at hk
                        simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                        exact hk.imp tmTagNames_sub_namesOf tmTagNames_sub_namesOf
                      · by_cases hf4 : f = "abs"
                        · subst hf4
                          cases b with
                          | lam body =>
                              simp only [tmTagNames, List.mem_append] at hk
                              simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                              exact hk.imp tyTagNames_sub_namesOf tmTagNames_sub_namesOf
                          | _ => simp [tmTagNames] at hk
                        · simp [tmTagNames, hf1, hf2, hf3, hf4] at hk
              | cons _ _ => simp [tmTagNames] at hk
          | nil => simp [tmTagNames] at hk
      | nil => simp [tmTagNames] at hk
  | .code _, _, hk | .str _, _, hk | .name _, _, hk | .var _, _, hk
  | .loc _, _, hk | .fresh _, _, hk | .bvar _, _, hk | .lam _, _, hk => by simp [tmTagNames] at hk

theorem schTagNames_sub_namesOf : ∀ {t : TTerm} {k : Nat}, k ∈ schTagNames t → k ∈ namesOf t
  | .app f args, k, hk => by
      cases args with
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "sch-body"
              · subst hf1
                simp only [schTagNames] at hk
                simp only [namesOf, namesOfList, List.append_nil]
                exact tyTagNames_sub_namesOf hk
              · by_cases hf2 : f = "sch-lam"
                · subst hf2
                  cases a with
                  | lam b =>
                      simp only [schTagNames] at hk
                      simp only [namesOf, namesOfList, List.append_nil]
                      exact schTagNames_sub_namesOf hk
                  | _ => simp [schTagNames] at hk
                · simp [schTagNames, hf1, hf2] at hk
          | cons _ _ => simp [schTagNames] at hk
      | nil => simp [schTagNames] at hk
  | .code _, _, hk | .str _, _, hk | .name _, _, hk | .var _, _, hk
  | .loc _, _, hk | .fresh _, _, hk | .bvar _, _, hk | .lam _, _, hk => by simp [schTagNames] at hk

@[simp] theorem isHolTm_apply (args : List TTerm) : isHolTm (.app "@apply" args) = false := rfl
@[simp] theorem isHolTy_apply (args : List TTerm) : isHolTy (.app "@apply" args) = false := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
@[simp] theorem isOpenHolTy_apply (args : List TTerm) :
    isOpenHolTy (.app "@apply" args) = false := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
@[simp] theorem isHolSch_apply (args : List TTerm) : isHolSch (.app "@apply" args) = false := rfl

/-- If an applied local slot `hoSW τ 0 (@apply (.loc i) u)` satisfies `isHolTm`, `τ (.vLocal i)`
    must be `some (.lam body)`. -/
theorem isLam_of_isHolTm_apply {τ : HOSolution} {i : Nat} {u : TTerm}
    (h : isHolTm (hoSW τ 0 (.app "@apply" [.loc i, u])) = true) :
    ∃ body, τ (.vLocal i) = some (.lam body) := by
  simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply] at h
  cases hv : τ (.vLocal i) with
  | none => simp [hv] at h
  | some v =>
      cases v with
      | lam b => exact ⟨b, rfl⟩
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          simp [hv, hoPeel] at h

/-- If an applied local slot satisfies `isHolSch`, `τ (.vLocal i)` must be `some (.lam body)`. -/
theorem isLam_of_isHolSch_apply {τ : HOSolution} {i : Nat} {u : TTerm}
    (h : isHolSch (hoSW τ 0 (.app "@apply" [.loc i, u])) = true) :
    ∃ body, τ (.vLocal i) = some (.lam body) := by
  simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply] at h
  cases hv : τ (.vLocal i) with
  | none => simp [hv] at h
  | some v =>
      cases v with
      | lam b => exact ⟨b, rfl⟩
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          simp [hv, hoPeel] at h

/-- If an eta-expanded binder template `hoSW τ 0 (lam (@apply (.loc i) ^0))` has an `isHolTm` body,
    `τ (.vLocal i)` must be `some (.lam body)`. -/
theorem isLam_of_isHolTm_eta {τ : HOSolution} {i : Nat} {b : TTerm}
    (heq : hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0])) = .lam b)
    (hb : isHolTm b = true) :
    ∃ body, τ (.vLocal i) = some (.lam body) ∧ b = body := by
  simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply,
    TCalcSpec.Term.lam.injEq] at heq
  cases hv : τ (.vLocal i) with
  | none => rw [hv] at heq; subst heq; simp at hb
  | some v =>
      cases v with
      | lam body =>
          rw [hv] at heq
          refine ⟨body, rfl, heq.symm.trans ?_⟩
          apply hoSubst_id_pointwise
          intro j; cases j with | zero => rfl | succ m => simp [hoBetaMap]
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          rw [hv] at heq; simp [hoPeel] at heq; subst heq; simp at hb

theorem isLam_of_isHolSch_eta {τ : HOSolution} {i : Nat} {b : TTerm}
    (heq : hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0])) = .lam b)
    (hb : isHolSch b = true) :
    ∃ body, τ (.vLocal i) = some (.lam body) ∧ b = body := by
  simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply,
    TCalcSpec.Term.lam.injEq] at heq
  cases hv : τ (.vLocal i) with
  | none => rw [hv] at heq; subst heq; simp at hb
  | some v =>
      cases v with
      | lam body =>
          rw [hv] at heq
          refine ⟨body, rfl, heq.symm.trans ?_⟩
          apply hoSubst_id_pointwise
          intro j; cases j with | zero => rfl | succ m => simp [hoBetaMap]
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          rw [hv] at heq; simp [hoPeel] at heq; subst heq; simp at hb

mutual
theorem isHolTy_to_open : ∀ {t : TTerm}, isHolTy t = true → isOpenHolTy t = true
  | .app "tyvar" [n], h => h
  | .app "tyapp" [op, args], h => by
      simp only [isHolTy, isOpenHolTy, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, isHolTySpine_to_open h.2⟩
  | .app f args, h => by
      cases args with
      | nil => simp [isHolTy] at h
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "tyvar"
              · subst hf; exact h
              · simp [isHolTy] at h
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isHolTy, isOpenHolTy, Bool.and_eq_true] at h ⊢
                    exact ⟨h.1, isHolTySpine_to_open h.2⟩
                  · simp [isHolTy] at h
              | cons _ _ => simp [isHolTy] at h
  | .code _, h | .str _, h | .name _, h | .var _, h
  | .loc _, h | .fresh _, h | .bvar _, h | .lam _, h => by simp [isHolTy] at h

theorem isHolTySpine_to_open : ∀ {t : TTerm}, isHolTySpine t = true → isOpenHolTySpine t = true
  | .app "nil" [], _ => rfl
  | .app "cons" [a, r], h => by
      simp only [isHolTySpine, isOpenHolTySpine, Bool.and_eq_true] at h ⊢
      exact ⟨isHolTy_to_open h.1, isHolTySpine_to_open h.2⟩
  | .app f args, h => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; rfl
          · simp [isHolTySpine] at h
      | cons a rest =>
          cases rest with
          | nil => simp [isHolTySpine] at h
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isHolTySpine, isOpenHolTySpine, Bool.and_eq_true] at h ⊢
                    exact ⟨isHolTy_to_open h.1, isHolTySpine_to_open h.2⟩
                  · simp [isHolTySpine] at h
              | cons _ _ => simp [isHolTySpine] at h
  | .code _, h | .str _, h | .name _, h | .var _, h
  | .loc _, h | .fresh _, h | .bvar _, h | .lam _, h => by simp [isHolTySpine] at h
end

private theorem flds_supportedAt_all (d : Nat) : ∀ ts : List Tm,
    Term.Fields.supportedAt d (flds ts) = ts.all (Term.supportedAt d)
  | [] => rfl
  | t :: ts => by
      simp [flds, Term.Fields.supportedAt, flds_supportedAt_all d ts]

private theorem fvsFields_flds_nil : ∀ {ts : List Tm},
    (∀ t ∈ ts, fvsOf t = []) → fvsFields (flds ts) = []
  | [], _ => rfl
  | t :: ts, h => by
      simp [flds, fvsFields, h t List.mem_cons_self,
        fvsFields_flds_nil (fun x hx => h x (List.mem_cons_of_mem _ hx))]

mutual
/-- Every closed `isHolTy` term is locally closed, has `namesOf = tyTagNames`, and maps to a
    closed, `fvar`-free `LogicalFramework.Tm`. -/
theorem isHolTy_props : ∀ {t : TTerm}, isHolTy t = true →
    locallyClosed 0 t = true ∧ namesOf t = tyTagNames t ∧
      Term.supportedAt 0 (toLFTy t) = true ∧ fvsOf (toLFTy t) = []
  | .app f args, h => by
      cases args with
      | nil => simp [isHolTy] at h
      | cons n rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "tyvar"
              · subst hf
                simp only [isHolTy] at h
                refine ⟨by simp [locallyClosed, locallyClosedList, h],
                  by simp [namesOf, namesOfList, tyTagNames],
                  by simp [tyvarT, ex, flds, sym, str, Term.supportedAt, Term.Fields.supportedAt],
                  by simp [tyvarT, ex, flds, sym, str, fvsOf, fvsFields]⟩
              · simp [isHolTy] at h
          | cons as rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isHolTy, Bool.and_eq_true] at h
                    obtain ⟨hlc, hnm, ks, hsp, hsup, hfvs⟩ := isHolTySpine_props h.2
                    refine ⟨by simp [locallyClosed, locallyClosedList, h.1, hlc],
                      by simp [namesOf, namesOfList, tyTagNames, hnm],
                      by
                        simp only [toLFTy, hsp, tyappT, ex, flds, sym, str, Term.supportedAt,
                          Term.Fields.supportedAt, Bool.true_and, flds_supportedAt_all, List.all_eq_true]
                        exact hsup,
                      by
                        simp only [toLFTy, hsp, tyappT, ex, flds, sym, str, fvsOf, fvsFields, List.nil_append]
                        exact fvsFields_flds_nil hfvs⟩
                  · simp [isHolTy] at h
              | cons _ _ => simp [isHolTy] at h
  | .code _, h | .str _, h | .name _, h | .var _, h
  | .loc _, h | .fresh _, h | .bvar _, h | .lam _, h => by simp [isHolTy] at h

theorem isHolTySpine_props : ∀ {t : TTerm}, isHolTySpine t = true →
    locallyClosed 0 t = true ∧ namesOf t = tySpineTagNames t ∧
      ∃ ks, toLFTySpine t = some ks ∧
        (∀ k ∈ ks, Term.supportedAt 0 k = true) ∧ (∀ k ∈ ks, fvsOf k = [])
  | .app f args, h => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; exact ⟨rfl, rfl, [], rfl, by simp, by simp⟩
          · simp [isHolTySpine] at h
      | cons a rest =>
          cases rest with
          | nil => simp [isHolTySpine] at h
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isHolTySpine, Bool.and_eq_true] at h
                    obtain ⟨ha1, ha2, ha3, ha4⟩ := isHolTy_props h.1
                    obtain ⟨hr1, hr2, ks, hsp, hsup, hfvs⟩ := isHolTySpine_props h.2
                    refine ⟨by simp [locallyClosed, locallyClosedList, ha1, hr1],
                      by simp [namesOf, namesOfList, tySpineTagNames, ha2, hr2],
                      toLFTy a :: ks, by simp [toLFTySpine, hsp],
                      fun k hk => by rcases List.mem_cons.mp hk with rfl | hk; exact ha3; exact hsup k hk,
                      fun k hk => by rcases List.mem_cons.mp hk with rfl | hk; exact ha4; exact hfvs k hk⟩
                  · simp [isHolTySpine] at h
              | cons _ _ => simp [isHolTySpine] at h
  | .code _, h | .str _, h | .name _, h | .var _, h
  | .loc _, h | .fresh _, h | .bvar _, h | .lam _, h => by simp [isHolTySpine] at h
end

theorem isHolTy_supported_any {t : TTerm} (h : isHolTy t = true) (d : Nat) :
    Term.supportedAt d (toLFTy t) = true := by
  have h0 := (isHolTy_props h).2.2.1
  rw [supportedAt_iff] at h0 ⊢
  intro i hi
  exact Nat.lt_of_lt_of_le (h0 i hi) (Nat.zero_le d)

theorem isHolTySpine_spineList : ∀ {t : TTerm}, isHolTySpine t = true →
    ∃ as, spineList? t = some as ∧ ∀ a ∈ as, isHolTy a = true
  | .app f args, h => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; exact ⟨[], rfl, by simp⟩
          · simp [isHolTySpine] at h
      | cons a rest =>
          cases rest with
          | nil => simp [isHolTySpine] at h
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isHolTySpine, Bool.and_eq_true] at h
                    obtain ⟨as, has, hall⟩ := isHolTySpine_spineList h.2
                    exact ⟨a :: as, by simp [has],
                      fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact h.1; exact hall x hx⟩
                  · simp [isHolTySpine] at h
              | cons _ _ => simp [isHolTySpine] at h
  | .code _, h | .str _, h | .name _, h | .var _, h
  | .loc _, h | .fresh _, h | .bvar _, h | .lam _, h => by simp [isHolTySpine] at h

theorem isHolTySpine_of_spineList {t : TTerm} {as : List TTerm}
    (hsp : spineList? t = some as) (hall : ∀ a ∈ as, isHolTy a = true) :
    isHolTySpine t = true := by
  have ht := spineOf_of_spineList? hsp
  subst ht
  induction as with
  | nil => rfl
  | cons a rest ih =>
      simp only [spineOf, isHolTySpine, Bool.and_eq_true]
      exact ⟨hall a List.mem_cons_self,
        ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (spineList?_spineOf rest)⟩

/-- Every claim name occurring in `toLFTm t` comes from `namesOf t`. -/
theorem toLFTm_fvs_sub : ∀ {t : TTerm}, isHolTm t = true →
    ∀ k ∈ fvsOf (toLFTm t), k ∈ namesOf t
  | .bvar _, _, _, hk => by simp [toLFTm, fvsOf] at hk
  | .app f args, h, k, hk => by
      cases args with
      | nil => simp [isHolTm] at h
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "fv"
              · subst hf
                cases a with
                | app g gargs =>
                    cases gargs with
                    | cons b grest =>
                        cases grest with
                        | nil =>
                            by_cases hg : g = "lv"
                            · subst hg
                              cases b with
                              | name m =>
                                  simp [toLFTm, fvar, flds, fvsOf, fvsFields] at hk
                                  rw [hk]; simp [namesOf, namesOfList]
                              | _ => simp [isHolTm] at h
                            · simp [isHolTm, hg] at h
                        | cons _ _ => simp [isHolTm] at h
                    | nil => simp [isHolTm] at h
                | _ => simp [isHolTm] at h
              · simp [isHolTm, hf] at h
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf1 : f = "var"
                  · subst hf1
                    simp only [isHolTm, Bool.and_eq_true] at h
                    simp [varT, ex, flds, sym, str, fvsOf, fvsFields,
                      (isHolTy_props h.2).2.2.2] at hk
                  · by_cases hf2 : f = "const"
                    · subst hf2
                      simp only [isHolTm, Bool.and_eq_true] at h
                      simp [constT, ex, flds, sym, str, fvsOf, fvsFields,
                        (isHolTy_props h.2).2.2.2] at hk
                    · by_cases hf3 : f = "comb"
                      · subst hf3
                        simp only [isHolTm, Bool.and_eq_true] at h
                        simp only [toLFTm, combT, ex, flds, sym, fvsOf, fvsFields,
                          List.nil_append, List.append_nil, List.mem_append] at hk
                        simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                        exact hk.imp (toLFTm_fvs_sub h.1 k) (toLFTm_fvs_sub h.2 k)
                      · by_cases hf4 : f = "abs"
                        · subst hf4
                          cases b with
                          | lam body =>
                              simp only [isHolTm, Bool.and_eq_true] at h
                              simp only [toLFTm, bnd, fvsOf, fvsFields,
                                (isHolTy_props h.1).2.2.2, List.nil_append, List.append_nil] at hk
                              simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                              exact Or.inr (toLFTm_fvs_sub h.2 k hk)
                          | _ => simp [isHolTm] at h
                        · simp [isHolTm, hf1, hf2, hf3, hf4] at h
              | cons _ _ => simp [isHolTm] at h
  | .code _, h, _, _ | .str _, h, _, _ | .name _, h, _, _ | .var _, h, _, _
  | .loc _, h, _, _ | .fresh _, h, _, _ | .lam _, h, _, _ => by simp [isHolTm] at h

mutual
theorem toLFTy_fvs_sub : ∀ {t : TTerm}, isOpenHolTy t = true →
    ∀ k ∈ fvsOf (toLFTy t), k ∈ namesOf t
  | .bvar _, _, _, hk => by simp [toLFTy, fvsOf] at hk
  | .app f args, h, k, hk => by
      cases args with
      | nil => simp [isOpenHolTy] at h
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "tyvar"
              · subst hf1; simp [tyvarT, ex, flds, sym, str, fvsOf, fvsFields] at hk
              · by_cases hf2 : f = "fv"
                · subst hf2
                  cases a with
                  | app g gargs =>
                      cases gargs with
                      | cons b grest =>
                          cases grest with
                          | nil =>
                              by_cases hg : g = "lv"
                              · subst hg
                                cases b with
                                | name m =>
                                    simp [toLFTy, fvar, flds, fvsOf, fvsFields] at hk
                                    rw [hk]; simp [namesOf, namesOfList]
                                | _ => simp [isOpenHolTy] at h
                              · simp [isOpenHolTy, hg] at h
                          | cons _ _ => simp [isOpenHolTy] at h
                      | nil => simp [isOpenHolTy] at h
                  | _ => simp [isOpenHolTy] at h
                · simp [isOpenHolTy] at h
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isOpenHolTy, Bool.and_eq_true] at h
                    obtain ⟨ks, hsp, hsub⟩ := toLFTySpine_fvs_sub h.2
                    simp only [toLFTy, hsp, tyappT, ex, flds, sym, str, fvsOf, fvsFields,
                      List.nil_append] at hk
                    simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                    exact Or.inr (hsub k hk)
                  · simp [isOpenHolTy] at h
              | cons _ _ => simp [isOpenHolTy] at h
  | .code _, h, _, _ | .str _, h, _, _ | .name _, h, _, _ | .var _, h, _, _
  | .loc _, h, _, _ | .fresh _, h, _, _ | .lam _, h, _, _ => by simp [isOpenHolTy] at h

theorem toLFTySpine_fvs_sub : ∀ {t : TTerm}, isOpenHolTySpine t = true →
    ∃ ks, toLFTySpine t = some ks ∧ ∀ k ∈ fvsFields (flds ks), k ∈ namesOf t
  | .app f args, h => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; exact ⟨[], rfl, by simp [flds, fvsFields]⟩
          · simp [isOpenHolTySpine] at h
      | cons a rest =>
          cases rest with
          | nil => simp [isOpenHolTySpine] at h
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isOpenHolTySpine, Bool.and_eq_true] at h
                    obtain ⟨ks, hsp, hsub⟩ := toLFTySpine_fvs_sub h.2
                    refine ⟨toLFTy a :: ks, by simp [toLFTySpine, hsp], fun k hk => ?_⟩
                    simp only [flds, fvsFields, List.mem_append] at hk
                    simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
                    exact hk.imp (toLFTy_fvs_sub h.1 k) (hsub k)
                  · simp [isOpenHolTySpine] at h
              | cons _ _ => simp [isOpenHolTySpine] at h
  | .code _, h | .str _, h | .name _, h | .var _, h
  | .loc _, h | .fresh _, h | .bvar _, h | .lam _, h => by simp [isOpenHolTySpine] at h
end

theorem toLFSch_fvs_sub : ∀ {t : TTerm}, isHolSch t = true →
    ∀ k ∈ fvsOf (toLFSch t), k ∈ namesOf t
  | .app f args, h, k, hk => by
      cases args with
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "sch-body"
              · subst hf1
                simp only [toLFSch, ex, flds, sym, fvsOf, fvsFields, List.nil_append,
                  List.append_nil] at hk
                simp only [namesOf, namesOfList, List.append_nil]
                exact toLFTy_fvs_sub h k hk
              · by_cases hf2 : f = "sch-lam"
                · subst hf2
                  cases a with
                  | lam b =>
                      simp only [isHolSch] at h
                      simp only [toLFSch, bnd, sym, fvsOf, fvsFields, List.nil_append,
                        List.append_nil] at hk
                      simp only [namesOf, namesOfList, List.append_nil]
                      exact toLFSch_fvs_sub h k hk
                  | _ => simp [isHolSch] at h
                · simp [isHolSch, hf1, hf2] at h
          | cons _ _ => simp [isHolSch] at h
      | nil => simp [isHolSch] at h
  | .code _, h, _, _ | .str _, h, _, _ | .name _, h, _, _ | .var _, h, _, _
  | .loc _, h, _, _ | .fresh _, h, _, _ | .bvar _, h, _, _ | .lam _, h, _, _ => by
      simp [isHolSch] at h

/-- On `isHolTm`, `RuleFileReader.locallyClosed d` coincides with `Term.supportedAt d`. -/
theorem toLFTm_lc_iff_supportedAt : ∀ {t : TTerm}, isHolTm t = true →
    ∀ d : Nat, locallyClosed d t = Term.supportedAt d (toLFTm t)
  | .bvar _, _, _ => rfl
  | .app f args, h, d => by
      cases args with
      | nil => simp [isHolTm] at h
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "fv"
              · subst hf
                cases a with
                | app g gargs =>
                    cases gargs with
                    | cons b grest =>
                        cases grest with
                        | nil =>
                            by_cases hg : g = "lv"
                            · subst hg
                              cases b with
                              | name _ => rfl
                              | _ => simp [isHolTm] at h
                            · simp [isHolTm, hg] at h
                        | cons _ _ => simp [isHolTm] at h
                    | nil => simp [isHolTm] at h
                | _ => simp [isHolTm] at h
              · simp [isHolTm, hf] at h
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf1 : f = "var"
                  · subst hf1
                    simp only [isHolTm, Bool.and_eq_true] at h
                    have hn := locallyClosed_mono (Nat.zero_le d) a h.1
                    have ht := locallyClosed_mono (Nat.zero_le d) b (isHolTy_props h.2).1
                    have hts := isHolTy_supported_any h.2 d
                    simp [locallyClosed, locallyClosedList, hn, ht, varT, ex, flds,
                      sym, str, Term.supportedAt, Term.Fields.supportedAt, hts]
                  · by_cases hf2 : f = "const"
                    · subst hf2
                      simp only [isHolTm, Bool.and_eq_true] at h
                      have hc := locallyClosed_mono (Nat.zero_le d) a h.1
                      have ht := locallyClosed_mono (Nat.zero_le d) b (isHolTy_props h.2).1
                      have hts := isHolTy_supported_any h.2 d
                      simp [locallyClosed, locallyClosedList, hc, ht, constT, ex, flds,
                        sym, str, Term.supportedAt, Term.Fields.supportedAt, hts]
                    · by_cases hf3 : f = "comb"
                      · subst hf3
                        simp only [isHolTm, Bool.and_eq_true] at h
                        simp [locallyClosed, locallyClosedList, combT, ex, flds, sym,
                          Term.supportedAt, Term.Fields.supportedAt,
                          toLFTm_lc_iff_supportedAt h.1 d, toLFTm_lc_iff_supportedAt h.2 d]
                      · by_cases hf4 : f = "abs"
                        · subst hf4
                          cases b with
                          | lam body =>
                              simp only [isHolTm, Bool.and_eq_true] at h
                              have ht := locallyClosed_mono (Nat.zero_le d) a (isHolTy_props h.1).1
                              have hts := isHolTy_supported_any h.1 d
                              simp [locallyClosed, locallyClosedList, ht, bnd,
                                Term.supportedAt, Term.Fields.supportedAt, hts,
                                toLFTm_lc_iff_supportedAt h.2 (d + 1)]
                          | _ => simp [isHolTm] at h
                        · simp [isHolTm, hf1, hf2, hf3, hf4] at h
              | cons _ _ => simp [isHolTm] at h
  | .code _, h, _ | .str _, h, _ | .name _, h, _ | .var _, h, _
  | .loc _, h, _ | .fresh _, h, _ | .lam _, h, _ => by simp [isHolTm] at h

/-! ## `hoSubst` / `hoInstMap` commutation with `Term.instantiateAt` -/

/-- Substitution map opening de Bruijn index `d` with a closed term `u`, lowering indices `> d`. -/
def hoInstMap (d : Nat) (u : TTerm) (i : Nat) : TTerm :=
  if i < d then .bvar i
  else if i = d then u
  else .bvar (i - 1)

theorem hoInstMap_zero (u : TTerm) : hoInstMap 0 u = hoBetaMap 0 [u] := by
  funext i
  cases i with
  | zero => simp [hoInstMap, hoBetaMap]
  | succ j => simp [hoInstMap, hoBetaMap]

mutual
theorem hoRen_of_locallyClosed {F : Nat → Nat} : ∀ (d : Nat) (t : TTerm),
    (∀ i < d, F i = i) → locallyClosed d t = true → hoRen F t = t
  | d, .bvar i, hF, hlc => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp [hoRen, hF i hlc]
  | d, .lam b, hF, hlc => by
      simp only [hoRen]
      congr 1
      apply hoRen_of_locallyClosed (d + 1) b _ hlc
      intro j hj
      cases j with
      | zero => rfl
      | succ m => simp [hoUp, hF m (by omega)]
  | d, .app _ args, hF, hlc => by
      simp only [hoRen]
      congr 1
      exact hoRenList_of_locallyClosed d args hF hlc
  | _, .code _, _, _ | _, .str _, _, _ | _, .name _, _, _ | _, .var _, _, _
  | _, .loc _, _, _ | _, .fresh _, _, _ => rfl

theorem hoRenList_of_locallyClosed {F : Nat → Nat} : ∀ (d : Nat) (ts : List TTerm),
    (∀ i < d, F i = i) → locallyClosedList d ts = true → hoRenList F ts = ts
  | _, [], _, _ => rfl
  | d, t :: ts, hF, hlc => by
      simp only [locallyClosedList, Bool.and_eq_true] at hlc
      simp [hoRenList, hoRen_of_locallyClosed d t hF hlc.1,
        hoRenList_of_locallyClosed d ts hF hlc.2]
end

theorem hoUpS_hoInstMap {d : Nat} {u : TTerm} (hu : locallyClosed 0 u = true) :
    hoUpS (hoInstMap d u) = hoInstMap (d + 1) u := by
  funext i
  cases i with
  | zero => simp [hoUpS, hoInstMap]
  | succ j =>
      simp only [hoUpS, hoInstMap]
      by_cases h1 : j < d
      · have h1' : j + 1 < d + 1 := by omega
        simp [h1, h1', hoRen]
      · by_cases h2 : j = d
        · subst h2
          simp [hoRen_of_locallyClosed 0 u (by omega) hu]
        · have h1' : ¬ (j + 1 < d + 1) := by omega
          simp [h1, h2, h1', hoRen]; omega

mutual
theorem hoSubst_of_locallyClosed {S : Nat → TTerm} : ∀ (d : Nat) (t : TTerm),
    (∀ i < d, S i = .bvar i) → locallyClosed d t = true → hoSubst S t = t
  | d, .bvar i, hS, hlc => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp [hoSubst, hS i hlc]
  | d, .lam b, hS, hlc => by
      simp only [hoSubst]
      congr 1
      apply hoSubst_of_locallyClosed (d + 1) b _ hlc
      intro j hj
      cases j with
      | zero => rfl
      | succ m => simp [hoUpS, hS m (by omega), hoRen]
  | d, .app _ args, hS, hlc => by
      simp only [hoSubst]
      congr 1
      exact hoSubstList_of_locallyClosed d args hS hlc
  | _, .code _, _, _ | _, .str _, _, _ | _, .name _, _, _ | _, .var _, _, _
  | _, .loc _, _, _ | _, .fresh _, _, _ => rfl

theorem hoSubstList_of_locallyClosed {S : Nat → TTerm} : ∀ (d : Nat) (ts : List TTerm),
    (∀ i < d, S i = .bvar i) → locallyClosedList d ts = true → hoSubstList S ts = ts
  | _, [], _, _ => rfl
  | d, t :: ts, hS, hlc => by
      simp only [locallyClosedList, Bool.and_eq_true] at hlc
      simp [hoSubstList, hoSubst_of_locallyClosed d t hS hlc.1,
        hoSubstList_of_locallyClosed d ts hS hlc.2]
end

theorem isHolTm_hoInstMap {u : TTerm} (hu : isHolTm u = true) (hulc : locallyClosed 0 u = true) :
    ∀ (d : Nat) (t : TTerm), isHolTm t = true → isHolTm (hoSubst (hoInstMap d u) t) = true
  | d, .bvar i, _ => by
      simp only [hoSubst, hoInstMap]
      split
      · rfl
      · split; exact hu; rfl
  | d, .app f args, ht => by
      cases args with
      | nil => simp [isHolTm] at ht
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "fv"
              · subst hf
                cases a with
                | app g gargs =>
                    cases gargs with
                    | cons b grest =>
                        cases grest with
                        | nil =>
                            by_cases hg : g = "lv"
                            · subst hg; cases b <;> simp [isHolTm, hoSubst, hoSubstList] at ht ⊢
                            · simp [isHolTm, hg] at ht
                        | cons _ _ => simp [isHolTm] at ht
                    | nil => simp [isHolTm] at ht
                | _ => simp [isHolTm] at ht
              · simp [isHolTm, hf] at ht
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf1 : f = "var"
                  · subst hf1
                    simp only [isHolTm, Bool.and_eq_true] at ht
                    have hn := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht.1
                    have hty := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 b (by omega)
                      (isHolTy_props ht.2).1
                    simp [hoSubst, hoSubstList, hn, hty, isHolTm, ht]
                  · by_cases hf2 : f = "const"
                    · subst hf2
                      simp only [isHolTm, Bool.and_eq_true] at ht
                      have hc := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht.1
                      have hty := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 b (by omega)
                        (isHolTy_props ht.2).1
                      simp [hoSubst, hoSubstList, hc, hty, isHolTm, ht]
                    · by_cases hf3 : f = "comb"
                      · subst hf3
                        simp only [isHolTm, Bool.and_eq_true] at ht
                        simp [hoSubst, hoSubstList, isHolTm,
                          isHolTm_hoInstMap hu hulc d a ht.1, isHolTm_hoInstMap hu hulc d b ht.2]
                      · by_cases hf4 : f = "abs"
                        · subst hf4
                          cases b with
                          | lam body =>
                              simp only [isHolTm, Bool.and_eq_true] at ht
                              have hty := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega)
                                (isHolTy_props ht.1).1
                              simp [hoSubst, hoSubstList, hty, hoUpS_hoInstMap hulc, isHolTm, ht.1,
                                isHolTm_hoInstMap hu hulc (d + 1) body ht.2]
                          | _ => simp [isHolTm] at ht
                        · simp [isHolTm, hf1, hf2, hf3, hf4] at ht
              | cons _ _ => simp [isHolTm] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .lam _, ht => by simp [isHolTm] at ht

mutual
/-- If opening `t` at depth `d ≥ c` with `freshAtom k` produces a term locally closed at depth `c`
    in which `k` does not occur, then `t` was already unaffected by opening. -/
theorem eq_of_hoInstMap_fresh_lc {k : Nat} : ∀ (c d : Nat) (t : TTerm), c ≤ d →
    locallyClosed c (hoSubst (hoInstMap d (freshAtom k)) t) = true →
    k ∉ namesOf (hoSubst (hoInstMap d (freshAtom k)) t) →
    hoSubst (hoInstMap d (freshAtom k)) t = t
  | c, d, .bvar i, hcd, hlc, hkn => by
      simp only [hoSubst, hoInstMap] at hlc hkn ⊢
      by_cases h1 : i < d
      · simp [h1]
      · by_cases h2 : i = d
        · simp [h2, freshAtom, namesOf, namesOfList] at hkn
        · simp only [h1, h2, ↓reduceIte, locallyClosed, decide_eq_true_eq] at hlc
          omega
  | c, d, .lam b, hcd, hlc, hkn => by
      simp only [hoSubst, hoUpS_hoInstMap (show locallyClosed 0 (freshAtom k) = true from rfl),
        locallyClosed, namesOf] at hlc hkn ⊢
      congr 1
      exact eq_of_hoInstMap_fresh_lc (c + 1) (d + 1) b (Nat.add_le_add_right hcd 1) hlc hkn
  | c, d, .app _ args, hcd, hlc, hkn => by
      simp only [hoSubst, locallyClosed, namesOf] at hlc hkn ⊢
      congr 1
      exact eq_of_hoInstMap_fresh_lc_list c d args hcd hlc hkn
  | _, _, .code _, _, _, _ | _, _, .str _, _, _, _ | _, _, .name _, _, _, _
  | _, _, .var _, _, _, _ | _, _, .loc _, _, _, _ | _, _, .fresh _, _, _, _ => rfl

theorem eq_of_hoInstMap_fresh_lc_list {k : Nat} : ∀ (c d : Nat) (ts : List TTerm), c ≤ d →
    locallyClosedList c (hoSubstList (hoInstMap d (freshAtom k)) ts) = true →
    k ∉ namesOfList (hoSubstList (hoInstMap d (freshAtom k)) ts) →
    hoSubstList (hoInstMap d (freshAtom k)) ts = ts
  | _, _, [], _, _, _ => rfl
  | c, d, t :: ts, hcd, hlc, hkn => by
      simp only [hoSubstList, locallyClosedList, Bool.and_eq_true, namesOfList,
        List.mem_append, not_or] at hlc hkn ⊢
      rw [eq_of_hoInstMap_fresh_lc c d t hcd hlc.1 hkn.1,
        eq_of_hoInstMap_fresh_lc_list c d ts hcd hlc.2 hkn.2]
end

theorem eq_of_hoInstMap_fresh_closed {k d : Nat} {t : TTerm}
    (hlc : locallyClosed 0 (hoSubst (hoInstMap d (freshAtom k)) t) = true)
    (hnm : namesOf (hoSubst (hoInstMap d (freshAtom k)) t) = []) :
    hoSubst (hoInstMap d (freshAtom k)) t = t :=
  eq_of_hoInstMap_fresh_lc 0 d t (Nat.zero_le d) hlc (by simp [hnm])

theorem isHolTy_of_open_fresh {k d : Nat} {t : TTerm}
    (h : isHolTy (hoSubst (hoInstMap d (freshAtom k)) t) = true)
    (hkn : k ∉ tyTagNames (hoSubst (hoInstMap d (freshAtom k)) t)) :
    hoSubst (hoInstMap d (freshAtom k)) t = t ∧ isHolTy t = true := by
  obtain ⟨hlc, hnm, _, _⟩ := isHolTy_props h
  have heq := eq_of_hoInstMap_fresh_lc 0 d t (Nat.zero_le d) hlc (by rwa [hnm])
  exact ⟨heq, heq ▸ h⟩

private theorem hoSubst_fresh_eq_lam {k d : Nat} {a b' : TTerm}
    (h : hoSubst (hoInstMap d (freshAtom k)) a = .lam b') :
    ∃ b, a = .lam b ∧ hoSubst (hoInstMap (d + 1) (freshAtom k)) b = b' := by
  cases a with
  | lam b =>
      simp only [hoSubst, hoUpS_hoInstMap (show locallyClosed 0 (freshAtom k) = true from rfl),
        TCalcSpec.Term.lam.injEq] at h
      exact ⟨b, rfl, h⟩
  | bvar i =>
      simp only [hoSubst, hoInstMap] at h
      split at h
      · cases h
      · split at h <;> simp [freshAtom] at h
  | _ => simp [hoSubst] at h

private theorem hoSubst_fresh_eq_lv_name {k d m : Nat} {a : TTerm}
    (h : hoSubst (hoInstMap d (freshAtom k)) a = .app "lv" [.name m]) :
    a = .app "lv" [.name m] := by
  cases a with
  | app g gargs =>
      cases gargs with
      | cons b grest =>
          cases grest with
          | nil =>
              simp only [hoSubst, hoSubstList, TCalcSpec.Term.app.injEq, List.cons.injEq,
                and_true] at h
              obtain ⟨rfl, hb⟩ := h
              cases b with
              | name m' => simp [hoSubst] at hb; subst hb; rfl
              | bvar i =>
                  simp only [hoSubst, hoInstMap] at hb
                  split at hb
                  · cases hb
                  · split at hb <;> simp [freshAtom] at hb
              | _ => simp [hoSubst] at hb
          | cons _ _ => simp [hoSubst, hoSubstList] at h
      | nil => simp [hoSubst, hoSubstList] at h
  | bvar i =>
      simp only [hoSubst, hoInstMap] at h
      split at h
      · cases h
      · split at h <;> simp [freshAtom] at h
  | _ => simp [hoSubst] at h

mutual
theorem isOpenHolTy_hoInstMap {u : TTerm} (hu : isOpenHolTy u = true)
    (hulc : locallyClosed 0 u = true) :
    ∀ (d : Nat) (t : TTerm), isOpenHolTy t = true →
      isOpenHolTy (hoSubst (hoInstMap d u) t) = true
  | d, .bvar i, _ => by
      simp only [hoSubst, hoInstMap]
      split
      · rfl
      · split; exact hu; rfl
  | d, .app f args, ht => by
      cases args with
      | nil => simp [isOpenHolTy] at ht
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "tyvar"
              · subst hf1
                simp only [isOpenHolTy] at ht
                have hn := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht
                simp [hoSubst, hoSubstList, hn, isOpenHolTy, ht]
              · by_cases hf2 : f = "fv"
                · subst hf2
                  cases a with
                  | app g gargs =>
                      cases gargs with
                      | cons b grest =>
                          cases grest with
                          | nil =>
                              by_cases hg : g = "lv"
                              · subst hg; cases b <;> simp [isOpenHolTy, hoSubst, hoSubstList] at ht ⊢
                              · simp [isOpenHolTy, hg] at ht
                          | cons _ _ => simp [isOpenHolTy] at ht
                      | nil => simp [isOpenHolTy] at ht
                  | _ => simp [isOpenHolTy] at ht
                · simp [isOpenHolTy] at ht
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isOpenHolTy, Bool.and_eq_true] at ht
                    have hop := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht.1
                    simp [hoSubst, hoSubstList, hop, isOpenHolTy, ht.1,
                      isOpenHolTySpine_hoInstMap hu hulc d b ht.2]
                  · simp [isOpenHolTy] at ht
              | cons _ _ => simp [isOpenHolTy] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .lam _, ht => by simp [isOpenHolTy] at ht

theorem isOpenHolTySpine_hoInstMap {u : TTerm} (hu : isOpenHolTy u = true)
    (hulc : locallyClosed 0 u = true) :
    ∀ (d : Nat) (t : TTerm), isOpenHolTySpine t = true →
      isOpenHolTySpine (hoSubst (hoInstMap d u) t) = true
  | d, .app f args, ht => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; rfl
          · simp [isOpenHolTySpine] at ht
      | cons a rest =>
          cases rest with
          | nil => simp [isOpenHolTySpine] at ht
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isOpenHolTySpine, Bool.and_eq_true] at ht
                    simp [hoSubst, hoSubstList, isOpenHolTySpine,
                      isOpenHolTy_hoInstMap hu hulc d a ht.1,
                      isOpenHolTySpine_hoInstMap hu hulc d r ht.2]
                  · simp [isOpenHolTySpine] at ht
              | cons _ _ => simp [isOpenHolTySpine] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .bvar _, ht | _, .lam _, ht => by
      simp [isOpenHolTySpine] at ht
end

theorem isHolSch_hoInstMap {u : TTerm} (hu : isOpenHolTy u = true)
    (hulc : locallyClosed 0 u = true) :
    ∀ (d : Nat) (t : TTerm), isHolSch t = true →
      isHolSch (hoSubst (hoInstMap d u) t) = true
  | d, .app f args, ht => by
      cases args with
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "sch-body"
              · subst hf1
                simp [hoSubst, hoSubstList, isHolSch, isOpenHolTy_hoInstMap hu hulc d a ht]
              · by_cases hf2 : f = "sch-lam"
                · subst hf2
                  cases a with
                  | lam b =>
                      simp [hoSubst, hoSubstList, hoUpS_hoInstMap hulc, isHolSch,
                        isHolSch_hoInstMap hu hulc (d + 1) b ht]
                  | _ => simp [isHolSch] at ht
                · simp [isHolSch, hf1, hf2] at ht
          | cons _ _ => simp [isHolSch] at ht
      | nil => simp [isHolSch] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .bvar _, ht | _, .lam _, ht => by
      simp [isHolSch] at ht

mutual
theorem isOpenHolTy_of_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isOpenHolTy (hoSubst (hoInstMap d (freshAtom k)) t) = true →
    k ∉ tyTagNames (hoSubst (hoInstMap d (freshAtom k)) t) →
    isOpenHolTy t = true ∧ tyTagNames t = tyTagNames (hoSubst (hoInstMap d (freshAtom k)) t)
  | _, .bvar i, _, _ => by
      refine ⟨rfl, ?_⟩
      simp only [hoSubst, hoInstMap]
      split
      · rfl
      · split <;> rfl
  | d, .app f args, h, hkn => by
      cases args with
      | nil => simp [hoSubst, hoSubstList, isOpenHolTy] at h
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "tyvar"
              · subst hf1
                simp only [hoSubst, hoSubstList, isOpenHolTy, tyTagNames] at h hkn ⊢
                have ha := eq_of_hoInstMap_fresh_lc 0 d a (Nat.zero_le d) h hkn
                rw [ha] at h ⊢; exact ⟨h, rfl⟩
              · by_cases hf2 : f = "fv"
                · subst hf2
                  simp only [hoSubst, hoSubstList] at h
                  cases ha : hoSubst (hoInstMap d (freshAtom k)) a with
                  | app g gargs =>
                      rw [ha] at h
                      cases gargs with
                      | cons b grest =>
                          cases grest with
                          | nil =>
                              by_cases hg : g = "lv"
                              · subst hg
                                cases b with
                                | name m =>
                                    rw [hoSubst_fresh_eq_lv_name ha]
                                    exact ⟨rfl, rfl⟩
                                | _ => simp [isOpenHolTy] at h
                              · simp [isOpenHolTy, hg] at h
                          | cons _ _ => simp [isOpenHolTy] at h
                      | nil => simp [isOpenHolTy] at h
                  | _ => rw [ha] at h; simp [isOpenHolTy] at h
                · simp [hoSubst, hoSubstList, hf1, hf2] at h
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [hoSubst, hoSubstList, isOpenHolTy, Bool.and_eq_true, tyTagNames,
                      List.mem_append, not_or] at h hkn ⊢
                    have ha := eq_of_hoInstMap_fresh_lc 0 d a (Nat.zero_le d) h.1 hkn.1
                    obtain ⟨hb, hbt⟩ := isOpenHolTySpine_of_open_fresh d b h.2 hkn.2
                    rw [ha] at h ⊢
                    exact ⟨⟨h.1, hb⟩, by rw [hbt]⟩
                  · simp [hoSubst, hoSubstList, hf] at h
              | cons _ _ => simp [hoSubst, hoSubstList, isOpenHolTy] at h
  | _, .code _, h, _ | _, .str _, h, _ | _, .name _, h, _ | _, .var _, h, _
  | _, .loc _, h, _ | _, .fresh _, h, _ | _, .lam _, h, _ => by simp [hoSubst, isOpenHolTy] at h

theorem isOpenHolTySpine_of_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isOpenHolTySpine (hoSubst (hoInstMap d (freshAtom k)) t) = true →
    k ∉ tySpineTagNames (hoSubst (hoInstMap d (freshAtom k)) t) →
    isOpenHolTySpine t = true ∧
      tySpineTagNames t = tySpineTagNames (hoSubst (hoInstMap d (freshAtom k)) t)
  | d, .bvar i, h, _ => by
      simp only [hoSubst, hoInstMap] at h
      split at h
      · simp [isOpenHolTySpine] at h
      · split at h <;> simp [freshAtom, isOpenHolTySpine] at h
  | d, .app f args, h, hkn => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; exact ⟨rfl, rfl⟩
          · simp [hoSubst, hoSubstList, hf] at h
      | cons a rest =>
          cases rest with
          | nil => simp [hoSubst, hoSubstList, isOpenHolTySpine] at h
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [hoSubst, hoSubstList, isOpenHolTySpine, Bool.and_eq_true,
                      tySpineTagNames, List.mem_append, not_or] at h hkn ⊢
                    obtain ⟨ha, hat⟩ := isOpenHolTy_of_open_fresh d a h.1 hkn.1
                    obtain ⟨hr, hrt⟩ := isOpenHolTySpine_of_open_fresh d r h.2 hkn.2
                    exact ⟨⟨ha, hr⟩, by rw [hat, hrt]⟩
                  · simp [hoSubst, hoSubstList, hf] at h
              | cons _ _ => simp [hoSubst, hoSubstList, isOpenHolTySpine] at h
  | _, .code _, h, _ | _, .str _, h, _ | _, .name _, h, _ | _, .var _, h, _
  | _, .loc _, h, _ | _, .fresh _, h, _ | _, .lam _, h, _ => by simp [hoSubst, isOpenHolTySpine] at h
end

theorem isHolSch_of_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isHolSch (hoSubst (hoInstMap d (freshAtom k)) t) = true →
    k ∉ schTagNames (hoSubst (hoInstMap d (freshAtom k)) t) →
    isHolSch t = true ∧ schTagNames t = schTagNames (hoSubst (hoInstMap d (freshAtom k)) t)
  | d, .bvar i, h, _ => by
      simp only [hoSubst, hoInstMap] at h
      split at h
      · simp [isHolSch] at h
      · split at h <;> simp [freshAtom, isHolSch] at h
  | d, .app f args, h, hkn => by
      cases args with
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "sch-body"
              · subst hf1
                simp only [hoSubst, hoSubstList, isHolSch, schTagNames] at h hkn ⊢
                exact isOpenHolTy_of_open_fresh d a h hkn
              · by_cases hf2 : f = "sch-lam"
                · subst hf2
                  simp only [hoSubst, hoSubstList] at h hkn
                  cases ha : hoSubst (hoInstMap d (freshAtom k)) a with
                  | lam b' =>
                      rw [ha] at h hkn
                      obtain ⟨b, rfl, hb⟩ := hoSubst_fresh_eq_lam ha
                      simp only [isHolSch, schTagNames] at h hkn ⊢
                      obtain ⟨hs, hst⟩ := isHolSch_of_open_fresh (d + 1) b (hb ▸ h) (hb ▸ hkn)
                      refine ⟨hs, ?_⟩
                      simp only [hoSubst, hoSubstList,
                        hoUpS_hoInstMap (show locallyClosed 0 (freshAtom k) = true from rfl),
                        schTagNames]
                      exact hst
                  | _ => rw [ha] at h; simp [isHolSch] at h
                · simp [hoSubst, hoSubstList, isHolSch, hf1, hf2] at h
          | cons _ _ => simp [hoSubst, hoSubstList, isHolSch] at h
      | nil => simp [hoSubst, hoSubstList, isHolSch] at h
  | _, .code _, h, _ | _, .str _, h, _ | _, .name _, h, _ | _, .var _, h, _
  | _, .loc _, h, _ | _, .fresh _, h, _ | _, .lam _, h, _ => by simp [hoSubst, isHolSch] at h

/-- Conversely, opening `t` with a fresh atom `freshAtom k` that does not enter any name tag yields
    an `isHolTm` only when `t` itself was `isHolTm`, preserving `tmTagNames`. -/
theorem isHolTm_of_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isHolTm (hoSubst (hoInstMap d (freshAtom k)) t) = true →
    k ∉ tmTagNames (hoSubst (hoInstMap d (freshAtom k)) t) →
    isHolTm t = true ∧ tmTagNames t = tmTagNames (hoSubst (hoInstMap d (freshAtom k)) t)
  | _, .bvar i, _, _ => by
      refine ⟨rfl, ?_⟩
      simp only [hoSubst, hoInstMap]
      split
      · rfl
      · split <;> rfl
  | d, .app f args, h, hkn => by
      cases args with
      | nil => simp [hoSubst, hoSubstList, isHolTm] at h
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "fv"
              · subst hf
                simp only [hoSubst, hoSubstList] at h
                cases ha : hoSubst (hoInstMap d (freshAtom k)) a with
                | app g gargs =>
                    rw [ha] at h
                    cases gargs with
                    | cons b grest =>
                        cases grest with
                        | nil =>
                            by_cases hg : g = "lv"
                            · subst hg
                              cases b with
                              | name m => rw [hoSubst_fresh_eq_lv_name ha]; exact ⟨rfl, rfl⟩
                              | _ => simp [isHolTm] at h
                            · simp [isHolTm, hg] at h
                        | cons _ _ => simp [isHolTm] at h
                    | nil => simp [isHolTm] at h
                | _ => rw [ha] at h; simp [isHolTm] at h
              · simp [hoSubst, hoSubstList, isHolTm, hf] at h
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf1 : f = "var"
                  · subst hf1
                    simp only [hoSubst, hoSubstList, isHolTm, Bool.and_eq_true, tmTagNames,
                      List.mem_append, not_or] at h hkn ⊢
                    have ha := eq_of_hoInstMap_fresh_lc 0 d a (Nat.zero_le d) h.1 hkn.1
                    obtain ⟨hbeq, hb⟩ := isHolTy_of_open_fresh h.2 hkn.2
                    rw [ha, hbeq] at h ⊢
                    exact ⟨h, rfl⟩
                  · by_cases hf2 : f = "const"
                    · subst hf2
                      simp only [hoSubst, hoSubstList, isHolTm, Bool.and_eq_true, tmTagNames,
                        List.mem_append, not_or] at h hkn ⊢
                      have ha := eq_of_hoInstMap_fresh_lc 0 d a (Nat.zero_le d) h.1 hkn.1
                      obtain ⟨hbeq, hb⟩ := isHolTy_of_open_fresh h.2 hkn.2
                      rw [ha, hbeq] at h ⊢
                      exact ⟨h, rfl⟩
                    · by_cases hf3 : f = "comb"
                      · subst hf3
                        simp only [hoSubst, hoSubstList, isHolTm, Bool.and_eq_true, tmTagNames,
                          List.mem_append, not_or] at h hkn ⊢
                        obtain ⟨ha, hat⟩ := isHolTm_of_open_fresh d a h.1 hkn.1
                        obtain ⟨hb, hbt⟩ := isHolTm_of_open_fresh d b h.2 hkn.2
                        exact ⟨⟨ha, hb⟩, by rw [hat, hbt]⟩
                      · by_cases hf4 : f = "abs"
                        · subst hf4
                          simp only [hoSubst, hoSubstList] at h hkn
                          cases hb : hoSubst (hoInstMap d (freshAtom k)) b with
                          | lam b' =>
                              rw [hb] at h hkn
                              obtain ⟨body, rfl, hbody⟩ := hoSubst_fresh_eq_lam hb
                              simp only [isHolTm, Bool.and_eq_true, tmTagNames, List.mem_append,
                                not_or] at h hkn ⊢
                              obtain ⟨haeq, ha⟩ := isHolTy_of_open_fresh h.1 hkn.1
                              obtain ⟨hbd, hbdt⟩ := isHolTm_of_open_fresh (d + 1) body
                                (hbody ▸ h.2) (hbody ▸ hkn.2)
                              refine ⟨⟨ha, hbd⟩, ?_⟩
                              simp only [hoSubst, hoSubstList,
                                hoUpS_hoInstMap (show locallyClosed 0 (freshAtom k) = true from rfl),
                                tmTagNames, haeq, hbdt]
                          | _ => rw [hb] at h; simp [isHolTm] at h
                        · simp [hoSubst, hoSubstList, isHolTm, hf1, hf2, hf3, hf4] at h
              | cons _ _ => simp [hoSubst, hoSubstList, isHolTm] at h
  | _, .code _, h, _ | _, .str _, h, _ | _, .name _, h, _ | _, .var _, h, _
  | _, .loc _, h, _ | _, .fresh _, h, _ | _, .lam _, h, _ => by simp [hoSubst, isHolTm] at h

/-! ## Pure `LogicalFramework` binder and substitution laws -/

mutual
theorem instantiateAt_of_supportedAt : ∀ (d : Nat) (v t : Tm),
    Term.supportedAt d t = true → Term.instantiateAt d v t = t
  | d, v, .idx i, h => by
      simp only [Term.supportedAt, decide_eq_true_eq] at h
      simp [Term.instantiateAt, h]
  | d, v, .node head fs, h => by
      simp only [Term.instantiateAt]
      congr 1
      exact fieldsInstantiateAt_of_supportedAt d v fs h

theorem fieldsInstantiateAt_of_supportedAt : ∀ (d : Nat) (v : Tm) (fs : Fields Head),
    Term.Fields.supportedAt d fs = true → Term.Fields.instantiateAt d v fs = fs
  | _, _, .nil, _ => rfl
  | d, v, .cons e t rest, h => by
      simp only [Term.Fields.supportedAt, Bool.and_eq_true] at h
      simp [Term.Fields.instantiateAt,
        instantiateAt_of_supportedAt (d + e) v t h.1,
        fieldsInstantiateAt_of_supportedAt d v rest h.2]
end

/-- `toLFTm` commutes with opening index `d` by a closed `isHolTm` term `u`. -/
theorem toLFTm_hoInstMap {u : TTerm} (hu : isHolTm u = true) (hulc : locallyClosed 0 u = true) :
    ∀ (d : Nat) (t : TTerm), isHolTm t = true →
      toLFTm (hoSubst (hoInstMap d u) t) = Term.instantiateAt d (toLFTm u) (toLFTm t)
  | d, .bvar i, _ => by
      have husup : Term.supportedAt 0 (toLFTm u) = true := by
        rw [← toLFTm_lc_iff_supportedAt hu 0]; exact hulc
      have hlift : Term.lift 0 d (toLFTm u) = toLFTm u :=
        lift_of_closed (closed_of_supportedAt_zero husup) d
      simp only [hoSubst, hoInstMap, toLFTm, Term.instantiateAt, hlift]
      split
      · rfl
      · split <;> rfl
  | d, .app f args, ht => by
      cases args with
      | nil => simp [isHolTm] at ht
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "fv"
              · subst hf
                cases a with
                | app g gargs =>
                    cases gargs with
                    | cons b grest =>
                        cases grest with
                        | nil =>
                            by_cases hg : g = "lv"
                            · subst hg
                              cases b with
                              | name _ =>
                                  simp [hoSubst, hoSubstList, toLFTm, fvar, flds,
                                    Term.instantiateAt, Term.Fields.instantiateAt]
                              | _ => simp [isHolTm] at ht
                            · simp [isHolTm, hg] at ht
                        | cons _ _ => simp [isHolTm] at ht
                    | nil => simp [isHolTm] at ht
                | _ => simp [isHolTm] at ht
              · simp [isHolTm, hf] at ht
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf1 : f = "var"
                  · subst hf1
                    simp only [isHolTm, Bool.and_eq_true] at ht
                    have hn := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht.1
                    have hty := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 b (by omega)
                      (isHolTy_props ht.2).1
                    have hts := isHolTy_supported_any ht.2 d
                    simp [hoSubst, hoSubstList, hn, hty, varT, ex, flds, sym, str,
                      Term.instantiateAt, Term.Fields.instantiateAt,
                      instantiateAt_of_supportedAt d (toLFTm u) (toLFTy b) hts]
                  · by_cases hf2 : f = "const"
                    · subst hf2
                      simp only [isHolTm, Bool.and_eq_true] at ht
                      have hc := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht.1
                      have hty := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 b (by omega)
                        (isHolTy_props ht.2).1
                      have hts := isHolTy_supported_any ht.2 d
                      simp [hoSubst, hoSubstList, hc, hty, constT, ex, flds, sym, str,
                        Term.instantiateAt, Term.Fields.instantiateAt,
                        instantiateAt_of_supportedAt d (toLFTm u) (toLFTy b) hts]
                    · by_cases hf3 : f = "comb"
                      · subst hf3
                        simp only [isHolTm, Bool.and_eq_true] at ht
                        simp [hoSubst, hoSubstList, combT, ex, flds, sym,
                          Term.instantiateAt, Term.Fields.instantiateAt,
                          toLFTm_hoInstMap hu hulc d a ht.1, toLFTm_hoInstMap hu hulc d b ht.2]
                      · by_cases hf4 : f = "abs"
                        · subst hf4
                          cases b with
                          | lam body =>
                              simp only [isHolTm, Bool.and_eq_true] at ht
                              have hty := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega)
                                (isHolTy_props ht.1).1
                              have hts := isHolTy_supported_any ht.1 d
                              simp [hoSubst, hoSubstList, hty, hoUpS_hoInstMap hulc, bnd,
                                Term.instantiateAt, Term.Fields.instantiateAt,
                                instantiateAt_of_supportedAt d (toLFTm u) (toLFTy a) hts,
                                toLFTm_hoInstMap hu hulc (d + 1) body ht.2]
                          | _ => simp [isHolTm] at ht
                        · simp [isHolTm, hf1, hf2, hf3, hf4] at ht
              | cons _ _ => simp [isHolTm] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .lam _, ht => by simp [isHolTm] at ht

theorem toLFTm_open_beta {u b : TTerm} (hu : isHolTm u = true)
    (hulc : locallyClosed 0 u = true) (hb : isHolTm b = true) :
    toLFTm (hoSubst (hoBetaMap 0 [u]) b) = openT (toLFTm b) (toLFTm u) := by
  rw [← hoInstMap_zero u]
  exact toLFTm_hoInstMap hu hulc 0 b hb

mutual
theorem toLFTy_hoInstMap {u : TTerm} (hu : isOpenHolTy u = true)
    (hulc : locallyClosed 0 u = true) (husup : Term.supportedAt 0 (toLFTy u) = true) :
    ∀ (d : Nat) (t : TTerm), isOpenHolTy t = true →
      toLFTy (hoSubst (hoInstMap d u) t) = Term.instantiateAt d (toLFTy u) (toLFTy t)
  | d, .bvar i, _ => by
      have hlift : Term.lift 0 d (toLFTy u) = toLFTy u :=
        lift_of_closed (closed_of_supportedAt_zero husup) d
      simp only [hoSubst, hoInstMap, toLFTy, Term.instantiateAt, hlift]
      split
      · rfl
      · split <;> rfl
  | d, .app f args, ht => by
      cases args with
      | nil => simp [isOpenHolTy] at ht
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "tyvar"
              · subst hf1
                simp only [isOpenHolTy] at ht
                have hn := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht
                simp [hoSubst, hoSubstList, hn, toLFTy, tyvarT, ex, flds, sym, str,
                  Term.instantiateAt, Term.Fields.instantiateAt]
              · by_cases hf2 : f = "fv"
                · subst hf2
                  cases a with
                  | app g gargs =>
                      cases gargs with
                      | cons b grest =>
                          cases grest with
                          | nil =>
                              by_cases hg : g = "lv"
                              · subst hg
                                cases b with
                                | name _ =>
                                    simp [hoSubst, hoSubstList, toLFTy, fvar, flds,
                                      Term.instantiateAt, Term.Fields.instantiateAt]
                                | _ => simp [isOpenHolTy] at ht
                              · simp [isOpenHolTy, hg] at ht
                          | cons _ _ => simp [isOpenHolTy] at ht
                      | nil => simp [isOpenHolTy] at ht
                  | _ => simp [isOpenHolTy] at ht
                · simp [isOpenHolTy] at ht
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isOpenHolTy, Bool.and_eq_true] at ht
                    have hop := hoSubst_of_locallyClosed (S := hoInstMap d u) 0 a (by omega) ht.1
                    obtain ⟨ks, hks, hks'⟩ := toLFTySpine_hoInstMap hu hulc husup d b ht.2
                    simp only [hoSubst, hoSubstList, hop, toLFTy, hks, hks', tyappT, ex, flds,
                      sym, str, Term.instantiateAt, Term.Fields.instantiateAt]
                    congr 1; congr 1; congr 1
                    have hmap : ∀ xs : List Tm,
                        flds (xs.map (Term.instantiateAt d (toLFTy u))) =
                          Term.Fields.instantiateAt d (toLFTy u) (flds xs) := by
                      intro xs; induction xs with
                      | nil => rfl
                      | cons x xs ih => simp [flds, Term.Fields.instantiateAt, ih]
                    exact hmap ks
                  · simp [isOpenHolTy] at ht
              | cons _ _ => simp [isOpenHolTy] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .lam _, ht => by simp [isOpenHolTy] at ht

theorem toLFTySpine_hoInstMap {u : TTerm} (hu : isOpenHolTy u = true)
    (hulc : locallyClosed 0 u = true) (husup : Term.supportedAt 0 (toLFTy u) = true) :
    ∀ (d : Nat) (t : TTerm), isOpenHolTySpine t = true →
      ∃ ks, toLFTySpine t = some ks ∧
        toLFTySpine (hoSubst (hoInstMap d u) t) =
          some (ks.map (Term.instantiateAt d (toLFTy u)))
  | d, .app f args, ht => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; exact ⟨[], rfl, rfl⟩
          · simp [isOpenHolTySpine] at ht
      | cons a rest =>
          cases rest with
          | nil => simp [isOpenHolTySpine] at ht
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isOpenHolTySpine, Bool.and_eq_true] at ht
                    obtain ⟨ks, hks, hks'⟩ := toLFTySpine_hoInstMap hu hulc husup d r ht.2
                    refine ⟨toLFTy a :: ks, by simp [toLFTySpine, hks], ?_⟩
                    simp [hoSubst, hoSubstList, toLFTySpine, hks',
                      toLFTy_hoInstMap hu hulc husup d a ht.1]
                  · simp [isOpenHolTySpine] at ht
              | cons _ _ => simp [isOpenHolTySpine] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .bvar _, ht | _, .lam _, ht => by
      simp [isOpenHolTySpine] at ht
end

theorem toLFSch_hoInstMap {u : TTerm} (hu : isOpenHolTy u = true)
    (hulc : locallyClosed 0 u = true) (husup : Term.supportedAt 0 (toLFTy u) = true) :
    ∀ (d : Nat) (t : TTerm), isHolSch t = true →
      toLFSch (hoSubst (hoInstMap d u) t) = Term.instantiateAt d (toLFTy u) (toLFSch t)
  | d, .app f args, ht => by
      cases args with
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "sch-body"
              · subst hf1
                simp [hoSubst, hoSubstList, toLFSch, ex, flds, sym,
                  Term.instantiateAt, Term.Fields.instantiateAt,
                  toLFTy_hoInstMap hu hulc husup d a ht]
              · by_cases hf2 : f = "sch-lam"
                · subst hf2
                  cases a with
                  | lam b =>
                      simp [hoSubst, hoSubstList, hoUpS_hoInstMap hulc, toLFSch, bnd, sym,
                        Term.instantiateAt, Term.Fields.instantiateAt,
                        toLFSch_hoInstMap hu hulc husup (d + 1) b ht]
                  | _ => simp [isHolSch] at ht
                · simp [isHolSch, hf1, hf2] at ht
          | cons _ _ => simp [isHolSch] at ht
      | nil => simp [isHolSch] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .bvar _, ht | _, .lam _, ht => by
      simp [isHolSch] at ht

theorem lift_fvar (k d : Nat) : Term.lift 0 d (fvar k) = fvar k := rfl

private theorem fvsFields_not_mem_of_node {k : Nat} {h : Head} {fs : Fields Head}
    (hk : k ∉ fvsOf (.node h fs)) : k ∉ fvsFields fs := by
  cases h with
  | fv m => simp only [fvsOf, List.mem_cons, not_or] at hk; exact hk.2
  | sym _ | num _ | str _ | expr | bind => exact hk

mutual
theorem abstractAt_instantiateAt_fvar (k : Nat) : ∀ (d : Nat) (t : Tm),
    k ∉ fvsOf t → abstractAt (fvar k) d (Term.instantiateAt d (fvar k) t) = t
  | d, .idx i, _ => by
      simp only [Term.instantiateAt, lift_fvar]
      by_cases h1 : i < d
      · simp only [h1, ↓reduceIte, abstractAt, lift_fvar]
        have hne : fvar k ≠ .idx i := by simp [fvar]
        simp [hne]
      · by_cases h2 : i = d
        · subst h2
          simp [fvar, flds, abstractAt, Term.lift, Term.Fields.lift]
        · have hlt : ¬ (i - 1 < d) := by omega
          have heq : i - 1 + 1 = i := by omega
          simp only [h1, h2, ↓reduceIte, abstractAt, lift_fvar]
          have hne : fvar k ≠ .idx (i - 1) := by simp [fvar]
          simp [hne, hlt, heq]
  | d, .node h fs, hkf => by
      have hne : fvar k ≠ .node h (Term.Fields.instantiateAt d (fvar k) fs) := by
        intro heq
        cases h with
        | fv m =>
            simp only [fvar, Term.node.injEq, Head.fv.injEq] at heq
            exact hkf (by rw [heq.1]; simp [fvsOf])
        | sym _ | num _ | str _ | expr | bind => simp [fvar] at heq
      simp only [Term.instantiateAt, abstractAt, lift_fvar, hne, ↓reduceIte]
      congr 1
      exact abstractFields_instantiateAt_fvar k d fs (fvsFields_not_mem_of_node hkf)

theorem abstractFields_instantiateAt_fvar (k : Nat) : ∀ (d : Nat) (fs : Fields Head),
    k ∉ fvsFields fs →
      abstractFields (fvar k) d (Term.Fields.instantiateAt d (fvar k) fs) = fs
  | _, .nil, _ => rfl
  | d, .cons e t rest, hkf => by
      simp only [fvsFields, List.mem_append, not_or] at hkf
      simp [Term.Fields.instantiateAt, abstractFields,
        abstractAt_instantiateAt_fvar k (d + e) t hkf.1,
        abstractFields_instantiateAt_fvar k d rest hkf.2]
end

theorem eq_of_instantiateAt_fvar_fresh {k d : Nat} {a b : Tm}
    (ha : k ∉ fvsOf a) (hb : k ∉ fvsOf b)
    (heq : Term.instantiateAt d (fvar k) a = Term.instantiateAt d (fvar k) b) : a = b := by
  have := congrArg (abstractAt (fvar k) d) heq
  rwa [abstractAt_instantiateAt_fvar k d a ha, abstractAt_instantiateAt_fvar k d b hb] at this

theorem lookupAt_closed {s : List (Tm × Tm)}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true)
    (d : Nat) (t : Tm) : lookupAt s d t = lookupAt s 0 t := by
  induction s with
  | nil => rfl
  | cons p rest ih =>
      have hp := hs p List.mem_cons_self
      have h1d : Term.lift 0 d p.1 = p.1 := lift_of_closed (closed_of_supportedAt_zero hp.1) d
      have h10 : Term.lift 0 0 p.1 = p.1 := lift_of_closed (closed_of_supportedAt_zero hp.1) 0
      have h2d : Term.lift 0 d p.2 = p.2 := lift_of_closed (closed_of_supportedAt_zero hp.2) d
      have h20 : Term.lift 0 0 p.2 = p.2 := lift_of_closed (closed_of_supportedAt_zero hp.2) 0
      simp only [lookupAt, List.find?_cons, h1d, h10]
      by_cases h : p.1 = t
      · simp [h, h2d, h20]
      · simp only [h, decide_false]
        exact ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))

theorem lookupAt_fvar_none {s : List (Tm × Tm)} {k : Nat}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ k ∉ fvsOf p.1) (d : Nat) :
    lookupAt s d (fvar k) = none := by
  induction s with
  | nil => rfl
  | cons p rest ih =>
      have hp := hs p List.mem_cons_self
      have h1d : Term.lift 0 d p.1 = p.1 := lift_of_closed (closed_of_supportedAt_zero hp.1) d
      have hne : p.1 ≠ fvar k := fun he => hp.2 (by rw [he]; simp [fvar, fvsOf])
      simp only [lookupAt, List.find?_cons, h1d, hne, decide_false]
      exact ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))

theorem lookupAt_idx_none {s : List (Tm × Tm)}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true) (d i : Nat) :
    lookupAt s d (.idx i) = none := by
  induction s with
  | nil => rfl
  | cons p rest ih =>
      have hp := hs p List.mem_cons_self
      have h1d : Term.lift 0 d p.1 = p.1 := lift_of_closed (closed_of_supportedAt_zero hp) d
      have hne : p.1 ≠ .idx i := by
        intro he; rw [he] at hp; simp [Term.supportedAt] at hp
      simp only [lookupAt, List.find?_cons, h1d, hne, decide_false]
      exact ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))

private theorem lookupAt_instantiateAt_fvar_eq {s : List (Tm × Tm)} {k : Nat}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true ∧ k ∉ fvsOf p.1)
    {d : Nat} {t : Tm} (ht : k ∉ fvsOf t) :
    lookupAt s d (Term.instantiateAt d (fvar k) t) = lookupAt s (d + 1) t := by
  have hcl : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true :=
    fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩
  rw [lookupAt_closed hcl d, lookupAt_closed hcl (d + 1)]
  induction s with
  | nil => rfl
  | cons p rest ih =>
      have hp := hs p List.mem_cons_self
      have h10 : Term.lift 0 0 p.1 = p.1 := lift_of_closed (closed_of_supportedAt_zero hp.1) 0
      have h20 : Term.lift 0 0 p.2 = p.2 := lift_of_closed (closed_of_supportedAt_zero hp.2.1) 0
      have hpsup : Term.supportedAt d p.1 = true := by
        rw [supportedAt_iff] at hp ⊢
        intro i hi; exact Nat.lt_of_lt_of_le (hp.1 i hi) (Nat.zero_le d)
      have hiff : p.1 = Term.instantiateAt d (fvar k) t ↔ p.1 = t := by
        constructor
        · intro he
          have he' : Term.instantiateAt d (fvar k) p.1 = Term.instantiateAt d (fvar k) t := by
            rwa [instantiateAt_of_supportedAt d (fvar k) p.1 hpsup]
          exact eq_of_instantiateAt_fvar_fresh hp.2.2 ht he'
        · intro he; subst he
          exact (instantiateAt_of_supportedAt d (fvar k) p.1 hpsup).symm
      simp only [lookupAt, List.find?_cons, h10]
      by_cases h : p.1 = t
      · have h' : p.1 = Term.instantiateAt d (fvar k) t := hiff.mpr h
        rw [decide_eq_true h, decide_eq_true h']
      · have h' : p.1 ≠ Term.instantiateAt d (fvar k) t := fun x => h (hiff.mp x)
        simp only [h, h', decide_false]
        exact ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
          (fun q hq => hcl q (List.mem_cons_of_mem _ hq))

mutual
/-- `substAt` commutes with opening at a fresh name `fvar k` disjoint from all keys and from `t`. -/
theorem substAt_instantiateAt_fvar {s : List (Tm × Tm)} {k : Nat}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true ∧ k ∉ fvsOf p.1) :
    ∀ (d : Nat) (t : Tm), k ∉ fvsOf t →
      substAt s d (Term.instantiateAt d (fvar k) t) =
        Term.instantiateAt d (fvar k) (substAt s (d + 1) t)
  | d, .idx i, _ => by
      have hnone := lookupAt_idx_none (fun p hp => (hs p hp).1) (d + 1) i
      simp only [substAt, hnone, Option.getD_none, Term.instantiateAt, lift_fvar]
      by_cases h1 : i < d
      · simp [h1, substAt, lookupAt_idx_none (fun p hp => (hs p hp).1)]
      · by_cases h2 : i = d
        · subst h2
          have hfn : lookupAt s i (fvar k) = none :=
            lookupAt_fvar_none (fun p hp => ⟨(hs p hp).1, (hs p hp).2.2⟩) i
          simp only [h1, ↓reduceIte]
          change (match lookupAt s i (fvar k) with | some v => v | none => fvar k) = fvar k
          rw [hfn]
        · simp [h1, h2, substAt, lookupAt_idx_none (fun p hp => (hs p hp).1)]
  | d, .node h fs, hkf => by
      have hlook := lookupAt_instantiateAt_fvar_eq hs (d := d) (t := .node h fs) hkf
      simp only [Term.instantiateAt, substAt] at hlook ⊢
      rw [hlook]
      cases hres : lookupAt s (d + 1) (.node h fs) with
      | some v =>
          simp only [lookupAt, Option.map_eq_some_iff] at hres
          obtain ⟨p, hpfind, rfl⟩ := hres
          have hpmem := List.mem_of_find?_eq_some hpfind
          have hpsup : Term.supportedAt 0 p.2 = true := (hs p hpmem).2.1
          have hlift : Term.lift 0 (d + 1) p.2 = p.2 :=
            lift_of_closed (closed_of_supportedAt_zero hpsup) (d + 1)
          have hsupd : Term.supportedAt d p.2 = true := by
            rw [supportedAt_iff] at hpsup ⊢
            intro i hi; exact Nat.lt_of_lt_of_le (hpsup i hi) (Nat.zero_le d)
          rw [hlift, instantiateAt_of_supportedAt d (fvar k) p.2 hsupd]
      | none =>
          dsimp only
          simp only [Term.instantiateAt]
          congr 1
          exact substFields_instantiateAt_fvar hs d fs (fvsFields_not_mem_of_node hkf)

theorem substFields_instantiateAt_fvar {s : List (Tm × Tm)} {k : Nat}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true ∧ k ∉ fvsOf p.1) :
    ∀ (d : Nat) (fs : Fields Head), k ∉ fvsFields fs →
      substFields s d (Term.Fields.instantiateAt d (fvar k) fs) =
        Term.Fields.instantiateAt d (fvar k) (substFields s (d + 1) fs)
  | _, .nil, _ => rfl
  | d, .cons e t rest, hkf => by
      simp only [fvsFields, List.mem_append, not_or] at hkf
      simp only [Term.Fields.instantiateAt, substFields, Nat.add_right_comm]
      rw [substAt_instantiateAt_fvar hs (d + e) t hkf.1,
        substFields_instantiateAt_fvar hs d rest hkf.2]
end

mutual
/-- Replacing a closed key `v` with a fresh name `fvar k` and then abstracting `fvar k` equals
    directly abstracting `v`. Used for both `abstract/def` and `mk-sch/cons`. -/
theorem abstractAt_substAt_single_fvar {v : Tm} {k : Nat}
    (hv : Term.supportedAt 0 v = true) :
    ∀ (d : Nat) (t : Tm), k ∉ fvsOf t →
      abstractAt (fvar k) d (substAt [(v, fvar k)] d t) = abstractAt v d t
  | d, .idx i, _ => by
      have hvd : Term.lift 0 d v = v := lift_of_closed (closed_of_supportedAt_zero hv) d
      have hne : v ≠ .idx i := fun he => by rw [he] at hv; simp [Term.supportedAt] at hv
      have hne' : fvar k ≠ .idx i := by simp [fvar]
      simp [substAt, lookupAt, hvd, hne, abstractAt, lift_fvar, hne']
  | d, .node h fs, hkf => by
      have hvd : Term.lift 0 d v = v := lift_of_closed (closed_of_supportedAt_zero hv) d
      by_cases hveq : v = .node h fs
      · have hsub : substAt [(v, fvar k)] d (Term.node h fs) = fvar k := by
          unfold substAt lookupAt
          simp only [List.find?_cons]
          rw [hvd, decide_eq_true hveq]
          simp [lift_fvar]
        rw [hsub]
        have h1 : abstractAt (fvar k) d (fvar k) = .idx d := by
          simp [fvar, flds, abstractAt, Term.lift, Term.Fields.lift]
        have h2 : abstractAt v d (Term.node h fs) = .idx d := by
          unfold abstractAt
          rw [hvd, ite_eq_left hveq]
        rw [h1, h2]
      · have hne : fvar k ≠ .node h (substFields [(v, fvar k)] d fs) := by
          intro heq
          cases h with
          | fv m =>
              simp only [fvar, Term.node.injEq, Head.fv.injEq] at heq
              exact hkf (by rw [heq.1]; simp [fvsOf])
          | sym _ | num _ | str _ | expr | bind => simp [fvar] at heq
        simp only [substAt, lookupAt, List.find?_cons, hvd, hveq, decide_false, List.find?_nil,
          Option.map_none, abstractAt, lift_fvar, hne, ↓reduceIte]
        congr 1
        exact abstractFields_substAt_single_fvar hv d fs (fvsFields_not_mem_of_node hkf)

theorem abstractFields_substAt_single_fvar {v : Tm} {k : Nat}
    (hv : Term.supportedAt 0 v = true) :
    ∀ (d : Nat) (fs : Fields Head), k ∉ fvsFields fs →
      abstractFields (fvar k) d (substFields [(v, fvar k)] d fs) = abstractFields v d fs
  | _, .nil, _ => rfl
  | d, .cons e t rest, hkf => by
      simp only [fvsFields, List.mem_append, not_or] at hkf
      simp [substFields, abstractFields,
        abstractAt_substAt_single_fvar hv (d + e) t hkf.1,
        abstractFields_substAt_single_fvar hv d rest hkf.2]
end

mutual
theorem occursAt_of_instantiateAt_fvar {v : Tm} {k : Nat}
    (hv : Term.supportedAt 0 v = true) :
    ∀ (d : Nat) (t : Tm),
      occursAt v d (Term.instantiateAt d (fvar k) t) = false → occursAt v (d + 1) t = false
  | d, .idx i, _ => by
      have hvd : Term.lift 0 (d + 1) v = v := lift_of_closed (closed_of_supportedAt_zero hv) (d + 1)
      have hne : v ≠ .idx i := fun he => by rw [he] at hv; simp [Term.supportedAt] at hv
      simp [occursAt, hvd, hne]
  | d, .node h fs, hocc => by
      have hvd : Term.lift 0 d v = v := lift_of_closed (closed_of_supportedAt_zero hv) d
      have hvd1 : Term.lift 0 (d + 1) v = v := lift_of_closed (closed_of_supportedAt_zero hv) (d + 1)
      simp only [Term.instantiateAt, occursAt, hvd, hvd1, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hocc ⊢
      constructor
      · intro heq
        have hsupd : Term.supportedAt d (.node h fs) = true := by
          rw [← heq, supportedAt_iff]
          rw [supportedAt_iff] at hv
          intro i hi; exact Nat.lt_of_lt_of_le (hv i hi) (Nat.zero_le d)
        exact hocc.1 (heq.trans (instantiateAt_of_supportedAt d (fvar k) (.node h fs) hsupd).symm)
      · exact occursFields_of_instantiateAt_fvar hv d fs hocc.2

theorem occursFields_of_instantiateAt_fvar {v : Tm} {k : Nat}
    (hv : Term.supportedAt 0 v = true) :
    ∀ (d : Nat) (fs : Fields Head),
      occursFields v d (Term.Fields.instantiateAt d (fvar k) fs) = false →
        occursFields v (d + 1) fs = false
  | _, .nil, _ => rfl
  | d, .cons e t rest, hocc => by
      simp only [Term.Fields.instantiateAt, occursFields, Bool.or_eq_false_iff,
        Nat.add_right_comm] at hocc ⊢
      exact ⟨occursAt_of_instantiateAt_fvar hv (d + e) t hocc.1,
        occursFields_of_instantiateAt_fvar hv d rest hocc.2⟩
end

theorem fvsOf_varT {n : String} {ty : Tm} (hty : fvsOf ty = []) : fvsOf (varT n ty) = [] := by
  simp [varT, ex, flds, sym, str, fvsOf, fvsFields, hty]

theorem fvsOf_tyvarT (n : String) : fvsOf (tyvarT n) = [] := by
  simp [tyvarT, ex, flds, sym, str, fvsOf, fvsFields]

theorem supportedAt_varT {n : String} {ty : Tm} (hty : Term.supportedAt 0 ty = true) :
    Term.supportedAt 0 (varT n ty) = true := by
  simp [varT, ex, flds, sym, str, Term.supportedAt, Term.Fields.supportedAt, hty]

theorem supportedAt_tyvarT (n : String) : Term.supportedAt 0 (tyvarT n) = true := by
  simp [tyvarT, ex, flds, sym, str, Term.supportedAt, Term.Fields.supportedAt]

/-! ### Disjointness: term variables (`hol:var`) never occur inside HOL types -/

mutual
theorem toLFTy_noVar (vn : String) (vty : Tm) (hvty : Term.supportedAt 0 vty = true) :
    ∀ {t : TTerm} (d : Nat), isHolTy t = true → occursAt (varT vn vty) d (toLFTy t) = false
  | .app f args, d, h => by
      cases args with
      | nil => simp [isHolTy] at h
      | cons n rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "tyvar"
              · subst hf
                have hlift : Term.lift 0 d (varT vn vty) = varT vn vty :=
                  lift_of_closed (closed_of_supportedAt_zero (supportedAt_varT hvty)) d
                simp only [toLFTy, tyvarT, ex, flds, sym, str, occursAt, occursFields, hlift,
                  Nat.add_zero, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                refine ⟨by simp [varT, ex, flds, sym], by simp [varT, ex, flds, sym],
                  by simp [varT, ex, flds, sym]⟩
              · simp [isHolTy] at h
          | cons as rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isHolTy, Bool.and_eq_true] at h
                    have hlift : Term.lift 0 d (varT vn vty) = varT vn vty :=
                      lift_of_closed (closed_of_supportedAt_zero (supportedAt_varT hvty)) d
                    obtain ⟨ks, hks, hocc⟩ := toLFTySpine_noVar vn vty hvty d h.2
                    simp only [toLFTy, hks, tyappT, ex, flds, sym, str, occursAt, occursFields,
                      hlift, Nat.add_zero, hocc, Bool.or_false, Bool.or_eq_false_iff,
                      decide_eq_false_iff_not]
                    refine ⟨by simp [varT, ex, flds, sym], by simp [varT, ex, flds, sym],
                      by simp [varT, ex, flds, sym]⟩
                  · simp [isHolTy] at h
              | cons _ _ => simp [isHolTy] at h
  | .code _, _, h | .str _, _, h | .name _, _, h | .var _, _, h
  | .loc _, _, h | .fresh _, _, h | .bvar _, _, h | .lam _, _, h => by simp [isHolTy] at h

theorem toLFTySpine_noVar (vn : String) (vty : Tm) (hvty : Term.supportedAt 0 vty = true) :
    ∀ {t : TTerm} (d : Nat), isHolTySpine t = true →
      ∃ ks, toLFTySpine t = some ks ∧ occursFields (varT vn vty) d (flds ks) = false
  | .app f args, d, h => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; exact ⟨[], rfl, rfl⟩
          · simp [isHolTySpine] at h
      | cons a rest =>
          cases rest with
          | nil => simp [isHolTySpine] at h
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isHolTySpine, Bool.and_eq_true] at h
                    obtain ⟨ks, hks, hocc⟩ := toLFTySpine_noVar vn vty hvty d h.2
                    refine ⟨toLFTy a :: ks, by simp [toLFTySpine, hks], ?_⟩
                    simp [flds, occursFields, toLFTy_noVar vn vty hvty d h.1, hocc]
                  · simp [isHolTySpine] at h
              | cons _ _ => simp [isHolTySpine] at h
  | .code _, _, h | .str _, _, h | .name _, _, h | .var _, _, h
  | .loc _, _, h | .fresh _, _, h | .bvar _, _, h | .lam _, _, h => by simp [isHolTySpine] at h
end

mutual
theorem substAt_noop_of_not_occurs {s : List (Tm × Tm)} :
    ∀ (d : Nat) (t : Tm), (∀ p ∈ s, occursAt p.1 d t = false) → substAt s d t = t
  | d, .idx i, h => by
      have hnone : lookupAt s d (.idx i) = none := by
        induction s with
        | nil => rfl
        | cons p rest ih =>
            have hp := h p List.mem_cons_self
            simp only [occursAt, decide_eq_false_iff_not] at hp
            simp only [lookupAt, List.find?_cons, hp, decide_false]
            exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp [substAt, hnone]
  | d, .node hd fs, h => by
      have hnone : lookupAt s d (.node hd fs) = none := by
        induction s with
        | nil => rfl
        | cons p rest ih =>
            have hp := h p List.mem_cons_self
            simp only [occursAt, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hp
            simp only [lookupAt, List.find?_cons, hp.1, decide_false]
            exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [substAt, hnone]
      congr 1
      exact substFields_noop_of_not_occurs d fs (fun p hp => by
        have := h p hp
        simp only [occursAt, Bool.or_eq_false_iff] at this
        exact this.2)

theorem substFields_noop_of_not_occurs {s : List (Tm × Tm)} :
    ∀ (d : Nat) (fs : Fields Head),
      (∀ p ∈ s, occursFields p.1 d fs = false) → substFields s d fs = fs
  | _, .nil, _ => rfl
  | d, .cons e t rest, h => by
      simp only [substFields]
      rw [substAt_noop_of_not_occurs (d + e) t (fun p hp => (Bool.or_eq_false_iff.mp (h p hp)).1),
        substFields_noop_of_not_occurs d rest (fun p hp => (Bool.or_eq_false_iff.mp (h p hp)).2)]
end

theorem substT_noop_on_ty {s : List (Tm × Tm)} {ty : TTerm}
    (hs : ∀ p ∈ s, ∃ vn vty, p.1 = varT vn vty ∧ Term.supportedAt 0 vty = true)
    (hty : isHolTy ty = true) : substT s (toLFTy ty) = toLFTy ty := by
  apply substAt_noop_of_not_occurs 0 (toLFTy ty)
  intro p hp
  obtain ⟨vn, vty, hkey, hsup⟩ := hs p hp
  rw [hkey]
  exact toLFTy_noVar vn vty hsup 0 hty

theorem substT_noop_on_sym {s : List (Tm × Tm)} (name : String)
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ p.1 ≠ sym name) :
    substT s (sym name) = sym name := by
  apply substAt_noop_of_not_occurs 0 (sym name)
  intro p hp
  have hlift := lift_of_closed (closed_of_supportedAt_zero (hs p hp).1) 0
  have hne : p.1 ≠ Term.node (.sym name) .nil := (hs p hp).2
  simp [sym, occursAt, occursFields, hlift, hne]

theorem substT_noop_on_str {s : List (Tm × Tm)} (val : String)
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ p.1 ≠ str val) :
    substT s (str val) = str val := by
  apply substAt_noop_of_not_occurs 0 (str val)
  intro p hp
  have hlift := lift_of_closed (closed_of_supportedAt_zero (hs p hp).1) 0
  have hne : p.1 ≠ Term.node (.str val) .nil := (hs p hp).2
  simp [str, occursAt, occursFields, hlift, hne]

theorem substFields_flds_map (s : List (Tm × Tm)) (d : Nat) : ∀ xs : List Tm,
    substFields s d (flds xs) = flds (xs.map (substAt s d))
  | [] => rfl
  | x :: xs => by simp [flds, substFields, substFields_flds_map s d xs]

/-! ## `LogicalFramework` set, list, and pair bridge lemmas -/

theorem fieldsAtZero_flds : ∀ xs : List Tm, fieldsAtZero (flds xs) = some xs
  | [] => rfl
  | x :: xs => by simp [flds, fieldsAtZero, fieldsAtZero_flds xs]

theorem setMembers_setT' (xs : List Tm) : setMembers (setT xs) = some xs := by
  simp [setMembers, setT, ex, flds, sym, fieldsAtZero_flds]

theorem listElems_ex (xs : List Tm) : listElems (ex xs) = some xs := by
  simp [listElems, ex, fieldsAtZero_flds]

theorem singletonOfOk_setT_one (x : Tm) : singletonOfOk (setT [x]) x = true := by
  simp [singletonOfOk]

theorem unionOfOk_setT {us gs ds : List Tm}
    (h : ∀ m, m ∈ us ↔ m ∈ gs ∨ m ∈ ds) :
    unionOfOk (setT us) (setT gs) (setT ds) = true := by
  simp only [unionOfOk, setMembers_setT', Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨fun m hm => (h m).mp hm, fun m hm => (h m).mpr (Or.inl hm)⟩,
    fun m hm => (h m).mpr (Or.inr hm)⟩

theorem removeOfOk_setT {rs gs : List Tm} {x : Tm}
    (h : ∀ m, m ∈ rs ↔ m ∈ gs ∧ m ≠ x) :
    removeOfOk (setT rs) x (setT gs) = true := by
  simp only [removeOfOk, setMembers_setT', Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨fun m hm => (h m).mp hm, fun m hm => ?_⟩
  by_cases hmx : m = x
  · exact Or.inl hmx
  · exact Or.inr ((h m).mpr ⟨hm, hmx⟩)

private theorem decodePairs_fields : ∀ ps : List (Tm × Tm),
    (fieldsToList (flds (ps.map fun p => ex [p.1, p.2]))).mapM
      (fun (d, t) => if d = 0 then pairOf t else none) = some ps
  | [] => rfl
  | (k, v) :: rest => by
      have ih := decodePairs_fields rest
      simp only [List.map_cons, flds, fieldsToList, List.mapM_cons, ↓reduceIte,
        Option.bind_eq_bind, Option.pure_def]
      rw [show pairOf (ex [k, v]) = some (k, v) from rfl]
      simp [ih]

theorem decodePairs_ex_pairs (ps : List (Tm × Tm)) :
    decodePairs (ex (ps.map fun p => ex [p.1, p.2])) = some ps :=
  decodePairs_fields ps

theorem imageOfOk_setT {hs hs' : List Tm} {pairs : List (Tm × Tm)}
    (hpairs : ∀ p ∈ pairs, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true)
    (hhs : ∀ m ∈ hs, Term.supportedAt 0 m = true)
    (hmem : ∀ m, m ∈ hs' ↔ m ∈ hs.map (substT pairs)) :
    imageOfOk (setT hs') (ex (pairs.map fun p => ex [p.1, p.2])) (setT hs) = true := by
  simp only [imageOfOk, setMembers_setT', decodePairs_ex_pairs, pairsClosed,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨hpairs, hhs⟩, ⟨fun m hm => (hmem m).mpr hm, fun m hm => (hmem m).mp hm⟩⟩

private theorem occursFields_flds_false {v : Tm} : ∀ {gs : List Tm},
    (∀ g ∈ gs, occursIn v g = false) → occursFields v 0 (flds gs) = false
  | [], _ => rfl
  | g :: rest, hgs => by
      simp only [flds, occursFields, Nat.add_zero, Bool.or_eq_false_iff]
      exact ⟨hgs g List.mem_cons_self,
        occursFields_flds_false (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩

theorem absentOk_setT {v : Tm} {gs : List Tm}
    (hv : Term.supportedAt 0 v = true)
    (hnsym : v ≠ sym "set")
    (hnset : v ≠ setT gs)
    (hgs : ∀ g ∈ gs, occursIn v g = false) :
    absentOk v (setT gs) = true := by
  have hlift : Term.lift 0 0 v = v := lift_of_closed (closed_of_supportedAt_zero hv) 0
  simp only [absentOk, Bool.not_eq_true', occursIn, setT, ex, flds, sym, occursAt, occursFields,
    hlift, Nat.add_zero, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨hnset, ⟨hnsym, trivial⟩, occursFields_flds_false hgs⟩

mutual
/-- `substAt` preserves local closedness when all keys and values are closed. -/
theorem substAt_supportedAt {s : List (Tm × Tm)}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true) :
    ∀ (d : Nat) (t : Tm), Term.supportedAt d t = true → Term.supportedAt d (substAt s d t) = true
  | d, .idx i, ht => by
      simp [substAt, lookupAt_idx_none (fun p hp => (hs p hp).1), ht]
  | d, .node h fs, ht => by
      simp only [substAt]
      cases hres : lookupAt s d (.node h fs) with
      | some v =>
          simp only [lookupAt, Option.map_eq_some_iff] at hres
          obtain ⟨p, hpf, rfl⟩ := hres
          have hps := (hs p (List.mem_of_find?_eq_some hpf)).2
          rw [lift_of_closed (closed_of_supportedAt_zero hps) d, supportedAt_iff]
          rw [supportedAt_iff] at hps
          intro i hi; exact Nat.lt_of_lt_of_le (hps i hi) (Nat.zero_le d)
      | none =>
          simp only [Term.supportedAt] at ht ⊢
          exact substFields_supportedAt hs d fs ht

theorem substFields_supportedAt {s : List (Tm × Tm)}
    (hs : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true) :
    ∀ (d : Nat) (fs : Fields Head),
      Term.Fields.supportedAt d fs = true →
        Term.Fields.supportedAt d (substFields s d fs) = true
  | _, .nil, _ => rfl
  | d, .cons e t rest, hfs => by
      simp only [Term.Fields.supportedAt, Bool.and_eq_true, substFields] at hfs ⊢
      exact ⟨substAt_supportedAt hs (d + e) t hfs.1,
        substFields_supportedAt hs d rest hfs.2⟩
end

/-! ## Local-closedness, scheme, and cofinite `PremInst` inversion helpers -/

mutual
theorem locallyClosed_hoInstMap {u : TTerm} (hu : locallyClosed 0 u = true) :
    ∀ (d : Nat) (t : TTerm),
      locallyClosed (d + 1) t = true → locallyClosed d (hoSubst (hoInstMap d u) t) = true
  | d, .bvar i, h => by
      simp only [locallyClosed, decide_eq_true_eq] at h
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < d
      · simp [h1, locallyClosed]
      · by_cases h2 : i = d
        · simp [h2, locallyClosed_mono (Nat.zero_le d) u hu]
        · omega
  | d, .lam b, h => by
      simp only [hoSubst, hoUpS_hoInstMap hu, locallyClosed] at h ⊢
      exact locallyClosed_hoInstMap hu (d + 1) b h
  | d, .app _ args, h => locallyClosedList_hoInstMap hu d args h
  | _, .code _, h | _, .str _, h | _, .name _, h | _, .var _, h
  | _, .loc _, h | _, .fresh _, h => h

theorem locallyClosedList_hoInstMap {u : TTerm} (hu : locallyClosed 0 u = true) :
    ∀ (d : Nat) (ts : List TTerm),
      locallyClosedList (d + 1) ts = true →
        locallyClosedList d (hoSubstList (hoInstMap d u) ts) = true
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true, hoSubstList] at h ⊢
      exact ⟨locallyClosed_hoInstMap hu d t h.1, locallyClosedList_hoInstMap hu d ts h.2⟩
end

mutual
theorem locallyClosed_of_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    locallyClosed d (hoSubst (hoInstMap d (freshAtom k)) t) = true →
    locallyClosed (d + 1) t = true
  | d, .bvar i, h => by
      simp only [hoSubst, hoInstMap] at h
      simp only [locallyClosed, decide_eq_true_eq]
      by_cases h1 : i < d
      · omega
      · by_cases h2 : i = d
        · omega
        · simp only [h1, h2, ↓reduceIte, locallyClosed, decide_eq_true_eq] at h; omega
  | d, .lam b, h => by
      simp only [hoSubst, hoUpS_hoInstMap (show locallyClosed 0 (freshAtom k) = true from rfl),
        locallyClosed] at h ⊢
      exact locallyClosed_of_open_fresh (d + 1) b h
  | d, .app _ args, h => locallyClosedList_of_open_fresh d args h
  | _, .code _, _ | _, .str _, _ | _, .name _, _ | _, .var _, _
  | _, .loc _, _ | _, .fresh _, _ => rfl

theorem locallyClosedList_of_open_fresh {k : Nat} : ∀ (d : Nat) (ts : List TTerm),
    locallyClosedList d (hoSubstList (hoInstMap d (freshAtom k)) ts) = true →
    locallyClosedList (d + 1) ts = true
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [hoSubstList, locallyClosedList, Bool.and_eq_true] at h ⊢
      exact ⟨locallyClosed_of_open_fresh d t h.1, locallyClosedList_of_open_fresh d ts h.2⟩
end

theorem tmTagNames_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isHolTm t = true → tmTagNames (hoSubst (hoInstMap d (freshAtom k)) t) = tmTagNames t
  | d, .bvar i, _ => by
      simp only [hoSubst, hoInstMap]
      split
      · rfl
      · split <;> rfl
  | d, .app f args, ht => by
      cases args with
      | nil => simp [isHolTm] at ht
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf : f = "fv"
              · subst hf
                cases a with
                | app g gargs =>
                    cases gargs with
                    | cons b grest =>
                        cases grest with
                        | nil =>
                            by_cases hg : g = "lv"
                            · subst hg; cases b <;> simp [isHolTm, hoSubst, hoSubstList, tmTagNames] at ht ⊢
                            · simp [isHolTm, hg] at ht
                        | cons _ _ => simp [isHolTm] at ht
                    | nil => simp [isHolTm] at ht
                | _ => simp [isHolTm] at ht
              · simp [isHolTm, hf] at ht
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf1 : f = "var"
                  · subst hf1
                    simp only [isHolTm, Bool.and_eq_true] at ht
                    have ha := hoSubst_of_locallyClosed (S := hoInstMap d (freshAtom k)) 0 a (by omega) ht.1
                    have hb := hoSubst_of_locallyClosed (S := hoInstMap d (freshAtom k)) 0 b (by omega)
                      (isHolTy_props ht.2).1
                    simp [hoSubst, hoSubstList, ha, hb, tmTagNames]
                  · by_cases hf2 : f = "const"
                    · subst hf2
                      simp only [isHolTm, Bool.and_eq_true] at ht
                      have ha := hoSubst_of_locallyClosed (S := hoInstMap d (freshAtom k)) 0 a (by omega) ht.1
                      have hb := hoSubst_of_locallyClosed (S := hoInstMap d (freshAtom k)) 0 b (by omega)
                        (isHolTy_props ht.2).1
                      simp [hoSubst, hoSubstList, ha, hb, tmTagNames]
                    · by_cases hf3 : f = "comb"
                      · subst hf3
                        simp only [isHolTm, Bool.and_eq_true] at ht
                        simp [hoSubst, hoSubstList, tmTagNames,
                          tmTagNames_open_fresh d a ht.1, tmTagNames_open_fresh d b ht.2]
                      · by_cases hf4 : f = "abs"
                        · subst hf4
                          cases b with
                          | lam body =>
                              simp only [isHolTm, Bool.and_eq_true] at ht
                              have ha := hoSubst_of_locallyClosed (S := hoInstMap d (freshAtom k)) 0 a
                                (by omega) (isHolTy_props ht.1).1
                              simp [hoSubst, hoSubstList, ha,
                                hoUpS_hoInstMap (show locallyClosed 0 (freshAtom k) = true from rfl),
                                tmTagNames, tmTagNames_open_fresh (d + 1) body ht.2]
                          | _ => simp [isHolTm] at ht
                        · simp [isHolTm, hf1, hf2, hf3, hf4] at ht
              | cons _ _ => simp [isHolTm] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .lam _, ht => by simp [isHolTm] at ht

mutual
theorem tyTagNames_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isOpenHolTy t = true → tyTagNames (hoSubst (hoInstMap d (freshAtom k)) t) = tyTagNames t
  | d, .bvar i, _ => by
      simp only [hoSubst, hoInstMap]
      split
      · rfl
      · split <;> rfl
  | d, .app f args, ht => by
      cases args with
      | nil => simp [isOpenHolTy] at ht
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "tyvar"
              · subst hf1
                simp only [isOpenHolTy] at ht
                have ha := hoSubst_of_locallyClosed (S := hoInstMap d (freshAtom k)) 0 a (by omega) ht
                simp [hoSubst, hoSubstList, ha, tyTagNames]
              · by_cases hf2 : f = "fv"
                · subst hf2
                  cases a with
                  | app g gargs =>
                      cases gargs with
                      | cons b grest =>
                          cases grest with
                          | nil =>
                              by_cases hg : g = "lv"
                              · subst hg; cases b <;> simp [isOpenHolTy, hoSubst, hoSubstList, tyTagNames] at ht ⊢
                              · simp [isOpenHolTy, hg] at ht
                          | cons _ _ => simp [isOpenHolTy] at ht
                      | nil => simp [isOpenHolTy] at ht
                  | _ => simp [isOpenHolTy] at ht
                · simp [isOpenHolTy] at ht
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isOpenHolTy, Bool.and_eq_true] at ht
                    have ha := hoSubst_of_locallyClosed (S := hoInstMap d (freshAtom k)) 0 a (by omega) ht.1
                    simp [hoSubst, hoSubstList, ha, tyTagNames, tySpineTagNames_open_fresh d b ht.2]
                  · simp [isOpenHolTy] at ht
              | cons _ _ => simp [isOpenHolTy] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .lam _, ht => by simp [isOpenHolTy] at ht

theorem tySpineTagNames_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isOpenHolTySpine t = true →
      tySpineTagNames (hoSubst (hoInstMap d (freshAtom k)) t) = tySpineTagNames t
  | d, .app f args, ht => by
      cases args with
      | nil =>
          by_cases hf : f = "nil"
          · subst hf; rfl
          · simp [isOpenHolTySpine] at ht
      | cons a rest =>
          cases rest with
          | nil => simp [isOpenHolTySpine] at ht
          | cons r rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "cons"
                  · subst hf
                    simp only [isOpenHolTySpine, Bool.and_eq_true] at ht
                    simp [hoSubst, hoSubstList, tySpineTagNames,
                      tyTagNames_open_fresh d a ht.1, tySpineTagNames_open_fresh d r ht.2]
                  · simp [isOpenHolTySpine] at ht
              | cons _ _ => simp [isOpenHolTySpine] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .bvar _, ht | _, .lam _, ht => by
      simp [isOpenHolTySpine] at ht
end

theorem schTagNames_open_fresh {k : Nat} : ∀ (d : Nat) (t : TTerm),
    isHolSch t = true → schTagNames (hoSubst (hoInstMap d (freshAtom k)) t) = schTagNames t
  | d, .app f args, ht => by
      cases args with
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "sch-body"
              · subst hf1
                simp only [isHolSch] at ht
                simp [hoSubst, hoSubstList, schTagNames, tyTagNames_open_fresh d a ht]
              · by_cases hf2 : f = "sch-lam"
                · subst hf2
                  cases a with
                  | lam b =>
                      simp only [isHolSch] at ht
                      simp [hoSubst, hoSubstList,
                        hoUpS_hoInstMap (show locallyClosed 0 (freshAtom k) = true from rfl),
                        schTagNames, schTagNames_open_fresh (d + 1) b ht]
                  | _ => simp [isHolSch] at ht
                · simp [isHolSch, hf1, hf2] at ht
          | cons _ _ => simp [isHolSch] at ht
      | nil => simp [isHolSch] at ht
  | _, .code _, ht | _, .str _, ht | _, .name _, ht | _, .var _, ht
  | _, .loc _, ht | _, .fresh _, ht | _, .bvar _, ht | _, .lam _, ht => by
      simp [isHolSch] at ht

/-- Build the `LogicalFramework.Tm` encoding of `mk-sch vs T`: abstracts each type variable `a ∈ vs`
    from right to left around `(hl:sch-body T)`. -/
def mkLFSch : List TTerm → Tm → Tm
  | [], ty => ex [sym "hl:sch-body", ty]
  | a :: rest, ty => bnd (sym "hl:sch") (abstractT (tyvarT (encTag a)) (mkLFSch rest ty))

/-- Instantiate an encoded polymorphic scheme with a list of argument types. -/
def instLFSch : Tm → List Tm → Option Tm
  | .node .expr (.cons 0 (.node (.sym "hl:sch-body") .nil) (.cons 0 ty .nil)), [] => some ty
  | .node .bind (.cons 0 (.node (.sym "hl:sch") .nil) (.cons 1 body .nil)), t :: ts =>
      instLFSch (openT body t) ts
  | _, _ => none

/-- Pick a generative name `k ≥ bound` outside a finite excluded list `L`. -/
theorem exists_fresh_above (bound : Nat) (L : List Nat) : ∃ k, bound ≤ k ∧ k ∉ L := by
  have hle : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih x hx) (Nat.le_max_right _ _)
  refine ⟨Nat.max bound (L.foldr Nat.max 0 + 1), Nat.le_max_left _ _, fun hm => ?_⟩
  have h1 := hle L _ hm
  have h2 := Nat.le_max_right bound (L.foldr Nat.max 0 + 1)
  exact Nat.not_succ_le_self _ (Nat.le_trans h2 h1)

/-- Invert a single-atom `(fresh x (p args...))` premise under `RuleFileReader`'s cofinite
    `PremInst.fresh`, extracting a concrete witness name `k ≥ bound`. -/
theorem inv_fresh_atom {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound x : Nat} {τ : HOSolution} {p : String} {args : List TTerm}
    {insts : List (TCalcSpec.Theory.ScopedPrem String TTerm)} {M : TTerm → Prop}
    (hp : PremInst store famHead wild bound τ (.fresh x [.atom p args]) insts)
    (hM : ∀ q ∈ insts, TCalcSpec.Theory.PremHolds M q) :
    ∃ k, bound ≤ k ∧ M (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0))) := by
  cases hp with
  | @fresh _ _ _ _ count children opened =>
      have h0 := opened bound (Nat.le_refl _)
      generalize hl0 : List.ofFn (children bound) = l0 at h0
      cases h0 with
      | cons h0p h0r =>
          cases h0p
          cases h0r
          have hlen : count = 1 := by
            have := congrArg List.length hl0
            simpa using this
          subst hlen
          have hmem : TCalcSpec.Theory.ScopedPrem.all (fun k => children k ⟨0, by omega⟩) ∈
              List.ofFn (fun i : Fin 1 => TCalcSpec.Theory.ScopedPrem.all fun k => children k i) :=
            List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
          obtain ⟨L, hL⟩ := hM _ hmem
          obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound L
          have hk := opened k hbk
          generalize hlk : List.ofFn (children k) = lk at hk
          cases hk with
          | cons hkp hkr =>
              cases hkp
              cases hkr
              have hch : children k ⟨0, by omega⟩ =
                  .req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0))) := by
                have := congrArg (fun l => l[0]?) hlk
                simpa using this
              have hold := hL k hkL
              dsimp only at hold
              rw [hch] at hold
              exact ⟨k, hbk, hold⟩

/-- Helper lemma inverting `EachPremInst` on an atomic body. -/
private theorem inv_each_atom_aux {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound e : Nat} {τ : HOSolution} {p : String} {args : List TTerm} {M : TTerm → Prop} :
    ∀ {ms : List TTerm} {insts : List (TCalcSpec.Theory.ScopedPrem String TTerm)},
      EachPremInst store famHead wild bound τ e (.atom p args) ms insts →
      (∀ q ∈ insts, TCalcSpec.Theory.PremHolds M q) →
      ∀ m ∈ ms, M (.app p (args.map (hoSW (updLoc τ e m) 0)))
  | [], _, _, _, _, hm => nomatch hm
  | _ :: _, _, .cons hm hms, hM, m, hx => by
      cases hm
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hM _ (List.mem_append_left _ List.mem_cons_self)
      · exact inv_each_atom_aux hms (fun q hq => hM q (List.mem_append_right _ hq)) m hx

/-- Invert an `(each e coll (p args...))` premise into elementwise `M` facts. -/
theorem inv_each_atom {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound e : Nat} {τ : HOSolution} {c : TCalcSpec.Sets.Carrier} {coll : TTerm}
    {p : String} {args : List TTerm}
    {insts : List (TCalcSpec.Theory.ScopedPrem String TTerm)} {M : TTerm → Prop}
    (hp : PremInst store famHead wild bound τ (.each e c coll (.atom p args)) insts)
    (hM : ∀ q ∈ insts, TCalcSpec.Theory.PremHolds M q) :
    ∃ ms, TCalcSpec.Sets.members c (hoSW τ 0 coll) = some ms ∧
      ∀ m ∈ ms, M (.app p (args.map (hoSW (updLoc τ e m) 0))) := by
  cases hp with
  | each hmem heach => exact ⟨_, hmem, inv_each_atom_aux heach hM⟩

/-! ## Positive and negative controls -/

section Controls

/-- Ordinary global strings map identically via `encTag`, including `"bool"`, `"fun"`, `"="`. -/
example : encTag (.app "g" [.str "bool"]) = "bool" ∧
    encTag (.app "g" [.str "fun"]) = "fun" ∧
    encTag (.app "g" [.str "="]) = "=" ∧
    encTag (.app "g" [.str "x"]) = "x" := ⟨rfl, rfl, rfl, rfl⟩

/-- Negative control: global `"x"` and namespace-qualified `"x"` never collide under `encTag`. -/
example : encTag (.app "g" [.str "x"]) ≠ encTag (.app "q" [.str "x"]) := by
  intro h
  have := encTag_inj h
  simp at this

/-- Negative control: leading-NUL global string never collides with a qualified name. -/
example : encTag (.app "g" [.str "\x00t"]) ≠ encTag (.app "q" [.str ""]) := by
  intro h
  have := encTag_inj h
  simp at this

/-- Encoding difference 3: `(abs bool (lam ^0))` translates to `(bind bool (bv 0))`. -/
example : toLFTm (.app "abs" [.app "tyapp" [.app "g" [.str "bool"], .app "nil" []], .lam (.bvar 0)]) =
    bnd boolT (.idx 0) := rfl

/-- Encoding difference 5: `(pair (g "A") bool)` translates to `((hol:tyvar "A") bool)`. -/
example : toLFTypePair (.app "pair" [.app "g" [.str "A"],
    .app "tyapp" [.app "g" [.str "bool"], .app "nil" []]]) =
    ex [tyvarT "A", boolT] := rfl

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelHelpers
