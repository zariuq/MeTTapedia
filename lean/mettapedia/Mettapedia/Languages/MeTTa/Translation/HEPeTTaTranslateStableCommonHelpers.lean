module

public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateCore

/-!
# Validated HE↔PeTTa Roundtrip Helpers

Late validated-fragment and stable-common helper lemmas extracted from
`HEPeTTaTranslate.lean` so they can be checked separately under tighter
resource limits.
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.Translation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-!
The old universal theorem

```
Translatable a → Translatable (translatePeTTa a s).1
```

is no longer honest once `foldall` is executable. A source such as
`(foldall $f goal init)` is syntactically translatable, but lowers to an HE term
whose reducer position is not pattern-translatable unless `$f` is restricted to a
first-order callable fragment. The validated PeTTa-side theorem therefore appears
later, after the first-order reducer predicate is defined.
-/

/-! ## Roundtrip: HE → PeTTa → HE idempotence

The roundtrip `translatePeTTa ∘ translateHE` does NOT recover the original term.
It produces the PeTTa-normalized form:
- `(chain E V B)` → `(let V E B)` (head rename, not reversed)
- `(nop X)` → `(let $fresh X ())` (administrative let, not reversed)
- `(function (return X))` → `X` (unwrap, not reversed)

But the roundtrip is **idempotent**: after one HE→PeTTa pass, the result is
already in PeTTa normal form, so `translateHE (translatePeTTa (translateHE a s).1 s').1 s''`
produces the same PeTTa normal form as `translateHE a s`.

More precisely: `translateHE` is idempotent on PeTTa-normal terms, because
PeTTa-normal terms have no `chain`, `nop`, `collapse-bind`, `superpose-bind`,
`atom-subst`, or `function/return` heads — so `translateHE` is identity on them. -/

/-- A term is in **PeTTa normal form**: no HE-specific constructs that
    `translateHE` would rewrite. `translateHE` is identity on such terms. -/
def isPeTTaNormal : Atom → Bool
  | .expression (.symbol "chain" :: _) => false
  | .expression [.symbol "collapse-bind", _] => false
  | .expression [.symbol "superpose-bind", _] => false
  | .expression (.symbol "switch" :: _ :: _) => false
  | .expression (.symbol "switch-minimal" :: _ :: _) => false
  | .expression [.symbol "atom-subst", _, _, _] => false
  | .expression [.symbol "nop", _] => false
  | .expression [.symbol "function", .expression [.symbol "return", _]] => false
  | _ => true

/-- `translateHE` is identity on PeTTa-normal atoms (non-expression case). -/
theorem translateHE_id_var (v : String) (s : Nat) :
    translateHE (.var v) s = (.var v, s) := rfl

theorem translateHE_id_symbol (nm : String) (s : Nat) :
    translateHE (.symbol nm) s = (.symbol nm, s) := rfl

theorem translateHE_of_heBinderAtom (v : Atom) (s : Nat) (h : isHEBinderAtom v = true) :
    translateHE v s = (v, s) := by
  cases v with
  | var _ | symbol _ => rfl
  | grounded _ | expression _ => cases h

theorem translatePeTTa_of_heBinderAtom (v : Atom) (s : Nat) (h : isHEBinderAtom v = true) :
    translatePeTTa v s = (v, s) := by
  cases v with
  | var _ | symbol _ => rfl
  | grounded _ | expression _ => cases h

/-- Any expression whose head is not a forbidden special symbol falls directly
    through to recursive subterm translation under `translateHE`. -/
theorem translateHE_expression_of_notForbiddenHead
    (hd : Atom) (args : List Atom) (s : Nat)
    (h : isForbiddenHeadSymbol hd = false) :
    translateHE (.expression (hd :: args)) s =
      let (thd, s1) := translateHE hd s
      let (targs, s2) := translateHE.translateHEList args s1
      (.expression (thd :: targs), s2) := by
  cases hd with
  | var _ | grounded _ | expression _ => rfl
  | symbol c =>
      have hchain : c ≠ "chain" := ne_of_isForbiddenHeadSymbol_false h
      have hcollapse : c ≠ "collapse-bind" := ne_of_isForbiddenHeadSymbol_false h
      have hsuperpose : c ≠ "superpose-bind" := ne_of_isForbiddenHeadSymbol_false h
      have hswitch : c ≠ "switch" := ne_of_isForbiddenHeadSymbol_false h
      have hswitchm : c ≠ "switch-minimal" := ne_of_isForbiddenHeadSymbol_false h
      have hatomsubst : c ≠ "atom-subst" := ne_of_isForbiddenHeadSymbol_false h
      have hnop : c ≠ "nop" := ne_of_isForbiddenHeadSymbol_false h
      have hfunction : c ≠ "function" := ne_of_isForbiddenHeadSymbol_false h
      have hunique : c ≠ "unique" := ne_of_isForbiddenHeadSymbol_false h
      simp [translateHE, translateHE.translateHEList, hchain, hcollapse, hsuperpose,
        hswitch, hswitchm, hatomsubst, hnop, hfunction, hunique]

/-- Any expression whose head is not a forbidden special symbol falls directly
    through to recursive subterm translation under `translatePeTTa`. -/
theorem translatePeTTa_expression_of_notForbiddenHead
    (hd : Atom) (args : List Atom) (s : Nat)
    (h : isForbiddenHeadSymbol hd = false) :
    translatePeTTa (.expression (hd :: args)) s =
      let (thd, s1) := translatePeTTa hd s
      let (targs, s2) := translatePeTTa.translatePeTTaList args s1
      (.expression (thd :: targs), s2) := by
  cases hd with
  | var _ | grounded _ | expression _ => rfl
  | symbol c =>
      have hprogn : c ≠ "progn" := ne_of_isForbiddenHeadSymbol_false h
      have hprog1 : c ≠ "prog1" := ne_of_isForbiddenHeadSymbol_false h
      have hfoldall : c ≠ "foldall" := ne_of_isForbiddenHeadSymbol_false h
      have hfoldl : c ≠ "foldl-atom" := ne_of_isForbiddenHeadSymbol_false h
      have hreduce : c ≠ "reduce" := ne_of_isForbiddenHeadSymbol_false h
      have hbind : c ≠ "bind!" := ne_of_isForbiddenHeadSymbol_false h
      have hget : c ≠ "get-state" := ne_of_isForbiddenHeadSymbol_false h
      have hchange : c ≠ "change-state!" := ne_of_isForbiddenHeadSymbol_false h
      have hnew : c ≠ "new-state" := ne_of_isForbiddenHeadSymbol_false h
      have huniqueatom : c ≠ "unique-atom" := ne_of_isForbiddenHeadSymbol_false h
      have hlt : c ≠ "@<" := ne_of_isForbiddenHeadSymbol_false h
      have hgt : c ≠ "@>" := ne_of_isForbiddenHeadSymbol_false h
      simp [translatePeTTa, translatePeTTa.translatePeTTaList, hprogn, hprog1, hfoldall,
        hfoldl, hreduce, hbind, hget, hchange, hnew, huniqueatom, hlt, hgt]

mutual

theorem validatedPeTTaSource_of_headSource_aux
    (a : Atom) (h : isValidatedPeTTaHeadSource a = true) :
    isValidatedPeTTaSource a = true := by
  cases a with
  | var _ | symbol _ | grounded _ => rfl
  | expression es =>
      rw [isValidatedPeTTaSource]
      unfold isValidatedPeTTaHeadSource at h
      split at h
      · rename_i heq; cases heq
      · rename_i args heq
        cases heq
        simpa [isValidatedPeTTaExpr] using validatedPeTTaList_of_prognHeadArgs_aux args h
      · rename_i args heq
        cases heq
        simpa [isValidatedPeTTaExpr] using validatedPeTTaList_of_prog1HeadArgs_aux args h
      · rename_i es' heq
        cases heq
        exact h
      · rename_i hne
        exact absurd rfl (hne es)

private theorem validatedPeTTaList_of_prognHeadArgs_aux
    (args : List Atom) (h : isValidatedPeTTaPrognHeadArgs args = true) :
    isValidatedPeTTaList args = true := by
  cases args with
  | nil => rfl
  | cons x xs =>
      cases xs with
      | nil =>
          have hx := validatedPeTTaSource_of_headSource_aux x
            (by simpa [isValidatedPeTTaPrognHeadArgs] using h)
          simp [isValidatedPeTTaList, hx]
      | cons y ys =>
          simp [isValidatedPeTTaPrognHeadArgs, Bool.and_eq_true] at h
          have htail := validatedPeTTaList_of_prognHeadArgs_aux (y :: ys) h.2
          simpa [isValidatedPeTTaList, h.1] using htail

private theorem validatedPeTTaList_of_prog1HeadArgs_aux
    (args : List Atom) (h : isValidatedPeTTaProg1HeadArgs args = true) :
    isValidatedPeTTaList args = true := by
  cases args with
  | nil => rfl
  | cons x xs =>
      cases xs with
      | nil =>
          have hx := validatedPeTTaSource_of_headSource_aux x
            (by simpa [isValidatedPeTTaProg1HeadArgs] using h)
          simp [isValidatedPeTTaList, hx]
      | cons y ys =>
          simp [isValidatedPeTTaProg1HeadArgs, isValidatedPeTTaList, Bool.and_eq_true] at h ⊢
          exact ⟨validatedPeTTaSource_of_headSource_aux x h.1, h.2⟩
end

theorem headSourcePeTTaSymbol_notForbidden_aux
    (c : String) (h : isValidatedPeTTaHeadSource (.symbol c) = true) :
    isForbiddenHeadSymbol (.symbol c) = false :=
  isForbiddenHeadSymbol_of_validatedPeTTaHeadSource h

end Mettapedia.Languages.MeTTa.Translation
