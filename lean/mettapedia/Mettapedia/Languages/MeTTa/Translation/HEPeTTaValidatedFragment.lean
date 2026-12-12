module

public import Mettapedia.Languages.MeTTa.OSLFCore.Bridge

/-!
# Validated HE↔PeTTa Shared Fragment

Executable validators and shared atomspace predicates used by
`HEPeTTaTranslate.lean`. This module isolates the stable/common fragment and
its default/shared atomspace bridge contract so those checks can be verified
separately from the larger roundtrip theorem file.
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.Translation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def isHEBinderAtom : Atom → Bool
  | .var _ => true
  | .symbol "_" => true
  | _ => false

/-- Raw symbols that would trigger a rewrite when used as expression heads. -/
def isForbiddenHeadSymbol : Atom → Bool
  | .symbol c =>
      c == "chain" || c == "collapse-bind" || c == "superpose-bind" ||
      c == "switch" || c == "switch-minimal" || c == "atom-subst" ||
      c == "nop" || c == "function" || c == "unique" || c == "unique-atom" ||
      c == "foldl-atom" || c == "reduce" || c == "progn" || c == "prog1" ||
      c == "foldall" || c == "bind!" || c == "new-state" || c == "get-state" ||
      c == "change-state!" || c == "@<" || c == "@>"
  | _ => false

theorem ne_of_isForbiddenHeadSymbol_false {c s : String}
    (h : isForbiddenHeadSymbol (.symbol c) = false)
    (hs : isForbiddenHeadSymbol (.symbol s) = true := by decide) :
    c ≠ s := by
  intro heq
  subst heq
  rw [hs] at h
  cases h

mutual
/-- A recursive common fragment that neither translator rewrites.
    Positive example: shared `let`/`match` terms whose subterms are also stable.
    Negative example: any nested `chain`, `unique`, special `unique-atom (collapse X)`,
    short 3-argument `foldl-atom`, raw `reduce`, PeTTa named-state forms,
    `progn`, or `@<` headed expression. -/
def isStableCommonForm : Atom → Bool
  | .expression es => isStableCommonExpr es
  | _ => true

/-- Stability of a translated expression node: the head is stricter than args. -/
def isStableCommonExpr : List Atom → Bool
  | [.symbol "foldl-atom", xs, init, acc, item, step] =>
      isStableCommonList [xs, init, acc, item, step]
  | [] => true
  | hd :: args => !isForbiddenHeadSymbol hd && isStableCommonForm hd && isStableCommonList args

/-- List helper for ordinary subterms. -/
def isStableCommonList : List Atom → Bool
  | [] => true
  | x :: xs => isStableCommonForm x && isStableCommonList xs
end

/-- Stability required specifically in expression-head position. -/
def isStableCommonHead (a : Atom) : Bool :=
  !isForbiddenHeadSymbol a && isStableCommonForm a

mutual
/-- Executable validator for the HE source fragment on which the roundtrip
    fixed-point theorem is actually true.

    It enforces two semantic side conditions:
    1. HE binder slots contain only variables or `_`.
    2. PeTTa-only heads (`progn`, `prog1`, short `foldl-atom`, raw `reduce`,
       `@<`, `@>`) do not already appear in the source tree.

    Positive example: `(chain e $x body)` with recursively validated subterms.
    Negative example: a `chain` whose binder slot itself contains another
    expression. -/
def isValidatedHESource : Atom → Bool
  | .expression es => isValidatedHEExpr es
  | _ => true

/-- Expression-list validator underlying `isValidatedHESource`. -/
def isValidatedHEExpr : List Atom → Bool
  | [.symbol "chain", e, v, body] =>
      isValidatedHESource e && isHEBinderAtom v && isValidatedHESource body
  | [.symbol "collapse-bind", inner] =>
      isValidatedHESource inner
  | [.symbol "superpose-bind", inner] =>
      isValidatedHESource inner
  | .symbol "switch" :: scrut :: branches =>
      isValidatedHESource scrut && isValidatedHEList branches
  | .symbol "switch-minimal" :: scrut :: branches =>
      isValidatedHESource scrut && isValidatedHEList branches
  | [.symbol "atom-subst", atom, v, tmpl] =>
      isValidatedHESource atom && isHEBinderAtom v && isValidatedHESource tmpl
  | [.symbol "nop", x] =>
      isValidatedHESource x
  | [.symbol "function", .expression [.symbol "return", x]] =>
      isValidatedHESource x
  | [.symbol "foldl-atom", xs, init, acc, item, step] =>
      isValidatedHESource xs && isValidatedHESource init &&
        isHEBinderAtom acc && isHEBinderAtom item && isValidatedHESource step
  | [] => true
  | hd :: args => isValidatedHEHeadSource hd && isValidatedHEList args

/-- Validator for terms that are safe in operator position after `translateHE`. -/
def isValidatedHEHeadSource : Atom → Bool
  | .symbol c => !isForbiddenHeadSymbol (.symbol c)
  | .expression [.symbol "function", .expression [.symbol "return", x]] =>
      isValidatedHEHeadSource x
  | .expression es => isValidatedHEExpr es
  | _ => true

/-- List helper for `isValidatedHESource`. -/
def isValidatedHEList : List Atom → Bool
  | [] => true
  | x :: xs => isValidatedHESource x && isValidatedHEList xs
end

example : isStableCommonForm (.expression [.symbol "let", .var "$x", .symbol "a", .symbol "b"]) = true := by
  decide_cbv

example : isStableCommonForm (.expression [.symbol "progn", .symbol "a", .symbol "b"]) = false := by
  decide_cbv

example : isStableCommonForm (.expression [.symbol "unique", .symbol "goal"]) = false := by
  decide_cbv

example : isStableCommonForm (.expression
    [.symbol "unique-atom", .expression [.symbol "collapse", .symbol "xs"]]) = false := by
  decide_cbv

example : isStableCommonForm (.expression [.symbol "foldall",
    .symbol "merge", .symbol "goal", .symbol "0"]) = false := by
  decide_cbv

example : isStableCommonForm (.expression [.symbol "foldl-atom",
    .symbol "xs", .symbol "0", .symbol "merge"]) = false := by
  decide_cbv

example : isStableCommonForm (.expression
    [.symbol "foldl-atom", .symbol "xs", .symbol "0", .var "$acc", .var "$item",
      .expression [.symbol "eval", .expression [.symbol "merge", .var "$acc", .var "$item"]]]) = true := by
  decide_cbv

example : isValidatedHESource (.expression [.symbol "chain",
    .symbol "e", .var "$x", .symbol "b"]) = true := by
  decide_cbv

example : isValidatedHESource (.expression [.symbol "chain",
    .symbol "e",
    .expression [.symbol "chain", .symbol "x", .var "$y", .symbol "z"],
    .symbol "b"]) = false := by
  decide_cbv

example : isValidatedHESource (.expression
    [.expression [.symbol "function", .expression [.symbol "return", .symbol "chain"]],
     .symbol "arg"]) = false := by
  decide_cbv

example : isValidatedHESource (.expression [.symbol "unique-atom", .symbol "xs"]) = false := by
  decide_cbv

example : isValidatedHESource (.expression [.symbol "unique", .symbol "xs"]) = false := by
  decide_cbv

/-- PeTTa `foldall` reducers that remain first-order callable after lowering to
    HE's ordinary application syntax. -/
def isFirstOrderReducerAtom : Atom → Bool
  | .symbol name => !isForbiddenHeadSymbol (.symbol name)
  | _ => false

mutual
/-- Executable validator for the PeTTa source fragment on which the new
    `foldall` and raw 3-argument `foldl-atom` lowerings stay inside the common
    stable form.

    The key extra side condition is that these reducers must be first-order
    symbols, so the lowered HE application `(Agg acc item)` stays symbol-headed.
-/
def isValidatedPeTTaSource : Atom → Bool
  | .expression es => isValidatedPeTTaExpr es
  | _ => true

/-- Expression-list validator underlying `isValidatedPeTTaSource`. -/
def isValidatedPeTTaExpr : List Atom → Bool
  | .symbol "progn" :: args => isValidatedPeTTaList args
  | .symbol "prog1" :: args => isValidatedPeTTaList args
  | [.symbol "foldl-atom", xs, init, acc, item, step] =>
      isValidatedPeTTaSource xs && isValidatedPeTTaSource init &&
        isHEBinderAtom acc && isHEBinderAtom item && isValidatedPeTTaSource step
  | [.symbol "foldall", agg, goal, init] =>
      isFirstOrderReducerAtom agg && isValidatedPeTTaSource goal && isValidatedPeTTaSource init
  | [.symbol "foldl-atom", xs, init, agg] =>
      isFirstOrderReducerAtom agg && isValidatedPeTTaSource xs && isValidatedPeTTaSource init
  | [.symbol "reduce", arg] =>
      isValidatedPeTTaSource arg
  | [.symbol "@<", a, b] =>
      isValidatedPeTTaSource a && isValidatedPeTTaSource b
  | [.symbol "@>", a, b] =>
      isValidatedPeTTaSource a && isValidatedPeTTaSource b
  | [] => true
  | hd :: args => isValidatedPeTTaHeadSource hd && isValidatedPeTTaList args

/-- `progn` in operator position returns its final argument, so every earlier
    term need only be source-valid while the final term must itself be head-safe. -/
def isValidatedPeTTaPrognHeadArgs : List Atom → Bool
  | [] => true
  | [last] => isValidatedPeTTaHeadSource last
  | x :: xs => isValidatedPeTTaSource x && isValidatedPeTTaPrognHeadArgs xs

/-- `prog1` in operator position returns its first argument, so only that first
    term must be head-safe; the rest are evaluated for side effects. -/
def isValidatedPeTTaProg1HeadArgs : List Atom → Bool
  | [] => true
  | [first] => isValidatedPeTTaHeadSource first
  | first :: rest => isValidatedPeTTaHeadSource first && isValidatedPeTTaList rest

/-- Validator for terms that are safe in operator position after `translatePeTTa`. -/
def isValidatedPeTTaHeadSource : Atom → Bool
  | .symbol c => !isForbiddenHeadSymbol (.symbol c)
  | .expression (.symbol "progn" :: args) => isValidatedPeTTaPrognHeadArgs args
  | .expression (.symbol "prog1" :: args) => isValidatedPeTTaProg1HeadArgs args
  | .expression es => isValidatedPeTTaExpr es
  | _ => true

/-- List helper for `isValidatedPeTTaSource`. -/
def isValidatedPeTTaList : List Atom → Bool
  | [] => true
  | x :: xs => isValidatedPeTTaSource x && isValidatedPeTTaList xs
end

example : isValidatedPeTTaSource (.expression
    [.symbol "foldall", .symbol "merge", .expression [.symbol "twohop-item"], .symbol "0"]) = true := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "foldall", .var "$f", .expression [.symbol "twohop-item"], .symbol "0"]) = false := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "foldall", .symbol "@<", .expression [.symbol "twohop-item"], .symbol "0"]) = false := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "reduce", .expression [.symbol "fib", .symbol "5"]]) = true := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "foldl-atom", .expression [.symbol "collapse", .symbol "xs"], .symbol "0",
      .symbol "merge"]) = true := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "foldl-atom", .expression [.symbol "collapse", .symbol "xs"], .symbol "0",
      .var "$acc", .var "$item",
      .expression [.symbol "eval", .expression [.symbol "merge", .var "$acc", .var "$item"]]]) = true := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "foldl-atom", .expression [.symbol "collapse", .symbol "xs"], .symbol "0",
      .var "$f"]) = false := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "prog1", .expression [.symbol "foldall", .symbol "merge",
      .expression [.symbol "twohop-item"], .symbol "0"], .symbol "done"]) = true := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.expression [.symbol "prog1", .symbol "chain"], .symbol "arg"]) = false := by
  decide_cbv

example : isValidatedPeTTaSource (.expression [.symbol "unique", .symbol "goal"]) = false := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.symbol "unique-atom", .expression [.symbol "collapse", .symbol "xs"]]) = false := by
  decide_cbv

example : isValidatedPeTTaSource (.expression [.symbol "unique-atom", .symbol "xs"]) = false := by
  decide_cbv

example : isValidatedPeTTaSource (.expression
    [.expression [.symbol "progn", .symbol "side", .symbol "prog1"], .symbol "arg"]) = false := by
  decide_cbv

theorem isForbiddenHeadSymbol_of_validatedHEHeadSource {a : Atom}
    (h : isValidatedHEHeadSource a = true) :
    isForbiddenHeadSymbol a = false := by
  cases a with
  | symbol c => simpa [isValidatedHEHeadSource] using h
  | var _ | grounded _ | expression _ => rfl

theorem isForbiddenHeadSymbol_of_validatedPeTTaHeadSource {a : Atom}
    (h : isValidatedPeTTaHeadSource a = true) :
    isForbiddenHeadSymbol a = false := by
  cases a with
  | symbol c => simpa [isValidatedPeTTaHeadSource] using h
  | var _ | grounded _ | expression _ => rfl

theorem firstOrderReducerAtom_eq_symbol (a : Atom)
    (h : isFirstOrderReducerAtom a = true) :
    ∃ name, a = .symbol name := by
  cases a with
  | symbol name => exact ⟨name, rfl⟩
  | var _ | grounded _ | expression _ => cases h

theorem stableCommon_of_heBinderAtom (v : Atom)
    (h : isHEBinderAtom v = true) :
    isStableCommonForm v = true := by
  cases v with
  | var _ | symbol _ => simp [isStableCommonForm]
  | grounded _ | expression _ => cases h

theorem stableCommonHead_of_stableCommonForm (a : Atom)
    (h : isStableCommonForm a = true)
    (hnot : isForbiddenHeadSymbol a = false) :
    isStableCommonHead a = true := by
  simp [isStableCommonHead, h, hnot]

theorem stableCommonForm_cons_of_head (hd : Atom) (args : List Atom)
    (hhd : isStableCommonHead hd = true) :
    isStableCommonForm (.expression (hd :: args)) = isStableCommonList args := by
  have hparts : isForbiddenHeadSymbol hd = false ∧ isStableCommonForm hd = true := by
    simpa [isStableCommonHead, Bool.and_eq_true] using hhd
  have hne : hd ≠ .symbol "foldl-atom" := by
    intro h; subst h; simp [isForbiddenHeadSymbol] at hparts
  rw [isStableCommonForm]
  unfold isStableCommonExpr
  split
  · rename_i heq
    cases heq
    exact absurd rfl hne
  · rename_i heq
    cases heq
  · rename_i heq
    cases heq
    simp [hparts.1, hparts.2]

private theorem stableCommon_selfSymbol :
    isStableCommonForm (.symbol "&self") = true := by
  simp [isStableCommonForm]

/-- Shared atomspace handles currently admitted by the translator's theoremic
    common fragment. We require the handle itself to already lie in the stable
    common form so translation leaves it unchanged. -/
def isSharedAtomSpaceHandle : Atom → Bool :=
  isStableCommonForm

example : isSharedAtomSpaceHandle (.symbol "&self") = true := by
  simpa [isSharedAtomSpaceHandle] using stableCommon_selfSymbol

example : isSharedAtomSpaceHandle (.symbol "&kb") = true := by
  simp [isSharedAtomSpaceHandle, isStableCommonForm]

example : isSharedAtomSpaceHandle
    (.expression [.symbol "chain", .symbol "x", .var "$y", .symbol "z"]) = false := by
  decide_cbv

private theorem sharedAtomSpaceHandle_preserves_stableCommonForm
    (space : Atom) (h : isSharedAtomSpaceHandle space = true) :
    isStableCommonForm space = true := by
  simpa [isSharedAtomSpaceHandle] using h

/-- Shared atomspace operational fragment parameterized by a stable explicit
    space handle.

    Positive examples:
    - `(match &self (edge a $x) $x)`
    - `(match &kb (edge a $x) $x)`
    - `(add-atom &bag (edge a b))`

    Negative examples:
    - `(new-space)` is allocator/runtime territory, not part of this fragment.
    - `(match (chain e $x b) pat tmpl)` is excluded because the handle itself is
      not already in the stable common form.
-/
def isSharedAtomSpaceFragment : Atom → Bool
  | .expression [.symbol "match", space, pat, tmpl] =>
      isSharedAtomSpaceHandle space && isStableCommonForm pat && isStableCommonForm tmpl
  | .expression [.symbol "get-atoms", space] =>
      isSharedAtomSpaceHandle space
  | .expression [.symbol "add-atom", space, payload] =>
      isSharedAtomSpaceHandle space && isStableCommonForm payload
  | .expression [.symbol "remove-atom", space, payload] =>
      isSharedAtomSpaceHandle space && isStableCommonForm payload
  | _ => false

example : isSharedAtomSpaceFragment
    (.expression [.symbol "match", .symbol "&kb",
      .expression [.symbol "edge", .symbol "a", .var "$x"], .var "$x"]) = true := by
  simp [isSharedAtomSpaceFragment, isSharedAtomSpaceHandle, isStableCommonForm,
    isStableCommonExpr, isForbiddenHeadSymbol, isStableCommonList]

example : isSharedAtomSpaceFragment
    (.expression [.symbol "match",
      .expression [.symbol "chain", .symbol "e", .var "$x", .symbol "b"],
      .symbol "pat", .symbol "tmpl"]) = false := by
  decide_cbv

inductive SharedAtomSpaceOperationalBridge : Atom → Prop where
  | matchSpace (space pat tmpl : Atom)
      (hspace : isSharedAtomSpaceHandle space = true)
      (hpat : isStableCommonForm pat = true)
      (htmpl : isStableCommonForm tmpl = true) :
      SharedAtomSpaceOperationalBridge
        (.expression [.symbol "match", space, pat, tmpl])
  | getAtoms (space : Atom)
      (hspace : isSharedAtomSpaceHandle space = true) :
      SharedAtomSpaceOperationalBridge
        (.expression [.symbol "get-atoms", space])
  | addAtom (space payload : Atom)
      (hspace : isSharedAtomSpaceHandle space = true)
      (hpayload : isStableCommonForm payload = true) :
      SharedAtomSpaceOperationalBridge
        (.expression [.symbol "add-atom", space, payload])
  | removeAtom (space payload : Atom)
      (hspace : isSharedAtomSpaceHandle space = true)
      (hpayload : isStableCommonForm payload = true) :
      SharedAtomSpaceOperationalBridge
        (.expression [.symbol "remove-atom", space, payload])

theorem sharedAtomSpaceFragment_has_operational_bridge
    (a : Atom) (h : isSharedAtomSpaceFragment a = true) :
    SharedAtomSpaceOperationalBridge a := by
  unfold isSharedAtomSpaceFragment at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact .matchSpace _ _ _ h.1.1 h.1.2 h.2
  · exact .getAtoms _ h
  · simp only [Bool.and_eq_true] at h
    exact .addAtom _ _ h.1 h.2
  · simp only [Bool.and_eq_true] at h
    exact .removeAtom _ _ h.1 h.2
  · cases h

theorem sharedAtomSpaceFragment_preserves_stableCommonForm
    (a : Atom) (h : isSharedAtomSpaceFragment a = true) :
    isStableCommonForm a = true := by
  cases sharedAtomSpaceFragment_has_operational_bridge a h with
  | matchSpace space pat tmpl hspace hpat htmpl =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList, sharedAtomSpaceHandle_preserves_stableCommonForm space hspace,
        hpat, htmpl]
  | getAtoms space hspace =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList, sharedAtomSpaceHandle_preserves_stableCommonForm space hspace]
  | addAtom space payload hspace hpayload =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList, sharedAtomSpaceHandle_preserves_stableCommonForm space hspace,
        hpayload]
  | removeAtom space payload hspace hpayload =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList, sharedAtomSpaceHandle_preserves_stableCommonForm space hspace,
        hpayload]

/-- Shared default-atomspace operational fragment already modeled on both sides.

    This is the honest theoremic bridge for the current stateful translator work:
    the translators leave these `&self` forms unchanged as long as their payloads
    are already in the stable common form.

    Positive example:
    - `(match &self (edge a $x) $x)`
    - `(add-atom &self (edge a b))`

    Negative example:
    - `(new-space)` is intentionally outside this fragment.
    - `(match &db pat tmpl)` is outside the current default-atomspace theorem boundary.
-/
def isDefaultAtomSpaceSharedFragment : Atom → Bool
  | .expression [.symbol "match", .symbol "&self", pat, tmpl] =>
      isStableCommonForm pat && isStableCommonForm tmpl
  | .expression [.symbol "get-atoms", .symbol "&self"] => true
  | .expression [.symbol "add-atom", .symbol "&self", payload] =>
      isStableCommonForm payload
  | .expression [.symbol "remove-atom", .symbol "&self", payload] =>
      isStableCommonForm payload
  | _ => false

example : isDefaultAtomSpaceSharedFragment
    (.expression [.symbol "match", .symbol "&self",
      .expression [.symbol "edge", .symbol "a", .var "$x"], .var "$x"]) = true := by
  simp [isDefaultAtomSpaceSharedFragment, isStableCommonForm, isStableCommonExpr,
    isForbiddenHeadSymbol, isStableCommonList]

example : isDefaultAtomSpaceSharedFragment (.expression [.symbol "new-space"]) = false := by
  rfl

inductive DefaultAtomSpaceOperationalBridge : Atom → Prop where
  | matchSelf (pat tmpl : Atom)
      (hpat : isStableCommonForm pat = true)
      (htmpl : isStableCommonForm tmpl = true) :
      DefaultAtomSpaceOperationalBridge
        (.expression [.symbol "match", .symbol "&self", pat, tmpl])
  | getAtomsSelf :
      DefaultAtomSpaceOperationalBridge
        (.expression [.symbol "get-atoms", .symbol "&self"])
  | addAtomSelf (payload : Atom)
      (hpayload : isStableCommonForm payload = true) :
      DefaultAtomSpaceOperationalBridge
        (.expression [.symbol "add-atom", .symbol "&self", payload])
  | removeAtomSelf (payload : Atom)
      (hpayload : isStableCommonForm payload = true) :
      DefaultAtomSpaceOperationalBridge
        (.expression [.symbol "remove-atom", .symbol "&self", payload])

theorem defaultAtomSpaceSharedFragment_has_operational_bridge
    (a : Atom) (h : isDefaultAtomSpaceSharedFragment a = true) :
    DefaultAtomSpaceOperationalBridge a := by
  unfold isDefaultAtomSpaceSharedFragment at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact .matchSelf _ _ h.1 h.2
  · exact .getAtomsSelf
  · exact .addAtomSelf _ h
  · exact .removeAtomSelf _ h
  · cases h

theorem defaultAtomSpaceSharedFragment_preserves_stableCommonForm
    (a : Atom) (h : isDefaultAtomSpaceSharedFragment a = true) :
    isStableCommonForm a = true := by
  cases defaultAtomSpaceSharedFragment_has_operational_bridge a h with
  | matchSelf pat tmpl hpat htmpl =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList, hpat, htmpl]
  | getAtomsSelf =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList]
  | addAtomSelf payload hpayload =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList, hpayload]
  | removeAtomSelf payload hpayload =>
      simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol,
        isStableCommonList, hpayload]

/-- There is currently no state syntax in the stable-common identity fragment.

    PeTTa named state and HE native state share spellings (`new-state`,
    `get-state`, `change-state!`) but not the same operational contract:
    PeTTa uses a symbolic cell name, while HE allocates/updates explicit state
    handles.  The PeTTa→HE translator therefore lowers PeTTa named state through
    helper calls rather than treating these forms as fixed points.

    Positive example for the empty shared-state identity fragment:
    - ordinary non-state shared forms are handled by `isStableCommonForm` and
      the atomspace fragments above.

    Negative examples:
    - `(new-state 0)` is not stable-common identity.
    - `(get-state &counter)` is not stable-common identity.
    - `(change-state! &counter 1)` is not stable-common identity.
-/
def isSharedStateFragment (_ : Atom) : Bool :=
  false

example : isSharedStateFragment (.expression [.symbol "new-state", .symbol "zero"]) = false := by
  decide_cbv

example : isStableCommonForm (.expression [.symbol "get-state", .symbol "&counter"]) = false := by
  decide_cbv

/-- PeTTa named-state source syntax recognized by the translator bridge.

    This is a source classifier, not a stable-common identity claim.  The
    executable PeTTa→HE translator maps these forms to helper calls.
-/
def isPeTTaNamedStateFragment : Atom → Bool
  | .expression [.symbol "bind!", stateRef, .expression [.symbol "new-state", init]] =>
      isStableCommonForm stateRef && isStableCommonForm init
  | .expression [.symbol "get-state", stateRef] =>
      isStableCommonForm stateRef
  | .expression [.symbol "change-state!", stateRef, value] =>
      isStableCommonForm stateRef && isStableCommonForm value
  | .expression [.symbol "new-state", init] =>
      isStableCommonForm init
  | _ => false

example : isPeTTaNamedStateFragment
    (.expression [.symbol "bind!", .symbol "counter",
      .expression [.symbol "new-state", .symbol "zero"]]) = true := by
  decide_cbv

example : isPeTTaNamedStateFragment
    (.expression [.symbol "get-state",
      .expression [.symbol "chain", .symbol "e", .var "$x", .symbol "body"]]) = false := by
  decide_cbv

inductive SharedStateOperationalBridge : Atom → Prop where

theorem sharedStateFragment_has_operational_bridge
    (a : Atom) (h : isSharedStateFragment a = true) :
    SharedStateOperationalBridge a := by
  cases h

theorem sharedStateFragment_preserves_stableCommonForm
    (a : Atom) (h : isSharedStateFragment a = true) :
    isStableCommonForm a = true := by
  cases h

end Mettapedia.Languages.MeTTa.Translation
