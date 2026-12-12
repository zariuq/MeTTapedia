module

public import Mettapedia.GSLT.Corpus.MicromathKernel
public meta import Mettapedia.GSLT.Corpus.MicromathKernel
public import Mettapedia.GSLT.LanguageDef.CollectionReadRelation
public meta import Mettapedia.GSLT.LanguageDef.CollectionReadRelation
public import Mettapedia.OSLF.MeTTaIL.Engine
public meta import Mettapedia.OSLF.MeTTaIL.Engine
public import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames
public meta import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames

/-! # Authored `MicromathKernel.module` fresh-allocation crossing and `DeclHistory` correspondence

This module closes the authored `.module` crossing for `MicromathKernel.module`:
1. Bijective encoding/decoding between well-formed `MicromathTransport.DeclHistory` values
   and valid authored `MmWorld` terms (`decodeWorld_wf`, `decodeWorld_encodeWorld`,
   `encodeWorld_decodeWorld`).
2. A pure relation environment `micromathEnv` supplying `"collection-member"`,
   `"FreshSymbol"`, and `"InScope"` for the actual elaborated `MicromathKernel.module` rules.
3. Universal correspondence theorems proving that the actual authored rules (`OpaqueRule`,
   `DefineRule`, `DefineAsRule`) match `DeclHistory` extension, refuse out-of-scope
   operands, refuse redeclaration of any previously allocated symbol (`X`, `Y`, or any
   earlier opaque/defined symbol), and accept rescoped fresh allocation.
4. End-to-end execution controls tying authored module runs directly to `MicromathTransport`
   (`replayStream`, `checkCertificate_forces`, `checkCertificate_conservative`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathModuleCrossing

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.GSLT.Corpus (micromath)
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics
open Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

/-! ## Canonical encoding between `Symbol` / `DeclHistory` and authored `MicromathKernel.module` terms -/

/-- Fresh atom name for allocated symbol `k + 2`, disjoint from all rule metavariables. -/
def symAtom (k : Nat) : String :=
  String.ofList ('s' :: 'y' :: 'm' :: '_' :: List.replicate k 'a')

def decodeAs : List Char → Option Nat
  | [] => some 0
  | 'a' :: rest => (decodeAs rest).map Nat.succ
  | _ => none

private theorem decodeAs_replicate (k : Nat) : decodeAs (List.replicate k 'a') = some k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decodeAs, ih]

/-- Encode Micromath symbols: `0 ↦ X`, `1 ↦ Y`, `k + 2 ↦ fresh atom symAtom k`. -/
def encodeSymbol : Symbol → Pattern
  | 0 => .apply "X" []
  | 1 => .apply "Y" []
  | k + 2 => .fvar (symAtom k)

/-- Decode an authored `MmSymbol` term back to a natural-number `Symbol`. -/
def decodeSymbol? : Pattern → Option Symbol
  | .apply "X" [] => some 0
  | .apply "Y" [] => some 1
  | .fvar s =>
      match s.toList with
      | 's' :: 'y' :: 'm' :: '_' :: rest => (decodeAs rest).map (· + 2)
      | _ => none
  | _ => none

theorem decodeSymbol_encodeSymbol (s : Symbol) : decodeSymbol? (encodeSymbol s) = some s := by
  match s with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp [encodeSymbol, decodeSymbol?, symAtom, decodeAs_replicate]

theorem encodeSymbol_injective : Function.Injective encodeSymbol := by
  intro a b h
  have := congrArg decodeSymbol? h
  simp only [decodeSymbol_encodeSymbol, Option.some.injEq] at this
  exact this

def encodeClaim (c : Claim) : Pattern :=
  .apply "EQ" [encodeSymbol c.out, encodeSymbol c.f, encodeSymbol c.x, encodeSymbol c.y]

/-- `Store` is a bare constructor in `MicromathKernel.module`, so a store elaborates to a bare `hashSet`. -/
def encodeStore (claims : List Claim) : Pattern :=
  .collection .hashSet (claims.map encodeClaim) none

/-- Encode a chronological `DeclHistory` as a left-nested `MmWorld` term starting at `World0`. -/
def encodeWorldFrom : Nat → Pattern → DeclHistory → Pattern
  | _, w, [] => w
  | frontier, w, .opaque :: rest =>
      encodeWorldFrom (frontier + 1)
        (.apply "WorldOpaque" [w, encodeSymbol (frontier + 1)]) rest
  | frontier, w, .define f x y :: rest =>
      encodeWorldFrom (frontier + 1)
        (.apply "WorldDefine"
          [w, encodeSymbol (frontier + 1), encodeSymbol f, encodeSymbol x, encodeSymbol y]) rest

def encodeWorld (H : DeclHistory) : Pattern :=
  encodeWorldFrom 1 (.apply "World0" []) H

theorem encodeWorldFrom_append (n : Nat) (w : Pattern) (H₁ H₂ : DeclHistory) :
    encodeWorldFrom n w (H₁ ++ H₂) =
      encodeWorldFrom (H₁.length + n) (encodeWorldFrom n w H₁) H₂ := by
  induction H₁ generalizing n w with
  | nil => simp [encodeWorldFrom]
  | cons op rest ih =>
    have hlen : rest.length + (n + 1) = rest.length + 1 + n := by omega
    cases op with
    | «opaque» =>
      simp only [List.cons_append, encodeWorldFrom, List.length_cons, ih, hlen]
    | define f x y =>
      simp only [List.cons_append, encodeWorldFrom, List.length_cons, ih, hlen]

theorem encodeWorld_append_opaque (H : DeclHistory) :
    encodeWorld (H ++ [.opaque]) =
      .apply "WorldOpaque" [encodeWorld H, encodeSymbol (H.frontier + 1)] := by
  unfold encodeWorld DeclHistory.frontier
  rw [encodeWorldFrom_append]
  rfl

theorem encodeWorld_append_define (H : DeclHistory) (f x y : Symbol) :
    encodeWorld (H ++ [.define f x y]) =
      .apply "WorldDefine"
        [encodeWorld H, encodeSymbol (H.frontier + 1),
         encodeSymbol f, encodeSymbol x, encodeSymbol y] := by
  unfold encodeWorld DeclHistory.frontier
  rw [encodeWorldFrom_append]
  rfl

/-- Decode a well-formed authored `MmWorld` term back to its unique chronological `DeclHistory`. -/
def decodeWorld? : Pattern → Option DeclHistory
  | .apply "World0" [] => some []
  | .apply "WorldOpaque" [w, s] => do
      let H ← decodeWorld? w
      if s = encodeSymbol (H.frontier + 1) then
        some (H ++ [.opaque])
      else none
  | .apply "WorldDefine" [w, s, f, x, y] => do
      let H ← decodeWorld? w
      let f' ← decodeSymbol? f
      let x' ← decodeSymbol? x
      let y' ← decodeSymbol? y
      if s = encodeSymbol (H.frontier + 1) ∧
          f' ≤ H.frontier ∧ x' ≤ H.frontier ∧ y' ≤ H.frontier then
        some (H ++ [.define f' x' y'])
      else none
  | _ => none

theorem decodeWorld_wf (w : Pattern) {H : DeclHistory} (ok : decodeWorld? w = some H) :
    H.wf = true := by
  unfold decodeWorld? at ok
  split at ok
  · cases ok; rfl
  · rename_i w' s
    cases hw : decodeWorld? w' with
    | none => simp [hw] at ok
    | some H' =>
      simp only [hw, bind, Option.bind_some] at ok
      split at ok
      · cases ok
        rw [DeclHistory.wf_append_singleton, decodeWorld_wf w' hw]; rfl
      · contradiction
  · rename_i w' s f x y
    cases hw : decodeWorld? w' with
    | none => simp [hw] at ok
    | some H' =>
      cases hf : decodeSymbol? f with
      | none => simp [hw, hf] at ok
      | some f' =>
        cases hx : decodeSymbol? x with
        | none => simp [hw, hf, hx] at ok
        | some x' =>
          cases hy : decodeSymbol? y with
          | none => simp [hw, hf, hx, hy] at ok
          | some y' =>
            simp only [hw, hf, hx, hy, bind, Option.bind_some] at ok
            split at ok
            · rename_i cond
              cases ok
              rw [DeclHistory.wf_append_singleton, decodeWorld_wf w' hw, DeclOp.okAt]
              simpa using cond.2
            · contradiction
  · contradiction

private theorem decodeWorld_encodeWorld_rev (H : DeclHistory) (wf : H.wf = true) :
    decodeWorld? (encodeWorld H) = some H := by
  induction H using List.reverseRecOn with
  | nil => rfl
  | append_singleton H op ih =>
    rw [DeclHistory.wf_append_singleton, Bool.and_eq_true] at wf
    cases op with
    | «opaque» =>
      rw [encodeWorld_append_opaque]
      simp [decodeWorld?, ih wf.1]
    | define f x y =>
      obtain ⟨hf, hx, hy⟩ := of_decide_eq_true wf.2
      rw [encodeWorld_append_define]
      simp [decodeWorld?, ih wf.1, decodeSymbol_encodeSymbol, hf, hx, hy]

theorem decodeWorld_encodeWorld {H : DeclHistory} (wf : H.wf = true) :
    decodeWorld? (encodeWorld H) = some H :=
  decodeWorld_encodeWorld_rev H wf

private theorem decodeAs_eq_some : ∀ {cs : List Char} {k : Nat},
    decodeAs cs = some k → cs = List.replicate k 'a'
  | [], k, h => by cases h; rfl
  | c :: rest, k, h => by
    cases h' : c == 'a'
    · have hne : c ≠ 'a' := by intro heq; subst heq; simp at h'
      unfold decodeAs at h
      split at h
      · contradiction
      · rename_i r heq; exact absurd (List.cons.inj heq).1 hne
      · contradiction
    · have hc : c = 'a' := eq_of_beq h'
      subst hc
      unfold decodeAs at h
      cases hd : decodeAs rest with
      | none => simp [hd] at h
      | some k' =>
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst k
        simp [List.replicate_succ, decodeAs_eq_some hd]

theorem encodeSymbol_decodeSymbol {p : Pattern} {n : Symbol} (hd : decodeSymbol? p = some n) :
    encodeSymbol n = p := by
  unfold decodeSymbol? at hd
  split at hd
  · cases hd; rfl
  · cases hd; rfl
  · rename_i s
    split at hd
    · rename_i rest hlist
      cases hdec : decodeAs rest with
      | none => simp [hdec] at hd
      | some k =>
        simp only [hdec, Option.map_some, Option.some.injEq] at hd
        subst n
        have hrep : rest = List.replicate k 'a' := decodeAs_eq_some hdec
        have hname : symAtom k = s := by
          apply String.toList_injective
          rw [hlist, hrep]
          simp [symAtom]
        simp [encodeSymbol, hname]
    · contradiction
  · contradiction

theorem encodeWorld_decodeWorld (w : Pattern) {H : DeclHistory} (ok : decodeWorld? w = some H) :
    encodeWorld H = w := by
  unfold decodeWorld? at ok
  split at ok
  · cases ok; rfl
  · rename_i w' s
    cases hw : decodeWorld? w' with
    | none => simp [hw] at ok
    | some H' =>
      simp only [hw, bind, Option.bind_some] at ok
      split at ok
      · rename_i hs
        cases ok
        rw [encodeWorld_append_opaque, encodeWorld_decodeWorld w' hw, ← hs]
      · contradiction
  · rename_i w' s f x y
    cases hw : decodeWorld? w' with
    | none => simp [hw] at ok
    | some H' =>
      cases hf : decodeSymbol? f with
      | none => simp [hw, hf] at ok
      | some f' =>
        cases hx : decodeSymbol? x with
        | none => simp [hw, hf, hx] at ok
        | some x' =>
          cases hy : decodeSymbol? y with
          | none => simp [hw, hf, hx, hy] at ok
          | some y' =>
            simp only [hw, hf, hx, hy, bind, Option.bind_some] at ok
            split at ok
            · rename_i cond
              cases ok
              rw [encodeWorld_append_define, encodeWorld_decodeWorld w' hw, ← cond.1,
                encodeSymbol_decodeSymbol hf, encodeSymbol_decodeSymbol hx,
                encodeSymbol_decodeSymbol hy]
            · contradiction
  · contradiction

def encodeConfig (H : DeclHistory) (claims : List Claim) : Pattern :=
  .apply "Config" [encodeWorld H, encodeStore claims]

/-! ## Pure relation environment for `MicromathKernel.module` -/

def worldScope (H : DeclHistory) : List Pattern :=
  (List.range (H.frontier + 1)).map encodeSymbol

theorem mem_worldScope_iff (H : DeclHistory) (s : Symbol) :
    encodeSymbol s ∈ worldScope H ↔ s ≤ H.frontier := by
  simp only [worldScope, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, heq⟩
    have := encodeSymbol_injective heq
    subst this
    exact Nat.lt_succ_iff.mp hn
  · intro hs
    exact ⟨s, Nat.lt_succ_of_le hs, rfl⟩

/-- Pure relation environment answering `collection-member`, `FreshSymbol`, and `InScope`. -/
def micromathEnv : RelationEnv where
  tuples
    | "collection-member", args => Mettapedia.GSLT.LanguageDef.CollectionReadRelation.rows args
    | "FreshSymbol", [w, _] =>
        match decodeWorld? w with
        | some H => [[w, encodeSymbol (H.frontier + 1)]]
        | none => []
    | "InScope", [w, _] =>
        match decodeWorld? w with
        | some H => (worldScope H).map fun sym => [w, sym]
        | none => []
    | _, _ => []

/-! ## Actual elaborated rules from `MicromathKernel.module` -/

def opaqueRule : RewriteRule := micromath.rewrites[5]'(by decide)
#guard opaqueRule.name == "OpaqueRule"

def defineRule : RewriteRule := micromath.rewrites[6]'(by decide)
#guard defineRule.name == "DefineRule"

def defineAsRule : RewriteRule := micromath.rewrites[7]'(by decide)
#guard defineAsRule.name == "DefineAsRule"

def configStepRule : RewriteRule := micromath.rewrites[8]'(by decide)
#guard configStepRule.name == "ConfigStep"

/-! ## Exact helper lemmas on the authored `OpaqueRule`, `DefineRule`, and `DefineAsRule` -/

open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
  (applyBindingsForRule applyBindingsForRuleUsing_empty_eq_applyBindings)

private theorem not_mem_builtin_fresh (args : List Pattern) :
    builtinRelationTuples micromath "FreshSymbol" args = [] := by
  simp [builtinRelationTuples]

private theorem not_mem_builtin_inScope (args : List Pattern) :
    builtinRelationTuples micromath "InScope" args = [] := by
  simp [builtinRelationTuples]

private theorem mergeBindings_find?_preserved {b m b' : Bindings} {k : String} {val : Pattern}
    (hk : b.find? (·.1 == k) = some (k, val))
    (hm : mergeBindings b m = some b') :
    b'.find? (·.1 == k) = some (k, val) := by
  induction m generalizing b with
  | nil =>
    simp [mergeBindings, List.foldlM] at hm
    subst hm
    exact hk
  | cons kv rest ih =>
    simp only [mergeBindings, List.foldlM] at hm
    cases hkv : b.find? (·.1 == kv.1) with
    | none =>
      simp only [hkv, bind, Option.bind_some] at hm
      apply ih _ hm
      by_cases heq : kv.1 = k
      · subst heq; rw [hkv] at hk; cases hk
      · simp [List.find?, beq_false_of_ne heq, hk]
    | some existing =>
      simp only [hkv] at hm
      cases hbeq : (existing.2 == kv.2) with
      | true =>
        simp only [hbeq, ↓reduceIte, bind, Option.bind_some] at hm
        exact ih hk hm
      | false =>
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_none] at hm
        cases hm

/-- Executing the actual authored `OpaqueRule` extends the world exactly as `DeclHistory ++ [.opaque]`. -/
theorem authored_opaque_corresponds_declHistory {H : DeclHistory} (wf : H.wf = true)
    (claims : List Claim) :
    encodeConfig (H ++ [.opaque]) claims ∈
      applyRuleWithPremisesUsing micromathEnv micromath opaqueRule
        (.apply "AdmitOpaque" [encodeWorld H, encodeStore claims]) := by
  unfold applyRuleWithPremisesUsing
  have hmatch : [("claims", .collection .hashSet (claims.map encodeClaim) none), ("w", encodeWorld H)] ∈
      matchPatternForRule micromath opaqueRule
        (.apply "AdmitOpaque" [encodeWorld H, encodeStore claims]) := by
    change _ ∈ matchPattern
      (.apply "AdmitOpaque" [.fvar "w", .collection .hashSet [] (some "claims")])
      (.apply "AdmitOpaque" [encodeWorld H, encodeStore claims])
    simp [encodeStore, matchPattern, matchArgs, matchBag, mergeBindings, List.foldlM]
  apply List.mem_flatMap.mpr
  refine ⟨_, hmatch, ?_⟩
  let b1 : Bindings :=
    [("s", encodeSymbol (H.frontier + 1)),
     ("claims", .collection .hashSet (claims.map encodeClaim) none),
     ("w", encodeWorld H)]
  have hprem : b1 ∈ applyPremisesWithEnv micromathEnv micromath opaqueRule.premises
      [("claims", .collection .hashSet (claims.map encodeClaim) none), ("w", encodeWorld H)] := by
    rw [show opaqueRule.premises = [.relationQuery "FreshSymbol" [.fvar "w", .fvar "s"]] from rfl]
    have hdw : decodeWorld? (encodeWorld H) = some H := decodeWorld_encodeWorld wf
    simp [applyPremisesWithEnv, premiseStepWithEnv, relationQueryStep, not_mem_builtin_fresh,
      micromathEnv, hdw, applyBindings, matchRelationArgs, matchRelationArgument, Bindings.lookup,
      mergeBindings, List.foldlM, b1]
  apply List.mem_map.mpr
  refine ⟨b1, hprem, ?_⟩
  rw [applyBindingsForRule, applyBindingsForRuleUsing_empty_eq_applyBindings _ _ (by decide_cbv)]
  change applyBindings b1
    (.apply "Config" [.apply "WorldOpaque" [.fvar "w", .fvar "s"],
      .collection .hashSet [] (some "claims")]) = _
  simp [encodeConfig, encodeWorld_append_opaque, encodeStore, applyBindings, b1]

/-- Executing the actual authored `DefineRule` accepts iff all three operands are within `H.frontier`,
extending both the world (`H ++ [.define f x y]`) and the theorem store with `definition H.frontier f x y`. -/
theorem authored_define_corresponds_declHistory {H : DeclHistory} (wf : H.wf = true)
    (f x y : Symbol) (hf : f ≤ H.frontier) (hx : x ≤ H.frontier) (hy : y ≤ H.frontier)
    (claims : List Claim) :
    encodeConfig (H ++ [.define f x y]) (ModelExtension.definition H.frontier f x y :: claims) ∈
      applyRuleWithPremisesUsing micromathEnv micromath defineRule
        (.apply "AdmitDefine"
          [encodeSymbol f, encodeSymbol x, encodeSymbol y, encodeWorld H, encodeStore claims]) := by
  unfold applyRuleWithPremisesUsing
  let b0 : Bindings :=
    [("x", encodeSymbol x), ("w", encodeWorld H),
     ("claims", .collection .hashSet (claims.map encodeClaim) none),
     ("y", encodeSymbol y), ("f", encodeSymbol f)]
  have hmatch : b0 ∈
      matchPatternForRule micromath defineRule
        (.apply "AdmitDefine"
          [encodeSymbol f, encodeSymbol x, encodeSymbol y, encodeWorld H, encodeStore claims]) := by
    change b0 ∈ matchPattern
      (.apply "AdmitDefine"
        [.fvar "f", .fvar "x", .fvar "y", .fvar "w", .collection .hashSet [] (some "claims")])
      (.apply "AdmitDefine"
        [encodeSymbol f, encodeSymbol x, encodeSymbol y, encodeWorld H, encodeStore claims])
    simp [b0, encodeStore, matchPattern, matchArgs, matchBag, mergeBindings, List.foldlM]
  apply List.mem_flatMap.mpr
  refine ⟨b0, hmatch, ?_⟩
  let b1 : Bindings := ("s", encodeSymbol (H.frontier + 1)) :: b0
  have hdw : decodeWorld? (encodeWorld H) = some H := decodeWorld_encodeWorld wf
  have inScopeStep (v : String) (sym : Symbol) (hs : sym ≤ H.frontier)
      (hlook : b0.find? (·.1 == v) = some (v, encodeSymbol sym)) :
      b0 ∈ premiseStepWithEnv micromathEnv micromath b0 (.relationQuery "InScope" [.fvar "w", .fvar v]) := by
    have hmem : encodeSymbol sym ∈ worldScope H := (mem_worldScope_iff H sym).mpr hs
    have hw : b0.find? (·.1 == "w") = some ("w", encodeWorld H) := by simp [b0]
    simp only [premiseStepWithEnv, relationQueryStep, List.map_cons, List.map_nil, applyBindings,
      hlook, hw, not_mem_builtin_inScope, List.nil_append, micromathEnv, hdw,
      List.mem_filterMap, List.mem_flatMap, List.mem_map]
    refine ⟨[encodeWorld H, encodeSymbol sym], ⟨encodeSymbol sym, hmem, rfl⟩, ?_⟩
    refine ⟨[], ?_, by simp [mergeBindings, List.foldlM]⟩
    simp [matchRelationArgs, matchRelationArgument, Bindings.lookup, hlook, hw,
      mergeBindings, List.foldlM]
  have hfStep := inScopeStep "f" f hf (by simp [b0])
  have hxStep := inScopeStep "x" x hx (by simp [b0])
  have hyStep := inScopeStep "y" y hy (by simp [b0])
  have hfreshStep : b1 ∈ premiseStepWithEnv micromathEnv micromath b0 (.relationQuery "FreshSymbol" [.fvar "w", .fvar "s"]) := by
    simp [premiseStepWithEnv, relationQueryStep, not_mem_builtin_fresh, micromathEnv, hdw,
      applyBindings, matchRelationArgs, matchRelationArgument, Bindings.lookup,
      mergeBindings, List.foldlM, b0, b1]
  have hprem : b1 ∈ applyPremisesWithEnv micromathEnv micromath defineRule.premises b0 := by
    rw [show defineRule.premises =
      [.relationQuery "InScope" [.fvar "w", .fvar "f"],
       .relationQuery "InScope" [.fvar "w", .fvar "x"],
       .relationQuery "InScope" [.fvar "w", .fvar "y"],
       .relationQuery "FreshSymbol" [.fvar "w", .fvar "s"]] from rfl]
    simp only [applyPremisesWithEnv, List.foldl_cons, List.foldl_nil]
    apply List.mem_flatMap.mpr; refine ⟨b0, ?_, hfreshStep⟩
    apply List.mem_flatMap.mpr; refine ⟨b0, ?_, hyStep⟩
    apply List.mem_flatMap.mpr; refine ⟨b0, ?_, hxStep⟩
    exact List.mem_flatMap.mpr ⟨b0, by simp, hfStep⟩
  apply List.mem_map.mpr
  refine ⟨b1, hprem, ?_⟩
  rw [applyBindingsForRule, applyBindingsForRuleUsing_empty_eq_applyBindings _ _ (by decide_cbv)]
  change applyBindings b1
    (.apply "Config"
      [.apply "WorldDefine" [.fvar "w", .fvar "s", .fvar "f", .fvar "x", .fvar "y"],
       .collection .hashSet
         [.apply "EQ" [.fvar "s", .fvar "f", .fvar "x", .fvar "y"]] (some "claims")]) = _
  simp [encodeConfig, encodeWorld_append_define, encodeStore, encodeClaim, ModelExtension.definition,
    applyBindings, b1, b0]

/-- Redeclaring any already-allocated symbol (`X`, `Y`, or any earlier opaque/defined symbol in `H`)
via the actual authored `DefineAsRule` is refused (`[]`). -/
theorem authored_redeclaration_refused {H : DeclHistory} (wf : H.wf = true)
    (s f x y : Symbol) (redeclared : s ≤ H.frontier) (claims : List Claim) :
    applyRuleWithPremisesUsing micromathEnv micromath defineAsRule
      (.apply "AdmitDefineAs"
        [encodeSymbol s, encodeSymbol f, encodeSymbol x, encodeSymbol y,
         encodeWorld H, encodeStore claims]) = [] := by
  unfold applyRuleWithPremisesUsing
  have hne : encodeSymbol s ≠ encodeSymbol (H.frontier + 1) := by
    intro eq
    have := encodeSymbol_injective eq
    exact Nat.ne_of_lt (Nat.lt_succ_of_le redeclared) this
  have hdw : decodeWorld? (encodeWorld H) = some H := decodeWorld_encodeWorld wf
  let b0 : Bindings :=
    [("f", encodeSymbol f), ("y", encodeSymbol y),
     ("claims", .collection .hashSet (claims.map encodeClaim) none),
     ("w", encodeWorld H), ("x", encodeSymbol x), ("s", encodeSymbol s)]
  have hmatchEq :
      matchPatternForRule micromath defineAsRule
        (.apply "AdmitDefineAs"
          [encodeSymbol s, encodeSymbol f, encodeSymbol x, encodeSymbol y,
           encodeWorld H, encodeStore claims]) = [b0] := by
    change matchPattern
      (.apply "AdmitDefineAs"
        [.fvar "s", .fvar "f", .fvar "x", .fvar "y", .fvar "w",
         .collection .hashSet [] (some "claims")])
      (.apply "AdmitDefineAs"
        [encodeSymbol s, encodeSymbol f, encodeSymbol x, encodeSymbol y,
         encodeWorld H, encodeStore claims]) = [b0]
    simp [b0, encodeStore, matchPattern, matchArgs, matchBag, mergeBindings, List.foldlM]
  rw [hmatchEq]
  have inScopePreserves : ∀ (v : String) (b : Bindings),
      b.find? (·.1 == "w") = some ("w", encodeWorld H) →
      b.find? (·.1 == "s") = some ("s", encodeSymbol s) →
      ∀ b' ∈ premiseStepWithEnv micromathEnv micromath b (.relationQuery "InScope" [.fvar "w", .fvar v]),
        b'.find? (·.1 == "w") = some ("w", encodeWorld H) ∧
        b'.find? (·.1 == "s") = some ("s", encodeSymbol s) := by
    intro v b hw hs b' hb'
    simp only [premiseStepWithEnv, relationQueryStep, List.map_cons, List.map_nil, applyBindings,
      hw, not_mem_builtin_inScope, List.nil_append, micromathEnv, hdw, List.mem_flatMap,
      List.mem_map, List.mem_filterMap] at hb'
    obtain ⟨tuple, ⟨sym, _, rfl⟩, m, _, hmerge⟩ := hb'
    exact ⟨mergeBindings_find?_preserved hw hmerge, mergeBindings_find?_preserved hs hmerge⟩
  have freshEmpty : ∀ b : Bindings,
      b.find? (·.1 == "w") = some ("w", encodeWorld H) →
      b.find? (·.1 == "s") = some ("s", encodeSymbol s) →
      premiseStepWithEnv micromathEnv micromath b (.relationQuery "FreshSymbol" [.fvar "w", .fvar "s"]) = [] := by
    intro b hw hs
    simp [premiseStepWithEnv, relationQueryStep, applyBindings, hw, hs, not_mem_builtin_fresh,
      micromathEnv, hdw, matchRelationArgs, matchRelationArgument, Bindings.lookup,
      mergeBindings, List.foldlM, hne]
  have hall : applyPremisesWithEnv micromathEnv micromath defineAsRule.premises b0 = [] := by
    rw [show defineAsRule.premises =
      [.relationQuery "InScope" [.fvar "w", .fvar "f"],
       .relationQuery "InScope" [.fvar "w", .fvar "x"],
       .relationQuery "InScope" [.fvar "w", .fvar "y"],
       .relationQuery "FreshSymbol" [.fvar "w", .fvar "s"]] from rfl]
    simp only [applyPremisesWithEnv, List.foldl_cons, List.foldl_nil]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro bfinal hmem
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨b3, ⟨b2, ⟨b1, ⟨_, rfl, hb1⟩, hb2⟩, hb3⟩, hbf⟩ := hmem
    have ⟨hw1, hs1⟩ := inScopePreserves "f" b0 (by simp [b0]) (by simp [b0]) b1 hb1
    have ⟨hw2, hs2⟩ := inScopePreserves "x" b1 hw1 hs1 b2 hb2
    have ⟨hw3, hs3⟩ := inScopePreserves "y" b2 hw2 hs2 b3 hb3
    rw [freshEmpty b3 hw3 hs3] at hbf
    simp at hbf
  simp [hall]

/-- In a rescoped world `H` where symbol `H.frontier + 1` is fresh and `f, x, y ≤ H.frontier`,
the actual authored `DefineAsRule` accepts the declaration cleanly. -/
theorem authored_rescoped_accepted {H : DeclHistory} (wf : H.wf = true)
    (f x y : Symbol) (hf : f ≤ H.frontier) (hx : x ≤ H.frontier) (hy : y ≤ H.frontier)
    (claims : List Claim) :
    encodeConfig (H ++ [.define f x y]) (ModelExtension.definition H.frontier f x y :: claims) ∈
      applyRuleWithPremisesUsing micromathEnv micromath defineAsRule
        (.apply "AdmitDefineAs"
          [encodeSymbol (H.frontier + 1), encodeSymbol f, encodeSymbol x, encodeSymbol y,
           encodeWorld H, encodeStore claims]) := by
  unfold applyRuleWithPremisesUsing
  let b0 : Bindings :=
    [("f", encodeSymbol f), ("y", encodeSymbol y),
     ("claims", .collection .hashSet (claims.map encodeClaim) none),
     ("w", encodeWorld H), ("x", encodeSymbol x), ("s", encodeSymbol (H.frontier + 1))]
  have hmatch : b0 ∈
      matchPatternForRule micromath defineAsRule
        (.apply "AdmitDefineAs"
          [encodeSymbol (H.frontier + 1), encodeSymbol f, encodeSymbol x, encodeSymbol y,
           encodeWorld H, encodeStore claims]) := by
    change b0 ∈ matchPattern
      (.apply "AdmitDefineAs"
        [.fvar "s", .fvar "f", .fvar "x", .fvar "y", .fvar "w",
         .collection .hashSet [] (some "claims")])
      (.apply "AdmitDefineAs"
        [encodeSymbol (H.frontier + 1), encodeSymbol f, encodeSymbol x, encodeSymbol y,
         encodeWorld H, encodeStore claims])
    simp [b0, encodeStore, matchPattern, matchArgs, matchBag, mergeBindings, List.foldlM]
  apply List.mem_flatMap.mpr
  refine ⟨b0, hmatch, ?_⟩
  have hdw : decodeWorld? (encodeWorld H) = some H := decodeWorld_encodeWorld wf
  have inScopeStep (v : String) (sym : Symbol) (hs : sym ≤ H.frontier)
      (hlook : b0.find? (·.1 == v) = some (v, encodeSymbol sym)) :
      b0 ∈ premiseStepWithEnv micromathEnv micromath b0 (.relationQuery "InScope" [.fvar "w", .fvar v]) := by
    have hmem : encodeSymbol sym ∈ worldScope H := (mem_worldScope_iff H sym).mpr hs
    have hw : b0.find? (·.1 == "w") = some ("w", encodeWorld H) := by simp [b0]
    simp only [premiseStepWithEnv, relationQueryStep, List.map_cons, List.map_nil, applyBindings,
      hlook, hw, not_mem_builtin_inScope, List.nil_append, micromathEnv, hdw,
      List.mem_filterMap, List.mem_flatMap, List.mem_map]
    refine ⟨[encodeWorld H, encodeSymbol sym], ⟨encodeSymbol sym, hmem, rfl⟩, ?_⟩
    refine ⟨[], ?_, by simp [mergeBindings, List.foldlM]⟩
    simp [matchRelationArgs, matchRelationArgument, Bindings.lookup, hlook, hw,
      mergeBindings, List.foldlM]
  have hfStep := inScopeStep "f" f hf (by simp [b0])
  have hxStep := inScopeStep "x" x hx (by simp [b0])
  have hyStep := inScopeStep "y" y hy (by simp [b0])
  have hfreshStep : b0 ∈ premiseStepWithEnv micromathEnv micromath b0 (.relationQuery "FreshSymbol" [.fvar "w", .fvar "s"]) := by
    simp [premiseStepWithEnv, relationQueryStep, not_mem_builtin_fresh, micromathEnv, hdw,
      applyBindings, matchRelationArgs, matchRelationArgument, Bindings.lookup,
      mergeBindings, List.foldlM, b0]
  have hprem : b0 ∈ applyPremisesWithEnv micromathEnv micromath defineAsRule.premises b0 := by
    rw [show defineAsRule.premises =
      [.relationQuery "InScope" [.fvar "w", .fvar "f"],
       .relationQuery "InScope" [.fvar "w", .fvar "x"],
       .relationQuery "InScope" [.fvar "w", .fvar "y"],
       .relationQuery "FreshSymbol" [.fvar "w", .fvar "s"]] from rfl]
    simp only [applyPremisesWithEnv, List.foldl_cons, List.foldl_nil]
    apply List.mem_flatMap.mpr; refine ⟨b0, ?_, hfreshStep⟩
    apply List.mem_flatMap.mpr; refine ⟨b0, ?_, hyStep⟩
    apply List.mem_flatMap.mpr; refine ⟨b0, ?_, hxStep⟩
    exact List.mem_flatMap.mpr ⟨b0, by simp, hfStep⟩
  apply List.mem_map.mpr
  refine ⟨b0, hprem, ?_⟩
  rw [applyBindingsForRule, applyBindingsForRuleUsing_empty_eq_applyBindings _ _ (by decide_cbv)]
  change applyBindings b0
    (.apply "Config"
      [.apply "WorldDefine" [.fvar "w", .fvar "s", .fvar "f", .fvar "x", .fvar "y"],
       .collection .hashSet
         [.apply "EQ" [.fvar "s", .fvar "f", .fvar "x", .fvar "y"]] (some "claims")]) = _
  simp [encodeConfig, encodeWorld_append_define, encodeStore, encodeClaim, ModelExtension.definition,
    applyBindings, b0]

/-! ## Concrete positive & negative controls on the authored `MicromathKernel.module` -/

/-- Out-of-scope operand (`symbol 2` at `World0` where frontier is `1`) is refused by `DefineRule`
on all three operand positions (`f`, `x`, `y`). -/
theorem authored_out_of_scope_define_refused :
    applyRuleWithPremisesUsing micromathEnv micromath defineRule
      (.apply "AdmitDefine"
        [encodeSymbol 2, encodeSymbol 0, encodeSymbol 1, encodeWorld [], encodeStore []]) = [] ∧
    applyRuleWithPremisesUsing micromathEnv micromath defineRule
      (.apply "AdmitDefine"
        [encodeSymbol 0, encodeSymbol 2, encodeSymbol 1, encodeWorld [], encodeStore []]) = [] ∧
    applyRuleWithPremisesUsing micromathEnv micromath defineRule
      (.apply "AdmitDefine"
        [encodeSymbol 0, encodeSymbol 1, encodeSymbol 2, encodeWorld [], encodeStore []]) = [] := by
  decide_cbv

/-- Concrete redeclaration vs. rescoping control:
- Redeclaring `X` (`0`), `Y` (`1`), or freshly allocated symbol `2` inside `[.opaque]` is refused.
- Rescoping back to `[]` (`World0`) accepts defining symbol `2`.
- Advancing to fresh symbol `3` inside `[.opaque]` accepts defining `3 := 2(1,0)`. -/
theorem redeclaration_refused_and_rescoping_accepted :
    applyRuleWithPremisesUsing micromathEnv micromath defineAsRule
      (.apply "AdmitDefineAs"
        [encodeSymbol 0, encodeSymbol 0, encodeSymbol 1, encodeSymbol 0, encodeWorld [], encodeStore []]) = [] ∧
    applyRuleWithPremisesUsing micromathEnv micromath defineAsRule
      (.apply "AdmitDefineAs"
        [encodeSymbol 2, encodeSymbol 2, encodeSymbol 1, encodeSymbol 0,
         encodeWorld [.opaque], encodeStore []]) = [] ∧
    encodeConfig [.define 0 1 0] [ModelExtension.definition 1 0 1 0] ∈
      applyRuleWithPremisesUsing micromathEnv micromath defineAsRule
        (.apply "AdmitDefineAs"
          [encodeSymbol 2, encodeSymbol 0, encodeSymbol 1, encodeSymbol 0,
           encodeWorld [], encodeStore []]) ∧
    encodeConfig [.opaque, .define 2 1 0] [ModelExtension.definition 2 2 1 0] ∈
      applyRuleWithPremisesUsing micromathEnv micromath defineAsRule
        (.apply "AdmitDefineAs"
          [encodeSymbol 3, encodeSymbol 2, encodeSymbol 1, encodeSymbol 0,
           encodeWorld [.opaque], encodeStore []]) := by
  refine ⟨authored_redeclaration_refused rfl 0 0 1 0 (by decide) [],
    authored_redeclaration_refused (H := [.opaque]) rfl 2 2 1 0 (by decide) [],
    authored_rescoped_accepted (H := []) rfl 0 1 0 (by decide) (by decide) (by decide) [],
    authored_rescoped_accepted (H := [.opaque]) rfl 2 1 0 (by decide) (by decide) (by decide) []⟩

/-- Multi-step authored crossing: `OpaqueRule` (`2`), `DefineRule` (`3 := 2(1,0)`),
`DefineRule` (`4 := 3(1,0)`), and corresponding Tier-0 `replayStream` history & slots. -/
theorem authored_chain_matches_tier0 :
    let H1 : DeclHistory := [.opaque]
    let H2 : DeclHistory := [.opaque, .define 2 1 0]
    let H3 : DeclHistory := [.opaque, .define 2 1 0, .define 3 1 0]
    let c3 : Claim := ModelExtension.definition 2 2 1 0
    let c4 : Claim := ModelExtension.definition 3 3 1 0
    encodeConfig H1 [] ∈
      applyRuleWithPremisesUsing micromathEnv micromath opaqueRule
        (.apply "AdmitOpaque" [encodeWorld [], encodeStore []]) ∧
    encodeConfig H2 [c3] ∈
      applyRuleWithPremisesUsing micromathEnv micromath defineRule
        (.apply "AdmitDefine" [encodeSymbol 2, encodeSymbol 1, encodeSymbol 0, encodeWorld H1, encodeStore []]) ∧
    encodeConfig H3 [c4, c3] ∈
      applyRuleWithPremisesUsing micromathEnv micromath defineRule
        (.apply "AdmitDefine" [encodeSymbol 3, encodeSymbol 1, encodeSymbol 0, encodeWorld H2, encodeStore [c3]]) ∧
    (replayStream .dag [.opaque, .define 2 1 0 0, .define 3 1 0 1]).map (fun st => (st.history, st.slot 0, st.slot 1)) =
      some (H3, c3, c4) := by
  refine ⟨authored_opaque_corresponds_declHistory (H := []) rfl [],
    authored_define_corresponds_declHistory (H := [.opaque]) rfl 2 1 0 (by decide) (by decide) (by decide) [],
    authored_define_corresponds_declHistory (H := [.opaque, .define 2 1 0]) rfl 3 1 0 (by decide) (by decide) (by decide) _,
    by decide +kernel⟩

#print axioms decodeWorld_wf
#print axioms decodeWorld_encodeWorld
#print axioms encodeWorld_decodeWorld
#print axioms authored_opaque_corresponds_declHistory
#print axioms authored_define_corresponds_declHistory
#print axioms authored_redeclaration_refused
#print axioms authored_rescoped_accepted
#print axioms authored_out_of_scope_define_refused
#print axioms redeclaration_refused_and_rescoping_accepted
#print axioms authored_chain_matches_tier0

end Mettapedia.Logic.TierZero.Adequacy.MicromathModuleCrossing
