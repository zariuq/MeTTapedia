module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementOccurrences
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.OSLF.Syntax.DerivedSignatureCategory

/-!
# Unified `DerivedSigMor`-backed interpretations for `ModuleSource`

Every source map construct elaborates into one signature-interpretation object
backed directly by `OSLF.Binding.DerivedSigMor`:
- constructor replacement (named parameter permutation and binary-to-collection packing),
- sort export renaming,
- module/theory import inclusion,
- derived operation templates,
- quotients (non-injective sort or constructor identification).

Sorts of the typed binding signature are `ValueSort`, which captures both
`TypeExpr` (including `.collection kind elem`) and parameter binding form
(simple term, unary abstraction, multi-abstraction). Result sort preservation,
parameter type/form compatibility, and binary-to-collection packing are enforced
by `DerivedSigMor` template typing itself.

Pre-sort-inference patterns elaborate into the arity-and-scope binding signature
`aritySignature declared`, where every declared constructor's arity is enforced
at term formation (`formPattern`): an ill-formed call such as `Pair(x)` against
binary `Pair` fails formation before any morphism action runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity SigMor DerivedSigMor
  withMetas MetaOp mapArity mapArities mapVar castArgsArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)

/-! ## Explicit cast helpers (computable, motive-unambiguous) -/

def castTermCtx {S : Signature} {Γ Δ : Ctx S} {s : S.Srt} (h : Γ = Δ) (t : Term S Γ s) : Term S Δ s :=
  h ▸ t

def castTermSort {S : Signature} {Γ : Ctx S} {s t : S.Srt} (h : s = t) (x : Term S Γ s) : Term S Γ t :=
  h ▸ x

def castOpSort {S : Signature} {s t : S.Srt} (h : s = t) (o : S.Op s) : S.Op t :=
  h ▸ o

theorem castOpSort_arity {S : Signature} {s t : S.Srt} (h : s = t) (o : S.Op s) :
    S.arity (castOpSort h o) = S.arity o := by
  subst h
  rfl

def castTemplateSlots {S : Signature} {M N : List (MetaArity S)} {s : S.Srt}
    (h : M = N) (x : Term (withMetas S M) [] s) : Term (withMetas S N) [] s :=
  h ▸ x

/-! ## Value sorts and sort renaming -/

/-- The sort of a constructor slot or expression, distinguishing ordinary terms
from locally nameless abstraction and multi-abstraction slots. -/
inductive ValueSort where
  | expr (type : TypeExpr)
  | abs (domain codomain : TypeExpr)
  | multiAbs (domain codomain : TypeExpr)
  deriving DecidableEq, Repr

/-- Rename one base sort identifier throughout a `TypeExpr`. -/
def renameName (old new name : String) : String :=
  if name = old then new else name

def renameType (old new : String) : TypeExpr → TypeExpr
  | .base name => .base (renameName old new name)
  | .arrow domain codomain => .arrow (renameType old new domain) (renameType old new codomain)
  | .multiBinder inner => .multiBinder (renameType old new inner)
  | .collection kind element => .collection kind (renameType old new element)

def renameValueSort (old new : String) : ValueSort → ValueSort
  | .expr t => .expr (renameType old new t)
  | .abs d c => .abs (renameType old new d) (renameType old new c)
  | .multiAbs d c => .multiAbs (renameType old new d) (renameType old new c)

def renameParam (old new : String) : TermParam → TermParam
  | .simple name type => .simple name (renameType old new type)
  | .abstractionNamed binder name type => .abstractionNamed binder name (renameType old new type)
  | .multiAbstractionNamed binders name type => .multiAbstractionNamed binders name (renameType old new type)

def renameGrammarRuleSort (old new : String) (rule : GrammarRule) : GrammarRule :=
  { rule with
    category := renameName old new rule.category
    params := rule.params.map (renameParam old new) }

/-- Map a constructor parameter to its intrinsic `ValueSort`. -/
def paramSort? : TermParam → Option ValueSort
  | .simple _ type => some (.expr type)
  | .abstractionNamed _ _ (.arrow domain codomain) => some (.abs domain codomain)
  | .abstractionNamed _ _ (.base sort) => some (.abs (.base sort) (.base sort))
  | .abstractionNamed _ _ _ => none
  | .multiAbstractionNamed _ _ (.arrow (.multiBinder domain) codomain) => some (.multiAbs domain codomain)
  | .multiAbstractionNamed _ _ (.base sort) => some (.multiAbs (.base sort) (.base sort))
  | .multiAbstractionNamed _ _ _ => none

/-- The slot sorts of a parameter list, if every parameter is well-formed. -/
def paramSlots (params : List TermParam) : Option (List ValueSort) :=
  params.mapM paramSort?

theorem paramSort_rename (old new : String) (p : TermParam) :
    paramSort? (renameParam old new p) = (paramSort? p).map (renameValueSort old new) := by
  cases p with
  | simple _ t => rfl
  | abstractionNamed _ _ t => cases t <;> rfl
  | multiAbstractionNamed _ _ t =>
      cases t with
      | base _ => rfl
      | arrow d c => cases d <;> rfl
      | multiBinder _ => rfl
      | collection _ _ => rfl

theorem paramSlots_rename (old new : String) (ps : List TermParam) :
    paramSlots (ps.map (renameParam old new)) = (paramSlots ps).map (List.map (renameValueSort old new)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [paramSlots, List.map_cons, List.mapM_cons, paramSort_rename] at ih ⊢
      cases hp : paramSort? p with
      | none => rfl
      | some s =>
          simp only [Option.map_some, ih]
          cases hps : List.mapM paramSort? ps <;> rfl

theorem paramSlots_length {ps : List TermParam} {ss : List ValueSort}
    (ok : paramSlots ps = some ss) : ss.length = ps.length := by
  induction ps generalizing ss with
  | nil => cases ok; rfl
  | cons p ps ih =>
      simp only [paramSlots, List.mapM_cons] at ok
      cases hp : paramSort? p with
      | none => simp [hp] at ok
      | some s =>
          cases hps : List.mapM paramSort? ps with
          | none => simp [hp, hps] at ok
          | some tail =>
              rw [hp, hps] at ok
              have heq : s :: tail = ss := Option.some.inj ok
              rw [← heq]
              exact congrArg Nat.succ (ih hps)

theorem paramSort_eq_iff_compatible (p q : TermParam) :
    (∃ s, paramSort? p = some s ∧ paramSort? q = some s) ↔
      ((match p, q with
        | .simple _ _, .simple _ _ => true
        | .abstractionNamed _ _ _, .abstractionNamed _ _ _ => true
        | .multiAbstractionNamed _ _ _, .multiAbstractionNamed _ _ _ => true
        | _, _ => false) &&
        (parameterType? p).isSome && (parameterType? p == parameterType? q)) = true := by
  have symmPair : ∀ {α β : Type} {a c : α} {b d : β}, (c = a ∧ d = b) ↔ (a = c ∧ b = d) :=
    fun {_ _ _ _ _ _} => ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  cases p <;> cases q
  · simp [paramSort?, parameterType?]; exact eq_comm
  · rename_i _ _ _ _ t₂; cases t₂ <;> simp [paramSort?, parameterType?]
  · rename_i _ _ _ _ t₂; cases t₂ with
    | arrow d _ => cases d <;> simp [paramSort?, parameterType?]
    | _ => simp [paramSort?, parameterType?]
  · rename_i _ _ t₁ _ _; cases t₁ <;> simp [paramSort?, parameterType?]
  · rename_i _ _ t₁ _ _ t₂
    cases t₁ <;> cases t₂ <;> simp [paramSort?, parameterType?] <;> first | exact eq_comm | exact symmPair
  · rename_i _ _ t₁ _ _ t₂
    cases t₁ <;> cases t₂ with
    | arrow d _ => cases d <;> simp [paramSort?, parameterType?]
    | _ => simp [paramSort?, parameterType?]
  · rename_i _ _ t₁ _ _; cases t₁ with
    | arrow d _ => cases d <;> simp [paramSort?, parameterType?]
    | _ => simp [paramSort?, parameterType?]
  · rename_i _ _ t₁ _ _ t₂; cases t₁ with
    | arrow d _ => cases d <;> cases t₂ <;> simp [paramSort?, parameterType?]
    | _ => cases t₂ <;> simp [paramSort?, parameterType?]
  · rename_i _ _ t₁ _ _ t₂
    cases t₁ with
    | base s₁ =>
        cases t₂ with
        | base s₂ => simp [paramSort?, parameterType?]; exact eq_comm
        | arrow d₂ c₂ => cases d₂ with
            | multiBinder _ => simp [paramSort?, parameterType?]; exact symmPair
            | _ => simp [paramSort?, parameterType?]
        | _ => simp [paramSort?, parameterType?]
    | arrow d₁ c₁ =>
        cases d₁ with
        | multiBinder d₁' =>
            cases t₂ with
            | base s₂ => simp [paramSort?, parameterType?]; exact symmPair
            | arrow d₂ c₂ => cases d₂ with
                | multiBinder _ => simp [paramSort?, parameterType?]; exact symmPair
                | _ => simp [paramSort?, parameterType?]
            | _ => simp [paramSort?, parameterType?]
        | _ => cases t₂ <;> simp [paramSort?, parameterType?]
    | _ => cases t₂ <;> simp [paramSort?, parameterType?]

/-! ## Intrinsically typed binding signature for a grammar -/

/-- Operations of a grammar's typed binding signature. -/
inductive TypedOp (rules : List GrammarRule) : ValueSort → Type where
  | ctor (idx : Fin rules.length) (slots : List ValueSort)
      (ok : paramSlots (rules.get idx).params = some slots) :
      TypedOp rules (.expr (.base (rules.get idx).category))
  | coll (kind : CollType) (count : Nat) (rest : Option String) (elem : TypeExpr) :
      TypedOp rules (.expr (.collection kind elem))
  | lam (name : Option String) (dom cod : TypeExpr) :
      TypedOp rules (.abs dom cod)
  | mlam (n : Nat) (names : List String) (dom cod : TypeExpr) :
      TypedOp rules (.multiAbs dom cod)
  | subst (dom cod : TypeExpr) :
      TypedOp rules (.expr cod)

/-- Binding arities of `TypedOp`: `lam`, `mlam`, and `subst` carry native binders. -/
def typedArity (rules : List GrammarRule) : {s : ValueSort} → TypedOp rules s → List (List ValueSort × ValueSort)
  | _, .ctor _ slots _ => slots.map fun s => ([], s)
  | _, .coll _ count _ elem => List.replicate count ([], .expr elem)
  | _, .lam _ dom cod => [([.expr dom], .expr cod)]
  | _, .mlam n _ dom cod => [(List.replicate n (.expr dom), .expr cod)]
  | _, .subst dom cod => [([.expr dom], .expr cod), ([], .expr dom)]

/-- The intrinsically typed `OSLF.Binding.Signature` of a list of grammar rules. -/
def typedSignature (rules : List GrammarRule) : Signature where
  Srt := ValueSort
  Op := TypedOp rules
  arity := typedArity rules

/-! ## Arity-and-scope binding signature and whole-signature pattern formation -/

/-- Declared `(label, arity)` pairs read off a grammar's rules. -/
def declaredArities (rules : List GrammarRule) : List (String × Nat) :=
  rules.map fun r => (r.label, r.params.length)

/-- Operations of the arity-and-scope binding signature: every application of a
declared constructor is statically witnessed to have its declared arity. -/
inductive ArityOp (declared : List (String × Nat)) : Type where
  | apply (label : String) (n : Nat) (ok : ∀ k, (label, k) ∈ declared → n = k)
  | lambda (name : Option String)
  | multiLambda (n : Nat) (names : List String)
  | subst
  | collection (kind : CollType) (count : Nat) (rest : Option String)

def arityOpArity (declared : List (String × Nat)) :
    ArityOp declared → List (List Unit × Unit)
  | .apply _ n _ => List.replicate n ([], ())
  | .lambda _ => [([()], ())]
  | .multiLambda n _ => [(List.replicate n (), ())]
  | .subst => [([()], ()), ([], ())]
  | .collection _ count _ => List.replicate count ([], ())

/-- The arity-and-scope `OSLF.Binding.Signature` enforcing declared arities at formation. -/
def aritySignature (declared : List (String × Nat)) : Signature where
  Srt := Unit
  Op := fun _ => ArityOp declared
  arity := fun {_} op => arityOpArity declared op

/-- Free pattern variables (`.fvar name`) act as declared 0-ary frame unknowns. -/
abbrev fvarDecl (declared : List (String × Nat)) : String → MetaArity (aritySignature declared) :=
  fun _ => ([], ())

def varOfNat : {d : Nat} → (i : Nat) → i < d → Var (List.replicate d ()) ()
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => .zero
  | _ + 1, i + 1, h => .succ (varOfNat i (Nat.lt_of_succ_lt_succ h))

def natOfUnitVar : {Γ : List Unit} → Var Γ () → Nat
  | _ :: _, .zero => 0
  | _ :: _, .succ v => natOfUnitVar v + 1

theorem natOfUnitVar_varOfNat : ∀ {d i : Nat} (h : i < d), natOfUnitVar (varOfNat i h) = i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg Nat.succ (natOfUnitVar_varOfNat (Nat.lt_of_succ_lt_succ h))

mutual
/-- Minimum enclosing binder depth needed to close every `.bvar` in a `Pattern`. -/
def maxBVarDepth : Pattern → Nat
  | .bvar i => i + 1
  | .fvar _ => 0
  | .apply _ args => maxBVarDepthList args
  | .lambda _ body => maxBVarDepth body - 1
  | .multiLambda n _ body => maxBVarDepth body - n
  | .subst body repl => max (maxBVarDepth body - 1) (maxBVarDepth repl)
  | .collection _ elems _ => maxBVarDepthList elems

def maxBVarDepthList : List Pattern → Nat
  | [] => 0
  | p :: ps => max (maxBVarDepth p) (maxBVarDepthList ps)
end

/-- Arity formation failure: `(constructorLabel, expectedArity, actualArity)`. -/
abbrev FormationError := String × Nat × Nat

/-- Find the first arity mismatch for `(label, actual)` in `declared`.
Plain non-dependent recursion so `cbv` reduces `declared` and `actual` eagerly. -/
def firstArityMismatch : List (String × Nat) → String → Nat → Option Nat
  | [], _, _ => none
  | (c, k) :: rest, label, actual =>
      if c = label then
        if actual = k then firstArityMismatch rest label actual else some k
      else firstArityMismatch rest label actual

theorem firstArityMismatch_none {declared : List (String × Nat)} {label : String} {actual : Nat}
    (h : firstArityMismatch declared label actual = none) :
    ∀ k, (label, k) ∈ declared → actual = k := by
  induction declared with
  | nil => intro _ hm; cases hm
  | cons p rest ih =>
      rcases p with ⟨c, k⟩
      unfold firstArityMismatch at h
      by_cases hEq : c = label
      · subst hEq
        simp only [↓reduceIte] at h
        by_cases hK : actual = k
        · subst hK
          simp only [↓reduceIte] at h
          intro k' hm
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1; rfl
          · exact ih h k' h2
        · simp only [hK, ↓reduceIte] at h; cases h
      · simp only [hEq, ↓reduceIte] at h
        intro k' hm
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1; exact absurd rfl hEq
        · exact ih h k' h2

theorem firstArityMismatch_ne_none {declared : List (String × Nat)} {label : String} {actual : Nat}
    (h : firstArityMismatch declared label actual ≠ none) :
    ∃ k, (label, k) ∈ declared ∧ actual ≠ k := by
  induction declared with
  | nil => exact absurd rfl h
  | cons p rest ih =>
      rcases p with ⟨c, k⟩
      unfold firstArityMismatch at h
      by_cases hEq : c = label
      · subst hEq
        simp only [↓reduceIte] at h
        by_cases hK : actual = k
        · subst hK
          simp only [↓reduceIte] at h
          obtain ⟨k', hk', hne⟩ := ih h
          exact ⟨k', List.mem_cons_of_mem _ hk', hne⟩
        · exact ⟨k, List.mem_cons_self, hK⟩
      · simp only [hEq, ↓reduceIte] at h
        obtain ⟨k', hk', hne⟩ := ih h
        exact ⟨k', List.mem_cons_of_mem _ hk', hne⟩

/-- Check whether `label` applied to `actual` arguments violates any entry of `declared`. -/
def checkArity (declared : List (String × Nat)) (label : String) (actual : Nat) :
    Except FormationError (PLift (∀ k, (label, k) ∈ declared → actual = k)) :=
  if h : firstArityMismatch declared label actual = none then
    .ok (PLift.up (firstArityMismatch_none h))
  else
    .error (label, (firstArityMismatch declared label actual).getD actual, actual)

/-- Context append identity for `List.replicate`. -/
theorem replicate_append_unit (k d : Nat) :
    List.replicate k () ++ List.replicate d () = List.replicate (k + d) () :=
  (List.replicate_add (a := ()) k d).symm

mutual
/-- Form an intrinsically arity-checked, scope-checked `OSLF.Binding.Term` from a `Pattern`.
Refuses immediately on any declared constructor with wrong arity. -/
def formPattern (declared : List (String × Nat)) :
    (d : Nat) → (p : Pattern) → maxBVarDepth p ≤ d →
      Except FormationError (Term (signature (aritySignature declared) (fvarDecl declared)) (List.replicate d ()) ())
  | d, .bvar i, h =>
      .ok (.var (varOfNat i (by simp [maxBVarDepth] at h; omega)))
  | _, .fvar x, _ =>
      .ok (.op (.inr (.mk x)) .nil)
  | d, .apply label args, h => do
      let ok ← checkArity declared label args.length
      let formed ← formPatternList declared d args (by simpa [maxBVarDepth] using h)
      return .op (.inl (.apply label args.length ok.down)) formed
  | d, .lambda name body, h => do
      let formed ← formPattern declared (1 + d) body (by simp [maxBVarDepth] at h; omega)
      return .op (.inl (.lambda name)) (.cons (castTermCtx (replicate_append_unit 1 d).symm formed) .nil)
  | d, .multiLambda n names body, h => do
      let formed ← formPattern declared (n + d) body (by simp [maxBVarDepth] at h; omega)
      return .op (.inl (.multiLambda n names)) (.cons (castTermCtx (replicate_append_unit n d).symm formed) .nil)
  | d, .subst body repl, h => do
      let hb : maxBVarDepth body ≤ 1 + d := by simp [maxBVarDepth] at h; omega
      let hr : maxBVarDepth repl ≤ d := by simp [maxBVarDepth] at h; omega
      let fb ← formPattern declared (1 + d) body hb
      let fr ← formPattern declared d repl hr
      return .op (.inl .subst)
        (.cons (castTermCtx (replicate_append_unit 1 d).symm fb) (.cons fr .nil))
  | d, .collection kind elems rest, h => do
      let formed ← formPatternList declared d elems (by simpa [maxBVarDepth] using h)
      return .op (.inl (.collection kind elems.length rest)) formed

def formPatternList (declared : List (String × Nat)) :
    (d : Nat) → (ps : List Pattern) → maxBVarDepthList ps ≤ d →
      Except FormationError
        (Args (signature (aritySignature declared) (fvarDecl declared)) (List.replicate ps.length ([], ())) (List.replicate d ()))
  | _, [], _ => .ok .nil
  | d, p :: ps, h => do
      have hp : maxBVarDepth p ≤ d := by simp [maxBVarDepthList] at h; omega
      have hps : maxBVarDepthList ps ≤ d := by simp [maxBVarDepthList] at h; omega
      let fp ← formPattern declared d p hp
      let fps ← formPatternList declared d ps hps
      return .cons fp fps
end

mutual
/-- Read back a formed `Term` over `aritySignature` (for any free-variable declaration family
`decl`) into a `Pattern`, losslessly preserving binder metadata, explicit substitutions,
collections, and free variables. -/
def readbackTerm {declared : List (String × Nat)}
    {decl : String → MetaArity (aritySignature declared)} :
    {Γ : Ctx (aritySignature declared)} → {s : (aritySignature declared).Srt} →
      Term (signature (aritySignature declared) decl) Γ s → Pattern
  | _, _, .var v => .bvar (natOfUnitVar v)
  | _, _, .op (.inr (.mk x)) _ => .fvar x
  | _, _, .op (.inl (.apply label _ _)) args => .apply label (readbackArgs args)
  | _, _, .op (.inl (.lambda name)) (.cons body .nil) => .lambda name (readbackTerm body)
  | _, _, .op (.inl (.multiLambda n names)) (.cons body .nil) => .multiLambda n names (readbackTerm body)
  | _, _, .op (.inl .subst) (.cons body (.cons repl .nil)) => .subst (readbackTerm body) (readbackTerm repl)
  | _, _, .op (.inl (.collection kind _ rest)) args => .collection kind (readbackArgs args) rest

def readbackArgs {declared : List (String × Nat)}
    {decl : String → MetaArity (aritySignature declared)} :
    {as : List (MetaArity (aritySignature declared))} → {Γ : Ctx (aritySignature declared)} →
      Args (signature (aritySignature declared) decl) as Γ →
      List Pattern
  | [], _, .nil => []
  | _ :: _, _, .cons head tail => readbackTerm head :: readbackArgs tail
end

theorem readbackTerm_castTermCtx {declared : List (String × Nat)}
    {decl : String → MetaArity (aritySignature declared)}
    {Γ Δ : Ctx (aritySignature declared)}
    {s : (aritySignature declared).Srt} (h : Γ = Δ)
    (t : Term (signature (aritySignature declared) decl) Γ s) :
    readbackTerm (castTermCtx h t) = readbackTerm t := by
  subst h
  rfl

theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual
/-- Exact roundtrip: reading back any successfully formed pattern recovers it verbatim. -/
theorem readback_formPattern (declared : List (String × Nat)) :
    ∀ (d : Nat) (p : Pattern) (h : maxBVarDepth p ≤ d) (t),
      formPattern declared d p h = .ok t → readbackTerm t = p
  | _, .bvar _, _, _, ok => by
      cases ok; exact congrArg Pattern.bvar (natOfUnitVar_varOfNat _)
  | _, .fvar _, _, _, ok => by cases ok; rfl
  | d, .apply label args, h, _, ok => by
      simp only [formPattern] at ok
      obtain ⟨_, _, ok⟩ := except_bind_eq_ok ok
      obtain ⟨formed, hf, ok⟩ := except_bind_eq_ok ok
      cases ok
      exact congrArg (Pattern.apply label) (readback_formPatternList declared d args _ formed hf)
  | d, .lambda name body, h, _, ok => by
      simp only [formPattern] at ok
      obtain ⟨formed, hf, ok⟩ := except_bind_eq_ok ok
      cases ok
      change Pattern.lambda name (readbackTerm (castTermCtx (replicate_append_unit 1 d).symm formed)) = _
      erw [readbackTerm_castTermCtx, readback_formPattern declared (1 + d) body _ formed hf]
  | d, .multiLambda n names body, h, _, ok => by
      simp only [formPattern] at ok
      obtain ⟨formed, hf, ok⟩ := except_bind_eq_ok ok
      cases ok
      change Pattern.multiLambda n names (readbackTerm (castTermCtx (replicate_append_unit n d).symm formed)) = _
      erw [readbackTerm_castTermCtx, readback_formPattern declared (n + d) body _ formed hf]
  | d, .subst body repl, h, _, ok => by
      simp only [formPattern] at ok
      obtain ⟨fb, hfb, ok⟩ := except_bind_eq_ok ok
      obtain ⟨fr, hfr, ok⟩ := except_bind_eq_ok ok
      cases ok
      change Pattern.subst (readbackTerm (castTermCtx (replicate_append_unit 1 d).symm fb)) (readbackTerm fr) = _
      erw [readbackTerm_castTermCtx, readback_formPattern declared (1 + d) body _ fb hfb,
        readback_formPattern declared d repl _ fr hfr]
  | d, .collection kind elems rest, h, _, ok => by
      simp only [formPattern] at ok
      obtain ⟨formed, hf, ok⟩ := except_bind_eq_ok ok
      cases ok
      exact congrArg (fun xs => Pattern.collection kind xs rest)
        (readback_formPatternList declared d elems _ formed hf)

theorem readback_formPatternList (declared : List (String × Nat)) :
    ∀ (d : Nat) (ps : List Pattern) (h : maxBVarDepthList ps ≤ d) (ts),
      formPatternList declared d ps h = .ok ts → readbackArgs ts = ps
  | _, [], _, _, ok => by cases ok; rfl
  | d, p :: ps, h, _, ok => by
      simp only [formPatternList] at ok
      obtain ⟨fp, hfp, ok⟩ := except_bind_eq_ok ok
      obtain ⟨fps, hfps, ok⟩ := except_bind_eq_ok ok
      cases ok
      exact congrArg₂ List.cons
        (readback_formPattern declared d p _ fp hfp)
        (readback_formPatternList declared d ps _ fps hfps)
end

mutual
/-- Every `.apply` node occurring anywhere in a pattern. -/
def allApplies : Pattern → List (String × Nat)
  | .bvar _ | .fvar _ => []
  | .apply c xs => (c, xs.length) :: allAppliesList xs
  | .lambda _ b | .multiLambda _ _ b => allApplies b
  | .subst b r => allApplies b ++ allApplies r
  | .collection _ xs _ => allAppliesList xs

def allAppliesList : List Pattern → List (String × Nat)
  | [] => []
  | p :: ps => allApplies p ++ allAppliesList ps
end

/-- Whole-signature arity well-formedness predicate for a pattern. -/
def ArityWellFormed (declared : List (String × Nat)) (p : Pattern) : Prop :=
  ∀ c actual expected, (c, actual) ∈ allApplies p → (c, expected) ∈ declared → actual = expected

/-- Forget the formed term payload, keeping only the formation outcome (`.ok ()` or exact error). -/
def exceptUnit {ε α : Type} : Except ε α → Except ε Unit
  | .error e => .error e
  | .ok _ => .ok ()

theorem exceptUnit_isOk {ε α : Type} (e : Except ε α) : (exceptUnit e).isOk = e.isOk := by
  cases e <;> rfl

mutual
/-- Non-dependent arity check matching `formPattern`'s exact left-to-right error order. -/
def checkPatternArity (declared : List (String × Nat)) : Pattern → Except FormationError Unit
  | .bvar _ | .fvar _ => .ok ()
  | .apply label args =>
      match firstArityMismatch declared label args.length with
      | some expected => .error (label, expected, args.length)
      | none => checkPatternArityList declared args
  | .lambda _ body | .multiLambda _ _ body => checkPatternArity declared body
  | .subst body repl =>
      match checkPatternArity declared body with
      | .error e => .error e
      | .ok () => checkPatternArity declared repl
  | .collection _ elems _ => checkPatternArityList declared elems

def checkPatternArityList (declared : List (String × Nat)) : List Pattern → Except FormationError Unit
  | [] => .ok ()
  | p :: ps =>
      match checkPatternArity declared p with
      | .error e => .error e
      | .ok () => checkPatternArityList declared ps
end

mutual
/-- `formPattern` and `checkPatternArity` produce identical formation outcomes and exact error payloads. -/
theorem formPattern_exceptUnit (declared : List (String × Nat)) :
    ∀ (d : Nat) (p : Pattern) (h : maxBVarDepth p ≤ d),
      exceptUnit (formPattern declared d p h) = checkPatternArity declared p
  | _, .bvar _, _ => rfl
  | _, .fvar _, _ => rfl
  | d, .apply label args, h => by
      simp only [formPattern, checkPatternArity, bind, Except.bind, pure, Except.pure]
      cases hc : checkArity declared label args.length with
      | error e =>
          unfold checkArity at hc; split at hc
          · cases hc
          · rename_i hne
            cases hm : firstArityMismatch declared label args.length with
            | none => exact absurd hm hne
            | some expected => rw [hm] at hc; cases hc; rfl
      | ok ok =>
          unfold checkArity at hc; split at hc
          · rename_i hm; rw [hm]
            have ih := formPatternList_exceptUnit declared d args (by simpa [maxBVarDepth] using h)
            cases hf : formPatternList declared d args (by simpa [maxBVarDepth] using h) <;>
              (rw [hf] at ih; simpa [exceptUnit] using ih)
          · cases hc
  | d, .lambda name body, h => by
      simp only [formPattern, checkPatternArity, bind, Except.bind, pure, Except.pure]
      have ih := formPattern_exceptUnit declared (1 + d) body (by simp [maxBVarDepth] at h; omega)
      cases hf : formPattern declared (1 + d) body (by simp [maxBVarDepth] at h; omega) <;>
        (rw [hf] at ih; simpa [exceptUnit] using ih)
  | d, .multiLambda n names body, h => by
      simp only [formPattern, checkPatternArity, bind, Except.bind, pure, Except.pure]
      have ih := formPattern_exceptUnit declared (n + d) body (by simp [maxBVarDepth] at h; omega)
      cases hf : formPattern declared (n + d) body (by simp [maxBVarDepth] at h; omega) <;>
        (rw [hf] at ih; simpa [exceptUnit] using ih)
  | d, .subst body repl, h => by
      simp only [formPattern, checkPatternArity, bind, Except.bind, pure, Except.pure]
      have ihb := formPattern_exceptUnit declared (1 + d) body (by simp [maxBVarDepth] at h; omega)
      have ihr := formPattern_exceptUnit declared d repl (by simp [maxBVarDepth] at h; omega)
      cases hfb : formPattern declared (1 + d) body (by simp [maxBVarDepth] at h; omega) with
      | error e => rw [hfb] at ihb; rw [← ihb]; rfl
      | ok fb =>
          rw [hfb] at ihb; rw [← ihb]; simp only [exceptUnit]
          cases hfr : formPattern declared d repl (by simp [maxBVarDepth] at h; omega) <;>
            (rw [hfr] at ihr; simpa [exceptUnit] using ihr)
  | d, .collection kind elems rest, h => by
      simp only [formPattern, checkPatternArity, bind, Except.bind, pure, Except.pure]
      have ih := formPatternList_exceptUnit declared d elems (by simpa [maxBVarDepth] using h)
      cases hf : formPatternList declared d elems (by simpa [maxBVarDepth] using h) <;>
        (rw [hf] at ih; simpa [exceptUnit] using ih)

theorem formPatternList_exceptUnit (declared : List (String × Nat)) :
    ∀ (d : Nat) (ps : List Pattern) (h : maxBVarDepthList ps ≤ d),
      exceptUnit (formPatternList declared d ps h) = checkPatternArityList declared ps
  | _, [], _ => rfl
  | d, p :: ps, h => by
      simp only [formPatternList, checkPatternArityList, bind, Except.bind, pure, Except.pure]
      have ihp := formPattern_exceptUnit declared d p (by simp [maxBVarDepthList] at h; omega)
      have ihps := formPatternList_exceptUnit declared d ps (by simp [maxBVarDepthList] at h; omega)
      cases hfp : formPattern declared d p (by simp [maxBVarDepthList] at h; omega) with
      | error e => rw [hfp] at ihp; rw [← ihp]; rfl
      | ok fp =>
          rw [hfp] at ihp; rw [← ihp]; simp only [exceptUnit]
          cases hfps : formPatternList declared d ps (by simp [maxBVarDepthList] at h; omega) <;>
            (rw [hfps] at ihps; simpa [exceptUnit] using ihps)
end

mutual
/-- Exact formation characterization on the non-dependent `checkPatternArity`. -/
theorem checkPatternArity_isOk_iff (declared : List (String × Nat)) :
    ∀ (p : Pattern), (checkPatternArity declared p).isOk = true ↔ ArityWellFormed declared p
  | .bvar _ | .fvar _ => by simp [checkPatternArity, Except.isOk, Except.toBool, ArityWellFormed, allApplies]
  | .apply label args => by
      unfold checkPatternArity
      cases hm : firstArityMismatch declared label args.length with
      | some expected =>
          simp only [Except.isOk, Except.toBool, Bool.false_eq_true, false_iff]
          intro wf
          obtain ⟨k, hmem, hne⟩ := firstArityMismatch_ne_none (by rw [hm]; exact Option.some_ne_none _)
          exact hne (wf label args.length k (by simp [allApplies]) hmem)
      | none =>
          rw [checkPatternArityList_isOk_iff declared args]
          constructor
          · intro hArgs c a ex mem hd
            simp only [allApplies, List.mem_cons, Prod.mk.injEq] at mem
            rcases mem with ⟨rfl, rfl⟩ | mr
            · exact firstArityMismatch_none hm ex hd
            · exact hArgs c a ex mr hd
          · intro wf c a ex mr hd
            exact wf c a ex (by simp [allApplies, mr]) hd
  | .lambda _ body | .multiLambda _ _ body => by
      simpa [checkPatternArity, ArityWellFormed, allApplies] using checkPatternArity_isOk_iff declared body
  | .subst body repl => by
      have ihb := checkPatternArity_isOk_iff declared body
      have ihr := checkPatternArity_isOk_iff declared repl
      rw [checkPatternArity]
      cases hb : checkPatternArity declared body with
      | error _ =>
          rw [hb] at ihb
          simp only [Except.isOk, Except.toBool, Bool.false_eq_true, false_iff] at ihb ⊢
          exact fun wf => ihb fun c a ex m hd => wf c a ex (by simp [allApplies, m]) hd
      | ok u =>
          cases u; rw [hb] at ihb; rw [ihr]
          simp only [ArityWellFormed, allApplies, List.mem_append]
          exact ⟨fun hr c a ex m hd => m.elim (ihb.mp rfl c a ex · hd) (hr c a ex · hd),
            fun h c a ex m hd => h c a ex (.inr m) hd⟩
  | .collection _ elems _ => by
      simpa [checkPatternArity, ArityWellFormed, allApplies] using checkPatternArityList_isOk_iff declared elems

theorem checkPatternArityList_isOk_iff (declared : List (String × Nat)) :
    ∀ (ps : List Pattern),
      (checkPatternArityList declared ps).isOk = true ↔
        ∀ c actual expected, (c, actual) ∈ allAppliesList ps → (c, expected) ∈ declared → actual = expected
  | [] => by simp [checkPatternArityList, Except.isOk, Except.toBool, allAppliesList]
  | p :: ps => by
      have ihp := checkPatternArity_isOk_iff declared p
      have ihps := checkPatternArityList_isOk_iff declared ps
      rw [checkPatternArityList]
      cases hp : checkPatternArity declared p with
      | error _ =>
          rw [hp] at ihp
          simp only [Except.isOk, Except.toBool, Bool.false_eq_true, false_iff] at ihp ⊢
          exact fun wf => ihp fun c a ex m hd => wf c a ex (by simp [allAppliesList, m]) hd
      | ok u =>
          cases u; rw [hp] at ihp; rw [ihps]
          simp only [allAppliesList, List.mem_append]
          exact ⟨fun hps c a ex m hd => m.elim (ihp.mp rfl c a ex · hd) (hps c a ex · hd),
            fun h c a ex m hd => h c a ex (.inr m) hd⟩
end

/-- Exact formation characterization: `formPattern` succeeds iff every applied
declared constructor has its declared arity. -/
theorem formPattern_isOk_iff (declared : List (String × Nat))
    (d : Nat) (p : Pattern) (h : maxBVarDepth p ≤ d) :
    (formPattern declared d p h).isOk = true ↔ ArityWellFormed declared p := by
  rw [← exceptUnit_isOk, formPattern_exceptUnit]
  exact checkPatternArity_isOk_iff declared p

theorem formPatternList_isOk_iff (declared : List (String × Nat))
    (d : Nat) (ps : List Pattern) (h : maxBVarDepthList ps ≤ d) :
    (formPatternList declared d ps h).isOk = true ↔
      ∀ c actual expected, (c, actual) ∈ allAppliesList ps → (c, expected) ∈ declared → actual = expected := by
  rw [← exceptUnit_isOk, formPatternList_exceptUnit]
  exact checkPatternArityList_isOk_iff declared ps

/-! ## Executing any `DerivedSigMor` on `Pattern`s -/

theorem mapDeclaration_fvarDecl {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt)) :
    F.mapDeclaration (fvarDecl src) = fvarDecl tgt := by
  funext _
  rfl

/-- Act on a `Pattern` via `formPattern → DerivedSigMor.mapTerm → readbackTerm`.
Any ill-formed application of a declared constructor fails at formation. -/
def applyErased {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt)) (p : Pattern) :
    Except FormationError Pattern := do
  let d := maxBVarDepth p
  let t ← formPattern src d p (Nat.le_refl _)
  return readbackTerm (F.mapTerm (fvarDecl src) (mapVar F.sortMap) t)

theorem applyErased_isOk_iff {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt)) (p : Pattern) :
    (applyErased F p).isOk = true ↔ ArityWellFormed src p := by
  unfold applyErased
  simp only [bind, Except.bind, pure, Except.pure]
  have hf := formPattern_isOk_iff src (maxBVarDepth p) p (Nat.le_refl _)
  cases h : formPattern src (maxBVarDepth p) p (Nat.le_refl _) <;>
    simpa [h, Except.isOk, Except.toBool] using hf

/-! ## Building `DerivedSigMor` templates for all source constructs -/

/-- A flat metavariable slot `M[idx]` whose binder list is empty and sort is `s`. -/
def metaSlotTerm {U : Signature} {M : List (MetaArity U)} (idx : Fin M.length)
    {s : U.Srt} (hBind : (M.get idx).1 = []) (hSort : (M.get idx).2 = s) :
    Term (withMetas U M) [] s :=
  have hArity : ([] : List (MetaArity U)) = (M.get idx).1.map (fun b => ([], b)) := by
    rw [hBind]; rfl
  castTermSort hSort
    (Term.op (S := withMetas U M) (.inr (MetaOp.mk idx))
      (castArgsArity (T := withMetas U M) hArity .nil))

/-- The flat slot term `slot_i` in a `DerivedSigMor` template with flat slot arities. -/
def flatSlot {U : Signature} {slots : List U.Srt} (i : Fin slots.length) :
    Term (withMetas U (slots.map fun s => ([], s))) [] (slots.get i) :=
  let idx : Fin (slots.map fun s => ([], s)).length := ⟨i.val, by simp⟩
  metaSlotTerm idx (by simp [idx]) (by simp [idx])

/-- Slot `i` in an arity-signature template of `n` flat slots. -/
def unitSlot {declared : List (String × Nat)} {n : Nat} (i : Fin n) :
    Term (withMetas (aritySignature declared) (List.replicate n ([], ()))) [] () :=
  let M : List (MetaArity (aritySignature declared)) := List.replicate n ([], ())
  let idx : Fin M.length := ⟨i.val, by simp [M]⟩
  have hget : M.get idx = ([], ()) := by
    simp [M, idx, List.get_eq_getElem]
    rfl
  metaSlotTerm (U := aritySignature declared) (M := M) idx
    (congrArg Prod.fst hget) (congrArg Prod.snd hget)

/-- Assemble flat template arguments for `n` unit slots from an index list. -/
def unitSlotArgs {declared : List (String × Nat)} {n : Nat} :
    (indices : List (Fin n)) →
      Args (withMetas (aritySignature declared) (List.replicate n ([], ())))
        (List.replicate indices.length ([], ())) []
  | [] => .nil
  | i :: is => .cons (unitSlot i) (unitSlotArgs is)

/-! ## Slot plans for replacements -/

/-- Parameter name of a `TermParam`. -/
def paramName : TermParam → String
  | .simple name _ => name
  | .abstractionNamed _ name _ => name
  | .multiAbstractionNamed _ name _ => name

/-- Check whether `new` permutes `old`'s parameter names bijectively. -/
def namedArguments? (old new : GrammarRule) : Bool :=
  let oldNames := old.params.map paramName
  let newNames := new.params.map paramName
  newNames.length == oldNames.length && newNames.all oldNames.contains && newNames.Nodup

/-- Verified replacement plan: either a typed permutation of parameter positions
or homogeneous binary-to-collection packing. Every field is determined uniquely by `(old, new)`. -/
inductive ReplacementPlan (old new : GrammarRule) where
  | permute
      (oldSlots newSlots : List ValueSort)
      (hOld : paramSlots old.params = some oldSlots)
      (hNew : paramSlots new.params = some newSlots)
      (hCat : old.category = new.category)
      (hNamed : namedArguments? old new = true)
      (hBare : usesBareCollection? old = usesBareCollection? new)
      (positions : List (Fin oldSlots.length))
      (hLen : positions.length = newSlots.length)
      (hPos : positions.map Fin.val = (new.params.map paramName).map (old.params.map paramName).idxOf)
      (hSorts : ∀ (j : Fin newSlots.length),
        oldSlots.get (positions.get ⟨j.val, hLen.symm ▸ j.isLt⟩) = newSlots.get j)
  | pack
      (kind : CollType) (elem : String) (pName : String)
      (hCat : old.category = new.category)
      (hNotNamed : namedArguments? old new = false)
      (hElem : old.category = elem)
      (hOld : paramSlots old.params = some [.expr (.base elem), .expr (.base elem)])
      (hNew : new.params = [.simple pName (.collection kind (.base elem))])

/-- Every replacement plan preserves the result category. -/
theorem ReplacementPlan.category_eq {old new : GrammarRule} (plan : ReplacementPlan old new) :
    old.category = new.category := by
  cases plan with
  | permute _ _ _ _ hCat _ _ _ _ _ _ => exact hCat
  | pack _ _ _ hCat _ _ _ _ => exact hCat

/-- Any two `ReplacementPlan old new`s are equal: the plan is canonically determined by `(old, new)`. -/
theorem ReplacementPlan.eq {old new : GrammarRule} (p q : ReplacementPlan old new) : p = q := by
  cases p with
  | permute o1 n1 hO1 hN1 hC1 hNm1 hB1 pos1 hL1 hP1 hS1 =>
      cases q with
      | pack _ _ _ _ hNotNm _ _ _ => exact absurd hNm1 (by simp [hNotNm])
      | permute o2 n2 hO2 hN2 hC2 hNm2 hB2 pos2 hL2 hP2 hS2 =>
          have ho : o1 = o2 := Option.some.inj (hO1.symm.trans hO2)
          have hn : n1 = n2 := Option.some.inj (hN1.symm.trans hN2)
          subst ho; subst hn
          have hpos : pos1 = pos2 :=
            List.map_injective_iff.mpr Fin.val_injective (hP1.trans hP2.symm)
          subst hpos
          rfl
  | pack k1 e1 p1 hC1 hNot1 hE1 hO1 hN1 =>
      cases q with
      | permute _ _ _ _ _ hNm _ _ _ _ _ => exact absurd hNm (by simp [hNot1])
      | pack k2 e2 p2 hC2 hNot2 hE2 hO2 hN2 =>
          have hEq := hN1.symm.trans hN2
          cases hEq
          rfl

instance {old new : GrammarRule} : Subsingleton (ReplacementPlan old new) :=
  ⟨ReplacementPlan.eq⟩

/-- Child occurrence address relocation induced directly by a `ReplacementPlan`. -/
def ReplacementPlan.childPath {old new : GrammarRule} :
    ReplacementPlan old new → Nat → Option (List Nat)
  | .permute _ _ _ _ _ _ _ positions _ _ _, i =>
      (positions.findIdx? fun p => p.val == i).map fun pos => [pos]
  | .pack _ _ _ _ _ _ _ _, i =>
      if i < 2 then some [0, i] else none

/-- Build typed template arguments for a `ReplacementPlan.permute`. -/
def buildPermuteTypedArgs {tgt : List GrammarRule}
    {oldSlots : List ValueSort} :
    (targetSlots : List ValueSort) →
    (positions : List (Fin oldSlots.length)) →
    (hLen : positions.length = targetSlots.length) →
    (hSorts : ∀ (j : Fin targetSlots.length),
      oldSlots.get (positions.get ⟨j.val, hLen.symm ▸ j.isLt⟩) = targetSlots.get j) →
    Args (withMetas (typedSignature tgt) (oldSlots.map fun s => ([], s)))
      (targetSlots.map fun s => ([], s)) []
  | [], [], _, _ => .nil
  | t :: ts, p :: ps, hLen, hSorts =>
      have h0 : oldSlots.get p = t := hSorts ⟨0, Nat.succ_pos _⟩
      have hRest : ps.length = ts.length := Nat.succ.inj hLen
      .cons (castTermSort h0 (flatSlot (U := typedSignature tgt) p))
        (buildPermuteTypedArgs ts ps hRest fun j => hSorts ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Build the `DerivedSigMor` template for a replacement rule in `typedSignature`. -/
def replacementTypedTemplate {tgt : List GrammarRule} {old new : GrammarRule}
    (plan : ReplacementPlan old new)
    (newIdx : Fin tgt.length)
    (hCatEq : (tgt.get newIdx).category = new.category)
    (hParamsEq : (tgt.get newIdx).params = new.params)
    {oldSlots : List ValueSort} (hOld : paramSlots old.params = some oldSlots) :
    Term (withMetas (typedSignature tgt) (oldSlots.map fun s => ([], s))) [] (.expr (.base old.category)) :=
  match plan with
  | .permute oS nS hO hN hCat _ _ positions hLen _ hSorts =>
      have hSame : oS.map (fun s => ([], s)) = oldSlots.map (fun s => ([], s)) :=
        congrArg (List.map fun s => ([], s)) (Option.some.inj (hO.symm.trans hOld))
      have hN' : paramSlots (tgt.get newIdx).params = some nS := hParamsEq.symm ▸ hN
      have hRes : ValueSort.expr (.base (tgt.get newIdx).category) = .expr (.base old.category) := by
        rw [hCatEq, hCat]
      castTemplateSlots hSame <| castTermSort hRes <|
        Term.op (S := withMetas (typedSignature tgt) (oS.map fun s => ([], s)))
          (.inl (.ctor newIdx nS hN'))
          (buildPermuteTypedArgs nS positions hLen hSorts)
  | .pack kind elem _ hCat _ _ hO hNew =>
      let pairSlots : List ValueSort := [.expr (.base elem), .expr (.base elem)]
      have hSame : pairSlots.map (fun s => ([], s)) = oldSlots.map (fun s => ([], s)) :=
        congrArg (List.map fun s => ([], s)) (Option.some.inj (hO.symm.trans hOld))
      have hNewSlots : paramSlots (tgt.get newIdx).params = some [.expr (.collection kind (.base elem))] := by
        rw [hParamsEq, hNew]; rfl
      have hRes : ValueSort.expr (.base (tgt.get newIdx).category) = .expr (.base old.category) := by
        rw [hCatEq, hCat]
      let M := pairSlots.map fun s => ([], s)
      let s0 : Term (withMetas (typedSignature tgt) M) [] (.expr (.base elem)) :=
        flatSlot (U := typedSignature tgt) (slots := pairSlots) ⟨0, Nat.zero_lt_succ 1⟩
      let s1 : Term (withMetas (typedSignature tgt) M) [] (.expr (.base elem)) :=
        flatSlot (U := typedSignature tgt) (slots := pairSlots) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      let packed : Term (withMetas (typedSignature tgt) M) [] (.expr (.collection kind (.base elem))) :=
        Term.op (S := withMetas (typedSignature tgt) M)
          (.inl (.coll kind 2 none (.base elem)))
          (.cons s0 (.cons s1 .nil))
      castTemplateSlots hSame <| castTermSort hRes <|
        Term.op (S := withMetas (typedSignature tgt) M)
          (.inl (.ctor newIdx [.expr (.collection kind (.base elem))] hNewSlots))
          (.cons packed .nil)

/-- Look up a parameter name in `oldNames`, returning its bounded index. -/
def findParamPos (oldNames : List String) (n : Nat) (name : String) : Option (Fin n) :=
  if hLt : oldNames.idxOf name < n then some ⟨oldNames.idxOf name, hLt⟩ else none

theorem mapM_findParamPos_vals (oldNames : List String) (n : Nat) :
    ∀ (names : List String) (positions : List (Fin n)),
      names.mapM (findParamPos oldNames n) = some positions →
      positions.map Fin.val = names.map oldNames.idxOf
  | [], positions, h => by simp at h; subst h; rfl
  | x :: xs, positions, h => by
      simp only [List.mapM_cons, bind, Option.bind, pure] at h
      cases hx : findParamPos oldNames n x with
      | none => rw [hx] at h; cases h
      | some p =>
          rw [hx] at h
          cases hrest : xs.mapM (findParamPos oldNames n) with
          | none => rw [hrest] at h; cases h
          | some rest =>
              rw [hrest] at h; cases h
              unfold findParamPos at hx
              split at hx
              · cases hx
                simp [mapM_findParamPos_vals oldNames n xs rest hrest]
              · cases hx

theorem mapM_findParamPos_complete (oldNames : List String) (n : Nat) :
    ∀ (names : List String) (positions : List (Fin n)),
      positions.map Fin.val = names.map oldNames.idxOf →
      names.mapM (findParamPos oldNames n) = some positions
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, p :: ps, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      have hLt : oldNames.idxOf x < n := h.1 ▸ p.isLt
      have hp : (⟨oldNames.idxOf x, hLt⟩ : Fin n) = p := Fin.ext h.1.symm
      have hx : findParamPos oldNames n x = some p := by
        unfold findParamPos
        simp only [hLt, ↓reduceDIte, hp]
      simp only [List.mapM_cons, hx, mapM_findParamPos_complete oldNames n xs ps h.2,
        bind, Option.bind, pure]

/-- Check and build a `ReplacementPlan` from `old` and `new` grammar rules. -/
def buildReplacementPlan (old new : GrammarRule) : Option (ReplacementPlan old new) :=
  if hCat : old.category = new.category then
    if hNamed : namedArguments? old new = true then
      if hBare : usesBareCollection? old = usesBareCollection? new then
        match paramSlots old.params, paramSlots new.params with
        | some oldSlots, some newSlots =>
            if hOld : paramSlots old.params = some oldSlots then
              if hNew : paramSlots new.params = some newSlots then
                let oldNames := old.params.map paramName
                let newNames := new.params.map paramName
                match newNames.mapM (findParamPos oldNames oldSlots.length) with
                | none => none
                | some positions =>
                    if hPosMap : newNames.mapM (findParamPos oldNames oldSlots.length) = some positions then
                      if hLen : positions.length = newSlots.length then
                        if hSorts : ∀ (j : Fin newSlots.length),
                            oldSlots.get (positions.get ⟨j.val, hLen.symm ▸ j.isLt⟩) = newSlots.get j then
                          some (.permute oldSlots newSlots hOld hNew hCat hNamed hBare positions hLen
                            (mapM_findParamPos_vals oldNames oldSlots.length newNames positions hPosMap) hSorts)
                        else none
                      else none
                    else none
              else none
            else none
        | _, _ => none
      else none
    else
      have hNotNamed : namedArguments? old new = false := Bool.eq_false_iff.mpr hNamed
      match new.params with
      | [.simple pName (.collection kind (.base elem))] =>
          if hNew : new.params = [.simple pName (.collection kind (.base elem))] then
            if hElem : old.category = elem then
              if hOld : paramSlots old.params = some [.expr (.base elem), .expr (.base elem)] then
                some (.pack kind elem pName hCat hNotNamed hElem hOld hNew)
              else none
            else none
          else none
      | _ => none
  else none

/-- Every `ReplacementPlan old new` is returned by `buildReplacementPlan old new`. -/
theorem buildReplacementPlan_complete {old new : GrammarRule} (plan : ReplacementPlan old new) :
    buildReplacementPlan old new = some plan := by
  cases plan with
  | permute oldSlots newSlots hOld hNew hCat hNamed hBare positions hLen hPos hSorts =>
      unfold buildReplacementPlan
      have hM := mapM_findParamPos_complete (old.params.map paramName) oldSlots.length
        (new.params.map paramName) positions hPos
      simp only [hCat, hNamed, hBare, ↓reduceDIte, hOld, hNew, hM, hLen]
      rw [dite_eq_left_of_eq_true (eq_true hSorts)]
  | pack kind elem pName hCat hNotNamed hElem hOld hNew =>
      unfold buildReplacementPlan
      simp only [hCat, hNotNamed, Bool.false_eq_true, ↓reduceDIte, hNew]
      have hElem' : new.category = elem := hCat.symm.trans hElem
      simp only [hElem', hOld, ↓reduceDIte]

/-- Build the `DerivedSigMor` template in `aritySignature` for a `ReplacementPlan`. -/
def replacementErasedTemplate {tgt : List (String × Nat)} {old new : GrammarRule}
    (plan : ReplacementPlan old new)
    (hNewOk : ∀ k, (new.label, k) ∈ tgt → new.params.length = k) :
    Term (withMetas (aritySignature tgt) (List.replicate old.params.length ([], ()))) [] () :=
  match plan with
  | .permute oldSlots newSlots hOld hNew _ _ _ positions hLen _ _ =>
      have hOldLen : oldSlots.length = old.params.length := paramSlots_length hOld
      have hNewLen : newSlots.length = new.params.length := paramSlots_length hNew
      let pos' : List (Fin old.params.length) := positions.map fun p => ⟨p.val, hOldLen ▸ p.isLt⟩
      have hPosLen : pos'.length = new.params.length := by
        simp [pos', hLen, hNewLen]
      Term.op (S := withMetas (aritySignature tgt) (List.replicate old.params.length ([], ())))
        (.inl (.apply new.label new.params.length hNewOk))
        (castArgsArity (T := withMetas (aritySignature tgt) (List.replicate old.params.length ([], ())))
          (congrArg (fun k => List.replicate k ([], ())) hPosLen) (unitSlotArgs pos'))
  | .pack kind _ _ _ _ _ hOld hNew =>
      have hOldLen : List.replicate 2 ([], ()) = List.replicate old.params.length ([], ()) :=
        congrArg (fun k => List.replicate k ([], ())) (by simpa using paramSlots_length hOld)
      have hNewLen : new.params.length = 1 := by simp [hNew]
      let M := List.replicate 2 ([], ())
      let packed : Term (withMetas (aritySignature tgt) M) [] () :=
        Term.op (S := withMetas (aritySignature tgt) M)
          (.inl (.collection kind 2 none))
          (.cons (unitSlot (n := 2) ⟨0, by decide⟩) (.cons (unitSlot (n := 2) ⟨1, by decide⟩) .nil))
      castTemplateSlots hOldLen <|
        Term.op (S := withMetas (aritySignature tgt) M)
          (.inl (.apply new.label 1 (hNewLen ▸ hNewOk)))
          (.cons packed .nil)

/-- Standard unit-reference renaming on `GrammarRule.algebra?`. -/
def renameUnitInAlgebra (old new : String) (rule : GrammarRule) : GrammarRule :=
  { rule with
    algebra? := rule.algebra?.map fun alg =>
      { alg with unit := alg.unit.map (renameName old new) } }

/-- Target grammar rules produced by replacing `old` with `new`. -/
def replaceRules (rules : List GrammarRule) (old new : GrammarRule) : List GrammarRule :=
  rules.map fun g =>
    if g.label == old.label then renameUnitInAlgebra old.label new.label new
    else renameUnitInAlgebra old.label new.label g

/-- Source arities checked for a replacement: includes `(new.label, new.params.length)`
whenever `new.label ≠ old.label` so an undeclared pre-existing use of `new.label`
at the wrong arity cannot become ill-formed in the target. -/
def replacementSourceArities (rules : List GrammarRule) (old new : GrammarRule) : List (String × Nat) :=
  if new.label == old.label then declaredArities rules
  else (new.label, new.params.length) :: declaredArities rules

theorem mapArities_id_eq {A : Type} (xs : List (List A × A)) : mapArities id xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨bs, s⟩
      simpa [mapArities, mapArity] using ih

/-- Strict identity-sort template for any operator `op : U.Op s` applied to its generic arguments. -/
def strictTemplate {U : Signature} {s : U.Srt} (op : U.Op s) :
    Term (withMetas U (mapArities id (U.arity op))) [] s :=
  castTemplateSlots (mapArities_id_eq _).symm <|
    Term.op (S := withMetas U (U.arity op)) (.inl op) (DerivedSigMor.genericArgs (U := U) (U.arity op))

/-- Build the typed `DerivedSigMor` for a replacement. -/
def replacementTypedMor (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hMatch : ∀ (idx : Fin rules.length), (rules.get idx).label = old.label → rules.get idx = old) :
    DerivedSigMor (typedSignature rules) (typedSignature (replaceRules rules old new)) where
  sortMap := id
  template := fun {s} op =>
    let tgt := replaceRules rules old new
    have hLen : tgt.length = rules.length := by simp [tgt, replaceRules]
    match op with
    | .ctor idx slots ok =>
        let idx' : Fin tgt.length := ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hLen.symm⟩
        if hLbl : (rules.get idx).label = old.label then
          have hEq : rules.get idx = old := hMatch idx hLbl
          have hLbl' : rules[idx.val].label = old.label := by simpa [List.get_eq_getElem] using hLbl
          have hAt : tgt.get idx' = renameUnitInAlgebra old.label new.label new := by
            simp only [tgt, idx', replaceRules, List.get_eq_getElem, List.getElem_map, hLbl',
              beq_self_eq_true, ↓reduceIte]
          have hCatSrc : ValueSort.expr (.base old.category) = .expr (.base (rules.get idx).category) := by
            rw [hEq]
          castTemplateSlots (mapArities_id_eq _).symm <| castTermSort hCatSrc <|
            replacementTypedTemplate plan idx' (by rw [hAt]; rfl) (by rw [hAt]; rfl) (hEq ▸ ok)
        else
          have hLbl' : rules[idx.val].label ≠ old.label := by simpa [List.get_eq_getElem] using hLbl
          have hAt : tgt.get idx' = renameUnitInAlgebra old.label new.label (rules.get idx) := by
            simp only [tgt, idx', replaceRules, List.get_eq_getElem, List.getElem_map, hLbl',
              beq_iff_eq, ↓reduceIte]
          have hCat : ValueSort.expr (.base (tgt.get idx').category) = .expr (.base (rules.get idx).category) := by
            rw [hAt]; rfl
          have hOk' : paramSlots (tgt.get idx').params = some slots := (show (tgt.get idx').params = (rules.get idx).params by rw [hAt]; rfl).symm ▸ ok
          castTermSort hCat (strictTemplate (U := typedSignature tgt) (.ctor idx' slots hOk'))
    | .coll k count rest elem => strictTemplate (U := typedSignature tgt) (.coll k count rest elem)
    | .lam name dom cod => strictTemplate (U := typedSignature tgt) (.lam name dom cod)
    | .mlam n names dom cod => strictTemplate (U := typedSignature tgt) (.mlam n names dom cod)
    | .subst dom cod => strictTemplate (U := typedSignature tgt) (.subst dom cod)

/-- Template action on each `ArityOp` for `replacementErasedMor`. -/
def replacementErasedOpTemplate (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label) :
    (op : ArityOp (replacementSourceArities rules old new)) →
      Term (withMetas (aritySignature (declaredArities (replaceRules rules old new)))
        (mapArities id (arityOpArity (replacementSourceArities rules old new) op))) [] ()
  | .apply label n ok =>
      let src := replacementSourceArities rules old new
      let tgt := declaredArities (replaceRules rules old new)
      have hSub : ∀ p, p ∈ declaredArities rules → p ∈ src := by
        intro p hp; unfold src replacementSourceArities; split
        · exact hp
        · exact List.mem_cons_of_mem _ hp
      have hNewOk : ∀ k, (new.label, k) ∈ tgt → new.params.length = k := by
        intro k mem
        simp only [tgt, declaredArities, replaceRules, List.mem_map] at mem
        obtain ⟨_, ⟨r, hr, rfl⟩, heq⟩ := mem
        by_cases hl : r.label = old.label
        · simp only [hl, beq_self_eq_true, ↓reduceIte, renameUnitInAlgebra, Prod.mk.injEq] at heq; exact heq.2
        · simp only [hl, beq_iff_eq, ↓reduceIte, renameUnitInAlgebra, Prod.mk.injEq] at heq
          exact (hl (hFresh r hr heq.1)).elim
      if hLbl : label = old.label then
        have hn : List.replicate old.params.length ([], ()) = mapArities id (List.replicate n ([], ())) := by
          rw [mapArities_id_eq, ok old.params.length (hSub _ (hLbl ▸ hPresent))]
        castTemplateSlots hn (replacementErasedTemplate plan hNewOk)
      else
        have hKeepOk : ∀ k, (label, k) ∈ tgt → n = k := by
          intro k mem
          simp only [tgt, declaredArities, replaceRules, List.mem_map] at mem
          obtain ⟨_, ⟨r, hr, rfl⟩, heq⟩ := mem
          by_cases hrOld : r.label = old.label
          · simp only [hrOld, beq_self_eq_true, ↓reduceIte, renameUnitInAlgebra, Prod.mk.injEq] at heq
            have hNeq : new.label ≠ old.label := fun hSame => hLbl (heq.1.symm.trans hSame)
            exact (ok new.params.length (heq.1 ▸ (by simp [replacementSourceArities, hNeq]))).trans heq.2
          · simp only [hrOld, beq_iff_eq, ↓reduceIte, renameUnitInAlgebra, Prod.mk.injEq] at heq
            exact ok k (hSub _ (List.mem_map.mpr ⟨r, hr, Prod.ext heq.1 heq.2⟩))
        strictTemplate (U := aritySignature tgt) (s := ()) (.apply label n hKeepOk)
  | .lambda name =>
      strictTemplate (U := aritySignature (declaredArities (replaceRules rules old new))) (s := ()) (.lambda name)
  | .multiLambda n names =>
      strictTemplate (U := aritySignature (declaredArities (replaceRules rules old new))) (s := ()) (.multiLambda n names)
  | .subst =>
      strictTemplate (U := aritySignature (declaredArities (replaceRules rules old new))) (s := ()) .subst
  | .collection kind count rest =>
      strictTemplate (U := aritySignature (declaredArities (replaceRules rules old new))) (s := ()) (.collection kind count rest)

/-- Build the arity-scoped `DerivedSigMor` for a replacement (zero sorry, handles both
`new.label = old.label` and fresh `new.label ≠ old.label`). -/
def replacementErasedMor (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label) :
    DerivedSigMor (aritySignature (replacementSourceArities rules old new))
      (aritySignature (declaredArities (replaceRules rules old new))) where
  sortMap := id
  template := fun {_} op => replacementErasedOpTemplate rules old new plan hPresent hFresh op

/-! ## Strict `SigMor` builders for sort renaming and import inclusion -/

/-- Strict signature morphism for sort renaming (`export old as new`). -/
def renameSigMor (rules : List GrammarRule) (old new : String) :
    SigMor (typedSignature rules) (typedSignature (rules.map (renameGrammarRuleSort old new))) where
  sortMap := renameValueSort old new
  opMap := fun {s} op =>
    let tgt := rules.map (renameGrammarRuleSort old new)
    have hLen : tgt.length = rules.length := by simp [tgt]
    match op with
    | .ctor idx slots ok =>
        let idx' : Fin tgt.length := ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hLen.symm⟩
        have hAt : tgt.get idx' = renameGrammarRuleSort old new (rules.get idx) := by
          simp [tgt, idx']
        have hOk' : paramSlots (tgt.get idx').params = some (slots.map (renameValueSort old new)) := by
          rw [hAt, renameGrammarRuleSort, paramSlots_rename, ok]; rfl
        have hCat : (ValueSort.expr (.base (tgt.get idx').category) : (typedSignature tgt).Srt) =
            renameValueSort old new (.expr (.base (rules.get idx).category)) := by
          rw [hAt]; rfl
        castOpSort (S := typedSignature tgt) hCat (TypedOp.ctor idx' (slots.map (renameValueSort old new)) hOk')
    | .coll k count rest elem => .coll k count rest (renameType old new elem)
    | .lam name dom cod => .lam name (renameType old new dom) (renameType old new cod)
    | .mlam n names dom cod => .mlam n names (renameType old new dom) (renameType old new cod)
    | .subst dom cod => .subst (renameType old new dom) (renameType old new cod)
  carriesArity := fun {s} op => by
    cases op with
    | ctor idx slots ok =>
        dsimp only
        erw [castOpSort_arity]
        simp [typedSignature, typedArity, mapArities, mapArity, List.map_map]
    | coll k count rest elem =>
        simp [typedSignature, typedArity, mapArities, mapArity, List.map_replicate, renameValueSort]
    | lam name dom cod =>
        simp [typedSignature, typedArity, mapArities, mapArity, renameValueSort]
    | mlam n names dom cod =>
        simp [typedSignature, typedArity, mapArities, mapArity, List.map_replicate, renameValueSort]
    | subst dom cod =>
        simp [typedSignature, typedArity, mapArities, mapArity, renameValueSort]

/-- Strict signature morphism for theory/module import inclusion (`src ⊆ tgt`). -/
def importSigMor (src tgt : List GrammarRule)
    (embed : Fin src.length → Fin tgt.length)
    (hEmbed : ∀ i, tgt.get (embed i) = src.get i) :
    SigMor (typedSignature src) (typedSignature tgt) where
  sortMap := id
  opMap := fun {s} op =>
    match op with
    | .ctor idx slots ok =>
        have hEq : tgt.get (embed idx) = src.get idx := hEmbed idx
        have hOk' : paramSlots (tgt.get (embed idx)).params = some slots := by rw [hEq]; exact ok
        have hCat : (ValueSort.expr (.base (tgt.get (embed idx)).category) : (typedSignature tgt).Srt) =
            .expr (.base (src.get idx).category) := by rw [hEq]
        castOpSort (S := typedSignature tgt) hCat (TypedOp.ctor (embed idx) slots hOk')
    | .coll k count rest elem => .coll k count rest elem
    | .lam name dom cod => .lam name dom cod
    | .mlam n names dom cod => .mlam n names dom cod
    | .subst dom cod => .subst dom cod
  carriesArity := fun {s} op => by
    cases op with
    | ctor idx slots ok =>
        dsimp only
        erw [castOpSort_arity]
        simp [typedSignature, typedArity, mapArities_id_eq]
    | coll k count rest elem => simp [typedSignature, typedArity, mapArities_id_eq]
    | lam name dom cod => simp [typedSignature, typedArity, mapArities_id_eq]
    | mlam n names dom cod => simp [typedSignature, typedArity, mapArities_id_eq]
    | subst dom cod => simp [typedSignature, typedArity, mapArities_id_eq]

/-- Arity-level inclusion `SigMor` when `tgt` agrees with `src` on all arities of `tgt`. -/
def importArityOpMap (src tgt : List (String × Nat))
    (hSub : ∀ p, p ∈ tgt → p ∈ src) : ArityOp src → ArityOp tgt
  | .apply label n ok => .apply label n fun k mem => ok k (hSub _ mem)
  | .lambda name => .lambda name
  | .multiLambda n names => .multiLambda n names
  | .subst => .subst
  | .collection k count rest => .collection k count rest

def importAritySigMor (src tgt : List (String × Nat))
    (hSub : ∀ p, p ∈ tgt → p ∈ src) :
    SigMor (aritySignature src) (aritySignature tgt) where
  sortMap := id
  opMap := fun {_} op => importArityOpMap src tgt hSub op
  carriesArity := fun {_} op => by
    cases op <;> simp [aritySignature, importArityOpMap, arityOpArity, mapArities_id_eq]

/-- Derived-signature view of `importAritySigMor` (non-reducible wrapper so kernel-verified
`cbv_eval` deforestation can match on it without unfolding into a raw record). -/
def importArityDerived (src tgt : List (String × Nat))
    (hSub : ∀ p, p ∈ tgt → p ∈ src) :
    DerivedSigMor (aritySignature src) (aritySignature tgt) :=
  (importAritySigMor src tgt hSub).toDerived

/-! ## Template-level occurrence path relocation for `DerivedSigMor` -/

/-- Relocate a binder occurrence path using a child-path function. -/
def movePathWith (childPath : String → Nat → Option (List Nat)) :
    Pattern → List Nat → Option (List Nat)
  | .fvar _, [] => some []
  | .apply op args, i :: rest =>
      match args[i]? with
      | none => none
      | some x => do
          let first ← childPath op i
          return first ++ (← movePathWith childPath x rest)
  | .lambda _ t, 0 :: rest | .multiLambda _ _ t, 0 :: rest | .subst t _, 0 :: rest =>
      return 0 :: (← movePathWith childPath t rest)
  | .subst _ a, 1 :: rest =>
      return 1 :: (← movePathWith childPath a rest)
  | .collection _ xs tail, i :: rest =>
      match xs[i]? with
      | some x => return i :: (← movePathWith childPath x rest)
      | none => if tail.isSome && i == xs.length && rest.isEmpty then some [i] else none
  | _, _ => none

/-- Read back an operator template into a `Pattern` by placing free-variable probe
`probe idx.val` at each metavariable slot `idx`. -/
def templatePattern {declared : List (String × Nat)}
    {M : List (MetaArity (aritySignature declared))}
    (probe : Nat → String)
    (tm : Term (withMetas (aritySignature declared) M) [] ()) : Pattern :=
  readbackTerm (Γ := []) (DerivedSigMor.fill
    (U := signature (aritySignature declared) (fvarDecl declared)) (Δ := [])
    (fun idx => Term.op (S := signature (aritySignature declared) (fvarDecl declared))
      (Γ := (M.get idx).1 ++ []) (s := ()) (.inr (.mk (probe idx.val))) .nil)
    (DerivedSigMor.relabel (fvarDecl declared) tm))

/-- Two disjoint, injective, structurally-reducible probe families used by `compChildPath`
so no literal collection rest-tail string can ever masquerade as a metavariable slot. -/
def slotProbeL : Nat → String
  | 0 => "L"
  | n + 1 => "L" ++ slotProbeL n

def slotProbeR : Nat → String
  | 0 => "R"
  | n + 1 => "R" ++ slotProbeR n

/-- Arity used when probing operator `op` at child slot `i` against `declared`:
the declared arity if `op` is declared, otherwise `i + 1`. -/
def probeArity (declared : List (String × Nat)) (op : String) (i : Nat) : Nat :=
  (declared.lookup op).getD (i + 1)

/-- Composed child-occurrence path map: read back `fErased`'s intermediate operator template
via `templatePattern`, verify via two distinct probes that `fChildPath op i` lands on slot `i`,
and push it through `gChildPath` using `movePathWith`. Dropping a slot yields `none`. -/
def compChildPath {a₁ a₂ : List (String × Nat)}
    (fErased : DerivedSigMor (aritySignature a₁) (aritySignature a₂))
    (fChildPath gChildPath : String → Nat → Option (List Nat))
    (op : String) (i : Nat) : Option (List Nat) :=
  match fChildPath op i with
  | none => none
  | some first =>
      match checkArity a₁ op (probeArity a₁ op i) with
      | .error _ => none
      | .ok ok =>
          let tm := fErased.template (sort := ()) (.apply op (probeArity a₁ op i) ok.down)
          let tmplL := templatePattern slotProbeL tm
          if Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? tmplL first == some (slotProbeL i) &&
             Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? (templatePattern slotProbeR tm) first == some (slotProbeR i) then
            movePathWith gChildPath tmplL first
          else none

/-! ## Unified `SourceInterpretation` object -/

/-- One unified signature-and-declaration interpretation between source grammars,
backed by `OSLF.Binding.DerivedSigMor` (both intrinsically `ValueSort`-typed and
its arity-scoped shadow for pre-sort-inference pattern elaboration). -/
structure SourceInterpretation (srcRules tgtRules : List GrammarRule)
    (srcArities tgtArities : List (String × Nat)) where
  sortMap : TypeExpr → TypeExpr
  sortNameMap : String → String
  typed : DerivedSigMor (typedSignature srcRules) (typedSignature tgtRules)
  erased : DerivedSigMor (aritySignature srcArities) (aritySignature tgtArities)
  unitRename : String → String
  childPath : String → Nat → Option (List Nat)

namespace SourceInterpretation

/-- Identity interpretation on a grammar. -/
def ident (rules : List GrammarRule) :
    SourceInterpretation rules rules (declaredArities rules) (declaredArities rules) where
  sortMap := id
  sortNameMap := id
  typed := DerivedSigMor.ident (typedSignature rules)
  erased := DerivedSigMor.ident (aritySignature (declaredArities rules))
  unitRename := id
  childPath := fun _ i => some [i]

/-- Composition of source interpretations via `DerivedSigMor.comp`, pushing child occurrence
paths through `f`'s actual intermediate operator template via `compChildPath`. -/
def comp {r₁ r₂ r₃ : List GrammarRule} {a₁ a₂ a₃ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂)
    (g : SourceInterpretation r₂ r₃ a₂ a₃) :
    SourceInterpretation r₁ r₃ a₁ a₃ where
  sortMap := g.sortMap ∘ f.sortMap
  sortNameMap := g.sortNameMap ∘ f.sortNameMap
  typed := f.typed.comp g.typed
  erased := f.erased.comp g.erased
  unitRename := g.unitRename ∘ f.unitRename
  childPath := compChildPath f.erased f.childPath g.childPath

/-- Equational specification of `(f.comp g).childPath`: it applies `movePathWith g.childPath`
to `f`'s intermediate operator template pattern at `f.childPath op i`. -/
theorem comp_childPath {r₁ r₂ r₃ : List GrammarRule} {a₁ a₂ a₃ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂)
    (g : SourceInterpretation r₂ r₃ a₂ a₃)
    (op : String) (i : Nat) :
    (f.comp g).childPath op i =
      (f.childPath op i).bind fun first =>
        match checkArity a₁ op (probeArity a₁ op i) with
        | .error _ => none
        | .ok ok =>
            let tm := f.erased.template (sort := ()) (.apply op (probeArity a₁ op i) ok.down)
            let tmplL := templatePattern slotProbeL tm
            if Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? tmplL first == some (slotProbeL i) &&
               Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? (templatePattern slotProbeR tm) first == some (slotProbeR i) then
              SignatureInterpretation.movePathWith g.childPath tmplL first
            else none := by
  simp [comp, compChildPath]
  cases f.childPath op i <;> rfl

/-- Parametric accuracy contract tying `f.childPath` to `f.erased`'s operator templates:
whenever `f.childPath op i = some first` for a well-formed arity `n > i`, `first` lands
on slot `i` for EVERY probe function `probe : Nat → String` (ruling out any literal
collection rest-tail collision by parametricity), and probing at `probeArity a₁ op i`
yields the same `movePathWith` result as at `n`. -/
structure ChildPathOnTemplate {r₁ r₂ : List GrammarRule} {a₁ a₂ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂) : Prop where
  reaches : ∀ (op : String) (n : Nat) (ok : ∀ k, (op, k) ∈ a₁ → n = k) (i : Nat)
      (_ : i < n) (first : List Nat),
      f.childPath op i = some first →
      ∀ probe : Nat → String,
        Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?
          (templatePattern probe (f.erased.template (sort := ()) (.apply op n ok))) first =
          some (probe i)
  probe_agrees : ∀ (gChildPath : String → Nat → Option (List Nat))
      (op : String) (n : Nat) (ok : ∀ k, (op, k) ∈ a₁ → n = k) (i : Nat)
      (_ : i < n) (first : List Nat),
      f.childPath op i = some first →
      compChildPath f.erased f.childPath gChildPath op i =
        SignatureInterpretation.movePathWith gChildPath
          (templatePattern slotProbeL (f.erased.template (sort := ()) (.apply op n ok))) first

/-- Construct the unified interpretation for a constructor replacement (`replace old with new`). -/
def ofReplacement (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hMatch : ∀ (idx : Fin rules.length), (rules.get idx).label = old.label → rules.get idx = old)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label) :
    SourceInterpretation rules (replaceRules rules old new)
      (replacementSourceArities rules old new) (declaredArities (replaceRules rules old new)) where
  sortMap := id
  sortNameMap := id
  typed := replacementTypedMor rules old new plan hMatch
  erased := replacementErasedMor rules old new plan hPresent hFresh
  unitRename := renameName old.label new.label
  childPath := fun op i => if op = old.label then plan.childPath i else some [i]

/-- Construct the unified interpretation for a sort export renaming (`export old as new`). -/
def ofRename (rules : List GrammarRule) (old new : String) :
    SourceInterpretation rules (rules.map (renameGrammarRuleSort old new))
      (declaredArities rules) (declaredArities (rules.map (renameGrammarRuleSort old new))) where
  sortMap := renameType old new
  sortNameMap := renameName old new
  typed := (renameSigMor rules old new).toDerived
  erased := importArityDerived (declaredArities rules)
    (declaredArities (rules.map (renameGrammarRuleSort old new))) (by
      intro p hp
      simp only [declaredArities, List.mem_map] at hp ⊢
      obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hp
      exact ⟨r, hr, by simp [renameGrammarRuleSort]⟩)
  unitRename := id
  childPath := fun _ i => some [i]

/-- Construct the unified interpretation for a theory/module import inclusion (`src ⊆ tgt`). -/
def ofImport (src tgt : List GrammarRule)
    (embed : Fin src.length → Fin tgt.length)
    (hEmbed : ∀ i, tgt.get (embed i) = src.get i)
    (hArities : ∀ p, p ∈ declaredArities tgt → p ∈ declaredArities src) :
    SourceInterpretation src tgt (declaredArities src) (declaredArities tgt) where
  sortMap := id
  sortNameMap := id
  typed := (importSigMor src tgt embed hEmbed).toDerived
  erased := importArityDerived (declaredArities src) (declaredArities tgt) hArities
  unitRename := id
  childPath := fun _ i => some [i]

/-- Construct a general derived-operation interpretation from arbitrary `DerivedSigMor`s. -/
def ofDerived {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (sortMap : TypeExpr → TypeExpr) (sortNameMap : String → String)
    (typed : DerivedSigMor (typedSignature srcRules) (typedSignature tgtRules))
    (erased : DerivedSigMor (aritySignature srcArities) (aritySignature tgtArities))
    (unitRename : String → String)
    (childPath : String → Nat → Option (List Nat)) :
    SourceInterpretation srcRules tgtRules srcArities tgtArities :=
  ⟨sortMap, sortNameMap, typed, erased, unitRename, childPath⟩

/-- Construct a quotient interpretation (non-injective sort or constructor collapse)
from any `DerivedSigMor`s — no injectivity is required. -/
def ofQuotient {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (sortMap : TypeExpr → TypeExpr) (sortNameMap : String → String)
    (typed : DerivedSigMor (typedSignature srcRules) (typedSignature tgtRules))
    (erased : DerivedSigMor (aritySignature srcArities) (aritySignature tgtArities))
    (unitRename : String → String) :
    SourceInterpretation srcRules tgtRules srcArities tgtArities :=
  ⟨sortMap, sortNameMap, typed, erased, unitRename, fun _ i => some [i]⟩

/-! ## Action of `SourceInterpretation` on patterns, premises, rules, and occurrences -/

/-- Act on a single `Pattern` through `formPattern → erased.mapTerm → readbackTerm`. -/
def applyPattern {srcRules tgtRules : List GrammarRule} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (p : Pattern) : Except FormationError Pattern :=
  applyErased I.erased p

/-- Act on a `Premise`, applying both `sortMap` (on scoped steps) and `applyPattern`. -/
def applyPremise {srcRules tgtRules : List GrammarRule} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities) :
    Premise → Except FormationError Premise
  | .freshness c => do
      let term ← I.applyPattern c.term
      return .freshness { c with term }
  | .congruence a b => do
      let a' ← I.applyPattern a
      let b' ← I.applyPattern b
      return .congruence a' b'
  | .scopedStep s => do
      let source ← I.applyPattern s.source
      let target ← I.applyPattern s.target
      return .scopedStep { s with
        binders := s.binders.map I.sortMap
        resultType := I.sortMap s.resultType
        source
        target }
  | .relationQuery rel args => do
      let args' ← args.mapM I.applyPattern
      return .relationQuery rel args'
  | .forAll idx elem body => do
      let body' ← I.applyPremise body
      return .forAll idx elem body'

/-- Alias for `SignatureInterpretation.movePathWith`. -/
abbrev movePathWith := SignatureInterpretation.movePathWith

/-- Relocate a binder occurrence path using `I.childPath`. -/
def movePath {srcRules tgtRules : List GrammarRule} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (p : Pattern) (path : List Nat) : Option (List Nat) :=
  SignatureInterpretation.movePathWith I.childPath p path

/-- Relocate one explicit metavariable occurrence, checking formation on its arguments
and verifying target occurrence address and binder depth. -/
def relocateOccurrence {srcRules tgtRules : List GrammarRule} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (before after : RewriteRule) (o : MetavariableOccurrence) :
    Except FormationError (Option MetavariableOccurrence) := do
  let args' ← o.arguments.mapM I.applyPattern
  let relocated : Option MetavariableOccurrence := do
    let x ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? before o.site
    guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? x o.path = some o.name)
    let y ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? after o.site
    let path ← I.movePath x o.path
    guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? y path = some o.name)
    let level ← Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? before o.site o.path
    guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? after o.site path = some level)
    return { o with path, arguments := args' }
  return relocated

/-- Transform a `RuleBindingSpec`: maps dependency sorts and relocates occurrences. -/
def relocateSpec {srcRules tgtRules : List GrammarRule} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (before after : RewriteRule) (b : RuleBindingSpec) :
    Except FormationError (Option RuleBindingSpec) := do
  let deps := b.dependencies.map fun entry => (entry.1, entry.2.map I.sortMap)
  let moved ← b.occurrences.mapM (I.relocateOccurrence before after)
  match moved.mapM id with
  | some os => return some { b with dependencies := deps, occurrences := os }
  | none => return none

/-- Act on a `RewriteRule`: maps context sorts, premises, sides, and binding spec.
Returns `.ok (rule, bindingRetained)`. -/
def applyRewriteRule {srcRules tgtRules : List GrammarRule} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (r : RewriteRule) : Except FormationError (RewriteRule × Bool) := do
  let ctx := r.typeContext.map fun (n, t) => (n, I.sortMap t)
  let premises ← r.premises.mapM I.applyPremise
  let left ← I.applyPattern r.left
  let right ← I.applyPattern r.right
  let next : RewriteRule := { r with typeContext := ctx, premises, left, right }
  match r.bindings with
  | none => return (next, true)
  | some spec =>
      match ← I.relocateSpec r next spec with
      | some spec' => return ({ next with bindings := some spec' }, true)
      | none => return ({ next with bindings := none }, false)

/-- Act on an `Equation` through the same unified rewrite-rule action. -/
def applyEquation {srcRules tgtRules : List GrammarRule} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (e : Equation) : Except FormationError (Equation × Bool) := do
  let (r, retained) ← I.applyRewriteRule ⟨e.name, e.typeContext, e.premises, e.left, e.right, e.bindings⟩
  return (⟨r.name, r.typeContext, r.premises, r.left, r.right, r.bindings⟩, retained)

end SourceInterpretation

end Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation.readback_formPattern
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation.formPattern_isOk_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation.applyErased_isOk_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation.paramSort_eq_iff_compatible
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation.SourceInterpretation.ofReplacement
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation.SourceInterpretation.ofRename
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation.SourceInterpretation.ofImport
