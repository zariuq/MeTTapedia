module

public import TCalcSpec.Text
public meta import TCalcSpec.Text
public import TCalcSpec.Sets
public meta import TCalcSpec.Sets
public import TCalcSpec.PatternCheck
public import TCalcSpec.DerivationInduction
public import TCalcSpec.Theory

/-!
# Generic Paper-Form `.tcalc` Rule Reader and Scoped Semantics

Total, kernel-independent decoding of declarative paper-form `.tcalc` entries produced by
`TCalcSpec.Text.readFile`:

* `splitTurnstile` splits the body of `(infer name prems --- concl)` and
  `(admit name prems --- concl₁ … conclₖ)` at its unique horizontal dash bar (`---…`).
* `decodePaperRule` resolves named metavariables (`$x`) left-to-right into `.loc i` indices
  (with fresh slots for wildcard `$_` occurrences), lowers applied metavariables `($b u₁ … uₖ)`
  into `(@apply $b u₁ … uₖ)` matching `TCalcSpec.HigherOrder.hoSW`, and classifies premises:
  atomic judgments, equality and disequation guards `(check (= a b) (/= c d) …)`, negated store reads `(absent atom)`,
  generative binder openings `(fresh $x P …)`, carrier iterations `(each $e $s P)`, and scoped
  context forms `(with (F a …) P …)`, `(reset (F …) P …)`, `(empty (F …))`.
* `PaperInst` gives the exact higher-order rule instantiation relation into
  `TCalcSpec.Theory.SDerivable`, reusing `TCalcSpec.HigherOrder.hoSW` and
  `TCalcSpec.Sets.members`. A `fresh` block gives cofinite premises, using names outside
  the name support of the outer instantiation.
* `paper_sound` lifts `TCalcSpec.Theory.SDerivable.sound` to paper rule lists.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Text TCalcSpec.Sets TCalcSpec.Theory

/-! ## Turnstile splitting and raw rule extraction -/

/-- Whether a rule came from `(infer ...)` or `(admit ...)`. -/
inductive RuleKind where
  | infer
  | admit
  deriving Repr, DecidableEq, Inhabited

/-- A paper-form rule directly extracted from `TCalcSpec.Text.Entry`, before metavariable indexing. -/
structure RawPaperRule where
  kind : RuleKind
  name : String
  prems : List Term
  concls : List Term
  deriving Repr, Inhabited

/-- A horizontal rule separator token: at least three ASCII hyphen-minus characters. -/
def isDashBar (s : String) : Bool :=
  s.length ≥ 3 && s.toList.all (· == '-')

/-- Split `xs` at its unique dash-bar token `(.app bar [])` (`isDashBar bar = true`). -/
def splitTurnstile (xs : List Term) : Option (List Term × List Term) :=
  let rec go (acc : List Term) : List Term → Option (List Term × List Term)
    | [] => none
    | .app s [] :: rest =>
        if isDashBar s then
          if rest.any (fun | .app t [] => isDashBar t | _ => false) then none
          else some (acc.reverse, rest)
        else go (.app s [] :: acc) rest
    | t :: rest => go (t :: acc) rest
  go [] xs

/-- Read the raw rule before resolving any later `admit-step` annotation.
Only judgment rules require exactly one conclusion. -/
def parseRawRule : Term → Option RawPaperRule
  | .app "infer" (.app name [] :: body) =>
      match splitTurnstile body with
      | some (ps, c :: cs) => some ⟨.infer, name, ps, c :: cs⟩
      | _ => none
  | .app "admit" (.app name [] :: body) =>
      match splitTurnstile body with
      | some (ps, c :: cs) => some ⟨.admit, name, ps, c :: cs⟩
      | _ => none
  | _ => none

/-- Extract all `(infer ...)` and `(admit ...)` rules from `readFile` entries, preserving order. -/
def extractRawRules : List Entry → List RawPaperRule
  | [] => []
  | .decl _ :: rest => extractRawRules rest
  | .form t :: rest =>
      match parseRawRule t with
      | some r => r :: extractRawRules rest
      | none => extractRawRules rest

/-- Look up the first rule with the given name. -/
def findRawRule? (name : String) (rs : List RawPaperRule) : Option RawPaperRule :=
  rs.find? (·.name == name)

/-! ## Carrier extraction -/

/-- Parse a `(carrier ...)` declaration from a `(signature ...)` form. -/
def parseCarrier : Term → Option Carrier
  | .app "carrier" [.app "spine" [], .app c [], .app n []] => some (.spine c n)
  | .app "carrier" [.app "args" [], .app h []] => some (.args h)
  | .app "carrier" [.app "set" []] => some .set
  | .app "carrier" [.app "set" [], .app "set" []] => some .set
  | _ => none

/-! ## Metavariable indexing and HOAS lowering -/

/-- Whether a bare token denotes a rule metavariable (`$x`, length ≥ 2). -/
def isMetaName (s : String) : Bool :=
  s.startsWith "$" && s.length ≥ 2

/-- State threading the ordered local-variable name table while resolving a rule. -/
structure MetaEnv where
  names : List String := []
  deriving Repr, Inhabited

/-- Look up an existing metavariable index, or allocate a fresh one.
    Bare wildcard `"$_"` always allocates a distinct slot so independent wildcards do not alias. -/
def MetaEnv.intern (env : MetaEnv) (name : String) : Nat × MetaEnv :=
  if name == "$_" then
    (env.names.length, ⟨env.names ++ [name]⟩)
  else
    match env.names.findIdx? (· == name) with
    | some i => (i, env)
    | none => (env.names.length, ⟨env.names ++ [name]⟩)

/-- A bound slot is found through the lexical environment. The empty
    string occupies its position in the local table without exporting a name. -/
def MetaEnv.allocFresh (env : MetaEnv) : Nat × MetaEnv :=
  (env.names.length, ⟨env.names ++ [""]⟩)

/-- Look up a local binder override list `(name, idx)` before falling back to `MetaEnv`. -/
def resolveVar (bound : List (String × Nat)) (env : MetaEnv) (name : String) : Nat × MetaEnv :=
  match bound.find? (·.1 == name) with
  | some (_, i) => (i, env)
  | none => env.intern name

mutual
/-- Replace `$x` atoms by `.loc i` and applied metavariables `($b a₁ … aₖ)` by
    `(@apply (.loc i) a₁' … aₖ')`. -/
def resolveTerm (bound : List (String × Nat)) (env : MetaEnv) : Term → Term × MetaEnv
  | .app f [] =>
      if isMetaName f then
        let (i, env') := resolveVar bound env f
        (.loc i, env')
      else
        (.app f [], env)
  | .app f (a :: as) =>
      if isMetaName f then
        let (i, env1) := resolveVar bound env f
        let (args', env2) := resolveTermList bound env1 (a :: as)
        (.app "@apply" (.loc i :: args'), env2)
      else
        let (args', env') := resolveTermList bound env (a :: as)
        (.app f args', env')
  | .lam b =>
      let (b', env') := resolveTerm bound env b
      (.lam b', env')
  | t => (t, env)

def resolveTermList (bound : List (String × Nat)) (env : MetaEnv) :
    List Term → List Term × MetaEnv
  | [] => ([], env)
  | t :: ts =>
      let (t', env1) := resolveTerm bound env t
      let (ts', env2) := resolveTermList bound env1 ts
      (t' :: ts', env2)
end

/-- Structured premise of a decoded paper-form rule. -/
inductive PaperPrem where
  | atom (pred : String) (args : List Term)
  | equal (lhs rhs : Term)
  | neq (lhs rhs : Term)
  | absent (goal : Term)
  | fresh (binder : Nat) (body : List PaperPrem)
  | each (elem : Nat) (carrier : Carrier) (coll : Term) (body : PaperPrem)
  | withAssump (fam : String) (args : List Term) (body : List PaperPrem)
  | reset (fams : List String) (body : List PaperPrem)
  | empty (fams : List String)
  deriving Repr, Inhabited

/-- A decoded paper-form rule with resolved `.loc` indices and structured premises. -/
structure PaperRule where
  kind : RuleKind
  name : String
  localNames : List String
  prems : List PaperPrem
  concls : List Term
  deriving Repr, Inhabited

/-- Number of local metavariable slots allocated in a decoded rule. -/
def PaperRule.nlocals (r : PaperRule) : Nat := r.localNames.length

/-- Extract bare symbol names from a list of nullary `.app` terms. -/
def extractSymNames : List Term → Option (List String)
  | [] => some []
  | .app s [] :: rest => (extractSymNames rest).map (s :: ·)
  | _ => none

/-- Read the written order of equality and disequation guards. -/
def decodeChecks (bound : List (String × Nat)) (env : MetaEnv) :
    List Term → Option (List PaperPrem × MetaEnv)
  | [] => some ([], env)
  | .app "=" [a, b] :: rest =>
      let (a', env1) := resolveTerm bound env a
      let (b', env2) := resolveTerm bound env1 b
      (decodeChecks bound env2 rest).map fun (ps, env3) => (.equal a' b' :: ps, env3)
  | .app "/=" [a, b] :: rest =>
      let (a', env1) := resolveTerm bound env a
      let (b', env2) := resolveTerm bound env1 b
      (decodeChecks bound env2 rest).map fun (ps, env3) => (.neq a' b' :: ps, env3)
  | _ => none

structure PremiseSyntax where
  defaultCarrier : Option Carrier
  carriers : List (String × Carrier) := []
  declared : String → Bool := fun _ => false
  unsupported : List String := []

def decodeAtom (bound : List (String × Nat)) (env : MetaEnv) (head : String)
    (args : List Term) : Option (List PaperPrem × MetaEnv) :=
  let (args', env') := resolveTermList bound env args
  some ([.atom head args'], env')

/-- Decode a premise, resolving an explicit carrier in the signature.
A declared judgment can use the spelling of a scoped premise operator. -/
def decodePremFuel (surface : PremiseSyntax) :
    Nat → List (String × Nat) → MetaEnv → Term → Option (List PaperPrem × MetaEnv)
  | 0, _, _, _ => none
  | fuel + 1, bound, env, t =>
      match t with
      | .app "check" gs => decodeChecks bound env gs
      | .app "absent" [g] =>
          let (g', env') := resolveTerm bound env g
          some ([.absent g'], env')
      | .app "fresh" (.app x [] :: ps) =>
          if isMetaName x && !ps.isEmpty then
            let (xi, env1) := env.allocFresh
            match decodePremGroupsFuel surface fuel ((x, xi) :: bound) env1 ps with
            | some (groups, env2) => some ([.fresh xi groups.flatten], env2)
            | none => none
          else none
      | .app "each" args =>
          if surface.declared "each" then decodeAtom bound env "each" args else do
            let .app e [] :: coll :: body :: options := args | none
            if !isMetaName e || e == "$_" then none else do
              let carrier ← match options with
                | [] => surface.defaultCarrier
                | [.app ":carrier" [], .app head []] => surface.carriers.lookup head
                | _ => none
              let (coll', env1) := resolveTerm bound env coll
              let (ei, env2) := env1.allocFresh
              match decodePremFuel surface fuel ((e, ei) :: bound) env2 body with
              | some ([bp], env3) => some ([.each ei carrier coll' bp], env3)
              | _ => none
      | .app "with" (.app fam fargs :: ps) =>
          if surface.declared "with" then decodeAtom bound env "with" (.app fam fargs :: ps)
          else if !ps.isEmpty then
            let (fargs', env1) := resolveTermList bound env fargs
            match decodePremGroupsFuel surface fuel bound env1 ps with
            | some (groups, env2) => some ([.withAssump fam fargs' groups.flatten], env2)
            | none => none
          else none
      | .app "reset" (.app f0 fs :: ps) =>
          if surface.declared "reset" then decodeAtom bound env "reset" (.app f0 fs :: ps)
          else if !ps.isEmpty then
            match extractSymNames fs with
            | some fnames =>
                match decodePremGroupsFuel surface fuel bound env ps with
                | some (groups, env') => some ([.reset (f0 :: fnames) groups.flatten], env')
                | none => none
            | none => none
          else none
      | .app "empty" [.app "()" []] =>
          if surface.declared "empty" then decodeAtom bound env "empty" [.app "()" []]
          else some ([.empty []], env)
      | .app "empty" [.app f0 fs] =>
          if surface.declared "empty" then decodeAtom bound env "empty" [.app f0 fs]
          else (extractSymNames fs).map fun fnames => ([.empty (f0 :: fnames)], env)
      | .app p args =>
          if surface.unsupported.contains p then none else decodeAtom bound env p args
      | _ => none
where
  decodePremGroupsFuel (surface : PremiseSyntax) :
      Nat → List (String × Nat) → MetaEnv → List Term → Option (List (List PaperPrem) × MetaEnv)
    | _, _, env, [] => some ([], env)
    | 0, _, _, _ :: _ => none
    | fuel + 1, bound, env, p :: ps =>
        match decodePremFuel surface fuel bound env p with
        | some (p', env1) =>
            match decodePremGroupsFuel surface fuel bound env1 ps with
            | some (ps', env2) => some (p' :: ps', env2)
            | none => none
        | none => none

mutual
/-- Compute structural size of a term (for decoding fuel). -/
def termDepth : Term → Nat
  | .app _ args => 1 + termDepthList args
  | .lam b => 1 + termDepth b
  | _ => 1

def termDepthList : List Term → Nat
  | [] => 0
  | t :: ts => termDepth t + termDepthList ts
end

def ruleGroups (surface : PremiseSyntax) (r : RawPaperRule) : Option (List (List PaperPrem) × MetaEnv) :=
  let fuel := termDepthList r.prems + r.prems.length + 1
  decodePremFuel.decodePremGroupsFuel surface fuel [] {} r.prems

def finishRule (r : RawPaperRule) (groups : List (List PaperPrem)) (env : MetaEnv) : PaperRule :=
  let (cs, env') := resolveTermList [] env r.concls
  ⟨r.kind, r.name, env'.names, groups.flatten, cs⟩

/-- Decode a rule in the vocabulary supplied by its declarations. -/
def decodePaperRuleWith (surface : PremiseSyntax) (r : RawPaperRule) : Option PaperRule := do
  let (groups, env) ← ruleGroups surface r
  return finishRule r groups env

/-- The source position paired with each prepared premise. Multiple
guards can come from one written premise. A collection iteration
contributes one prepared premise at its written position. -/
def decodePaperRulePositioned (surface : PremiseSyntax) (r : RawPaperRule) :
    Option (PaperRule × List Nat) := do
  let (groups, env) ← ruleGroups surface r
  let positions := groups.zipIdx.flatMap fun (group, position) => group.map (fun _ => position)
  return (finishRule r groups env, positions)

private theorem positionCount (groups : List (List PaperPrem)) (start : Nat) :
    ((groups.zipIdx start).flatMap
      (fun (group, position) => group.map (fun _ => position))).length = groups.flatten.length := by
  induction groups generalizing start <;> simp [*]

theorem decodePaperRulePositioned_rule {surface : PremiseSyntax} {r : RawPaperRule}
    {decoded : PaperRule} {positions : List Nat}
    (read : decodePaperRulePositioned surface r = some (decoded, positions)) :
    decodePaperRuleWith surface r = some decoded ∧ positions.length = decoded.prems.length := by
  cases gathered : ruleGroups surface r with
  | none => simp [decodePaperRulePositioned, gathered] at read
  | some body =>
    obtain ⟨groups, env⟩ := body
    simp [decodePaperRulePositioned, gathered] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨by simp [decodePaperRuleWith, gathered], positionCount groups 0⟩

/-- Decode a rule with the default carrier of its embedding. -/
def decodePaperRule (defaultCarrier : Carrier := .spine "cons" "nil")
    (r : RawPaperRule) : Option PaperRule :=
  decodePaperRuleWith {defaultCarrier := some defaultCarrier} r

/-- Decode every `(infer ...)` / `(admit ...)` rule in a parsed entry list. -/
def decodeRules (defaultCarrier : Carrier := .spine "cons" "nil")
    (es : List Entry) : Option (List PaperRule) :=
  (extractRawRules es).mapM (decodePaperRule defaultCarrier)

/-! ## Generative names and `hoSW` beta/eta laws -/

/-- The fresh eigenvariable term minted by `(fresh $x ...)` at generative name `k`. -/
def freshAtom (k : Nat) : Term :=
  .app "fv" [.app "lv" [.name k]]

/-- Update a single local slot of an `HOSolution`. -/
def updLoc (τ : HOSolution) (x : Nat) (v : Term) : HOSolution :=
  fun k => if k == .vLocal x then some v else τ k

mutual
/-- All generative names `.name k` occurring anywhere in `t`. -/
def namesOf : Term → List Nat
  | .name k => [k]
  | .lam b => namesOf b
  | .app _ args => namesOfList args
  | _ => []

def namesOfList : List Term → List Nat
  | [] => []
  | t :: ts => namesOf t ++ namesOfList ts
end

/-- `t` contains no generative name `≥ bound`. -/
def namesBelow (bound : Nat) (t : Term) : Prop :=
  ∀ k ∈ namesOf t, k < bound

mutual
/-- `t` has no loose de Bruijn index at or above binder depth `d`. -/
def locallyClosed (d : Nat) : Term → Bool
  | .bvar i => decide (i < d)
  | .lam b => locallyClosed (d + 1) b
  | .app _ args => locallyClosedList d args
  | _ => true

def locallyClosedList (d : Nat) : List Term → Bool
  | [] => true
  | t :: ts => locallyClosed d t && locallyClosedList d ts
end

mutual
/-- `t` is ground wrt unknowns (no `.var`, `.loc`, or `.fresh`). -/
def noMeta : Term → Bool
  | .var _ | .loc _ | .fresh _ => false
  | .lam b => noMeta b
  | .app _ args => noMetaList args
  | _ => true

def noMetaList : List Term → Bool
  | [] => true
  | t :: ts => noMeta t && noMetaList ts
end

/-- Every local slot below `n` is assigned by `τ` to a locally closed, normal (`hoIsNormal`),
    text-free (`hoHasText = false`) term with no unresolved unknowns and only generative names
    strictly below `bound`. -/
def solWf (n bound : Nat) (τ : HOSolution) : Prop :=
  ∀ i < n, ∃ v, τ (.vLocal i) = some v ∧
    locallyClosed 0 v = true ∧ noMeta v = true ∧ namesBelow bound v ∧
    hoIsNormal v = true ∧ hoHasText v = false

theorem namesOf_freshAtom (k : Nat) : namesOf (freshAtom k) = [k] := rfl

theorem namesBelow_mono {a b : Nat} (hab : a ≤ b) {t : Term} (h : namesBelow a t) :
    namesBelow b t :=
  fun k hk => Nat.lt_of_lt_of_le (h k hk) hab

mutual
theorem locallyClosed_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    ∀ t : Term, locallyClosed d₁ t = true → locallyClosed d₂ t = true
  | .bvar i, h => by simp only [locallyClosed, decide_eq_true_eq] at h ⊢; omega
  | .lam b, h => locallyClosed_mono (Nat.add_le_add_right hd 1) b h
  | .app _ args, h => locallyClosedList_mono hd args h
  | .code _, h | .str _, h | .name _, h | .var _, h | .loc _, h | .fresh _, h => h

theorem locallyClosedList_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    ∀ ts : List Term, locallyClosedList d₁ ts = true → locallyClosedList d₂ ts = true
  | [], h => h
  | t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true] at h ⊢
      exact ⟨locallyClosed_mono hd t h.1, locallyClosedList_mono hd ts h.2⟩
end

theorem namesBelow_zero_iff {t : Term} : namesBelow 0 t ↔ namesOf t = [] := by
  constructor
  · intro h
    cases he : namesOf t with
    | nil => rfl
    | cons k ks => exact absurd (h k (he ▸ List.mem_cons_self)) (Nat.not_lt_zero _)
  · intro h k hk
    rw [h] at hk
    cases hk

mutual
theorem hoSubst_id_pointwise {S : Nat → Term} (hS : ∀ i, S i = .bvar i) :
    ∀ t : Term, hoSubst S t = t
  | .bvar i => hS i
  | .lam b => by
      simp only [hoSubst]
      congr 1
      apply hoSubst_id_pointwise
      intro j
      cases j with
      | zero => rfl
      | succ m => simp [hoUpS, hS m, hoRen]
  | .app f args => by
      simp only [hoSubst]
      congr 1
      exact hoSubstList_id_pointwise hS args
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ => rfl

theorem hoSubstList_id_pointwise {S : Nat → Term} (hS : ∀ i, S i = .bvar i) :
    ∀ ts : List Term, hoSubstList S ts = ts
  | [] => rfl
  | t :: ts => by
      simp [hoSubstList, hoSubst_id_pointwise hS t, hoSubstList_id_pointwise hS ts]
end

/-- Under `τ (.vLocal i) = some (.lam body)`, the eta-expanded binder template
    `(x. ($b x))` (`lam (@apply (.loc i) ^0)`) instantiates to `.lam body`. -/
theorem hoSW_eta_lam {τ : HOSolution} {i : Nat} {body : Term}
    (h : τ (.vLocal i) = some (.lam body)) :
    hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0])) = .lam body := by
  simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply, h]
  congr 1
  apply hoSubst_id_pointwise
  intro j
  cases j with
  | zero => rfl
  | succ m => simp [hoBetaMap]

/-- Under `τ (.vLocal i) = some (.lam body)`, applying `$b` to `u` at depth 0
    substitutes `hoSW τ 0 u` for `.bvar 0` in `body`. -/
theorem hoSW_beta1 {τ : HOSolution} {i : Nat} {body u : Term}
    (h : τ (.vLocal i) = some (.lam body)) :
    hoSW τ 0 (.app "@apply" [.loc i, u]) = hoSubst (hoBetaMap 0 [hoSW τ 0 u]) body := by
  simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]

/-- `hoBetaMap 0 [u]` maps index `0` to `u` and `j + 1` to `.bvar j`. -/
@[simp] theorem hoBetaMap_zero_singleton (u : Term) :
    hoBetaMap 0 [u] 0 = u := rfl

@[simp] theorem hoBetaMap_succ_singleton (u : Term) (j : Nat) :
    hoBetaMap 0 [u] (j + 1) = .bvar j := by
  simp [hoBetaMap]

/-! ## Wildcard masking and `TCalcSpec.HigherOrder.hoDiffers` bridges -/

/-- Kernel-reducible wildcard-name test: starts with `"$_"` (bare `"$_"` or named `"$_foo"`). -/
def isWildName (s : String) : Bool :=
  match s.toList with
  | '$' :: '_' :: _ => true
  | _ => false

/-- A local slot is a wildcard if its source name starts with `"$_"` (bare `"$_"` or named `"$_foo"`). -/
def PaperRule.isWild (r : PaperRule) (i : Nat) : Bool :=
  match r.localNames[i]? with
  | some s => isWildName s
  | none => false

/-- Leave wildcard local slots unbound so `hoSW` preserves them as `.loc i` unknowns
    for `TCalcSpec.HigherOrder.hoDiffers`. -/
def hoMaskWilds (wild : Nat → Bool) (τ : HOSolution) : HOSolution
  | .vLocal i => if wild i then none else τ (.vLocal i)
  | k => τ k

/-- Plain default higher-order state (no function/pair eta laws) used by `hoDiffers`. -/
def plainHOState : HOState := {}

mutual
/-- True when `t` contains no local slot satisfying `wild`. -/
def noWild (wild : Nat → Bool) : Term → Bool
  | .loc i => !wild i
  | .lam b => noWild wild b
  | .app _ args => noWildList wild args
  | _ => true

def noWildList (wild : Nat → Bool) : List Term → Bool
  | [] => true
  | t :: ts => noWild wild t && noWildList wild ts
end

/-- Equality of instantiated written terms in the plain profile. Both
operands must be ground and scoped. Wildcards are reserved for checks
that quantify over their possible instances. -/
def writtenEqual (wild : Nat → Bool) (τ : HOSolution) (a b : Term) : Bool :=
  let left := hoSW τ 0 a
  let right := hoSW τ 0 b
  noWild wild a && noWild wild b && locallyClosed 0 left && noMeta left && left.beq right

mutual
theorem hoSW_mask_eq_of_noWild {wild : Nat → Bool} {τ : HOSolution} :
    ∀ (d : Nat) (t : Term), noWild wild t = true → hoSW (hoMaskWilds wild τ) d t = hoSW τ d t
  | d, .loc i, h => by
      simp only [noWild, Bool.not_eq_true'] at h
      simp [hoSW, hoSWKey, hoMaskWilds, h]
  | d, .lam b, h => by
      simp only [hoSW, Term.lam.injEq]
      exact hoSW_mask_eq_of_noWild (d + 1) b h
  | d, .app f args, h => by
      simp only [noWild] at h
      by_cases hf : f = "@apply"
      · subst hf
        cases args with
        | nil => simp [hoSW, hoSWAppFrom, hoSWList]
        | cons hd tl =>
            cases tl with
            | nil =>
                simp only [noWildList, Bool.and_true] at h
                simp [hoSW, hoSWAppFrom, hoSWList, hoSW_mask_eq_of_noWild d hd h]
            | cons a rest =>
                simp only [noWildList, Bool.and_eq_true] at h
                obtain ⟨hhd, ha, hrest⟩ := h
                have ihHd := hoSW_mask_eq_of_noWild (τ := τ) d hd hhd
                have ihA := hoSW_mask_eq_of_noWild (τ := τ) d a ha
                have ihR := hoSWList_mask_eq_of_noWild (τ := τ) d rest hrest
                cases hd with
                | loc i =>
                    simp only [noWild, Bool.not_eq_true'] at hhd
                    simp only [hoSW, hoSWAppFrom, ↓reduceIte, hoSWList, hoKeyOf, hoSWApply,
                      hoMaskWilds, hhd, Bool.false_eq_true, ihA, ihR]
                | var i =>
                    simp only [hoSW, hoSWAppFrom, ↓reduceIte, hoSWList, hoKeyOf, hoSWApply,
                      hoMaskWilds, ihA, ihR]
                | _ =>
                    change hoSWAppFrom (hoMaskWilds wild τ) d "@apply" (_ :: a :: rest)
                      (hoSW (hoMaskWilds wild τ) d _ :: hoSW (hoMaskWilds wild τ) d a :: hoSWList (hoMaskWilds wild τ) d rest) =
                      hoSWAppFrom τ d "@apply" (_ :: a :: rest)
                      (hoSW τ d _ :: hoSW τ d a :: hoSWList τ d rest)
                    rw [ihHd, ihA, ihR]
                    simp [hoSWAppFrom, hoKeyOf]
      · simp [hoSW, hoSWAppFrom, hf, hoSWList_mask_eq_of_noWild d args h]
  | _, .bvar _, _ | _, .var _, _ | _, .fresh _, _ | _, .name _, _ | _, .code _, _ | _, .str _, _ => rfl

theorem hoSWList_mask_eq_of_noWild {wild : Nat → Bool} {τ : HOSolution} :
    ∀ (d : Nat) (ts : List Term), noWildList wild ts = true →
      hoSWList (hoMaskWilds wild τ) d ts = hoSWList τ d ts
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [noWildList, Bool.and_eq_true] at h
      simp [hoSWList, hoSW_mask_eq_of_noWild d t h.1, hoSWList_mask_eq_of_noWild d ts h.2]
end

mutual
theorem hoHasUnknown_false_of_noMeta : ∀ t : Term, noMeta t = true → hoHasUnknown t = false
  | .var _, h | .loc _, h => by simp [noMeta] at h
  | .lam b, h => hoHasUnknown_false_of_noMeta b h
  | .app _ args, h => hoHasUnknownList_false_of_noMeta args h
  | .bvar _, _ | .fresh _, _ | .name _, _ | .code _, _ | .str _, _ => rfl

theorem hoHasUnknownList_false_of_noMeta :
    ∀ ts : List Term, noMetaList ts = true → hoHasUnknownList ts = false
  | [], _ => rfl
  | t :: ts, h => by
      simp only [noMetaList, Bool.and_eq_true] at h
      simp [hoHasUnknownList, hoHasUnknown_false_of_noMeta t h.1, hoHasUnknownList_false_of_noMeta ts h.2]
end

mutual
theorem hoHeads_eq_nil_of_noMeta : ∀ t : Term, noMeta t = true → hoHeads t = []
  | .var _, h | .loc _, h => by simp [noMeta] at h
  | .lam b, h => hoHeads_eq_nil_of_noMeta b h
  | .app f args, h => by
      simp only [noMeta] at h
      simp only [hoHeads, hoHeadsList_eq_nil_of_noMeta args h, List.append_nil]
      unfold hoHeadOf
      split
      · cases args with
        | nil => rfl
        | cons hd tl =>
            cases tl with
            | nil => rfl
            | cons _ _ =>
                simp only [noMetaList, Bool.and_eq_true] at h
                cases hd <;> simp [hoKeyOf, noMeta] at h ⊢
      · rfl
  | .bvar _, _ | .fresh _, _ | .name _, _ | .code _, _ | .str _, _ => rfl

theorem hoHeadsList_eq_nil_of_noMeta :
    ∀ ts : List Term, noMetaList ts = true → hoHeadsList ts = []
  | [], _ => rfl
  | t :: ts, h => by
      simp only [noMetaList, Bool.and_eq_true] at h
      simp [hoHeadsList, hoHeads_eq_nil_of_noMeta t h.1, hoHeadsList_eq_nil_of_noMeta ts h.2]
end

mutual
theorem hoSW_eq_self_of_noUnknown (σ : HOSolution) :
    ∀ (d : Nat) (t : Term), hoHasUnknown t = false → hoSW σ d t = t
  | _, .var _, h | _, .loc _, h => by simp [hoHasUnknown] at h
  | d, .lam b, h => congrArg Term.lam (hoSW_eq_self_of_noUnknown σ (d + 1) b h)
  | d, .app f args, h => by
      simp only [hoHasUnknown] at h
      by_cases hf : f = "@apply"
      · subst hf
        cases args with
        | nil => simp [hoSW, hoSWAppFrom, hoSWList]
        | cons hd tl =>
            cases tl with
            | nil =>
                simp only [hoHasUnknownList, Bool.or_false] at h
                simp [hoSW, hoSWAppFrom, hoSWList, hoSW_eq_self_of_noUnknown σ d hd h]
            | cons a rest =>
                simp only [hoHasUnknownList, Bool.or_eq_false_iff] at h
                obtain ⟨hhd, ha, hrest⟩ := h
                have ihA := hoSW_eq_self_of_noUnknown σ d a ha
                have ihR := hoSWList_eq_self_of_noUnknown σ d rest hrest
                cases hd with
                | var _ => simp [hoHasUnknown] at hhd
                | loc _ => simp [hoHasUnknown] at hhd
                | lam b =>
                    have ihB := hoSW_eq_self_of_noUnknown σ (d + 1) b hhd
                    simp [hoSW, hoSWAppFrom, hoSWList, hoKeyOf, ihA, ihR, ihB]
                | app g gs =>
                    have ihHd : hoSW σ d (.app g gs) = .app g gs :=
                      hoSW_eq_self_of_noUnknown σ d (.app g gs) hhd
                    change hoSWAppFrom σ d "@apply" (.app g gs :: a :: rest)
                      (hoSW σ d (.app g gs) :: hoSW σ d a :: hoSWList σ d rest) = _
                    rw [ihHd, ihA, ihR]
                    simp [hoSWAppFrom, hoKeyOf]
                | bvar _ | fresh _ | name _ | code _ | str _ =>
                    simp [hoSW, hoSWAppFrom, hoSWList, hoKeyOf, ihA, ihR]
      · simp [hoSW, hoSWAppFrom, hf, hoSWList_eq_self_of_noUnknown σ d args h]
  | _, .bvar _, _ | _, .fresh _, _ | _, .name _, _ | _, .code _, _ | _, .str _, _ => rfl

theorem hoSWList_eq_self_of_noUnknown (σ : HOSolution) :
    ∀ (d : Nat) (ts : List Term), hoHasUnknownList ts = false → hoSWList σ d ts = ts
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [hoHasUnknownList, Bool.or_eq_false_iff] at h
      simp [hoSWList, hoSW_eq_self_of_noUnknown σ d t h.1, hoSWList_eq_self_of_noUnknown σ d ts h.2]
end

theorem hoDiffers_ground_iff {a b : Term}
    (ha : hoHasUnknown a = false) (hb : hoHasUnknown b = false) :
    hoDiffers 0 plainHOState [] a b = true ↔ a ≠ b := by
  simp only [hoDiffers, plainHOState, hoEqv, ha, hb, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, Bool.not_false, Bool.false_or, Bool.true_or, Bool.and_true, Bool.not_eq_true']
  constructor
  · intro h heq; subst heq
    have : (a == a) = true := (TCalcSpec.HigherOrder.termBeq_iff a a).mpr rfl
    rw [h] at this; cases this
  · intro hne
    cases he : (a == b)
    · rfl
    · exact (hne ((TCalcSpec.HigherOrder.termBeq_iff a b).mp he)).elim

theorem hoDiffers_ne_of_ground {a b : Term}
    (h : hoDiffers 0 plainHOState [] a b = true)
    (ha : hoHasUnknown a = false) (hb : hoHasUnknown b = false) : a ≠ b :=
  (hoDiffers_ground_iff ha hb).mp h

theorem hoDiffers_of_ne_ground {a b : Term}
    (hne : a ≠ b) (ha : hoHasUnknown a = false) (hb : hoHasUnknown b = false) :
    hoDiffers 0 plainHOState [] a b = true :=
  (hoDiffers_ground_iff ha hb).mpr hne

theorem solWf_hoSW_loc_noMeta {n bound : Nat} {τ : HOSolution}
    (hwf : solWf n bound τ) {i : Nat} (hi : i < n) :
    noMeta (hoSW τ 0 (.loc i)) = true := by
  obtain ⟨v, hv, _, hnm, _, _, _⟩ := hwf i hi
  simp [hoSW, hoSWKey, hv, hoLift, hnm]

theorem hoDiffers_neq_loc_const {n bound : Nat} {wild : Nat → Bool} {τ : HOSolution}
    (hwf : solWf n bound τ) {i : Nat} (hi : i < n) (hw : wild i = false) {c : String}
    (hd : hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 (.loc i))
      (hoSW (hoMaskWilds wild τ) 0 (.app c [])) = true) :
    hoSW τ 0 (.loc i) ≠ .app c [] := by
  have ha : hoSW (hoMaskWilds wild τ) 0 (.loc i) = hoSW τ 0 (.loc i) :=
    hoSW_mask_eq_of_noWild 0 (.loc i) (by simp [noWild, hw])
  have hb : hoSW (hoMaskWilds wild τ) 0 (.app c []) = .app c [] := by
    by_cases h : c = "@apply" <;> simp [hoSW, hoSWAppFrom, hoSWList, h]
  rw [ha, hb] at hd
  exact hoDiffers_ne_of_ground hd
    (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hi))
    (by simp [hoHasUnknown, hoHasUnknownList])

theorem hoDiffers_neq_loc_loc {n bound : Nat} {wild : Nat → Bool} {τ : HOSolution}
    (hwf : solWf n bound τ) {i j : Nat} (hi : i < n) (hj : j < n)
    (hwi : wild i = false) (hwj : wild j = false)
    (hd : hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 (.loc i))
      (hoSW (hoMaskWilds wild τ) 0 (.loc j)) = true) :
    hoSW τ 0 (.loc i) ≠ hoSW τ 0 (.loc j) := by
  rw [hoSW_mask_eq_of_noWild 0 (.loc i) (by simp [noWild, hwi]),
      hoSW_mask_eq_of_noWild 0 (.loc j) (by simp [noWild, hwj])] at hd
  exact hoDiffers_ne_of_ground hd
    (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hi))
    (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hj))

/-- **Law 6 soundness for `hoDiffers`:** whenever `hoDiffers 0 plainHOState [] a b = true`,
    no written, eta-long solution `σ` equates `hoSW σ 0 a` and `hoSW σ 0 b`. -/
theorem hoDiffers_no_sw_instance {a b : Term}
    (h : hoDiffers 0 plainHOState [] a b = true)
    {σ : HOSolution} (hw : σ.Written)
    (hna : hoIsNormal a = true) (hnb : hoIsNormal b = true)
    (hta : hoHasText a = false) (htb : hoHasText b = false)
    (hla : HOEtaLong σ a) (hlb : HOEtaLong σ b) :
    hoSW σ 0 a ≠ hoSW σ 0 b := by
  cases hu : (hoHasUnknown a || hoHasUnknown b)
  · simp only [Bool.or_eq_false_iff] at hu
    rw [hoSW_eq_self_of_noUnknown σ 0 a hu.1, hoSW_eq_self_of_noUnknown σ 0 b hu.2]
    exact hoDiffers_ne_of_ground h hu.1 hu.2
  · have href := TCalcSpec.Theory.hoDiffers_refuted h rfl rfl hu
    simp only [hoNoCommonInstance, Bool.or_eq_true] at href
    let n := max hoNoSolutionFuel (max (hoSize a) (hoSize b))
    have hwa := TCalcSpec.Theory.hoWrite_sw hw (n := n) (by omega) hna hta hla
    have hwb := TCalcSpec.Theory.hoWrite_sw hw (n := n) (by omega) hnb htb hlb
    rw [← hwa, ← hwb]
    rcases href with hfo | hpat
    · exact TCalcSpec.Theory.hoNoSolution_sound hfo hw n (fun _ hm => (List.not_mem_nil hm).elim)
    · exact TCalcSpec.Theory.hoPatRefutesQ_sound hpat hw hla hlb
        (fun _ hm => (List.not_mem_nil hm).elim) (by omega)
        (fun _ hm => (List.not_mem_nil hm).elim)

private def listSol : List (Nat × Term) → HOSolution
  | [], _ => none
  | (j, v) :: rest, k => if k == .vLocal j then some v else listSol rest k

private theorem listSol_written : ∀ ps : List (Nat × Term),
    (∀ p ∈ ps, hoIsNormal p.2 = true) → (listSol ps).Written
  | [], _, _, _, h => by simp [listSol] at h
  | (j, v) :: rest, hall, k, w, h => by
      simp only [listSol] at h
      split at h
      · cases Option.some.inj h; exact hall (j, v) List.mem_cons_self
      · exact listSol_written rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) k w h

private theorem listSol_map_loc : ∀ (js : List Nat) (args : List Term),
    js.Nodup → js.length = args.length →
    hoSWList (listSol (js.zip args)) 0 (js.map Term.loc) = args
  | [], [], _, _ => rfl
  | j :: js, a :: args, hnd, hlen => by
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, hoSWList, List.cons.injEq]
      constructor
      · simp [hoSW, hoSWKey, listSol, hoLift]
      · have heq : ∀ (ks : List Nat), j ∉ ks →
            hoSWList (listSol ((j, a) :: js.zip args)) 0 (ks.map Term.loc) =
            hoSWList (listSol (js.zip args)) 0 (ks.map Term.loc) := by
          intro ks hnot
          induction ks with
          | nil => rfl
          | cons k ks ih =>
              simp only [List.mem_cons, not_or] at hnot
              have hne : k ≠ j := fun he => hnot.1 he.symm
              simp only [List.map_cons, hoSWList, List.cons.injEq]
              refine ⟨?_, ih hnot.2⟩
              simp [hoSW, hoSWKey, listSol, hne]
        rw [heq js hnd.1]
        exact listSol_map_loc js args hnd.2 hlen

private theorem hoIsNormalList_map_loc : ∀ js : List Nat, hoIsNormalList (js.map Term.loc) = true
  | [] => rfl
  | _ :: js => by simp [hoIsNormalList, hoIsNormal, hoIsNormalList_map_loc js]

private theorem hoHasTextList_map_loc : ∀ js : List Nat, hoHasTextList (js.map Term.loc) = false
  | [] => rfl
  | _ :: js => by simp [hoHasTextList, hoHasText, hoHasTextList_map_loc js]

private theorem hoHeadsList_map_loc : ∀ js : List Nat, hoHeadsList (js.map Term.loc) = []
  | [] => rfl
  | _ :: js => by simp [hoHeadsList, hoHeads, hoHeadsList_map_loc js]

private theorem hoIsNormal_mem_of_list : ∀ {args : List Term},
    hoIsNormalList args = true → ∀ a ∈ args, hoIsNormal a = true
  | [], _, _, hm => (List.not_mem_nil hm).elim
  | x :: xs, h, a, hm => by
      simp only [hoIsNormalList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact h.1
      · exact hoIsNormal_mem_of_list h.2 a ht

/-- If `hoDiffers` separates a ground, normal, text-free term `x` from constructor pattern
    `(.app h [.loc j₁, ..., .loc jₖ])` with distinct wildcards (`h ≠ "@apply"`, `h ≠ "@text"`),
    then `x` is NOT any `k`-ary application of `h`. -/
theorem hoDiffers_ne_app_wilds {x : Term} {h : String} {js : List Nat}
    (hd : hoDiffers 0 plainHOState [] x (.app h (js.map Term.loc)) = true)
    (hApp : h ≠ "@apply") (hTxt : h ≠ "@text") (hnd : js.Nodup)
    (hnm : noMeta x = true) (hnorm : hoIsNormal x = true) (htxt : hoHasText x = false)
    {args : List Term} (hlen : args.length = js.length) :
    x ≠ .app h args := by
  intro heq; subst heq
  have hnormArgs : hoIsNormalList args = true := by
    simp only [hoIsNormal, Bool.and_eq_true] at hnorm; exact hnorm.1
  let σ := listSol (js.zip args)
  have hw : σ.Written := listSol_written (js.zip args) fun p hp =>
    hoIsNormal_mem_of_list hnormArgs p.2 (List.of_mem_zip hp).2
  have hnb : hoIsNormal (.app h (js.map Term.loc)) = true := by
    have h1 : (h == "@apply") = false := beq_false_of_ne hApp
    have h2 : (h == "@text") = false := beq_false_of_ne hTxt
    simp [hoIsNormal, hoIsNormalList_map_loc, h1, h2]
  have htb : hoHasText (.app h (js.map Term.loc)) = false := by
    have h2 : (h == "@text") = false := beq_false_of_ne hTxt
    simp [hoHasText, hoHasTextList_map_loc, h2]
  have hla : HOEtaLong σ (.app h args) := by
    intro p hp; rw [hoHeads_eq_nil_of_noMeta _ hnm] at hp; cases hp
  have hlb : HOEtaLong σ (.app h (js.map Term.loc)) := by
    intro p hp
    simp only [hoHeads, hoHeadOf, hApp, ↓reduceIte, hoHeadsList_map_loc, List.append_nil] at hp
    cases hp
  have hne := hoDiffers_no_sw_instance hd hw hnorm hnb htxt htb hla hlb
  apply hne
  rw [hoSW_eq_self_of_noUnknown σ 0 _ (hoHasUnknown_false_of_noMeta _ hnm)]
  simp only [hoSW, hoSWAppFrom, hApp, ↓reduceIte, Term.app.injEq, true_and]
  exact (listSol_map_loc js args hnd hlen.symm).symm

theorem hoDiffers_ne_app1 {x : Term} {h : String} {j : Nat}
    (hd : hoDiffers 0 plainHOState [] x (.app h [.loc j]) = true)
    (hApp : h ≠ "@apply") (hTxt : h ≠ "@text")
    (hnm : noMeta x = true) (hnorm : hoIsNormal x = true) (htxt : hoHasText x = false)
    (u : Term) : x ≠ .app h [u] :=
  hoDiffers_ne_app_wilds (js := [j]) hd hApp hTxt (by simp) hnm hnorm htxt rfl

theorem hoDiffers_ne_app2 {x : Term} {h : String} {j₁ j₂ : Nat} (hne : j₁ ≠ j₂)
    (hd : hoDiffers 0 plainHOState [] x (.app h [.loc j₁, .loc j₂]) = true)
    (hApp : h ≠ "@apply") (hTxt : h ≠ "@text")
    (hnm : noMeta x = true) (hnorm : hoIsNormal x = true) (htxt : hoHasText x = false)
    (u₁ u₂ : Term) : x ≠ .app h [u₁, u₂] :=
  hoDiffers_ne_app_wilds (js := [j₁, j₂]) hd hApp hTxt (by simp [hne]) hnm hnorm htxt rfl

theorem hoDiffers_ne_app3 {x : Term} {h : String} {j₁ j₂ j₃ : Nat}
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (hd : hoDiffers 0 plainHOState [] x (.app h [.loc j₁, .loc j₂, .loc j₃]) = true)
    (hApp : h ≠ "@apply") (hTxt : h ≠ "@text")
    (hnm : noMeta x = true) (hnorm : hoIsNormal x = true) (htxt : hoHasText x = false)
    (u₁ u₂ u₃ : Term) : x ≠ .app h [u₁, u₂, u₃] :=
  hoDiffers_ne_app_wilds (js := [j₁, j₂, j₃]) hd hApp hTxt
    (by simp [h12, h13, h23]) hnm hnorm htxt rfl

theorem hoDiffers_symm_ground_right {pat atom : Term}
    (hd : hoDiffers 0 plainHOState [] pat atom = true)
    {σ : HOSolution} (hw : σ.Written)
    (hnp : hoIsNormal pat = true) (hna : hoIsNormal atom = true)
    (htp : hoHasText pat = false) (hta : hoHasText atom = false)
    (hlp : HOEtaLong σ pat) (hma : noMeta atom = true) :
    hoSW σ 0 pat ≠ atom := by
  have hla : HOEtaLong σ atom := fun p hp => by
    rw [hoHeads_eq_nil_of_noMeta _ hma] at hp; cases hp
  have hne := hoDiffers_no_sw_instance hd hw hnp hna htp hta hlp hla
  rwa [hoSW_eq_self_of_noUnknown σ 0 _ (hoHasUnknown_false_of_noMeta _ hma)] at hne

/-! ## Scoped instantiation semantics into `TCalcSpec.Theory.SDerivable` -/

mutual
/-- A name bound constrains the locals, while a judgment is the atom
    itself. Disequations (`neq`) and negated store scans (`absent`) are read
    directly through `TCalcSpec.HigherOrder.hoDiffers` with wildcard local slots
    (`wild i = true`, i.e. `"$_"` / `"$_*"`) left unbound (Law 6 sound disequation:
    no instantiation of wildcards makes the two sides equal).
    The positions of a fresh block's premises are fixed across its cofinite openings.
    Each position becomes one scoped universal premise. -/
inductive PremInst (store : Term → Prop) (famHead : String → String) (wild : Nat → Bool) :
    Nat → HOSolution → PaperPrem → List (ScopedPrem String Term) → Prop where
  | atom {bound τ p args} :
      PremInst store famHead wild bound τ (.atom p args)
        [.req (.app p (args.map (hoSW τ 0)))]
  | equal {bound τ a b} (checked : writtenEqual wild τ a b = true) :
      PremInst store famHead wild bound τ (.equal a b) []
  | neq {bound τ a b}
      (hne : hoDiffers 0 plainHOState []
        (hoSW (hoMaskWilds wild τ) 0 a)
        (hoSW (hoMaskWilds wild τ) 0 b) = true) :
      PremInst store famHead wild bound τ (.neq a b) []
  | absent {bound τ g}
      (habs : ∀ a, store a →
        hoDiffers 0 plainHOState []
          (hoSW (hoMaskWilds wild τ) 0 g) a = true) :
      PremInst store famHead wild bound τ (.absent g) []
  | fresh {bound τ x body count} {children : Nat → Fin count → ScopedPrem String Term}
      (opened : ∀ k, bound ≤ k →
        PremListInst store famHead wild (k + 1) (updLoc τ x (freshAtom k)) body (List.ofFn (children k))) :
      PremInst store famHead wild bound τ (.fresh x body) (List.ofFn (fun i => .all fun k => children k i))
  | each {bound τ e c coll body ms insts}
      (hmem : TCalcSpec.Sets.members c (hoSW τ 0 coll) = some ms)
      (heach : EachPremInst store famHead wild bound τ e body ms insts) :
      PremInst store famHead wild bound τ (.each e c coll body) insts
  | withAssump {bound τ fam args body insts}
      (hbody : PremListInst store famHead wild bound τ body insts) :
      PremInst store famHead wild bound τ (.withAssump fam args body)
        (insts.map (.withAssump fam (.app (famHead fam) (args.map (hoSW τ 0)))))
  | reset {bound τ fams body insts}
      (hbody : PremListInst store famHead wild bound τ body insts) :
      PremInst store famHead wild bound τ (.reset fams body) (insts.map (.reset fams))
  | empty {bound τ fams} :
      PremInst store famHead wild bound τ (.empty fams) [.empty fams]

inductive EachPremInst (store : Term → Prop) (famHead : String → String) (wild : Nat → Bool) :
    Nat → HOSolution → Nat → PaperPrem → List Term → List (ScopedPrem String Term) → Prop where
  | nil {bound τ e body} : EachPremInst store famHead wild bound τ e body [] []
  | cons {bound τ e body m ms im ims}
      (hm : PremInst store famHead wild bound (updLoc τ e m) body im)
      (hms : EachPremInst store famHead wild bound τ e body ms ims) :
      EachPremInst store famHead wild bound τ e body (m :: ms) (im ++ ims)

inductive PremListInst (store : Term → Prop) (famHead : String → String) (wild : Nat → Bool) :
    Nat → HOSolution → List PaperPrem → List (ScopedPrem String Term) → Prop where
  | nil {bound τ} : PremListInst store famHead wild bound τ [] []
  | cons {bound τ p ps ip ips}
      (hp : PremInst store famHead wild bound τ p ip)
      (hps : PremListInst store famHead wild bound τ ps ips) :
      PremListInst store famHead wild bound τ (p :: ps) (ip ++ ips)
end

/-- The premises in one fresh block can use the same opening. Combining
    the finitely many exceptional sets makes their cofinite checks joint. -/
theorem freshBlock_iff {R : ScopedInst String Term → Prop}
    {Γ : List (String × Term)} {count : Nat} (child : Nat → Fin count → ScopedPrem String Term) :
    (∀ p ∈ List.ofFn (fun i => .all fun k => child k i), SPremDerivable R Γ p) ↔
      ∃ avoid : List Nat, ∀ k, k ∉ avoid → ∀ i, SPremDerivable R Γ (child k i) := by
  constructor
  · intro each
    have openings (i : Fin count) : ∃ denied : List Nat, ∀ k, k ∉ denied →
        SPremDerivable R Γ (child k i) := by
      have h := each _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      cases h with
      | all denied opens => exact ⟨denied, opens⟩
    classical
    let excluded := fun i => (openings i).choose
    refine ⟨(List.ofFn excluded).flatten, fun k outside i => (openings i).choose_spec k ?_⟩
    intro denied
    exact outside (List.mem_flatten.mpr ⟨excluded i, List.mem_ofFn.mpr ⟨i, rfl⟩, denied⟩)
  · rintro ⟨avoid, together⟩ p member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact .all avoid fun k outside => together k outside i

/-- A valid closed, Miller-fresh instance of a single `infer` `PaperRule` at frontier `bound`. -/
def InferInst (store : Term → Prop) (famHead : String → String)
    (r : PaperRule) (inst : ScopedInst String Term) : Prop :=
  ∃ c τ bound,
    r.kind = .infer ∧
    r.concls = [c] ∧
    solWf r.nlocals bound τ ∧
    PremListInst store famHead r.isWild bound τ r.prems inst.prems ∧
    inst.concl = hoSW τ 0 c

/-- The combined scoped-instance relation of paper rules and sealed store facts. -/
inductive PaperTheory (store : Term → Prop) (famHead : String → String)
    (rules : List PaperRule) : ScopedInst String Term → Prop where
  | storeFact {a : Term} (hs : store a) :
      PaperTheory store famHead rules ⟨[], a⟩
  | inferRule {r : PaperRule} {inst : ScopedInst String Term}
      (hr : r ∈ rules) (hi : InferInst store famHead r inst) :
      PaperTheory store famHead rules inst

/-- **Soundness of a paper `.tcalc` rule list** via `TCalcSpec.Theory.SDerivable.sound`:
    if the sealed store facts and each rule instance satisfy the
    interpretation, every derivable judgment holds in it. -/
theorem paper_sound {store : Term → Prop} {famHead : String → String}
    {rules : List PaperRule} {M : Term → Prop}
    (hStore : ∀ a, store a → M a)
    (hRules : ∀ r ∈ rules, ∀ inst, InferInst store famHead r inst →
      (∀ p ∈ inst.prems, PremHolds M p) → M inst.concl)
    {Γ : List (String × Term)} (hΓ : ∀ e ∈ Γ, M e.2)
    {j : Term} (h : SDerivable (PaperTheory store famHead rules) Γ j) : M j :=
  h.sound (fun inst hinst hprems =>
    match hinst with
    | .storeFact hs => hStore _ hs
    | .inferRule hr hi => hRules _ hr inst hi hprems) hΓ

/-! ## Positive and negative controls -/

section Controls

private def sampleOk : String :=
  "(notation bool (tyapp (g \"bool\") nil))\n" ++
  "(infer sample/refl (tm $t $A) --- (thm nil (eq $A $t $t)))\n" ++
  "(infer sample/beta (tm (abs $A (x. ($b x))) $B) --- (res ($b $A)))\n"

private def sampleBadDoubleBar : String :=
  "(infer sample/bad (a $x) --- (b $x) --- (c $x))\n"

-- Positive control: `readFile` + `decodeRules` parses notations, named binders, and HOAS apps.
#guard match readFile sampleOk with
  | .ok es =>
      match decodeRules (.spine "cons" "nil") es with
      | some rs => rs.map (·.name) == ["sample/refl", "sample/beta"]
      | none => false
  | .error _ => false

/-- Positive kernel control: `decodeRules` on already-parsed entries reduces purely by `rfl`. -/
example :
    (decodeRules (.spine "cons" "nil")
      [.form (.app "infer" [.app "sample/refl" [],
          .app "tm" [.app "$t" [], .app "$A" []],
          .app "---" [],
          .app "thm" [.app "nil" [], .app "eq" [.app "$A" [], .app "$t" [], .app "$t" []]]])]).map
      (List.map (·.name)) = some ["sample/refl"] := rfl

-- Negative control: a rule with two dash bars is rejected by `parseRawRule`.
#guard match readFile sampleBadDoubleBar with
  | .ok es => (extractRawRules es).isEmpty
  | .error _ => false

/-- Negative kernel control: `parseRawRule` rejects a rule with two dash bars by `rfl`. -/
example :
    parseRawRule (.app "infer" [.app "bad" [], .app "a" [], .app "---" [],
      .app "b" [], .app "---" [], .app "c" []]) = none := rfl

/-- Negative control: `splitTurnstile` rejects a bar shorter than three hyphens. -/
example : splitTurnstile [.app "a" [], .app "--" [], .app "b" []] = none := rfl

example (τ : HOSolution) :
    PremInst (fun _ => False) id (fun _ => false) 3 τ (.fresh 0 [.atom "opened" [.loc 0]])
      [.all (fun k => .req (.app "opened" [freshAtom k]))] := by
  change PremInst _ _ _ _ _ _ (List.ofFn
    (fun _ : Fin 1 => .all fun k => .req (.app "opened" [freshAtom k])))
  refine .fresh (children := fun k _ => .req (.app "opened" [freshAtom k])) ?_
  intro k _
  change PremListInst _ _ _ (k + 1) (updLoc τ 0 (freshAtom k)) _
    [.req (.app "opened" [freshAtom k])]
  exact .cons .atom .nil

example : resolveVar [] ((MetaEnv.mk []).allocFresh).2 "$x" = (1, ⟨["", "$x"]⟩) := rfl

-- Positive & negative kernel controls for `hoDiffers` wildcard disequations (Law 6):
/-- Kernel-reduction controls for `isWildName` (`$_` / `$_foo` vs `$x` / `""`). -/
example : isWildName "$_" = true ∧ isWildName "$_foo" = true ∧
    isWildName "$x" = false ∧ isWildName "" = false := by decide

/-- Positive control: a fresh variable atom is separated from `(Sort $_)` under `hoDiffers`. -/
example : hoDiffers 0 plainHOState [] (.app "fv" [.app "lv" [.name 0]]) (.app "Sort" [.loc 1]) = true := by
  decide

/-- Negative control: `(Sort l-zero)` is NOT separated from `(Sort $_)` under `hoDiffers`. -/
example : hoDiffers 0 plainHOState [] (.app "Sort" [.app "l-zero" []]) (.app "Sort" [.loc 1]) = false := by
  decide

/-- Negative Miller-occurs control: `(x. App c x)` matches `(x. App $_f x)` (`c` is closed). -/
example : hoDiffers 0 plainHOState [] (.lam (.app "App" [.app "c" [], .bvar 0]))
    (.lam (.app "App" [.loc 1, .bvar 0])) = false := by
  decide

/-- Positive Miller-occurs control: `(x. App x x)` is separated from `(x. App $_f x)` (`x # $_f`). -/
example : hoDiffers 0 plainHOState [] (.lam (.app "App" [.bvar 0, .bvar 0]))
    (.lam (.app "App" [.loc 1, .bvar 0])) = true := by
  decide

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
