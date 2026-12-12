module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Runs

/-!
# Shared Source Bridge from `#module_file` (`ModuleSource.Module`) to `ModuleReading`

Bridges parsed `.module` files (produced by `#module_file`, with zero hand-copying of rules)
directly into `ModuleReading`:

1. **Universal first-order signature (`foSignature`)**:
   - `constants := Empty`, `vars := ℕ` (`slots := Equiv.refl ℕ`),
     `functionSymbols := String × ℕ` (`functionArity := Prod.snd`),
     `relationSymbols := String × ℕ` (`relationArity := Prod.snd`).
   - Every `.module` constructor/judgment `h(a₁, …, aₖ)` maps directly to `mkApp h [t₁, …, tₖ]`
     without any arity-table lookup in types.
2. **Lossless extraction (`extractSingleTheory?`, `rewriteRuleToModuleRule?`, `rowRule`)**:
   - Extracts a single-theory, 0-import, 0-equation, 0-binder, pure first-order `.module` into
     `M := rowRule rows : Fin rows.length → ModuleRule (readingSignature foSignature (Fin rows.length))`.
   - `rowRule` converts one rule at a time (`rows[i]`), so proofs on a batch of rows evaluate in
     O(1) per row rather than re-converting the full module.
3. **Kernel-decidable certification (`decide +kernel`)**:
   - `allRulesValidBool`, `uniqueAritiesBool`, `allRangeRestrictedBool`, `allQueriesBoundBool`,
     and `callClosedBool` with sound Lean theorems discharging `RangeRestricted`, `QueriesBound`,
     and call-closure of any sub-fragment `S`.
4. **Value-decoded soundness and T1 transfer**:
   - `evalTerm evalCon` recursively decodes ground terms via a flat non-recursive constructor table
     `evalCon : String → List Val → Option Val`.
   - `CallSound`, `RowSound`, `derives_sound_of_closed_rows`, `closure_sound_of_closed_rows`
     (via `ModuleReading.Correctness.valueRow_mem_closure_iff`), and
     `terminal_run_sound_of_closed_rows` (via `ModuleReading.Runs.terminal_run_rows`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

open Mettapedia.Logic.LP (LPSignature Term Atom Subst)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern GrammarRule RewriteRule)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Block Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax
  (consequence Discipline DisciplinedStep TerminalWith Determinate)

/-! ## Section 1: Universal First-Order Signature and `mkApp` / `unApp` -/

/-- Universal first-order LP signature shared by all `.module` kernel bridges:
function and relation symbols carry their arity directly (`String × ℕ`) so `Fin (arity f)`
reduces definitionally without table lookups, and `vars := ℕ` gives `slots := Equiv.refl ℕ`. -/
abbrev foSignature : LPSignature.{0, 0, 0, 0} where
  constants := Empty
  vars := ℕ
  relationSymbols := String × ℕ
  relationArity := Prod.snd
  functionSymbols := String × ℕ
  functionArity := Prod.snd

abbrev FTerm (L : Type) := Term (readingSignature foSignature L)
abbrev FAtom (L : Type) := Atom (readingSignature foSignature L)
abbrev FSubst (L : Type) := Subst (readingSignature foSignature L)
abbrev FPremise (L : Type) :=
  ModuleReading.Premise (readingSignature foSignature L)
abbrev FModuleRule (L : Type) :=
  ModuleReading.ModuleRule (readingSignature foSignature L)

/-- Construct a module-level constructor or call term `h(args)` in `readingSignature foSignature L`. -/
def mkApp {L : Type} (h : String) (args : List (FTerm L)) : FTerm L :=
  .app (.con (h, args.length)) (fun i => args.get i)

/-- Destruct a module-level constructor or call term back to `(head, args)`. -/
def unApp {L : Type} : FTerm L → Option (String × List (FTerm L))
  | .app (.con (h, _)) ts => some (h, List.ofFn ts)
  | _ => none

/-- Head symbol of a module-level term, if it is a `.con` application. -/
def termHead? {L : Type} : FTerm L → Option String
  | .app (.con (h, _)) _ => some h
  | _ => none

/-- Construct a relation-query atom `rel(args)` in `readingSignature foSignature L`. -/
def mkAtom {L : Type} (rel : String) (args : List (FTerm L)) : FAtom L :=
  ⟨(rel, args.length), fun i => args.get i⟩

@[simp] theorem unApp_mkApp {L : Type} (h : String) (args : List (FTerm L)) :
    unApp (mkApp h args) = some (h, args) := by
  simp only [unApp, mkApp, Option.some.injEq, Prod.mk.injEq, true_and]
  apply List.ext_get (by simp [Head.arity])
  intro n h1 h2
  simp [List.get_eq_getElem]; rfl

@[simp] theorem termHead?_mkApp {L : Type} (h : String) (args : List (FTerm L)) :
    termHead? (mkApp h args) = some h := rfl

@[simp] theorem applyTerm_mkApp {L : Type} (θ : FSubst L) (h : String) (args : List (FTerm L)) :
    θ.applyTerm (mkApp h args) = mkApp h (args.map θ.applyTerm) := by
  unfold mkApp
  rw [Mettapedia.Logic.LP.Subst.applyTerm_app]
  congr 1
  · simp
  · apply (Fin.heq_fun_iff (by simp)).mpr
    intro i
    exact (List.getElem_map _).symm

@[simp] theorem applyAtom_mkAtom {L : Type} (θ : FSubst L) (rel : String) (args : List (FTerm L)) :
    θ.applyAtom (mkAtom rel args) = mkAtom rel (args.map θ.applyTerm) := by
  simp only [mkAtom, Mettapedia.Logic.LP.Subst.applyAtom]
  apply Atom.ext
  · simp
  · apply (Fin.heq_fun_iff (by simp)).mpr
    intro i
    exact (List.getElem_map _).symm

@[simp] theorem termHead?_applyTerm_mkApp {L : Type} (θ : FSubst L)
    (h : String) (args : List (FTerm L)) :
    termHead? (θ.applyTerm (mkApp h args)) = some h := by
  rw [applyTerm_mkApp, termHead?_mkApp]

theorem isGround_mkApp {L : Type} {h : String} {args : List (FTerm L)} :
    (mkApp h args).isGround ↔ ∀ a ∈ args, a.isGround := by
  constructor
  · intro hg a hmem
    obtain ⟨i, rfl⟩ := List.get_of_mem hmem
    exact hg i
  · intro hall i
    exact hall (args.get i) (List.get_mem args i)

theorem isGround_mkAtom {L : Type} {rel : String} {args : List (FTerm L)} :
    (mkAtom rel args).isGround ↔ ∀ a ∈ args, a.isGround := by
  constructor
  · intro hg a hmem
    obtain ⟨i, rfl⟩ := List.get_of_mem hmem
    exact hg i
  · intro hall i
    exact hall (args.get i) (List.get_mem args i)

/-! ## Section 2: Extracting `ModuleReading` Rules Directly from `#module_file` -/

/-- Flatten a linear chain of `extend` blocks in a theory body. -/
def linearBlocks : Expr → Option (List Block)
  | .extend none blocks => some blocks
  | .extend (some base) blocks => (linearBlocks base).map (· ++ blocks)
  | _ => none

/-- Extract `(constructors, rewrites)` from a closed single-theory `.module` with 0 imports,
0 bare collections, and 0 equations (allowing either an omitted entry or `theory <thyName>()`). -/
def extractSingleTheory? (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (modName thyName : String) : Option (List GrammarRule × List RewriteRule) := do
  guard (m.imports.isEmpty && m.name == modName)
  let entryOk := match m.entry with
    | none => true
    | some ([ent], []) => ent == thyName
    | _ => false
  guard (entryOk == true)
  match m.theories with
  | [th] =>
      guard (th.name == thyName && th.params.isEmpty)
      let [.types _, .terms ctors [], .rewrites rows] ← linearBlocks th.body | none
      return (ctors, rows)
  | _ => none

mutual
  /-- Collect free variable names appearing in a `Pattern` (order preserved). -/
  def collectPatVars : Pattern → List String
    | .fvar x => [x]
    | .apply _ args => collectPatVarsList args
    | _ => []

  def collectPatVarsList : List Pattern → List String
    | [] => []
    | p :: ps => collectPatVars p ++ collectPatVarsList ps
end

/-- Collect free variable names appearing in an OSLF `Premise`. -/
def collectPremVars : Mettapedia.OSLF.MeTTaIL.Syntax.Premise → List String
  | .congruence src tgt => collectPatVars src ++ collectPatVars tgt
  | .relationQuery _ args => collectPatVarsList args
  | _ => []

/-- Deduplicated variable table for one `RewriteRule`. -/
def ruleVarEnv (r : RewriteRule) : List String :=
  (collectPatVars r.left ++ r.premises.flatMap collectPremVars ++ collectPatVars r.right).eraseDups

mutual
  /-- Translate a first-order `Pattern` to an `FTerm L`, interning variable names via `env.idxOf`. -/
  def patToTerm? {L : Type} (env : List String) : Pattern → Option (FTerm L)
    | .fvar x => some (.var (env.idxOf x))
    | .apply h args => (patToTermList? env args).map (mkApp h)
    | _ => none

  def patToTermList? {L : Type} (env : List String) : List Pattern → Option (List (FTerm L))
    | [] => some []
    | p :: ps => do
        let t ← patToTerm? env p
        let ts ← patToTermList? env ps
        return t :: ts
end

/-- Translate an OSLF `Premise` (`.congruence` or `.relationQuery`) to a `ModuleReading.Premise`. -/
def premToPrem? {L : Type} (env : List String) :
    Mettapedia.OSLF.MeTTaIL.Syntax.Premise → Option (FPremise L)
  | .congruence src tgt => do
      let s ← patToTerm? env src
      let t ← patToTerm? env tgt
      return .call s t
  | .relationQuery rel args => do
      let ts ← patToTermList? env args
      return .query (mkAtom rel ts)
  | _ => none

def premsToPrems? {L : Type} (env : List String) :
    List Mettapedia.OSLF.MeTTaIL.Syntax.Premise → Option (List (FPremise L))
  | [] => some []
  | p :: ps => do
      let q ← premToPrem? env p
      let qs ← premsToPrems? env ps
      return q :: qs

/-- Translate one `RewriteRule` from `#module_file` into a `ModuleReading.ModuleRule`.
Rejects any rule with binders (`bindings.isSome`), non-application LHS, or non-first-order patterns. -/
def rewriteRuleToModuleRule? {L : Type} (r : RewriteRule) : Option (FModuleRule L) := do
  guard r.bindings.isNone
  match r.left with
  | .apply _ _ =>
      let env := ruleVarEnv r
      let lhs ← patToTerm? env r.left
      let prems ← premsToPrems? env r.premises
      let rhs ← patToTerm? env r.right
      return ⟨lhs, prems, rhs⟩
  | _ => none

/-- Inhabited fallback rule (never reached once `allRulesValidBool rows = true`). -/
def fallbackRule {L : Type} : FModuleRule L :=
  ⟨mkApp "__invalid__" [], [], mkApp "__invalid__" []⟩

/-- Convert rule `i` of a parsed `.module` `rows` list on demand (O(1) per rule lookup!). -/
def rowRule (rows : List RewriteRule) (i : Fin rows.length) :
    FModuleRule (Fin rows.length) :=
  (rewriteRuleToModuleRule? (rows.get i)).getD fallbackRule

/-- Boolean check that every `RewriteRule` in `rows` translates losslessly to a `ModuleRule`. -/
def allRulesValidBool (rows : List RewriteRule) : Bool :=
  rows.all fun r => (rewriteRuleToModuleRule? (L := Unit) r).isSome

/-! ## Section 3: Decidable `RangeRestricted`, `QueriesBound`, and `CallClosed` Checks -/

/-- Computable list of variable indices in a term. -/
def termVars {L : Type} : FTerm L → List ℕ
  | .var v => [v]
  | .const c => nomatch c
  | .app _ ts => (List.ofFn fun i => termVars (ts i)).flatten

/-- Computable list of variable indices in an atom. -/
def atomVars {L : Type} (a : FAtom L) : List ℕ :=
  (List.ofFn fun i => termVars (a.args i)).flatten

theorem mem_termVars_iff {L : Type} (t : FTerm L) (v : ℕ) :
    v ∈ termVars t ↔ v ∈ t.freeVars := by
  induction t with
  | var w => simp [termVars, Term.freeVars]
  | const c => exact nomatch c
  | app f ts ih =>
    simp only [termVars, Term.freeVars, List.mem_flatten, List.mem_ofFn, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hv⟩
      exact ⟨i, (ih i).mp hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨termVars (ts i), ⟨i, rfl⟩, (ih i).mpr hv⟩

theorem mem_atomVars_iff {L : Type} (a : FAtom L) (v : ℕ) :
    v ∈ atomVars a ↔ v ∈ a.freeVars := by
  simp only [atomVars, Atom.freeVars, List.mem_flatten, List.mem_ofFn, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hv⟩
    exact ⟨i, (mem_termVars_iff _ _).mp hv⟩
  · rintro ⟨i, hv⟩
    exact ⟨termVars (a.args i), ⟨i, rfl⟩, (mem_termVars_iff _ _).mpr hv⟩

/-- Computable check matching `ModuleReading.BoundOk`. -/
def boundOkBool {L : Type} : List ℕ → List (FPremise L) → FTerm L → Bool
  | bound, [], rhs => (termVars rhs).all bound.contains
  | bound, .call src tgt :: rest, rhs =>
      (termVars src).all bound.contains && boundOkBool (bound ++ termVars tgt) rest rhs
  | bound, .query atom :: rest, rhs =>
      boundOkBool (bound ++ atomVars atom) rest rhs

/-- Computable check matching `ModuleReading.QueriesBound`. -/
def queriesBoundAuxBool {L : Type} : List ℕ → List (FPremise L) → Bool
  | _, [] => true
  | bound, .call _ tgt :: rest => queriesBoundAuxBool (bound ++ termVars tgt) rest
  | bound, .query atom :: rest =>
      (atomVars atom).all bound.contains && queriesBoundAuxBool (bound ++ atomVars atom) rest

def rangeRestrictedBool {L : Type} (r : FModuleRule L) : Bool :=
  boundOkBool (termVars r.lhs) r.premises r.rhs

def queriesBoundBool {L : Type} (r : FModuleRule L) : Bool :=
  queriesBoundAuxBool (termVars r.lhs) r.premises

theorem boundOk_of_bool {L : Type} {rhs : FTerm L} :
    ∀ {bound : List ℕ} {S : Finset ℕ} {ps : List (FPremise L)},
      (∀ v ∈ bound, v ∈ S) →
      boundOkBool bound ps rhs = true →
      BoundOk S ps rhs
  | bound, S, [], hsub, hok => by
    intro v hv
    have hv' : v ∈ termVars rhs := (mem_termVars_iff rhs v).mpr hv
    have hmem : bound.contains v = true := (List.all_eq_true.mp hok) v hv'
    exact hsub v (List.contains_iff_mem.mp hmem)
  | bound, S, .call src tgt :: rest, hsub, hok => by
    simp only [boundOkBool, Bool.and_eq_true] at hok
    refine ⟨?_, boundOk_of_bool ?_ hok.2⟩
    · intro v hv
      have hv' : v ∈ termVars src := (mem_termVars_iff src v).mpr hv
      have hmem : bound.contains v = true := (List.all_eq_true.mp hok.1) v hv'
      exact hsub v (List.contains_iff_mem.mp hmem)
    · intro v hv
      rcases List.mem_append.mp hv with hb | ht
      · exact Finset.mem_union_left _ (hsub v hb)
      · exact Finset.mem_union_right _ ((mem_termVars_iff tgt v).mp ht)
  | bound, S, .query atom :: rest, hsub, hok => by
    simp only [boundOkBool] at hok
    exact boundOk_of_bool (bound := bound ++ atomVars atom) (S := S ∪ atom.freeVars) (fun v hv => by
      rcases List.mem_append.mp hv with hb | ha
      · exact Finset.mem_union_left _ (hsub v hb)
      · exact Finset.mem_union_right _ ((mem_atomVars_iff atom v).mp ha)) hok

theorem rangeRestricted_of_bool {L : Type} {r : FModuleRule L}
    (hok : rangeRestrictedBool r = true) : RangeRestricted r := by
  rw [rangeRestricted_iff_boundOk (ρ := readingSignature foSignature L)]
  exact boundOk_of_bool (fun v hv => (mem_termVars_iff r.lhs v).mp hv) hok

private theorem queriesBoundAux_sound {L : Type} :
    ∀ {bound : List ℕ} {S : Finset ℕ} {ps : List (FPremise L)},
      (∀ v ∈ bound, v ∈ S) →
      queriesBoundAuxBool bound ps = true →
      ∀ (pre : List (FPremise L)) (atom : FAtom L) (post : List (FPremise L)),
        ps = pre ++ ModuleReading.Premise.query atom :: post →
        atom.freeVars ⊆ S ∪ bindsAll pre
  | _, _, [], _, _, pre, atom, post, hsplit => by
    cases pre <;> simp at hsplit
  | bound, S, .call src tgt :: rest, hsub, hok, pre, atom, post, hsplit => by
    cases pre with
    | nil => simp at hsplit
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, hrest⟩ := hsplit
      have ih := queriesBoundAux_sound (bound := bound ++ termVars tgt)
        (S := S ∪ tgt.freeVars)
        (fun v hv => by
          rcases List.mem_append.mp hv with hb | ht
          · exact Finset.mem_union_left _ (hsub v hb)
          · exact Finset.mem_union_right _ ((mem_termVars_iff tgt v).mp ht))
        hok pre' atom post hrest
      simpa [bindsAll, ModuleReading.Premise.binds, Finset.union_assoc] using ih
  | bound, S, .query a :: rest, hsub, hok, pre, atom, post, hsplit => by
    simp only [queriesBoundAuxBool, Bool.and_eq_true] at hok
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, ModuleReading.Premise.query.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      intro v hv
      have hv' : v ∈ atomVars a := (mem_atomVars_iff a v).mpr hv
      have hmem : bound.contains v = true := (List.all_eq_true.mp hok.1) v hv'
      exact Finset.mem_union_left _ (hsub v (List.contains_iff_mem.mp hmem))
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, hrest⟩ := hsplit
      have ih := queriesBoundAux_sound (bound := bound ++ atomVars a)
        (S := S ∪ a.freeVars)
        (fun v hv => by
          rcases List.mem_append.mp hv with hb | ha
          · exact Finset.mem_union_left _ (hsub v hb)
          · exact Finset.mem_union_right _ ((mem_atomVars_iff a v).mp ha))
        hok.2 pre' atom post hrest
      simpa [bindsAll, ModuleReading.Premise.binds, Finset.union_assoc] using ih

theorem queriesBound_of_bool {L : Type} {r : FModuleRule L}
    (hok : queriesBoundBool r = true) : QueriesBound r := by
  intro pre atom post hsplit
  exact queriesBoundAux_sound (fun v hv => (mem_termVars_iff r.lhs v).mp hv) hok pre atom post hsplit

/-- Certify `∀ i : Fin rows.length, RangeRestricted (rowRule rows i)` in O(N) via `decide +kernel`. -/
def allRangeRestrictedBool (rows : List RewriteRule) : Bool :=
  rows.all fun r =>
    rangeRestrictedBool ((rewriteRuleToModuleRule? (L := Fin rows.length) r).getD fallbackRule)

theorem allRangeRestricted_of_bool {rows : List RewriteRule}
    (h : allRangeRestrictedBool rows = true) :
    ∀ i : Fin rows.length, RangeRestricted (rowRule rows i) := by
  intro i
  exact rangeRestricted_of_bool (List.all_eq_true.mp h (rows.get i) (List.get_mem rows i))

/-- Certify `∀ i : Fin rows.length, QueriesBound (rowRule rows i)` in O(N) via `decide +kernel`. -/
def allQueriesBoundBool (rows : List RewriteRule) : Bool :=
  rows.all fun r =>
    queriesBoundBool ((rewriteRuleToModuleRule? (L := Fin rows.length) r).getD fallbackRule)

theorem allQueriesBound_of_bool {rows : List RewriteRule}
    (h : allQueriesBoundBool rows = true) :
    ∀ i : Fin rows.length, QueriesBound (rowRule rows i) := by
  intro i
  exact queriesBound_of_bool (List.all_eq_true.mp h (rows.get i) (List.get_mem rows i))

/-- Check in O(N) that every rule in `rows` whose LHS head is in `heads` only makes call premises
whose head is also in `heads`. -/
def callClosedBool (rows : List RewriteRule) (heads : List String) : Bool :=
  rows.all fun rw =>
    let r := (rewriteRuleToModuleRule? (L := Fin rows.length) rw).getD fallbackRule
    match termHead? r.lhs with
    | some h =>
        if heads.contains h then
          r.premises.all fun
            | .call src _ =>
                match termHead? src with
                | some ch => heads.contains ch
                | none => false
            | .query _ => true
        else true
    | none => true

/-- Semantic call-closure predicate for a set of judgment heads `S`. -/
def CallClosed {L : Type} (M : L → FModuleRule L) (S : String → Prop) : Prop :=
  ∀ l h, termHead? (M l).lhs = some h → S h →
    ∀ src tgt, ModuleReading.Premise.call src tgt ∈ (M l).premises →
      ∃ ch, termHead? src = some ch ∧ S ch

theorem callClosed_of_bool {rows : List RewriteRule} {heads : List String}
    (hok : callClosedBool rows heads = true) :
    CallClosed (rowRule rows) (fun h => h ∈ heads) := by
  intro i h hlhs hmem src tgt hprem
  have hi := List.all_eq_true.mp hok (rows.get i) (List.get_mem rows i)
  change (match termHead? (rowRule rows i).lhs with
    | some h' =>
        if heads.contains h' then
          (rowRule rows i).premises.all fun
            | .call src _ =>
                match termHead? src with
                | some ch => heads.contains ch
                | none => false
            | .query _ => true
        else true
    | none => true) = true at hi
  simp only [hlhs, List.contains_iff_mem.mpr hmem, ↓reduceIte] at hi
  have hp := List.all_eq_true.mp hi (.call src tgt) hprem
  cases hch : termHead? src with
  | none => simp [hch] at hp
  | some ch =>
    simp only [hch, List.contains_iff_mem] at hp
    exact ⟨ch, rfl, hp⟩

/-! ## Section 4: Value Decoding (`evalTerm`), `CallSound`, `RowSound`, and Master Bridge -/

/-- Sequence a list of optional values (`some` iff every element is `some`). -/
def sequenceOption {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (sequenceOption xs).map (x :: ·)

@[simp] theorem sequenceOption_nil {α : Type*} :
    sequenceOption ([] : List (Option α)) = some [] := rfl

@[simp] theorem sequenceOption_cons_some {α : Type*} (x : α) (xs : List (Option α)) :
    sequenceOption (some x :: xs) = (sequenceOption xs).map (x :: ·) := rfl

@[simp] theorem sequenceOption_cons_none {α : Type*} (xs : List (Option α)) :
    sequenceOption (none :: xs) = none := rfl

theorem sequenceOption_cons_eq_some {α : Type*} {o : Option α} {os : List (Option α)} {vs : List α} :
    sequenceOption (o :: os) = some vs ↔
      ∃ x xs, o = some x ∧ sequenceOption os = some xs ∧ vs = x :: xs := by
  cases o with
  | none => simp [sequenceOption]
  | some x =>
    cases h : sequenceOption os with
    | none => simp [sequenceOption, h]
    | some xs =>
      simp only [sequenceOption, h, Option.map_some, Option.some.injEq, exists_and_left]
      constructor
      · intro heq; exact ⟨x, rfl, xs, rfl, heq.symm⟩
      · rintro ⟨x', hx, xs', hxs, rfl⟩; subst hx; subst hxs; rfl

theorem sequenceOption_nil_eq_some {α : Type*} {vs : List α} :
    sequenceOption ([] : List (Option α)) = some vs ↔ vs = [] := by
  simp [sequenceOption, eq_comm]

/-- Decode a ground first-order term via a flat non-recursive constructor evaluator `evalCon`. -/
def evalTerm {L Val : Type} (evalCon : String → List Val → Option Val) : FTerm L → Option Val
  | .app (.con (h, _)) ts =>
      match sequenceOption (List.ofFn fun i => evalTerm evalCon (ts i)) with
      | some vs => evalCon h vs
      | none => none
  | _ => none

@[simp] theorem evalTerm_mkApp {L Val : Type} (evalCon : String → List Val → Option Val)
    (h : String) (args : List (FTerm L)) :
    evalTerm evalCon (mkApp h args) =
      match sequenceOption (args.map (evalTerm evalCon)) with
      | some vs => evalCon h vs
      | none => none := by
  unfold mkApp evalTerm
  have hfn : (List.ofFn fun i : Fin (readingSignature foSignature L |>.functionArity (.con (h, args.length))) =>
      evalTerm evalCon (args.get i)) = args.map (evalTerm evalCon) := by
    apply List.ext_get (by simp [Head.arity])
    intro n h1 h2
    simp [List.get_eq_getElem]; rfl
  change (match sequenceOption (List.ofFn fun i : Fin (readingSignature foSignature L |>.functionArity (.con (h, args.length))) =>
      evalTerm evalCon (args.get i)) with | some vs => evalCon h vs | none => none) = _
  rw [hfn]

theorem evalTerm_mkApp_eq_some {L Val : Type} (evalCon : String → List Val → Option Val)
    {h : String} {args : List (FTerm L)} {v : Val} :
    evalTerm evalCon (mkApp h args) = some v ↔
      ∃ vs, sequenceOption (args.map (evalTerm evalCon)) = some vs ∧ evalCon h vs = some v := by
  rw [evalTerm_mkApp]
  cases hseq : sequenceOption (args.map (evalTerm evalCon)) with
  | none => simp
  | some vs => simp

/-- Soundness of a single call derivation `C ~> w` relative to constructor evaluator `evalCon`
and head-indexed specification `HeadSound : String → List Val → Option Val → Prop`. -/
def CallSound {L Val : Type}
    (evalCon : String → List Val → Option Val)
    (HeadSound : String → List Val → Option Val → Prop)
    (C w : FTerm L) : Prop :=
  match unApp C with
  | some (h, args) =>
      ∀ vs, sequenceOption (args.map (evalTerm evalCon)) = some vs →
        HeadSound h vs (evalTerm evalCon w)
  | none => True

theorem callSound_mkApp_iff {L Val : Type}
    (evalCon : String → List Val → Option Val)
    (HeadSound : String → List Val → Option Val → Prop)
    (h : String) (args : List (FTerm L)) (w : FTerm L) :
    CallSound evalCon HeadSound (mkApp h args) w ↔
      ∀ vs, sequenceOption (args.map (evalTerm evalCon)) = some vs →
        HeadSound h vs (evalTerm evalCon w) := by
  simp [CallSound]

/-- Local preservation obligation for a single module rule `r`. -/
def RowSound {L Val : Type}
    (evalCon : String → List Val → Option Val)
    (HeadSound : String → List Val → Option Val → Prop)
    (Rel : Set (FAtom L))
    (r : FModuleRule L) : Prop :=
  ∀ (θ : FSubst L),
    (∀ src tgt, ModuleReading.Premise.call src tgt ∈ r.premises →
      CallSound evalCon HeadSound (θ.applyTerm src) (θ.applyTerm tgt)) →
    (∀ atom, ModuleReading.Premise.query atom ∈ r.premises →
      θ.applyAtom atom ∈ Rel) →
    CallSound evalCon HeadSound (θ.applyTerm r.lhs) (θ.applyTerm r.rhs)

private theorem termHead?_applyTerm_of_some {L : Type} {θ : FSubst L} {t : FTerm L} {h : String}
    (ht : termHead? t = some h) : termHead? (θ.applyTerm t) = some h := by
  cases t with
  | var _ => simp [termHead?] at ht
  | const c => exact nomatch c
  | app f ts =>
    cases f with
    | con p =>
      rcases p with ⟨h', k⟩
      simp only [termHead?, Option.some.injEq] at ht
      subst ht
      simp [Mettapedia.Logic.LP.Subst.applyTerm_app, termHead?]
    | _ => simp [termHead?] at ht

private theorem termHead?_eq_of_applyTerm_eq_some {L : Type} {θ : FSubst L} {t : FTerm L} {h : String}
    (ht : termHead? t ≠ none) (happly : termHead? (θ.applyTerm t) = some h) :
    termHead? t = some h := by
  cases h0 : termHead? t with
  | none => exact absurd h0 ht
  | some h' =>
    have h1 := termHead?_applyTerm_of_some (θ := θ) h0
    rw [h1] at happly
    exact congrArg some (Option.some.inj happly)

/-- **Closed-Submodule Soundness (`derives_sound_of_closed_rows`)**:
If `S` is a call-closed set of judgment heads in `M` (where every rule has an application LHS)
and every rule whose LHS head is in `S` satisfies `RowSound`, then EVERY derivation
`Derives M Rel C w` for any call `C` whose head is in `S` satisfies `CallSound`. -/
theorem derives_sound_of_closed_rows {L Val : Type}
    {M : L → FModuleRule L} {Rel : Set (FAtom L)}
    {evalCon : String → List Val → Option Val}
    {HeadSound : String → List Val → Option Val → Prop}
    {S : String → Prop}
    (hAppLhs : ∀ l, termHead? (M l).lhs ≠ none)
    (hClosed : CallClosed M S)
    (hRows : ∀ l h, termHead? (M l).lhs = some h → S h → RowSound evalCon HeadSound Rel (M l))
    {C w : FTerm L} {hC : String}
    (hHead : termHead? C = some hC) (hS : S hC)
    (hDer : Derives M Rel C w) :
    CallSound evalCon HeadSound C w := by
  induction hDer generalizing hC with
  | rule l θ calls queries ih =>
    have hLhs : termHead? (M l).lhs = some hC :=
      termHead?_eq_of_applyTerm_eq_some (hAppLhs l) hHead
    apply hRows l hC hLhs hS θ _ queries
    intro src tgt hmem
    obtain ⟨ch, hch, hSch⟩ := hClosed l hC hLhs hS src tgt hmem
    exact ih src tgt hmem (termHead?_applyTerm_of_some hch) hSch

/-- **Full-Module Soundness (`derives_sound_of_rows`)**:
Special case `S := fun _ => True`: if every rule of `M` satisfies `RowSound`, then every
`Derives M Rel C w` satisfies `CallSound`. -/
theorem derives_sound_of_rows {L Val : Type}
    {M : L → FModuleRule L} {Rel : Set (FAtom L)}
    {evalCon : String → List Val → Option Val}
    {HeadSound : String → List Val → Option Val → Prop}
    (hRows : ∀ l, RowSound evalCon HeadSound Rel (M l))
    {C w : FTerm L} (hDer : Derives M Rel C w) :
    CallSound evalCon HeadSound C w := by
  induction hDer with
  | rule l θ calls queries ih =>
    exact hRows l θ ih queries

/-- **T1 Closure Soundness (`closure_sound_of_closed_rows`)**:
Lifts `derives_sound_of_closed_rows` directly through `ModuleReading` T1
(`valueRow_mem_closure_iff`) to the set-store closure of the real `.module` reading. -/
theorem closure_sound_of_closed_rows {L Val : Type} [DecidableEq L]
    {M : L → FModuleRule L} {Rel : Finset (FAtom L)}
    {evalCon : String → List Val → Option Val}
    {HeadSound : String → List Val → Option Val → Prop}
    {S : String → Prop}
    (rr : ∀ l, RangeRestricted (M l))
    (hAppLhs : ∀ l, termHead? (M l).lhs ≠ none)
    (hClosed : CallClosed M S)
    (hRows : ∀ l h, termHead? (M l).lhs = some h → S h → RowSound evalCon HeadSound ↑Rel (M l))
    {C₀ C w : FTerm L} (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {hC : String} (hHead : termHead? C = some hC) (hS : S hC)
    (hIn : valueRow C w ∈ SetStoreClosure.closure (consequence (P := reading M)) (seed C₀ Rel)) :
    CallSound evalCon HeadSound C w := by
  have hDer := ((valueRow_mem_closure_iff rr ground relGround C w).mp hIn).2
  exact derives_sound_of_closed_rows hAppLhs hClosed hRows hHead hS hDer

/-- **T1 Disciplined-Run Soundness (`terminal_run_sound_of_closed_rows`)**:
Lifts `derives_sound_of_closed_rows` directly through `ModuleReading.Runs.terminal_run_rows`
to every disciplined terminal execution of the real `.module` reading. -/
theorem terminal_run_sound_of_closed_rows {L Val : Type} [DecidableEq L] [Fintype L]
    {M : L → FModuleRule L} {Rel : Finset (FAtom L)}
    {evalCon : String → List Val → Option Val}
    {HeadSound : String → List Val → Option Val → Prop}
    {S : String → Prop}
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (rr : ∀ l, RangeRestricted (M l))
    (hAppLhs : ∀ l, termHead? (M l).lhs ≠ none)
    (hClosed : CallClosed M S)
    (hRows : ∀ l h, termHead? (M l).lhs = some h → S h → RowSound evalCon HeadSound ↑Rel (M l))
    {C₀ C w : FTerm L} (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset (FTerm L)}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading M)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading M) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading M) after)
    {hC : String} (hHead : termHead? C = some hC) (hS : S hC)
    (hIn : valueRow C w ∈ after) :
    CallSound evalCon HeadSound C w := by
  have hrows := terminal_run_rows (Equiv.refl ℕ) discipline timing rr ground relGround run terminal uniquePolicy
  have hDer := ((hrows.2 C w).mp hIn).2
  exact derives_sound_of_closed_rows hAppLhs hClosed hRows hHead hS hDer

/-- Certify `∀ i : Fin rows.length, termHead? (rowRule rows i).lhs ≠ none` in O(N) via `decide +kernel`. -/
def allAppLhsBool (rows : List RewriteRule) : Bool :=
  rows.all fun r =>
    (termHead? ((rewriteRuleToModuleRule? (L := Fin rows.length) r).getD fallbackRule).lhs).isSome

theorem allAppLhs_of_bool {rows : List RewriteRule}
    (h : allAppLhsBool rows = true) :
    ∀ i : Fin rows.length, termHead? (rowRule rows i).lhs ≠ none := by
  intro i
  have hi := List.all_eq_true.mp h (rows.get i) (List.get_mem rows i)
  exact Option.isSome_iff_ne_none.mp hi

/-- Helper for discharging `∀ i : Fin rows.length, ...` from a list of verified slice proofs. -/
theorem forall_in_indices_of_cover {n : ℕ} {P : Fin n → Prop} {S : Fin n → Prop}
    {idxs : List (Fin n)}
    (hcover : ∀ i, S i → i ∈ idxs)
    (hlist : ∀ i ∈ idxs, P i) :
    ∀ i, S i → P i :=
  fun i hS => hlist i (hcover i hS)

def coversHeadsAux (n : ℕ) (heads : List String) (idxVals : List ℕ) :
    ℕ → List RewriteRule → Bool
  | _, [] => true
  | k, r :: rs =>
      let ok :=
        match termHead? ((rewriteRuleToModuleRule? (L := Fin n) r).getD fallbackRule).lhs with
        | some h => if heads.contains h then idxVals.contains k else true
        | none => true
      ok && coversHeadsAux n heads idxVals (k + 1) rs

private theorem coversHeadsAux_sound {n : ℕ} {heads : List String} {idxVals : List ℕ} :
    ∀ {k : ℕ} {rs : List RewriteRule},
      coversHeadsAux n heads idxVals k rs = true →
      ∀ (j : Fin rs.length) (h' : String),
        termHead? ((rewriteRuleToModuleRule? (L := Fin n) (rs.get j)).getD fallbackRule).lhs = some h' →
        h' ∈ heads →
        k + j.val ∈ idxVals
  | _, [], _, j, _, _, _ => Fin.elim0 j
  | k, r :: rs, hok, j, h', hlhs, hmem => by
    simp only [coversHeadsAux, Bool.and_eq_true] at hok
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at hlhs ⊢
      have h1 := hok.1
      simp only [hlhs, List.contains_iff_mem.mpr hmem, ↓reduceIte, List.contains_iff_mem] at h1
      exact h1
    | succ j' =>
      have ih := coversHeadsAux_sound hok.2 j' h' hlhs hmem
      have hval : (j'.succ : Fin (rs.length + 1)).val = j'.val + 1 := rfl
      rw [hval]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Certify in O(N) that `idxs` covers every rule in `rows` whose LHS head is in `heads`. -/
def coversHeadsBool (rows : List RewriteRule) (heads : List String)
    (idxs : List (Fin rows.length)) : Bool :=
  coversHeadsAux rows.length heads (idxs.map Fin.val) 0 rows

theorem coversHeads_of_bool {rows : List RewriteRule} {heads : List String}
    {idxs : List (Fin rows.length)}
    (h : coversHeadsBool rows heads idxs = true) :
    ∀ i h', termHead? (rowRule rows i).lhs = some h' → h' ∈ heads → i ∈ idxs := by
  intro i h' hlhs hmem
  have hval : i.val ∈ idxs.map Fin.val := by
    simpa [Nat.zero_add] using coversHeadsAux_sound h i h' hlhs hmem
  rcases List.mem_map.mp hval with ⟨j, hj, hji⟩
  have heq : j = i := Fin.ext hji
  exact heq ▸ hj

/-- Single-pass O(N) fused structural check certifying that every row in `rows`:
1. translates losslessly via `rewriteRuleToModuleRule?`,
2. has an application LHS (`termHead? r.lhs ≠ none`),
3. is `RangeRestricted`, and
4. is `QueriesBound`. -/
def allModuleWellFormedBool (rows : List RewriteRule) : Bool :=
  rows.all fun rw =>
    match rewriteRuleToModuleRule? (L := Fin rows.length) rw with
    | some r => (termHead? r.lhs).isSome && rangeRestrictedBool r && queriesBoundBool r
    | none => false

theorem allModuleWellFormed_of_bool {rows : List RewriteRule}
    (h : allModuleWellFormedBool rows = true) :
    (∀ i : Fin rows.length, (rewriteRuleToModuleRule? (L := Fin rows.length) (rows.get i)).isSome = true) ∧
    (∀ i : Fin rows.length, termHead? (rowRule rows i).lhs ≠ none) ∧
    (∀ i : Fin rows.length, RangeRestricted (rowRule rows i)) ∧
    (∀ i : Fin rows.length, QueriesBound (rowRule rows i)) := by
  have hrow : ∀ i : Fin rows.length,
      ∃ r, rewriteRuleToModuleRule? (L := Fin rows.length) (rows.get i) = some r ∧
        (termHead? r.lhs).isSome = true ∧ rangeRestrictedBool r = true ∧ queriesBoundBool r = true := by
    intro i
    have hi := List.all_eq_true.mp h (rows.get i) (List.get_mem rows i)
    cases hr : rewriteRuleToModuleRule? (L := Fin rows.length) (rows.get i) with
    | none =>
      rw [hr] at hi
      cases hi
    | some r =>
      rw [hr] at hi
      simp only [Bool.and_eq_true] at hi
      exact ⟨r, rfl, hi.1.1, hi.1.2, hi.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rcases hrow i with ⟨r, hr, _⟩; rw [hr]; rfl
  · intro i; rcases hrow i with ⟨r, hr, happ, _, _⟩
    unfold rowRule; rw [hr]; exact Option.isSome_iff_ne_none.mp happ
  · intro i; rcases hrow i with ⟨r, hr, _, hrr, _⟩
    unfold rowRule; rw [hr]; exact rangeRestricted_of_bool hrr
  · intro i; rcases hrow i with ⟨r, hr, _, _, hqb⟩
    unfold rowRule; rw [hr]; exact queriesBound_of_bool hqb

/-- **Full-Module T1 Closure Soundness (`closure_sound_of_rows`)**:
If every rule of `M` satisfies `RowSound`, then every `valueRow C w` in the `ModuleReading` T1
set-store closure satisfies `CallSound`. -/
theorem closure_sound_of_rows {L Val : Type} [DecidableEq L]
    {M : L → FModuleRule L} {Rel : Finset (FAtom L)}
    {evalCon : String → List Val → Option Val}
    {HeadSound : String → List Val → Option Val → Prop}
    (rr : ∀ l, RangeRestricted (M l))
    (hRows : ∀ l, RowSound evalCon HeadSound ↑Rel (M l))
    {C₀ C w : FTerm L} (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    (hIn : valueRow C w ∈ SetStoreClosure.closure (consequence (P := reading M)) (seed C₀ Rel)) :
    CallSound evalCon HeadSound C w := by
  have hDer := ((valueRow_mem_closure_iff rr ground relGround C w).mp hIn).2
  exact derives_sound_of_rows hRows hDer

/-- **Full-Module T1 Disciplined-Run Soundness (`terminal_run_sound_of_rows`)**:
If every rule of `M` satisfies `RowSound`, then every `valueRow C w` produced by any disciplined
terminal execution of `reading M` satisfies `CallSound`. -/
theorem terminal_run_sound_of_rows {L Val : Type} [DecidableEq L] [Fintype L]
    {M : L → FModuleRule L} {Rel : Finset (FAtom L)}
    {evalCon : String → List Val → Option Val}
    {HeadSound : String → List Val → Option Val → Prop}
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (rr : ∀ l, RangeRestricted (M l))
    (hRows : ∀ l, RowSound evalCon HeadSound ↑Rel (M l))
    {C₀ C w : FTerm L} (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset (FTerm L)}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading M)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading M) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading M) after)
    (hIn : valueRow C w ∈ after) :
    CallSound evalCon HeadSound C w := by
  have hrows := terminal_run_rows (Equiv.refl ℕ) discipline timing rr ground relGround run terminal uniquePolicy
  have hDer := ((hrows.2 C w).mp hIn).2
  exact derives_sound_of_rows hRows hDer

/-- Fast pure-`Nat` certificate that a list `idxs : List (Fin n)` covers every `i : Fin n`. -/
def coversAllFinBool {n : ℕ} (idxs : List (Fin n)) : Bool :=
  let vals := idxs.map Fin.val
  (List.range n).all fun k => vals.contains k

theorem coversAllFin_of_bool {n : ℕ} {idxs : List (Fin n)}
    (h : coversAllFinBool idxs = true) :
    ∀ i : Fin n, i ∈ idxs := by
  intro i
  have hi : (idxs.map Fin.val).contains i.val = true :=
    List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  rcases List.mem_map.mp (List.contains_iff_mem.mp hi) with ⟨j, hj, hji⟩
  exact (Fin.ext hji) ▸ hj

#print axioms derives_sound_of_closed_rows
#print axioms derives_sound_of_rows
#print axioms closure_sound_of_closed_rows
#print axioms closure_sound_of_rows
#print axioms terminal_run_sound_of_closed_rows
#print axioms terminal_run_sound_of_rows
#print axioms allRangeRestricted_of_bool
#print axioms allQueriesBound_of_bool
#print axioms callClosed_of_bool
#print axioms allAppLhs_of_bool
#print axioms coversHeads_of_bool
#print axioms allModuleWellFormed_of_bool
#print axioms coversAllFin_of_bool

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
