module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementBlocks
public import Mettapedia.GSLT.LanguageDef.ModuleSource.PositionalReplacement

/-!
# Replacing fields by name and by position in one block

An operand has two names. Its introduction identifies the occurrence
for transporting evidence. Its current spelling belongs to the source
language, and can be used in the next replacement.

Resolve each row in the grammar produced by its predecessors. The
ordinary typed operation interpreter can then be used directly, with
no positional cases at the proof or execution layers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (TermLabelsCoherent)
open LanguageDef.ModuleSource.SignatureInterpretation (paramName)
open LanguageDef.ModuleSource.PositionalReplacement (Row resolve display)
open LanguageDef.ModuleSource.LbnfDecode (Decode node list)

inductive Written where
  | named (row : Replacement)
  | positional (row : Row)
  deriving DecidableEq, Repr

def Written.head : Written → String
  | .named r => r.old
  | .positional r => r.old

def Written.target : Written → GrammarRule
  | .named r => r.rule
  | .positional r => r.target

def readRow (a : Atom) : Decode Written := do
  match ← node a with
  | ("RRow",[old,term]) =>
    let (rule,_) ← LbnfDecode.termDeclWithBare term
    return .named ⟨← LbnfDecode.operator old,rule⟩
  | ("RPermute",_) => return .positional (← PositionalReplacement.read a)
  | _ => throw "expected a constructor replacement"

def declarations (a : Atom) : Decode (List Written) := do
  let ("BReplacements",[rows]) ← node a | throw "expected a replacement block"
  (← list rows).mapM readRow

def readBlock (a : Atom) : Decode (List Written) := do
  let [block] ← DefinitionSyntax.block a | throw "a replacement may only change constructors"
  declarations block

/-- Only the constructor's body parameters have field addresses.
Variables bound in an operand remain local to it. -/
def names (rule : GrammarRule) := rule.params.map paramName

def positions (visible requested : List String) : Option (List Nat) :=
  if visible.Nodup ∧ requested.Perm visible then some (requested.map visible.idxOf)
  else none

/-- No spelling used in a row can select a field from a prior
vocabulary just because the spelling happens to be its stable key. -/
theorem positions_at {visible requested : List String} {order : List Nat}
    (resolved : positions visible requested = some order) (j i : Nat) :
    order[j]? = some i ↔ ∃ x, requested[j]? = some x ∧ visible[i]? = some x := by
  unfold positions at resolved
  split at resolved
  · rename_i h
    obtain rfl := Option.some.inj resolved
    rw [List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨x,requestedAt,rfl⟩
      have present := h.2.mem_iff.mp (List.mem_of_getElem? requestedAt)
      exact ⟨x,requestedAt,List.getElem?_idxOf present⟩
    · rintro ⟨x,requestedAt,visibleAt⟩
      obtain ⟨fits,rfl⟩ := List.getElem?_eq_some_iff.mp visibleAt
      exact ⟨_,requestedAt,h.1.idxOf_getElem i fits⟩
  · contradiction

/-- `grammar` uses introduction keys. A separate name vector by origin
recovers the authored syntax, even after a change of constructor label. -/
structure Scope where
  grammar : Value
  spellings : List (Origin × List String) := []

def Scope.visible (s : Scope) (site : Origin) (rule : GrammarRule) :=
  (s.spellings.lookup site).getD (names rule)

def Scope.view (s : Scope) (site : Origin) (rule : GrammarRule) :=
  display (s.visible site rule) rule

def Scope.advance (s : Scope) (site : Origin) (r : Written) (next : Value) : Scope :=
  ⟨next,(site,names r.target) :: s.spellings.filter (fun entry => entry.1 != site)⟩

/-- An arity change is left to the existing collection packing rule.
At equal arity both ways of writing the replacement name occurrences. -/
def align (old : GrammarRule) (visible : List String) : Written → Option GrammarRule
  | .positional row => resolve old row
  | .named r => do
    if old.params.length = r.rule.params.length then
      let order ← positions visible (names r.rule)
      resolve old ⟨r.old,old.category,order,r.rule⟩
    else return r.rule

private theorem self_display (r : GrammarRule) : display (names r) r = r := by
  have self : ∀ ps : List TermParam, List.zipWith PositionalReplacement.nameField
      (ps.map paramName) ps = ps := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,List.zipWith_cons_cons,ih]
      cases p <;> rfl
  simp [display,names,self]

theorem local_spelling {s : Scope} {site : Origin} {old keyed : GrammarRule} {r : Written}
    (ok : align old (s.visible site old) r = some keyed) (next : Value) :
    (s.advance site r next).view site keyed = r.target := by
  simp only [Scope.view,Scope.visible,Scope.advance,List.lookup_cons_self,Option.getD_some]
  cases r with
  | positional r => exact (PositionalReplacement.spelling ok).2
  | named r =>
    rw [align] at ok
    split at ok
    · obtain ⟨_,_,resolved⟩ := Option.bind_eq_some_iff.mp ok
      exact (PositionalReplacement.spelling resolved).2
    · cases ok
      exact self_display _

/-- A proof path passing through a named replacement uses the
*current* spelling. Even if two payloads agree, a stale field name
cannot select a different occurrence. -/
theorem named_address {old keyed : GrammarRule} {visible : List String} {r : Replacement}
    (same : old.params.length = r.rule.params.length)
    (ok : align old visible (.named r) = some keyed)
    (plan : Image old keyed) (i j : Nat) :
    plan.childPath i = some [j] ↔
      ∃ x, (names r.rule)[j]? = some x ∧ visible[i]? = some x := by
  rw [align,ite_eq_left same] at ok
  obtain ⟨_,selected,accepted⟩ := Option.bind_eq_some_iff.mp ok
  exact (PositionalReplacement.child_address accepted plan i j).trans (positions_at selected j i)

def prepare (s : Scope) (r : Written) : Option (Origin × Replacement) := do
  let site ← s.grammar.entries.find? (·.label == (.term,r.head))
  let .term old := site.body | none
  let rule ← align old (s.visible site.origin old) r
  return (site.origin,⟨r.head,rule⟩)

/-- The input rows are read once in order. The output of a step
determines the environment of the next row. -/
def walk {α : Type} (step : Value → Replacement → Option (Value × α))
    (s : Scope) : List Written → Option (Scope × List α)
  | [] => some (s,[])
  | r :: rs => do
    let (site,row) ← prepare s r
    let (next,x) ← step s.grammar row
    let (result,xs) ← walk step (s.advance site r next) rs
    return (result,x :: xs)

def accept (v : Value) (r : Replacement) : Option (Value × Replacement) :=
  (elaborateReplacement v r).toOption.map (·,r)

abbrev lower := walk accept
abbrev emit := walk interpret

variable {s final : Scope} {rs : List Written} {rows : List Replacement} {ops : List Operation}

theorem lowered (ok : lower s rs = some (final,rows)) :
    rows.foldlM elaborateReplacement s.grammar = .ok final.grammar ∧ rows.length = rs.length := by
  induction rs generalizing s rows with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    rw [lower,walk] at ok
    obtain ⟨⟨site,row⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨v,x⟩,first,tail⟩ := Option.bind_eq_some_iff.mp next
    unfold accept at first
    cases entered : elaborateReplacement s.grammar row with
    | error err => rw [entered] at first; contradiction
    | ok issued =>
      rw [entered] at first
      cases first
      obtain ⟨⟨last,xs⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      obtain ⟨issuedRest,length⟩ := ih rest
      rw [List.foldlM_cons,entered]
      exact ⟨issuedRest,congrArg Nat.succ length⟩

/-- Project any successful emission to the ordinary rows and the
same intermediate values. No source validity is necessary in this
direction. -/
theorem emitted (made : emit s rs = some (final,ops)) :
    ∃ rows, lower s rs = some (final,rows) ∧
      block s.grammar rows = some (final.grammar,ops) := by
  induction rs generalizing s ops with
  | nil => cases made; exact ⟨[],rfl,rfl⟩
  | cons r rs ih =>
    rw [emit,walk] at made
    obtain ⟨⟨site,row⟩,found,next⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨⟨v,x⟩,first,tail⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨last,xs⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨rows,checked,seen⟩ := ih rest
    have enter : accept s.grammar row = some (v,row) := by
      rw [accept,elaborate_of_interpret first]
      rfl
    refine ⟨row :: rows,?_,?_⟩
    · unfold lower at *
      simp [walk,found,enter,checked]
    · change block v rows = _ at seen
      simp [block,first,seen]

/-- At each row, elaboration and interpretation have to agree on the
*next* grammar before the following clause can be read. -/
theorem synchronize (checked : lower s rs = some (final,rows))
    (seen : block s.grammar rows = some (final.grammar,ops)) :
    emit s rs = some (final,ops) := by
  induction rs generalizing s rows ops with
  | nil => cases checked; cases seen; rfl
  | cons r rs ih =>
    rw [lower,walk] at checked
    obtain ⟨⟨site,row⟩,found,next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨⟨v,x⟩,first,tail⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨v',reported,pair⟩ := Option.map_eq_some_iff.mp first
    cases pair
    obtain ⟨⟨last,xs⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [block] at seen
    obtain ⟨⟨u,op⟩,entered,more⟩ := Option.bind_eq_some_iff.mp seen
    rw [elaborate_of_interpret entered] at reported
    cases reported
    obtain ⟨⟨last,os⟩,further,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have endOfBlock := ih rest further
    unfold emit at *
    simp [walk,found,entered,endOfBlock]

/-- Exact correspondence for the block, including rejection. The
compiler supplies one typed operation per authored row, preserving
arbitrary open terms in the same bound context. -/
theorem emit_iff (s : Scope) (rs : List Written) (final : Scope)
    (coherent : TermLabelsCoherent s.grammar)
    (valid : LanguageDef.ModuleAlgebra.Valid s.grammar.entries.toFinset)
    (name : String) :
    (∃ rows, lower s rs = some (final,rows)) ↔
      ∃ ops, emit s rs = some (final,ops) ∧ ops.length = rs.length ∧
        ∀ {F Γ x a}, HasType (flattenRaw name s.grammar) F Γ x a →
          HasType (flattenRaw name final.grammar) F Γ (transfer ops x) a := by
  constructor
  · rintro ⟨rows,ok⟩
    obtain ⟨fold,len⟩ := lowered ok
    obtain ⟨ops,seen,typed⟩ := supplied rows coherent valid fold name
    exact ⟨ops,synchronize ok seen,(accepted seen).2.trans len,typed⟩
  · rintro ⟨ops,made,_⟩
    obtain ⟨rows,ok,_⟩ := emitted made
    exact ⟨rows,ok⟩

def compileBlock (s : Scope) (a : Atom) : Option (Scope × List Operation) := do
  emit s (← (readBlock a).toOption)

theorem typed_block {a : Atom} (made : compileBlock s a = some (final,ops))
    (coherent : TermLabelsCoherent s.grammar)
    (valid : LanguageDef.ModuleAlgebra.Valid s.grammar.entries.toFinset)
    (name : String) :
    ∃ rs, readBlock a = .ok rs ∧ ops.length = rs.length ∧
      ∀ {F Γ x T}, HasType (flattenRaw name s.grammar) F Γ x T →
        HasType (flattenRaw name final.grammar) F Γ (transfer ops x) T := by
  obtain ⟨rs,parsed,ok⟩ := Option.bind_eq_some_iff.mp made
  cases h : readBlock a with
  | error bad => rw [h] at parsed; contradiction
  | ok rs' =>
    rw [h] at parsed
    cases parsed
    obtain ⟨rows,lowered,_⟩ := emitted ok
    obtain ⟨images,same,len,transfer⟩ := (emit_iff s rs final coherent valid name).mp ⟨rows,lowered⟩
    have equal : ops = images := (Prod.mk.inj (Option.some.inj (ok.symm.trans same))).2
    subst images
    exact ⟨rs,rfl,len,transfer⟩

#print axioms emit_iff
#print axioms typed_block

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed
