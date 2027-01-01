module

public import Mettapedia.GSLT.Compilation.Correctness.TypedSourceContexts
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

/-!
# Collection constructors at their represented occurrences

A bare collection can be the value of a declared constructor. The same
kind can have several such constructors. Each occurrence independently
chooses a declaration position or the collection sort itself. The choice
adds the constructor only to the term formation. Its concrete syntax,
runtime address and collection laws remain those of the source.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionViews

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Parametric (Constructor Scheme Sorts)
open LbnfDecode (Decode)
open ParametricDecode (Family heads)
open ScopedEquationExecution (Orientation orientedRule)

variable {l : LanguageDef.Source}

/-- A single binder has a fixed one-entry telescope. A multiple
abstraction's own node supplies the number of binders at the occurrence.
Its generic sort does not encode a bound on that number. -/
def field (H : Sorts) (p : TermParam) : Decode (Parametric.Field
    (Parametric.Ty H (Parametric.Parameter []))) := do
  match p with
  | .multiAbstractionNamed _ x _ =>
    let some t := WellSorted.parameterType? p | throw s!"invalid multiple binding sort at {x}"
    return ⟨x,[],← ParametricImports.ordinarySort H t⟩
  | _ => ParametricImports.ordinaryField H p

def shape : TermParam → Pattern → Bool
  | .simple ..,_ => true
  | .abstractionNamed ..,.lambda .. => true
  | .multiAbstractionNamed ..,.multiLambda .. => true
  | _,_ => false

theorem shape_iff (p : TermParam) (arg : Pattern) :
    shape p arg ↔ WellSorted.MatchesParameterRepresentation p arg := by
  cases p <;> cases arg <;> simp [shape,WellSorted.MatchesParameterRepresentation]

def shapes : List TermParam → List Pattern → Bool
  | [],[] => true
  | p :: ps, t :: ts => shape p t && shapes ps ts
  | _,_ => false

theorem shapes_iff (ps : List TermParam) (ts : List Pattern) :
    shapes ps ts ↔ List.Forall₂ WellSorted.MatchesParameterRepresentation ps ts := by
  induction ps generalizing ts with
  | nil => cases ts <;> simp [shapes]
  | cons p ps ih => cases ts <;> simp [shapes,shape_iff,ih]

/-- The arity used for sorting. Attached evaluation policies and
collection laws stay on the original constructor in the language. -/
def signatureOf (H : Sorts) (r : GrammarRule) : Decode (Scheme H Constructor) := do
  return ⟨[],.nil,⟨r.label,← r.params.mapM (field H),
    ← ParametricImports.ordinarySort H (.base r.category),r.syntaxPattern⟩⟩

/-- Prefer written order for sorting. A contextual application can
read an operand supplied only by the other endpoint. In that case the
same declaration is checked from that endpoint. This decision is made
on the source, before any choice of collection constructors. -/
def sortSide (q : Equation) : Orientation :=
  if (DeclaredApplications.prepare (orientedRule q .forward)).isOk then .forward else .reverse

theorem sortSide_iff (q : Equation) :
    (DeclaredApplications.prepare (orientedRule q (sortSide q))).isOk ↔
      ∃ side, (DeclaredApplications.prepare (orientedRule q side)).isOk := by
  constructor
  · exact fun ok => ⟨_,ok⟩
  · rintro ⟨side,ok⟩
    unfold sortSide
    split
    · assumption
    · cases side <;> first | contradiction | exact ok

def equationScheme (H : Sorts) (q : Equation) :=
  ParametricImports.ordinaryRule H (orientedRule q (sortSide q)) true

def vocabulary (l : LanguageDef.Source) : Decode ParametricDecode.Context := do
  let fs := l.types.map (fun d => Family.mk d [])
  unless (ParametricImports.labels fs).Nodup do throw "duplicate sort in the supplying language"
  let H := heads fs
  let cs ← l.terms.mapM (signatureOf H)
  let es ← l.equations.mapM (equationScheme H)
  let rs ← l.rewrites.mapM (fun r => ParametricImports.ordinaryRule H r)
  ParametricImports.checkNames ⟨fs,⟨cs,[],es ++ rs⟩⟩

abbrev Choice (l : LanguageDef.Source) := Option (Fin l.terms.length)

def kind (r : GrammarRule) : Option CollType :=
  match r.bareParams with
  | [.simple _ (.collection k _)] => some k
  | _ => none

def candidates (l : LanguageDef.Source) (k : CollType) : List (Choice l) :=
  none :: ((List.finRange l.terms.length).filter
    (fun i => kind (l.terms.get i) == some k)).map some

theorem candidates_iff (k : CollType) (i : Fin l.terms.length) :
    some i ∈ candidates l k ↔ kind (l.terms.get i) = some k := by
  simp [candidates]

def select (k : CollType) : Choice l → Decode (Option String)
  | none => return none
  | some i =>
    let r := l.terms.get i
    if kind r = some k then .ok (some r.label)
    else .error s!"{r.label} is not a bare constructor of this collection kind"

theorem select_iff {k : CollType} {i : Fin l.terms.length} {label} :
    select (l := l) k (some i) = .ok (some label) ↔
      some i ∈ candidates l k ∧ (l.terms.get i).label = label := by
  rw [candidates_iff,select]
  split <;> simp_all

/-- Constructor choices are read before their contents. An explicit
substitution visits the body first and the replacement second. -/
structure Walk (M : Type → Type) where
  operation : String → List Pattern → M Unit
  choose : CollType → M (Option String)

variable {M : Type → Type} [Monad M] (w : Walk M)

mutual
def term : Pattern → M Pattern
  | .bvar i => return .bvar i
  | .fvar x => return .fvar x
  | .apply f xs => do
    w.operation f xs
    return .apply f (← terms xs)
  | .lambda name b => return .lambda name (← term b)
  | .multiLambda n names b => return .multiLambda n names (← term b)
  | .subst b x => return .subst (← term b) (← term x)
  | .collection k xs rest => do
    let c ← w.choose k
    let p := Pattern.collection k (← terms xs) rest
    return c.elim p (fun label => .apply label [p])

termination_by structural p => p

def terms : List Pattern → M (List Pattern)
  | [] => return []
  | x :: xs => return (← term x) :: (← terms xs)
termination_by structural xs => xs
end

def premise : Premise → M Premise
  | .freshness c => return .freshness ⟨c.varName,← term w c.term⟩
  | .congruence s t => return .congruence (← term w s) (← term w t)
  | .scopedStep p => do
    let s ← term w p.source
    let t ← term w p.target
    return .scopedStep {p with source := s, target := t}
  | .relationQuery j args => return .relationQuery j (← args.mapM (term w))
  | .forAll c x p => return .forAll c x (← premise p)

/-- A rule and the argument lists kept separately from its patterns.
Before typing these are its declared occurrences. After argument
insertion only the collection remainders need a separate list. -/
abbrev Body := RewriteRule × List MetavariableOccurrence

/-- The traversal starts at the premises and continues through the two
endpoints, in the same order as the sort equations. -/
def rule (p : Body) : M Body := do
  let r := p.1
  let ps ← r.premises.mapM (premise w)
  let a ← term w r.left
  let b ← term w r.right
  let rest ← p.2.mapM fun site => do
    return {site with arguments := ← site.arguments.mapM (term w)}
  return ({r with premises := ps, left := a, right := b},rest)

abbrev Read (l : LanguageDef.Source) := StateT (List (Choice l)) (Except String)

/-- The notation supplies the eligible constructors for a literal. The
execution signature checks already applied heads. When both coincide,
a bare constructor must already be represented by its collection. -/
def read (l : LanguageDef.Source) (operations : List GrammarRule) : Walk (Read l) where
  operation label args := do
    if let some r := operations.find? (·.label == label) then
      if (kind r).isSome then
        throw s!"the application of {label} should be represented by its collection"
      unless shapes r.params args do
        throw s!"the occurrence of {label} disagrees with its argument or binder forms"
  choose k := do
    let c :: rest ← get | throw "missing collection choice"
    set rest
    select (l := l) k c

def resolve (operations : List GrammarRule) (p : Body) (choices : List (Choice l)) : Decode Body := do
  let (result,more) ← (rule (read l operations) p).run choices
  unless more.isEmpty do throw "unused collection choices"
  return result

abbrev prepared (p : DeclaredApplications.Prepared) : Body := (p.rule,p.remainders)

def apply (p : DeclaredApplications.Prepared) (choices : List (Choice l)) : Decode DeclaredApplications.Prepared :=
  (resolve (l := l) l.terms (prepared p) choices).map fun (r,rest) =>
    {p with rule := r, remainders := rest}

/-- An empty collection still has a kind and a position. -/
def kinds (p : Body) : List CollType :=
  let w : Walk (StateM (List CollType)) :=
    ⟨fun _ _ => pure (),fun k => do modify (k :: ·); return none⟩
  ((rule w p).run []).2.reverse

def fields (p : DeclaredApplications.Prepared) := kinds (prepared p)

/-- Explore choices one position at a time. Later combinations are
constructed only when every earlier combination failed. -/
def first {A : Type} : List (List (Choice l)) →
    (List (Choice l) → Option A) → Option A
  | [], finish => finish []
  | cs :: rest, finish => cs.findSome? (fun c => first rest (fun xs => finish (c :: xs)))

/-- Searching with early return succeeds exactly when some complete
assignment of collection views passes the supplied test. -/
theorem first_iff {A : Type} (menus : List (List (Choice l)))
    (test : List (Choice l) → Option A) :
    (first (l := l) menus test).isSome ↔
      ∃ xs, List.Forall₂ (fun x cs => x ∈ cs) xs menus ∧ (test xs).isSome := by
  induction menus generalizing test with
  | nil =>
    rw [first]
    constructor
    · exact fun h => ⟨[],.nil,h⟩
    · rintro ⟨xs,ps,found⟩
      cases ps
      exact found
  | cons cs menus ih =>
    rw [first,List.findSome?_isSome_iff]
    constructor
    · rintro ⟨x,one,h⟩
      obtain ⟨xs,rest,found⟩ := (ih _).mp h
      exact ⟨x :: xs,.cons one rest,found⟩
    · rintro ⟨xs,ps,found⟩
      cases ps with
      | cons one rest => exact ⟨_,one,(ih _).mpr ⟨_,rest,found⟩⟩

end Mettapedia.GSLT.Compilation.Correctness.CollectionViews
