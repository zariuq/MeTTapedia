module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LocatedStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RegularParts

/-! # One addressed Transform firing

The state is a frame, its equation knowledge, and live atom occurrences.
An address consists of an occurrence and a path to one of its parts.
`Source.roots` keeps the original term carrier and whole-occurrence step.
For `Source.parts`, `Fires` says:

1. In the entry state select a rule, an opening, and eligible addresses for
   its takes and reads. Eligibility permits descent; it does not by itself
   make the selected value a redex. Match route and capture conditions there.
2. Add the selected pattern equations and the rule's tells to its knowledge.
   There must be a solution, and the checks and claimed collections must
   hold at every solution. Equal values at different ports remain distinct
   selections. Inspecting a part does not insert it into the space.
3. Use the declared output placements. Stage all authorized writes or publish
   none. An `atTake` output replaces that particular selected part; a
   `fresh` output adds a root. Only the completed state is a public successor.

This is a relation on firings, not a prescribed search engine or evaluation
order. A language or optimized region may further restrict redex readiness,
scope or observation. The executable scoped matcher and the labelled
interchange licence are consumers of this relation. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
namespace RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions Publication
open Interface (Frames)

inductive Slot (O : Type) where
  | site (a : Address O)
  | output (a : Address O)
  deriving DecidableEq

variable {Obj : Type} {Hom : Obj → Obj → Type} {O : Type} [DecidableEq O]
abbrev Values (_ : Obj) := Mettapedia.Algorithms.Compression.FramedTree.Tree

def visible (m : Policy) (s : State (@Values Obj) O) : Finset (Slot O) :=
  s.present.biUnion fun o => (addresses m (s.label o)).image (fun p => .site (o,p))

def expose (m : Policy) (s : State (@Values Obj) O) : State (@Values Obj) (Slot O) where
  frame := s.frame
  knowledge := s.knowledge
  present := visible m s
  label := fun
    | .site (o,p) => (probe m (s.label o) p).getD (.leaf [])
    | .output _ => .leaf []

theorem site_iff (m : Policy) (s : State (@Values Obj) O) (o : O) (p : Path) :
    Slot.site (o,p) ∈ (expose m s).present ↔ o ∈ s.present ∧ (probe m (s.label o) p).isSome := by
  simp [expose,visible,address_exact]

theorem output_not_present (m : Policy) (s : State (@Values Obj) O) (a : Address O) :
    Slot.output a ∉ (expose m s).present := by simp [expose,visible]

/-- Queries compare the selected *part* under the solution with the pattern,
even when two paths lead to one shared node. A missing address cannot acquire
an answer from the arbitrary unused-label default. -/
theorem match_iff (X : Frames (@Values Obj) Hom) (m : Policy) (s : State (@Values Obj) O)
    {b : Obj} (σ : Hom s.frame b) (pat : Tree) (o : O) (p : Path) :
    Slot.site (o,p) ∈ matchesAt X σ (expose m s).label (visible m s) pat ↔
      o ∈ s.present ∧ ∃ t, probe m (s.label o) p = some t ∧ X.E (X.act σ pat) (X.act σ t) := by
  rw [mem_matchesAt]
  change (_ ∈ (expose m s).present ∧ _) ↔ _
  rw [site_iff]
  cases result : probe m (s.label o) p <;> simp [expose,result]

/-- Top exposure agrees with root matching for arbitrary equations, solutions
and duplicate-valued occurrences. It doesn't just compare two cardinalities. -/
theorem top_matches (X : Frames (@Values Obj) Hom) (s : State (@Values Obj) O)
    {b : Obj} (σ : Hom s.frame b) (pat : Tree) :
    matchesAt X σ (expose top s).label (visible top s) pat =
      (matchesAt X σ s.label s.present pat).image (fun o => Slot.site (o,[])) := by
  ext slot
  cases slot with
  | output a => simp [mem_matchesAt,visible]
  | site a =>
    rcases a with ⟨o,p⟩
    rw [match_iff]
    cases p with
    | nil => simp [probe,mem_matchesAt]
    | cons i p => cases h : s.label o <;> simp [probe,top]

/-- Physical effects for a selection. Paired take/make performs replacement.
An unpaired proper take has no meaning in a fixed-arity constructor. -/
def takeWrite (made : List (Slot O)) : Slot O → Option (List (Write O))
  | .site (o,p) => if .output (o,p) ∈ made then some [] else
      if p.isEmpty then some [.erase o] else none
  | .output _ => none

def makeWrite (taken : List (Slot O)) : Slot O × Tree → Option (Write O)
  | (.output a,v) => if .site a ∈ taken then some (.put a v) else none
  | (.site (o,[]),v) => some (.insert o v)
  | (.site (_,_::_),_) => none

/-- No ancestor/descendant overwrites, even if a particular ordering happens
to produce an answer. Reads are taken on entry, before every write. -/
def writes? (sel : Selection (Slot O)) (vs : List Tree) : Option (List (Write O)) := do
  if sel.made.length != vs.length then none else
    let removed ← sel.taken.mapM (takeWrite sel.made)
    let added ← (sel.made.zip vs).mapM (makeWrite sel.taken)
    let edits := removed.flatten ++ added
    if edits.Pairwise (fun a b => separated a.address b.address = true) then some edits else none

/-- Placement is rule data: the matcher may choose the first take, but
cannot then decide to publish its replacement somewhere else. -/
inductive Placement where
  | fresh
  | atTake (index : Nat)
  deriving DecidableEq

def placed (takes : List (Slot O)) : List Placement → List (Slot O) → Bool
  | [],[] => true
  | .fresh :: ps,.site (_,[]) :: outs => placed takes ps outs
  | .atTake i :: ps,.output a :: outs => takes[i]? == some (.site a) && placed takes ps outs
  | _,_ => false

inductive Input where
  | taken (index : Nat)
  | read (index : Nat)

def Input.slot (sel : Selection (Slot O)) : Input → Option (Slot O)
  | .taken i => sel.taken[i]?
  | .read i => sel.read[i]?

structure SymbolCodec where
  spell : KolmogorovComplexity.BinString → Option (List Char)
  literal : List Char → KolmogorovComplexity.BinString
  roundtrip : ∀ s, spell (literal s) = some s

structure Capture where
  input : Input
  group : RegularParts.Group
  formal : Mettapedia.Algorithms.Compression.FramedTree.Tree

structure Captured where
  start : Nat
  length : Nat
  value : Mettapedia.Algorithms.Compression.FramedTree.Tree

structure Clause (Obj : Type) where
  core : Rule (@Values Obj)
  outputs : List Placement
  routes : List (Input × Mettapedia.Computability.RegularLanguages.Regex RegularParts.Letter) := []
  captures : List Capture := []

structure Rules (Obj : Type) where
  clauses : Set (Clause Obj)
  symbols : Option SymbolCodec := none

/-- Hand a capture to the existing equation solver as a tell, before checks.
Do not treat a fresh formal as if it were already bound when matching text. -/
def Clause.specialize (c : Clause Obj) (cs : List Captured) : Rule (@Values Obj) :=
  let extra := c.captures.zipWith (fun k v => (k.formal,v.value)) cs
  {c.core with body := {c.core.body with tell := c.core.body.tell ++ extra}}

def Clause.Checked (c : Clause Obj) (m : Policy) (symbols : Option SymbolCodec) (s : State (@Values Obj) O)
    (sel : Selection (Slot O)) (cs : List Captured) : Prop :=
  (∀ pr ∈ c.routes, ∃ o p, pr.1.slot sel = some (.site (o,p)) ∧ o ∈ s.present ∧
      p ∈ RegularParts.find m pr.2 (s.label o)) ∧
  List.Forall₂ (fun k v => ∃ codec o p bs word, symbols = some codec ∧
    k.input.slot sel = some (.site (o,p)) ∧ o ∈ s.present ∧
    probe m (s.label o) p = some (.leaf bs) ∧ codec.spell bs = some word ∧
    (v.start,v.length) ∈ k.group.spans word ∧
    v.value = .leaf (codec.literal ((word.drop v.start).take v.length))) c.captures cs

/-- An existing top-only program retains its own term carrier. Only the
positioned instance here asks for finite ordered metagraph values. -/
inductive Source (Obj : Type) : (Obj → Type) → Type 1 where
  | roots {Tm : Obj → Type} (decl : Program Tm) : Source Obj Tm
  | parts (policy : Policy) (decl : Rules Obj) : Source Obj (@Values Obj)

/-- The program of a rule domain: one site per clause of the domain and captures, holding the clause
specialized at the captures. -/
def rulesOf (ds : Rules Obj) : Program (@Values Obj) :=
  ⟨{x : Clause Obj × List Captured // x.1 ∈ ds.clauses}, fun x => x.1.1.specialize x.1.2⟩

/-- The site of a clause of the domain at given captures. -/
abbrev rulesOfOccurrence {ds : Rules Obj} {c : Clause Obj} (member : c ∈ ds.clauses) (cs : List Captured) :
    (rulesOf ds).Occurrences (c.specialize cs) :=
  ⟨⟨(c, cs), member⟩, rfl⟩

abbrev Source.Permissions {Tm : Obj → Type} (src : Source Obj Tm) (O : Type) : Type :=
  match src with
  | @Source.roots _ Tm _ => (O → Bool) × (∀ a, O → Tm a → Bool)
  | .parts _ _ => Write O → Bool

variable (X : Frames (@Values Obj) Hom) {E : Extensions Hom} {P : Program (@Values Obj)}

/-- Admission is evaluated at commit entry. Proper-part selections are made
before weakening; selected part values must still be found at those same
addresses in the weakened host. This blocks an address-changing transport. -/
def stableSelection (s : State (@Values Obj) O) (m : Policy)
    (f : Firing (Slot O) E P s.frame) : Prop :=
  ∀ o p, Slot.site (o,p) ∈ f.selection.taken ++ f.selection.read →
    probe m (X.act (E.weaken f.ext) (s.label o)) p = some (f.row X (expose m s) (.site (o,p)))

def Fires : {Tm : Obj → Type} → (src : Source Obj Tm) → Frames Tm Hom →
    State Tm O → State Tm O → src.Permissions O → Prop
  | _, .roots P, Y, s,t, can =>
    ∃ (f : Firing O E P s.frame) (live : Finset O),
      (∀ pair ∈ f.selection.made.zip (f.opened Y).produce, can.2 (E.target f.ext) pair.1 pair.2 = true) ∧
        RootCommit.batch? s.present f.selection can.1 (fun _ => true) =
        some live ∧ RootCommit.Allowed Y (RootCommit.flat s) f ∧
        RootCommit.project (RootCommit.issue Y (RootCommit.flat s) f (RootCommit.flatOutput Y (RootCommit.flat s) f) live) = t
  | _, .parts m ds, X,s,t,can =>
    ∃ (f : Firing (Slot O) E (rulesOf ds) s.frame) (c : Clause Obj) (cs : List Captured)
        (edits : List (Write O)) (out : Store O),
      c ∈ ds.clauses ∧ f.rule = c.specialize cs ∧ c.Checked m ds.symbols s f.selection cs ∧
      (∀ v ∈ cs, X.act f.opening v.value = v.value ∧ ∀ b (σ : Hom (E.target f.ext) b), X.act σ v.value = v.value) ∧
      placed f.selection.taken c.outputs f.selection.made = true ∧
      f.Admits X (expose m s) ∧ stableSelection X s m f ∧ writes? f.selection (f.opened X).produce = some edits ∧
      stage can ⟨s.present,fun o => X.act (E.weaken f.ext) (s.label o)⟩ edits = some out ∧
      t = ⟨E.target f.ext,f.information X (expose m s),out.live,out.label⟩

theorem roots_exact {Tm : Obj → Type} (Y : Frames Tm Hom) (Q : Program Tm) (s t : State Tm O) :
    Fires (E := E) (.roots Q) Y s t (fun _ => true,fun _ _ _ => true) ↔
      ∃ (f : Firing O E Q s.frame), (step Y O E Q).Admits (s := s) f ∧ f.result Y s = t := by
  unfold Fires
  simp only [implies_true,true_and]
  constructor
  · rintro ⟨f,live,valid,ok,eq⟩
    exact ⟨f,(RootCommit.root_adequacy Y (RootCommit.flat s) f _ t).mp ⟨live,valid,ok,eq⟩⟩
  · rintro ⟨f,ok,eq⟩
    exact ⟨f,(RootCommit.root_adequacy Y (RootCommit.flat s) f _ t).mpr ⟨ok,eq⟩⟩

end RuleDomains
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
