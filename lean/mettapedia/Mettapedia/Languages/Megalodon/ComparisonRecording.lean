module

public import Mettapedia.Languages.Megalodon.ComparisonOutcome
public import Mettapedia.Languages.Megalodon.ComparisonQuestionSeed
public import Mettapedia.GSLT.Compilation.ProgramTextRecording
import all Init.Data.ToString.Basic
import all Init.Data.Repr

@[expose] public section

/-! # The recorded comparison program

Each selected contraction appends its two term endpoints, emitting rule
name and ground read ports. The records use a head which none of the 175
ordinary rules can read. The checked question fixes the full recorded
prefix as well as the original input, budget and two verdict halts.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Recording
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.PortRules (str cells)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.SetExecution (rounds)
open ProgramText (Rule consequence)
open ProgramText.Recording (attach head)

open ConversionEvidence (MegRule)

def tag := "comparison-fire"
def v (n : Nat) := Atom.var ("v" ++ toString n)

/-- The two sides of the primitive equation of a firing. The binder
expansions use the actual scope-library answer in the last read. -/
def endpoints : String → Option (String × Atom × Atom)
  | "Beta" => some ("Beta",app (lam (v 1) (v 2)) (v 3),v 5)
  | "TypeBeta" => some ("TypeBeta",typeApp (typeLam (v 1)) (v 2),v 4)
  | "again/Tm" => some ("unfold",v 2,v 6)
  | "first/Tm/right" => some ("unfold",v 4,v 9)
  | "first/Tm/left" | "same-place/Tm" | "only/Tm/left" => some ("unfold",v 2,v 7)
  | "only/Tm/right" | "unfold/Tm/right" => some ("unfold",v 4,v 7)
  | "unfold/Tm/left" => some ("unfold",v 2,v 7)
  | "Eta/right" => some ("Eta",lam (v 3) (app (v 8) (bv (.symbol "z"))),v 7)
  | "Eta/left" => some ("Eta",lam (v 5) (app (v 8) (bv (.symbol "z"))),v 7)
  | "TypeEta/right" | "TypeEta/left" => some ("TypeEta",typeLam (typeApp (v 7) (bv (.symbol "z"))),v 6)
  | _ => none

def row (kind : String) (left right : Atom) (label : String) (reads : List Atom) :=
  form tag [str kind,left,right,str label,cells reads]

def entry (raw : Atom) : Option (Rule × Atom) := do
  let name ← EvaluationLocalWords.Inventory.ruleName raw
  let (kind,p,q) ← endpoints name
  let .rule r ← ProgramText.item raw | none
  return (r,row kind p q name r.reads)

def observations := comparisonForms.filterMap entry
/-- All two beta, eight unfolding and four eta observations occur. -/
theorem observations_length : observations.length = 14 := by
  decide +kernel

def note (r : Rule) := (observations.find? (fun p => p.1 == r)).map Prod.snd
def rules := text.rules.map (attach note)

def annotated (raw : Atom) : Atom := match raw, entry raw with
  | .expression xs, some (_,h) => .expression (xs ++ [form "make" [h]])
  | _, _ => raw

def prefixRows := comparisonForms.map annotated

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Reading the decorated source preserves every original rule and fact. -/
theorem prefix_rules : ProgramText.program prefixRows = some ⟨rules,text.facts⟩ := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reserved : text.rules.all (ProgramText.Recording.fresh tag) = true := by
  have cmp : comparison.all (ProgramText.Recording.fresh tag) = true := by decide_cbv
  have scope : (ProgramText.Scope.clauses id).all (fun c => c.rules.all (ProgramText.Recording.fresh tag)) = true := by decide_cbv
  apply List.all_eq_true.mpr
  intro r h
  rcases (text_rules r).mp h with old | ⟨c,mem,rule⟩
  · exact List.all_eq_true.mp cmp r old
  · exact List.all_eq_true.mp (List.all_eq_true.mp scope _ mem) _ rule

theorem note_registered {r q} (selected : note r = some q) : (r,q) ∈ observations := by
  obtain ⟨⟨d,x⟩,found,eq⟩ := Option.map_eq_some_iff.mp selected
  have same := List.find?_some found
  change (d == r) = true at same
  obtain rfl : d = r := beq_iff_eq.mp same
  change x = q at eq; subst x
  exact List.mem_of_find?_eq_some found

theorem marked (r : Rule) (_h : r ∈ text.rules) (a : Atom) (listed : a ∈ note r) : head a = some tag := by
  obtain ⟨pair,lookup_,same⟩ := Option.map_eq_some_iff.mp (show note r = some a from listed)
  obtain ⟨q,v⟩ := pair; change v = a at same; subst v
  have found := List.mem_of_find?_eq_some lookup_
  obtain ⟨raw,_,ok⟩ := List.mem_filterMap.mp found
  unfold entry at ok
  obtain ⟨name,_,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨k,p,q⟩,_,next_⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨kind,_,end_⟩ := Option.bind_eq_some_iff.mp next_
  cases kind <;> cases end_
  rfl

theorem ordinary_iff (seed : Finset Atom) (n) (a : Atom) (ordinary : head a ≠ some tag) :
    a ∈ rounds (consequence (rules := rules)) seed n ↔ a ∈ rounds (consequence (rules := text.rules)) seed n :=
  ProgramText.Recording.erase_round reserved marked seed n a ordinary

theorem event_iff {seed : Finset Atom} (clean : ∀ a ∈ seed, head a ≠ some tag) (n) {a} (h : head a = some tag) :
    a ∈ rounds (consequence (rules := rules)) seed (n+1) ↔
      ∃ r ∈ text.rules, ∃ σ : String → Atom,
        (∀ x ∈ r.reads, substitute σ x ∈ rounds (consequence (rules := text.rules)) seed n) ∧
        (∀ x ∈ r.checks, ProgramText.Holds (substitute σ x)) ∧ ∃ x ∈ note r, substitute σ x = a :=
  ProgramText.Recording.recorded_iff reserved marked clean n h

def readRule : String → Option MegRule
  | "Beta" => some .beta | "TypeBeta" => some .tbeta | "Eta" => some .eta
  | "TypeEta" => some .teta | "unfold" => some .unfold | _ => none

def recordFields : Atom → Option (String × Atom × Atom × Atom)
  | .expression [.symbol "comparison-fire",.grounded (.string code),src,dst,.grounded (.string _),ports] =>
    some (code,src,dst,ports)
  | _ => none

theorem fields_origin {q kind a b ports} (ok : recordFields q = some (kind,a,b,ports)) :
    ∃ label, q = form tag [str kind,a,b,str label,ports] := by
  unfold recordFields at ok
  split at ok <;> try contradiction
  cases ok; exact ⟨_,rfl⟩

namespace Schema
open ProgramText.Scope (zero)

abbrev Primitive := MegRule × Atom × Atom

def primitive (rec_ : Atom) : Option Primitive := do
  let (code,a,b,_) ← recordFields rec_
  return (← readRule code,a,b)

theorem primitive_substitute {q k a b} (decoded : primitive q = some (k,a,b)) (σ : String → Atom) :
    primitive (substitute σ q) = some (k,substitute σ a,substitute σ b) := by
  obtain ⟨⟨code,src,dst,ports⟩,fields,next⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨law,read_,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  obtain ⟨label,rfl⟩ := fields_origin fields
  simp only [EvaluationLocalWords.Frames.substitute_form,List.map_cons,List.map_nil,substitute_str]
  change (do return (← readRule code,substitute σ a,substitute σ b) : Option Primitive) = _
  rw [read_]; rfl


def annotatedRule (r : Rule) := (r, (note r).bind primitive)

def silent (rs : List Rule) := rs.map (fun r => (r,none (α := Primitive)))

-- The declarations below use the registers of the compiled rules. The registry
-- equality checks the complete list against the emitted comparison.
def steps := machine.zip (β := Option Primitive) ([none, some (.beta,app (lam (.var "v1") (.var "v2")) (.var "v3"),.var "v5"),
  none, some (.tbeta,typeApp (typeLam (.var "v1")) (.var "v2"),.var "v4")] ++ List.replicate 17 none)
def unfoldings := questions.zip (α := Rule) (β := Option Primitive) [none,
  some (.unfold,.var "v2",.var "v6"), some (.unfold,.var "v4",.var "v9"), some (.unfold,.var "v2",.var "v7"), some (.unfold,.var "v2",.var "v7"),
  some (.unfold,.var "v4",.var "v7"), some (.unfold,.var "v2",.var "v7"), some (.unfold,.var "v4",.var "v7"), some (.unfold,.var "v2",.var "v7")]
def expansions := etas.zip (α := Rule) (β := Option Primitive) [none,none,none,
  some (.eta,lam (.var "v3") (app (.var "v8") (bv zero)),.var "v7"), some (.eta,lam (.var "v5") (app (.var "v8") (bv zero)),.var "v7"),
  none,none,some (.teta,typeLam (typeApp (.var "v7") (bv zero)),.var "v6"), some (.teta,typeLam (typeApp (.var "v7") (bv zero)),.var "v6")]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem registry : comparison.map annotatedRule =
    steps ++ silent parts ++ unfoldings ++ expansions ++ silent common := by decide +kernel

end Schema

abbrev read := Query.readWith prefixRows

theorem loaded {expected script q} (ok : read expected script = some q) :
    q.initial.toFinset = expected ∧ ∀ x ∈ q.initial, Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom x = true :=
  Query.loadedWith ok

/-- Turning recording on preserves admission at the source-question boundary,
including every decision about malformed settings, extra rules and input facts. -/
theorem same_qualification (expected : Finset Atom) (tail : List Atom) :
    Query.checkRowsFor prefixRows expected (prefixRows ++ tail) =
      Query.checkRows expected (comparisonForms ++ tail) := by
  simp [Query.checkRows,Query.checkRowsFor]

/-- Every representable ranked kernel question also has a recorded load. -/
theorem qualifies (s : AuthoredTerms.Spelling) (tt : RuleModuleLazyConv.TermTrie) (w : AuthoredConversion.Places)
    (a b : RuleModuleBindings.Tm) (limit : Nat) (positive : 0 < limit) (fits : limit < 2^63)
    (ranks : ∀ i k t, (i,k,t) ∈ declared s tt → i < 2^63) :
    let data := Query.requestFacts (declared s tt) (w.write s a) (w.write s b)
    Query.checkRowsFor prefixRows (asked s tt w a b) (prefixRows ++ (Query.directives limit ++ data)) =
      some ⟨limit,text.facts ++ data⟩ := by
  dsimp only
  rw [same_qualification]
  exact Query.qualifies s tt w a b limit positive fits ranks

end Mettapedia.Languages.Megalodon.ComparisonText.Recording
