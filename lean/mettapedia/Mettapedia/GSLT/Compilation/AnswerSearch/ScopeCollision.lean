module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedDictionary
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy

/-!
# Which information does a scoped call have to carry?

An input key and a list of input/output pairs suffice for plain lookup.
They forget two distinctions that a rule can observe. A side condition
can inspect the telescope. A premise can retain hypotheses of a chosen
family when it goes under a binder. Each distinction already matters for
a single well-moded rule with a terminating search and no external facts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped

open Hosting.Premises
open ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open CompletedEquations PeTTaExecution

namespace Page

variable {K : Type} [DecidableEq K] {F : Inferences K} [∀ s, DecidableEq (F.Names s)]
    (p : Page F) (g : Tests F) {q r : Question K}
    {encode : Term K → Atom} {rules : List (Atom × Atom)}

/-- Every implementation using just the key and the row bank must
identify questions which give the machine the very same request. -/
theorem same_inputs (shape : Dictionary.ImplementsRules encode p.inputs rules (p.ruleCode g))
    (inj : Function.Injective encode) (same : p.inputs q = p.inputs r) (xs : List (Term K)) :
    (p.equations g).runs .written q (.done xs) ↔
      (p.equations g).runs .written r (.done xs) := by
  let L := Dictionary.layout encode p.inputs
  let program := Dictionary.host rules
  let w : World := ⟨Effects.empty,[],[]⟩
  have impl : Implements L program (p.executable g) :=
    Dictionary.implements encode p.inputs rules inj (p.ruleCode g) shape
  have common : L.request program (.inr q) = L.request program (.inr r) := by
    change call program "infer-row" (Dictionary.arguments encode (p.inputs q)) =
      call program "infer-row" (Dictionary.arguments encode (p.inputs r))
    rw [same]
  have run (a : Question K) :
      Completes program (L.request program (.inr a)) w (xs.map encode) w ↔
        (p.equations g).runs .written a (.done xs) := by
    have h := impl.ordered_iff (q := .inr a) (xs := xs) (w := w) (z := w) inj
    rw [p.reports g] at h
    exact h.trans ⟨And.left,fun run => ⟨run,rfl⟩⟩
  rw [← run q,← run r,common]

/-- Different completed observations of a shared request preclude
*every* choice of faithful value representation and rule bodies. -/
theorem collision (same : p.inputs q = p.inputs r) {xs ys : List (Term K)}
    (left : (p.equations g).runs .written q (.done xs))
    (right : (p.equations g).runs .written r (.done ys)) (ne : xs ≠ ys)
    (inj : Function.Injective encode) :
    ¬ Dictionary.ImplementsRules encode p.inputs rules (p.ruleCode g) := by
  intro shape
  exact ne (Stream.unique_end _ _ ((p.same_inputs g shape inj same xs).mp left) right)

end Page

namespace ScopeCollision

abbrev T := Term Nat
abbrev Q := Question Nat
abbrev Rule := Inference Nat Empty

def key : T := .node 0 .nil
def answer : T := .node 1 .nil
def sort : T := .node 2 .nil

def single (rule : Rule) : Inferences Nat where
  Site := Unit
  Names _ := Empty
  inference _ := rule

instance (rule : Rule) (s : (single rule).Site) : DecidableEq ((single rule).Names s) :=
  inferInstanceAs (DecidableEq Empty)

def page (rule : Rule) : Page (single rule) where
  sites := [()]
  distinct := (by decide : ([()] : List Unit).Nodup)
  covers := by
    change ∀ x : Unit, x ∈ [()]
    decide

def conclusion : Moded (Term (Nat ⊕ Empty)) :=
  ⟨.node (.inl 0) .nil,.node (.inl 1) .nil⟩

private theorem separates {rule : Rule} (g : Tests (single rule))
    (moded : ∀ s, ((single rule).inference s).WellModed) {q r : Q}
    (yes : ((page rule).equations g).runs .written q (.done [answer]))
    (no : ((page rule).equations g).runs .written r (.done [])) :
    ModedInferences.Derives (single rule) (page rule).supplies q answer ∧
      ¬ ModedInferences.Derives (single rule) (page rule).supplies r answer := by
  have hit := (page rule).completed g moded (o := .written) (q := q)
    (b := {answer}) ⟨[answer],yes,rfl⟩ answer
  have miss := (page rule).completed g moded (o := .written) (q := r)
    (b := 0) ⟨[],no,rfl⟩ answer
  exact ⟨hit.mp (by simp),fun h => by simpa using miss.mpr h⟩

/-- The two questions differ only in the telescope seen by the guard. -/
def atRoot : Rule where
  conclusion := conclusion
  premises := []
  condition := {
    needs := []
    holds := fun q _ => q.context = []
    same := fun _ h => h }

def guard : Tests (single atRoot) where
  check _ q _ := q.context.isEmpty
  correct _ q _ := by
    change q.context.isEmpty = true ↔ q.context = []
    simp

def root : Q := ⟨[],[],key⟩
def inner : Q := ⟨[sort],[],key⟩

theorem root_moded : ∀ s, ((single atRoot).inference s).WellModed :=
  fun _ => (by decide : atRoot.WellModed)

theorem telescope :
    (page atRoot).inputs root = (page atRoot).inputs inner ∧
    ((page atRoot).equations guard).runs .written root (.done [answer]) ∧
    ((page atRoot).equations guard).runs .written inner (.done []) :=
  ⟨rfl,(Stream.end_iff ..).mpr ⟨1,rfl⟩,(Stream.end_iff ..).mpr ⟨1,rfl⟩⟩

theorem telescope_derivability :
    ModedInferences.Derives (single atRoot) (page atRoot).supplies root answer ∧
      ¬ ModedInferences.Derives (single atRoot) (page atRoot).supplies inner answer :=
  separates guard root_moded telescope.2.1 telescope.2.2

theorem telescope_needed {encode : T → Atom} (inj : Function.Injective encode)
    (rules : List (Atom × Atom)) :
    ¬ Dictionary.ImplementsRules encode (page atRoot).inputs rules ((page atRoot).ruleCode guard) :=
  (page atRoot).collision guard telescope.1 telescope.2.1 telescope.2.2 (by simp) inj

/-- Under one fresh binder, index 1 refers to the original variable.
The premise is allowed to use assumptions from family zero only. -/
def retained : Premise Nat Empty where
  binders := [.node (.inl 2) .nil]
  hypotheses := []
  judgment := ⟨.idx 1,.node (.inl 1) .nil⟩
  keeps := fun tag => tag == 0

def restricted : Rule where
  conclusion := conclusion
  premises := [retained]

def tests : Tests (single restricted) where
  check _ _ _ := true
  correct _ _ _ := iff_of_true rfl trivial

def tagged (tag : Nat) : Q := ⟨[sort],[⟨⟨.idx 0,answer⟩,tag⟩],key⟩

theorem restricted_moded : ∀ s, ((single restricted).inference s).WellModed :=
  fun _ => (by decide : restricted.WellModed)

theorem shifted :
    (retained.question Empty.elim (tagged 0)).hypotheses = [⟨⟨.idx 1,answer⟩,0⟩] ∧
    (retained.question Empty.elim (tagged 1)).hypotheses = [] := ⟨rfl,rfl⟩

theorem families :
    (page restricted).inputs (tagged 0) = (page restricted).inputs (tagged 1) ∧
    ((page restricted).equations tests).runs .written (tagged 0) (.done [answer]) ∧
    ((page restricted).equations tests).runs .written (tagged 1) (.done []) :=
  ⟨rfl,(Stream.end_iff ..).mpr ⟨2,rfl⟩,(Stream.end_iff ..).mpr ⟨2,rfl⟩⟩

theorem family_derivability :
    ModedInferences.Derives (single restricted) (page restricted).supplies (tagged 0) answer ∧
      ¬ ModedInferences.Derives (single restricted) (page restricted).supplies (tagged 1) answer :=
  separates tests restricted_moded families.2.1 families.2.2

theorem families_needed {encode : T → Atom} (inj : Function.Injective encode)
    (rules : List (Atom × Atom)) :
    ¬ Dictionary.ImplementsRules encode (page restricted).inputs rules ((page restricted).ruleCode tests) :=
  (page restricted).collision tests families.1 families.2.1 families.2.2 (by simp) inj

end ScopeCollision

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped
