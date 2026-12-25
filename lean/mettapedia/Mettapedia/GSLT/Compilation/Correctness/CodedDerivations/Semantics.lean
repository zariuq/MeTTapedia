module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelAnswers
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Worlds

/-!
# Judgments whose meaning is given in Lean

A definition says what a judgment means by other judgments. Some judgments of a kernel have no definition. They speak of
numbers, say, and that the logic derives something from them is a theorem about all of its derivations. A `Semantics`
says in Lean what they mean.

* A judgment is *old* if it holds only where it is derived, and *usual* if it holds wherever it is derived. The
  judgments of the logic are old, and so are those with a definition. A few of them are not usual, since they also ask
  something of their terms (`Formed`), for example to be written with certain operations.
* The other judgments speak about states (`Says`), for example about the values of the variables.

From this one gets worlds for the judgments (`Semantics.worlds`): the lists of judgments, where an old judgment holds
if it is derived from the list, and the states, where all old judgments hold. A sequent is valid if its conclusion holds
in every world in which its hypotheses do.

* `Semantics.usable`, `Semantics.unfoldable`: two tests for inferences and definitions in numbers. They pass for those
  that need no thought.
* `Semantics.Keeps`, `Semantics.Explains`, `Semantics.Derives`: what has to be proved for the others.
* `Semantics.definitionsHold`: with these conditions the definitions of a kernel hold in the set of the valid sequents.
* `Kernel.follows_with`: so what the kernel answers follows from the lines of its logic, although some of its inferences
  have no derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill supplied)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs

/-! ## The judgment of a tree -/

/-- The number of the judgment that a tree states. -/
def statedBy : Tree → Option Nat
  | .node (.judgment i _) _ => some i
  | _ => none

/-- The number of the judgment that a scheme states. -/
def judgmentOf : SchemeTree → Option Nat
  | .node (.inl (.judgment i _)) _ => some i
  | _ => none

/-- An instance of a scheme below `depth` variables, with sorts and values for its unknowns. -/
abbrev instanceOf (sorts : List SortCode) (values : List Tree) (depth : Nat) (t : SchemeTree) : Tree :=
  fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) depth t

theorem exists_judgment {p : Nat → Bool} {t : SchemeTree} (passes : (judgmentOf t).any p = true) :
    ∃ i, judgmentOf t = some i ∧ p i = true := by
  cases states : judgmentOf t with
  | none => rw [states] at passes; cases passes
  | some i => exact ⟨i, rfl, by rwa [states] at passes⟩

theorem statedBy_instanceOf (sorts : List SortCode) (values : List Tree) (depth : Nat) :
    ∀ {t : SchemeTree} {i : Nat}, judgmentOf t = some i → statedBy (instanceOf sorts values depth t) = some i
  | .node (.inl (.judgment _ _)) _, _, rfl => rfl

theorem statedBy_lift (n : Nat) : ∀ t : Tree, statedBy (t.lift 0 n) = statedBy t
  | .idx _ => rfl
  | .node h _ => by cases h <;> rfl

/-! ## A semantics -/

/-- **What some judgments of a table mean**, in Lean. -/
structure Semantics where
  /-- The judgments that hold only where they are derived. -/
  old : Nat → Bool
  /-- Those of them that hold wherever they are derived. -/
  usual : Nat → Bool
  usual_old : ∀ {i}, usual i = true → old i = true
  /-- The states of which the other judgments speak. -/
  State : Type
  /-- What a judgment says about a state. -/
  Says : State → Tree → Prop
  says_old : ∀ {t i}, statedBy t = some i → old i = true → ∀ r, Says r t
  says_lift : ∀ {t}, (∀ r, Says r t) → ∀ n r, Says r (t.lift 0 n)
  /-- What a judgment asks of its terms, below variables of these sorts and where these judgments are derived. -/
  Formed : List SortCode → (Tree → Prop) → Tree → Prop
  formed_usual : ∀ {t i}, statedBy t = some i → usual i = true → ∀ Γ d, Formed Γ d t
  formed_lift : ∀ {Γ d t}, Formed Γ d t → ∀ (Δ : List SortCode) {d' : Tree → Prop},
    (∀ u, d u → d' (u.lift 0 Δ.length)) → Formed (Δ ++ Γ) d' (t.lift 0 Δ.length)
  /-- Hypotheses of a premise that ask nothing where they are assumed, below variables of these sorts. -/
  assumable : List SortCode → SchemeTree → Bool
  formed_assumable : ∀ {bs h}, assumable bs h = true → ∀ sorts values Γ (d : Tree → Prop),
    d (instanceOf sorts values bs.length h) →
      Formed (SortCode.substAll sorts bs ++ Γ) d (instanceOf sorts values bs.length h)

/-- A set of sequents in numbers is **closed under the inference `r`**, for terms over the operations of `T` and the
unknowns of `c`. -/
def InferenceCode.Closes (r : InferenceCode) (T : DefinitionCode) (c : InferenceCode) (G : SequentCode → Prop) : Prop :=
  ∀ (Γ : List SortCode) (hs : List Tree) (sorts : List SortCode) (values : List Tree),
    Nat.beq sorts.length r.parameters = true → SortCode.formedAll T.formers c.parameters sorts = true →
      allSorted (arityOf T c) Γ values (r.unknowns.map (fieldAt sorts)) = true →
        (∀ a ∈ r.premises, G ⟨SortCode.substAll sorts a.binders ++ Γ,
          a.hypotheses.map (instanceOf sorts values a.binders.length) ++ hs.map (·.lift 0 a.binders.length),
          instanceOf sorts values a.binders.length a.judgment⟩) →
          G ⟨Γ, hs, instanceOf sorts values 0 r.conclusion⟩

/-- **The set `G` of sequents in numbers seen from a list**: it is closed under the inferences `logic`, it has what is
assumed, and it has the judgments `d` under all further variables and hypotheses. -/
structure DerivedIn (T : DefinitionCode) (logic : List InferenceCode) (c : InferenceCode) (G : SequentCode → Prop)
    (Γ : List SortCode) (hs : List Tree) (d : Tree → Prop) : Prop where
  closed : ∀ r ∈ logic, r.Closes T c G
  assumed : ∀ (Δ : List SortCode) (is : List Tree), ∀ t ∈ is, G ⟨Δ, is, t⟩
  below : ∀ t, d t → ∀ (Δ : List SortCode) (is : List Tree),
    G ⟨Δ ++ Γ, is ++ hs.map (·.lift 0 Δ.length), t.lift 0 Δ.length⟩

namespace Semantics
variable (m : Semantics)

/-! ### Two tests -/

def isOld (t : SchemeTree) : Bool := (judgmentOf t).any m.old

def isUsual (t : SchemeTree) : Bool := (judgmentOf t).any m.usual

/-- Whether a hypothesis of a premise holds where it is assumed, below variables of the sorts `bs`. -/
def assumes (bs : List SortCode) (h : SchemeTree) : Bool := m.isUsual h || (m.isOld h && m.assumable bs h)

/-- **Whether an inference of the logic can be used where its premises hold.** -/
def usable (c : InferenceCode) : Bool :=
  c.premises.all fun p => m.isOld p.judgment && p.hypotheses.all (m.assumes p.binders)

/-- **Whether the premises of a definition hold where its conclusion does**, since they are derived there. -/
def unfoldable (c : InferenceCode) : Bool :=
  m.isOld c.conclusion && c.premises.all fun p => m.isUsual p.judgment && p.hypotheses.all m.isOld

/-! ### What has to be proved -/

/-- **What holds in the world of a list**, below variables of the sorts `Γ` and where the judgments `d` are derived from
the list. -/
structure Holds (Γ : List SortCode) (d : Tree → Prop) (t : Tree) : Prop where
  derived : (statedBy t).any m.old = true → d t
  formed : m.Formed Γ d t
  truth : ∀ r, m.Says r t

/-- **An inference keeps the semantics**: what its conclusion asks for and says follows from what its premises ask for
and say. Premises below variables are left out. -/
structure Keeps (c : InferenceCode) : Prop where
  formed : ∀ (sorts : List SortCode) (values : List Tree) (Γ : List SortCode) (d : Tree → Prop),
    (∀ p ∈ c.premises, p.binders = [] → p.hypotheses = [] → m.Formed Γ d (instanceOf sorts values 0 p.judgment)) →
      m.Formed Γ d (instanceOf sorts values 0 c.conclusion)
  truth : ∀ (sorts : List SortCode) (values : List Tree) (r : m.State),
    (∀ p ∈ c.premises, p.binders = [] → (∀ h ∈ p.hypotheses, m.Says r (instanceOf sorts values 0 h)) →
      m.Says r (instanceOf sorts values 0 p.judgment)) → m.Says r (instanceOf sorts values 0 c.conclusion)

/-- An inference with a usual conclusion keeps the semantics. -/
theorem keeps_of_usual {c : InferenceCode} (concludes : m.isUsual c.conclusion = true) : m.Keeps c := by
  obtain ⟨i, states, usual⟩ := exists_judgment concludes
  exact ⟨fun sorts values Γ d _ => m.formed_usual (statedBy_instanceOf sorts values 0 states) usual Γ d,
    fun sorts values r _ => m.says_old (statedBy_instanceOf sorts values 0 states) (m.usual_old usual) r⟩

/-- **A definition explains the semantics of its conclusion.** -/
structure Explains (c : InferenceCode) : Prop where
  concludes : m.isOld c.conclusion = true
  direct : ∀ p ∈ c.premises, p.binders = [] ∧ p.hypotheses = [] ∧ m.isOld p.judgment = true
  formed : ∀ (sorts : List SortCode) (values : List Tree) (Γ : List SortCode) (d : Tree → Prop),
    m.Formed Γ d (instanceOf sorts values 0 c.conclusion) →
      ∀ p ∈ c.premises, m.Formed Γ d (instanceOf sorts values 0 p.judgment)

/-- **The logic derives the conclusion of the inference `c` wherever its premises hold.** This is a statement about all
sets of sequents that are closed under the inferences `logic`. -/
def Derives (T : DefinitionCode) (logic : List InferenceCode) (c : InferenceCode) : Prop :=
  ∀ (around : InferenceCode) (G : SequentCode → Prop) (Γ : List SortCode) (hs : List Tree) (d : Tree → Prop)
    (sorts : List SortCode) (values : List Tree), DerivedIn T logic around G Γ hs d →
      (∀ p ∈ c.premises, p.binders = [] → p.hypotheses = [] → m.Holds Γ d (instanceOf sorts values 0 p.judgment)) →
        G ⟨Γ, hs, instanceOf sorts values 0 c.conclusion⟩
end Semantics

/-! ## The worlds -/

section Worlds
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} (N : Numbers H cs own (nothing H))

/-- The number of a judgment. -/
def Numbers.place : (table own (nothing H)).Site → Nat := Sum.elim N.judgment N.test

section Codes
variable {V : Type} (X : Places V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  (M : Places B.Names)

theorem statedBy_code {Γ : List (Ty H V)} :
    ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ,
      statedBy (codeJudgment N X M j) = some (N.place j.head.index)
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr e, _⟩, _⟩ => nomatch e

variable {N X M} in
theorem any_code {p : Nat → Bool} {Γ : List (Ty H V)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ} :
    (statedBy (codeJudgment N X M j)).any p = p (N.place j.head.index) := by rw [statedBy_code, Option.any_some]

theorem judgmentOf_code {W : Type} (y : W → Nat) {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
    (l : F.Names → Nat) {Ξ : List (Ty H W)} :
    ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) W) F Ξ,
      judgmentOf (codeScheme N y l j) = some (N.place j.head.index)
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr e, _⟩, _⟩ => nomatch e

/-- The judgments that are derived from a list, in numbers. -/
def derivedFrom (D : Query (table own (nothing H)) B → Prop) {Γ : List (Ty H V)}
    (hs : Facts (table own (nothing H)) B Γ) (t : Tree) : Prop :=
  ∃ j, codeJudgment N X M j = t ∧ D ⟨Γ, hs, j⟩

theorem derivedFrom_code {D : Query (table own (nothing H)) B → Prop} {Γ : List (Ty H V)}
    {hs : Facts (table own (nothing H)) B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ} :
    derivedFrom N X M D hs (codeJudgment N X M j) ↔ D ⟨Γ, hs, j⟩ :=
  ⟨fun ⟨_, same, derived⟩ => codeJudgment_injective N X M same ▸ derived, fun derived => ⟨j, rfl, derived⟩⟩

/-- What is derived stays derived below more variables and hypotheses. -/
theorem derived_weaken {D : Query (table own (nothing H)) B → Prop} (cut : Cut D)
    (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
    {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ} (derived : D ⟨Γ, hs, j⟩)
    (bs : List (Ty H V)) (hyps : Facts (table own (nothing H)) B (bs ++ Γ)) :
    D ⟨bs ++ Γ, hyps ++ hs.map (·.weaken bs), j.weaken bs⟩ := by
  rw [weaken_eq_moved]
  refine cut _ derived fun h mem => ?_
  rw [← weaken_eq_moved]
  exact assumed (List.mem_append_right _ (List.mem_map_of_mem mem))

variable (m : Semantics) (D : Query (table own (nothing H)) B → Prop)

namespace Semantics

/-- What holds of a judgment in numbers: where a list of judgments is given, and in a state. -/
def Has {Γ : List (Ty H V)} : Facts (table own (nothing H)) B Γ ⊕ m.State → Tree → Prop
  | .inl hs, t => m.Holds (Γ.map (codeTy N.formers X.number)) (derivedFrom N X M D hs) t
  | .inr r, t => m.Says r t

/-- **The worlds**: the lists of judgments, and the states. -/
def worlds : Worlds (table own (nothing H)) B where
  At Γ := Facts (table own (nothing H)) B Γ ⊕ m.State
  Holds w j := m.Has N X M D w (codeJudgment N X M j)

variable {D} (cut : Cut D)
  (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)

/-- The old judgments hold in the world of a list only where they are derived from it, the usual ones exactly there. -/
def lists : (m.worlds N X M D).Over D (fun i => m.old (N.place i) = true) (fun i => m.usual (N.place i) = true) where
  world := .inl
  other
    | .inl hs => .inl ⟨hs, rfl⟩
    | .inr r => .inr fun j known => m.says_old (statedBy_code N X M j) known r
  usual_old := m.usual_old
  derived {_ _ j} known holds := (derivedFrom_code N X M).mp (holds.derived (by rwa [statedBy_code, Option.any_some]))
  holds {_ _ j} known derived := ⟨fun _ => (derivedFrom_code N X M).mpr derived,
    m.formed_usual (statedBy_code N X M j) known _ _, m.says_old (statedBy_code N X M j) (m.usual_old known)⟩
  grows {Γ hs j} bs hyps holds := by
    have count : (bs.map (codeTy N.formers X.number)).length = bs.length := List.length_map _
    have more (u : Tree) (derived : derivedFrom N X M D hs u) :
        derivedFrom N X M D (hyps ++ hs.map (·.weaken bs)) (u.lift 0 (bs.map (codeTy N.formers X.number)).length) := by
      obtain ⟨i, rfl, derived⟩ := derived
      exact ⟨i.weaken bs, by rw [count]; exact code_weaken bs i, derived_weaken cut assumed derived bs hyps⟩
    have same : codeJudgment N X M (j.weaken bs) =
        (codeJudgment N X M j).lift 0 (bs.map (codeTy N.formers X.number)).length := by
      rw [count]; exact code_weaken bs j
    refine show m.Holds ((bs ++ Γ).map (codeTy N.formers X.number)) _ (codeJudgment N X M (j.weaken bs)) from ?_
    rw [List.map_append, same]
    exact ⟨fun known => more _ (holds.derived (by rwa [statedBy_lift] at known)), m.formed_lift holds.formed _ more,
      m.says_lift holds.truth _⟩
end Semantics
end Codes
end Worlds

/-! ## Inferences in the worlds -/

section Inferences
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}

variable (N) in
/-- **The inference `s` of a page has the code `c`.** -/
structure CodeOf (K : Page cs own (nothing H)) (s : K.Site) (c : InferenceCode) where
  parameters : Listed (K.Parameters s)
  names : Listed (K.frame s).Names
  same : codeInference N parameters names (K.asks s) (K.conclusion s) = c

variable (N X M) in
/-- Sorts and terms for the unknowns of an inference, as lists in numbers. -/
theorem exists_codes {W : Type} (Y : Listed W) {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
    (L : Listed F.Names) {Ω : List (Ty H V)} (σ : W → Ty H V)
    (θ : RecordedProofs.Values (table own (nothing H)) F B Ω σ) :
    ∃ sorts values, SortsAre N.formers Y.number X.number sorts σ ∧ ValuesAre N X M L.number values θ :=
  ⟨Y.all.map fun w => codeTy N.formers X.number (σ w), L.all.map fun n => (coding N X M).tree (θ n),
    fun w => by rw [List.getElem?_map, Y.found]; rfl, fun n => by rw [List.getElem?_map, L.found]; rfl⟩

variable {K : Page cs own (nothing H)} {s : K.Site} {c : InferenceCode} (code : CodeOf N K s c)
  {m : Semantics} {D : Query (table own (nothing H)) B → Prop}

theorem checks_nothing {d : Claim (CollectionSplices.extend cs) (table own (nothing H)) (nothing H) (K.frame s)} :
    d ∈ K.checks s → False := fun _ => nomatch d.judgment.head.index

namespace CodeOf
include code

theorem premise {a} (mem : a ∈ K.asks s) : codePremise N code.parameters code.names a ∈ c.premises := by
  obtain ⟨_, _, rfl⟩ := code
  exact List.mem_map_of_mem mem

theorem exists_premise {p : PremiseCode} (mem : p ∈ c.premises) :
    ∃ a ∈ K.asks s, codePremise N code.parameters code.names a = p := by
  obtain ⟨_, _, rfl⟩ := code
  exact List.mem_map.mp mem

theorem conclusion_eq : codeScheme N code.parameters.number code.names.number (K.conclusion s) = c.conclusion :=
  congrArg InferenceCode.conclusion code.same

variable {Ω : List (Ty H V)} {σ : K.Parameters s → Ty H V} {θ : K.Values B Ω s σ} {sorts : List SortCode}
  {values : List Tree} (known : SortsAre N.formers code.parameters.number X.number sorts σ)
  (valuesAre : ValuesAre N X M code.names.number values (rs := table own (nothing H)) θ)
include known valuesAre

theorem answered : codeJudgment N X M (answer (rs := table own (nothing H)) σ θ (K.conclusion s)) =
    instanceOf sorts values 0 c.conclusion :=
  code.conclusion_eq ▸ code_answer known valuesAre _

/-- **A premise without variables**, in the world in which it is asked and in every world that has more. -/
theorem here {a} (direct : (codePremise N code.parameters code.names a).binders = [])
    {w w' : (m.worlds N X M D).At Ω} (more : ∀ t, m.Has N X M D w t → m.Has N X M D w' t)
    (under : (m.worlds N X M D).Under w (a.binders.map (Ty.subst σ))
      (a.hypotheses.map (read (rs := table own (nothing H)) σ θ a.binders)) (read σ θ a.binders (plain a.judgment)))
    (given : ∀ h ∈ (codePremise N code.parameters code.names a).hypotheses,
      m.Has N X M D w' (instanceOf sorts values 0 h)) :
    m.Has N X M D w' (instanceOf sorts values 0 (codePremise N code.parameters code.names a).judgment) := by
  obtain ⟨bs, hyps, j⟩ := a
  obtain rfl : bs = [] := List.map_eq_nil_iff.mp direct
  have same (h) : codeJudgment N X M (read (rs := table own (nothing H)) σ θ [] h) =
      instanceOf sorts values 0 (codeScheme N code.parameters.number code.names.number h) :=
    code_read known valuesAre [] h
  have holds : m.Has N X M D w' (codeJudgment N X M (read σ θ [] (plain j))) :=
    under.here w' (fun i holds => (JudgmentAt.weaken_nil i).symm ▸ more _ holds)
      (List.forall_mem_map.mpr fun h mem => show m.Has N X M D w' (codeJudgment N X M (read σ θ [] h)) from
        (same h).symm ▸ given _ (List.mem_map_of_mem mem))
  rwa [same] at holds
end CodeOf

namespace Semantics
include code

/-- **An inference that keeps the semantics is kept in the worlds**, if its conclusion is derived where that is
needed. -/
theorem keptIn (keeps : m.Keeps c) (derived : m.isOld c.conclusion = true → ∀ {Ω : List (Ty H V)}
      (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ) (hs : Facts (table own (nothing H)) B Ω),
      (∀ a ∈ K.asks s, (m.worlds N X M D).Under (Ω := Ω) (.inl hs) (a.binders.map (Ty.subst σ))
        (a.hypotheses.map (read (rs := table own (nothing H)) σ θ a.binders)) (read σ θ a.binders (plain a.judgment))) →
        D ⟨Ω, hs, answer (rs := table own (nothing H)) σ θ (K.conclusion s)⟩) :
    K.KeptIn (m.worlds N X M D) s := by
  intro Ω σ θ w asked _
  obtain ⟨sorts, values, known, valuesAre⟩ := exists_codes N X M code.parameters code.names σ θ
  have truth (r : m.State) (more : ∀ t, m.Has N X M D w t → m.Says r t) :
      m.Says r (instanceOf sorts values 0 c.conclusion) := by
    refine keeps.truth sorts values r fun p mem direct given => ?_
    obtain ⟨a, there, rfl⟩ := code.exists_premise mem
    exact code.here known valuesAre (w' := .inr r) direct more (asked a there) given
  refine show m.Has N X M D w (codeJudgment N X M _) from (code.answered known valuesAre).symm ▸ ?_
  match w with
  | .inr r => exact truth r fun _ => id
  | .inl hs =>
      refine ⟨fun old => ?_, keeps.formed sorts values _ _ fun p mem direct none => ?_, fun r =>
        truth r fun t holds => holds.truth r⟩
      · refine ⟨_, code.answered known valuesAre, derived ?_ σ θ hs asked⟩
        rwa [isOld, ← code.conclusion_eq, judgmentOf_code, ← show _ = some (N.place (K.conclusion s).head.index) from
          statedBy_code N X M (answer (rs := table own (nothing H)) σ θ (K.conclusion s)),
          code.answered known valuesAre]
      · obtain ⟨a, there, rfl⟩ := code.exists_premise mem
        exact (code.here known valuesAre (w' := .inl hs) direct (fun _ => id) (asked a there) fun h inside => by
          rw [none] at inside; cases inside).formed

section Closed
variable (cut : Cut D)
  (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)

/-- **An inference that passes the test can be used in the worlds.** -/
theorem uses (usable : m.usable c = true) : (m.lists N X M cut assumed).Uses s where
  asks a mem := by
    obtain ⟨old, hyps⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp usable _ (code.premise mem))
    refine ⟨by rwa [isOld, codePremise, judgmentOf_code, Option.any_some] at old, fun h inside => ?_⟩
    have passes := List.all_eq_true.mp hyps _ (List.mem_map_of_mem inside)
    intro Ω σ θ hs there
    rcases Bool.or_eq_true_iff.mp passes with usual | other
    · rw [isUsual, judgmentOf_code, Option.any_some] at usual
      exact (m.lists N X M cut assumed).assumes_usual assumed usual σ θ hs there
    · obtain ⟨old, assumable⟩ := Bool.and_eq_true_iff.mp other
      rw [isOld, judgmentOf_code, Option.any_some] at old
      obtain ⟨sorts, values, known, valuesAre⟩ := exists_codes N X M code.parameters code.names σ θ
      have derived := (derivedFrom_code N X M).mpr (assumed there)
      have same := code_read known valuesAre a.binders h
      have formed := m.formed_assumable assumable sorts values (Ω.map (codeTy N.formers X.number))
        (derivedFrom N X M D hs) (by
          rw [codePremise, List.length_map]; exact cast (congrArg (derivedFrom N X M D hs) same) derived)
      refine ⟨fun _ => derived, ?_, m.says_old (statedBy_code N X M _) old⟩
      rw [List.map_append, ← code_binders known, same]
      rwa [codePremise, List.length_map] at formed
  checks _ mem := (checks_nothing mem).elim

include cut assumed in
/-- **An inference of the logic is kept in the worlds**, if it passes the test and keeps the semantics. -/
theorem keptIn_usable (usable : m.usable c = true) (keeps : m.Keeps c) (closed : K.Closed B D) :
    K.KeptIn (m.worlds N X M D) s :=
  keptIn code keeps fun _ {_} σ θ hs asked =>
    (uses code cut assumed usable).concludes (m.lists N X M cut assumed) closed σ θ hs asked fun _ mem =>
      (checks_nothing mem).elim

variable (unfolded : ∀ {Ω : List (Ty H V)} (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ)
  (hs : Facts (table own (nothing H)) B Ω), D ⟨Ω, hs, answer (rs := table own (nothing H)) σ θ (K.conclusion s)⟩ →
    ∀ a ∈ K.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs))
include cut assumed unfolded

/-- **A definition that passes the test is explained in the worlds.** -/
theorem explainedIn_unfoldable (unfoldable : m.unfoldable c = true) : K.ExplainedIn (m.worlds N X M D) s := by
  obtain ⟨old, all⟩ := Bool.and_eq_true_iff.mp unfoldable
  rw [isOld, ← code.conclusion_eq, judgmentOf_code, Option.any_some] at old
  refine (m.lists N X M cut assumed).explained assumed cut
    (fun σ θ hs concluded => ⟨unfolded σ θ hs concluded, fun _ mem => (checks_nothing mem).elim⟩) old
    (fun a mem => ?_) fun _ mem => (checks_nothing mem).elim
  obtain ⟨usual, hyps⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ (code.premise mem))
  refine ⟨by rwa [isUsual, codePremise, judgmentOf_code, Option.any_some] at usual, fun h inside => ?_⟩
  have passes := List.all_eq_true.mp hyps _ (List.mem_map_of_mem inside)
  rwa [isOld, judgmentOf_code, Option.any_some] at passes

/-- **So is one that explains the semantics of its conclusion.** -/
theorem explainedIn (explains : m.Explains c) : K.ExplainedIn (m.worlds N X M D) s := by
  intro Ω σ θ w concluded
  refine ⟨fun a mem => ?_, fun _ mem => (checks_nothing mem).elim⟩
  obtain ⟨direct, none, old⟩ := explains.direct _ (code.premise mem)
  have old_conclusion := explains.concludes
  rw [isOld, ← code.conclusion_eq, judgmentOf_code, Option.any_some] at old_conclusion
  obtain ⟨bs, hyps, j⟩ := a
  obtain rfl : bs = [] := List.map_eq_nil_iff.mp direct
  obtain rfl : hyps = [] := List.map_eq_nil_iff.mp none
  intro Δ ε w' more _
  have here := more _ concluded
  rw [moved_weakened] at here
  have here := (answer_push (rs := table own (nothing H)) σ θ (outerPart _ ε) (K.conclusion s)).symm ▸ here
  have step := moved_innerPart (rs := table own (nothing H)) σ θ [] ε (plain j)
  have same : moved (innerPart (List.map (Ty.subst σ) []) ε)
      (read (rs := table own (nothing H)) σ (push (outerPart (List.map (Ty.subst σ) []) ε) θ) [] (plain j)) =
        read (rs := table own (nothing H)) σ (push (outerPart (List.map (Ty.subst σ) []) ε) θ) [] (plain j) :=
    (congrArg (moved _) (JudgmentAt.weaken_nil _).symm).trans (moved_innerPart_weaken [] ε _)
  refine cast (congrArg ((m.worlds N X M D).Holds w') (same.symm.trans step)) ?_
  generalize push (outerPart (List.map (Ty.subst σ) []) ε) θ = θ' at here ⊢
  obtain ⟨sorts, values, known, valuesAre⟩ := exists_codes N X M code.parameters code.names σ θ'
  have asked := code_read known valuesAre [] (plain j)
  match w' with
  | .inr r => exact m.says_old (statedBy_code N X M _) (by
      rwa [isOld, codePremise, judgmentOf_code, Option.any_some] at old) r
  | .inl hs =>
      have holds : m.Holds (Δ.map (codeTy N.formers X.number)) (derivedFrom N X M D hs) _ := here
      rw [code.answered known valuesAre] at holds
      rw [isOld, codePremise, judgmentOf_code, Option.any_some] at old
      refine ⟨fun _ => (derivedFrom_code N X M).mpr ?_, ?_, m.says_old (statedBy_code N X M _) old⟩
      · have derived := unfolded σ θ' hs ((m.lists N X M cut assumed).derived old_conclusion here) _ mem
        exact cast (congrArg (fun is => D ⟨Δ, is, read σ θ' [] (plain j)⟩) (JudgmentAt.map_weaken_nil hs)) derived
      · exact asked ▸ explains.formed sorts values _ _ holds.formed _ (code.premise mem)
end Closed

section Derived
variable (cut : Cut D)
  (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
  {P Q : Page cs own (nothing H)} (closed : P.Closed B D) {defs : Q.Site → Prop} {T : DefinitionCode}
  (coded : Coded N Q defs T) {logic : List InferenceCode} (inside : ∀ r ∈ logic, InPage N P r)
include cut assumed closed coded inside

omit code in
/-- **A set that is closed under the logic, in numbers and seen from a list of judgments.** -/
theorem derivedIn_numbers {Ω : List (Ty H V)} (hs : Facts (table own (nothing H)) B Ω) (conclusion : SchemeTree) :
    DerivedIn T logic ⟨X.all.length, M.all.map fun n => codeField N X.number (B.arity n), [], conclusion⟩
      (InNumbers X M N D) (Ω.map (codeTy N.formers X.number)) (hs.map (codeJudgment N X M))
      (derivedFrom N X M D hs) where
  closed r mem := by
    obtain ⟨s, Y, L, same, untested⟩ := inside r mem
    intro Γ is sorts values count formed passes all
    rw [coded.formers] at formed
    exact inference_inNumbers closed (arityOf_right coded X M [] conclusion) same untested count formed passes all
  assumed Δ is t mem := by
    rintro ⟨Ω', hs', j⟩ same
    obtain ⟨rfl, rfl, rfl⟩ : Δ = Ω'.map _ ∧ is = hs'.map _ ∧ t = codeJudgment N X M j := SequentCode.mk.inj same
    obtain ⟨i, there, same⟩ := List.mem_map.mp mem
    exact assumed (codeJudgment_injective N X M same ▸ there)
  below t given Δ is := by
    obtain ⟨j, rfl, derived⟩ := given
    rintro ⟨Ω', hs', j'⟩ same
    obtain ⟨contexts, lists, conclusions⟩ : _ = Ω'.map (codeTy N.formers X.number) ∧ _ = hs'.map (codeJudgment N X M) ∧
      _ = codeJudgment N X M j' := SequentCode.mk.inj same
    obtain ⟨bs, Ω'', rfl, rfl, rest⟩ := List.map_eq_append_iff.mp contexts.symm
    obtain rfl := List.map_injective_iff.mpr (codeTy_injective N.formers X) rest
    obtain ⟨is', hs'', rfl, rfl, others⟩ := List.map_eq_append_iff.mp lists.symm
    have lifted (i : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Ω'') :
        (codeJudgment N X M i).lift 0 (bs.map (codeTy N.formers X.number)).length =
          codeJudgment N X M (i.weaken bs) := by
      rw [List.length_map]; exact (code_weaken bs i).symm
    obtain rfl : hs'' = hs.map (·.weaken bs) := by
      refine List.map_injective_iff.mpr (codeJudgment_injective N X M) (others.trans ?_)
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun i _ => lifted i
    obtain rfl : j.weaken bs = j' := codeJudgment_injective N X M ((lifted j).symm.trans conclusions)
    exact derived_weaken cut assumed derived bs is'

/-- **An inference is kept in the worlds** if it keeps the semantics and the logic derives its conclusion where the
premises hold. -/
theorem keptIn_derived (keeps : m.Keeps c) (derives : m.isOld c.conclusion = true → m.Derives T logic c) :
    K.KeptIn (m.worlds N X M D) s :=
  keptIn code keeps fun old Ω σ θ hs asked => by
    obtain ⟨sorts, values, known, valuesAre⟩ := exists_codes N X M code.parameters code.names σ θ
    refine derives old _ _ _ _ _ sorts values (derivedIn_numbers cut assumed closed coded inside hs c.conclusion)
      (fun p mem direct none => ?_) ⟨Ω, hs, answer σ θ (K.conclusion s)⟩
        (congrArg (SequentCode.mk _ _) (code.answered known valuesAre).symm)
    obtain ⟨a, there, rfl⟩ := code.exists_premise mem
    exact code.here known valuesAre (m := m) (w' := .inl hs) direct (fun _ => id) (asked a there) fun h inside => by
      rw [none] at inside; cases inside
end Derived
end Semantics
end Inferences

/-! ## A kernel with a semantics -/

section Kernels
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open FamilyFormation (Reading readings Instances)
open FamilyImports (Embedding)
open ParametricSource (objects)

variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} {F : FormerPlaces K}
  {E : Embedding h d k} {defs extra : List (Scheme K ParametricDecode.Rule)} {T : DefinitionCode} {m : Semantics}

variable (F E defs extra T m) in
/-- **A semantics suits a kernel.** The inferences of the logic and the definitions can be used where their premises
hold, and keep the semantics. The definitions explain it. The further inferences `extra` of the table `T` keep it, and
the logic derives what they conclude about old judgments. -/
structure Semantics.Suits : Prop where
  usual_claims : ∀ c, m.usual (k.judgments.length + claimNumber c) = true
  logic : ∀ r ∈ found d, m.usable (codeLogic F E r) = true ∧ m.Keeps (codeLogic F E r)
  defined : ∀ r ∈ found (withRules k defs), m.usable (codeProved (d := k) (js := k.judgments) (is := defs) F r) = true ∧
    m.Keeps (codeProved (d := k) (js := k.judgments) (is := defs) F r) ∧
      (m.unfoldable (codeProved (d := k) (js := k.judgments) (is := defs) F r) = true ∨
        m.Explains (codeProved (d := k) (js := k.judgments) (is := defs) F r))
  further : ∀ r ∈ found (withRules k extra), m.Keeps (codeProved (d := k) (js := k.judgments) (is := extra) F r) ∧
    (m.isOld (codeProved (d := k) (js := k.judgments) (is := extra) F r).conclusion = true →
      m.Derives T ((found d).map (codeLogic F E)) (codeProved (d := k) (js := k.judgments) (is := extra) F r))

variable {V : Type} {B : Frame (objects k V)} (X : Places V) (M : Places B.Names)
  {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
  {D : Query (table (declared k.judgments) (claims K)) B → Prop}

variable (F m D) in
/-- **The worlds of a kernel**, over a set of sequents. -/
abbrev Semantics.kernelWorlds : Worlds (table (declared k.judgments) (claims K)) B :=
  (m.worlds (provedNumbers F k.constructors k.judgments) X M (Recorded D)).unproved

variable (F m) in
/-- The number of a judgment of the kernel. -/
abbrev numberOf {Γ : List (Ty K V)} (j : JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors))
    (table (declared k.judgments) (claims K)) V) B Γ) : Nat :=
  (provedNumbers F k.constructors k.judgments).judgment j.head.index

variable (hold : E.DefinitionsHold defs A D)
include hold

/-- The lists of judgments are worlds over the set. -/
def Semantics.kernelLists : (m.kernelWorlds F X M D).Over D
    (fun i => m.old ((provedNumbers F k.constructors k.judgments).judgment i) = true)
    (fun i => m.usual ((provedNumbers F k.constructors k.judgments).judgment i) = true) :=
  (m.lists (provedNumbers F k.constructors k.judgments) X M (Cut.recorded hold.cuts)
    fun mem => hold.logic.hypothesis (List.mem_map_of_mem mem)).unproved

variable (k E) in
omit hold in
/-- **The page of the logic on which everything is proved**, with the judgments of the kernel. -/
abbrev _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyImports.Embedding.recorded :
    Page (.ofList k.constructors) (table (declared k.judgments) (claims K)) (nothing K) :=
  (E.logic.recording (equationsOf k)).within (tests := nothing K) (ts := table (declared k.judgments) (claims K))
    (E.declared.withTests (claims K))

set_option smartUnfolding false in
/-- Where the definitions hold, the set is closed under this page. -/
theorem closed_recorded_logic : (E.recorded k).Closed B (Recorded D) := by
  refine (E.logic.closed_recording_within (equationsOf k) E.declared).mpr
    ((((E.logic.within E.declared).joined (equationsOf k)).closed_recorded).mpr
      (((E.logic.within E.declared).closed_joined (equationsOf k) D).mpr ⟨hold.logic, ?_⟩))
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ given
  exact ((Instances.holds_sup _ _ _).mp hold.further).1 _ _ (.mk hs (equality_of_operations law)) given

variable {levels : List Nat} {rules : List (Scheme K ParametricDecode.Rule)}
  {forms : List (EqualityForm (.ofList k.constructors))} (kernel : Kernel F E levels defs T extra rules forms)
  (suits : m.Suits F E defs extra T)
include kernel suits

set_option smartUnfolding false in
/-- **The inferences of the logic are kept in the worlds.** -/
theorem kept_logic (s : (E.recorded k).Site) :
    (E.recorded k).KeptIn (m.worlds (provedNumbers F k.constructors k.judgments) X M (Recorded D)) s := by
  have closed := closed_recorded_logic (E := E) hold
  match s with
  | .inl s =>
    have mem := (reading_mem (readings_found kernel.logic_accepted) s.reading).mpr ⟨s, rfl⟩
    have code : CodeOf (provedNumbers F k.constructors k.judgments) (E.recorded k) (.inl s)
        (codeLogic F E s.reading) :=
      ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, rfl⟩
    intro Ω
    exact Semantics.keptIn_usable (X := X) (M := M) code (Cut.recorded hold.cuts) closed.hypothesis
      (suits.logic _ mem).1 (suits.logic _ mem).2 closed
  | .inr x =>
    have lists := m.lists (provedNumbers F k.constructors k.judgments) X M (Cut.recorded hold.cuts) closed.hypothesis
    have uses : lists.Uses (K := E.recorded k) (.inr x) := by
      refine ⟨fun a mem => ?_, fun _ mem => (checks_nothing mem).elim⟩
      obtain ⟨_, there, rfl⟩ := List.mem_map.mp mem
      obtain ⟨_, inside, rfl⟩ := List.mem_map.mp ((List.mem_append.mp there).resolve_left List.not_mem_nil)
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp inside
      exact ⟨m.usual_old (suits.usual_claims p.2.head.index), fun _ none => (List.not_mem_nil none).elim⟩
    intro Ω
    exact uses.kept lists closed (suits.usual_claims ((equationsOf k).conclusion x).head.index)

set_option smartUnfolding false in
/-- **So are the definitions.** -/
theorem kept_definitions (s : (pageOf (withRules k defs)).Site) :
    (pageOf (withRules k defs)).proving.KeptIn
      (m.worlds (provedNumbers F k.constructors k.judgments) X M (Recorded D)) s := by
  have closed := ((pageOf (withRules k defs)).closed_recorded (B := B)).mpr hold.defined
  have mem := (reading_mem kernel.defines.read s.reading).mpr ⟨s, rfl⟩
  have code : CodeOf (provedNumbers F k.constructors k.judgments) (pageOf (withRules k defs)).proving s
      (codeProved (d := k) (js := k.judgments) (is := defs) F s.reading) :=
    ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, codeProved_site F s⟩
  intro Ω
  exact Semantics.keptIn_usable (X := X) (M := M) code (Cut.recorded hold.cuts) closed.hypothesis
    (suits.defined _ mem).1 (suits.defined _ mem).2.1 closed

set_option smartUnfolding false in
/-- **And they are explained there.** -/
theorem explained_definitions (s : (pageOf (withRules k defs)).Site) :
    (pageOf (withRules k defs)).proving.ExplainedIn
      (m.worlds (provedNumbers F k.constructors k.judgments) X M (Recorded D)) s := by
  have closed := ((pageOf (withRules k defs)).closed_recorded (B := B)).mpr hold.defined
  have mem := (reading_mem kernel.defines.read s.reading).mpr ⟨s, rfl⟩
  have code : CodeOf (provedNumbers F k.constructors k.judgments) (pageOf (withRules k defs)).proving s
      (codeProved (d := k) (js := k.judgments) (is := defs) F s.reading) :=
    ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, codeProved_site F s⟩
  rcases (suits.defined _ mem).2.2 with unfoldable | explains
  · intro Ω
    exact Semantics.explainedIn_unfoldable (X := X) (M := M) code (Cut.recorded hold.cuts) closed.hypothesis
      (hold.unfolded_proving s) unfoldable
  · intro Ω
    exact Semantics.explainedIn (X := X) (M := M) code (Cut.recorded hold.cuts) closed.hypothesis
      (hold.unfolded_proving s) explains

set_option smartUnfolding false in
/-- **The further inferences are kept in the worlds.** -/
theorem kept_further (s : (pageOf (withRules k extra)).Site) :
    (pageOf (withRules k extra)).proving.KeptIn
      (m.worlds (provedNumbers F k.constructors k.judgments) X M (Recorded D)) s := by
  have closed := closed_recorded_logic (E := E) hold
  have mem := (reading_mem (readings_found kernel.extra_accepted) s.reading).mpr ⟨s, rfl⟩
  have code : CodeOf (provedNumbers F k.constructors k.judgments) (pageOf (withRules k extra)).proving s
      (codeProved (d := k) (js := k.judgments) (is := extra) F s.reading) :=
    ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, codeProved_site F s⟩
  have coded : ∀ c ∈ equationLaws F E forms, ∃ x Y L, codeLaw F E (equationsOf k) x Y L = c := by
    intro c mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨x, _, _, rfl⟩
  have table := cast (congrArg (Coded _ _ _) kernel.table_eq) (kernel.defines.coded_table
    (readings_found kernel.logic_accepted) (readings_found kernel.extra_accepted) (equationsOf k) coded)
  intro Ω
  exact Semantics.keptIn_derived (X := X) (M := M) code (Cut.recorded hold.cuts) closed.hypothesis closed table
    (inPage_logic F E (equationsOf k) (readings_found kernel.logic_accepted)) (suits.further _ mem).1
    (suits.further _ mem).2

/-- **The conditions on a semantics give the main statement**: the definitions of a kernel hold in the set of the valid
sequents, and this set is closed under the further inferences of the table. -/
theorem Semantics.Suits.definitionsHold
    (lines : ∀ j, A j → m.usual (numberOf F ((E.declared.withTests (claims K)).judgment j)) = true) :
    E.DefinitionsHold defs A (m.kernelWorlds F X M D).Valid ∧
      (pageOf (withRules k extra)).Closed B (m.kernelWorlds F X M D).Valid := by
  have valid := (m.worlds (provedNumbers F k.constructors k.judgments) X M (Recorded D)).unproved_valid
  have O := m.kernelLists (F := F) X M hold
  obtain ⟨equal, told⟩ := (Instances.holds_sup _ _ _).mp hold.further
  constructor
  · rw [valid]
    refine Page.definitionsHold_of_proving (X := equationsOf k)
      ((E.recorded k).closed_of_kept _ (kept_logic X M hold kernel suits))
      ((pageOf (withRules k defs)).proving.closed_of_kept _ (kept_definitions X M hold kernel suits))
      (fun s _ σ θ hs concluded => ((pageOf (withRules k defs)).proving.premises_of_explained
        (explained_definitions X M hold kernel suits s) σ θ hs concluded).1) (Worlds.cut _) ?_
    rw [← valid]
    refine (Instances.holds_sup _ _ _).mpr ⟨O.laws_hold equality_stable equal suits.usual_claims, O.lines_hold told ?_⟩
    rintro _ ⟨j, line, rfl⟩
    exact lines j line
  · rw [valid]
    exact ((pageOf (withRules k extra)).closed_proving _).mp
      ((pageOf (withRules k extra)).proving.closed_of_kept _ (kept_further X M hold kernel suits))
end Kernels

/-! ## What such a kernel answers -/

/-- **A sequent in numbers that can be asked**: its judgments are old, and what its hypotheses ask of their terms holds
where all of them are derived. -/
structure Semantics.CanBeAsked (m : Semantics) (q : SequentCode) : Prop where
  concludes : (statedBy q.conclusion).any m.old = true
  given : ∀ h ∈ q.hypotheses, (statedBy h).any m.old = true ∧
    ∀ d : Tree → Prop, (∀ i ∈ q.hypotheses, d i) → m.Formed q.context d h

section Answers
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open FamilyFormation (Reading readings DerivesWith EqualityLaw reconstructed)
open FamilyImports (Embedding)
open ParametricSource (objects)

variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} {F : FormerPlaces K}
  {E : Embedding h d k} {levels : List Nat} {defs extra rules : List (Scheme K ParametricDecode.Rule)}
  {T : DefinitionCode} {forms : List (EqualityForm (.ofList k.constructors))} {m : Semantics}
  (kernel : Kernel F E levels defs T extra rules forms) (suits : m.Suits F E defs extra T)
include kernel suits

section
variable {V : Type} [DecidableEq V] {B : Frame (objects k V)} (X : Places V) (M : Places B.Names)
  {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
  (lines : ∀ j, A j → m.usual (numberOf F ((E.declared.withTests (claims K)).judgment j)) = true)
include lines

/-- **What a kernel with a semantics answers follows from the lines `A` of its logic**, if everything that it is told
does. The sequent has to be one that can be asked, and what is told concludes usual judgments from old ones. -/
theorem Kernel.follows_with {told : Query (table (declared k.judgments) (claims K)) B → Prop}
    (known : ∀ q, told q → E.Follows defs A q)
    (stated : ∀ q, told q → (∀ h ∈ q.hypotheses, m.old (numberOf F h) = true) ∧
      m.usual (numberOf F q.conclusion) = true)
    {C : GuardedPremises.Interpretation B} {q : Query (table (declared k.judgments) (claims K)) B}
    (answered : Answers (withRules k rules) C told q)
    (asked : m.CanBeAsked (codeSequent X M (provedNumbers F k.constructors k.judgments) (allProved q))) :
    E.Follows defs A q := by
  have hold := E.definitionsHold_follows defs A
  obtain ⟨definitions, further⟩ := suits.definitionsHold X M hold kernel lines
  have valid := kernel.member definitions further (fun q it => (m.kernelLists X M hold).valid_of_derived hold.cuts
    (known q it) (stated q it).1 (stated q it).2) answered
  have derived (j) (mem : j ∈ q.hypotheses) :
      derivedFrom (provedNumbers F k.constructors k.judgments) X M (Recorded (E.Follows defs A))
        (q.hypotheses.map plain) (codeJudgment (provedNumbers F k.constructors k.judgments) X M (plain j)) :=
    (derivedFrom_code _ X M).mpr ((closed_recorded_logic (E := E) hold).hypothesis (List.mem_map_of_mem mem))
  refine (m.kernelLists X M hold).derived_of_valid valid (fun j mem => ?_) ?_
  · obtain ⟨old, formed⟩ := asked.given _ (List.mem_map_of_mem (List.mem_map_of_mem mem))
    exact show m.Holds _ _ _ from ⟨fun _ => derived j mem,
      formed _ (List.forall_mem_map.mpr (List.forall_mem_map.mpr derived)),
      m.says_old (statedBy_code _ X M _) (any_code.symm.trans old)⟩
  · exact any_code.symm.trans asked.concludes
end

variable {V : Type} [DecidableEq V] {B₀ : Frame (objects d V)} (X : Places V) (M : Places B₀.Names)
  {A₀ : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop}
  (lines : ∀ j, A₀ j → m.usual (numberOf F ((E.declared.withTests (claims K)).judgment (inKernel E j))) = true)
  (fit : fits d = true) (r : Retraction h V) (given : Replacements E.withSplices r B₀)
include lines fit given

set_option smartUnfolding false in
/-- **What a kernel with a semantics answers holds in its logic.** `A₀` are the lines of the logic, and everything that
the kernel is told follows from them. If the kernel's text answers a sequent of the logic that can be asked, then the
logic derives it from `A₀`. -/
theorem Kernel.answered_with
    {told : Query (table (declared k.judgments) (claims K)) (movedFrame E.withSplices B₀) → Prop}
    (known : ∀ q, told q → E.Follows defs (kernelLines E A₀) q)
    (stated : ∀ q, told q → (∀ h ∈ q.hypotheses, m.old (numberOf F h) = true) ∧
      m.usual (numberOf F q.conclusion) = true)
    {C : GuardedPremises.Interpretation (movedFrame E.withSplices B₀)} (C₀ : GuardedPremises.Interpretation B₀)
    {q : Query (table (declared d.judgments) (claims H)) B₀}
    (answered : Answers (withRules k rules) C told (kernelSequent E q))
    (asked : m.CanBeAsked (codeSequent (A := movedFrame E.withSplices B₀) X M
      (provedNumbers F k.constructors k.judgments) (allProved (kernelSequent E q)))) :
    DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) q := by
  refine (kernel.defines.follows_iff_derived fit r given C₀ q).mp
    (kernel.follows_with suits (B := movedFrame E.withSplices B₀) X M ?_ known stated answered asked)
  rintro _ ⟨j, line, rfl⟩
  exact lines j line
end Answers

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
