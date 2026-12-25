module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInNumbers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelAnswers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.LanguageDef.ValuesOfTrees

/-!
# Judgments about the values of trees

The trees of terms can have values in any set, and the judgments of a page can speak about these values. So one shows
about a kernel what its answers say of the values, and this need not be anything that the logic can say.

The place where a judgment is said is a stage (`SequentValues.Stage`), and at a later stage the values are moved. A
sequent holds if at every stage, for all values of its variables, its judgment holds where its hypotheses hold from
there on (`SequentValues.Holds`). Not every value can stand for a term of every sort (`SequentValues.Fits`). It is asked
that the value of a term fits the sort of the term (`SequentValues.Sorted`), and an inference may use this for its
unknowns. The names of a page can be infinitely many. They get any numbers (`numberedSequent`).

* `SequentValues.Right`: an inference is right if at every stage its conclusion holds where its premises do. This is
  said of the inference in numbers, and it speaks of values only.
* `SequentValues.Explained`: a definition can be used backwards if its premises hold where its conclusion does.
* `SequentValues.EquationsAt`: an equation compares values by a relation that all operations keep.
* `SequentValues.closed_text_of_right`: the sequents that hold are closed under a text whose inferences are right.
* `SequentValues.Suits.definitionsHold`: if the inferences of a logic and the definitions of a page are right, and the
  definitions are explained, then the logic, the laws of equality and the definitions hold in the set of the sequents
  that hold.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT hiding Term
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.TreeValues (consValue)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding hiding Ctx
open Mettapedia.OSLF.Binding.CommonABT (index)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (substitute_node
  lift_zero_eq_renameMany)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms objects)
open ParametricDecode (Declarations)
open SuppliedJudgments
open JudgmentsWithProofs
open FamilyFormation (Reading readings Instances)
open FamilyImports (Embedding)

/-- Whether an inference consists of judgments. -/
def InferenceCode.statesAll (c : InferenceCode) : Bool :=
  (judgmentOf c.conclusion).isSome && c.premises.all fun p =>
    (judgmentOf p.judgment).isSome && p.hypotheses.all fun h => (judgmentOf h).isSome

/-- **Values for the trees of a page, and what the judgments say about them.** -/
structure SequentValues extends TreeValues HeadCode where
  /-- Whether a value can stand for a term of this sort. -/
  Fits : SortCode → Value → Prop
  Stage : Type
  /-- The second stage is later than the first one, and the values are moved there. -/
  Later : Stage → Stage → Move → Prop
  /-- What a judgment says at a stage about the values of its fields. -/
  meaning : Stage → HeadCode → List (Nat × Value) → Prop
  /-- The move that changes nothing. -/
  stay : Move
  /-- The second move after the first one. -/
  andThen : Move → Move → Move
  fits_act (κ : Move) {q : SortCode} {v : Value} : Fits q v → Fits q (act κ v)
  act_stay (v : Value) : act stay v = v
  act_andThen (κ κ' : Move) (v : Value) : act (andThen κ κ') v = act κ' (act κ v)
  later_stay (s : Stage) : Later s s stay
  later_andThen {s s' s'' : Stage} {κ κ' : Move} : Later s s' κ → Later s' s'' κ' → Later s s'' (andThen κ κ')

namespace SequentValues
variable (A : SequentValues)

/-- Values that can stand for the variables of a context. -/
def FitsAll (Γ : List SortCode) (ν : Nat → A.Value) : Prop :=
  ∀ (i : Nat) (q : SortCode), Γ[i]? = some q → A.Fits q (ν i)

/-- **What a tree says at a stage**, for these values of its variables. -/
def Says (s : A.Stage) (ν : Nat → A.Value) : Tree → Prop
  | .idx _ => False
  | .node h fields => A.meaning s h (A.evalFields ν fields)

/-- **The judgment holds from here on.** -/
def Always (s : A.Stage) (ν : Nat → A.Value) (t : Tree) : Prop :=
  ∀ s' κ, A.Later s s' κ → A.Says s' (fun i => A.act κ (ν i)) t

/-- **A sequent holds**: at every stage, for all values of its variables, its judgment holds if its hypotheses hold from
there on. -/
def Holds (q : SequentCode) : Prop :=
  ∀ s ν, A.FitsAll q.context ν → (∀ h ∈ q.hypotheses, A.Always s ν h) → A.Says s ν q.conclusion

variable {A} {s s' : A.Stage} {ν ν' : Nat → A.Value} {κ : A.Move} {t : Tree} {Γ bs : List SortCode}

theorem Always.now (always : A.Always s ν t) : A.Says s ν t := by
  have here := always s A.stay (A.later_stay s)
  rwa [funext fun i => A.act_stay (ν i)] at here

theorem Always.later (always : A.Always s ν t) (after : A.Later s s' κ) :
    A.Always s' (fun i => A.act κ (ν i)) t := fun s'' κ' next => by
  have there := always s'' _ (A.later_andThen after next)
  rwa [funext fun i => A.act_andThen κ κ' (ν i)] at there

theorem FitsAll.moved (κ : A.Move) (fits : A.FitsAll Γ ν) : A.FitsAll Γ fun i => A.act κ (ν i) :=
  fun i q there => A.fits_act κ (fits i q there)

theorem FitsAll.append (first : A.FitsAll bs ν) (rest : A.FitsAll Γ fun i => ν (i + bs.length)) :
    A.FitsAll (bs ++ Γ) ν := by
  intro i q there
  by_cases small : i < bs.length
  · exact first i q ((List.getElem?_append_left small).symm.trans there)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + bs.length := ⟨i - bs.length, by omega⟩
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel] at there
    exact rest j q there

theorem FitsAll.behind (fits : A.FitsAll (bs ++ Γ) ν) : A.FitsAll Γ fun i => ν (i + bs.length) := by
  refine fun i q there => fits _ q ?_
  rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

/-- The values below new variables fit, if the value of a new variable fits their sorts. -/
theorem FitsAll.inside (fits : A.FitsAll Γ ν) : ∀ {bs : List SortCode}, (∀ b ∈ bs, A.Fits b A.newest) →
    A.FitsAll (bs ++ Γ) (A.inside bs.length ν)
  | [], _ => fits
  | b :: _, opens => fun
    | 0, _, there => Option.some.inj there ▸ opens b List.mem_cons_self
    | i + 1, q, there => A.fits_act A.raise
        (FitsAll.inside fits (fun b mem => opens b (List.mem_cons_of_mem _ mem)) i q there)

/-! ## Trees after a substitution -/

theorem says_substitute (σ : Nat → Tree) (ν : Nat → A.Value) {t : Tree} (states : (statedBy t).isSome = true) :
    A.Says s ν (t.substituteMany σ) ↔ A.Says s (fun i => A.eval ν (σ i)) t := by
  match t with
  | .node h fields =>
      rw [substitute_node]
      exact iff_of_eq (congrArg (A.meaning s h) (A.evalFields_substitute σ ν fields))

theorem says_lift (n : Nat) (ν : Nat → A.Value) (t : Tree) :
    A.Says s ν (t.lift 0 n) ↔ A.Says s (fun i => ν (i + n)) t := by
  match t with
  | .idx i =>
      rw [lift_idx]
      exact Iff.rfl
  | .node h fields =>
      refine iff_of_eq (congrArg (A.meaning s h) ((A.evalFields_lift 0 n ν fields).trans ?_))
      exact congrArg (A.evalFields · fields) (funext fun i => by rw [ite_eq_right (Nat.not_lt_zero i)])

theorem always_lift (n : Nat) (ν : Nat → A.Value) (t : Tree) :
    A.Always s ν (t.lift 0 n) ↔ A.Always s (fun i => ν (i + n)) t :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => says_lift n _ t

/-! ## Inferences -/

variable (A) in
/-- **The unknowns of an inference have values for all values of their variables**: a move acts on them by acting on the
values of the variables, and they keep every relation that all operations keep. -/
structure Natural (value : Nat → (Nat → A.Value) → A.Value) : Prop where
  moved (κ : A.Move) (m : Nat) (ν : Nat → A.Value) : A.act κ (value m ν) = value m fun i => A.act κ (ν i)
  related {R : A.Value → A.Value → Prop} (kept : A.Kept R) (m : Nat) {ν ν' : Nat → A.Value} :
    (∀ i, R (ν i) (ν' i)) → R (value m ν) (value m ν')

theorem natural_trees (trees : Nat → Tree) : A.Natural fun m ν => A.eval ν (trees m) where
  moved κ m ν := A.act_eval κ ν (trees m)
  related kept m _ _ related := kept.eval related (trees m)

variable (A) in
/-- **What a judgment of an inference says at a stage**, for these values of its unknowns, behind `depth` new
variables. -/
def SaysOf (sorts : List SortCode) (value : Nat → (Nat → A.Value) → A.Value) (depth : Nat) (s : A.Stage)
    (ν : Nat → A.Value) : SchemeTree → Prop
  | .node (.inl h) fields => A.meaning s (h.subst sorts)
      (A.evalSchemeFields (HeadCode.subst sorts) value depth ν fields)
  | _ => False

variable (A) in
/-- What a judgment of an inference says from here on. -/
def AlwaysOf (sorts : List SortCode) (value : Nat → (Nat → A.Value) → A.Value) (depth : Nat) (s : A.Stage)
    (ν : Nat → A.Value) (t : SchemeTree) : Prop :=
  ∀ s' κ, A.Later s s' κ → A.SaysOf sorts value depth s' (fun i => A.act κ (ν i)) t

/-- Every one of the first statements implies the next ones, and all of them the last one. -/
def Implies : List Prop → Prop → Prop
  | [], q => q
  | p :: ps, q => p → Implies ps q

theorem implies_iff : ∀ {ps : List Prop} {q : Prop}, Implies ps q ↔ ((∀ p ∈ ps, p) → q)
  | [], _ => ⟨fun h _ => h, fun h => h fun _ none => (List.not_mem_nil none).elim⟩
  | p :: ps, _ => by
      refine (imp_congr_right fun _ => implies_iff).trans ⟨fun h all => ?_, fun h first others => ?_⟩
      · exact h (all p List.mem_cons_self) fun r mem => all r (List.mem_cons_of_mem p mem)
      · refine h fun r mem => ?_
        rcases List.mem_cons.mp mem with rfl | mem
        exacts [first, others r mem]

variable (A) in
/-- **What a premise says at a stage**: at every later stage, for all values of its variables, its judgment holds if its
hypotheses hold from there on. -/
def PremiseSays (sorts : List SortCode) (value : Nat → (Nat → A.Value) → A.Value) (s : A.Stage) (ν : Nat → A.Value)
    (p : PremiseCode) : Prop :=
  ∀ s' κ ν', A.Later s s' κ → A.FitsAll (SortCode.substAll sorts p.binders) ν' →
    (∀ i, ν' (i + p.binders.length) = A.act κ (ν i)) →
      Implies (p.hypotheses.map (A.AlwaysOf sorts value p.binders.length s' ν'))
        (A.SaysOf sorts value p.binders.length s' ν' p.judgment)

theorem AlwaysOf.now {sorts : List SortCode} {value : Nat → (Nat → A.Value) → A.Value} {depth : Nat} {t : SchemeTree}
    (always : A.AlwaysOf sorts value depth s ν t) : A.SaysOf sorts value depth s ν t := by
  have here := always s A.stay (A.later_stay s)
  rwa [funext fun i => A.act_stay (ν i)] at here

/-- A premise without variables, at the stage itself. -/
theorem PremiseSays.here {sorts : List SortCode} {value : Nat → (Nat → A.Value) → A.Value}
    {hypotheses : List SchemeTree} {judgment : SchemeTree}
    (premise : A.PremiseSays sorts value s ν ⟨[], hypotheses, judgment⟩) :
    Implies (hypotheses.map (A.AlwaysOf sorts value 0 s ν)) (A.SaysOf sorts value 0 s ν judgment) :=
  premise s A.stay ν (A.later_stay s) (fun _ _ none => nomatch none) fun i => (A.act_stay (ν i)).symm

variable (A) in
/-- **The inference is right**: at every stage, for all values of its unknowns, its conclusion holds if its premises
do. An unknown without variables has a value that fits its sort. -/
def Right (c : InferenceCode) : Prop :=
  ∀ (sorts : List SortCode) (value : Nat → (Nat → A.Value) → A.Value), A.Natural value → ∀ s ν,
    (∀ (m : Nat) q, c.unknowns[m]? = some ([], q) → A.Fits (q.subst sorts) (value m ν)) →
      Implies (c.premises.map (A.PremiseSays sorts value s ν)) (A.SaysOf sorts value 0 s ν c.conclusion)

variable (A) in
/-- **The inference can be used backwards**: at every stage its premises hold if its conclusion holds from there on. The
values `ν` are those of the variables of a premise and, behind them, of the surroundings. -/
def Explained (c : InferenceCode) : Prop :=
  ∀ (sorts : List SortCode) (value : Nat → (Nat → A.Value) → A.Value), A.Natural value → ∀ s, ∀ p ∈ c.premises, ∀ ν,
    A.AlwaysOf sorts value 0 s (fun i => ν (i + p.binders.length)) c.conclusion →
      Implies (p.hypotheses.map (A.AlwaysOf sorts value p.binders.length s ν))
        (A.SaysOf sorts value p.binders.length s ν p.judgment)

/-! ## Instances of inferences -/

section Instances
variable {sorts : List SortCode} {values : List Tree} {depth : Nat}

theorem says_instance {t : SchemeTree} (states : (judgmentOf t).isSome = true) (ν : Nat → A.Value) :
    A.Says s ν (instanceOf sorts values depth t) ↔
      A.SaysOf sorts (fun m ν' => A.eval ν' (values[m]?.getD (.idx 0))) depth s ν t := by
  match t with
  | .node (.inl h) fields =>
      exact iff_of_eq (congrArg (A.meaning s (h.subst sorts)) (A.evalFields_fill _ _ depth ν fields))

theorem always_instance {t : SchemeTree} (states : (judgmentOf t).isSome = true) (ν : Nat → A.Value) :
    A.Always s ν (instanceOf sorts values depth t) ↔
      A.AlwaysOf sorts (fun m ν' => A.eval ν' (values[m]?.getD (.idx 0))) depth s ν t :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => says_instance states _

theorem length_substAll (sorts bs : List SortCode) : (SortCode.substAll sorts bs).length = bs.length := by
  rw [substAll_map, List.length_map]

variable {c : InferenceCode} (states : c.statesAll = true) {hs : List Tree}
include states

/-- **An instance of a right inference holds if its premises do.** -/
theorem Right.holds (right : A.Right c)
    (fits : ∀ ν, A.FitsAll Γ ν → ∀ (m : Nat) q, c.unknowns[m]? = some ([], q) →
      A.Fits (q.subst sorts) (A.eval ν (values[m]?.getD (.idx 0))))
    (premises : ∀ p ∈ c.premises, A.Holds (p.sequent sorts values Γ hs)) :
    A.Holds ⟨Γ, hs, instanceOf sorts values 0 c.conclusion⟩ := by
  intro s ν around given
  obtain ⟨concluded, asked⟩ := Bool.and_eq_true_iff.mp states
  refine (says_instance concluded ν).mpr
    (implies_iff.mp (right sorts _ (natural_trees _) s ν (fits ν around)) fun _ mem => ?_)
  obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨judged, assumed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp asked p inside)
  intro s' κ ν' after first same
  refine implies_iff.mpr fun known => (says_instance judged ν').mp ?_
  refine premises p inside s' ν' (first.append ?_) fun h mem => ?_
  · rw [length_substAll, funext same]
    exact around.moved κ
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
    exact (always_instance (List.all_eq_true.mp assumed h there) ν').mpr (known _ (List.mem_map_of_mem there))
  · obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
    refine (always_lift _ ν' h).mpr ?_
    rw [funext same]
    exact (given h there).later after

/-- **The premises of a definition hold if its conclusion does.** -/
theorem Explained.premises (explained : A.Explained c)
    (holds : A.Holds ⟨Γ, hs, instanceOf sorts values 0 c.conclusion⟩) :
    ∀ p ∈ c.premises, A.Holds (p.sequent sorts values Γ hs) := by
  intro p inside s ν around given
  obtain ⟨concluded, asked⟩ := Bool.and_eq_true_iff.mp states
  obtain ⟨judged, assumed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp asked p inside)
  have before : ∀ h ∈ hs, A.Always s (fun i => ν (i + p.binders.length)) h := fun h there =>
    (always_lift _ ν h).mp (given _ (List.mem_append_right _ (List.mem_map_of_mem there)))
  have behind := FitsAll.behind around
  rw [length_substAll] at behind
  have always : A.AlwaysOf sorts (fun m ν' => A.eval ν' (values[m]?.getD (.idx 0))) 0 s
      (fun i => ν (i + p.binders.length)) c.conclusion := fun s' κ after =>
    (says_instance concluded _).mp (holds s' _ (behind.moved κ) fun h there => (before h there).later after)
  refine (says_instance judged ν).mpr
    (implies_iff.mp (explained sorts _ (natural_trees _) s p inside ν always) fun _ mem => ?_)
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
  exact (always_instance (List.all_eq_true.mp assumed h there) ν).mp
    (given _ (List.mem_append_left _ (List.mem_map_of_mem there)))
end Instances

/-! ## Equations -/

variable (A) in
/-- **The judgment with this number is equality**: it compares values by a relation at each stage that all operations
keep, and that can be shown at a later stage where there is a new variable. -/
structure EquationsAt (place : Nat) where
  same : A.Stage → A.Value → A.Value → Prop
  meaning_iff (s : A.Stage) (sorts : List SortCode) (l r : A.Value) :
    A.meaning s (.judgment place sorts) [(0, l), (0, r)] ↔ same s l r
  refl (s : A.Stage) (v : A.Value) : same s v v
  symm {s : A.Stage} {v w : A.Value} : same s v w → same s w v
  trans {s : A.Stage} {u v w : A.Value} : same s u v → same s v w → same s u w
  kept (s : A.Stage) : A.Kept (same s)
  enter (s : A.Stage) : ∃ s', A.Later s s' A.raise ∧ ∀ v w, same s' v w → same s v w

/-- There is a later stage with `n` new variables. -/
theorem EquationsAt.exists_deeper {place : Nat} (equations : A.EquationsAt place) (s : A.Stage) : ∀ n : Nat,
    ∃ s', (∀ ν t, A.Always s ν t → A.Always s' (fun i => A.inside n ν (i + n)) t) ∧
      ∀ v w, equations.same s' v w → equations.same s v w
  | 0 => ⟨s, fun _ _ always => always, fun _ _ same => same⟩
  | n + 1 => by
      obtain ⟨s', always, back⟩ := equations.exists_deeper s n
      obtain ⟨s'', after, last⟩ := equations.enter s'
      exact ⟨s'', fun ν t known => (always ν t known).later after, fun v w same => back v w (last v w same)⟩

/-! ## Sequents in numbers, where the names get any numbers -/

section Numbered
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {N : Numbers H cs decl tests}
  {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {x : V → Nat} {m : B.Names → Nat}
  {Ω : List (Ty H V)}

variable (N x m) in
/-- **A sequent in numbers**, where the names get the numbers `x` and `m`. -/
def numberedSequent (q : Query (table decl tests) B) : SequentCode :=
  ⟨q.context.map (codeTy N.formers x), q.hypotheses.map (numberedJudgment N x m), numberedJudgment N x m q.conclusion⟩

/-- A judgment after a substitution. -/
theorem numbered_moved {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) :
    numberedJudgment N x m (moved δ j) = (numberedJudgment N x m j).substituteMany fun i =>
      mapHeads (codeHead N x m) (CommonABT.assigned δ i) := by
  refine congrArg (SignatureIndexedABT.Term.node (codeSite N x j.head)) ?_
  exact (congrArg (mapFieldHeads (codeHead N x m)) (CommonABT.lowerArgs_bind δ j.arguments)).trans
    (mapFieldHeads_substitute _ _ _)

/-- A judgment below new variables. -/
theorem numbered_weaken (bs : List (Ty H V))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Ω) :
    numberedJudgment N x m (j.weaken bs) = (numberedJudgment N x m j).lift 0 bs.length := by
  rw [weaken_eq, lift_zero_eq_renameMany, ← SignatureIndexedABT.Term.substituteMany_renaming]
  refine congrArg (SignatureIndexedABT.Term.node (codeSite N x j.head)) ?_
  refine (congrArg (mapFieldHeads (codeHead N x m)) (CommonABT.lowerArgs_rename _
    (fun i => bs.length + i) (fun _ v => (CommonABT.index_weaken bs v).trans (Nat.add_comm _ _)) j.arguments)).trans ?_
  exact mapFieldHeads_substitute _ _ _

/-- A closed judgment has the same tree in every context. -/
theorem numbered_everywhere (Γ : List (Ty H V)) (j : ClosedJudgment (table decl tests) B) :
    numberedJudgment N x m (everywhere Γ j) = numberedJudgment N x m j :=
  congrArg (fun t : RecordedProofs.Tree (table decl tests) B =>
    (.node (codeSite N x t.1) (mapFieldHeads (codeHead N x m) t.2) : Tree)) (tree_everywhere Γ j)

section Instances
variable {W : Type} {Y : Listed W} {G : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
  {L : Listed G.Names} {sorts : List SortCode} {values : List Tree} {σ : W → Ty H V}
  {θ : RecordedProofs.Values (table decl tests) G B Ω σ} (known : SortsAre N.formers Y.number x sorts σ)
  (valuesAre : ∀ n, values[L.number n]? = some (numbered N x m (θ n)))
include known valuesAre

theorem numbered_answer (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) G []) :
    numberedJudgment N x m (answer (rs := table decl tests) σ θ j) =
      instanceOf sorts values 0 (codeScheme N Y.number L.number j) :=
  (congrArg (fun t : RecordedProofs.Tree (table decl tests) B => (.node (codeSite N x t.1)
    (mapFieldHeads (codeHead N x m) t.2) : Tree)) (RecordedProofs.tree_concluded ⟨σ, θ⟩ j)).trans
      (code_treeAt known valuesAre 0 j)

theorem numbered_read (bs : List (Ty H W))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) G (bs ++ [])) :
    numberedJudgment N x m (read (rs := table decl tests) σ θ bs j) =
      instanceOf sorts values bs.length (codeScheme N Y.number L.number j) := by
  have asked := RecordedProofs.tree_asked (rs := table decl tests) ⟨σ, θ⟩ [] ⟨bs, [], j⟩
  have same := congrArg (fun q : Query (table decl tests) B => RecordedProofs.tree q.conclusion)
    (request_read (rs := table decl tests) σ θ [] ⟨bs, [], j⟩)
  exact (congrArg (fun t : RecordedProofs.Tree (table decl tests) B => (.node (codeSite N x t.1)
    (mapFieldHeads (codeHead N x m) t.2) : Tree)) (same.symm.trans asked)).trans
      (code_treeAt known valuesAre bs.length j)

/-- A premise of an instance in numbers. -/
theorem numberedSequent_premise (a : Claim (CollectionSplices.extend cs) (table decl tests) decl G)
    (hs : Facts (table decl tests) B Ω) :
    numberedSequent N x m (premise σ a.hypotheses (plain a.judgment) θ hs) =
      (codePremise N Y L a).sequent sorts values (Ω.map (codeTy N.formers x)) (hs.map (numberedJudgment N x m)) := by
  refine congr (congrArg₂ SequentCode.mk ?_ ?_) ?_
  · change (a.binders.map (Ty.subst σ) ++ Ω).map (codeTy N.formers x) =
      SortCode.substAll sorts (a.binders.map (codeTy N.formers Y.number)) ++ Ω.map (codeTy N.formers x)
    rw [List.map_append, code_binders known]
  · change (a.hypotheses.map (read (rs := table decl tests) σ θ a.binders) ++
        hs.map (·.weaken (a.binders.map (Ty.subst σ)))).map (numberedJudgment N x m) =
      (a.hypotheses.map (codeScheme N Y.number L.number)).map
        (instanceOf sorts values (a.binders.map (codeTy N.formers Y.number)).length) ++
        (hs.map (numberedJudgment N x m)).map (·.lift 0 (a.binders.map (codeTy N.formers Y.number)).length)
    rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map, List.length_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun h _ => numbered_read known valuesAre _ h)
      (List.map_congr_left fun h _ => ?_)
    exact (numbered_weaken _ h).trans (by rw [List.length_map]; rfl)
  · change numberedJudgment N x m (read (rs := table decl tests) σ θ a.binders (plain a.judgment)) =
      instanceOf sorts values (a.binders.map (codeTy N.formers Y.number)).length
        (codeScheme N Y.number L.number (plain a.judgment))
    rw [List.length_map]
    exact numbered_read known valuesAre _ _
end Instances
end Numbered

/-! ## Pages -/

section Pages
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {x : V → Nat} {m : B.Names → Nat}

variable (A N x m) in
/-- **The value of an operation fits the sort of its result.** -/
def Sorted : Prop := ∀ (p : CommonABT.Head (ParameterTerms (CollectionSplices.extend cs) B))
  (fields : List (Nat × A.Value)), A.Fits (codeTy N.formers x p.1) (A.combine (codeHead N x m p) fields)

/-- The sort of a variable stands in the context, at the place of the variable. -/
theorem sort_of_variable {S : Signature} {Q : Type} (sort : S.Srt → Q) : ∀ {Γ : List S.Srt} {a : S.Srt} (v : Var Γ a),
    (Γ.map sort)[index v]? = some (sort a)
  | _, _, .zero => rfl
  | _, _, .succ v => sort_of_variable sort v

section Sorted
variable (sorted : A.Sorted N x m)
include sorted

/-- **The value of a term fits its sort.** -/
theorem fits_eval {Γ : List (Ty H V)} : ∀ {q : Ty H V} (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ q),
    A.FitsAll (Γ.map (codeTy N.formers x)) ν → A.Fits (codeTy N.formers x q) (A.eval ν (numbered N x m t))
  | _, .var v, around => around _ _ (sort_of_variable (S := ParameterTerms (CollectionSplices.extend cs) B) _ v)
  | _, .op o _, _ => sorted ⟨_, o⟩ _

theorem fits_assigned : ∀ {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ), A.FitsAll (Δ.map (codeTy N.formers x)) ν →
    A.FitsAll (Γ.map (codeTy N.formers x)) fun i =>
      A.eval ν (mapHeads (codeHead N x m) (CommonABT.assigned δ i))
  | [], _, _, _ => fun _ _ there => nomatch there
  | _ :: _, _, δ, around => fun
    | 0, _, there => Option.some.inj there ▸ fits_eval sorted (δ _ .zero) around
    | i + 1, q, there => fits_assigned (fun s v => δ s (.succ v)) around i q there
end Sorted

theorem states_judgment {Γ : List (Ty H V)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own (nothing H)) V) B Γ) :
    (statedBy (numberedJudgment N x m j)).isSome = true :=
  match j with
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr e, _⟩, _⟩ => nomatch e

/-- **What is derivable need not be assumed.** -/
theorem holds_cut (sorted : A.Sorted N x m) :
    Cut fun q : Query (table own (nothing H)) B => A.Holds (numberedSequent N x m q) := by
  intro Γ Δ δ hs hs' j derived given s ν around known
  change A.Says s ν (numberedJudgment N x m (moved δ j))
  rw [numbered_moved, says_substitute _ ν (states_judgment j)]
  refine derived s _ (fits_assigned sorted δ around) fun t mem s' κ after => ?_
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
  have holds := given h there s' _ (around.moved κ) fun u inside => (known u inside).later after
  change A.Says s' _ (numberedJudgment N x m (moved δ h)) at holds
  rw [numbered_moved, says_substitute _ _ (states_judgment h)] at holds
  refine cast (congrArg (A.Says s' · _) (funext fun i => ?_)) holds
  exact (A.act_eval κ ν _).symm

variable {K : Page cs own (nothing H)}

/-- **The set of the sequents that hold is closed under the inferences that are right.** -/
theorem closed_of_right (sorted : A.Sorted N x m) {c : K.Site → InferenceCode} (codes : ∀ s, CodeOf N K s (c s))
    (right : ∀ s, (c s).statesAll = true ∧ A.Right (c s)) :
    K.Closed B fun q => A.Holds (numberedSequent N x m q) where
  hypothesis mem _ _ _ known := (known _ (List.mem_map_of_mem mem)).now
  rule s Ω σ θ hs premises _ := by
    obtain ⟨Y, L, same⟩ := codes s
    let sorts := Y.all.map fun w => codeTy N.formers x (σ w)
    let values := L.all.map fun n => numbered N x m (θ n)
    have known : SortsAre N.formers Y.number x sorts σ := fun w => by
      rw [List.getElem?_map, Y.found]
      rfl
    have valuesAre (n) : values[L.number n]? = some (numbered N x m (θ n)) := by
      rw [List.getElem?_map, L.found]
      rfl
    have made := (right s).2.holds (right s).1 (sorts := sorts) (values := values)
      (Γ := Ω.map (codeTy N.formers x)) (hs := hs.map (numberedJudgment N x m))
    rw [← same] at made
    refine cast (congrArg (fun t => A.Holds ⟨_, _, t⟩) (numbered_answer known valuesAre _).symm)
      (made (fun ν around i q unknown => ?_) fun p mem => ?_)
    · obtain ⟨n, there, field⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans unknown)
      have value : values[i]? = some (numbered N x m (θ n)) := by
        rw [List.getElem?_map, there]
        rfl
      obtain ⟨none, rfl⟩ := Prod.ext_iff.mp field
      rw [value]
      refine (codeTy_subst known _).symm ▸ fits_eval sorted (θ n) ?_
      have empty : (((K.frame s).arity n).1.map (·.subst σ) ++ Ω).map (codeTy N.formers x) =
          Ω.map (codeTy N.formers x) := by
        rw [List.map_eq_nil_iff.mp none]
        rfl
      exact cast (congrArg (A.FitsAll · ν) empty.symm) around
    · obtain ⟨a, there, rfl⟩ := List.mem_map.mp mem
      exact numberedSequent_premise known valuesAre a hs ▸ premises a there

/-- What a definition says in numbers can be used on the page. -/
theorem premises_of_codes {s : K.Site} {c : InferenceCode} (code : CodeOf N K s c)
    {P : SequentCode → Prop} (explained : ∀ sorts values Γ hs, P ⟨Γ, hs, instanceOf sorts values 0 c.conclusion⟩ →
      ∀ p ∈ c.premises, P (p.sequent sorts values Γ hs))
    {Ω : List (Ty H V)} (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ) (hs : Facts (table own (nothing H)) B Ω)
    (concluded : P (numberedSequent N x m ⟨Ω, hs, answer (rs := table own (nothing H)) σ θ (K.conclusion s)⟩)) :
    ∀ a ∈ K.asks s, P (numberedSequent N x m (premise σ a.hypotheses (plain a.judgment) θ hs)) := by
  obtain ⟨Y, L, rfl⟩ := code
  have known : SortsAre N.formers Y.number x (Y.all.map fun w => codeTy N.formers x (σ w)) σ := fun w => by
    rw [List.getElem?_map, Y.found]
    rfl
  have valuesAre (n) : (L.all.map fun n => numbered N x m (θ n))[L.number n]? = some (numbered N x m (θ n)) := by
    rw [List.getElem?_map, L.found]
    rfl
  intro a mem
  rw [numberedSequent_premise known valuesAre a hs]
  refine explained _ _ _ _ ?_ _ (List.mem_map_of_mem mem)
  exact cast (congrArg (fun t => P ⟨_, _, t⟩) (numbered_answer known valuesAre _)) concluded
end Pages

/-! ## Logics and definitions -/

section Definitions
variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} {F : FormerPlaces K}
  {E : Embedding h d k} {defs : List (Scheme K ParametricDecode.Rule)} {V : Type} {B : Frame (objects k V)}
  {x : V → Nat} {m : B.Names → Nat}

variable (F k x m A) in
/-- **The sequents of a kernel that hold**, where the names get the numbers `x` and `m`. -/
abbrev HoldsOn (q : Query (table (declared k.judgments) (claims K)) B) : Prop :=
  A.Holds (numberedSequent (provedNumbers F k.constructors k.judgments) x m (allProved q))

section Equality
variable (equations : A.EquationsAt k.judgments.length) {Γ : List (Ty K V)}
  {hs : Facts (table (declared k.judgments) (claims K)) B Γ}

variable (k F x m) in
/-- **An operation can be entered**: a new variable fits the sorts of its binders, or all its values are the same. -/
def EquationsAt.Enters : Prop :=
  ∀ p : CommonABT.Head (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B),
    (∀ s fields fields', equations.same s
      (A.combine (codeHead (provedNumbers F k.constructors k.judgments) x m p) fields)
      (A.combine (codeHead (provedNumbers F k.constructors k.judgments) x m p) fields')) ∨
    ∀ a ∈ (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B).arity p.2, ∀ b ∈ a.1,
      A.Fits (codeTy F x b) A.newest

set_option smartUnfolding false in
/-- An equation in numbers. -/
theorem numbered_equal {q : Ty K V}
    (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B) Γ q) :
    ∃ sorts, numberedJudgment (provedNumbers F k.constructors k.judgments) x m (plain (tested (equal l r))) =
      .node (.judgment k.judgments.length sorts)
        (.cons 0 (numbered (provedNumbers F k.constructors k.judgments) x m l)
          (.cons 0 (numbered (provedNumbers F k.constructors k.judgments) x m r) .nil)) := ⟨_, rfl⟩

/-- What an equation says of the values of its sides. -/
theorem says_equation {q : Ty K V}
    (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B) Γ q) (ν : Nat → A.Value) :
    A.Says s ν (numberedJudgment (provedNumbers F k.constructors k.judgments) x m (plain (tested (equal l r)))) ↔
      equations.same s (A.eval ν (numbered (provedNumbers F k.constructors k.judgments) x m l))
        (A.eval ν (numbered (provedNumbers F k.constructors k.judgments) x m r)) := by
  obtain ⟨sorts, code⟩ := numbered_equal (F := F) (x := x) (m := m) l r
  rw [code]
  exact equations.meaning_iff s _ _ _

set_option smartUnfolding false in
/-- An equation that holds below new variables compares the values below them. -/
theorem same_of_asked {bs : List (Ty K V)} {q : Ty K V}
    (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B) (bs ++ Γ) q)
    (holds : A.HoldsOn k F x m ⟨bs ++ Γ, hs.map (·.weaken bs), tested (equal l r)⟩)
    (opens : ∀ b ∈ bs, A.Fits (codeTy F x b) A.newest) (around : A.FitsAll (Γ.map (codeTy F x)) ν)
    (known : ∀ t ∈ (hs.map plain).map (numberedJudgment (provedNumbers F k.constructors k.judgments) x m),
      A.Always s ν t) :
    equations.same s
      (A.eval (A.inside bs.length ν) (numbered (provedNumbers F k.constructors k.judgments) x m l))
      (A.eval (A.inside bs.length ν) (numbered (provedNumbers F k.constructors k.judgments) x m r)) := by
  obtain ⟨s', always, back⟩ := equations.exists_deeper s bs.length
  have fits := around.inside (bs := bs.map (codeTy F x)) fun q mem => by
    obtain ⟨b, there, rfl⟩ := List.mem_map.mp mem
    exact opens b there
  rw [← List.map_append, List.length_map] at fits
  refine back _ _ ((says_equation equations l r _).mp (holds s' (A.inside bs.length ν) fits fun t mem => ?_))
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, inner, rfl⟩ := List.mem_map.mp inside
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp inner
  refine cast (congrArg (A.Always s' _) (numbered_weaken bs (plain h)).symm) ((always_lift _ _ _).mpr ?_)
  exact always ν _ (known _ (List.mem_map_of_mem (List.mem_map_of_mem there)))

set_option smartUnfolding false in
/-- Equations between the arguments of an operation compare the values of its fields. -/
theorem related_fields (around : A.FitsAll (Γ.map (codeTy F x)) ν)
    (known : ∀ t ∈ (hs.map plain).map (numberedJudgment (provedNumbers F k.constructors k.judgments) x m),
      A.Always s ν t) : ∀ {ps : List (List (Ty K V) × Ty K V)}
    (ts us : Args (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B) ps Γ),
    (∀ a ∈ ps, ∀ b ∈ a.1, A.Fits (codeTy F x b) A.newest) →
    (∀ p ∈ places ts us, A.HoldsOn k F x m ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩) →
      List.Forall₂ (fun v w => v.1 = w.1 ∧ equations.same s v.2 w.2)
        (A.evalFields ν (mapFieldHeads (codeHead (provedNumbers F k.constructors k.judgments) x m)
          (CommonABT.lowerArgs ts)))
        (A.evalFields ν (mapFieldHeads (codeHead (provedNumbers F k.constructors k.judgments) x m)
          (CommonABT.lowerArgs us)))
  | _, .nil, .nil, _, _ => .nil
  | _, .cons t ts, .cons u us, opens, asked =>
      .cons ⟨rfl, same_of_asked equations t u (asked _ List.mem_cons_self) (opens _ List.mem_cons_self) around known⟩
        (related_fields around known ts us (fun a mem => opens a (List.mem_cons_of_mem _ mem))
          fun p mem => asked p (List.mem_cons_of_mem _ mem))

include equations in
set_option smartUnfolding false in
/-- **The sequents that hold have the laws of equality.** -/
theorem equality_holds (enters : equations.Enters k F x m) :
    ((equality (cs := .ofList k.constructors) (B := B)).instances (declared k.judgments)).Holds
      (A.HoldsOn k F x m) := by
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ all s ν around known
  have asked : ∀ p ∈ ps, A.HoldsOn k F x m ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩ := fun p mem =>
    all _ (List.mem_map_of_mem mem)
  have here {q : Ty K V} (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B) Γ q)
      (mem : (⟨[], equal l r⟩ : Σ bs, JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors))
        (claims K) V) B (bs ++ Γ)) ∈ ps) := same_of_asked equations (bs := []) l r (asked _ mem) nofun around known
  cases law with
  | refl t => exact (says_equation equations t t ν).mpr (equations.refl s _)
  | symm l r => exact (says_equation equations r l ν).mpr (equations.symm (here l r List.mem_cons_self))
  | trans l t r =>
      exact (says_equation equations l r ν).mpr (equations.trans (here l t List.mem_cons_self)
        (here t r (List.mem_cons_of_mem _ List.mem_cons_self)))
  | congr o ts us =>
      refine (says_equation equations _ _ ν).mpr ?_
      rcases enters ⟨_, o⟩ with constant | opens
      · exact constant s _ _
      · exact (equations.kept s).combine _ (related_fields equations around known ts us opens asked)
end Equality

set_option smartUnfolding false in
/-- **Lines hold if their judgments hold at every stage.** -/
theorem lines_hold {lines : ClosedJudgment (table (declared k.judgments) (claims K)) B → Prop}
    (told : ∀ j, lines j → ∀ s ν,
      A.Says s ν (numberedJudgment (provedNumbers F k.constructors k.judgments) x m (plain j))) :
    (Lines lines).Holds (A.HoldsOn k F x m) := by
  rintro _ _ @⟨Γ, hs, j, line⟩ _ s ν _ _
  exact cast (congrArg (A.Says s ν) (numbered_everywhere Γ (plain j)).symm) (told j line s ν)

variable (A F E defs) in
/-- **What a logic and definitions have to say of the values**: the inferences of the logic are right, and so are the
definitions, in both directions. -/
structure Suits : Prop where
  logic : ∀ r ∈ found d, (codeLogic F E r).statesAll = true ∧ A.Right (codeLogic F E r)
  defined : ∀ r ∈ found (withRules k defs),
    ((codeProved (d := k) (js := k.judgments) (is := defs) F r).statesAll = true ∧
      A.Right (codeProved (d := k) (js := k.judgments) (is := defs) F r)) ∧
        A.Explained (codeProved (d := k) (js := k.judgments) (is := defs) F r)

set_option smartUnfolding false in
/-- **Then the logic, the laws of equality, the lines and the definitions hold in the set of the sequents that hold.**
-/
theorem Suits.definitionsHold (suits : A.Suits F E defs) {equations : A.EquationsAt k.judgments.length}
    (enters : equations.Enters k F x m) (sorted : A.Sorted (provedNumbers F k.constructors k.judgments) x m)
    (read : (readings d).isOk = true) (defines : (readings (withRules k defs)).isOk = true)
    {lines : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
    (told : ∀ j, lines j → ∀ s ν, A.Says s ν (numberedJudgment (provedNumbers F k.constructors k.judgments) x m
      (plain ((E.declared.withTests (claims K)).judgment j)))) :
    E.DefinitionsHold defs lines (A.HoldsOn k F x m) := by
  let none : LawSchemes (.ofList k.constructors) (claims K) := ⟨Empty, nofun, nofun, nofun, nofun⟩
  have codes (s : (pageOf (withRules k defs)).Site) : CodeOf (provedNumbers F k.constructors k.judgments)
      (pageOf (withRules k defs)).proving s (codeProved (d := k) (js := k.judgments) (is := defs) F s.reading) :=
    ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, codeProved_site F s⟩
  have there (s : (pageOf (withRules k defs)).Site) : s.reading ∈ found (withRules k defs) :=
    (reading_mem (readings_found defines) s.reading).mpr ⟨s, rfl⟩
  have logic : ((E.logic.recording none).within (tests := nothing K) (ts := table (declared k.judgments) (claims K))
      (E.declared.withTests (claims K))).Closed B
        fun q => A.Holds (numberedSequent (provedNumbers F k.constructors k.judgments) x m q) := by
    refine closed_of_right (c := Sum.elim (fun s => codeLogic F E s.reading) (nofun : Empty → _)) sorted ?_ ?_
    · rintro (s | s)
      · exact ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, rfl⟩
      · exact nomatch s
    · rintro (s | s)
      · exact suits.logic _ ((reading_mem (readings_found read) s.reading).mpr ⟨s, rfl⟩)
      · exact nomatch s
  refine Page.definitionsHold_of_proving (X := none) logic
    (closed_of_right sorted codes fun s => (suits.defined _ (there s)).1)
    (fun s _ σ θ hs concluded => premises_of_codes (codes s) (fun _ _ _ _ holds =>
      (suits.defined _ (there s)).2.premises (suits.defined _ (there s)).1.1 holds) σ θ hs concluded)
    (holds_cut sorted) ?_
  refine (Instances.holds_sup _ _ _).mpr ⟨equality_holds equations enters, lines_hold fun j line s ν => ?_⟩
  obtain ⟨i, line, rfl⟩ := line
  exact told i line s ν
end Definitions

/-! ## Texts -/

set_option smartUnfolding false in
/-- **The sequents that hold are closed under a text whose inferences are right.** -/
theorem closed_text_of_right {K : Sorts} {k : Declarations K} {F : FormerPlaces K} {V : Type} {B : Frame (objects k V)}
    {x : V → Nat} {m : B.Names → Nat} (sorted : A.Sorted (provedNumbers F k.constructors k.judgments) x m)
    {rs : List (Reading k)} (read : readings k = .ok rs)
    (right : ∀ c ∈ rs.map (codeProved (d := k) (js := k.judgments) (is := k.rules) F),
      c.statesAll = true ∧ A.Right c) : (pageOf k).Closed B (A.HoldsOn k F x m) :=
  ((pageOf k).closed_proving ..).mp (closed_of_right sorted (codeOfSite F) fun s =>
    right _ (List.mem_map_of_mem ((reading_mem read _).mpr ⟨s, rfl⟩)))

end SequentValues

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
