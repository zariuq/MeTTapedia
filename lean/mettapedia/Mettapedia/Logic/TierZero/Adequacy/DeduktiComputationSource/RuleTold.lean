module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleAnswers
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.WrittenTerms
public import Mettapedia.GSLT.Dedukti.SumRules
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
import all Init.Data.Repr

/-!
# What a file tells about its constants, and the answers about its rewrite rules
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst0)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv RewriteRule RuleTypingLaws RuleForm consAssignment underBinder)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation (Instances)
open FamilyFormation.WrittenOut (T noSorts)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Rules on the page -/

section
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty K U)}

section
variable (τ : Parameter [] → Ty K U)

def ArrowAt (l r : T F Γ expr) : T F Γ rule :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Arrow"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([], expr)] Γ from .cons l (.cons r .nil))
def VariableAt (R : T F (expr :: Γ) rule) : T F Γ rule :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Variable"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([expr], rule)] Γ from .cons R .nil)
def AnnotatedAt (A : T F Γ expr) (R : T F (expr :: Γ) rule) : T F Γ rule :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Annotated"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], rule)] Γ from .cons A (.cons R .nil))
def GuardedAt (t : T F Γ expr) (R : T F (expr :: Γ) rule) : T F Γ rule :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Guarded"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], rule)] Γ from .cons t (.cons R .nil))
def NothingAt : T F Γ fact := .op (.inl ⟨.declared ⟨.inl (operation% "Nothing"), τ⟩, rfl⟩) .nil
def injectiveAt (c : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "injective"), τ⟩, .cons c .nil⟩
def definableAt (c : T F Γ expr) : J F Γ := ⟨⟨.inl (judgment% "definable"), τ⟩, .cons c .nil⟩
def keepsAt (R : T F Γ rule) (S W : T F Γ fact) (Q : T F Γ rule) : J F Γ :=
  ⟨⟨.inl (judgment% "keeps"), τ⟩, .cons R (.cons S (.cons W (.cons Q .nil)))⟩
end

/-- The rule `l --> r`. -/
abbrev Arrow (l r : T F Γ expr) : T F Γ rule := ArrowAt noSorts l r

/-- A rule with a variable. -/
abbrev Variable (R : T F (expr :: Γ) rule) : T F Γ rule := VariableAt noSorts R

/-- A rule with a variable that has a type in the file. -/
abbrev Annotated (A : T F Γ expr) (R : T F (expr :: Γ) rule) : T F Γ rule := AnnotatedAt noSorts A R

/-- A rule with a place `{t}`. -/
abbrev Guarded (t : T F Γ expr) (R : T F (expr :: Γ) rule) : T F Γ rule := GuardedAt noSorts t R

/-- No fact. -/
abbrev Nothing : T F Γ fact := NothingAt noSorts

/-- `injective(c)`: the file declares `c` as injective. -/
abbrev injective (c : T F Γ expr) : J F Γ := injectiveAt noSorts c

/-- `definable(c)`: the file can have rewrite rules for `c`. -/
abbrev definable (c : T F Γ expr) : J F Γ := definableAt noSorts c
end

variable {V : Type}

/-- **A rule whose terms have all their parts, on the page**, where its free variables stand for the expressions `κ`. -/
def ruleAt : {Γ : List (Ty K V)} → Choice Γ → RuleForm → T (names (V := V)) Γ rule
  | _, κ, .arrow p q => Arrow (instanceAt κ p) (instanceAt κ q)
  | _, κ, .variable R => Variable (ruleAt κ.bound R)
  | _, κ, .guarded t R => Guarded (instanceAt κ t) (ruleAt κ.bound R)

/-! ## What a file may tell -/

set_option smartUnfolding false in
/-- **What a file may tell the kernel when it asks about a rewrite rule**, if `static` are the constants that the file
declares as injective. -/
inductive TellsForRules (Θ : Theory) (static : String → Prop) : Instances Judged (names (V := V))
  /-- What a file may tell of the judgments with a claim. -/
  | signature {ps : List (Query Judged (names (V := V)))} {q : Query Judged (names (V := V))} (told : Tells Θ ps q)
      (here : Concerns formers claimed q) : TellsForRules Θ static ps q
  /-- A constant is injective. -/
  | injective {c : String} (declared : static c) {Γ : List (Ty K V)} (hs : Facts Judged (names (V := V)) Γ) :
      TellsForRules Θ static [] ⟨Γ, hs, injective (constant c)⟩
  /-- Something can have rewrite rules. This claims nothing. -/
  | definable {Γ : List (Ty K V)} (hs : Facts Judged (names (V := V)) Γ) (c : T names Γ expr) :
      TellsForRules Θ static [] ⟨Γ, hs, definable c⟩

set_option smartUnfolding false in
/-- **What a file may tell about its rewrite rules can be used at every place.** -/
theorem tellsForRules_stable (Θ : Theory) (static : String → Prop) : (TellsForRules (V := V) Θ static).Stable := by
  intro G D knows holds ps q told given Δ δ hs' known
  have nothing_asked : ∀ p ∈ ([] : List (Query Judged (names (V := V)))), D p := fun _ mem =>
    (List.not_mem_nil mem).elim
  cases told with
  | injective declared hs =>
    exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (by kernel_rfl)) (holds _ _ (.injective declared hs') nothing_asked)
  | definable hs c =>
    exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (by kernel_rfl))
      (holds _ _ (.definable hs' (Mettapedia.OSLF.Binding.bind δ c)) nothing_asked)
  | signature told here =>
    exact tells_stable Θ G (fun q => Concerns formers claimed q → D q)
      ⟨knows.assumed, knows.below, fun known _ => knows.enough known⟩
      (fun ps q told given here => holds ps q (.signature told here) fun p mem =>
        given p mem (tells_asked told here p mem))
      _ _ told (fun p mem Δ δ hs' known _ => given p mem Δ δ hs' known) Δ δ hs' known here

namespace RuleValues

/-! ## Values of expressions -/

section
variable (name : Nat → String) (m : String → Nat)

/-- What an expression of the page stands for. -/
abbrev valueOf {Γ : List (Ty K V)} {s : Ty K V} (ν : Nat → Value) (t : T (names (V := V)) Γ s) : Value :=
  (values name).eval ν (treeOf m t)

/-- The number of a variable below one binder more. -/
theorem index_succ {S : Signature} {Γ : Mettapedia.OSLF.Binding.Ctx S} {s b : S.Srt} (v : Var Γ s) :
    CommonABT.index (S := S) (Var.succ (t := b) v) = CommonABT.index v + 1 := rfl

theorem valueOf_weaken {Γ : List (Ty K V)} {s : Ty K V} (ν : Nat → Value) (t : T (names (V := V)) Γ s) :
    valueOf name m (fresh ν) (weaken (S := ParametricSource.ParameterTerms Terms names) (t := expr) t) =
      (valueOf name m ν t).move Dedukti.raised := by
  have lowered : CommonABT.lower (weaken (S := ParametricSource.ParameterTerms Terms names) (t := expr) t) =
      SignatureIndexedABT.Term.substituteMany (fun i => .idx (i + 1)) (CommonABT.lower t) :=
    (congrArg CommonABT.lower (bind_var_eq_rename (S := ParametricSource.ParameterTerms Terms (names (V := V)))
      (Γ := Γ) (Δ := expr :: Γ) (fun _ v => .succ v) t).symm).trans
      (CommonABT.lower_bind (S := ParametricSource.ParameterTerms Terms (names (V := V)))
        (Γ := Γ) (Δ := expr :: Γ) (fun _ v => .var (.succ v)) (fun i => .idx (i + 1))
        (fun _ v => congrArg SignatureIndexedABT.Term.idx
          (index_succ (S := ParametricSource.ParameterTerms Terms (names (V := V))) v)) t)
  have tree : treeOf m (weaken (S := ParametricSource.ParameterTerms Terms names) (t := expr) t) =
      SignatureIndexedABT.Term.substituteMany (fun i => .idx (i + 1)) (treeOf m t) :=
    (congrArg (SignatureIndexedABT.mapHeads _) lowered).trans (SignatureIndexedABT.mapHeads_substitute _ _ _)
  exact (congrArg ((values name).eval (fresh ν)) tree).trans (((values name).eval_substitute _ _ _).trans
    ((values name).act_eval Dedukti.raised ν (treeOf m t)).symm)

/-- The terms of the expressions that stand for variables, below a binder. -/
theorem valueOf_bound {Γ : List (Ty K V)} (κ : Choice Γ) (ν : Nat → Value) :
    (fun i => (valueOf name m (fresh ν) (κ.bound i)).here.term) =
      underBinder fun i => (valueOf name m ν (κ i)).here.term := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (congrArg (fun v => v.here.term) (valueOf_weaken name m ν (κ i))).trans (Dedukti.inst_raised _)

variable (named : ∀ c, name (m c) = c)
include named

/-- A constant of the page stands for the constant of the file. -/
theorem valueOf_constant (c : String) {Γ : List (Ty K V)} (ν : Nat → Value) :
    (valueOf name m ν (constant (V := V) (Γ := Γ) c)).here.term = .con c := by
  rw [valueOf, treeOf_constant]
  exact congrArg LF.Term.con (named c)

/-- **A term on the page stands for its instance.** -/
theorem valueOf_instanceAt : ∀ (t : LF.Term) {Γ : List (Ty K V)} (κ : Choice Γ) (ν : Nat → Value),
    (valueOf name m ν (instanceAt κ t)).here.term = Dedukti.inst (fun i => (valueOf name m ν (κ i)).here.term) t
  | .var i, _, κ, ν => (Dedukti.inst_var (fun i => (valueOf name m ν (κ i)).here.term) i).symm
  | .con c, _, κ, ν => valueOf_constant name m named c ν
  | .srt s, _, κ, ν => by
      rw [show instanceAt κ (.srt s) = sort (universeOf s) from rfl, valueOf, treeOf_sort]
      cases s <;> rfl
  | .pi A B, _, κ, ν => by
      rw [show instanceAt κ (.pi A B) = Pi (instanceAt κ A) (instanceAt κ.bound B) from rfl, valueOf, treeOf_Pi,
        Dedukti.inst_pi, ← valueOf_instanceAt A κ ν, ← valueOf_bound name m κ ν,
        ← valueOf_instanceAt B κ.bound (fresh ν)]
      rfl
  | .lam A t, _, κ, ν => by
      rw [show instanceAt κ (.lam A t) = Lam (instanceAt κ A) (instanceAt κ.bound t) from rfl, valueOf, treeOf_Lam,
        Dedukti.inst_lam, ← valueOf_instanceAt A κ ν, ← valueOf_bound name m κ ν,
        ← valueOf_instanceAt t κ.bound (fresh ν)]
      rfl
  | .app f a, _, κ, ν => by
      rw [show instanceAt κ (.app f a) = App (instanceAt κ f) (instanceAt κ a) from rfl, valueOf, treeOf_App,
        Dedukti.inst_app, ← valueOf_instanceAt f κ ν, ← valueOf_instanceAt a κ ν]
      rfl

/-- **A rule on the page stands for its instance.** -/
theorem valueOf_ruleAt : ∀ (R : RuleForm) {Γ : List (Ty K V)} (κ : Choice Γ) (ν : Nat → Value),
    (valueOf name m ν (ruleAt κ R)).here.rule = R.inst fun i => (valueOf name m ν (κ i)).here.term
  | .arrow p q, _, κ, ν => by
      rw [RuleForm.inst, ← valueOf_instanceAt name m named p κ ν, ← valueOf_instanceAt name m named q κ ν]
      kernel_rfl
  | .variable R, _, κ, ν => by
      rw [RuleForm.inst, ← valueOf_bound name m κ ν, ← valueOf_ruleAt R κ.bound (fresh ν)]
      kernel_rfl
  | .guarded t R, _, κ, ν => by
      rw [RuleForm.inst, ← valueOf_instanceAt name m named t κ ν, ← valueOf_bound name m κ ν,
        ← valueOf_ruleAt R κ.bound (fresh ν)]
      kernel_rfl
end

/-! ## What a file tells is so -/

section
variable {Θ used : Theory} {static : String → Prop} (L : RuleTypingLaws Θ used static) (s : Stage)
include L

theorem stage_extends : Θ.Extends (s.theory Θ used) := by
  unfold Stage.theory
  cases s.strict
  · exact L.contained
  · exact .refl Θ

end

section
variable [DecidableEq V] {Θ used : Theory} {static : String → Prop} (L : RuleTypingLaws Θ used static)
  (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {name : Nat → String} {m : String → Nat}
  (named : ∀ c, name (m c) = c)
include bodies types named

omit [DecidableEq V] in
set_option smartUnfolding false in
/-- **What a file tells of a signature is so.** -/
theorem told_holds :
    (TellsForRules (V := V) Θ static).Holds ((model L name).HoldsOn kernel formers (fun _ => 0) m) := by
  intro ps q told given
  have larger (s : Stage) : Θ.Extends (s.theory Θ used) := stage_extends L s
  cases told with
  | injective declared hs =>
    intro (s : Stage) (ν : Nat → Value) _ _
    exact ⟨_, declared, congrArg LF.Term.con (named _)⟩
  | definable hs c => exact fun _ _ _ _ => trivial
  | signature told here =>
    cases told with
    | @constant c A found Γ hs κ =>
      intro (s : Stage) (ν : Nat → Value) _ _
      have typed : Typed L s (valueOf name m ν (constant (V := V) (Γ := Γ) c)).here.term
          (valueOf name m ν (instanceAt κ A)).here.term := by
        rw [valueOf_instanceAt name m named, (types _ _ found).inst, valueOf_constant name m named]
        exact fun _ => L.constant s.context found
      exact kernel! typed
    | @definition c t found Γ hs κ =>
      intro (s : Stage) (ν : Nat → Value) _ _
      have same : Same L s (valueOf name m ν (constant (V := V) (Γ := Γ) c)).here.term
          (valueOf name m ν (instanceAt κ t)).here.term := by
        rw [valueOf_instanceAt name m named, (bodies _ _ found).inst, valueOf_constant name m named]
        exact .rel _ _ (.root (.delta ((larger s).body _ _ found)))
      exact kernel! same
    | @rewrite r member Γ hs premises left right κ claims first second =>
      intro (s : Stage) (ν : Nat → Value) around known
      have holds := definitions_hold L name (V := V) (x := fun _ => 0) (m := m)
      have always : ∀ t ∈ (premises.map plain).map (numberedJudgment pageNumbers (fun _ => 0) m),
          (model L name).Always s ν t := by
        intro t mem s' δ later
        obtain ⟨_, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨j, there, rfl⟩ := List.mem_map.mp inside
        exact given _ (List.mem_map_of_mem there) s' _ (around.moved δ) fun t mem => (known t mem).later later
      have one : Same L s (valueOf name m ν left).here.term (valueOf name m ν (instanceAt κ r.lhs)).here.term :=
        kernel! first _ holds s ν around always
      have two : Same L s (valueOf name m ν (instanceAt κ r.rhs)).here.term (valueOf name m ν right).here.term :=
        kernel! second _ holds s ν around always
      rw [valueOf_instanceAt name m named] at one two
      have same : Same L s (valueOf name m ν left).here.term (valueOf name m ν right).here.term :=
        .trans _ _ _ one (.trans _ _ _ (Conv.rule ((larger s).rule _ member) _) two)
      exact kernel! same
    | @sum c declared Γ hs =>
      intro (s : Stage) (ν : Nat → Value) _ _
      have declared : (s.theory Θ used).IsSum c :=
        ⟨(larger s).rule _ declared.commutes, (larger s).rule _ declared.associates⟩
      have sum : IsSum L s (valueOf name m ν (constant (V := V) (Γ := Γ) c)).here.term := by
        rw [valueOf_constant name m named]
        exact ⟨declared.comm, declared.assoc⟩
      exact kernel! sum
    | @unit c u declared Γ hs κ =>
      intro (s : Stage) (ν : Nat → Value) _ _
      have unit : ∀ a, Same L s (.app (.app (valueOf name m ν (constant (V := V) (Γ := Γ) c)).here.term a)
          (valueOf name m ν (instanceAt κ u)).here.term) a := by
        rw [valueOf_instanceAt name m named, Dedukti.Closed.inst declared.closed, valueOf_constant name m named]
        exact Theory.HasUnit.right (theory := s.theory Θ used) ⟨declared.closed, (larger s).rule _ declared.absorbs⟩
      exact kernel! unit
    | claimless nothing => exact absurd here nothing

omit named
set_option smartUnfolding false in
/-- **A rule that the kernel answers keeps the types** of every typing that has the laws. -/
theorem keeps_of_answer {C : GuardedPremises.Interpretation (names (V := V))} {R : T names [] rule} {Q : RuleForm}
    {κ : Choice (V := V) []} (answered : AnswersWith kernel C (TellsForRules Θ static)
      ⟨[], [], keeps R Nothing Nothing (ruleAt κ Q)⟩) :
    ∃ σ, ∀ Δ, Q.Keeps L Δ σ := by
  obtain ⟨m, apart⟩ := exists_numbers
  let name : Nat → String := Function.invFun m
  have named (c) : name (m c) = c := Function.leftInverse_invFun apart c
  have holds := holds_of_answer L name (told_holds L bodies types named) answered
  refine ⟨fun i => (valueOf name m (fun _ => {here := {}}) (κ i)).here.term, fun Δ => ?_⟩
  have keeps : Keeps L ⟨Δ, true⟩
      (valueOf name m (fun _ => {here := {}}) (Nothing (F := names (V := V)) (Γ := []))).here.fact
      (valueOf name m (fun _ => {here := {}}) (ruleAt κ Q)).here.rule :=
    kernel! holds ⟨Δ, true⟩ (fun _ => {here := {}}) nofun fun _ mem => (List.not_mem_nil mem).elim
  have keeps := keeps rfl trivial
  rw [valueOf_ruleAt name m named, RuleForm.keeps_inst] at keeps
  exact cast (congrArg (Q.Keeps L Δ) (funext fun i => Dedukti.inst_self _)) keeps
end

end RuleValues
end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
