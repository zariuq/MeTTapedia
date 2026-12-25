module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesAsVariables
public import Mathlib.Data.Fintype.EquivFin

/-!
# Articles

A page may have a judgment that publishes under a new name (`Page.Publishing`). It is about articles. An article is
empty, or it publishes an entry and goes on with a new name for it, or it only requires that an entry may be published.

A session goes through the declarations of a file one after the other. For each entry `S` it proves `admitted S`. Then
it takes `issued c S` as given, where `c` is a new constant. Lemmas can be proved in between.
`Page.Publishing.Accepts` says that a session accepts these steps. A constant is declared once, and before an entry
mentions it.

* `Page.Publishing.run_derivable`: if the steps are accepted, then the page derives that the article of the file is
  right, from nothing. No line and no hypothesis is left. The article mentions no constant. Every constant that was
  taken as given has become the bound name of the rest of the article (`Page.Publishing.articleOf`).
* `Page.Publishing.exists_run`: let the page have no inference for `checked` but the three for articles
  (`Page.Publishing.Exact`). Then every article that can be derived is the article of steps that a session accepts. So a
  reader that goes through a file declaration by declaration, and takes a new constant for each at once, loses nothing.
* `Page.Publishing.checked_iff`: so an article without constants can be derived exactly when it is the article of an
  accepted run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment instantiateArgs_identity)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs_ofClosed)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities strictAt)
open GuardedPremises (Local Facts Query unit empty supply)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (tree_injective)
open FamilyFormation (Instances DerivesWith)

variable {H : Sorts} {K V : Type}

/-! ## Closed lines -/

section ClosedLines
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {k : K → ClosedSort H}

/-- To read every constant as itself is to substitute, in a judgment too. -/
theorem supply_asConstants {rs : Schemes H Relation} {Γ Δ Ω : List (Ty H V)} (ρ : Local (constants cs k V) Ω Δ)
    (κ : Local (constants cs k V) Γ Δ) (j : JudgmentAt (arities cs rs V) (constants cs k V) Γ) :
    supply asConstants ρ κ j = moved κ j :=
  congrArg (JudgmentAt.mk j.head)
    ((actArgs_ofClosed (ContextualFamily.generator (constants cs k V).arity) ρ κ j.arguments).trans
      (congrArg (bindArgs κ) (instantiateArgs_identity j.arguments)))

/-- A closed judgment, as a line without variables of any kind. -/
abbrev Page.Line.closed (j : ClosedJudgment (table decl tests) (constants (CollectionSplices.extend cs) k Empty)) :
    Page.Line cs decl tests k :=
  ⟨Empty, ⟨[], [], j⟩⟩

/-- Closed lines are cited as they stand. -/
theorem Page.cites_closed (E : CommonLaws cs decl tests) (L : Page cs decl tests)
    (A : List (ClosedJudgment (table decl tests) (constants (CollectionSplices.extend cs) k Empty)))
    (q : Query (table decl tests) (constants (CollectionSplices.extend cs) k Empty)) :
    L.Cites E (A.map Page.Line.closed) q ↔ L.DerivesBy ((E.laws _).instances decl ⊔ Lines (· ∈ A)) q := by
  have same (σ : Empty → Ty H Empty) {Δ : List (Ty H Empty)}
      (δ : Local (constants (CollectionSplices.extend cs) k Empty) [] Δ)
      (j : ClosedJudgment (table decl tests) (constants (CollectionSplices.extend cs) k Empty)) :
      (Page.Line.closed j).at σ δ j = everywhere Δ j := by
    obtain rfl : σ = Ty.param := funext nofun
    exact (moved_closed δ (strictAt Ty.param j)).trans
      (congrArg (everywhere Δ) (tree_injective ((tree_strictAt _ j).trans (withSorts_param _))))
  constructor
  · intro derived
    refine derived.mono L fun {D} further => ?_
    obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ D).mp further
    refine (Instances.holds_sup _ _ D).mpr ⟨laws, ?_⟩
    rintro _ _ @⟨a, line, σ, Δ, δ, hs⟩ -
    obtain ⟨j, there, rfl⟩ := List.mem_map.mp line
    exact cast (congrArg (fun j => D ⟨Δ, hs, j⟩) (same σ δ j).symm)
      (lines _ _ (.line hs there) fun _ none => (List.not_mem_nil none).elim)
  · intro derived
    refine derived.mono L fun {D} further => ?_
    obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ D).mp further
    refine (Instances.holds_sup _ _ D).mpr ⟨laws, ?_⟩
    rintro _ _ @⟨Δ, hs, j, there⟩ -
    exact cast (congrArg (fun j => D ⟨Δ, hs, j⟩) (same Ty.param (empty _) j))
      (lines _ _ (.cite (a := .closed j) (List.mem_map_of_mem there) Ty.param (empty _) hs)
        fun _ none => (List.not_mem_nil none).elim)
end ClosedLines

/-! ## Pages with articles -/

section Articles
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

/-- Terms over constants of the sort `name`. -/
abbrev TermOver (cs : Schemes H Constructor) (K : Type) (name : ClosedSort H) (Γ : List (Ty H Empty))
    (s : ClosedSort H) :=
  Term (ParameterTerms _ (constants (CollectionSplices.extend cs) (fun _ : K => name) Empty)) Γ (s.at Empty)

/-- Judgments over constants of the sort `name`. -/
abbrev JudgmentOver (cs : Schemes H Constructor) (rs : Schemes H Relation) (K : Type) (name : ClosedSort H)
    (Γ : List (Ty H Empty)) :=
  JudgmentAt (arities _ rs Empty) (constants (CollectionSplices.extend cs) (fun _ : K => name) Empty) Γ

/-- Terms for variables, below a new name. -/
abbrev underName {k : K → ClosedSort H} {name : Ty H Empty} {Γ Δ : List (Ty H Empty)}
    (ρ : Local (constants (CollectionSplices.extend cs) k Empty) Γ Δ) :
    Local (constants (CollectionSplices.extend cs) k Empty) Γ (name :: Δ) :=
  (weakenSub [name] ρ :)

/-- Terms for variables, and the new name for itself. -/
abbrev pastName {k : K → ClosedSort H} {name : Ty H Empty} {Γ Δ : List (Ty H Empty)}
    (κ : Local (constants (CollectionSplices.extend cs) k Empty) Γ Δ) :
    Local (constants (CollectionSplices.extend cs) k Empty) (name :: Γ) (name :: Δ) :=
  liftSub κ [name]

/-- **A judgment that publishes under a new name.**

* `stop` is the empty article. `publish S rest` publishes the entry `S`, and `rest` has a new name for it.
  `require S rest` only asks that `S` may be published.
* `checked t` says that the article `t` is right, `admitted S` that the entry `S` may be published, and `issued c S`
  that `c` is the name of `S`.
* These operations and judgments mention no constant. So a reading of the constants goes into their parts.
* The page has the three inferences for `checked`. -/
structure Page.Publishing (L : Page cs decl tests) (K : Type) where
  name : ClosedSort H
  entry : ClosedSort H
  article : ClosedSort H
  stop : ∀ {Γ}, TermOver cs K name Γ article
  publish : ∀ {Γ}, TermOver cs K name Γ entry → TermOver cs K name (name.at Empty :: Γ) article →
    TermOver cs K name Γ article
  require : ∀ {Γ}, TermOver cs K name Γ entry → TermOver cs K name Γ article → TermOver cs K name Γ article
  admitted : TermOver cs K name [] entry → JudgmentOver cs (table decl tests) K name []
  issued : ∀ {Γ}, TermOver cs K name Γ name → TermOver cs K name Γ entry → JudgmentOver cs (table decl tests) K name Γ
  checked : ∀ {Γ}, TermOver cs K name Γ article → JudgmentOver cs (table decl tests) K name Γ
  stop_read : ∀ {Γ Δ Ω} (η : OpenAssignment _ (constants _ (fun _ : K => name) Empty).arity Ω) (ρ : Local _ Ω Δ)
    (κ : Local _ Γ Δ), act η ρ κ stop = stop
  publish_read : ∀ {Γ Δ Ω} (η : OpenAssignment _ (constants _ (fun _ : K => name) Empty).arity Ω) (ρ : Local _ Ω Δ)
    (κ : Local _ Γ Δ) S rest, act η ρ κ (publish S rest) =
      publish (act η ρ κ S) (act η (underName ρ) (pastName κ) rest)
  require_read : ∀ {Γ Δ Ω} (η : OpenAssignment _ (constants _ (fun _ : K => name) Empty).arity Ω) (ρ : Local _ Ω Δ)
    (κ : Local _ Γ Δ) S rest, act η ρ κ (require S rest) = require (act η ρ κ S) (act η ρ κ rest)
  issued_read : ∀ {Γ Δ Ω} (η : OpenAssignment _ (constants _ (fun _ : K => name) Empty).arity Ω) (ρ : Local _ Ω Δ)
    (κ : Local _ Γ Δ) c S, supply η ρ κ (issued c S) = issued (act η ρ κ c) (act η ρ κ S)
  checked_read : ∀ {Γ Δ Ω} (η : OpenAssignment _ (constants _ (fun _ : K => name) Empty).arity Ω) (ρ : Local _ Ω Δ)
    (κ : Local _ Γ Δ) t, supply η ρ κ (checked t) = checked (act η ρ κ t)
  stops : ∀ {D}, L.Closed _ D → D ⟨[], [], checked stop⟩
  publishes : ∀ {D}, L.Closed _ D → ∀ S rest, D ⟨[], [], admitted S⟩ →
    D ⟨[name.at Empty], [issued (.var .zero) (weaken S)], checked rest⟩ → D ⟨[], [], checked (publish S rest)⟩
  requires : ∀ {D}, L.Closed _ D → ∀ S rest, D ⟨[], [], admitted S⟩ → D ⟨[], [], checked rest⟩ →
    D ⟨[], [], checked (require S rest)⟩

namespace Page.Publishing
variable (E : CommonLaws cs decl tests) {L : Page cs decl tests} (P : L.Publishing K)

/-- An entry: a closed term over the constants of the session. -/
abbrev Entry := TermOver cs K P.name [] P.entry

/-- **A step of a session for a file.** `lemma a` enters the lemma `a`. `publish c S` proves that the entry `S` is
admitted, and then takes `issued c S` for the constant `c`. `require S` only proves that `S` is admitted. -/
inductive Step
  | «lemma» (a : Page.Line cs decl tests fun _ : K => P.name)
  | publish (c : K) (S : P.Entry)
  | require (S : P.Entry)

/-- What is said of the entries with their constants. -/
def facts (published : List (K × P.Entry)) : List (JudgmentOver cs (table decl tests) K P.name []) :=
  published.map fun e => P.issued (constant e.1) e.2

variable [DecidableEq K]

/-- **The article of a file.** The constant under which an entry was published is the bound name of the rest. -/
def articleOf : List P.Step → TermOver cs K P.name [] P.article
  | [] => P.stop
  | .lemma _ :: rest => articleOf rest
  | .publish c S :: rest => P.publish S (termIn (asVariable c) (articleOf rest))
  | .require S :: rest => P.require S (articleOf rest)

/-- The closed term `t` mentions no constants but those in `past`. -/
def Over (past : List K) {s : ClosedSort H} (t : TermOver cs K P.name [] s) : Prop := ∀ c, c ∉ past → New c t

/-- **A session accepts the steps of a file.** `past` are the constants so far, and `known` are the lines that can be
cited. A constant is declared once, and before it is mentioned in an entry. -/
def Accepts : List K → List (Page.Line cs decl tests fun _ : K => P.name) → List P.Step → Prop
  | _, _, [] => True
  | past, known, .lemma a :: rest => L.Cites E known a.sequent ∧ Accepts past (a :: known) rest
  | past, known, .publish c S :: rest => (c ∉ past ∧ P.Over past S) ∧
      L.Cites (V := Empty) E known ⟨[], [], P.admitted S⟩ ∧
        Accepts (c :: past) (.closed (P.issued (constant c) S) :: known) rest
  | past, known, .require S :: rest => P.Over past S ∧
      L.Cites (V := Empty) E known ⟨[], [], P.admitted S⟩ ∧ Accepts past known rest

/-! ## Constants in articles -/

section Constants
variable {P} {c d : K}

theorem new_stop : New c P.stop := by
  refine (P.stop_read _ _ _).trans (Eq.trans ?_ (weaken_eq_act (unit _) P.stop).symm)
  exact (P.stop_read _ _ _).symm

theorem new_require {S : P.Entry} {rest : TermOver cs K P.name [] P.article} (first : New c S) (second : New c rest) :
    New c (P.require S rest) := by
  refine (P.require_read _ _ _ S rest).trans (Eq.trans ?_ (weaken_eq_act (unit _) _).symm)
  refine Eq.trans ?_ (P.require_read _ _ _ S rest).symm
  exact congrArg₂ P.require (first.trans (weaken_eq_act _ S)) (second.trans (weaken_eq_act _ rest))

/-- The constant that becomes the bound name is no longer mentioned. -/
theorem new_publish {S : P.Entry} {rest : TermOver cs K P.name [] P.article} (first : New d S)
    (second : d ≠ c → New d rest) : New d (P.publish S (termIn (asVariable c) rest)) := by
  refine (P.publish_read _ _ _ S _).trans (Eq.trans ?_ (weaken_eq_act (unit _) _).symm)
  refine Eq.trans ?_ (P.publish_read _ _ _ S _).symm
  refine congrArg₂ P.publish (first.trans (weaken_eq_act _ S)) ?_
  refine (act_termIn _ _ _ _ rest).trans (Eq.trans ?_ (act_termIn _ _ _ _ rest).symm)
  have same (c' : K) (h : c' = c ∨ c' ≠ d) :
      act (asVariable d) (underName (unit _)) (pastName (empty _))
          (asVariable (cs := CollectionSplices.extend cs) (k := fun _ => P.name) (V := Empty) c c') =
        act asConstants (underName (unit _)) (pastName fun _ v => .var (.succ v))
          (asVariable (cs := CollectionSplices.extend cs) (k := fun _ => P.name) (V := Empty) c c') := by
    by_cases one : c' = c
    · subst one
      rw [asVariable_self]
      rfl
    · rw [asVariable_other one, act_constant, act_constant, asVariable_other (h.resolve_left one)]
  by_cases one : d = c
  · exact congrArg (fun η => termIn η rest) (funext fun c' => same c' (by
      by_cases two : c' = c
      · exact .inl two
      · exact .inr (one ▸ two)))
  · exact (second one).read_eq fun c' other => same c' (.inr other)
end Constants

/-! ## The theorem -/

variable {P}

/-- What is said of an entry does not change when a constant that is not in it becomes a variable. -/
theorem issued_everywhere {c c' : K} {S : P.Entry} (other : c' ≠ c) (new : New c S) :
    readIn (asVariable c) (P.issued (constant c') S) = everywhere _ (P.issued (constant c') S) := by
  let κ : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty) [] [P.name.at Empty] :=
    fun _ v => .var (.succ v)
  refine (P.issued_read _ _ _ _ S).trans (Eq.trans ?_ (moved_closed κ _))
  refine Eq.trans ?_ (supply_asConstants (unit _) κ _)
  refine Eq.trans (congrArg₂ P.issued ?_ (new.trans (weaken_eq_act (unit _) S))) (P.issued_read _ _ κ _ S).symm
  rw [act_constant, act_constant, asVariable_other other]

variable {E}

/-- The induction: the steps that are left give an article that mentions the constants so far only, and that is right
if one may use what was said of the entries so far. -/
theorem accepted : ∀ {steps : List P.Step} {past : List K} {known : List (Page.Line cs decl tests fun _ : K => P.name)}
    {published : List (K × P.Entry)}, (∀ e ∈ published, e.1 ∈ past ∧ P.Over past e.2) →
      (∀ a ∈ known, L.Cites E ((P.facts published).map .closed) a.sequent) → P.Accepts E past known steps →
        P.Over past (P.articleOf steps) ∧
          L.Cites E ((P.facts published).map .closed) ⟨[], [], P.checked (P.articleOf steps)⟩
  | [], _, _, _, _, _, _ => ⟨fun _ _ => new_stop, P.stops L.derivesBy_closed⟩
  | .lemma a :: rest, past, known, published, named, derivable, ⟨first, others⟩ =>
      accepted (steps := rest) named
        (List.forall_mem_cons.mpr ⟨L.cites_trans E derivable first, derivable⟩) others
  | .require S :: rest, past, known, published, named, derivable, ⟨old, first, others⟩ => by
      obtain ⟨closed, right⟩ := accepted (steps := rest) named derivable others
      exact ⟨fun c fresh => new_require (old c fresh) (closed c fresh),
        P.requires L.derivesBy_closed S _ (L.cites_trans E derivable first) right⟩
  | .publish c S :: rest, past, known, published, named, derivable, ⟨⟨fresh, old⟩, first, others⟩ => by
      have more {s : ClosedSort H} {t : TermOver cs K P.name [] s} (h : P.Over past t) : P.Over (c :: past) t :=
        fun d out => h d fun inside => out (List.mem_cons_of_mem _ inside)
      obtain ⟨closed, right⟩ := accepted (steps := rest) (published := (c, S) :: published)
        (List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self, more old⟩,
          fun e mem => ⟨List.mem_cons_of_mem _ (named e mem).1, more (named e mem).2⟩⟩)
        (List.forall_mem_cons.mpr ⟨L.cites_line E List.mem_cons_self,
          fun a mem => L.cites_mono E (fun _ => List.mem_cons_of_mem _) (derivable a mem)⟩) others
      refine ⟨fun d out => new_publish (old d out) fun other => closed d fun inside =>
        (List.mem_cons.mp inside).elim other out, ?_⟩
      refine P.publishes L.derivesBy_closed S _ (L.cites_trans E derivable first) ?_
      refine (L.cites_closed E _ _).mpr ?_
      have variable_ := L.derivesBy_newConstant E c (A := (· ∈ P.facts published)) [P.issued (constant c) S]
        (fun a line => by
          obtain ⟨e, there, rfl⟩ := List.mem_map.mp line
          exact issued_everywhere (fun same => fresh (same ▸ (named e there).1)) ((named e there).2 c fresh))
        (((L.cites_closed E _ _).mp right).mono L fun {D} further => by
          obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ D).mp further
          refine (Instances.holds_sup _ _ D).mpr ⟨laws, ?_⟩
          rintro _ _ @⟨Δ, hs, j, there⟩ -
          exact lines _ _ (.line hs ((List.mem_cons.mp there).elim (fun same => .inr (List.mem_singleton.mpr same))
            .inl)) fun _ none => (List.not_mem_nil none).elim)
      refine cast (congrArg₂ (fun h j => L.DerivesBy _ ⟨[P.name.at Empty], [h], j⟩) ?_ (P.checked_read _ _ _ _))
        variable_
      refine (P.issued_read _ _ _ _ S).trans (congrArg₂ P.issued ?_ (old c fresh))
      rw [act_constant, asVariable_self]
      exact bind_id _

/-- **A run is an article.** If a session accepts the steps of a file, then the article of the file mentions no
constant, and the page derives that it is right, from nothing: no line and no hypothesis is left. -/
theorem run_derivable (C : GuardedPremises.Interpretation (constants _ (fun _ : K => P.name) Empty))
    {steps : List P.Step} (accepts : P.Accepts E [] [] steps) : (∀ c, New c (P.articleOf steps)) ∧
      DerivesWith L.logic _ C ((E.laws _).instances decl) ⟨[], [], P.checked (P.articleOf steps)⟩ := by
  obtain ⟨closed, right⟩ := accepted (published := []) (fun _ none => (List.not_mem_nil none).elim)
    (fun _ none => (List.not_mem_nil none).elim) accepts
  exact ⟨fun c => closed c List.not_mem_nil, (Page.Session.start.derives_iff C _).mp right⟩
end Page.Publishing
end Articles

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

/-! ## The size of a term -/

namespace Mettapedia.OSLF.Binding
variable {S : Signature}

mutual
/-- The number of arguments in a term. A variable has none, and neither has a name without arguments. -/
def Term.size : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Nat
  | _, _, .var _ => 0
  | _, _, .op _ args => args.size

@[inherit_doc Term.size]
def Args.size : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → Nat
  | _, _, .nil => 0
  | _, _, .cons t rest => t.size + rest.size + 1
end

mutual
theorem Term.size_rename : ∀ {Γ Δ : Ctx S} {s : S.Srt} (ρ : Ren S Γ Δ) (t : Term S Γ s), (rename ρ t).size = t.size
  | _, _, _, _, .var _ => rfl
  | _, _, _, ρ, .op _ args => by simp only [rename, Term.size, Args.size_rename ρ args]

theorem Args.size_rename : ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) (args : Args S as Γ),
    (renameArgs ρ args).size = args.size
  | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .cons t rest => by simp only [renameArgs, Args.size, Term.size_rename _ t, Args.size_rename ρ rest]
end

theorem size_liftSub {Γ Δ : Ctx S} {κ : Sub S Γ Δ} (small : ∀ s v, (κ s v).size = 0) :
    ∀ (bs : List S.Srt) (s : S.Srt) (v : Var (bs ++ Γ) s), (liftSub κ bs s v).size = 0
  | [], s, v => small s v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ v => (Term.size_rename _ _).trans (size_liftSub small bs s v)

mutual
/-- Terms without arguments for the variables do not change the size. -/
theorem Term.size_bind : ∀ {Γ Δ : Ctx S} {s : S.Srt} {κ : Sub S Γ Δ} (_ : ∀ s v, (κ s v).size = 0) (t : Term S Γ s),
    (bind κ t).size = t.size
  | _, _, _, _, small, .var v => small _ v
  | _, _, _, _, small, .op _ args => by simp only [bind, Term.size, Args.size_bind small args]

theorem Args.size_bind : ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} {κ : Sub S Γ Δ}
    (_ : ∀ s v, (κ s v).size = 0) (args : Args S as Γ), (bindArgs κ args).size = args.size
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, small, .cons (bs := bs) t rest => by
    simp only [bindArgs, Args.size, Term.size_bind (size_liftSub small bs) t, Args.size_bind small rest]
end
end Mettapedia.OSLF.Binding

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act act_bind bind_act)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Local Facts Query unit empty supply)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith)

variable {H : Sorts} {K : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {L : Page cs decl tests}

/-- A term for the only variable of a context. -/
abbrev onlyName {k : K → ClosedSort H} {name : Ty H Empty} {Δ : List (Ty H Empty)}
    (x : Term (ParameterTerms _ (constants (CollectionSplices.extend cs) k Empty)) Δ name) :
    Local (constants (CollectionSplices.extend cs) k Empty) [name] Δ :=
  fun | _, .zero => x

namespace Page.Publishing
variable (P : L.Publishing K)

/-! ## A page with no other inference for articles -/

/-- An article that is right is empty, or its first entry is admitted and the rest is right. -/
def Unfolds (D : Query (table decl tests) (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty) → Prop)
    (t : TermOver cs K P.name [] P.article) : Prop :=
  t = P.stop ∨
  (∃ S rest, t = P.publish S rest ∧ D ⟨[], [], P.admitted S⟩ ∧
    D ⟨[P.name.at Empty], [P.issued (.var .zero) (weaken S)], P.checked rest⟩) ∨
  ∃ S rest, t = P.require S rest ∧ D ⟨[], [], P.admitted S⟩ ∧ D ⟨[], [], P.checked rest⟩

/-- **The page has no other inference for `checked`** (`unfolds`), and an article determines its parts. -/
structure Exact : Prop where
  publish_injective : ∀ {Γ} {S S' : TermOver cs K P.name Γ P.entry} {rest rest'},
    P.publish S rest = P.publish S' rest' → S = S' ∧ rest = rest'
  require_injective : ∀ {Γ} {S S' : TermOver cs K P.name Γ P.entry} {rest rest'},
    P.require S rest = P.require S' rest' → S = S' ∧ rest = rest'
  publish_size : ∀ (S : P.Entry) rest, rest.size < (P.publish S rest).size
  require_size : ∀ (S : P.Entry) rest, rest.size < (P.require S rest).size
  declared : ∀ t : TermOver cs K P.name [] P.article, (P.checked t).head.index.isLeft = true
  issued_ne : ∀ (c : TermOver cs K P.name [] P.name) S t, P.issued c S ≠ P.checked t
  unfolds : ∀ {D}, L.Closed _ D → L.Closed _ fun q => D q ∧ ∀ t, q = ⟨[], [], P.checked t⟩ → P.Unfolds D t

variable {P} {E : CommonLaws cs decl tests}

/-- A closed judgment, asked for without variables and hypotheses, is itself. -/
theorem everywhere_eq {V : Type} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)} {Δ : List (Ty H V)}
    {hs : Facts rs B Δ} {j k : ClosedJudgment rs B} (same : (⟨Δ, hs, everywhere Δ j⟩ : Query rs B) = ⟨[], [], k⟩) :
    j = k := by
  cases same
  exact ((moved_closed (unit _) j).symm.trans (moved_unit j)).symm

/-- **What can be derived about an article**, where only lines about names are known: it is empty, or its first entry is
admitted and the rest is right. -/
theorem Exact.unfold (exact : P.Exact) {published : List (K × P.Entry)} {t : TermOver cs K P.name [] P.article}
    (derived : L.Cites E ((P.facts published).map .closed) ⟨[], [], P.checked t⟩) :
    P.Unfolds (L.Cites E ((P.facts published).map .closed)) t := by
  have same : L.Cites (V := Empty) E ((P.facts published).map .closed) =
      L.DerivesBy ((E.laws _).instances decl ⊔ Lines (· ∈ P.facts published)) :=
    funext fun q => propext (L.cites_closed E _ q)
  rw [same] at derived ⊢
  refine (derived (fun q => _ ∧ ∀ t, q = ⟨[], [], P.checked t⟩ → P.Unfolds _ t)
    (exact.unfolds L.derivesBy_closed) ((Instances.holds_sup _ _ _).mpr ⟨?_, ?_⟩)).2 t rfl
  · rintro ps _ ⟨hs, law⟩ all
    refine ⟨L.derivesBy_holds _ _ (.inl (.mk hs law)) fun p mem => (all p mem).1, fun t same => ?_⟩
    have declared := exact.declared t
    rw [← congrArg (fun q => q.conclusion.head.index) same] at declared
    contradiction
  · rintro ps _ ⟨hs, there⟩ all
    refine ⟨L.derivesBy_holds _ _ (.inr (.line hs there)) fun p mem => (all p mem).1, fun t same => ?_⟩
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp there
    exact (exact.issued_ne (constant e.1) e.2 t (everywhere_eq same)).elim

/-! ## Constants in the parts of an article -/

section Constants
variable [DecidableEq K] {c d : K} {S : P.Entry}

/-- What is published mentions no constant that the article does not mention. The same holds for the rest, where the
constant can be read as any name `x`. -/
theorem Exact.new_parts (exact : P.Exact) {rest : TermOver cs K P.name [P.name.at Empty] P.article}
    (new : New c (P.publish S rest)) : New c S ∧ ∀ x : TermOver cs K P.name [P.name.at Empty] P.name,
      act (asVariable c) (unit _) (onlyName x) rest = bind (onlyName x) rest := by
  obtain ⟨first, second⟩ := exact.publish_injective ((P.publish_read _ _ _ S rest).symm.trans
    (new.trans ((weaken_eq_act (unit _) _).trans (P.publish_read _ _ _ S rest))))
  refine ⟨first.trans (weaken_eq_act _ S).symm, fun x => ?_⟩
  let μ : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty)
      [P.name.at Empty, P.name.at Empty] [P.name.at Empty] := fun | _, .zero => x | _, .succ v => .var v
  have outer : (fun s v => bind μ (underName (name := P.name.at Empty) (unit _) s v)) =
      (unit _ : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty) [P.name.at Empty] _) := rfl
  have inner {κ : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty) [] [P.name.at Empty]} :
      (fun s v => bind μ (pastName κ s v)) = onlyName x :=
    funext fun s => funext fun | .zero => rfl | .succ v => nomatch v
  have known := ((bind_act (asVariable c) _ _ μ rest).trans
    (congrArg₂ (fun ρ κ => act (asVariable c) ρ κ rest) outer inner)).symm.trans ((congrArg (bind μ) second).trans
      ((bind_act asConstants _ _ μ rest).trans (congrArg₂ (fun ρ κ => act asConstants ρ κ rest) outer inner)))
  exact known.trans (act_asConstants _ _ rest)

/-- The rest of an article with a constant for the new name mentions no further constant. -/
theorem Exact.new_rest (exact : P.Exact) {rest : TermOver cs K P.name [P.name.at Empty] P.article}
    (new : New d (P.publish S rest)) (other : c ≠ d) : New d (bind (onlyName (constant c)) rest) := by
  refine (act_bind _ _ _ _ rest).trans ?_
  refine Eq.trans (congrArg (fun κ => act (asVariable d) (unit _) κ rest)
    (funext fun s => funext fun | .zero => ?_)) (((exact.new_parts new).2 (constant c)).trans ?_)
  · exact (act_constant _ _ _ c).trans ((bind_id _).trans (asVariable_other other))
  · have same : (fun s v => rename (fun _ v => .succ v) (onlyName (constant c) s v)) =
        (onlyName (constant c) : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty)
          [P.name.at Empty] [P.name.at Empty]) := funext fun s => funext fun | .zero => rfl
    exact same ▸ (rename_bind (onlyName (constant c)) (fun _ v => .succ v) rest).symm

/-- To give the new name a constant and to read this constant as the new name again changes nothing. -/
theorem Exact.back (exact : P.Exact) {rest : TermOver cs K P.name [P.name.at Empty] P.article}
    (new : New c (P.publish S rest)) : termIn (asVariable c) (bind (onlyName (constant c)) rest) = rest := by
  refine (act_bind _ _ _ _ rest).trans ?_
  refine Eq.trans (congrArg (fun κ => act (asVariable c) (unit _) κ rest)
    (funext fun s => funext fun | .zero => ?_)) (((exact.new_parts new).2 (.var .zero)).trans ?_)
  · exact (act_constant _ _ _ c).trans ((bind_id _).trans (asVariable_self c))
  · have same : (onlyName (.var .zero) : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty)
        [P.name.at Empty] [P.name.at Empty]) = unit _ := funext fun s => funext fun | .zero => rfl
    exact same ▸ bind_id rest
end Constants

/-! ## The theorem -/

variable [DecidableEq K]

/-- The induction, over the size of what is left of the article. -/
theorem exists_steps (exact : P.Exact) (another : ∀ past : List K, ∃ c, c ∉ past) (n : Nat) :
    ∀ {t : TermOver cs K P.name [] P.article} {past : List K} {published : List (K × P.Entry)}, t.size = n →
      P.Over past t → L.Cites E ((P.facts published).map .closed) ⟨[], [], P.checked t⟩ →
        ∃ steps, P.articleOf steps = t ∧ P.Accepts E past ((P.facts published).map .closed) steps := by
  induction n using Nat.strong_induction_on with
  | _ n smaller =>
  intro t past published size old derived
  rcases exact.unfold derived with rfl | ⟨S, rest, rfl, first, right⟩ | ⟨S, rest, rfl, first, right⟩
  · exact ⟨[], rfl, trivial⟩
  · obtain ⟨c, fresh⟩ := another past
    let κ : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty) [P.name.at Empty] [] :=
      onlyName (constant c)
    have small : ∀ s v, (κ s v).size = 0 := fun _ => fun | .zero => rfl
    have line : moved κ (P.issued (.var .zero) (weaken S)) = P.issued (constant c) S := by
      refine (supply_asConstants (unit _) κ _).symm.trans ((P.issued_read _ _ κ _ _).trans ?_)
      refine congrArg (P.issued _) ((act_asConstants _ κ _).trans ((bind_rename _ κ S).trans ?_))
      exact (congrArg (bind · S) (funext fun _ => funext fun v => nomatch v)).trans (bind_id S)
    have closed : L.Cites E ((P.facts ((c, S) :: published)).map .closed) ⟨[], [], P.checked (bind κ rest)⟩ := by
      have cut := L.derivesBy_cut (Page.cites_stable E) κ (hs' := [])
        (L.cites_mono E (A := (P.facts ((c, S) :: published)).map .closed) (fun _ => List.mem_cons_of_mem _) right)
        fun h mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact line ▸ L.cites_line E (a := .closed (P.issued (constant c) S)) List.mem_cons_self
      exact cast (congrArg (fun j => L.Cites E _ ⟨[], [], j⟩) ((supply_asConstants (unit _) κ _).symm.trans
        ((P.checked_read _ _ κ _).trans (congrArg P.checked (act_asConstants _ κ _))))) cut
    obtain ⟨steps, article, accepts⟩ := smaller _
      (size ▸ (Term.size_bind small rest).trans_lt (exact.publish_size S rest)) rfl (past := c :: past)
      (fun d out => exact.new_rest (old d fun inside => out (List.mem_cons_of_mem _ inside))
        fun same => out (same ▸ List.mem_cons_self)) closed
    refine ⟨.publish c S :: steps, ?_, ⟨fresh, fun d out => (exact.new_parts (old d out)).1⟩, first, accepts⟩
    exact congrArg (P.publish S) ((congrArg (termIn (asVariable c)) article).trans (exact.back (old c fresh)))
  · have parts (c : K) (out : c ∉ past) : New c S ∧ New c rest := by
      obtain ⟨one, two⟩ := exact.require_injective ((P.require_read _ _ _ S rest).symm.trans
        ((old c out).trans ((weaken_eq_act (unit _) _).trans (P.require_read _ _ _ S rest))))
      exact ⟨one.trans (weaken_eq_act _ S).symm, two.trans (weaken_eq_act _ rest).symm⟩
    obtain ⟨steps, article, accepts⟩ := smaller _ (size ▸ exact.require_size S rest) rfl
      (fun c out => (parts c out).2) right
    exact ⟨.require S :: steps, congrArg (P.require S) article, fun c out => (parts c out).1, first, accepts⟩

/-- **An article that can be derived is an accepted run.** There have to be enough constants. -/
theorem exists_run [Infinite K] (exact : P.Exact)
    (C : GuardedPremises.Interpretation (constants _ (fun _ : K => P.name) Empty))
    {t : TermOver cs K P.name [] P.article} (closed : ∀ c, New c t)
    (derived : DerivesWith L.logic _ C ((E.laws _).instances decl) ⟨[], [], P.checked t⟩) :
    ∃ steps, P.articleOf steps = t ∧ P.Accepts E [] [] steps := by
  refine exists_steps (published := []) exact (fun past => ?_) _ rfl (fun c _ => closed c)
    ((Page.Session.start.derives_iff C _).mpr derived)
  obtain ⟨c, fresh⟩ := Infinite.exists_notMem_finset past.toFinset
  exact ⟨c, fun mem => fresh (List.mem_toFinset.mpr mem)⟩

/-- **To derive an article and to go through it step by step is the same.** -/
theorem checked_iff [Infinite K] (exact : P.Exact)
    (C : GuardedPremises.Interpretation (constants _ (fun _ : K => P.name) Empty))
    {t : TermOver cs K P.name [] P.article} (closed : ∀ c, New c t) :
    DerivesWith L.logic _ C ((E.laws _).instances decl) ⟨[], [], P.checked t⟩ ↔
      ∃ steps, P.articleOf steps = t ∧ P.Accepts E [] [] steps :=
  ⟨exists_run exact C closed, fun ⟨_, article, accepts⟩ => article ▸ (run_derivable C accepts).2⟩
end Page.Publishing

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
