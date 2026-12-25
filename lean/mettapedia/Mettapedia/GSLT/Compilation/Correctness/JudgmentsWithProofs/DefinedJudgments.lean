module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Meanings
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.FoundValues
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SortsForParameters

/-!
# Judgments that are defined by inferences

New judgments can be defined by inferences: a new judgment holds exactly when the premises of its definition hold. The
premises can have variables and hypotheses, and the same judgment can stand in them again, so a definition can follow
the form of a term, also below binders.

A definition can be used in both directions. `Page.Unfolding` is the second direction: from the conclusion of a
definition, and from the hypotheses of one of its premises at some terms, follows the judgment of this premise at these
terms. `Page.DerivesInference` says that an inference is derived from its own premises on a page, where some inferences
of the page are definitions and can be unfolded.

* `Meaning.define` gives the judgments `new` the meaning that the inferences `defs` of a page define. The hypotheses in
  the premises are judgments that already have a meaning. `Meaning.upTo` does this in several steps, one after the other
  (`Page.Stratified`).
* `Page.explained_define`, `Page.explained_upTo`: then the meaning explains the definitions (`Page.Explained`), that is,
  the conclusion of a definition holds exactly when its premises do. For this every new judgment may have at most one
  definition that fits it (`Page.Determined`).
* `Page.keeps_of_derivable`: if all inferences of a page keep a meaning, and if the definitions among them are explained
  by it, then every derivable inference keeps the meaning. So clauses can be proved by derivations on the page.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualAssignment
variable {S : Signature}

/-- A substitution is joined from what it does to the first variables and to the others. -/
theorem joinSub_parts {Γ Δ : Ctx S} : ∀ {bs : Ctx S} (f : Sub S (bs ++ Γ) Δ),
    joinSub (fun s v => f s (injPrefix bs v)) (fun s v => f s (weakenVar bs v)) = f
  | [], _ => rfl
  | _ :: bs, f => funext fun s => funext fun v => match v with
    | .zero => rfl
    | .succ w => congrFun (congrFun (joinSub_parts (bs := bs) fun r v => f r (.succ v)) s) w

end Mettapedia.OSLF.Binding.ContextualAssignment

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub joinSub_parts joinSub_liftSub joinSub_ambient)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act push filled bind_joinSub_weakenSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities change under atContext)
open GuardedPremises (Local Facts Query unit empty liftCaller supply request)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (tree tree_injective treeAt tree_concluded)
open FamilyFormation (Instances)

variable {H : Sorts} {U V W : Type}

/-! ## Unfolding -/

section Unfolding
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

/-- **The definitions `defs` of a page are unfolded**: from the conclusion of a definition, and from the hypotheses of
one of its premises at the terms `ε` for its variables, follows the judgment of this premise at these terms. -/
inductive Page.Unfolding (P : Page cs decl tests) (defs : P.Site → Prop)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : Instances (table decl tests) B
  | mk {s : P.Site} (there : defs s) {a} (mem : a ∈ P.asks s) {Ω Γ : List (Ty H V)} (σ : P.Parameters s → Ty H V)
      (θ : P.Values B Ω s σ) (ε : Local B (a.binders.map (Ty.subst σ) ++ Ω) Γ) (hs : Facts (table decl tests) B Γ) :
      Page.Unfolding P defs B
        (⟨Γ, hs, moved ε
            ((answer (rs := table decl tests) σ θ (P.conclusion s)).weaken (a.binders.map (Ty.subst σ)))⟩ ::
          a.hypotheses.map fun h => ⟨Γ, hs, moved ε (read (rs := table decl tests) σ θ a.binders h)⟩)
        ⟨Γ, hs, moved ε (read (rs := table decl tests) σ θ a.binders (plain a.judgment))⟩

/-- The premises that an inference asks for. -/
abbrev Asking {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    (asks : List (Claim (CollectionSplices.extend cs) (table decl tests) decl F))
    (p : HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) U) F []) : Prop :=
  ∃ a ∈ asks, a.asking = p

/-- **The inference with the premises `asks` and the conclusion `j` is derivable on the page `P`**: its conclusion is
derived over its own unknowns, where its premises can be used at all terms and the definitions can be unfolded. -/
def Page.DerivesInference (P : Page cs decl tests) (defs : P.Site → Prop)
    (F : Frame (Constructor.signature (CollectionSplices.extend cs) U))
    (asks : List (Claim (CollectionSplices.extend cs) (table decl tests) decl F))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) F []) : Prop :=
  ∀ D : Query (table decl tests) F → Prop, P.Closed F D → (P.Unfolding defs F).Holds D →
    (Citing (Asking asks)).Holds D → D ⟨[], [], j⟩

/-- **Unfolding stays unfolding when the parameters get sorts.** -/
theorem Page.unfolding_sorts (P : Page cs decl tests) (defs : P.Site → Prop)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) (τ : V → Ty H W)
    {D : Query (table decl tests) ((change (CollectionSplices.extend cs) (table decl tests) τ).frame B) → Prop}
    (holds : (P.Unfolding defs _).Holds D) :
    (P.Unfolding defs B).Holds ((withSorts (table decl tests) B τ).pulled D) := by
  rintro _ _ @⟨s, there, a, mem, Ω, Γ, σ, θ, ε, hs⟩ all ⟨Γ', hs', k⟩ ⟨scope, hypotheses, conclusion⟩
  dsimp only at scope hypotheses conclusion
  subst scope
  obtain ⟨θ', values⟩ := exists_values (withSorts (table decl tests) B τ).terms
    (d := ((change (CollectionSplices.extend cs) (table decl tests) σ).frame (P.frame s)).arity)
    (d' := ((change (CollectionSplices.extend cs) (table decl tests) fun u => (σ u).subst τ).frame (P.frame s)).arity)
    (fun n => (congrArg (fun f => mapArity f ((P.frame s).arity n)) (funext fun t => (Ty.subst_comp σ τ t).symm)).trans
      (mapArity_comp (Ty.subst σ) (Ty.subst τ) ((P.frame s).arity n)).symm) θ
  have trees (n : Nat) {Ξ : List (Ty H (P.Parameters s))} (j) :=
    treeAt_withSorts (table decl tests) B τ (A := P.frame s) (σ := σ) (θ := θ) (θ' := θ') values n (Ξ := Ξ) j
  have binders : a.binders.map (Ty.subst fun u => (σ u).subst τ) = (a.binders.map (Ty.subst σ)).map (Ty.subst τ) :=
    (List.map_congr_left fun t _ => (Ty.subst_comp σ τ t).symm).trans
      (List.map_map (g := Ty.subst τ) (f := Ty.subst σ) (l := a.binders)).symm
  obtain ⟨ε', moves⟩ := (withSorts (table decl tests) B τ).exists_moved
    (Ξ' := a.binders.map (Ty.subst fun u => (σ u).subst τ) ++ Ω.map (Ty.subst τ))
    ((congrArg (· ++ _) binders).trans (List.map_append (f := Ty.subst τ)).symm) ε
  have read_ (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) (P.Parameters s)) (P.frame s)
      (a.binders ++ [])) :
      tree (read (rs := table decl tests) (fun u => (σ u).subst τ) θ' a.binders j) =
        (withSorts (table decl tests) B τ).judgment (tree (read σ θ a.binders j)) :=
    (tree_read _ θ' _ j).trans ((trees _ j).trans (congrArg _ (tree_read σ θ _ j).symm))
  have concluded : tree ((answer (rs := table decl tests) (fun u => (σ u).subst τ) θ' (P.conclusion s)).weaken
      (a.binders.map (Ty.subst fun u => (σ u).subst τ))) = (withSorts (table decl tests) B τ).judgment
        (tree ((answer (rs := table decl tests) σ θ (P.conclusion s)).weaken (a.binders.map (Ty.subst σ)))) := by
    rw [Along.tree_weaken, Along.tree_weaken, Along.judgment_shift, List.length_map, List.length_map]
    exact congrArg (Along.shift _) ((tree_concluded (rs := table decl tests) ⟨_, θ'⟩ _).trans ((trees 0 _).trans
      (congrArg _ (tree_concluded (rs := table decl tests) ⟨σ, θ⟩ _).symm)))
  obtain rfl := tree_injective (conclusion.trans (moves (read_ (plain a.judgment))).symm)
  refine holds _ _ (.mk there mem _ θ' ε' hs') fun q inside => ?_
  rcases List.mem_cons.mp inside with rfl | inside
  · exact all _ List.mem_cons_self _ ⟨rfl, hypotheses, moves concluded⟩
  · obtain ⟨h, present, rfl⟩ := List.mem_map.mp inside
    exact all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem present)) _ ⟨rfl, hypotheses, moves (read_ h)⟩
end Unfolding

/-! ## What a premise asks at chosen sorts -/

section Requests
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {A : Frame (Constructor.signature cs U)}
  {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}

/-- The judgments of a premise at chosen sorts, once values are supplied, are its judgments as they are read. -/
theorem supply_under (σ : U → Ty H V) (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω)
    (q : HypotheticalPremise (arities cs rs U) A []) :
    (under σ q).hypotheses.map
        (supply θ (liftCaller (under σ q).binders (unit B)) (liftSub (empty B) (under σ q).binders)) =
        q.hypotheses.map (read σ θ q.binders) ∧
      supply θ (liftCaller (under σ q).binders (unit B)) (liftSub (empty B) (under σ q).binders) (under σ q).judgment =
        read σ θ q.binders q.judgment := by
  have whole := request_read σ θ [] q
  simp only [request, List.map_nil, List.append_nil] at whole
  injection whole with _ hypotheses judgment
  exact ⟨hypotheses, judgment⟩
end Requests

/-! ## Sequents that hold at some values -/

section Values
variable {cs : Schemes H Constructor} {ls rs : Schemes H Relation} {F B : Frame (Constructor.signature cs V)}
  {D : Query ls B → Prop} (M : Meaning D rs) {Ω : List (Ty H V)} (η : OpenAssignment F.arity B.arity Ω)

/-- **The sequents over some unknowns that hold at the values `η`**, wherever the judgments `hs` of the logic are
derivable, whatever the variables of the sequent stand for. -/
def Meaning.At (hs : Facts ls B Ω) (q : Query rs F) : Prop :=
  ∀ {Δ : List (Ty H V)} (ρ : Local B Ω Δ) (κ : Local B q.context Δ) (hs' : Facts ls B Δ),
    (∀ h ∈ hs, D ⟨Δ, hs', moved ρ h⟩) → (∀ h ∈ q.hypotheses, M.Holds hs' (supply η ρ κ h)) →
      M.Holds hs' (supply η ρ κ q.conclusion)

variable {M} {Γ Δ Θ : List (Ty H V)}

/-- What is substituted for the variables of a caller, behind new variables. -/
theorem bind_weakenSub_eq (ρ : Local B Ω Δ) (bs : List (Ty H V)) (ε : Local B (bs ++ Δ) Θ) :
    (fun s v => bind ε (weakenSub (S := ParameterTerms cs B) bs ρ s v)) =
      fun s v => bind (fun s v => ε s (weakenVar (S := ParameterTerms cs B) bs v)) (ρ s v) :=
  funext fun _ => funext fun v => bind_rename _ _ (ρ _ v)

/-- A judgment that was weakened, below a substitution. -/
theorem moved_weakened (bs : List (Ty H V)) (ε : Local B (bs ++ Δ) Θ) (j : JudgmentAt (arities cs rs V) B Δ) :
    moved ε (j.weaken bs) = moved (fun s v => ε s (weakenVar (S := ParameterTerms cs B) bs v)) j := by
  rw [weaken_eq, moved_renamed]

/-- The judgments of a caller are derivable below new variables. -/
theorem caller_below (cut : Cut D) {hs : Facts ls B Ω} {ρ : Local B Ω Δ} {hs' : Facts ls B Δ}
    (caller : ∀ h ∈ hs, D ⟨Δ, hs', moved ρ h⟩) (bs : List (Ty H V)) {ε : Local B (bs ++ Δ) Θ} {hs'' : Facts ls B Θ}
    (known : ∀ h ∈ hs', D ⟨Θ, hs'', moved ε (h.weaken bs)⟩) :
    ∀ h ∈ hs, D ⟨Θ, hs'', moved (fun s v => bind ε (weakenSub (S := ParameterTerms cs B) bs ρ s v)) h⟩ :=
  fun h mem => by
    have derived := cut (fun s v => ε s (weakenVar (S := ParameterTerms cs B) bs v)) (caller h mem)
      fun h' mem' => moved_weakened bs ε h' ▸ known h' mem'
    rw [bind_weakenSub_eq, ← moved_moved]
    exact derived
end Values

section Pages
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {F B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query ls B → Prop}
  {M : Meaning D own} (P : Page cs own tests)

/-- **The meaning explains the inference `s`**: its conclusion holds exactly when its premises do. -/
def Page.Explained (M : Meaning D own) (s : P.Site) : Prop :=
  ∀ {Ω : List (Ty H V)} (σ : P.Parameters s → Ty H V) (θ : P.Values B Ω s σ) (hs : Facts ls B Ω),
    (M.besideTests tests).Holds hs (answer (rs := table own tests) σ θ (P.conclusion s)) ↔
      ∀ a ∈ P.asks s, (M.besideTests tests).Under hs (a.binders.map (Ty.subst σ))
        (a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) (read σ θ a.binders (plain a.judgment))

variable {P}

theorem Page.Explained.keeps {s : P.Site} (explained : P.Explained M s) : P.Keeps M s :=
  fun σ θ hs => (explained σ θ hs).mpr

variable {Ω : List (Ty H V)} (η : OpenAssignment F.arity B.arity Ω) (hs : Facts ls B Ω)

/-- **Inferences that keep the meaning can be used at all values.** -/
theorem Page.closed_at (cut : Cut D) (keeps : ∀ s, P.Keeps M s) :
    P.Closed F ((M.besideTests tests).At η hs) where
  hypothesis mem := fun _ _ _ _ given => given _ mem
  rule s Γ σ θ hs₀ asks _ := fun {Δ} ρ κ hs' caller given => by
    refine supply_answer η σ θ ρ κ (P.conclusion s) ▸ keeps s σ (filled η ρ κ θ) hs' fun a mem Θ ε hs'' known hyps => ?_
    have same {Ξ : List (Ty H V)} (ε : Local B (a.binders.map (Ty.subst σ) ++ Δ) Ξ) (j) :
        moved ε (read (rs := table own tests) σ (filled η ρ κ θ) a.binders j) = supply η
          (fun s v => bind ε (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) B)
            (a.binders.map (Ty.subst σ)) ρ s v)) (fun s v => bind ε (liftSub κ (a.binders.map (Ty.subst σ)) s v))
              (read σ θ a.binders j) :=
      (congrArg (moved ε) (supply_read η σ θ ρ κ a.binders j).symm).trans (moved_supply η ε _ _ _)
    rw [same]
    refine asks a mem _ _ hs'' (caller_below cut caller _ known) fun h inside => ?_
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact same ε k ▸ hyps _ (List.mem_map_of_mem there)
    · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      have below := (moved_supply η ε (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) B)
        (a.binders.map (Ty.subst σ)) ρ) (liftSub κ (a.binders.map (Ty.subst σ))) (k.weaken _)).symm.trans
          ((congrArg (moved ε) (supply_weaken η ρ κ (a.binders.map (Ty.subst σ)) k)).trans (moved_weakened _ ε _))
      exact cast (congrArg ((M.besideTests tests).Holds hs'') below.symm) ((M.besideTests tests).preserved _
        (fun h' mem' => moved_weakened _ ε h' ▸ known h' mem') (given k there))

/-- **Definitions that are explained can be unfolded at all values.** -/
theorem Page.unfolding_at (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts ls B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
    {defs : P.Site → Prop} (explained : ∀ s, defs s → P.Explained M s) :
    (P.Unfolding defs F).Holds ((M.besideTests tests).At η hs) := by
  rintro _ _ @⟨s, there, a, mem, Ω₀, Γ, σ, θ, ε, hs₀⟩ all Δ ρ κ hs' caller given
  let κ₀ : Local B Ω₀ Δ := fun r v => act η ρ κ
    (ε r (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) (a.binders.map (Ty.subst σ)) v))
  let ε' : Local B (a.binders.map (Ty.subst σ) ++ Δ) Δ := joinSub (S := ParameterTerms (CollectionSplices.extend cs) B)
    (fun r v => act η ρ κ (ε r (injPrefix (S := ParameterTerms (CollectionSplices.extend cs) B)
      (a.binders.map (Ty.subst σ)) v))) (unit B)
  have same (j) : moved ε' (read (rs := table own tests) σ (filled η ρ κ₀ θ) a.binders j) =
      supply η ρ κ (moved ε (read (rs := table own tests) σ θ a.binders j)) := by
    rw [← supply_read, moved_supply, supply_moved]
    refine congrArg₂ (fun ρ' κ' => supply η ρ' κ' _) ?_ ?_
    · exact (bind_joinSub_weakenSub (f := B.arity) _ (unit B) ρ).trans (bind_unit ρ)
    · refine (joinSub_liftSub (S := ParameterTerms (CollectionSplices.extend cs) B) κ₀ _ _ (unit B)).trans ?_
      refine (congrArg (joinSub (S := ParameterTerms (CollectionSplices.extend cs) B) _) (bind_unit κ₀)).trans ?_
      exact joinSub_parts (S := ParameterTerms (CollectionSplices.extend cs) B) fun r v => act η ρ κ (ε r v)
  have concluded : supply η ρ κ (moved ε ((answer (rs := table own tests) σ θ (P.conclusion s)).weaken
      (a.binders.map (Ty.subst σ)))) = answer σ (filled η ρ κ₀ θ) (P.conclusion s) := by
    rw [moved_weakened, supply_moved, supply_answer]
    refine congrArg (fun κ' => answer σ (filled η ρ κ' θ) (P.conclusion s)) (funext fun r => funext fun v => ?_)
    exact congrArg (fun w => act η ρ κ (ε r w)) ((DerivedSigMor.weakenVar_signature
      (U := Constructor.signature (CollectionSplices.extend cs) V) F.arity _ v).trans (DerivedSigMor.weakenVar_signature
        (U := Constructor.signature (CollectionSplices.extend cs) V) B.arity _ v).symm)
  have first := all _ List.mem_cons_self ρ κ hs' caller given
  have holds := (explained s there σ (filled η ρ κ₀ θ) hs').mp (concluded ▸ first) a mem Δ ε' hs' (fun h inside => ?_)
    fun h inside => ?_
  · exact same (plain a.judgment) ▸ holds
  · rw [moved_weakened]
    refine cast (congrArg (fun j => D ⟨Δ, hs', j⟩) ((moved_unit h).symm.trans (congrArg (moved · h) ?_)))
      (assumed inside)
    exact (funext fun r => funext fun v => joinSub_ambient (S := ParameterTerms (CollectionSplices.extend cs) B) _ _
      (unit B) r v).symm
  · obtain ⟨k, present, rfl⟩ := List.mem_map.mp inside
    exact same k ▸ all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem present)) ρ κ hs' caller given
end Pages

/-! ## Derivable inferences -/

section Derivable
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query ls B → Prop}
  {M : Meaning D own} {P : Page cs own tests}

/-- The premises of an inference, at chosen sorts, can be used where they hold. -/
theorem Meaning.citing_at {asks : List (Claim (CollectionSplices.extend cs) (table own tests) own F)} (σ : U → Ty H V)
    {Ω : List (Ty H V)} (θ : RecordedProofs.Values (table own tests) F B Ω σ) (hs : Facts ls B Ω)
    (premises : ∀ a ∈ asks, (M.besideTests tests).Under hs (a.binders.map (Ty.subst σ))
      (a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) (read σ θ a.binders (plain a.judgment))) :
    (Citing fun p' => ∃ p, Asking asks p ∧ under σ p = p').Holds ((M.besideTests tests).At θ hs) := by
  rintro _ _ @⟨_, ⟨_, ⟨a, mem, rfl⟩, rfl⟩, Γ, δ, hs₀⟩ all Δ ρ κ hs' caller given
  obtain ⟨hypotheses, judgment⟩ := supply_under σ θ a.asking
  have holds := premises a mem Δ (suppliedAtBinders θ ρ κ δ) hs'
    (fun h inside => (moved_supplied_weaken θ ρ κ δ h).symm ▸ caller h inside) fun h inside => ?_
  · exact cast (congrArg ((M.besideTests tests).Holds hs')
      ((congrArg (moved (suppliedAtBinders θ ρ κ δ)) judgment.symm).trans (moved_supplied θ ρ κ δ _))) holds
  · have there := hypotheses ▸ inside
    obtain ⟨k, present, rfl⟩ := List.mem_map.mp there
    exact cast (congrArg ((M.besideTests tests).Holds hs') (moved_supplied θ ρ κ δ k).symm)
      (all _ (List.mem_map_of_mem present) ρ κ hs' caller given)

/-- **What is derivable keeps the meaning.** Let every inference of a page keep the meaning, and let the meaning explain
its definitions. Then an inference that is derived from its premises on the page, where the definitions can be unfolded,
keeps the meaning. -/
theorem Page.keeps_of_derivable (cut : Cut D)
    (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts ls B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) (keeps : ∀ s, P.Keeps M s)
    {defs : P.Site → Prop} (explained : ∀ s, defs s → P.Explained M s)
    {asks : List (Claim (CollectionSplices.extend cs) (table own tests) own F)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F []}
    (derivable : P.DerivesInference defs F asks j) : M.KeptBy (tests := tests) F asks j := by
  intro Ω σ θ hs premises
  have closed := P.closed_at (M := M) θ hs cut keeps
  have unfolds := P.unfolding_at (M := M) θ hs assumed explained
  have derived : (M.besideTests tests).At θ hs ⟨[], [], atContext σ j⟩ := derivable _
    (Along.closed_pulled (carries_withSorts F σ P) closed)
    (P.unfolding_sorts defs F σ unfolds)
    (Along.citing_pulled _ (fun p mem => ⟨_, ⟨p, mem, rfl⟩, premise_under (table own tests) F σ p⟩) _
      (Meaning.citing_at σ θ hs premises)) ⟨[], [], atContext σ j⟩
    ⟨rfl, rfl, (premise_under (table own tests) F σ ⟨[], [], j⟩).judgment⟩
  exact derived (unit B) (empty B) hs (fun h mem => (moved_unit h).symm ▸ assumed mem) fun _ none =>
    (List.not_mem_nil none).elim
end Derivable

/-! ## New judgments -/

section New
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query ls B → Prop}

/-- The new judgments, in a table with tests. -/
def newIn (new : own.Site → Prop) : (table own tests).Site → Prop := Sum.elim new fun _ => False

/-- Two meanings that agree on the judgments that are not new. -/
def Meaning.AgreeOutside (M M' : Meaning D own) (new : own.Site → Prop) : Prop :=
  ∀ {Γ : List (Ty H V)} {hs : Facts ls B Γ} {j : JudgmentAt (arities (CollectionSplices.extend cs) own V) B Γ},
    ¬ new j.head.index → (M'.Holds hs j ↔ M.Holds hs j)

variable {M M' : Meaning D own} {new : own.Site → Prop} (agree : M.AgreeOutside M' new)
include agree

theorem Meaning.AgreeOutside.holds {Γ : List (Ty H V)} {hs : Facts ls B Γ} :
    ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) V) B Γ, ¬ newIn new j.head.index →
      ((M'.besideTests tests).Holds hs j ↔ (M.besideTests tests).Holds hs j)
  | ⟨⟨.inl i, τ⟩, xs⟩, old => agree (j := ⟨⟨i, τ⟩, xs⟩) old
  | ⟨⟨.inr _, _⟩, _⟩, _ => Iff.rfl

theorem Meaning.AgreeOutside.under {Ω : List (Ty H V)} {hs : Facts ls B Ω} {bs : List (Ty H V)}
    {hyps : Facts (table own tests) B (bs ++ Ω)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) V) B (bs ++ Ω)}
    (hypotheses : ∀ h ∈ hyps, ¬ newIn new h.head.index) (judgment : ¬ newIn new j.head.index) :
    (M'.besideTests tests).Under hs bs hyps j ↔ (M.besideTests tests).Under hs bs hyps j :=
  forall_congr' fun _ => forall_congr' fun ε => forall_congr' fun _ => imp_congr_right fun _ => imp_congr
    (forall₂_congr fun h mem => agree.holds (moved ε h) (hypotheses h mem)) (agree.holds (moved ε j) judgment)

/-- What a meaning explains without the new judgments is explained by both. -/
theorem Meaning.AgreeOutside.explained {P : Page cs own tests} {s : P.Site}
    (conclusion : ¬ newIn new (P.conclusion s).head.index)
    (hypotheses : ∀ a ∈ P.asks s, ∀ h ∈ a.hypotheses, ¬ newIn new h.head.index)
    (judgments : ∀ a ∈ P.asks s, ¬ new a.judgment.head.index) (explained : P.Explained M s) : P.Explained M' s :=
  fun σ θ hs => (agree.holds (answer (rs := table own tests) σ θ (P.conclusion s)) conclusion).trans
    ((explained σ θ hs).trans (forall₂_congr fun a mem => (agree.under
      (j := read (rs := table own tests) σ θ a.binders (plain a.judgment)) (List.forall_mem_map.mpr (hypotheses a mem))
      (judgments a mem)).symm))
end New

/-! ## Definitions -/

section Define
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query ls B → Prop}

/-- **The new judgments that hold by the definitions `defs`**: the premises of a definition hold, by the meaning `M` or,
if they are new judgments, by the definitions. The hypotheses in the premises have their meaning by `M`. -/
inductive Meaning.Defined (M : Meaning D own) (P : Page cs own tests) (new : own.Site → Prop) (defs : P.Site → Prop) :
    ∀ {Γ : List (Ty H V)}, Facts ls B Γ →
      JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) V) B Γ → Prop
  | mk {s : P.Site} (there : defs s) {Ω : List (Ty H V)} (σ : P.Parameters s → Ty H V) (θ : P.Values B Ω s σ)
      (hs : Facts ls B Ω)
      (known : ∀ a ∈ P.asks s, ¬ new a.judgment.head.index → (M.besideTests tests).Under hs (a.binders.map (Ty.subst σ))
        (a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) (read σ θ a.binders (plain a.judgment)))
      (found : ∀ a ∈ P.asks s, new a.judgment.head.index → ∀ (Δ : List (Ty H V))
        (ε : Local B (a.binders.map (Ty.subst σ) ++ Ω) Δ) (hs' : Facts ls B Δ),
        (∀ h ∈ hs, D ⟨Δ, hs', moved ε (h.weaken (a.binders.map (Ty.subst σ)))⟩) →
          (∀ h ∈ a.hypotheses.map (read (rs := table own tests) σ θ a.binders),
            (M.besideTests tests).Holds hs' (moved ε h)) →
          Meaning.Defined M P new defs hs' (moved ε (read (rs := table own tests) σ θ a.binders (plain a.judgment)))) :
      Meaning.Defined M P new defs hs (answer (rs := table own tests) σ θ (P.conclusion s))

variable {M : Meaning D own} {P : Page cs own tests} {new : own.Site → Prop} {defs : P.Site → Prop}

/-- What holds by a definition stays true at other terms. -/
theorem Meaning.Defined.moved (cut : Cut D) {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ) {hs : Facts ls B Γ}
    {hs' : Facts ls B Δ} (given : ∀ h ∈ hs, D ⟨Δ, hs', moved δ h⟩)
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) V) B Γ}
    (defined : Meaning.Defined M P new defs hs j) : Meaning.Defined M P new defs hs' (SuppliedJudgments.moved δ j) := by
  cases defined with
  | @mk s there _ σ θ _ known found =>
    have same (a : Claim (CollectionSplices.extend cs) (table own tests) own (P.frame s)) {Θ : List (Ty H V)}
        (ε : Local B (a.binders.map (Ty.subst σ) ++ Δ) Θ) (j) :
        SuppliedJudgments.moved ε (read (rs := table own tests) σ (push δ θ) a.binders j) = SuppliedJudgments.moved
          (fun s v => bind ε (liftSub δ (a.binders.map (Ty.subst σ)) s v))
            (read (rs := table own tests) σ θ a.binders j) :=
      (congrArg (SuppliedJudgments.moved ε) (read_push σ θ δ a.binders j)).trans (moved_moved _ ε _)
    have caller (bs : List (Ty H V)) {Θ : List (Ty H V)} (ε : Local B (bs ++ Δ) Θ) (hs'' : Facts ls B Θ)
        (known : ∀ h ∈ hs', D ⟨Θ, hs'', SuppliedJudgments.moved ε (h.weaken bs)⟩) : ∀ h ∈ hs, D ⟨Θ, hs'',
          SuppliedJudgments.moved (fun s v => bind ε (liftSub δ bs s v)) (h.weaken bs)⟩ := fun h mem => by
      rw [moved_lift_weaken]
      exact cut _ (given h mem) fun h' mem' => moved_weakened bs ε h' ▸ known h' mem'
    refine answer_push (rs := table own tests) σ θ δ (P.conclusion s) ▸ .mk there σ (push δ θ) hs'
      (fun a mem old Θ ε hs'' knownHere hyps => ?_) fun a mem isNew Θ ε hs'' knownHere hyps => ?_
    · rw [same a]
      refine known a mem old Θ _ hs'' (caller _ ε hs'' knownHere) fun h inside => ?_
      obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact same a ε k ▸ hyps _ (List.mem_map_of_mem there)
    · rw [same a]
      refine found a mem isNew Θ _ hs'' (caller _ ε hs'' knownHere) fun h inside => ?_
      obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact same a ε k ▸ hyps _ (List.mem_map_of_mem there)

variable (M P new defs) in
/-- **The meaning `M`, continued by definitions of the judgments `new`.** -/
def Meaning.define (cut : Cut D) : Meaning D own where
  Holds hs j := (new j.head.index → Meaning.Defined M P new defs hs (plain j)) ∧ (¬ new j.head.index → M.Holds hs j)
  preserved δ _ _ given _ holds := ⟨fun isNew => (holds.1 isNew).moved cut δ given, fun old =>
    M.preserved δ given (holds.2 old)⟩

variable (cut : Cut D)

theorem Meaning.define_agree : M.AgreeOutside (M.define P new defs cut) new :=
  fun old => ⟨fun holds => holds.2 old, fun holds => ⟨fun isNew => (old isNew).elim, fun _ => holds⟩⟩

theorem Meaning.define_new {Γ : List (Ty H V)} {hs : Facts ls B Γ} :
    ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) V) B Γ, newIn new j.head.index →
      (((M.define P new defs cut).besideTests tests).Holds hs j ↔ Meaning.Defined M P new defs hs j)
  | ⟨⟨.inl _, _⟩, _⟩, isNew => ⟨fun holds => holds.1 isNew, fun holds => ⟨fun _ => holds, fun old => (old isNew).elim⟩⟩
  | ⟨⟨.inr _, _⟩, _⟩, isNew => False.elim isNew

/-- An inference of a page with sorts and values. -/
abbrev Page.InstanceAt (P : Page cs own tests) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))
    (Ω : List (Ty H V)) := Σ s : P.Site, RecordedProofs.Instance (table own tests) (P.frame s) B Ω

variable (P defs B) in
/-- **A judgment is defined in at most one way**: it is the conclusion of at most one definition, at most at one choice
of sorts and values. -/
def Page.Determined : Prop := ∀ {Ω : List (Ty H V)} (I J : P.InstanceAt B Ω), defs I.1 → defs J.1 →
  RecordedProofs.concluded I.2 (P.conclusion I.1) = RecordedProofs.concluded J.2 (P.conclusion J.1) → I = J

/-- **The meaning explains the definitions**: a new judgment holds exactly when the premises of its definition do. -/
theorem Page.explained_define (determined : P.Determined B defs) {s : P.Site} (there : defs s)
    (isNew : newIn new (P.conclusion s).head.index)
    (hypotheses : ∀ a ∈ P.asks s, ∀ h ∈ a.hypotheses, ¬ newIn new h.head.index) :
    P.Explained (M.define P new defs cut) s := by
  intro Ω σ θ hs
  have agree : M.AgreeOutside (M.define P new defs cut) new := M.define_agree cut
  have below (a) (mem : a ∈ P.asks s) {Δ : List (Ty H V)} (ε : Local B (a.binders.map (Ty.subst σ) ++ Ω) Δ)
      (hs' : Facts ls B Δ) (h) (inside : h ∈ a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) :
      ((M.define P new defs cut).besideTests tests).Holds hs' (moved ε h) ↔
        (M.besideTests tests).Holds hs' (moved ε h) := by
    obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
    exact agree.holds _ (hypotheses a mem k there)
  have same (a : Claim (CollectionSplices.extend cs) (table own tests) own (P.frame s)) {Δ : List (Ty H V)}
      (ε : Local B (a.binders.map (Ty.subst σ) ++ Ω) Δ) : newIn (tests := tests) new
        (moved ε (read (rs := table own tests) σ θ a.binders (plain a.judgment))).head.index =
          new a.judgment.head.index := rfl
  refine (M.define_new cut (answer (rs := table own tests) σ θ (P.conclusion s)) isNew).trans ⟨fun defined => ?_,
    fun premises => .mk there σ θ hs (fun a mem old => (agree.under (List.forall_mem_map.mpr (hypotheses a mem))
      (j := read (rs := table own tests) σ θ a.binders (plain a.judgment)) old).mp
      (premises a mem)) fun a mem isNew Δ ε hs' known hyps => (M.define_new cut _ (same a ε ▸ isNew)).mp
        (premises a mem Δ ε hs' known fun h inside => (below a mem ε hs' h inside).mpr (hyps h inside))⟩
  generalize equal : answer (rs := table own tests) σ θ (P.conclusion s) = j at defined
  cases defined with
  | @mk s' there' _ σ' θ' _ known found =>
    cases determined ⟨s, σ, θ⟩ ⟨s', σ', θ'⟩ there there' equal
    intro a mem Δ ε hs' given hyps
    have hyps := fun h inside => (below a mem ε hs' h inside).mp (hyps h inside)
    by_cases old : new a.judgment.head.index
    · exact (M.define_new cut _ (same a ε ▸ old)).mpr (found a mem old Δ ε hs' given hyps)
    · exact (agree.holds _ (same a ε ▸ old)).mpr (known a mem old Δ ε hs' given hyps)
end Define

/-! ## Definitions in several steps -/

section Levels
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query ls B → Prop}
  (M : Meaning D own) (P : Page cs own tests) (level : own.Site → Nat) (defs : P.Site → Prop)

/-- The step at which a judgment is defined. It is `0` for the judgments that have a meaning before, and for tests. -/
def levelIn : (table own tests).Site → Nat := Sum.elim level fun _ => 0

/-- **The meaning `M`, continued by the definitions of `n` steps.** -/
def Meaning.upTo (cut : Cut D) : Nat → Meaning D own
  | 0 => M
  | n + 1 => (Meaning.upTo cut n).define P (fun i => level i = n + 1)
      (fun s => defs s ∧ levelIn (tests := tests) level (P.conclusion s).head.index = n + 1) cut

/-- **The definition `s` uses what is defined before**: its hypotheses only judgments of earlier steps, its premises
also judgments of its own step. -/
structure Page.Stratified (s : P.Site) : Prop where
  conclusion : 0 < levelIn (tests := tests) level (P.conclusion s).head.index
  hypotheses : ∀ a ∈ P.asks s, ∀ h ∈ a.hypotheses,
    levelIn (tests := tests) level h.head.index < levelIn (tests := tests) level (P.conclusion s).head.index
  judgments : ∀ a ∈ P.asks s, level a.judgment.head.index ≤ levelIn (tests := tests) level (P.conclusion s).head.index

theorem newIn_level (n : Nat) : ∀ i : (table own tests).Site,
    newIn (tests := tests) (fun i => level i = n + 1) i ↔ levelIn (tests := tests) level i = n + 1
  | .inl _ => Iff.rfl
  | .inr _ => ⟨False.elim, fun no => absurd no (Nat.succ_ne_zero n).symm⟩

variable {M P level defs} (cut : Cut D)

/-- Judgments that have a meaning before keep it. -/
theorem Meaning.upTo_old {Γ : List (Ty H V)} {hs : Facts ls B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) own V) B Γ} (old : level j.head.index = 0) :
    ∀ n, (M.upTo P level defs cut n).Holds hs j ↔ M.Holds hs j
  | 0 => Iff.rfl
  | n + 1 => (Meaning.define_agree cut (fun isNew : level j.head.index = n + 1 => absurd (old.symm.trans isNew)
      (Nat.succ_ne_zero n).symm)).trans (upTo_old old n)

/-- **After enough steps the meaning explains all definitions.** -/
theorem Page.explained_upTo (determined : P.Determined B defs)
    (stratified : ∀ s, defs s → P.Stratified level s) : ∀ (n : Nat) {s : P.Site}, defs s →
      levelIn (tests := tests) level (P.conclusion s).head.index ≤ n → P.Explained (M.upTo P level defs cut n) s
  | 0, _, there, small => absurd (stratified _ there).conclusion (Nat.not_lt.mpr small)
  | n + 1, s, there, small => by
      obtain ⟨positive, hypotheses, judgments⟩ := stratified s there
      by_cases here : levelIn (tests := tests) level (P.conclusion s).head.index = n + 1
      · refine Page.explained_define cut (fun I J first second => determined I J first.1 second.1) ⟨there, here⟩
          ((newIn_level level n _).mpr here) fun a mem h inside isNew => ?_
        have := hypotheses a mem h inside
        rw [(newIn_level level n _).mp isNew, here] at this
        exact Nat.lt_irrefl _ this
      · have below : levelIn (tests := tests) level (P.conclusion s).head.index ≤ n := by omega
        have agree : (M.upTo P level defs cut n).AgreeOutside (M.upTo P level defs cut (n + 1))
          (fun i => level i = n + 1) := Meaning.define_agree (new := fun i => level i = n + 1) cut
        refine agree.explained (fun isNew => here ((newIn_level level n _).mp isNew))
          (fun a mem h inside isNew => ?_) (fun a mem isNew => ?_) (explained_upTo determined stratified n there below)
        · have := hypotheses a mem h inside
          rw [(newIn_level level n _).mp isNew] at this
          omega
        · have := judgments a mem
          rw [isNew] at this
          omega
end Levels

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
