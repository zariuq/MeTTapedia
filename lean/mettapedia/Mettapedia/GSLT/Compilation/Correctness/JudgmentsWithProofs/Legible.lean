module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Statements

/-!
# Writing the proofs

`Page.Legible` is a condition on the way in which the proofs of a page are written, and it can be checked by
looking at the page: every proof is a declared operation, different inferences have different operations, and
the arguments show the record of the inference and the proofs of its premises. An argument shows an unknown
if it is this unknown at distinct variables. Then a proof determines its statement (`Legible.shows`).

`Page.Operations` is the plain case. Every inference that concludes a proved judgment has an operation of
its own, whose arguments are the recorded unknowns and the proofs of the premises. These proofs are legible
(`Operations.legible`), for every page.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields rigid rigidFields fill_determines distinct)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Head lowerArgs_cast)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment selfArgs)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (actArgs)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (skeleton skeletonArgs lower_instance variables_selfArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query unit)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Instance Known SameOn chosen value ofHeads agree_iff)

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor}

/-! ## The proof of a conclusion, once sorts and values are supplied -/

section Read
variable {rs decl tests : Schemes H Relation} {P : ProofSort H} {A : Frame (Constructor.signature cs U)}
  {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}

theorem shape_readTerm (I : Instance rs A B Ω) {s : Ty H U} (t : Term (ParameterTerms cs A) ([] ++ []) s) :
    shape (readTerm I.1 I.2 [] t) = fill (chosen B I.1) (value I) 0 (skeleton t) := by
  have shifted : ∀ s (x : Var Ω s), Mettapedia.OSLF.Binding.CommonABT.lower (S := ParameterTerms cs B)
      (GuardedPremises.liftCaller [] (unit B) s x) =
        .idx (Mettapedia.OSLF.Binding.CommonABT.index (S := ParameterTerms cs B) x + 0) :=
    Mettapedia.OSLF.Binding.CommonABT.lower_weakenSub (S := ParameterTerms cs B) (unit B (Δ := Ω)) 0
      (fun _ _ => rfl) []
  exact lower_instance (Constructor.change cs I.1) I.2 0 (image I.1 []) (fun s (x : Var [] s) => nomatch x)
    _ (unit B) shifted (fun _ _ => rfl) t

theorem proofOf_answer (σ : U → Ty H V) (θ : OpenAssignment ((change cs (table decl tests) σ).frame A).arity B.arity Ω)
    (j : JudgmentAt (arities cs (table (withProofs P decl) tests) U) A []) :
    proofOf (answer (rs := table (withProofs P decl) tests) σ θ j) = (proofOf j).map (readTerm σ θ []) := by
  cases found : proofOf j with
  | some x =>
      obtain ⟨j₀, rfl⟩ := exists_asked found
      exact congrArg proofOf ((answer_read (rs := table (withProofs P decl) tests) σ θ _).trans
        (read_asked σ θ [] x j₀))
  | none =>
      obtain ⟨⟨i, τ⟩, xs⟩ := j
      cases i with
      | inl i => cases found
      | inr e => rfl
end Read

/-! ## Operations at the root -/

/-- The declaration of the operation at the root of a scheme. -/
def root {N : Type} : SignatureIndexedABT.Term (Head (Constructor.signature cs U) ⊕ N) → Option cs.Site
  | .node (.inl ⟨_, ⟨.declared o, _⟩⟩) _ => some o.index
  | _ => none

/-- The same for a term. -/
def rootOf {B : Frame (Constructor.signature cs V)} :
    SignatureIndexedABT.Term (Head (ParameterTerms cs B)) → Option cs.Site
  | .node ⟨_, .inl ⟨.declared o, _⟩⟩ _ => some o.index
  | _ => none

theorem rootOf_fill {N : Type} {B : Frame (Constructor.signature cs V)} (σ : U → Ty H V)
    (v : N → SignatureIndexedABT.Term (Head (ParameterTerms cs B))) (depth : Nat) {i : cs.Site} :
    ∀ x : SignatureIndexedABT.Term (Head (Constructor.signature cs U) ⊕ N), root x = some i →
      rootOf (B := B) (fill (chosen B σ) v depth x) = some i
  | .node (.inl ⟨_, ⟨.declared _, _⟩⟩) _, found => found
  | .node (.inl ⟨_, ⟨.lambda _ _, _⟩⟩) _, found => by cases found
  | .node (.inl ⟨_, ⟨.multiLambda _ _ _, _⟩⟩) _, found => by cases found
  | .node (.inl ⟨_, ⟨.substitute _ _, _⟩⟩) _, found => by cases found
  | .node (.inl ⟨_, ⟨.collection _ _ _, _⟩⟩) _, found => by cases found
  | .node (.inr _) _, found => by cases found
  | .idx _, found => by cases found

/-! ## Legible proofs -/

namespace Page
variable {decl tests : Schemes H Relation} (L : Page cs decl tests) {P : ProofSort H}
  [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names)

/-- **Proofs from which an inference can be read off.** -/
structure Legible (W : L.Proofs P) : Prop where
  rooted : ∀ {s x}, proofOf (W.answer s) = some x → (root (skeleton x)).isSome
  distinct : ∀ {s s' x x'}, proofOf (W.answer s) = some x → proofOf (W.answer s') = some x' →
    root (skeleton x) = root (skeleton x') → s = s'
  sorts : ∀ {s x}, proofOf (W.answer s) = some x → ∀ u ∈ (L.recorded rest s).sorts,
    u ∈ (ofHeads (rigid 0 (skeleton x))).sorts
  terms : ∀ {s x}, proofOf (W.answer s) = some x → ∀ n ∈ (L.recorded rest s).terms,
    .inl n ∈ (ofHeads (rigid 0 (skeleton x))).terms
  premises : ∀ {s x}, proofOf (W.answer s) = some x → ∀ k, .inr k ∈ (ofHeads (rigid 0 (skeleton x))).terms

variable {L rest}

omit [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names] in
/-- What the proof of a conclusion looks like. -/
theorem shape_answer {W : L.Proofs P} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    {Ω : List (Ty H V)} {s : L.Site} (I : L.Use B Ω s) (p : L.Given B P Ω s I.1) {t} {j}
    (judged : answer (rs := table (withProofs P decl) tests) I.1 (L.values I.2 p) (W.answer s) = asked t j) :
    ∃ x, proofOf (W.answer s) = some x ∧ shape t = fill (chosen B I.1)
      (value (rs := table decl tests) (A := extended (L.frame s) (L.proofs P s)) ⟨I.1, L.values I.2 p⟩) 0
      (skeleton x) := by
  have carried := (proofOf_answer (A := extended (L.frame s) (L.proofs P s)) I.1 (L.values I.2 p)
    (W.answer s)).symm.trans (congrArg proofOf judged)
  obtain ⟨x, found, same⟩ := Option.map_eq_some_iff.mp carried
  exact ⟨x, found, (congrArg shape same).symm.trans (shape_readTerm (rs := table decl tests)
    (A := extended (L.frame s) (L.proofs P s)) ⟨I.1, L.values I.2 p⟩ x)⟩

/-- **Legible proofs show what they have to show**, over every vocabulary of unknowns. -/
theorem Legible.shows {W : L.Proofs P} (legible : L.Legible rest W)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : L.Shows rest B W where
  inferred := by
    intro Ω s I p v j judged
    obtain ⟨x, found, same⟩ := shape_answer I p judged
    obtain ⟨i, rooted⟩ := Option.isSome_iff_exists.mp (legible.rooted found)
    have := (congrArg (rootOf (B := B)) same).trans (rootOf_fill I.1 _ 0 (skeleton x) rooted)
    cases this
  parts := by
    intro Ω s s' I p I' p' t j j' judged judged'
    obtain ⟨x, found, same⟩ := shape_answer I p judged
    obtain ⟨x', found', same'⟩ := shape_answer I' p' judged'
    obtain ⟨i, rooted⟩ := Option.isSome_iff_exists.mp (legible.rooted found)
    obtain ⟨i', rooted'⟩ := Option.isSome_iff_exists.mp (legible.rooted found')
    have one := (congrArg (rootOf (B := B)) same).trans (rootOf_fill I.1 _ 0 (skeleton x) rooted)
    have other := (congrArg (rootOf (B := B)) same').trans (rootOf_fill I'.1 _ 0 (skeleton x') rooted')
    obtain rfl := legible.distinct found found' (rooted.trans ((one.symm.trans other).trans rooted'.symm))
    obtain rfl := Option.some.inj (found.symm.trans found')
    have agree := (agree_iff (rs := table decl tests) (A := extended (L.frame s) (L.proofs P s))
      ⟨I.1, L.values I.2 p⟩ ⟨I'.1, L.values I'.2 p'⟩ _).mp (fill_determines 0 (skeleton x) (same.symm.trans same'))
    exact .same ⟨fun u mem => agree.sorts u (legible.sorts found u mem),
      fun n mem => agree.terms (.inl n) (legible.terms found n mem)⟩
      fun k => agree.terms (.inr k) (legible.premises found k)

end Page

/-! ## An operation for every inference -/

section Own
variable (A : Frame (Constructor.signature cs U))

/-- Several unknowns, each at its own variables. -/
def ownArgs : (ns : List A.Names) → Args (ParameterTerms cs A) (ns.map A.arity) []
  | [] => .nil
  | n :: ns => .cons (S := ParameterTerms cs A) (bs := (A.arity n).1) (atOwn A n) (ownArgs ns)

theorem rigid_atOwn (n : A.Names) :
    rigid (0 + (A.arity n).1.length) (skeleton (atOwn A n)) = [.inr n] := by
  have places : ∀ s (v : Var (A.arity n).1 s), Mettapedia.OSLF.Binding.CommonABT.index
      (S := ParameterTerms cs A) (injPrefix (S := ParameterTerms cs A) (Γ := []) (A.arity n).1 v) =
        Mettapedia.OSLF.Binding.CommonABT.index (S := ParameterTerms cs A) v + 0 := fun s v =>
    Mettapedia.OSLF.Binding.CommonABT.index_prefix (S := ParameterTerms cs A) (A.arity n).1 v
  have variables' := variables_selfArgs (S := Constructor.signature cs U) (d := A.arity) (A.arity n).1
    (fun _ v => injPrefix (S := ParameterTerms cs A) (Γ := []) (A.arity n).1 v) 0 places
  have pattern : distinct (0 + (A.arity n).1.length) (skeletonArgs (renameArgs (S := ParameterTerms cs A)
      (fun _ v => injPrefix (S := ParameterTerms cs A) (Γ := []) (A.arity n).1 v)
      (selfArgs (T := ParameterTerms cs A) (A.arity n).1))) = true := by
    unfold distinct
    rw [variables']
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun i mem => ?_, List.nodup_range'⟩
    have := List.mem_range'_1.mp mem
    omega
  exact ite_eq_left pattern

theorem rigid_ownArgs : ∀ ns : List A.Names, rigidFields 0 (skeletonArgs (ownArgs A ns)) = ns.map .inr
  | [] => rfl
  | n :: ns => congrArg₂ (· ++ ·) (rigid_atOwn A n) (rigid_ownArgs ns)
end Own

section Complete
variable {decl tests : Schemes H Relation} {P : ProofSort H} {B : Frame (Constructor.signature cs V)}
  {Γ : List (Ty H V)}

/-- A judgment that is proved, not tested. -/
def Proved (j : JudgmentAt (arities cs (table decl tests) V) B Γ) : Prop := j.head.index.isLeft = true

/-- A proof for a proved judgment; a test needs none. -/
def complete : (j : JudgmentAt (arities cs (table decl tests) V) B Γ) →
    (Proved j → Term (ParameterTerms cs B) Γ (P.at V)) →
      JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ
  | ⟨⟨.inl i, τ⟩, xs⟩, p => ⟨⟨.inl i, τ⟩, .cons (bs := []) (p rfl) xs⟩
  | ⟨⟨.inr e, τ⟩, xs⟩, _ => ⟨⟨.inr e, τ⟩, xs⟩

theorem forget_complete : ∀ (j : JudgmentAt (arities cs (table decl tests) V) B Γ)
    (p : Proved j → Term (ParameterTerms cs B) Γ (P.at V)), forget (complete j p) = j
  | ⟨⟨.inl _, _⟩, _⟩, _ => rfl
  | ⟨⟨.inr _, _⟩, _⟩, _ => rfl

theorem proofOf_complete : ∀ (j : JudgmentAt (arities cs (table decl tests) V) B Γ)
    (p : Proved j → Term (ParameterTerms cs B) Γ (P.at V)) {x}, proofOf (complete j p) = some x →
      ∃ proved, p proved = x
  | ⟨⟨.inl _, _⟩, _⟩, _, _, found => ⟨rfl, Option.some.inj found⟩
  | ⟨⟨.inr _, _⟩, _⟩, _, _, found => by cases found
end Complete

namespace Page
variable {decl tests : Schemes H Relation} (L : Page cs decl tests) (P : ProofSort H)
  [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names)

/-- **Operations for the proofs**: every inference that concludes a proved judgment has one of its own. Its
arguments are the recorded unknowns and the proofs of the premises, and the recorded sorts are its sort
arguments. -/
structure Operations where
  operation : (s : L.Site) → Proved (L.conclusion s) → Occurrence (CollectionSplices.extend cs) (L.Parameters s)
  result : ∀ s proved, Constructor.resultAt (operation s proved) = P.at _
  shown : (s : L.Site) → List (extended (L.frame s) (L.proofs P s)).Names
  arity : ∀ s proved, (operation s proved).arity Constructor.fields =
    (shown s).map (extended (L.frame s) (L.proofs P s)).arity
  distinct : ∀ s s' proved proved', (operation s proved).index = (operation s' proved').index → s = s'
  sorts : ∀ s proved, ∀ u ∈ (L.recorded rest s).sorts, u ∈ (operation s proved).parameters
  terms : ∀ s, ∀ n ∈ (L.recorded rest s).terms, .inl n ∈ shown s
  premises : ∀ s k, .inr k ∈ shown s

namespace Operations
variable {L P rest} (O : L.Operations P rest)

/-- The proof of a conclusion: the operation of the inference at everything that it shows. -/
def term (s : L.Site) (proved : Proved (L.conclusion s)) :
    Term (ParameterTerms (CollectionSplices.extend cs) (extended (L.frame s) (L.proofs P s))) [] (P.at _) :=
  .op (S := ParameterTerms (CollectionSplices.extend cs) (extended (L.frame s) (L.proofs P s)))
    (.inl ⟨.declared (O.operation s proved), O.result s proved⟩)
    (castArgsArity (T := ParameterTerms (CollectionSplices.extend cs) (extended (L.frame s) (L.proofs P s)))
      (O.arity s proved).symm (ownArgs (extended (L.frame s) (L.proofs P s)) (O.shown s)))

/-- The proofs that these operations write. -/
def proofs : L.Proofs P where
  answer s := complete (lifted (L.proofs P s) P 0 (bs := []) (L.conclusion s)) (O.term s)
  forgets _ := forget_complete _ _

theorem skeleton_term (s : L.Site) (proved : Proved (L.conclusion s)) :
    skeleton (O.term s proved) = .node (.inl ⟨_, ⟨.declared (O.operation s proved), O.result s proved⟩⟩)
      (skeletonArgs (ownArgs (extended (L.frame s) (L.proofs P s)) (O.shown s))) := by
  have args := lowerArgs_cast (S := ParameterTerms (CollectionSplices.extend cs)
    (extended (L.frame s) (L.proofs P s))) (O.arity s proved).symm
    (ownArgs (extended (L.frame s) (L.proofs P s)) (O.shown s))
  exact congrArg (fun fields => (SignatureIndexedABT.Term.node
    (.inl ⟨P.at _, ⟨.declared (O.operation s proved), O.result s proved⟩⟩)
    (SignatureIndexedABT.mapFieldHeads ContextualFamily.CommonABT.split fields) :
      SignatureIndexedABT.Term (Head (Constructor.signature (CollectionSplices.extend cs) (L.Parameters s)) ⊕
        (extended (L.frame s) (L.proofs P s)).Names))) args

theorem rigid_term (s : L.Site) (proved : Proved (L.conclusion s)) :
    rigid 0 (skeleton (O.term s proved)) =
      .inl ⟨_, ⟨.declared (O.operation s proved), O.result s proved⟩⟩ :: (O.shown s).map .inr := by
  rw [skeleton_term, rigid, rigid_ownArgs]

theorem proofOf_proofs {s : L.Site} {x} (found : proofOf (O.proofs.answer s) = some x) :
    ∃ proved : Proved (L.conclusion s), O.term s proved = x :=
  proofOf_complete _ _ found

/-- **These proofs are legible**, for every page. -/
theorem legible : L.Legible rest O.proofs where
  rooted := by
    intro s x found
    obtain ⟨proved, rfl⟩ := O.proofOf_proofs found
    rw [O.skeleton_term]
    rfl
  distinct := by
    intro s s' x x' found found' same
    obtain ⟨proved, rfl⟩ := O.proofOf_proofs found
    obtain ⟨proved', rfl⟩ := O.proofOf_proofs found'
    rw [O.skeleton_term, O.skeleton_term] at same
    exact O.distinct s s' proved proved' (Option.some.inj same)
  sorts := by
    intro s x found u mem
    obtain ⟨proved, rfl⟩ := O.proofOf_proofs found
    rw [O.rigid_term]
    exact List.mem_append_left _ (O.sorts s proved u mem)
  terms := by
    intro s x found n mem
    obtain ⟨proved, rfl⟩ := O.proofOf_proofs found
    rw [O.rigid_term]
    exact List.mem_filterMap.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (O.terms s n mem)), rfl⟩
  premises := by
    intro s x found k
    obtain ⟨proved, rfl⟩ := O.proofOf_proofs found
    rw [O.rigid_term]
    exact List.mem_filterMap.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (O.premises s k)), rfl⟩

end Operations
end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
