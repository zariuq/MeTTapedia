module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.PagesByReadings
public import Mettapedia.GSLT.Compilation.Correctness.ModelsOfDefinitions
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public import Mettapedia.Tools.KernelReflexivity

/-!
# Why the sort of proofs is new

A declared judgment is derivable exactly when it has a proof, whatever the sort of the proofs is (`derivesWith_iff` in
`CheckedPages`). For an equation `l == r` this is false: an equation has no proof, so nothing records that a derivation
has used the variable for the proof of a hypothesis. If that variable has a sort that the definition speaks about, more
equations can be derived.

The theory `Inhabited` of `PremiseShapes.module` has a sort `Proof` without a closed term, two terms `left` and `right`,
two judgments `supposed()` and `shown()`, and the one inference `Use . t:Proof |- shown()`: there is something of the
sort `Proof`. `definition` has one inference more, an equation that the syntax of a module cannot write: from `shown()`
under the hypothesis `supposed()` follows `left == right`.

Let the proofs be of the sort `Proof`. The page with proofs asks for `shown()` in a context with a variable for the
proof of `supposed()`. That variable is something of the sort `Proof`, so the page derives `left == right`
(`checker_derives`). The definition does not (`definition_does_not`): it has a model in which `Proof` is empty. This is
so for every way of writing the proofs (`old_sort_fails`), and there is one (`has_proofs`).

The computed checker has a new sort for the proofs. It is right for this definition too, and it does not accept
`left == right` (`computed_checker_refuses`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofsOfAnOldSort

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext atContext_strict)
open ParametricSource (objects relations arities frame)
open SuppliedJudgments (renamed answer)
open FamilyFormation

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_theory "PremiseShapes.module" Inhabited
end

/-! ## The definition -/

def families : List ParametricDecode.Family := [⟨.plain "Term", []⟩, ⟨.plain "Proof", []⟩]

abbrev H : Sorts := ParametricDecode.heads families

variable {U V : Type}

def term : Ty H U := .con "Term" [] rfl

/-- A sort without a closed term. -/
def proof : Ty H U := .con "Proof" [] rfl

/-- The proofs are of this sort. -/
def proofs : ProofSort H := ⟨"Proof", rfl⟩

def operations : List (Scheme H Constructor) :=
  [⟨[], .nil, ⟨Pattern.literalHead "left", [], term, [.terminal "left"]⟩⟩,
   ⟨[], .nil, ⟨Pattern.literalHead "right", [], term, [.terminal "right"]⟩⟩]

def judgments : List (Scheme H ParametricDecode.Judgment) :=
  [⟨[], .nil, ⟨⟨"supposed", [], []⟩, .ordinary⟩⟩, ⟨[], .nil, ⟨⟨"shown", [], []⟩, .ordinary⟩⟩]

/-- `Use . t:Proof |- shown()`. -/
def use : Scheme H ParametricDecode.Rule where
  names := []
  distinct := .nil
  body := { label := "Use", context := [("t", proof)], hypotheses := [], goal := .judgment ⟨"shown", []⟩ }

/-- From `shown()` under the hypothesis `supposed()` follows `left == right`. -/
def same : Scheme H ParametricDecode.Rule where
  names := []
  distinct := .nil
  body :=
    { label := "Same"
      context := []
      hypotheses := [.assuming ⟨"supposed", []⟩ [.call ⟨"shown", []⟩]]
      goal := .equation (.apply (Pattern.literalHead "left") []) (.apply (Pattern.literalHead "right") []) }

/-- What the file says. -/
abbrev inhabited : ParametricDecode.Declarations H := ⟨operations, judgments, [use]⟩

/-- The same with the equation. -/
abbrev definition : ParametricDecode.Declarations H := ⟨operations, judgments, [use, same]⟩

/-- **The definition without the equation is the theory in the file.** -/
theorem inhabited_read :
    ParametricDeclarations.readNamed [] Inhabited.module = .ok ⟨["Inhabited"], ⟨families, inhabited⟩⟩ := by
  kernel_reflexivity

section Terms
variable {F : Frame (objects definition U)} {Γ : List (Ty H U)}

/-- Terms of the definition over the names of a frame. -/
abbrev Tm (F : Frame (objects definition U)) (Γ : List (Ty H U)) (a : Ty H U) :=
  Term (ParametricSource.ParameterTerms (ParametricSource.constructors definition) F) Γ a

/-- Its judgments, together with the claims about computation. -/
abbrev J (F : Frame (objects definition U)) (Γ : List (Ty H U)) := JudgmentAt (arities definition U) F Γ

/-- The sort arguments of what has no sort parameters. -/
abbrev noSorts : Parameter [] → Ty H U :=
  fun x => ([] : List (Ty H U)).get ⟨([] : List String).idxOf x.val, List.idxOf_lt_length_of_mem x.property⟩

theorem noSorts_eq (τ : Parameter [] → Ty H U) : τ = noSorts := funext fun x => absurd x.property List.not_mem_nil

def leftAt (τ : Parameter [] → Ty H U) : Tm F Γ term := .op (.inl ⟨.declared ⟨.inl (0 : Fin 2), τ⟩, rfl⟩) .nil
def rightAt (τ : Parameter [] → Ty H U) : Tm F Γ term := .op (.inl ⟨.declared ⟨.inl (1 : Fin 2), τ⟩, rfl⟩) .nil
def left : Tm F Γ term := leftAt noSorts
def right : Tm F Γ term := rightAt noSorts

/-- `supposed()`. -/
def supposedAt (τ : Parameter [] → Ty H U) : DeclaredAt definition F Γ := ⟨⟨(0 : Fin 2), τ⟩, .nil⟩
/-- `shown()`. -/
def shownAt (τ : Parameter [] → Ty H U) : DeclaredAt definition F Γ := ⟨⟨(1 : Fin 2), τ⟩, .nil⟩

theorem shownAt_eq (τ : Parameter [] → Ty H U) : shownAt (F := F) (Γ := Γ) τ = shownAt noSorts :=
  congrArg shownAt (noSorts_eq τ)

/-- `l == r` with given sorts of its two sides. -/
def equationAt (τ : Parameter ["A", "B"] → Ty H U) (l : Tm F Γ (τ ⟨"A", by decide⟩)) (r : Tm F Γ (τ ⟨"B", by decide⟩)) :
    J F Γ :=
  ⟨⟨.inr (.holds .equation), τ⟩, .cons (bs := []) l (.cons (bs := []) r .nil)⟩

/-- `left == right`. -/
def leftIsRight : J F Γ := equation (cs := ParametricSource.constructors definition) (js := judgments) left right

theorem equationAt_eq (τ : Parameter ["A", "B"] → Ty H U) (h : τ = fun _ => term) (l : Tm F Γ (τ ⟨"A", by decide⟩))
    (r : Tm F Γ (τ ⟨"B", by decide⟩)) (hl : HEq l (left (F := F) (Γ := Γ))) (hr : HEq r (right (F := F) (Γ := Γ))) :
    equationAt τ l r = leftIsRight := by
  subst h; cases hl; cases hr; rfl
end Terms

/-! ## Its readings -/

/-- `t` is used as it is, without arguments. -/
def useScope : ParametricSource.Environment definition (Parameter []) :=
  ⟨[("t", proof)], [("t", 0)], [("t", ⟨[], [], List.suffix_rfl⟩)]⟩

def useReading : Reading definition := .mk [] useScope ([], stated (shownAt noSorts))

/-- The premise `shown()` has the hypothesis `supposed()`. -/
def sameReading : Reading definition :=
  .mk [] ⟨[], [], []⟩ ([.claim ⟨[], [stated (supposedAt noSorts)], stated (shownAt noSorts)⟩],
    equationAt (fun x => if x.val = "A" then term else term) left right)

theorem read : readings definition = .ok [useReading, sameReading] := by kernel_rfl

/-- **The definition passes the check**: all its premises are judgments. -/
theorem definition_fits : fits definition = true := by kernel_rfl

/-! ## The page with proofs derives `left == right` -/

section Derivability
variable [DecidableEq V] {B : Frame (objects definition V)} {W : (pageOf definition).Proofs proofs}
  {D : Query (table (withProofs proofs (declared judgments)) (claims H)) B → Prop} {Ω : List (Ty H V)}

omit [DecidableEq V] in
/-- With something of the sort `Proof`, some proof shows `shown()`. -/
theorem use_derives (closed : (pageOf definition).ClosedWithProofs B W D)
    (hs : Facts (table (withProofs proofs (declared judgments)) (claims H)) B Ω) (t : Tm B Ω proof) :
    ∃ p, D ⟨Ω, hs, asked p (shownAt noSorts)⟩ := by
  obtain ⟨j', same, derived⟩ := checker_inference read W closed (r := useReading) (List.mem_cons_self ..) Ω noSorts
    (one (kernel! t)) hs (fun _ mem => absurd mem List.not_mem_nil) (fun _ mem => absurd mem List.not_mem_nil)
  have concluded : answer (rs := table (declared judgments) (claims H)) noSorts (one (kernel! t))
      ((single useReading).conclusion ()) = plain (shownAt (F := B) (Γ := Ω) noSorts) :=
    (congrArg (supply _ (unit B) (empty B)) (atContext_strict noSorts _)).trans
      (.trans (by kernel_rfl) (congrArg plain (shownAt_eq fun x => (noSorts x).subst noSorts)))
  obtain ⟨p, rfl⟩ := forget_eq_plain (same.trans concluded)
  exact ⟨p, derived⟩

set_option smartUnfolding false in
/-- **With proofs of the sort `Proof`, `left == right` is derivable**, in every context and with every further
inferences: the variable for the proof of `supposed()` is something of the sort `Proof`. -/
theorem checker_derives (W : (pageOf definition).Proofs proofs) (C : GuardedPremises.Interpretation B)
    (I : Instances (table (withProofs proofs (declared judgments)) (claims H)) B)
    (hs : Facts (table (withProofs proofs (declared judgments)) (claims H)) B Ω) :
    DerivesWith ((pageOf definition).checker W) B C I ⟨Ω, hs, tested (equal left right)⟩ := by
  have closed := ((pageOf definition).closed_checker B C W _).mp
    (derivesWith_closed ((pageOf definition).checker W) B C I).1
  let θ : (single sameReading).Values B Ω () noSorts := fun i => Fin.elim0 (kernel! i)
  obtain ⟨j', same, derived⟩ := checker_inference read W closed (r := sameReading)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) Ω noSorts θ hs (fun a mem => by
      obtain rfl : a = ⟨[], [plain (supposedAt noSorts)], shownAt noSorts⟩ := List.mem_singleton.mp mem
      obtain ⟨p, derived⟩ := use_derives closed (provedFacts noSorts [plain (supposedAt noSorts)] θ hs)
        (kernel! (Term.var .zero : Tm B (proof :: Ω) proof))
      refine ⟨p, ?_⟩
      have shown_there : renamed (across proofs noSorts 1 [])
          (SuppliedJudgments.read (rs := declared judgments) noSorts θ [] (shownAt noSorts)) = shownAt noSorts :=
        .trans (by kernel_rfl) (shownAt_eq fun x => (noSorts x).subst noSorts)
      exact shown_there ▸ derived) (fun _ mem => absurd mem List.not_mem_nil)
  have concluded : answer (rs := table (declared judgments) (claims H)) noSorts θ ((single sameReading).conclusion ()) =
      tested (equal (left (F := B) (Γ := Ω)) right) := by
    refine (congrArg (supply _ (unit B) (empty B)) (atContext_strict noSorts _)).trans ?_
    have ends : (fun y : Parameter ["A", "B"] => (if y.val = "A" then (term : Ty H (Parameter [])) else term).subst
        (noSorts (U := V))) = fun _ => term :=
      funext fun y => (congrArg (Ty.subst noSorts) (ite_self (c := y.val = "A") _)).trans (by kernel_rfl)
    let there : Parameter [] → Ty H V := fun x => (noSorts x : Ty H (Parameter [])).subst noSorts
    have found := equationAt_eq (F := B) (Γ := Ω) _ ends (kernel! leftAt (F := B) (Γ := Ω) there)
      (kernel! rightAt (F := B) (Γ := Ω) there)
      (HEq.trans (b := leftAt (F := B) (Γ := Ω) there) (kernel! HEq.refl (leftAt (F := B) (Γ := Ω) there))
        (heq_of_eq (congrArg leftAt (noSorts_eq _))))
      (HEq.trans (b := rightAt (F := B) (Γ := Ω) there) (kernel! HEq.refl (rightAt (F := B) (Γ := Ω) there))
        (heq_of_eq (congrArg rightAt (noSorts_eq _))))
    exact kernel! found
  exact forget_eq_tested (same.trans concluded) ▸ derived
end Derivability

/-! ## A model in which `Proof` is empty -/

namespace EmptySort
open TypeModel (Valuation)

/-- The values of a sort: none for `Proof`, two for every other declared sort. -/
def values : SortExpr V → Type
  | .param _ => Unit
  | .con name _ => if name = "Proof" then Empty else Bool
  | .arrow a b => values a → values b
  | .multiBinder _ => Empty
  | .collection _ _ => Unit

/-- No names besides the operations. -/
def noNames (V : Type) : Frame (objects definition V) := ⟨Empty, nofun⟩

/-- The signature of the terms, without unknowns. -/
abbrev Sig (V : Type) := ParametricSource.ParameterTerms (ParametricSource.constructors definition) (noNames V)

/-- `left` and `right` have different values. -/
def operation : {s : Ty H V} → (o : (Sig V).Op s) →
    TypeModel.ArgumentValues (fun s : Ty H V => values s.expr) ((Sig V).arity o) → values s.expr
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, _⟩, rfl⟩, _ => kernel! true
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, _⟩, rfl⟩, _ => kernel! false
  | _, .inl ⟨.declared ⟨.inl ⟨_ + 2, h⟩, _⟩, _⟩, _ => absurd h (by show ¬ _ + 2 < 2; omega)
  | _, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩, _ => ()
  | _, .inl ⟨.lambda _ _, rfl⟩, args => fun x => args.1 (Valuation.nil.cons x)
  | _, .inl ⟨.multiLambda _ _ _, rfl⟩, _ => fun e => nomatch e
  | _, .inl ⟨.substitute _ _, rfl⟩, args => args.1 (Valuation.nil.cons (args.2.1 Valuation.nil))
  | _, .inl ⟨.collection _ _ _, rfl⟩, _ => ()
  | _, .inr (.mk i), _ => nomatch i

def model (V : Type) : TypeModel (Sig V) := ⟨fun s => values s.expr, operation⟩

/-- `supposed()` is true, `shown()` is not, and an equation is true if both sides have the same value. The definition
does not use the other claims about computation. Here they count as true. -/
def truth : DefinitionModel.Truth (model V) (relations definition)
  | ⟨.inl ⟨1, _⟩, _⟩, _ => False
  | ⟨.inr (.holds .equation), _⟩, args => HEq (args.1 Valuation.nil) (args.2.1 Valuation.nil)
  | _, _ => True

theorem means : DefinitionModel.EqualityMeansEqual (truth (V := V)) := fun {Γ _} l r ρ => by
  have computed : DefinitionModel.Holds truth ρ
      (equation (cs := ParametricSource.constructors definition) (js := judgments) (Γ := Γ) l r) =
        HEq ((model V).eval l ρ) ((model V).eval r ρ) := by kernel_rfl
  exact (iff_of_eq computed).trans heq_iff_eq

variable [DecidableEq V] (C : GuardedPremises.Interpretation (noNames V))

/-- **Both inferences hold in the model**: there is nothing of the sort `Proof`, and `shown()` does not follow from
`supposed()`. -/
theorem inferences_hold : ∀ r ∈ [useReading, sameReading],
    r.Holds (noNames V) C (DefinitionModel.Valid (truth (V := V))) := by
  refine List.forall_mem_cons.mpr ⟨fun Ω σ θ hs _ ρ _ => ?_,
    List.forall_mem_singleton.mpr fun Ω σ θ hs premises ρ given => ?_⟩
  · let t : Tm (noNames V) Ω proof := kernel! θ (0 : Fin 1)
    exact ((kernel! (model V).eval t ρ : Empty)).elim
  · have asked : DefinitionModel.Valid (truth (V := V))
        ⟨Ω, stated (supposedAt noSorts) :: hs, stated (shownAt noSorts)⟩ := by
      refine (premise_strict σ θ hs _ ?_).mp (premises _ (List.mem_singleton_self _))
      exact .trans (by kernel_rfl) (query (congrArg₂ List.cons
        (congrArg (fun τ => stated (supposedAt τ)) (noSorts_eq fun x => (noSorts x).subst σ)) (writtenHyps_eq hs))
        (congrArg stated (shownAt_eq fun x => (noSorts x).subst σ)))
    exact (asked ρ (List.forall_mem_cons.mpr ⟨trivial, given⟩) : False).elim

omit [DecidableEq V] in
/-- In the model `left` is not `right`. -/
theorem equation_false : ¬ DefinitionModel.Valid (truth (V := V)) ⟨[], [], leftIsRight⟩ := fun valid =>
  Bool.noConfusion (kernel! (means left right Valuation.nil).mp
    (valid Valuation.nil fun _ mem => absurd mem List.not_mem_nil) : true = false)
end EmptySort

/-! ## With proofs of an old sort, and with proofs of a new one -/

section OldSort
variable [DecidableEq V] (C : GuardedPremises.Interpretation (EmptySort.noNames V))

/-- **The definition does not derive `left == right`**, also not with the inferences of equality. -/
theorem definition_does_not :
    ¬ DerivesWith (reconstructed definition) (EmptySort.noNames V) C EqualityLaw ⟨[], [], leftIsRight⟩ :=
  DefinitionModel.not_derivable read C EmptySort.means (EmptySort.inferences_hold C) EmptySort.equation_false

set_option smartUnfolding false in
/-- **For an equation the theorem is false if the proofs have an old sort**, with and without equality. In every way of
writing proofs of the sort `Proof`, the page with proofs derives `left == right` already without the inferences of
equality, and the definition does not derive it with them. -/
theorem old_sort_fails (W : (pageOf definition).Proofs proofs) :
    (∃ j', judged j' = (leftIsRight (F := EmptySort.noNames V) (Γ := [])) ∧
        DerivesOf ((pageOf definition).checker W) (EmptySort.noNames V) C ⟨[], [], j'⟩) ∧
      ¬ DerivesWith (reconstructed definition) (EmptySort.noNames V) C EqualityLaw ⟨[], [], leftIsRight⟩ :=
  ⟨⟨_, rfl, (derivesWith_none _ C _).mp (checker_derives W C _ [])⟩, definition_does_not C⟩

/-- What a proof of the conclusion of `Use` is written with: its unknown `t`. -/
abbrev UseTerms :=
  ParametricSource.ParameterTerms (ParametricSource.constructors definition)
    (extended ((single useReading).frame ()) ((single useReading).proofs proofs ()))

/-- There is a way of writing the proofs: the proof that `Use` makes is the term `t` that it is given. -/
theorem has_proofs : Nonempty ((pageOf definition).Proofs proofs) :=
  proofs_of_readings read proofs <| List.forall_mem_cons.mpr
    ⟨⟨fun _ => kernel! Term.op (S := UseTerms) (Γ := []) (.inr (.mk (.inl (kernel! (0 : Fin 1)))))
        (kernel! (Args.nil : Args UseTerms [] []))⟩,
      List.forall_mem_singleton.mpr ⟨fun proved => absurd proved Bool.false_ne_true⟩⟩

/-- **The computed checker does not accept `left == right`.** Its proofs have a new sort. -/
theorem computed_checker_refuses {name : String} (fresh : H name = none)
    (C' : GuardedPremises.Interpretation (checkerFrame definition fresh (EmptySort.noNames V))) :
    ¬ Checked definition fresh C' ⟨[], [], leftIsRight⟩ := fun accepted => by
  obtain ⟨C⟩ := exists_interpretation (EmptySort.noNames V)
  exact definition_does_not C ((checked_iff definition_fits fresh term C C' _).mp accepted)
end OldSort

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofsOfAnOldSort
