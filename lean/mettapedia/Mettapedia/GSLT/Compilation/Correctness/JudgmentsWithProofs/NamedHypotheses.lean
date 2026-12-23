module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Provability
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordedInstances
public import Mettapedia.OSLF.Syntax.Strengthening

/-!
# Hypotheses with variables for their proofs

A premise is asked under hypotheses, and each of them has a variable for its proof. `Named` says that every
proof among some hypotheses is a variable, and that different hypotheses have different variables. It holds
for no hypotheses, and it stays true on the way up through the premises of an inference (`Named.further`).

The contexts of a premise depend on the sorts that are chosen for the inference. `Front` describes the
variables for the proofs without them, so that two uses of one inference can be compared
(`answers_alike`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (lower lower_injective)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Input)

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {P : ProofSort H} {B : Frame (Constructor.signature cs V)} {Γ Δ Ω : List (Ty H V)}

/-! ## The proof that a judgment carries -/

section Carried

/-- The first argument. -/
def first {S : Signature} {Γ : Ctx S} {s : S.Srt} {as : List (MetaArity S)} :
    Args S (([], s) :: as) Γ → Term S Γ s
  | .cons x _ => x

/-- The proof of a judgment; a test has none. -/
def proofOf : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ →
    Option (Term (ParameterTerms cs B) Γ (P.at V))
  | ⟨⟨.inl _, _⟩, xs⟩ => some (first (S := ParameterTerms cs B) xs)
  | ⟨⟨.inr _, _⟩, _⟩ => none

theorem plain_injective :
    Function.Injective (plain (cs := cs) (decl := decl) (tests := tests) (B := B) (Γ := Γ)) := by
  rintro ⟨⟨i, τ⟩, xs⟩ ⟨⟨k, μ⟩, ys⟩ same
  cases same
  rfl

/-- A judgment that carries a proof is a proved judgment with this proof. -/
theorem exists_asked {j' : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ}
    {t : Term (ParameterTerms cs B) Γ (P.at V)} (carries : proofOf j' = some t) :
    ∃ j : JudgmentAt (arities cs decl V) B Γ, j' = asked t j := by
  obtain ⟨⟨i, τ⟩, xs⟩ := j'
  cases i with
  | inl i =>
      obtain ⟨x, same⟩ := exists_first (S := ParameterTerms cs B) (s := P.at V)
        (as := arities cs decl V ⟨i, τ⟩) xs
      have found : x = t := by
        rw [same] at carries
        exact Option.some.inj carries
      exact ⟨⟨⟨i, τ⟩, rest (S := ParameterTerms cs B) xs⟩, by
        rw [← found]
        exact congrArg (JudgmentAt.mk _) same⟩
  | inr e => cases carries

theorem asked_inj {t t' : Term (ParameterTerms cs B) Γ (P.at V)} {j j' : JudgmentAt (arities cs decl V) B Γ}
    (same : asked (tests := tests) t j = asked t' j') : t = t' ∧ j = j' :=
  ⟨Option.some.inj ((congrArg proofOf same : _)), plain_injective (tests := tests) (congrArg forget same)⟩

/-- A decorated judgment carries the proof that it is given. -/
theorem decorate_eq_asked {t t' : Term (ParameterTerms cs B) Γ (P.at V)}
    {x : JudgmentAt (arities cs (table decl tests) V) B Γ} {j : JudgmentAt (arities cs decl V) B Γ}
    (same : decorate t x = asked t' j) : t = t' ∧ x = plain j := by
  have judged : x = plain j := (forget_decorate t x).symm.trans (congrArg forget same)
  subst judged
  exact ⟨(asked_inj (j := j) same).1, rfl⟩

theorem proofOf_renamed (r : Ren (ParameterTerms cs B) Γ Δ) :
    ∀ j : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ,
      proofOf (renamed r j) = (proofOf j).map (rename r)
  | ⟨⟨.inl i, τ⟩, xs⟩ => by
      obtain ⟨x, same⟩ := exists_first (S := ParameterTerms cs B) (s := P.at V)
        (as := arities cs decl V ⟨i, τ⟩) xs
      rw [same]
      rfl
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

/-- Renaming a judgment renames its proof. -/
theorem renamed_eq_asked {r : Ren (ParameterTerms cs B) Γ Δ}
    {h : JudgmentAt (arities cs (table (withProofs P decl) tests) V) B Γ}
    {t : Term (ParameterTerms cs B) Δ (P.at V)} {j : JudgmentAt (arities cs decl V) B Δ}
    (same : renamed r h = asked t j) :
    ∃ t₀ j₀, h = asked t₀ j₀ ∧ t = rename r t₀ ∧ j = renamed r j₀ := by
  have carried := (proofOf_renamed r h).symm.trans (congrArg proofOf same)
  obtain ⟨t₀, found, renames⟩ := Option.map_eq_some_iff.mp carried
  obtain ⟨j₀, rfl⟩ := exists_asked found
  exact ⟨t₀, j₀, rfl, renames.symm, ((asked_inj (t := rename r t₀) (j := renamed r j₀) same).2).symm⟩

theorem renamed_injective {rs : Schemes H Relation} {r : Ren (ParameterTerms cs B) Γ Δ} (back : Strengthener r)
    {j j' : JudgmentAt (arities cs rs V) B Γ} (same : renamed r j = renamed r j') : j = j' := by
  obtain ⟨h, xs⟩ := j
  obtain ⟨h', xs'⟩ := j'
  simp only [renamed, JudgmentAt.mk.injEq] at same
  obtain ⟨rfl, args⟩ := same
  exact congrArg _ (renameArgs_injective back (eq_of_heq args))
end Carried

/-! ## Variables for proofs, in front of a context -/

/-- A context with `m` variables for proofs. -/
structure Front (P : ProofSort H) (m : Nat) (c Ω : List (Ty H V)) where
  context : List (Ty H V)
  past : ∀ s, Var (c ++ Ω) s → Var (context ++ Ω) s
  proof : Fin m → Var (context ++ Ω) (P.at V)

namespace Front
variable {m : Nat} {c : List (Ty H V)}

def next (F : Front P m c Ω) : Front P (m + 1) c Ω where
  context := P.at V :: F.context
  past s v := .succ (F.past s v)
  proof i := match i with
    | ⟨0, _⟩ => .zero
    | ⟨i + 1, h⟩ => .succ (F.proof ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- The variables for the proofs stand in front of the context. -/
def standard (P : ProofSort H) : (m : Nat) → (c Ω : List (Ty H V)) → Front P m c Ω
  | 0, c, _ => ⟨c, fun _ v => v, fun i => i.elim0⟩
  | m + 1, c, Ω => (standard P m c Ω).next

/-- The variables that a premise gets, after the change of sorts. -/
def changed (P : ProofSort H) (σ : U → Ty H V) (m : Nat) (bs : List (Ty H U)) (Ω : List (Ty H V)) :
    Front P m (bs.map (Ty.subst σ)) Ω :=
  ⟨(guarded P m bs).map (Ty.subst σ), across P σ m bs,
    fun i => image σ (guarded P m bs) _ (proofVar P m bs i)⟩

/-- They depend on the sorts only through the context. -/
theorem changed_eq (σ : U → Ty H V) : ∀ (m : Nat) (bs : List (Ty H U)),
    changed P σ m bs Ω = standard P m (bs.map (Ty.subst σ)) Ω
  | 0, bs => congrArg (Front.mk _ _) (funext fun i => i.elim0)
  | m + 1, bs => by
      refine Eq.trans ?_ (congrArg next (changed_eq σ m bs))
      refine congrArg (Front.mk _ _) (funext fun i => ?_)
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨i + 1, h⟩ => rfl

/-- A variable of the context can be told from the variables for proofs. -/
def back (B : Frame (Constructor.signature cs V)) :
    (m : Nat) → Strengthener (S := ParameterTerms cs B) (standard P m c Ω).past
  | 0 =>
    { un := fun _ v => some v
      un_rho := fun _ _ => rfl
      rho_un := fun _ _ _ found => (Option.some.inj found).symm }
  | m + 1 =>
    { un := weakenUnStep (S := ParameterTerms cs B) (back B m).un
      un_rho := fun s w => (back B m).un_rho s w
      rho_un := by
        intro s v w found
        cases v with
        | zero => cases found
        | succ v => exact congrArg Var.succ ((back B m).rho_un s v w found) }

theorem proof_injective : ∀ (m : Nat), Function.Injective (standard P m c Ω).proof
  | 0, i, _, _ => i.elim0
  | m + 1, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | m + 1, ⟨0, _⟩, ⟨_ + 1, _⟩, same => by cases same
  | m + 1, ⟨_ + 1, _⟩, ⟨0, _⟩, same => by cases same
  | m + 1, ⟨i + 1, h⟩, ⟨k + 1, h'⟩, same => by
      have : (⟨i, Nat.lt_of_succ_lt_succ h⟩ : Fin m) = ⟨k, Nat.lt_of_succ_lt_succ h'⟩ :=
        proof_injective m (Var.succ.inj same)
      exact Fin.ext (congrArg Nat.succ (Fin.mk.inj this))

/-- A variable for a proof is not one of the surroundings. -/
theorem proof_ne_weakenVar : ∀ (m : Nat) (i : Fin m) (v : Var Ω (P.at V)),
    (standard P m c Ω).proof i ≠ weakenVar (S := ParameterTerms cs B) (standard P m c Ω).context v
  | 0, i, _ => i.elim0
  | _ + 1, ⟨0, _⟩, _ => fun same => by cases same
  | m + 1, ⟨i + 1, h⟩, v => fun same =>
      proof_ne_weakenVar m ⟨i, Nat.lt_of_succ_lt_succ h⟩ v (Var.succ.inj same)

/-- Hypotheses with these variables for their proofs, in front of others. -/
def hypotheses (F : Front P m c Ω) (fs : Fin m → JudgmentAt (arities cs (table decl tests) V) B (c ++ Ω))
    (hs : Facts (table (withProofs P decl) tests) B Ω) :
    Facts (table (withProofs P decl) tests) B (F.context ++ Ω) :=
  List.ofFn (fun i => decorate (.var (F.proof i)) (renamed F.past (fs i))) ++ hs.map (·.weaken F.context)

end Front

/-! ## Named hypotheses -/

/-- Every proof among the hypotheses is a variable, and different hypotheses have different variables. -/
structure Named (hs : Facts (table (withProofs P decl) tests) B Γ) : Prop where
  names : ∀ {t} {j : JudgmentAt (arities cs decl V) B Γ}, asked t j ∈ hs → ∃ v, t = .var v
  distinct : ∀ {t} {j j' : JudgmentAt (arities cs decl V) B Γ}, asked t j ∈ hs → asked t j' ∈ hs → j = j'

theorem Named.nil : Named ([] : Facts (table (withProofs P decl) tests) B Γ) :=
  ⟨fun mem => (List.not_mem_nil mem).elim, fun mem => (List.not_mem_nil mem).elim⟩

/-- **Named hypotheses stay named**, with further hypotheses that have variables of their own. -/
theorem Named.further {hs : Facts (table (withProofs P decl) tests) B Ω} (named : Named hs) {m : Nat}
    {c : List (Ty H V)} (fs : Fin m → JudgmentAt (arities cs (table decl tests) V) B (c ++ Ω)) :
    Named ((Front.standard P m c Ω).hypotheses fs hs) := by
  have cases_ {t} {j : JudgmentAt (arities cs decl V) B ((Front.standard P m c Ω).context ++ Ω)}
      (mem : asked t j ∈ (Front.standard P m c Ω).hypotheses fs hs) :
      (∃ i, .var ((Front.standard P m c Ω).proof i) = t ∧
          renamed (Front.standard P m c Ω).past (fs i) = plain (tests := tests) j) ∨
        ∃ v j₀, asked (.var v) j₀ ∈ hs ∧
          t = .var (weakenVar (S := ParameterTerms cs B) (Front.standard P m c Ω).context v) ∧
          j = renamed (cs := cs) (B := B)
            (fun _ v => weakenVar (S := ParameterTerms cs B) (Front.standard P m c Ω).context v) j₀ := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp mem
      exact .inl ⟨i, decorate_eq_asked same⟩
    · obtain ⟨h, inside, same⟩ := List.mem_map.mp mem
      rw [weaken_eq] at same
      obtain ⟨t₀, j₀, rfl, renames, judged⟩ := renamed_eq_asked same
      obtain ⟨v, rfl⟩ := named.names inside
      exact .inr ⟨v, j₀, inside, renames, judged⟩
  have variables' {v v' : Var ((Front.standard P m c Ω).context ++ Ω) (P.at V)}
      (same : (.var v : Term (ParameterTerms cs B) _ (P.at V)) = .var v') : v = v' := by
    cases same
    rfl
  constructor
  · intro t j mem
    rcases cases_ mem with ⟨i, rfl, _⟩ | ⟨v, j₀, _, rfl, _⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · intro t j j' mem mem'
    rcases cases_ mem with ⟨i, rfl, judged⟩ | ⟨v, j₀, inside, rfl, rfl⟩ <;>
      rcases cases_ mem' with ⟨i', same, judged'⟩ | ⟨v', j₁, inside', same, rfl⟩
    · obtain rfl := Front.proof_injective m (variables' same)
      exact plain_injective (tests := tests) (judged.symm.trans judged')
    · exact absurd (variables' same) (Front.proof_ne_weakenVar m i v')
    · exact absurd (variables' same) (Front.proof_ne_weakenVar m i' v)
    · have : v = v' := by
        have := (Strengthener.ofWeakenPrefix (ParameterTerms cs B) (Front.standard P m c Ω).context).un_rho _ v
        rw [variables' same, (Strengthener.ofWeakenPrefix (ParameterTerms cs B)
          (Front.standard P m c Ω).context).un_rho _ v'] at this
        exact (Option.some.inj this).symm
      subst this
      rw [named.distinct inside inside']

/-! ## Two uses of a premise -/

/-- **Equal requests with equal proofs have equal answers**, when a proof of the first has one statement. -/
theorem answers_alike {X : Type} (hyps : List X) {c c' : List (Ty H V)}
    {f : X → JudgmentAt (arities cs (table decl tests) V) B (c ++ Ω)}
    {f' : X → JudgmentAt (arities cs (table decl tests) V) B (c' ++ Ω)}
    {F : Front P hyps.length c Ω} {F' : Front P hyps.length c' Ω}
    (standard : F = .standard P hyps.length c Ω) (standard' : F' = .standard P hyps.length c' Ω)
    {t : Term (ParameterTerms cs B) (F.context ++ Ω) (P.at V)}
    {t' : Term (ParameterTerms cs B) (F'.context ++ Ω) (P.at V)}
    (proofs : lower (S := ParameterTerms cs B) t = lower (S := ParameterTerms cs B) t')
    {x : JudgmentAt (arities cs decl V) B (c ++ Ω)} {x' : JudgmentAt (arities cs decl V) B (c' ++ Ω)}
    {D : Query (table (withProofs P decl) tests) B → Prop} (hs : Facts (table (withProofs P decl) tests) B Ω)
    (unique : ∀ j', D ⟨_, F.hypotheses (fun i => f (hyps.get i)) hs, asked t j'⟩ → renamed F.past x = j')
    (second : D ⟨_, F'.hypotheses (fun i => f' (hyps.get i)) hs, asked t' (renamed F'.past x')⟩)
    (alike : (⟨c ++ Ω, hyps.map f ++ ([] : Facts (table decl tests) B Ω).map (·.weaken c)⟩ :
      Input (table decl tests) B) =
        ⟨c' ++ Ω, hyps.map f' ++ ([] : Facts (table decl tests) B Ω).map (·.weaken c')⟩) :
    (⟨c ++ Ω, hyps.map f ++ ([] : Facts (table decl tests) B Ω).map (·.weaken c), plain x⟩ :
      Query (table decl tests) B) =
        ⟨c' ++ Ω, hyps.map f' ++ ([] : Facts (table decl tests) B Ω).map (·.weaken c'), plain x'⟩ := by
  obtain ⟨contexts, lists⟩ := Sigma.mk.inj_iff.mp alike
  obtain rfl := List.append_cancel_right contexts
  have pointwise : ∀ h ∈ hyps, f h = f' h := by
    have := eq_of_heq lists
    simp only [List.map_nil, List.append_nil] at this
    exact List.map_inj_left.mp this
  have functions : (fun i => f (hyps.get i)) = fun i => f' (hyps.get i) :=
    funext fun i => pointwise _ (List.get_mem _ i)
  subst standard
  subst standard'
  obtain rfl := lower_injective (S := ParameterTerms cs B) _ _ proofs
  rw [← functions] at second
  obtain rfl := renamed_injective (Front.back B _) (unique _ second)
  rw [List.map_congr_left pointwise]

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
