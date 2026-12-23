module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamedHypotheses

/-!
# A variable for the proof of each hypothesis

`assumed P hs` are the hypotheses `hs` with the variables `h₁, …, hₙ` for their proofs, in the context that has these
variables in front. So the sequent with the hypotheses `assumed P hs` and the conclusion `p : j` says that `p` is a proof
of `j` from proofs of `hs`. These hypotheses are named (`assumed_named`).

Two theorems say how a derivation is used in another place. After a substitution it stays a derivation, and under more
hypotheses (`Page.derivesWith_moved`). A hypothesis that is derivable there need not be assumed (`Page.derivesWith_cut`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query unit)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith derivesWith_closed)

variable {H : Sorts} {V : Type}

/-- Renaming is substituting variables. -/
theorem renamed_eq_moved {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
    {Γ Δ : List (Ty H V)} (r : Ren (ParameterTerms cs B) Γ Δ) (j : JudgmentAt (arities cs rs V) B Γ) :
    renamed r j = moved (fun s v => .var (r s v)) j :=
  (congrArg (renamed r) (moved_unit j).symm).trans (renamed_moved (unit B) r j)

/-! ## Substitution in derivations -/

section Substitution
variable [DecidableEq V] {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (L : Page cs decl tests)
  (C : GuardedPremises.Interpretation B) (E : Laws tests B) (stable : E.Stable)

include stable in
/-- The induction for the two theorems below. `G hs j` is what is known of the hypotheses of a derivation at the place
where it is used: it holds of what is assumed there, it stays true below further variables, and it is enough to derive
`j`. -/
theorem Page.derivesWith_known
    (G : ∀ {Δ : List (Ty H V)}, Facts (table decl tests) B Δ →
      JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Δ → Prop)
    (assumed : ∀ {Δ : List (Ty H V)} {hs : Facts (table decl tests) B Δ} {j}, j ∈ hs → G hs j)
    (below : ∀ {Δ : List (Ty H V)} {hs : Facts (table decl tests) B Δ} {j} (bs : List (Ty H V))
      {hs' : Facts (table decl tests) B (bs ++ Δ)}, (∀ h ∈ hs, h.weaken bs ∈ hs') → G hs j → G hs' (j.weaken bs))
    (enough : ∀ {Δ : List (Ty H V)} {hs : Facts (table decl tests) B Δ} {j}, G hs j →
      DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs, j⟩)
    {q : Query (table decl tests) B} (derived : DerivesWith L.logic B C (E.instances decl) q) :
    ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (hs' : Facts (table decl tests) B Δ),
      (∀ h ∈ q.hypotheses, G hs' (moved δ h)) →
        DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs', moved δ q.conclusion⟩ := by
  obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C (E.instances decl)
  have rules := (L.closed_logic B C _).mp closed
  refine derived (fun q => ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (hs' : Facts (table decl tests) B Δ),
      (∀ h ∈ q.hypotheses, G hs' (moved δ h)) →
        DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs', moved δ q.conclusion⟩)
    ((L.closed_logic B C _).mpr ⟨?_, ?_⟩) ?_
  · intro Γ hs j mem Δ δ hs' given
    exact enough (given j mem)
  · intro s Ω σ θ hs asks checks Δ δ hs' given
    have one {bs : List (Ty H (L.Parameters s))} (hyps j)
        (known : ∀ (Δ : List (Ty H V)) (δ : Local B (premise (rs := table decl tests) (A := L.frame s)
          (bs := bs) σ hyps j θ hs).context Δ) (hs' : Facts (table decl tests) B Δ),
          (∀ h ∈ (premise σ hyps j θ hs).hypotheses, G hs' (moved δ h)) →
            DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs', moved δ (premise σ hyps j θ hs).conclusion⟩) :
        DerivesWith L.logic B C (E.instances decl) (premise σ hyps j (push δ θ) hs') := by
      have derived := known _ (liftSub δ (bs.map (Ty.subst σ))) (premise σ hyps j (push δ θ) hs').hypotheses
        fun h mem => by
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
            exact assumed (List.mem_append_left _ (List.mem_map.mpr ⟨k, inside, read_push σ θ δ bs k⟩))
          · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
            exact cast (congrArg (G _) (moved_weaken δ (bs.map (Ty.subst σ)) k).symm)
              (below _ (fun _ there => List.mem_append_right _ (List.mem_map_of_mem there)) (given k inside))
      exact cast (congrArg (fun j' => DerivesWith L.logic B C (E.instances decl)
        ⟨_, (premise σ hyps j (push δ θ) hs').hypotheses, j'⟩) (read_push σ θ δ bs j).symm) derived
    have made := rules.rule s σ (push δ θ) hs' (fun a mem => one _ _ (asks a mem)) fun c mem => one _ _ (checks c mem)
    exact cast (congrArg (fun j' => DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs', j'⟩)
      (answer_push σ θ δ (L.conclusion s))) made
  · intro ps q instanced all Δ δ hs' given
    obtain ⟨hs, law⟩ := instanced
    refine further _ _ (.mk hs' (stable δ law)) fun p mem => ?_
    obtain ⟨p₁, mem₁, rfl⟩ := List.mem_map.mp mem
    obtain ⟨p₀, mem₀, rfl⟩ := List.mem_map.mp mem₁
    refine all _ (List.mem_map.mpr ⟨p₀, mem₀, rfl⟩) _ (liftSub δ p₀.1) _ fun h mem => ?_
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
    exact cast (congrArg (G _) (moved_weaken δ p₀.1 k).symm)
      (below _ (fun _ there => List.mem_map_of_mem there) (given k inside))

include stable in
/-- **Derivations are preserved by substitution**, and by further hypotheses. -/
theorem Page.derivesWith_moved {q : Query (table decl tests) B}
    (derived : DerivesWith L.logic B C (E.instances decl) q) :
    ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (hs' : Facts (table decl tests) B Δ),
      (∀ h ∈ q.hypotheses, moved δ h ∈ hs') →
        DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs', moved δ q.conclusion⟩ :=
  L.derivesWith_known C E stable (G := fun hs j => j ∈ hs) id (fun _ _ more mem => more _ mem)
    ((L.closed_logic B C _).mp (derivesWith_closed L.logic B C (E.instances decl)).1).hypothesis derived

include stable in
/-- **Cut**: the hypotheses of a derivation need not be assumed where it is used, if they are derivable there. -/
theorem Page.derivesWith_cut {q : Query (table decl tests) B}
    (derived : DerivesWith L.logic B C (E.instances decl) q) :
    ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (hs' : Facts (table decl tests) B Δ),
      (∀ h ∈ q.hypotheses, DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs', moved δ h⟩) →
        DerivesWith L.logic B C (E.instances decl) ⟨Δ, hs', moved δ q.conclusion⟩ := by
  refine L.derivesWith_known C E stable (G := fun hs j => DerivesWith L.logic B C (E.instances decl) ⟨_, hs, j⟩)
    ((L.closed_logic B C _).mp (derivesWith_closed L.logic B C (E.instances decl)).1).hypothesis ?_ id derived
  intro Δ hs j bs hs' more known
  have value (k : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Δ) :
      moved (fun s v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) bs v)) k = k.weaken bs :=
    (renamed_eq_moved _ k).symm.trans (weaken_eq bs k).symm
  have result := L.derivesWith_moved C E stable known (bs ++ Δ)
    (fun s v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) bs v)) hs'
    fun h mem => (value h).symm ▸ more h mem
  exact value j ▸ result
end Substitution

/-! ## New variables of one sort -/

section Variables
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  {Γ Δ : List (Ty H V)} {s : Ty H V}

/-- One value for all of `n` new variables of one sort. -/
def settled (t : Term (ParameterTerms cs B) Γ s) : (n : Nat) → Local B (List.replicate n s ++ Γ) Γ
  | 0, _, v => .var v
  | _ + 1, _, .zero => t
  | n + 1, _, .succ v => settled t n _ v

theorem settled_weakenVar (t : Term (ParameterTerms cs B) Γ s) : ∀ (n : Nat) (s' : Ty H V) (v : Var Γ s'),
    settled t n s' (weakenVar (S := ParameterTerms cs B) (List.replicate n s) v) = .var v
  | 0, _, _ => rfl
  | n + 1, s', v => settled_weakenVar t n s' v

/-- Giving new variables a value changes nothing where they do not occur. -/
theorem moved_settled (t : Term (ParameterTerms cs B) Γ s) (n : Nat) (j : JudgmentAt (arities cs rs V) B Γ) :
    moved (settled t n) (j.weaken (List.replicate n s)) = j := by
  rw [weaken_eq, moved_renamed]
  refine Eq.trans (congrArg (moved · j) ?_) (moved_unit j)
  exact funext fun s' => funext fun v => settled_weakenVar t n s' v

/-- The new variables. -/
def newVariable (s : Ty H V) (Γ : List (Ty H V)) : (n : Nat) → Fin n → Var (List.replicate n s ++ Γ) s
  | _ + 1, ⟨0, _⟩ => .zero
  | n + 1, ⟨i + 1, below⟩ => .succ (newVariable s Γ n ⟨i, Nat.lt_of_succ_lt_succ below⟩)
end Variables

/-! ## Hypotheses with variables for their proofs -/

section Assumed
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  {Γ : List (Ty H V)} (P : ProofSort H)

/-- **The hypotheses `hs`, each with a variable for its proof.** The variables stand in front of the context. A test has
no proof, so its variable is not used. -/
def assumed (hs : Facts (table decl tests) B Γ) :
    Facts (table (withProofs P decl) tests) B (List.replicate hs.length (P.at V) ++ Γ) :=
  List.ofFn fun i : Fin hs.length =>
    decorate (.var (newVariable (P.at V) Γ hs.length i)) ((hs.get i).weaken (List.replicate hs.length (P.at V)))

theorem forget_assumed (hs : Facts (table decl tests) B Γ) :
    (assumed P hs).map forget = hs.map (·.weaken (List.replicate hs.length (P.at V))) := by
  refine List.map_ofFn.trans (Eq.trans ?_ (congrArg (List.map _) (List.map_get_finRange hs)))
  rw [List.map_map, List.ofFn_eq_map]
  exact List.map_congr_left fun i _ => forget_decorate _ _

/-- The variables for proofs, by the general description of contexts with such variables. -/
theorem standard_eq (Ω : List (Ty H V)) : ∀ n : Nat, Front.standard P n [] Ω =
    ⟨List.replicate n (P.at V), fun _ v => weakenVar (S := ParameterTerms cs B) (List.replicate n (P.at V)) v,
      newVariable (P.at V) Ω n⟩
  | 0 => congrArg (Front.mk _ _) (funext fun i => i.elim0)
  | n + 1 => by
      refine (congrArg Front.next (standard_eq Ω n)).trans ?_
      refine congrArg (Front.mk _ _) (funext fun i => ?_)
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨_ + 1, _⟩ => rfl

/-- **These hypotheses are named.** -/
theorem assumed_named (hs : Facts (table decl tests) B Γ) : Named (assumed P hs) := by
  have named := (Named.nil (tests := tests) (P := P) (B := B) (Γ := Γ) (decl := decl)).further (m := hs.length)
    (c := []) fun i => hs.get i
  rw [standard_eq (cs := cs) (B := B)] at named
  refine cast (congrArg Named ?_) named
  refine (List.append_nil _).trans (congrArg List.ofFn (funext fun i => ?_))
  exact congrArg (decorate (tests := tests) _) (weaken_eq _ (hs.get i)).symm
end Assumed

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
