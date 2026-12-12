module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPart
public import Mettapedia.Logic.LP.ConjunctiveUnification
public import Mettapedia.Logic.LP.UnificationIdempotence

/-! # Is a blocked port absent, or might a later solution expose it?
For a free first-order signature, the only shape obstruction below a
principal variable is a requested child index unsupported by every
constructor. Existence is an observation over models, never a choice
of constructor for the program. An incomplete list of constructors
can supply positive witnesses but cannot certify a negative answer. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortPossibility
open Mettapedia.Logic.LP PrincipalPart
variable {σ : LPSignature}

def Supports (σ : LPSignature) (p : List Nat) : Prop :=
  ∀ i ∈ p, ∃ f, i < σ.functionArity f

theorem requires_ports (t : Term σ) (p : List Nat) {u : Term σ} (hit : follow t p = .hit u) :
    Supports σ p := by
  induction p generalizing t with
  | nil => simp [Supports]
  | cons i p ih =>
    cases t with
    | var | const => simp [follow] at hit
    | app f args =>
      simp only [follow] at hit
      split at hit
      · rename_i ok
        intro j member
        rcases List.mem_cons.mp member with rfl | rest
        · exact ⟨f,ok⟩
        · exact ih _ hit j rest
      · cases hit

/-- A witness term, not a narrowing step. The filler is arbitrary and can
be chosen ground when the signature has a ground inhabitant. -/
theorem witness (filler : Term σ) (p : List Nat) (ok : Supports σ p) :
    ∃ t, follow t p = .hit filler ∧ (filler.isGround → t.isGround) := by
  induction p with
  | nil => exact ⟨filler,by simp [follow],id⟩
  | cons i p ih =>
    obtain ⟨f,arity⟩ := ok i (.head _)
    obtain ⟨child,hit,ground⟩ := ih (fun j m => ok j (.tail _ m))
    exact ⟨.app f (fun _ => child),by simp [follow,arity,hit],fun g _ => ground g⟩

def Possible (k : Knowledge σ) (t : Term σ) (p : List Nat) : Prop :=
  ∃ δ : Subst σ, Unifies δ k ∧ ∃ u, follow (δ.applyTerm t) p = .hit u

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem instance_models {k : Knowledge σ} {θ : Subst σ} (base : Unifies θ k) (η : Subst σ) :
    Unifies (η ∘ₛ θ) k := by
  intro e m; simp only [Subst.applyTerm_comp]; rw [base e m]

/-- Every residual shape that can reach the requested port is realizable
by an instance of the *whole* original solution. No independent guess for
each occurrence, no change to the original space, and no need to enumerate
the possible instantiations of the unknown. -/
theorem blocked_exact {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) {t : Term σ} {p rest : List Nat} {v i}
    (blocked : follow (θ.applyTerm t) p = .blocked v i rest) :
    Possible k t p ↔ Supports σ (i::rest) := by
  constructor
  · rintro ⟨δ,model,u,hit⟩
    obtain ⟨η,_,all⟩ := model_view principal model
    rw [all,blocked,resume] at hit
    exact requires_ports _ _ hit
  · intro ports
    obtain ⟨shape,hit,_⟩ := witness (Term.var v) (i::rest) ports
    let η := Subst.single v shape
    have mapped : η v = shape := by simp [η,Subst.single]
    have base := unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal)
    refine ⟨η ∘ₛ θ,instance_models base η,.var v,?_⟩
    rw [Subst.applyTerm_comp,transport,blocked,resume,mapped,hit]

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem blocker_occurs (t : Term σ) (p : List Nat) {v i rest}
    (stuck : follow t p = .blocked v i rest) : v ∈ t.freeVars := by
  induction p generalizing t with
  | nil => simp [follow] at stuck
  | cons j ps ih =>
    cases t with
    | const => simp [follow] at stuck
    | var x => cases stuck; simp [Term.freeVars]
    | app f args =>
      simp only [follow] at stuck
      split at stuck
      · rename_i ok
        exact Finset.mem_biUnion.mpr ⟨⟨j,ok⟩,Finset.mem_univ _,ih _ stuck⟩
      · cases stuck

/-- If a ground target is given, shape possibility has a concrete witness:
one consistent tell on the blocking variable forces that target at the
requested path in *every* successor solution. This is a witness about what
another rule could tell, not permission to insert that tell automatically. -/
theorem forcing_tell {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) {t : Term σ} {p rest : List Nat} {v i}
    (blocked : follow (θ.applyTerm t) p = .blocked v i rest) (goal : Term σ) (ground : goal.isGround)
    (allowed : Supports σ (i::rest)) :
    ∃ shape : Term σ, shape.isGround ∧
      (∃ δ, Unifies δ ((.var v,shape)::k)) ∧
      ∀ δ, Unifies δ ((.var v,shape)::k) → follow (δ.applyTerm t) p = .hit goal := by
  obtain ⟨shape,hit,g⟩ := witness goal (i::rest) allowed
  have fixed := g ground
  have solved := (unifyTotalStructural_eq_unifyTotal _).symm.trans principal
  have idem := (unifyTotal_relevantIdempotent _ _ solved).absorbs
  have isVar := idem.var_fixed t v (blocker_occurs _ _ blocked)
  let η := Subst.single v shape
  have mapped : η v = shape := by simp [η,Subst.single]
  refine ⟨shape,fixed,⟨η ∘ₛ θ,?_⟩,?_⟩
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | m
    · change η.applyTerm (θ v) = (η ∘ₛ θ).applyTerm shape
      rw [isVar,Subst.applyTerm_var,mapped,ConjunctiveUnification.applyTerm_of_isGround _ fixed]
    · exact instance_models (unifyTotal_sound _ _ solved) η _ m
  · intro δ m
    have old : Unifies δ k := fun e he => m e (.tail _ he)
    have abs := Subst.absorbs_of_moreGeneral idem (unifyTotal_mgu _ _ solved δ old)
    have eq : δ v = δ.applyTerm shape := m _ (.head _)
    rw [← abs.applyTerm t,transport,blocked,resume,eq,ConjunctiveUnification.applyTerm_of_isGround _ fixed,hit]

/-- Coverage by arity, not enumeration of the whole signature. One symbol
of maximal arity suffices when such a symbol exists. -/
def Covers (fs : List σ.functionSymbols) : Prop :=
  ∀ i, (∃ f, i < σ.functionArity f) → ∃ f ∈ fs, i < σ.functionArity f

def mayReach (fs : List σ.functionSymbols) : View σ → Bool
  | .hit _ => true
  | .invalid => false
  | .blocked _ i rest => (i::rest).all fun j => fs.any fun f => decide (j < σ.functionArity f)

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem maximal_covers (f : σ.functionSymbols) (bound : ∀ g, σ.functionArity g ≤ σ.functionArity f) :
    Covers (σ := σ) [f] :=
  fun _ ⟨g,lt⟩ => ⟨f,.head _,lt_of_lt_of_le lt (bound g)⟩

theorem mayReach_exact {fs : List σ.functionSymbols} (covered : Covers (σ := σ) fs)
    {k : Knowledge σ} {θ : Subst σ} (principal : unifyTotalStructural k = some θ)
    (t : Term σ) (p : List Nat) :
    mayReach fs (follow (θ.applyTerm t) p) = true ↔ Possible k t p := by
  cases h : follow (θ.applyTerm t) p with
  | hit u =>
    exact ⟨fun _ => ⟨θ,unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal),u,h⟩,
      fun _ => rfl⟩
  | invalid =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨δ,model,u,hit⟩
      rw [permanent_invalid principal h δ model] at hit; cases hit
  | blocked v i rest =>
    rw [blocked_exact principal h]
    simp only [mayReach,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,Supports]
    exact ⟨fun yes j m => let ⟨f,_,lt⟩ := yes j m; ⟨f,lt⟩,
      fun yes j m => covered j (yes j m)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortPossibility
