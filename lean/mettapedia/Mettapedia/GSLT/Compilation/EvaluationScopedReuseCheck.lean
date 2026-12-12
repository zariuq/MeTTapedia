module

public import Mettapedia.GSLT.Compilation.EvaluationScopedReuse
public meta import Mettapedia.GSLT.Compilation.EvaluationScopedReuse
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiringControls
public meta import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiringControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUseControls
public meta import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUseControls

/-! # A finite check for reusing a solved contextual capture

The support list can be prepared from the recovered body once. A use site
compares only the substitution images of these formals. The term comparator
is supplied with its exactness law at the relevant sort. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedReuse
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.Binding.PartTransfer (Spine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse
variable {S : Signature}

def formals (S : Signature) : (Γ : Ctx S) → List (Σ k, Var Γ k)
  | [] => []
  | k :: Γ => ⟨k,.zero⟩ :: (formals S Γ).map (fun ⟨s,v⟩ => ⟨s,.succ v⟩)

theorem mem_formals {Γ : Ctx S} {k : S.Srt} (v : Var Γ k) : Sigma.mk k v ∈ formals S Γ := by
  induction v with
  | zero => exact List.mem_cons_self
  | succ v ih => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def support {Γ : Ctx S} {k : S.Srt} (body : Term S Γ k) : List (Σ s, Var Γ s) :=
  (formals S Γ).filter (fun ⟨_,v⟩ => decide (0 < countVar v body))

theorem mem_support {Γ : Ctx S} {k s : S.Srt} (v : Var Γ s) (body : Term S Γ k) :
    Sigma.mk s v ∈ support body ↔ 0 < countVar v body := by
  simp [support,mem_formals]

def sameImages {Γ Θ : Ctx S} (used : List (Σ s, Var Γ s)) (compare : ∀ k, Term S Θ k → Term S Θ k → Bool)
    (σ τ : Sub S Γ Θ) : Bool := used.all (fun ⟨k,v⟩ => compare k (σ k v) (τ k v))

theorem sameImages_iff {Γ Θ : Ctx S} {k : S.Srt} (body : Term S Γ k) (compare : ∀ s, Term S Θ s → Term S Θ s → Bool)
    (exact_ : ∀ s a b, compare s a b = true ↔ a = b) (σ τ : Sub S Γ Θ) :
    sameImages (support body) compare σ τ = true ↔ bind σ body = bind τ body := by
  rw [bind_eq_iff]
  constructor
  · intro pass s v used
    exact (exact_ s _ _).mp (List.all_eq_true.mp pass ⟨s,v⟩ ((mem_support v body).mpr used))
  · intro agree
    apply List.all_eq_true.mpr
    rintro ⟨s,v⟩ used
    exact (exact_ s _ _).mpr (agree s v ((mem_support v body).mp used))

theorem scoped_check_iff {V : Type} [DecidableEq S.Srt] [DecidableEq V] {d : V → MetaArity S}
    (x : V) {Γ Θ A B : Ctx S} {i j : S.Srt} (source : Term (Ext S d) A i) (p : List Nat)
    (target : Term (Ext S d) B j) (q : List Nat) (cs : Spine (Ext S d) (d x).1 Γ)
    (u v : Spine (Ext S d) (d x).1 Θ) {ans : Assignment d d} {out : Term (Ext S d) B j}
    (first : run? x source p target q cs u = some (ans,out))
    (compare : ∀ k, Term (Ext S d) Θ k → Term (Ext S d) Θ k → Bool)
    (exact_ : ∀ k a b, compare k a b = true ↔ a = b) :
    sameImages (support (ans x)) compare (argsToSub (instantiateArgs ans v)) (argsToSub (instantiateArgs ans u)) = true ↔
      run? x source p target q cs v = some (ans,out) := by
  rw [sameImages_iff _ _ exact_,bind_eq_iff,run_reuse_iff x source p target q cs u v first]

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

/-- A registered presentation gives an executable exact comparator using
the same lowering and payload representation as the scoped heap client. -/
def compareTerms [DecidableEq S.Srt] (code : Presentation.Intrinsic.HeadPresentation S)
    {Θ : Ctx S} (k : S.Srt) (a b : Term S Θ k) : Bool :=
  Presentation.Payloads.termPattern (Presentation.Intrinsic.lower code a) ==
    Presentation.Payloads.termPattern (Presentation.Intrinsic.lower code b)

theorem compareTerms_exact [DecidableEq S.Srt] (code : Presentation.Intrinsic.HeadPresentation S)
    {Θ : Ctx S} (k : S.Srt) (a b : Term S Θ k) : compareTerms code k a b = true ↔ a = b := by
  unfold compareTerms
  rw [beq_iff_eq,Presentation.Payloads.termPattern_injective.eq_iff,(Presentation.Intrinsic.lower_injective code).eq_iff]

/-- Test a proposed second use of the already solved rule. The source,
target and selected addresses remain fixed during this check. -/
def reuse? {V : Type} [DecidableEq S.Srt] {d : V → MetaArity S} {Θ : Ctx S}
    (code : Presentation.Intrinsic.HeadPresentation (Ext S d)) (x : V)
    (ans : Assignment d d) (old new_ : Spine (Ext S d) (d x).1 Θ) : Bool :=
  sameImages (support (ans x)) (compareTerms code)
    (argsToSub (instantiateArgs ans new_)) (argsToSub (instantiateArgs ans old))

theorem reuse_iff {V : Type} [DecidableEq S.Srt] [DecidableEq V] {d : V → MetaArity S}
    (code : Presentation.Intrinsic.HeadPresentation (Ext S d)) (x : V) {Γ Θ A B : Ctx S} {i j : S.Srt}
    (source : Term (Ext S d) A i) (p : List Nat) (target : Term (Ext S d) B j) (q : List Nat)
    (capture : Spine (Ext S d) (d x).1 Γ) (u v : Spine (Ext S d) (d x).1 Θ)
    {ans : Assignment d d} {out : Term (Ext S d) B j} (first : run? x source p target q capture u = some (ans,out)) :
    reuse? code x ans u v = true ↔ run? x source p target q capture v = some (ans,out) :=
  scoped_check_iff x source p target q capture u v first (compareTerms code) (compareTerms_exact code)

namespace Controls
open ContextualBinding.Controls
open RuleSyntax.Metagraph.ScopedRuleUse.Tests
open RuleSyntax.Metagraph.ScopedTransferFiring.Tests (heads)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)
def literal : Term extended two () := .op (.inl .constant) .nil

theorem finite_checks :
    sameImages (support literal) (compareTerms heads) (argsToSub entire) (argsToSub reverse_) = true ∧
    sameImages (support (lam (.var .zero) : Term extended two ())) (compareTerms heads) (argsToSub entire) (argsToSub reverse_) = true ∧
    sameImages (support inner) (compareTerms heads) (argsToSub entire) (argsToSub reverse_) = false ∧
    (support inner).length = 2 := by decide +kernel

/-- Check the actual assignment produced by the addressed two-binder rule. -/
def testRun (next : Spine extended two two) :=
  (run? fId both [1,0,0] both [0,0,0] entire entire).map (fun result => reuse? heads fId result.1 entire next)

#guard testRun entire = some true
#guard testRun reverse_ = some false

end Controls
end Mettapedia.GSLT.Compilation.EvaluationScopedReuse
