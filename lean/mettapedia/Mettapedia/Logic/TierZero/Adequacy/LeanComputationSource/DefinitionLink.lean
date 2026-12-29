module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PieceDeclaration
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorScope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralHeader
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Unfolding a newly issued monomorphic definition

The name in the source article and the name in the reference declaration are chosen independently. The stored body and its type are shared. Freshness on each side and the spelling of the earlier dependencies are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace DefinitionLink

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert saying defined headSays)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned)
open Spec Spec.Revision
open IndependentWitnesses (Entry Piece)
open PieceDeclaration (Request)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Articles (publishing)

noncomputable section

variable {N : Type} {M : Places N} {t : Theory} {old : Library N}
    {env : Scope (Names N) []} {A v : Expr} {n : Name} {i : N}
    {a b : T (Names N) [] expr} {u : VLevel}

abbrev info (n : Name) (A v : Expr) := ConstInfo.defnInfo n 0 A v .safe
abbrev later (t : Theory) (n : Name) (A v : Expr) := t.append [info n A v]
abbrev add (old : Library N) (i : N) (a b : T (Names N) [] expr) :=
  (i,saying a (defined b)) :: old

/-- Only the new monomorphic declaration is assigned a new head.
This assignment gives no evidence that a call is well formed. -/
def bind (env : Scope (Names N) []) (n : Name) (i : N) : Scope (Names N) [] :=
  {env with constantAt := fun c ls =>
    if c = n ∧ ls = [] then NumeralHeader.named i else env.constantAt c ls}

theorem outside (env : Scope (Names N) []) (n : Name) (i : N) :
    RecursorScope.Outside [n] env (bind env n i) := by
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro c other
  simp only [List.mem_singleton] at other
  simp only [bind,other,false_and,ite_false]

theorem same (env : Scope (Names N) []) (n : Name) (i : N) :
    (bind env n i).constantAt n [] = NumeralHeader.named i := by
  simp [bind]

theorem excess (env : Scope (Names N) []) (n : Name) (i : N) (l : VLevel) (ls : List VLevel) :
    (bind env n i).constantAt n (l :: ls) = env.constantAt n (l :: ls) := by
  simp [bind]

theorem visible (t : Theory) (n : Name) (A v : Expr) :
    (later t n A v).visible.lookup n = some (info n A v) := by
  have found : (later t n A v).env.lookup n = some (info n A v) :=
    Env.lookup_extend_self _ (info n A v)
  rw [Theory.visible]
  cases (later t n A v).revision
  · exact found
  · exact Env.lookup_hideProofs found

theorem entry (t : Theory) (n : Name) (v : Expr) (valid : A.LevelWF 0) :
    Entry (later t n A v) 0 .safe n [] [] (info n A v) :=
  ⟨visible _ _ _ _,⟨by nofun,by nofun⟩,valid,by simp,by simp,rfl,.nil⟩

theorem empty (S : Files.Says N) : HeadInstantiation.inContext [] S = S := by
  refine Eq.trans ?_ (Mettapedia.OSLF.Binding.rename_id S)
  exact congrArg (fun r => rename r S) (by funext s x; nomatch x)

/-- An unrelated publication cannot change the spelling of an older
term. The exclusion of the new name is needed for both expressions. -/
theorem body (ordered : (old.map Prod.fst).Nodup) (fresh : i ∉ old.map Prod.fst)
    (cleanA : A.mentions [n] = false) (cleanV : v.mentions [n] = false)
    (left : env.write A = some a) (right : env.write v = some b) (M : Places N) :
    MixedTransport.Body (add old i a b) (bind env n i) [] n [] v A := by
  have change := outside env n i
  have seen := (HeadIntroductions.seen (Ω := []) (facts := [])
    (show (i,saying a (defined b)) ∈ add old i a b from List.mem_cons_self)).2
  rw [empty] at seen
  refine ⟨b,a,(change.write cleanV).symm.trans right,(change.write cleanA).symm.trans left,?_⟩
  rw [same]
  exact MixedAnswers.observe (small := add old i a b) M (List.nodup_cons.mpr ⟨fresh,ordered⟩) (fun _ m => m) seen

theorem delta (ordered : (old.map Prod.fst).Nodup) (fresh : i ∉ old.map Prod.fst)
    (cleanA : A.mentions [n] = false) (cleanV : v.mentions [n] = false)
    (left : env.write A = some a) (right : env.write v = some b)
    (p : PieceDeclaration.Request (U := 0) M old t env A v u) :
    Piece M (add old i a b) (later t n A v) 0 .safe (bind env n i) [] [] (.const n []) v A := by
  have type : A.instL [] = A := p.statement.instL_params
  have value : v.instL [] = v := p.term.instL_params
  have read := body ordered fresh cleanA cleanV left right M
  have result := Piece.definition (M := M) (old := add old i a b) (env := bind env n i) (hs := []) (Γ := []) (entry t n v p.statement)
    (v := v) rfl p.term (by
      change MixedTransport.Body (add old i a b) (bind env n i) [] n [] (v.instL []) (A.instL [])
      rw [value,type]
      exact read)
  change Piece _ _ _ _ _ _ _ _ _ (v.instL []) (A.instL []) at result
  rw [value,type] at result
  exact result

/-- The receiving library can distinguish the source name from
the external one. Both names must be fresh. In particular a
program cannot make itself available while checking its body. -/
theorem publish [DecidableEq N] (p : PieceDeclaration.Request (U := 0) M old t env A v u)
    (left : env.write A = some a) (right : env.write v = some b)
    (ordered : (old.map Prod.fst).Nodup) (fresh : i ∉ old.map Prod.fst)
    (free : t.env.lookup n = none) (ordinary : isQuotFamily n = false)
    (cleanA : A.mentions [n] = false) (cleanV : v.mentions [n] = false)
    {policy : AxiomPolicy} (prior : History policy t) (q : Articles.Policy)
    (ready : (publishing N q).Over (old.map Prod.fst) (s := (publishing N q).entry)
      (saying a (defined b))) :
    (∀ F : SelectedSpine.Host N, Execution.Checks F q old [.publish i (saying a (defined b))]) ∧
    History policy (later t n A v) ∧
    Piece M (add old i a b) (later t n A v) 0 .safe (bind env n i) [] [] (.const n []) v A := by
  obtain ⟨⟨a',b',aEq,bEq,uses⟩,valid,_⟩ := p.definitions n policy
  cases Option.some.inj (aEq.symm.trans left)
  cases Option.some.inj (bEq.symm.trans right)
  exact ⟨fun F => .publish fresh ready (uses F q).1 (.same _) .empty,
    .step prior (.single free ordinary valid),delta ordered fresh cleanA cleanV left right p⟩

theorem protected_body (n : Name) (A v : Expr) :
    (ConstInfo.opaqueInfo n 0 A v false).deltaValue? = none := rfl

/-- Previously established comparisons survive a new definition when
all three expressions are independent of its spelling. The typed
derivation is transported by growth of the reference signature. -/
theorem transfer {x y R : Expr} (i : N) (a b : T (Names N) [] expr)
    (fresh : t.env.lookup n = none)
    (independent : (x.mentions [n] || y.mentions [n] || R.mentions [n]) = false)
    (source : Compared old env [] x y R) (target : Revision.Derives t 0 .safe [] x y R) :
    Compared (add old i a b) (bind env n i) [] x y R ∧
    Revision.Derives (later t n A v) 0 .safe [] x y R := by
  simp only [Bool.or_eq_false_iff] at independent
  have stable := outside env n i
  have bigger : Grows t (later t n A v) := by
    refine Theory.grows_append ?_ (by simp)
    intro ci mem
    obtain rfl := List.mem_singleton.mp mem
    exact fresh
  obtain ⟨l,r,D,ll,rr,dd,ok⟩ :=
    source.weaken (old := add old i a b) (fun _ m => List.mem_cons_of_mem _ m)
  exact ⟨⟨l,r,D,(stable.write independent.1.1).symm.trans ll,
    (stable.write independent.1.2).symm.trans rr,(stable.write independent.2).symm.trans dd,ok⟩,
    target.weakenTheory bigger⟩

end

end DefinitionLink
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
