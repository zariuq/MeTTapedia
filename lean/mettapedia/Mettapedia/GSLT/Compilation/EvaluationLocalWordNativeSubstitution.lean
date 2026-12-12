module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeLift

/-! # Constructing the actual native beta answer

Substitution follows the installed scope library on every pattern shape,
including an index below, at or above the binder being eliminated. At the
binder the argument is lifted to its insertion depth. The public beta clause
reuses that result in either declared application layout.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
open Mettapedia.OSLF.MeTTaIL Syntax Substitution ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Uniform.ScopeClauses
open Guest.Wire (Call)
open Payload (raw args nat opt collection publicObject)
open PortRules (str cells)
open SetExecution (rounds consequence)
variable {p : Program} {n : Beta.Names} {text : String}

def instCall (depth : Nat) (r b : Pattern) := call "instantiate" (vector3 (nat depth) (raw r) (raw b)) (raw (instantiateBVarAt depth r b))
def instsCall (depth : Nat) (r : Pattern) (bs : List Pattern) :=
  call "instantiateList" (vector3 (nat depth) (raw r) (args bs)) (args (bs.map (instantiateBVarAt depth r)))

mutual
  theorem instantiating (image : Frames.Inspected p n text) (d : Nat) (r : Pattern) : ∀ b : Pattern, Responds image.rows (instCall d r b)
    | .bvar i => by
      by_cases below : i < d
      · apply one image instantiateBelow (by simp [scopeClauses]) [nat d,raw r,nat i] (by simp)
          (atMost image (show i+1 ≤ d by omega))
        simp only [instCall,instantiateBVarAt,below,ite_true]; rfl
      · by_cases equal : i = d
        · subst i
          apply one image instantiateHere (by simp [scopeClauses]) [nat d,raw r,raw (liftBVars 0 d r)] (by simp)
            (lifting image 0 d r)
          simp only [instCall,instantiateBVarAt,Nat.lt_irrefl,ite_false,ite_true]; rfl
        · cases i with
          | zero => omega
          | succ i =>
            apply one image instantiateAbove (by simp [scopeClauses]) [nat d,raw r,nat i] (by simp)
              (atMost image (show d ≤ i by omega))
            simp only [instCall,instantiateBVarAt,below,equal,ite_false,Nat.add_one_sub_one]; rfl
    | .fvar name => by
      apply fact image instantiateFvar (by simp [scopeClauses]) [nat d,raw r,str name] (by simp)
      rw [instCall,instantiateBVarAt]; rfl
    | .apply h xs => by
      apply one image instantiateApply (by simp [scopeClauses])
        [nat d,raw r,str h,args xs,args (xs.map (instantiateBVarAt d r))] (by simp) (instantiatingList image d r xs)
      rw [instCall,instantiateBVarAt]; rfl
    | .lambda label b => by
      apply one image instantiateLambda (by simp [scopeClauses])
        [nat d,raw r,opt label,raw b,raw (instantiateBVarAt (d+1) r b)] (by simp) (instantiating image (d+1) r b)
      rw [instCall,instantiateBVarAt]; rfl
    | .multiLambda k ds b => by
      apply two image instantiateMultiLambda (by simp [scopeClauses])
        [nat d,raw r,nat k,cells (ds.map str),raw b,nat (d+k),raw (instantiateBVarAt (d+k) r b)] (by simp)
        (addition image d k) (instantiating image (d+k) r b)
      rw [instCall,instantiateBVarAt]; rfl
    | .subst b x => by
      apply two image instantiateSubst (by simp [scopeClauses])
        [nat d,raw r,raw b,raw x,raw (instantiateBVarAt (d+1) r b),raw (instantiateBVarAt d r x)] (by simp)
        (instantiating image (d+1) r b) (instantiating image d r x)
      rw [instCall,instantiateBVarAt]; rfl
    | .collection k xs tail => by
      apply one image instantiateCollection (by simp [scopeClauses])
        [nat d,raw r,collection k,args xs,opt tail,args (xs.map (instantiateBVarAt d r))] (by simp)
        (instantiatingList image d r xs)
      rw [instCall,instantiateBVarAt]; rfl
  theorem instantiatingList (image : Frames.Inspected p n text) (d : Nat) (r : Pattern) :
      ∀ xs : List Pattern, Responds image.rows (instsCall d r xs)
    | [] => fact image instantiateNil (by simp [scopeClauses]) [nat d,raw r] (by simp) rfl
    | x :: xs => two image instantiateCons (by simp [scopeClauses])
        [nat d,raw r,raw x,args xs,raw (instantiateBVarAt d r x),args (xs.map (instantiateBVarAt d r))] (by simp)
        (instantiating image d r x) (instantiatingList image d r xs) rfl
end

private theorem beta_call {layout text} (image : Frames.Inspected p (SestoftAgreement.names layout) text) (body arg : Pattern) :
    Responds image.rows (call "w-guest" (raw (Control.Sestoft.app layout (Control.Sestoft.lam none body) arg))
      (raw (instantiateBVar arg body))) := by
  let vars := if layout then [raw arg,raw body,raw (instantiateBVar arg body)] else [raw body,raw arg,raw (instantiateBVar arg body)]
  refine useSource image (Guest.clause _) List.mem_cons_self vars (by cases layout <;> simp [vars])
    (goals := [instCall 0 arg body]) ?_ (by simpa using instantiating image 0 arg body)
  cases layout <;> rfl

/-- Any source root occurrence supplies its canonical physical answer from
a matching raw demand in a genuinely checked program. This implication also
holds with unrelated facts and computations present in the same store. -/
theorem root_responds {m text} (image : Frames.CheckedReading m text) {t w v}
    (member : (w,v) ∈ image.source.program.interface.roots t) :
    Responds image.installed.rows (call "w-guest" (publicObject t) (publicObject v)) := by
  rw [image.source.laws.scan] at member
  cases h : Beta.redex? (SestoftAgreement.names image.functionLast) t with
  | none => simp [Beta.contractum,h] at member
  | some triple =>
    obtain ⟨d,b,a⟩ := triple
    obtain rfl := (Beta.redex_iff ..).mp h
    obtain ⟨_,rfl⟩ := (by simpa [Beta.contractum,h] using member : w = _ ∧ v = instantiateBVar a b)
    have exactCall := beta_call image.installed b.eraseBinderMetadata a.eraseBinderMetadata
    convert exactCall using 1
    cases image.functionLast <;> simp [call,publicObject,Beta.Names.app,Control.Sestoft.app,Control.Sestoft.lam,
      SestoftAgreement.names,Pattern.eraseBinderMetadata,Guest.erase_contract]

/-- Every requested source contraction produces its exact raw result by a
finite simultaneous round. The horizon is quantified independently of the
C runner's external work allowance. -/
theorem requested_root {m text} (image : Frames.CheckedReading m text) (seed : Finset Atom) {t w v}
    (member : (w,v) ∈ image.source.program.interface.roots t) {j}
    (asked : RootExecution.ask (publicObject t) ∈ rounds (consequence (code := image.installed.rows)) seed j) :
    ∃ k, RootExecution.answer (publicObject t) (publicObject v) ∈ rounds (consequence (code := image.installed.rows)) seed k := by
  apply (SetExecution.finite_round_iff ..).mpr
  exact root_responds image member seed ((SetExecution.finite_round_iff ..).mp ⟨j,asked⟩)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
