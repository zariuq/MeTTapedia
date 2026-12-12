module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordClauseInstances

/-! # Constructing native arithmetic and de Bruijn lifting replies

The proof selects clauses of the installed library by their semantic names.
Each recursive call supplies a physical answer to the corresponding demand
before the requesting clause advances. Traversal covers every object and
argument-list constructor of the public object codec.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
open Mettapedia.OSLF.MeTTaIL Syntax Substitution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Uniform.DemandTransformation (Clause)
open Uniform.ScopeClauses
open Guest.Wire (Call describeWith)
open Payload (raw args nat opt collection)
open PortRules (str cells)
open Publication (form)
variable {p : Program} {n : Beta.Names} {text : String}

def vector2 (a b : Atom) := form "," [a,b]
def vector3 (a b c : Atom) := form "," [a,b,c]

def atMostCall (a b : Nat) := call "atMost" (vector2 (nat a) (nat b)) (.symbol "unit")
def addCall (a b : Nat) := call "add" (vector2 (nat a) (nat b)) (nat (a+b))
def liftCall (cut shift : Nat) (t : Pattern) := call "lift" (vector3 (nat cut) (nat shift) (raw t)) (raw (liftBVars cut shift t))
def liftsCall (cut shift : Nat) (ts : List Pattern) :=
  call "liftList" (vector3 (nat cut) (nat shift) (args ts)) (args (liftBVarsList cut shift ts))

theorem fact {head} (image : Frames.Inspected p n text) (c : Clause) (member : c ∈ scopeClauses) (vs : List Atom)
    (closed : vs.all isGroundAtom = true)
    (built : describeWith (fun j => vs[j]?.getD (.symbol "nil")) n c = some ⟨head,[]⟩) : Responds image.rows head :=
  useSource image c (List.mem_cons_of_mem _ member) vs closed built (by simp)

theorem one {head goal} (image : Frames.Inspected p n text) (c : Clause) (member : c ∈ scopeClauses) (vs : List Atom)
    (closed : vs.all isGroundAtom = true) (subcall : Responds image.rows goal)
    (built : describeWith (fun j => vs[j]?.getD (.symbol "nil")) n c = some ⟨head,[goal]⟩) : Responds image.rows head :=
  useSource image c (List.mem_cons_of_mem _ member) vs closed built (by simpa using subcall)

theorem two {head a b} (image : Frames.Inspected p n text) (c : Clause) (member : c ∈ scopeClauses) (vs : List Atom)
    (closed : vs.all isGroundAtom = true) (first : Responds image.rows a) (second : Responds image.rows b)
    (built : describeWith (fun j => vs[j]?.getD (.symbol "nil")) n c = some ⟨head,[a,b]⟩) : Responds image.rows head := by
  apply useSource image c (List.mem_cons_of_mem _ member) vs closed built
  intro g inside
  rcases (by simpa using inside : g = a ∨ g = b) with rfl | rfl <;> assumption

theorem atMost (image : Frames.Inspected p n text) {a b : Nat} (le : a ≤ b) : Responds image.rows (atMostCall a b) := by
  induction a generalizing b with
  | zero => exact fact image atMostZero (by simp [scopeClauses]) [nat b] (by simp) rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      exact one image atMostSucc (by simp [scopeClauses]) [nat a,nat b] (by simp)
        (ih (Nat.le_of_succ_le_succ le)) rfl

theorem addition (image : Frames.Inspected p n text) (a b : Nat) : Responds image.rows (addCall a b) := by
  induction a with
  | zero =>
    apply fact image addZero (by simp [scopeClauses]) [nat b] (by simp)
    simp only [addCall,Nat.zero_add]; rfl
  | succ a ih =>
    apply one image addSucc (by simp [scopeClauses]) [nat a,nat b,nat (a+b)] (by simp) ih
    simp only [addCall,Nat.succ_add]; rfl

mutual
  theorem lifting (image : Frames.Inspected p n text) (cut shift : Nat) : ∀ t : Pattern, Responds image.rows (liftCall cut shift t)
    | .bvar i => by
      by_cases above : cut ≤ i
      · apply two image liftAbove (by simp [scopeClauses]) [nat cut,nat shift,nat i,nat (i+shift)] (by simp)
          (atMost image above) (addition image i shift)
        simp only [liftCall,liftBVars,above,ite_true]; rfl
      · apply one image liftBelow (by simp [scopeClauses]) [nat cut,nat shift,nat i] (by simp)
          (atMost image (show i+1 ≤ cut by omega))
        simp only [liftCall,liftBVars,above,ite_false]; rfl
    | .fvar name => fact image liftFvar (by simp [scopeClauses]) [nat cut,nat shift,str name] (by simp) rfl
    | .apply h xs => one image liftApply (by simp [scopeClauses])
        [nat cut,nat shift,str h,args xs,args (liftBVarsList cut shift xs)] (by simp) (liftingList image cut shift xs) rfl
    | .lambda d b => one image liftLambda (by simp [scopeClauses])
        [nat cut,nat shift,opt d,raw b,raw (liftBVars (cut+1) shift b)] (by simp) (lifting image (cut+1) shift b) rfl
    | .multiLambda k ds b => two image liftMultiLambda (by simp [scopeClauses])
        [nat cut,nat shift,nat k,cells (ds.map str),raw b,nat (cut+k),raw (liftBVars (cut+k) shift b)] (by simp)
        (addition image cut k) (lifting image (cut+k) shift b) rfl
    | .subst b x => two image liftSubst (by simp [scopeClauses])
        [nat cut,nat shift,raw b,raw x,raw (liftBVars (cut+1) shift b),raw (liftBVars cut shift x)] (by simp)
        (lifting image (cut+1) shift b) (lifting image cut shift x) rfl
    | .collection k xs tail => one image liftCollection (by simp [scopeClauses])
        [nat cut,nat shift,collection k,args xs,opt tail,args (liftBVarsList cut shift xs)] (by simp)
        (liftingList image cut shift xs) rfl
  theorem liftingList (image : Frames.Inspected p n text) (cut shift : Nat) : ∀ ts : List Pattern, Responds image.rows (liftsCall cut shift ts)
    | [] => fact image liftNil (by simp [scopeClauses]) [nat cut,nat shift] (by simp) rfl
    | x :: xs => two image liftCons (by simp [scopeClauses])
        [nat cut,nat shift,raw x,args xs,raw (liftBVars cut shift x),args (liftBVarsList cut shift xs)] (by simp)
        (lifting image cut shift x) (liftingList image cut shift xs) rfl
end

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
