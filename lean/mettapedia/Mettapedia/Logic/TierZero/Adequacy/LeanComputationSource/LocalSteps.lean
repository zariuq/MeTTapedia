module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalJudgments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The local equality inferences in the authored presentation

Apply each inference to arbitrary scoped trees. The typings of
the premises recover the terms needed to interpret the conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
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

namespace LocalSteps

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied fill fillFields children)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Lean4Lean (VLevel)
open LocalSyntax
open LocalJudgments

theorem same (t : Tree) : t.substituteMany (supplied 1 [.idx 0]) = t :=
  by rw [supplied_own,SignatureIndexedABT.Term.substituteMany_ids]

theorem above (t : Tree) : t.substituteMany (supplied 1 []) = t.lift 0 1 :=
  (congrArg (fun x => Term.substituteMany (supplied 1 []) x)
    (SignatureIndexedABT.Scheme.lift_nothing t).symm).trans
    (SignatureIndexedABT.Scheme.substitute_supplied_lift 1 [] t)

theorem no_lift (hs : List Tree) : hs.map (·.lift 0 0) = hs :=
  (List.map_congr_left (fun x _ => SignatureIndexedABT.Scheme.lift_nothing x)).trans (List.map_id _)

local macro "open_clause " h:ident g:ident : tactic => `(tactic| (
  intro sorts vs Ω hs $h
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,true_implies,
    PremiseCode.sequent,instanceOf,fill,fillFields,children,HeadCode.subst,SortCode.substAll,
    List.map_nil,List.map_cons,List.nil_append,List.cons_append,List.length_nil,
    List.length_singleton,no_lift,here,same,above,Nat.reduceAdd] at $h ⊢
  apply LocalJudgments.result
  intro U Γ $g))

variable {D : ConstantTable.Table}

theorem variableAt : (evaluated% (codeOf "Var") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨i,A,eq,lt,typed,read⟩ := inputs.lookup ctx
  rw [eq]
  exact ⟨_,_,_,.var lt,.var lt,read,fun _ _ _ => .bvar typed⟩

theorem symmetry : (evaluated% (codeOf "Symm") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,_,a,b,t,h⟩ := inputs.comparison ctx
  exact ⟨_,_,_,b,a,t,fun base s ok => .symm (h base s ok)⟩

theorem transitivity : (evaluated% (codeOf "Trans") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,_,a,b,t,h⟩ := inputs.1.comparison ctx
  obtain ⟨_,_,_,b',c,t',g⟩ := inputs.2.comparison ctx
  rw [b'.unique b,t'.unique t] at g
  exact ⟨_,_,_,a,c,t,fun base s ok => .trans (h base s ok) (g base s ok)⟩

theorem sorts : (evaluated% (codeOf "SortEq") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨l,m,wf,good,left,right,eq⟩ := inputs.levels ctx
  rw [left,right]
  exact ⟨_,_,_,.sort wf,.sort good,.sort (l := .succ l) wf,fun _ _ _ => .sortDF wf good eq⟩


theorem application : (evaluated% (codeOf "App") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,_,f,g,ty,fn⟩ := inputs.1.comparison ctx
  obtain ⟨_,_,rfl,domain,body⟩ := ty.product
  obtain ⟨_,_,_,a,b,dom,arg⟩ := inputs.2.comparison ctx
  rw [dom.unique domain] at arg
  exact ⟨_,_,_,.app f a,.app g b,body.supply a,fun base s ok => .appDF (fn base s ok) (arg base s ok)⟩

theorem abstraction : (evaluated% (codeOf "Lam") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,_,a,b,_,_,domain⟩ := (inputs.1.comparison ctx).at_sort
  obtain ⟨_,_,_,x,y,t,body⟩ := inputs.2.comparison (ctx.bind a)
  exact ⟨_,_,_,.lam a x,.lam b y,.pi a t,fun base s ok => .lamDF (domain base s ok) (body base s ok)⟩

theorem lower_level {t : Tree} {n : Nat} {m : VLevel}
    (h : t.lift 0 1 = universeAt (n+1) m) : t = universeAt n m := by
  have undo (a : Tree) : (a.lift 0 1).substituteMany (supplied 0 [.idx 0]) = a :=
    (SignatureIndexedABT.Scheme.substitute_supplied_lift 0 [.idx 0] a).trans
      (SignatureIndexedABT.Scheme.lift_nothing a)
  exact (undo t).symm.trans ((congrArg (Term.substituteMany (supplied 0 [.idx 0]))
    (h.trans (universe_lift (Nat.zero_le n) 1 m).symm)).trans (undo _))

theorem product : (evaluated% (codeOf "Pi") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,l,a,b,wf,left,domain⟩ := (inputs.1.comparison ctx).at_sort
  obtain ⟨_,_,m,x,y,good,right,body⟩ := (inputs.2.comparison (ctx.bind a)).at_sort
  rw [left]
  rw [lower_level right]
  refine ⟨_,_,_,.pi a x,.pi b y,?_,fun base s ok => .forallEDF (domain base s ok) (body base s ok)⟩
  exact .sort (l := .imax l m) ⟨wf,good⟩


theorem conversion : (evaluated% (codeOf "Conv") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,_,a,b,_,_,types⟩ := (inputs.1.comparison ctx).at_sort
  obtain ⟨_,_,_,x,y,t,proof⟩ := inputs.2.comparison ctx
  rw [t.unique a] at proof
  exact ⟨_,_,_,x,y,b,fun base s ok => .defeqDF (types base s ok) (proof base s ok)⟩

theorem beta : (evaluated% (codeOf "Beta") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,a,t,arg⟩ := (inputs.2.comparison ctx).diagonal
  obtain ⟨_,_,b,u,body⟩ := (inputs.1.comparison (ctx.bind t)).diagonal
  exact ⟨_,_,_,.app (.lam t b) a,b.supply a,u.supply a,fun base s ok => .beta (body base s ok) (arg base s ok)⟩

theorem eta : (evaluated% (codeOf "Eta") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,f,t,fn⟩ := (inputs.comparison ctx).diagonal
  obtain ⟨_,_,rfl,a,_⟩ := t.product
  exact ⟨_,_,_,.lam a (.app (f.lift (Nat.zero_le _) 1) (.var (Nat.succ_pos _))),
    f,t,fun base s ok => .eta (fn base s ok)⟩

theorem irrelevance : (evaluated% (codeOf "ProofIrrel") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,p,t,prop⟩ := (inputs.1.comparison ctx).diagonal
  have zero := t.unique (.sort (l := VLevel.zero) trivial)
  rw [zero] at prop
  obtain ⟨_,_,a,left,first⟩ := (inputs.2.1.comparison ctx).diagonal
  obtain ⟨_,_,b,right,second⟩ := (inputs.2.2.comparison ctx).diagonal
  rw [left.unique p] at first
  rw [right.unique p] at second
  exact ⟨_,_,_,a,b,p,fun base s ok => .proofIrrel (prop base s ok) (first base s ok) (second base s ok)⟩

theorem localValue : (evaluated% (codeOf "VarZeta") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,_,eq,bound,typed,val,type⟩ := inputs.value ctx
  rw [eq]
  exact ⟨_,_,_,.var bound,val,type,fun _ _ _ => .bvarZeta typed⟩


theorem letExpression : (evaluated% (codeOf "Let") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,_,a,b,_,_,domain⟩ := (inputs.1.comparison ctx).at_sort
  obtain ⟨_,_,_,v,w,t,values⟩ := inputs.2.1.comparison ctx
  rw [t.unique a] at values
  obtain ⟨_,_,_,x,y,u,body⟩ := inputs.2.2.comparison (ctx.letE a v)
  exact ⟨_,_,_,.bind a v x,.bind b w y,u.supply v,
    fun base s ok => .letDF (domain base s ok) (values base s ok) (body base s ok)⟩

theorem zeta : (evaluated% (codeOf "Zeta") : InferenceCode).Keeps (Sound D) := by
  open_clause inputs ctx
  obtain ⟨_,_,v,a,val⟩ := (inputs.1.comparison ctx).diagonal
  obtain ⟨_,_,x,t,body⟩ := (inputs.2.comparison (ctx.letE a v)).diagonal
  exact ⟨_,_,_,.bind a v x,x.supply v,t.supply v,fun base s ok => .zeta (val base s ok) (body base s ok)⟩

def termCodes : List InferenceCode := evaluated%
  (["Var","Symm","Trans","SortEq","App","Lam","Pi","Conv","Beta","Eta","ProofIrrel",
    "VarZeta","Let","Zeta"].map codeOf)

theorem terms : ∀ c ∈ termCodes, c.Keeps (Sound D) := by
  unfold termCodes
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨variableAt,symmetry,transitivity,sorts,application,abstraction,product,conversion,
    beta,eta,irrelevance,localValue,letExpression,zeta⟩

theorem all : ∀ c ∈ termCodes ++ equations, c.Keeps (Sound D) :=
  List.forall_mem_append.mpr ⟨terms,level_sound⟩

end LocalSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
