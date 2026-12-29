module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConversionLibrary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Projection information supplied by a library

The reference rules give a sequence of types before and after each
application. Reconstruct the dependent walk and distinguish parameters,
earlier projections, and the final domain. The displayed constructor
must belong to the family and admit the required projection tests.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo Features projStructNeverProp)
open Spec.Revision (Theory Derives)
open Spec.ProjectionWalk (Through Guard Parameters Select Reads)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Compared Imported Observation Spelled Aligned)
open SelectedSpine (TermAt)
open OpenContributions (Extension aligned)
open IndependentWitnesses (Entry Piece)
open _root_.Lean (DefinitionSafety Name)

namespace ProjectionLibrary

noncomputable section

variable {N : Type} {M : Places N} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {Γ : List LocalDecl}
    {root : Scope (Names N) (params U)}
    {t : Theory} {s : DefinitionSafety} {u v : VLevel}
    {x y A S C : Expr} {owner ctor : Name} {ls : List VLevel}
    {ps is args ts : List Expr} {i j k n p q f : Nat}

/-- The dependent walk follows the supplied arguments and retains
the guard at the original ordinal. -/
theorem through {g : Guard} (start : ts[0]? = some S) (last : ts[args.length]? = some A)
    (steps : ∀ j : Nat, j < args.length →
      ∃ D B, ts[j]? = some (.forallE D B) ∧
        ts[j+1]? = some (B.inst (args.getD j (.sort .zero))) ∧
        g (k+j) (args.getD j (.sort .zero)) D B) :
    Through g k S args A := by
  induction args generalizing S k ts with
  | nil =>
    cases Option.some.inj (start.symm.trans last)
    exact .stop
  | cons a args ih =>
    obtain ⟨D,B,first,next,test⟩ := steps 0 (Nat.succ_pos _)
    obtain rfl := Option.some.inj (start.symm.trans first)
    refine .enter test (ih (ts := ts.drop 1) ?_ ?_ ?_)
    · rw [List.getElem?_drop]; exact next
    · simpa only [List.getElem?_drop,List.length_cons,Nat.add_comm 1] using last
    · intro j hj
      simpa only [List.getElem?_drop,List.getD_cons_succ,Nat.add_assoc,Nat.add_comm 1] using
        steps (j+1) (Nat.succ_lt_succ hj)

/-- The selected domain has a sort. An earlier domain used by the
remaining telescope must be a proposition when the receiver could
be a proof. -/
def Tested (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (t : Theory) (u v : VLevel) (a : Expr) :=
  Compared old env hs a a (.sort v) ∨
    (¬ projStructNeverProp t.guard u → Compared old env hs a a (.sort .zero))

theorem reads {ds bs : List Expr} {last : Expr}
    (width : ps.length = p)
    (start : ts[0]? = some C)
    (step : ∀ k : Fin (p+i), ts[k.val]? =
      some (.forallE (ds.getD k.val (.sort .zero)) (bs.getD k.val (.sort .zero))))
    (next : ∀ k : Fin (p+i), ts[k.val+1]? =
      some ((bs.getD k.val (.sort .zero)).inst
        ((ps ++ (List.range i).map (fun j => Expr.proj owner j x)).getD k.val (.sort .zero))))
    (earlier : ∀ k : Fin (p+i), p ≤ k.val → ¬ projStructNeverProp t.guard u →
      (bs.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      Compared old env hs (ds.getD k.val (.sort .zero)) (ds.getD k.val (.sort .zero)) (.sort .zero))
    (stop : ts[p+i]? = some (.forallE A last))
    (field : Compared old env hs A A (.sort v)) :
    Reads (Tested old env hs t u v) owner x ps i C A := by
  apply Spec.ProjectionWalk.combined.mpr
  refine ⟨⟨last,through start ?_ ?_⟩,.inl field⟩
  · simpa only [List.length_append,List.length_map,List.length_range,width] using stop
  · intro j inRange
    rw [List.length_append,List.length_map,List.length_range,width] at inRange
    let pos : Fin (p+i) := ⟨j,inRange⟩
    refine ⟨_,_,step pos,next pos,?_⟩
    intro after used
    rw [width,Nat.zero_add] at after
    exact .inr (fun guard => earlier pos after guard used)

/-- A compatibility condition for a displayed record. Its unguarded
case follows from representation of the actual domain. -/
def Allows (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (guard : Option (T (Names N) Ω level)) (test : Expr → Prop) :=
  ∀ a, test a → (env.write a).isSome → ProjectionSpelling.Allowed (From (Issued old)) hs guard env a

theorem plain (test : Expr → Prop) : Allows old env hs none test := by
  intro a _ yes
  obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨_,got,.absolute⟩

theorem walk {a : TermAt N Ω} {w : TermAt N Ω}
    {guard : Option (T (Names N) Ω level)} {test : Expr → Prop}
    (obj : env.write x = some w) (input : env.write C = some a)
    (access : Allows old env hs guard test)
    (route : Select test owner x j i C A) :
    Select (ProjectionSpelling.Allowed (From (Issued old)) hs guard env) owner x j i C A := by
  induction route generalizing a with
  | here claim =>
    obtain ⟨_,_,domain,_,_⟩ := ProjectionSpelling.product.mp input
    exact .here (access _ claim (Option.isSome_iff_exists.mpr ⟨_,domain⟩))
  | @later j _ _ _ _ prior _ ih =>
    obtain ⟨_,_,domain,body,_⟩ := ProjectionSpelling.product.mp input
    exact .later (fun used => access _ (prior used) (Option.isSome_iff_exists.mpr ⟨_,domain⟩))
      (ih (ProjectionSpelling.opened body obj owner j))

/-- The head is observed once per parameter list, without choosing
a receiver, field ordinal, or projected value. -/
def Row (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (owner ctor : Name) (ls : List VLevel) (ps is : List Expr) (C : Expr) (test : Expr → Prop) :=
  ∃ S b T c guard, env.write (RecordEta.typeOf owner ls (ps ++ is)) = some S ∧
    env.write (RecordEta.typeOf ctor ls ps) = some b ∧ env.write c = some T ∧
    Parameters C ps c ∧
    RecordProjection.Head old hs S (env.recordAt owner).1 (env.recordAt owner).2 b T guard ∧
    Allows old env hs guard test

theorem Row.display {test : Expr → Prop} {w : TermAt N Ω}
    (row : Row old env hs owner ctor ls ps is C test) (obj : env.write x = some w)
    (selection : Reads test owner x ps i C A) :
    RecordProjection.Display old env hs owner i x
      (RecordEta.typeOf owner ls (ps ++ is)) A (RecordEta.typeOf ctor ls ps) := by
  obtain ⟨S,b,T,c,g,stored,fn,seen,opened,head,ok⟩ := row
  obtain ⟨d,args,route⟩ := selection
  obtain rfl := opened.unique args
  exact ⟨S,b,T,c,g,stored,fn,seen,head,walk obj seen ok route⟩

/-- A common source and reference record must use these actual
signature lookups. The length of the type telescope is retained. -/
inductive Signature (t : Theory) (owner ctor : Name) (ls : List VLevel) :
    Nat → Nat → Nat → Bool → Expr → Prop where
  | entries {indU nP nI nN nF ctorU : Nat} {T BC : Expr} {allNms : List Name}
      {isRec isRefl uInd uCtor : Bool} {ΔC : List Expr} :
      t.visible.lookup owner =
        some (.inductInfo owner indU T nP nI nN allNms [ctor] isRec isRefl uInd) →
      t.visible.lookup ctor = some (.ctorInfo ctor ctorU (Expr.forallTel ΔC BC) owner 0 nP nF uCtor) →
      ΔC.length = nP + nF →
      Signature t owner ctor ls nP nI nF isRec ((Expr.forallTel ΔC BC).instL ls)

/-- An actual projection can have been converted to a different
type. The comparison needed then is at a sort. -/
def Alike (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl) (A B : Expr) :=
  A = B ∨ ∃ u, Piece M old t U s env hs Γ A B (.sort u)

theorem Alike.cast {B : Expr} (equiv : Alike M old t U s env hs Γ A B)
    (ok : Aligned N env hs Γ) (proof : Compared old env hs x y A) : Compared old env hs x y B := by
  rcases equiv with rfl | ⟨_,same⟩
  · exact proof
  · exact (same.assemble ok).1.change proof

/-- The structural observations used at one extension of the parameter
scope. For computation the projection has already been typed. This
fixes its requested type but does not supply the value of the field. -/
structure Records (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl) : Prop where
  row : ∀ ⦃owner ctor ls p q f recFlag C ps is u v⦄,
    t.allow Features.projections owner →
    Signature t owner ctor ls p q f recFlag C → 0 < f →
    (∀ l ∈ ls, l.WF U) → List.length ps = p → List.length is = q →
    Compared old env hs (RecordEta.typeOf owner ls (ps ++ is))
      (RecordEta.typeOf owner ls (ps ++ is)) (.sort u) →
    t.fieldGuard u v → Row old env hs owner ctor ls ps is C (Tested old env hs t u v)
  constructor : ∀ ⦃owner ctor ls p q f recFlag C args i A⦄,
    t.allow Features.projections owner →
    Signature t owner ctor ls p q f recFlag C → List.length args = p + f → i < f →
    Compared old env hs (.proj owner i (RecordEta.typeOf ctor ls args))
      (.proj owner i (RecordEta.typeOf ctor ls args)) A →
    Imported old env hs ctor ls ls C
  selected : ∀ ⦃owner ctor ls p q f recFlag C args i A S⦄,
    t.allow Features.projections owner →
    Signature t owner ctor ls p q f recFlag C → List.length args = p + f → i < f →
    Compared old env hs (.proj owner i (RecordEta.typeOf ctor ls args))
      (.proj owner i (RecordEta.typeOf ctor ls args)) A →
    Compared old env hs (RecordEta.typeOf ctor ls args) (RecordEta.typeOf ctor ls args) S →
    ∃ B, RecordProjection.Display old env hs owner i (RecordEta.typeOf ctor ls args) S B
      (RecordEta.typeOf ctor ls (args.take p)) ∧ Alike M old t U s env hs Γ B A
  eta : ∀ ⦃owner ctor ls p f C ps x⦄, t.allow Features.eta owner →
    Signature t owner ctor ls p 0 f false C → List.length ps = p →
    Compared old env hs x x (RecordEta.typeOf owner ls ps) →
    RecordEta.Display old env hs owner ctor ls ps x f

def Covers (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (root : Scope (Names N) (params U)) :=
  ∀ ⦃Ω : List (Ty H Empty)⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ⦄, Extension root env hs Γ →
    Records M old t U s env hs Γ

theorem absent
    (empty : ∀ ⦃owner ctor ls p q f flag C⦄, Signature t owner ctor ls p q f flag C → False) :
    Covers M old t U s root := by
  intro _ _ _ _ _
  constructor <;> intros <;> exact (empty (by assumption)).elim

theorem disabled (none : ∀ n, t.allow Features.projections n = false ∧ t.allow Features.eta n = false) :
    Covers M old t U s root := by
  intro _ _ _ _ _
  constructor
  · intro n _ _ _ _ _ _ _ _ _ _ _ h
    exact (Bool.false_ne_true ((none n).1.symm.trans h)).elim
  · intro n _ _ _ _ _ _ _ _ _ _ h
    exact (Bool.false_ne_true ((none n).1.symm.trans h)).elim
  · intro n _ _ _ _ _ _ _ _ _ _ _ h
    exact (Bool.false_ne_true ((none n).1.symm.trans h)).elim
  · intro n _ _ _ _ _ _ _ h
    exact (Bool.false_ne_true ((none n).2.symm.trans h)).elim

variable {recFlag : Bool} (records : Records M old t U s env hs Γ) (ok : Aligned N env hs Γ)
include records ok

theorem project (granted : t.allow Features.projections owner)
    (header : Signature t owner ctor ls p q f recFlag C)
    (small : i < f) (valid : ∀ l ∈ ls, l.WF U) (np : ps.length = p) (ni : is.length = q)
    (kind : Compared old env hs (RecordEta.typeOf owner ls (ps ++ is))
      (RecordEta.typeOf owner ls (ps ++ is)) (.sort u))
    (allowed : t.fieldGuard u v)
    (subject : Compared old env hs x y (RecordEta.typeOf owner ls (ps ++ is)))
    (route : Reads (Tested old env hs t u v) owner x ps i C A) :
    Compared old env hs (.proj owner i x) (.proj owner i y) A := by
  have display := records.row granted header (Nat.zero_lt_of_lt small) valid np ni kind allowed
  have present := subject
  obtain ⟨_,_,_,read,_⟩ := present
  exact RecordProjection.project M ok.locals (display.display read route) subject

theorem compute {ds bs : List Expr} {value : Expr}
    (granted : t.allow Features.projections owner)
    (header : Signature t owner ctor ls p q f recFlag C)
    (size : args.length = p+f) (small : i < f) (hit : args[p+i]? = some value)
    (projection : Compared old env hs (.proj owner i (RecordEta.typeOf ctor ls args))
      (.proj owner i (RecordEta.typeOf ctor ls args)) A)
    (start : ts[0]? = some C)
    (step : ∀ k : Fin (p+f), ts[k.val]? =
      some (.forallE (ds.getD k.val (.sort .zero)) (bs.getD k.val (.sort .zero))))
    (next : ∀ k : Fin (p+f), ts[k.val+1]? =
      some ((bs.getD k.val (.sort .zero)).inst (args.getD k.val (.sort .zero))))
    (typed : ∀ k : Fin (p+f), Compared old env hs (args.getD k.val (.sort .zero))
      (args.getD k.val (.sort .zero)) (ds.getD k.val (.sort .zero))) :
    Compared old env hs (.proj owner i (RecordEta.typeOf ctor ls args)) value A := by
  have signature := (records.constructor granted header size small projection).source M ok.locals
  obtain ⟨R,_,app⟩ := RecordProjection.applySpine (args := args) signature start
    (fun j bound => by
      let k : Fin (p+f) := ⟨j,size ▸ bound⟩
      exact ⟨_,_,step k,next k,typed k⟩)
  obtain ⟨B,display,same⟩ := records.selected granted header size small projection app
  exact same.cast ok (RecordProjection.compute M ok.locals display app hit)

theorem eta (granted : t.allow Features.eta owner)
    (header : Signature t owner ctor ls p 0 f false C) (np : ps.length = p)
    (subject : Compared old env hs x x (RecordEta.typeOf owner ls ps)) :
    Compared old env hs x (RecordEta.expansion owner ctor ls ps x f) (RecordEta.typeOf owner ls ps) :=
  RecordEta.source M ok.locals (records.eta granted header np subject) subject

end
end ProjectionLibrary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
