module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionObjects
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionCollections

/-!
# Dependent annotations of collection operands

The receiver reads element types at the scope of the actual member
list. A named family transports by its declared action. Parameters,
dependent products, arrows, nested collection types and argument
spines use the same ambient substitution. The direct name condition
selects a whole family with no additional eta expansion.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open FamilyReading.Receiving (Hop)
open IndCompiler.Contextual
open ConstantExpansion (Bodies expand expandCtx)
open Pattern (literalHead)
open SourceOperands (value values freeText nominal scalar)
open LanguageDef.ModuleSource.SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation (hopApplication hopObjectAt hopSortName)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open FormationSensitive (ContextFormation Judgment)

variable {A B : Program} {h : Hop} {images : Bodies Tower.Head}
  {d f : ConstructorNames.Interpretation} {n : Nat} {raw : String}
  {names : Binders} {a b : Atom} {p q : Pattern} {v u : Term n}
  {xs ys : List Atom} {fields : List (SourceOperands.Member n)}

open Mettapedia.GSLT.FamilyInterpretation (hopTypeAt)
open SourceOperands (typeOf sortName)

def InOrder (d : ConstructorNames.Interpretation) : Prop :=
  ∀ i, (d.change.slots i).val = i.val

theorem forwarded_constant {t : Term 0} (selected : forwardHead d f = some t)
    (first : InOrder d) (second : InOrder f) : t = .const f.name := by
  unfold forwardHead at selected
  split at selected <;> try contradiction
  rename_i width
  let move := d.change.slots.symm.trans ((finCongr width).trans f.change.slots)
  have order (i) : (move i).val = i.val := by
    have left := first (d.change.slots.symm i)
    rw [Equiv.apply_symm_apply] at left
    exact (second _).trans left.symm
  have eq := (Option.some.inj selected).symm
  exact eq.trans (ite_eq_left order)

private theorem sortAt {T : Motion.Theory} {label : String}
    (publicName : ConstructorNames.universe? label = none)
    (found : targetView T.entry .family label = some d) (ordered : InOrder d) :
    sortName T label = some (.const d.name) := by
  have named : types T.entry label = some (.const d.name) := by
    unfold types ConstructorNames.globals
    change ((targetView T.entry .family label).map ConstructorNames.term <|> _) = _
    rw [found]
    simp [ConstructorNames.term,ConstructorNames.Interpretation.image,
      ConstructorNames.Image.term]
    exact ite_eq_left ordered
  simp [sortName,publicName,guard,named]

/-- At a family name the receiver can select a family directly, a
universe-valued operation acting as the family, or a primitive head
that is fixed by the interpretation. -/
inductive SortName (A B : Program) (h : Hop) : String → Prop where
  | primitive {name : String} {head : Tower.Head}
      (source : sortName A.root name = some (.head head))
      (target : sortName B.root (sortImage h name) = some (.head head)) :
      SortName A B h name
  | declared {name : String} {d f : ConstructorNames.Interpretation}
      (source : ConstructorNames.lookup A.root.entry.view .family name = some d)
      (target : targetView B.root.entry .family (sortImage h name) = some f)
      (left : ConstructorNames.universe? name = none)
      (right : ConstructorNames.universe? (sortImage h name) = none)
      (ordered : InOrder d) (received : InOrder f) : SortName A B h name
  | operation {raw : String} {d f : ConstructorNames.Interpretation}
      (source : ConstructorNames.lookup A.root.entry.view .operation (literalHead raw) = some d)
      (alone : ConstructorNames.lookup A.root.entry.view .family (literalHead raw) = none)
      (target : ConstructorNames.lookup B.root.entry.view .operation
        (sortImage h (literalHead raw)) = some f)
      (unique : ConstructorNames.lookup B.root.entry.view .family
        (sortImage h (literalHead raw)) = none)
      (familyEntry : sortEntry B.root.entry (sortImage h (literalHead raw)) = some f)
      (implicitBody : h.ops.lookup raw = none)
      (left : ConstructorNames.universe? (literalHead raw) = none)
      (right : ConstructorNames.universe? (sortImage h (literalHead raw)) = none)
      (ordered : InOrder d) (received : InOrder f) :
      SortName A B h (literalHead raw)

theorem SortName.image {name : String} (aligned : SortName A B h name)
    (table : registry A.root.entry B.root.entry h = some images) :
    ∃ t, sortName A.root name = some t ∧
      sortName B.root (sortImage h name) = some (expand images t) := by
  cases aligned with
  | primitive source target => exact ⟨_,source,target⟩
  | @declared name d f source target left right ordered received =>
    have selected := registry_default table source (by simp [explicitImage])
      (by simp [inheritedSort,guard]) target
    have view : targetView A.root.entry .family name = some d := by simp [targetView,source]
    refine ⟨_,sortAt left view ordered,?_⟩
    rw [sortAt right target received,expand,forwarded_constant selected ordered received]
    rfl
  | @operation raw d f source alone target unique familyEntry implicitBody left right ordered received =>
    have selected : forwardHead d f = some (images d.name) := by
      cases row : h.sorts.lookup (literalHead raw) with
      | none =>
        have plain : inheritedSort A.root.entry h .operation (literalHead raw) = none := by
          simp [inheritedSort,row,guard]
        exact registry_implicit table source implicitBody plain (by simpa [sortImage,row] using target)
      | some dest =>
        exact registry_operation_sort table source alone row
          (by simpa [sortImage,row] using familyEntry)
    have view : targetView A.root.entry .family (literalHead raw) = some d := by
      simp [targetView,alone,source]
    have next : targetView B.root.entry .family (sortImage h (literalHead raw)) = some f := by
      simp [targetView,unique,target]
    refine ⟨_,sortAt left view ordered,?_⟩
    rw [sortAt right next received,expand,forwarded_constant selected ordered received]
    rfl

inductive Annotation (A B : Program) (h : Hop) : Atom → Prop where
  | base {s : String} (decl : SortName A B h s) : Annotation A B h (.grounded (.string s))
  | index (x : String) : Annotation A B h (.symbol x)
  | arrow {x y : Atom} (domain : Annotation A B h x) (range : Annotation A B h y) :
      Annotation A B h (.expression [.symbol "Arrow",x,y])
  | pi {x y : Atom} {tag : String} (domain : Annotation A B h x) (range : Annotation A B h y) :
      Annotation A B h (.expression [.symbol "Pi",x,.expression [.symbol tag,y]])
  | collection {k : String} {x : Atom} (elem : Annotation A B h x) :
      Annotation A B h (.expression [.symbol k,x])
  | family {s : String} {xs : List Atom} (decl : SortName A B h s)
      (args : ∀ a ∈ xs, Object A B h a) :
      Annotation A B h (.expression (.grounded (.string s) :: xs))

theorem betaPi {x y : Term n} {u v : Term (n+1)} (first : BetaSteps x y)
    (second : BetaSteps u v) : BetaSteps (.pi x u) (.pi y v) :=
  .trans (first.lift (fun t => Tm.pi t u) (fun _ _ h => .congPiDom h))
    (second.lift (Tm.pi y) (fun _ _ h => .congPiCod h))

private theorem typeSymbol (h : Hop) (names : Binders) (x : String) :
    hopTypeAt h names (.symbol x) = .ok (.symbol x) := by
  rw [hopTypeAt] <;> simp [pure,Except.pure]

theorem Annotation.transported (allowed : Annotation A B h a)
    (table : registry A.root.entry B.root.entry h = some images)
    (seen : typeOf A.root n names a = .ok v) :
    ∃ b u, hopTypeAt h names a = .ok b ∧ typeOf B.root n names b = .ok u ∧
      BetaSteps (expand images v) u := by
  induction allowed generalizing n names with
  | @base s decl =>
    obtain ⟨t,first,last⟩ := decl.image table
    rw [typeOf,first] at seen
    cases Except.ok.inj seen
    refine ⟨.grounded (.string (sortImage h s)),liftClosed (expand images t),?_,?_,?_⟩
    · rw [hopTypeAt]; rfl
    · rw [typeOf,last]; rfl
    · rw [ConstantExpansion.expand_liftClosed]
  | index name =>
    rw [typeOf] at seen
    obtain ⟨⟨p,v⟩,read,eq⟩ := bind_ok seen
    obtain ⟨i,rfl,rfl,_⟩ := storeReference read
    cases Except.ok.inj eq
    refine ⟨_,.var i,typeSymbol _ _ _,?_,.refl⟩
    rw [typeOf,read]; rfl
  | arrow _ _ first second =>
    rw [typeOf] at seen
    obtain ⟨x,dom,rest⟩ := bind_ok seen
    obtain ⟨y,cod,eq⟩ := bind_ok rest
    cases Except.ok.inj eq
    obtain ⟨a,t,ma,ta,pa⟩ := first dom
    obtain ⟨b,u,mb,tb,pb⟩ := second cod
    refine ⟨.expression [.symbol "Arrow",a,b],.pi t (rename wk u),?_,?_,?_⟩
    · rw [hopTypeAt]
      · simp only [List.mapM_cons,List.mapM_nil,typeSymbol,ma,mb,bind,pure,Except.bind,Except.pure]
      all_goals simp
    · rw [typeOf,ta,tb]; rfl
    · rw [expand,ConstantExpansion.expand_rename]
      exact betaPi pa (pb.lift (rename wk) (fun _ _ h => h.renameTerms _))
  | @pi _ _ tag _ _ first second =>
    rw [typeOf] at seen
    obtain ⟨x,dom,rest⟩ := bind_ok seen
    obtain ⟨hint,captured,tail⟩ := bind_ok rest
    obtain ⟨y,cod,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    obtain ⟨a,t,ma,ta,pa⟩ := first dom
    obtain ⟨b,u,mb,tb,pb⟩ := second cod
    refine ⟨.expression [.symbol "Pi",a,.expression [.symbol tag,b]],.pi t u,
      ?_,?_,betaPi pa pb⟩
    · rw [hopTypeAt,captured]
      simp only [ma,mb,bind,pure,Except.bind,Except.pure]
    · rw [typeOf,ta,captured]
      simp only [tb,bind,pure,Except.bind,Except.pure]
  | @collection k x _ elem =>
    rw [typeOf] at seen
    obtain ⟨family,kind,tail⟩ := bind_ok seen
    obtain ⟨t,read,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    obtain ⟨a,u,ma,ta,pa⟩ := elem read
    refine ⟨.expression [.symbol k,a],_,?_,?_,collection_type table pa family⟩
    · rw [hopTypeAt]
      · simp only [List.mapM_cons,List.mapM_nil,typeSymbol,ma,bind,pure,Except.bind,Except.pure]
      all_goals simp
    · rw [typeOf,kind,ta]; rfl
  | @family s xs decl args =>
    obtain ⟨t,first,last⟩ := decl.image table
    rw [typeOf,first] at seen
    obtain ⟨fields,read,eq⟩ := bind_ok seen
    cases Except.ok.inj eq
    obtain ⟨ys,ts,mapped,ready,steps,_,_⟩ :=
      transportFields (fun x mem => (args x mem).transported table) read
    let pureBeta := { rules B.root.entry with headEq := fun _ _ => False, computation := .empty }
    refine ⟨.expression (.grounded (.string (sortImage h s)) :: ys),
      (ts.map Prod.snd).foldl Tm.app (liftClosed (expand images t)),?_,?_,?_⟩
    · rw [hopTypeAt,mapped]; rfl
    · rw [typeOf,last,ready]; rfl
    · rw [expandSpine,ConstantExpansion.expand_liftClosed]
      exact advanceSpine (R := pureBeta) .refl steps

#print axioms SortName.image
#print axioms Annotation.transported

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
