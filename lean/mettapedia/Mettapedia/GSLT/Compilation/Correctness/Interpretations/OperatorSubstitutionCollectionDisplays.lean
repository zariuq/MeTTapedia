module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionSorts

/-!
# Readback of explicitly annotated and bare collections

The annotation is read in its ambient dependent telescope. Vectors
and bags retain all member positions. For sets the source and target
displays must give the same partition into equal members. A bare
constructor packs the displayed fields into a single operand. An
already wrapped collection must be recognized as such at both ends.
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

open ConstructorNames (collLit unfoldCollLit unfoldCollLit_iff unfoldCollLit_eq)
open SourceOperands (Member membersAt carrier typeOf)
open Mettapedia.GSLT.FamilyInterpretation (hopTypeAt)

variable {k : CollType} {S T : Motion.Theory} {tag : String} {elem : Atom} {U V : Term n}
  {left right : List (Member n)}

/-- A finite test on the actual equality decisions made by the two
displays. There is no injectivity requirement for bags or vectors. -/
def keepsClasses (k : CollType) (left right : List (Member n)) : Bool :=
  k != .hashSet || (left.zip right).all fun x => (left.zip right).all fun y =>
    decide (x.1.2 = y.1.2) == decide (x.2.2 = y.2.2)

theorem keepsClasses_iff :
    keepsClasses k left right ↔ (k = .hashSet → SameClasses left right) := by
  by_cases set : k = .hashSet
  · subst k
    simp [keepsClasses,SameClasses,List.all_eq_true]
  · simp [keepsClasses,set]

/-- An injective change of the represented values is sufficient.
It does not constrain the annotations or binder names. -/
theorem classes_injective {f : Term n → Term n} (injective : Function.Injective f)
    (pairs : List.Forall₂ (fun x y : Member n => y.2 = f x.2) left right) :
    SameClasses left right := by
  intro x y first u v second
  rw [List.forall₂_zip pairs first,List.forall₂_zip pairs second]
  exact ⟨congrArg f,fun eq => injective eq⟩

/-- Two distinct source members can map to one receiving member.
In that case their printed sets have different lengths and the
uncontracted list law would give the wrong observation. -/
theorem collapsed_members (x y z : Member n) (distinct : x.2 ≠ y.2) :
    (membersAt .hashSet [x,y]).length = 2 ∧
    (membersAt .hashSet [z,z]).length = 1 ∧
    ¬ keepsClasses .hashSet [x,y] [z,z] := by
  refine ⟨by simp [membersAt,distinct],by simp [membersAt],?_⟩
  intro yes
  exact distinct (((keepsClasses_iff.mp yes) rfl x z (by simp) y z (by simp)).mpr rfl)

def collection (tag : String) (elem : Atom) (xs : List Atom) : Atom :=
  .expression (.expression [.symbol tag,elem] :: xs)

def content (k : CollType) (U : Term n) (fields : List (Member n)) : Member n :=
  (.collection k ((membersAt k fields).map Prod.fst) none,
    collLit k U ((membersAt k fields).map Prod.snd))

private theorem notFree (family : SourceOperands.kind tag = .ok k) : tag ≠ "Free" := by
  rintro rfl
  contradiction

theorem collection_value (family : SourceOperands.kind tag = .ok k)
    (annotation : typeOf T n names elem = .ok U)
    (items : values T n names xs = .ok fields) :
    value T n names (collection tag elem xs) = .ok (content k U fields) := by
  rw [collection,value]
  · rw [family,annotation,items]
    rfl
  simp [notFree family]

theorem hopCollection (family : SourceOperands.kind tag = .ok k)
    (annotation : hopTypeAt h names elem = .ok b)
    (items : xs.mapM (hopObjectAt h names) = .ok ys) :
    hopObjectAt h names (collection tag elem xs) = .ok (collection tag b ys) := by
  rw [collection,hopObjectAt]
  · rw [annotation,items]; rfl
  simp [notFree family]

/-- Every image of this displayed list that involves set contraction
must preserve its equality classes. Both lists are obtained by reading
the members, before contraction. -/
def ClassCondition (B : Program) (h : Hop) (k : CollType) (names : Binders) (xs : List Atom)
    (fields : List (Member n)) : Prop :=
  k = .hashSet → ∀ ys ts, xs.mapM (hopObjectAt h names) = .ok ys →
    values B.root n names ys = .ok ts → SameClasses fields ts

theorem classCondition_iff {ts : List (Member n)}
    (mapped : xs.mapM (hopObjectAt h names) = .ok ys) (read : values B.root n names ys = .ok ts) :
    ClassCondition B h k names xs fields ↔ keepsClasses k fields ts := by
  rw [keepsClasses_iff]
  constructor
  · intro test set
    exact test set ys ts mapped read
  · intro test set other items made seen
    cases Except.ok.inj (mapped.symm.trans made)
    cases Except.ok.inj (read.symm.trans seen)
    exact test set

theorem bag_classes (B : Program) (h : Hop) (names : Binders) (xs : List Atom)
    (fields : List (Member n)) : ClassCondition B h .hashBag names xs fields := by
  intro impossible
  contradiction

theorem vector_classes (B : Program) (h : Hop) (names : Binders) (xs : List Atom)
    (fields : List (Member n)) : ClassCondition B h .vec names xs fields := by
  intro impossible
  contradiction

theorem annotated_image (table : registry A.root.entry B.root.entry h = some images)
    (family : SourceOperands.kind tag = .ok k)
    (typeSyntax : Annotation A B h elem)
    (inside : ∀ a ∈ xs, Object A B h a)
    (annotation : typeOf A.root n names elem = .ok U)
    (items : values A.root n names xs = .ok fields)
    (classes : ClassCondition B h k names xs fields) :
    ∃ b q u, hopObjectAt h names (collection tag elem xs) = .ok b ∧
      value B.root n names b = .ok (q,u) ∧
      BetaSteps (expand images (content k U fields).2) u := by
  obtain ⟨ann,V,translated,readType,element⟩ := typeSyntax.transported table annotation
  obtain ⟨ys,ts,mapped,ready,steps,_,_⟩ :=
    transportFields (fun x mem => (inside x mem).transported table) items
  exact ⟨_,_,_,hopCollection family translated mapped,collection_value family readType ready,
    collection_members table element steps (fun set => classes set _ _ mapped ready)⟩

/-- A bare collection must not be mistaken for the single, already
wrapped operand. Only a singleton can be ambiguous in this way. -/
def Bare (k : CollType) (U : Term n) (fields : List (Member n)) : Prop :=
  ∀ p xs, fields ≠ [(p,collLit k U xs)]

theorem bare_of_length (k : CollType) (U : Term n) (many : fields.length ≠ 1) :
    Bare k U fields := by
  intro p xs eq
  exact many (by rw [eq]; rfl)

/-- A specialization has priority over the collection display rule.
The latter therefore applies only at a direct carrier site. -/
structure CarrierSite (T : Motion.Theory) (raw : String) (k : CollType) (sort : Term 0) : Prop where
  chosen : carrier T (literalHead raw) = some (k,sort)
  unspecialized : ∀ shape, constructor T.entry (Blocks.code (literalHead raw) shape) = none

variable {sort : Term 0}

theorem wrapped_read {ys' : List (Term n)} (site : CarrierSite T raw k sort)
    (seen : values T n names xs = .ok [(q,collLit k (liftClosed sort) ys')]) :
    value T n names (.expression (.grounded (.string raw) :: xs)) = .ok (p,v) ↔
      p = .apply (literalHead raw) [q] ∧
      readHead T.entry (literalHead raw) [collLit k (liftClosed sort) ys'] = some v := by
  have wrapper := (unfoldCollLit_iff (k := k) (A := (liftClosed sort : Term n)) (xs := ys')).mpr rfl
  rw [value,seen]
  simp only [bind,pure,Except.bind,Except.pure,site.chosen,site.unspecialized,Option.isSome_none,
    Bool.false_eq_true,ite_false,ite_self,wrapper,beq_self_eq_true,Bool.and_true,ite_true]
  cases readHead T.entry (literalHead raw) [collLit k (liftClosed sort : Term n) ys'] with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨_,bad⟩; contradiction
  | some t => simp [eq_comm]

theorem bare_read (site : CarrierSite T raw k sort)
    (seen : values T n names xs = .ok fields)
    (bare : Bare k (liftClosed sort) fields) :
    value T n names (.expression (.grounded (.string raw) :: xs)) = .ok (p,v) ↔
      p = .apply (literalHead raw) [(content k (liftClosed sort) fields).1] ∧
      readHead T.entry (literalHead raw) [(content k (liftClosed sort) fields).2] = some v := by
  let final := fun fields : List (Member n) =>
    match readHead T.entry (literalHead raw) [(content k (liftClosed sort) fields).2] with
    | some t => Except.ok (Pattern.apply (literalHead raw) [(content k (liftClosed sort) fields).1], t)
    | none => Except.error s!"invalid collection application {literalHead raw}"
  have form : value T n names (.expression (.grounded (.string raw) :: xs)) = final fields := by
    rw [value,seen]
    simp only [bind,pure,Except.bind,Except.pure,site.chosen,site.unspecialized,Option.isSome_none,
      Bool.false_eq_true,ite_false,ite_self]
    cases fields with
    | nil =>
      dsimp only [final,content]
      cases readHead T.entry (literalHead raw)
        [collLit k (liftClosed sort : Term n) ((membersAt k []).map Prod.snd)] <;> rfl
    | cons first rest =>
      cases rest with
      | cons x xs =>
        dsimp only [final,content]
        cases readHead T.entry (literalHead raw)
          [collLit k (liftClosed sort : Term n) ((membersAt k (first :: x :: xs)).map Prod.snd)] <;>
            rfl
      | nil =>
        obtain ⟨a,t⟩ := first
        dsimp only [final,content]
        cases wrapped : unfoldCollLit t with
        | none =>
          cases readHead T.entry (literalHead raw)
            [collLit k (liftClosed sort : Term n) ((membersAt k [(a,t)]).map Prod.snd)] <;> rfl
        | some slot =>
          obtain ⟨j,A,items⟩ := slot
          have distinct : ¬ (k == j && A == liftClosed sort) = true := by
            intro eq
            obtain ⟨rfl,same⟩ := (Bool.and_eq_true_iff.mp eq).imp eq_of_beq eq_of_beq
            rw [same] at wrapped
            exact bare a items (by rw [unfoldCollLit_eq wrapped])
          simp only [distinct,Bool.false_eq_true,ite_false]
          cases readHead T.entry (literalHead raw)
            [collLit k (liftClosed sort : Term n) ((membersAt k [(a,t)]).map Prod.snd)] <;> rfl
  rw [form]
  unfold final
  cases readHead T.entry (literalHead raw) [(content k (liftClosed sort) fields).2] with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨_,bad⟩; contradiction
  | some t => simp [eq_comm]

/-- The selected constructor has a collection domain at both ends.
A printed carrier can be retained when the action has no explicit
operator program or competing type-former image for that spelling. -/
structure CarrierAction (A B : Program) (h : Hop) (raw : String) (k : CollType)
    (sourceSort targetSort : Term 0) : Prop where
  before : CarrierSite A.root raw k sourceSort
  after : CarrierSite B.root raw k targetSort
  source : (ConstructorNames.lookup A.root.entry.view .operation (literalHead raw)).isSome
  target : (ConstructorNames.lookup B.root.entry.view .operation (literalHead raw)).isSome
  implicitHead : h.ops.lookup raw = none
  noAlias : inheritedSort A.root.entry h .operation (literalHead raw) = none

variable {other : Term 0}

theorem CarrierAction.apply (act : CarrierAction A B h raw k sort other)
    (table : registry A.root.entry B.root.entry h = some images)
    (original : readHead A.root.entry (literalHead raw) [U] = some v)
    (steps : BetaSteps (expand images U) V) :
    ∃ t, readHead B.root.entry (literalHead raw) [V] = some t ∧
      BetaSteps (expand images v) t := by
  obtain ⟨d,source⟩ := Option.isSome_iff_exists.mp act.source
  obtain ⟨f,target⟩ := Option.isSome_iff_exists.mp act.target
  have src : constructor A.root.entry (literalHead raw) = some d := by simp [constructor,source]
  have dst : constructor B.root.entry (literalHead raw) = some f := by simp [constructor,target]
  obtain ⟨σ,fields,rfl⟩ := (readHead_iff src _ _).mp original
  refine forwardHead_read (σ := σ)
    (registry_implicit table source act.implicitHead act.noAlias target) dst ?_
  rw [← forward_expanded,← fields]
  exact .cons steps .nil

theorem CarrierAction.hop (act : CarrierAction A B h raw k sort other)
    (mapped : xs.mapM (hopObjectAt h names) = .ok ys) :
    hopObjectAt h names (.expression (.grounded (.string raw) :: xs)) =
      .ok (.expression (.grounded (.string raw) :: ys)) := by
  rw [hopObjectAt,mapped]
  simp only [bind,Except.bind,hopApplication,act.implicitHead]
  rfl

/-- This covers an empty carrier, a singleton that remains a single
member, or any finite list of members. A single nested collection
can instead use the wrapped reading below. -/
theorem bare_image (act : CarrierAction A B h raw k sort other)
    (table : registry A.root.entry B.root.entry h = some images)
    (element : BetaSteps (expand images sort) other)
    (inside : ∀ a ∈ xs, Object A B h a)
    (seen : values A.root n names xs = .ok fields)
    (classes : ClassCondition B h k names xs fields)
    (loose : Bare k (liftClosed sort) fields)
    (retain : ∀ ys ts, xs.mapM (hopObjectAt h names) = .ok ys →
      values B.root n names ys = .ok ts → Bare k (liftClosed other) ts)
    (read : value A.root n names (.expression (.grounded (.string raw) :: xs)) = .ok (p,v)) :
    ∃ b q u, hopObjectAt h names (.expression (.grounded (.string raw) :: xs)) = .ok b ∧
      value B.root n names b = .ok (q,u) ∧ BetaSteps (expand images v) u := by
  obtain ⟨ys,ts,mapped,ready,steps,_,_⟩ :=
    transportFields (fun x mem => (inside x mem).transported table) seen
  have lifted : BetaSteps (expand images (liftClosed sort : Term n)) (liftClosed other) := by
    rw [ConstantExpansion.expand_liftClosed]
    exact element.lift (rename Fin.elim0) (fun _ _ h => h.renameTerms _)
  have path := collection_members table lifted steps (k := k) (fun set => classes set _ _ mapped ready)
  obtain ⟨_,head⟩ := (bare_read act.before seen loose).mp read
  obtain ⟨t,target,outer⟩ := act.apply table head path
  refine ⟨_,.apply (literalHead raw) [(content k (liftClosed other) ts).1],t,
    act.hop mapped,?_,outer⟩
  exact (bare_read act.after ready (retain _ _ mapped ready)).mpr ⟨rfl,target⟩

/-- The target wrapper is an actual collection of the required
family and element type. A nested collection cannot silently turn
into a new element of an additional outer collection. -/
theorem wrapped_image {before after : List (Term n)} {r : Pattern}
    (act : CarrierAction A B h raw k sort other)
    (table : registry A.root.entry B.root.entry h = some images)
    (seen : value A.root n names a = .ok (q,collLit k (liftClosed sort) before))
    (mapped : hopObjectAt h names a = .ok b)
    (ready : value B.root n names b = .ok (r,collLit k (liftClosed other) after))
    (child : BetaSteps (expand images (collLit k (liftClosed sort) before))
      (collLit k (liftClosed other) after))
    (read : value A.root n names (.expression [.grounded (.string raw),a]) = .ok (p,v)) :
    ∃ t, hopObjectAt h names (.expression [.grounded (.string raw),a]) =
        .ok (.expression [.grounded (.string raw),b]) ∧
      value B.root n names (.expression [.grounded (.string raw),b]) =
        .ok (.apply (literalHead raw) [r],t) ∧ BetaSteps (expand images v) t := by
  have old : values A.root n names [a] = .ok [(q,collLit k (liftClosed sort) before)] := by
    rw [values,seen,values]; rfl
  have new : values B.root n names [b] = .ok [(r,collLit k (liftClosed other) after)] := by
    rw [values,ready,values]; rfl
  obtain ⟨_,head⟩ := (wrapped_read act.before old).mp read
  obtain ⟨t,target,path⟩ := act.apply table head child
  refine ⟨t,act.hop ?_,(wrapped_read act.after new).mpr ⟨rfl,target⟩,path⟩
  rw [List.mapM_cons,mapped,List.mapM_nil]; rfl

/-- The display theorem for any of the preceding forms can be used
at a dependent type without a separate typing proof at the receiver. -/
theorem display_typing {Γ : Context n} {ty : Term n}
    (checked : Valid B.root.entry (signatureChecks A.root.entry images))
    (typed : Judgment (rules A.root.entry) Γ v ty)
    (steps : BetaSteps (expand images v) u) :
    Judgment (rules B.root.entry) (expandCtx images Γ) u (expand images ty) :=
  preserves ((signature_iff.mp checked).judgment typed) (beta_in_entry _ steps)

#print axioms annotated_image
#print axioms bare_image
#print axioms wrapped_image
#print axioms bare_read
#print axioms wrapped_read

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
