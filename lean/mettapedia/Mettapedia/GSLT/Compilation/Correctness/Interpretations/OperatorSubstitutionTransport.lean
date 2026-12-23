module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionApplication

/-!
# Transport under names and binders

The printed image of a subterm is again a legal operand for the
next enclosing template. Nominal words are distinct from their sorts.
A scalar uses the same parameter tag before and after the hop.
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

/-- Width is determined by the displayed outer binder block except
when a computed image can replace the whole head. -/
def FixedWidth (h : Hop) (a : Atom) : Prop :=
  ∀ raw xs, a = .expression (.grounded (.string raw) :: xs) → h.ops.lookup raw = none

/-- Only the declarations and spellings reached by this expression
are required to have direct displays. The signature action itself
still accounts for all registrations. -/
inductive Object (A B : Program) (h : Hop) : Atom → Prop where
  | reference (x : String) : Object A B h (.symbol x)
  | scalar {g : GroundedValue}
      (same : ∀ s tag, SourceOperands.scalar A.root (.grounded g) = some (s,tag) →
        ∃ t, SourceOperands.scalar B.root (.grounded g) = some (t,tag)) :
      Object A B h (.grounded g)
  | nominal {s w : Atom} {sort word : String} {d f : ConstructorNames.Interpretation}
      (typeName : freeText s = some sort) (name : freeText w = some word)
      (source : ConstructorNames.lookup A.root.entry.view .operation
        (Motion.nominalHead sort word) = some d)
      (target : ConstructorNames.lookup B.root.entry.view .operation
        (Motion.nominalHead (sortImage h sort) word) = some f) :
      Object A B h (.expression [.expression [.symbol "Free",s],w])
  | operation {raw : String} {xs : List Atom} {d : ConstructorNames.Interpretation}
      (direct : Direct A.root (literalHead raw))
      (source : ConstructorNames.lookup A.root.entry.view .operation (literalHead raw) = some d)
      (allowed : Applicable A B h raw) (each : ∀ x ∈ xs, Object A B h x) :
      Object A B h (.expression (.grounded (.string raw) :: xs))
  | bind {tag : String} {hint : Option String} {x : Atom}
      (read : SourceOperands.binder tag = .ok hint) (fresh : Local B.root hint)
      (body : Object A B h x) : Object A B h (.expression [.symbol tag,x])
  | eval {head : Atom} {xs : List Atom} (fn : Object A B h head)
      (each : ∀ x ∈ xs, Object A B h x) :
      Object A B h (.expression (.symbol "@apply" :: head :: xs))
  | group {i : Int} {x : Atom} (body : Object A B h x) :
      Object A B h (.expression [.symbol "@bind",.grounded (.int i),x])

def Transported (B : Program) (h : Hop) (images : Bodies Tower.Head) (names : Binders)
    (a : Atom) (p : Pattern) (v : Term n) : Prop :=
  ∃ b q u, hopObjectAt h names a = .ok b ∧ value B.root n names b = .ok (q,u) ∧
    BetaSteps (expand images v) u ∧ Operand B.root b ∧ Lambdas id p q ∧
    (FixedWidth h a → Blocks.width p = Blocks.width q)

@[simp] theorem hopSymbol (h : Hop) (names : Binders) (x : String) :
    hopObjectAt h names (.symbol x) = .ok (.symbol x) := by
  rw [hopObjectAt] <;> simp [pure,Except.pure]

@[simp] theorem hopGround (h : Hop) (names : Binders) (x : GroundedValue) :
    hopObjectAt h names (.grounded x) = .ok (.grounded x) := by
  rw [hopObjectAt] <;> simp [pure,Except.pure]

/-- Translation cannot change the interpretation of a literal scalar
when the receiving table registers the same parameter tag. -/
theorem moveScalar {g : GroundedValue}
    (same : ∀ s tag, scalar A.root (.grounded g) = some (s,tag) →
      ∃ t, scalar B.root (.grounded g) = some (t,tag))
    (seen : value A.root n names (.grounded g) = .ok (p,v)) :
    Transported B h images names (.grounded g) p v := by
  rw [value] at seen
  cases original : scalar A.root (.grounded g) with
  | none => rw [original] at seen; contradiction
  | some st =>
    obtain ⟨s,tag⟩ := st
    obtain ⟨t,current⟩ := same _ _ original
    rw [original] at seen
    dsimp only at seen
    split at seen <;> try contradiction
    rename_i j atTag
    obtain ⟨i,rfl,rfl,_⟩ := storeReference seen
    refine ⟨.grounded g,.bvar i.val,.var i,hopGround ..,?_,.refl,.literal rfl,.other (by simp),fun _ => rfl⟩
    rw [value,current]
    simp only [atTag]
    exact seen

private def renamedSort (h : Hop) : Atom → Atom
  | .grounded (.string a) => .grounded (.string (sortImage h a))
  | .symbol a => .symbol (sortImage h a)
  | other => other

private theorem renamedText {s : Atom} {sort : String} (h : Hop)
    (typeName : freeText s = some sort) :
    freeText (renamedSort h s) = some (sortImage h sort) := by
  unfold freeText at typeName
  split at typeName <;> cases typeName <;> rfl

private theorem nominalValue {T : Motion.Theory} {s w : Atom} {sort word : String}
    (typeName : freeText s = some sort) (name : freeText w = some word)
    (found : ConstructorNames.lookup T.entry.view .operation
      (Motion.nominalHead sort word) = some d) :
    value T n names (.expression [.expression [.symbol "Free",s],w]) = .ok (p,v) ↔
      p = .apply (Motion.nominalHead sort word) [] ∧
      readHead T.entry (Motion.nominalHead sort word) [] = some v := by
  have selected : constructor T.entry (Motion.nominalHead sort word) = some d :=
    by simp [constructor,found]
  rw [value]
  by_cases zero : d.before.arity = 0
  · have key : nominal T s w = some (Motion.nominalHead sort word) := by
      simp [nominal,typeName,name,Motion.nominal?,selected,zero,guard]
    rw [key]
    dsimp only
    cases readHead T.entry (n := n) (Motion.nominalHead sort word) [] with
    | none =>
      constructor
      · intro bad; contradiction
      · rintro ⟨_,bad⟩; contradiction
    | some t =>
      constructor
      · intro ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,eq⟩
        cases eq; rfl
  · have key : nominal T s w = none := by
      simp [nominal,typeName,name,Motion.nominal?,selected,zero,guard]
    have no : readHead T.entry (n := n) (Motion.nominalHead sort word) [] = none := by
      simp [readHead,selected,vector,Ne.symm zero]
    rw [key,no]
    constructor
    · intro bad; contradiction
    · rintro ⟨_,bad⟩; contradiction

theorem moveNominal {s w : Atom} {sort word : String}
    (table : registry A.root.entry B.root.entry h = some images)
    (typeName : freeText s = some sort) (name : freeText w = some word)
    (source : ConstructorNames.lookup A.root.entry.view .operation
      (Motion.nominalHead sort word) = some d)
    (target : ConstructorNames.lookup B.root.entry.view .operation
      (Motion.nominalHead (sortImage h sort) word) = some f)
    (seen : value A.root n names (.expression [.expression [.symbol "Free",s],w]) = .ok (p,v)) :
    Transported B h images names (.expression [.expression [.symbol "Free",s],w]) p v := by
  obtain ⟨rfl,read⟩ := (nominalValue typeName name source).mp seen
  have selected : constructor A.root.entry (Motion.nominalHead sort word) = some d :=
    by simp [constructor,source]
  have next : constructor B.root.entry (Motion.nominalHead (sortImage h sort) word) = some f :=
    by simp [constructor,target]
  obtain ⟨σ,empty,rfl⟩ := (readHead_iff selected _ _).mp read
  have size : d.before.arity = 0 := by simpa [forward] using (congrArg List.length empty).symm
  have nil : forward (fun i => expand images (σ i)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [forward,size]
  have args : List.Forall₂ BetaSteps (forward (fun i => expand images (σ i))) [] := by
    rw [nil]; exact .nil
  obtain ⟨t,ready,steps⟩ := forwardHead_read (registry_nominal table source target) next args
  refine ⟨.expression [.expression [.symbol "Free",renamedSort h s],w],
    .apply (Motion.nominalHead (sortImage h sort) word) [],t,?_,?_,steps,
    .literal rfl,.other (by simp),fun _ => rfl⟩
  · unfold freeText at typeName
    split at typeName <;> try contradiction
    all_goals rw [hopObjectAt]; rfl
  · exact (nominalValue (renamedText h typeName) name target).mpr ⟨rfl,ready⟩

theorem binder_notApply : SourceOperands.binder "@apply" = .error "expected a binder" := by
  have miss : "@apply".endsWith "." = false := by
    rw [String.endsWith_eq_endsWith_toSlice,String.Slice.endsWith_string_eq_false_iff,
      String.copy_toSlice]
    decide
  simp [SourceOperands.binder,miss]
  rfl

theorem hopEval {f g : Atom}
    (head : hopObjectAt h names f = .ok g)
    (fields : xs.mapM (hopObjectAt h names) = .ok ys) :
    hopObjectAt h names (.expression (.symbol "@apply" :: f :: xs)) =
      .ok (.expression (.symbol "@apply" :: g :: ys)) := by
  cases xs with
  | nil =>
    cases fields
    rw [hopObjectAt,binder_notApply]
    simp only [head,bind,pure,Except.bind,Except.pure,List.reverse_nil]
  | cons x xs =>
    rw [hopObjectAt]
    · rw [List.mapM_cons,hopSymbol,List.mapM_cons,head,fields]
      rfl
    all_goals simp

theorem hopGroup (i : Int) (body : hopObjectAt h names a = .ok b) :
    hopObjectAt h names (.expression [.symbol "@bind",.grounded (.int i),a]) =
      .ok (.expression [.symbol "@bind",.grounded (.int i),b]) := by
  rw [hopObjectAt]
  · simp only [List.mapM_cons,List.mapM_nil,body,hopSymbol,hopGround]
    rfl
  all_goals simp

theorem expandSpine (images : Bodies Tower.Head) (f : Term n) (xs : List (Term n)) :
    expand images (xs.foldl Tm.app f) =
      (xs.map (expand images)).foldl Tm.app (expand images f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons _ xs ih => exact ih _

#print axioms moveScalar
#print axioms moveNominal

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
