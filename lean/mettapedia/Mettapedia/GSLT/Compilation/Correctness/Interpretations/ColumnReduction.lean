module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequencePositions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionReadback

/-!
# Reading an operator image at a moving field

Specialize the declared action once at distinct formal variables.
The reductions to its body lift along every assignment. They preserve
the typing of the displayed endpoints even when the image forgets an
argument, changes its position or binds a new variable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

variable {A B P : Program} {n m : Nat} {a : ActionOf A B}

namespace Column

/-- One position viewed from its two outer endpoints. The selected
arguments are opened under the number of binders declared at this site. -/
inductive Opening {P : Program} (c : Column) : P.State → P.State → P.State → P.State → Prop where
  | atSlot {n m : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
      {v w : Endpoint n} {Δ : Context m} {ks : List (Call P.root.judgments m)}
      {p q : Endpoint m}
      {V : AtPoint P.root ⟨n,Γ,hs,v⟩} {W : AtPoint P.root ⟨n,Γ,hs,w⟩}
      {u : AtPoint P.root ⟨m,Δ,ks,p⟩} {z : AtPoint P.root ⟨m,Δ,ks,q⟩}
      (σ τ : Assignment c.head.before.arity n)
      (left : unpack c.head v.value = some σ) (right : unpack c.head w.value = some τ)
      (off : (forward σ).eraseIdx c.slot.rev.val = (forward τ).eraseIdx c.slot.rev.val)
      (inner : under c.width Γ hs ⟨subst σ c.sort,σ c.slot⟩ ⟨subst τ c.sort,τ c.slot⟩ =
        some ⟨m,Δ,ks,.step p q⟩) :
      Opening (P := P) c ⟨_,V⟩ ⟨_,u⟩ ⟨_,W⟩ ⟨_,z⟩

variable {c d : Column} {X x Y y : P.State} {j : Nat}

theorem Opening.level (o : Opening c X x Y y) : Level x y := by
  cases o with
  | @atSlot n m Γ hs v w Δ ks p q _ _ u z σ τ _ _ off inner =>
    exact (Program.level_iff (P := P) (x := ⟨_,u⟩) (y := ⟨_,z⟩) rfl rfl).mpr (under_sort _ (lookup_agrees _ c.slot fun l less =>
      agree_off off l (ne_of_gt less)) inner)

theorem Opening.parts (o : Opening c X x Y y) (atSite : atPosition P j = some c) :
    Parts j X x Y y := by
  obtain ⟨s,r,here,active,port,width⟩ := located atSite
  cases o with
  | @atSlot n m Γ hs v w Δ ks p q _ _ _ _ σ τ l r' off inner =>
    refine ⟨⟨n,Γ,hs,.step v w⟩,⟨m,Δ,ks,.step p q⟩,rfl,rfl,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨s,here,Option.bind_eq_some_iff.mpr ⟨r,active,?_⟩⟩
    apply Port.child_step.mpr
    refine ⟨_,_,_,_,port,l,r',?_,?_⟩
    · rw [← Port.field_slot port]
      exact off
    · rw [width]
      exact inner

theorem of_parts (part : Parts j X x Y y) :
    ∃ c, atPosition P j = some c ∧ Opening c X x Y y := by
  obtain ⟨s,r,n,Γ,hs,v,w,m,Δ,ks,p,q,here,active,hX,hY,hx,hy,child⟩ := part.written
  obtain ⟨i,k,σ,τ,port,l,r',off,inner⟩ := Port.child_step.mp child
  refine ⟨⟨i,k,r.width⟩,by simp [atPosition,here,active,port],?_⟩
  obtain ⟨_,V⟩ := X
  obtain ⟨_,W⟩ := Y
  obtain ⟨_,u⟩ := x
  obtain ⟨_,z⟩ := y
  cases hX
  cases hY
  cases hx
  cases hy
  rw [← Port.field_slot port] at off
  exact .atSlot σ τ l r' off inner

def body (a : ActionOf A B) (c : Column) := Motion.applySlots (template a c)

def reduced (a : ActionOf A B) (c : Column) (v : Endpoint n)
    (σ : Assignment c.head.before.arity n) : Endpoint n :=
  ⟨expand a.val.symbols v.type,subst (a.val.arguments σ) (body a c)⟩

variable {v w : Endpoint n} {σ τ : Assignment c.head.before.arity n}
    {Γ : Context n} {hs : List (Call A.root.judgments n)}

theorem steps (a : ActionOf A B) (seen : unpack c.head v.value = some σ) :
    ConversionCoherence.StepStar (rules B.root.entry)
      (expand a.val.symbols v.value) (reduced a c v σ).value := by
  rw [← template_subst a c seen]
  exact Relation.ReflTransGen.lift (p := StepCore Tower.rules.computation Tower.rules.headEq)
    (subst (a.val.arguments σ)) (fun _ _ h => h.substitute _) _ _ (Motion.applySlots_steps _)

theorem displays (a : ActionOf A B) (seen : unpack c.head v.value = some σ) :
    Alternatives B (a.val.endpoint v) (reduced a c v σ) := by
  refine ⟨.same _,.computation ?_⟩
  have conv {x y : Term n} (s : ConversionCoherence.StepStar (rules B.root.entry) x y) :
      Conv Tower.rules.headEq x y Tower.rules.computation := by
    induction s with
    | refl => exact .refl _
    | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)
  exact conv (steps a seen)

theorem formed (a : ActionOf A B) (V : AtPoint A.root ⟨n,Γ,hs,v⟩)
    (seen : unpack c.head v.value = some σ) :
    AtPoint B.root ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,reduced a c v σ⟩ := by
  have original : AtPoint B.root ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,a.val.endpoint v⟩ :=
    OpenAction.Typed.point a.property V
  obtain ⟨facts,context,typed⟩ := formed_iff.mp original
  exact formed_iff.mpr ⟨facts,context,OperatorSubstitution.preserves typed (steps a seen)⟩

theorem erased (a : ActionOf A B) (absent : c.slot ∉ (body a c).support)
    (off : (forward σ).eraseIdx c.slot.rev.val = (forward τ).eraseIdx c.slot.rev.val) :
    (reduced a c v σ).value = (reduced a c w τ).value := by
  have free : c.slot ∉ (body a c).freeVariables := by simpa using absent
  apply (subst_eq_iff_agree_freeVariables _ _ _).mpr
  intro l mem
  exact congrArg (expand a.val.symbols) (agree_off off l (by rintro rfl; exact free mem))

end Column

#print axioms Column.formed
#print axioms Column.erased

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
