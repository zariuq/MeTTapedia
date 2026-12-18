module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.TypingStates
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.DependentControls

/-!
# Transport of occurrence schedules across reduction fragments

Knowledge in each state must be solvable. Match the computational
labels and occurrence selections, not the auxiliary guard proofs.
The target can take an unguarded firing at each matching reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.TypingStates.Correspondence

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open FormationSensitiveContextual
open Interface.Dependent (Entry frames)
open MeTTaCalculus.OccurrenceCommits (mem_fire fire)

variable {H O : Type} {R S : Rules H}

abbrev Region (H : Type) := ∀ {n : ℕ}, Tm H n → Prop

inductive Aligned (P : Region H) : LState R O → LState S O → Prop where
  | states {n : ℕ} (a b : Ctx H n)
      (left : FormationSensitive.ContextFormation R a) (right : FormationSensitive.ContextFormation S b)
      (p : Finset O) (lab : O → Tm H n)
      (k : EquationStore (Entry (⟨n,a,left⟩ : Context R)))
      (l : EquationStore (Entry (⟨n,b,right⟩ : Context S)))
      (ok : (frames R).Solvable k) (live : (frames S).Solvable l)
      (good : ∀ i ∈ p, P (lab i)) :
      Aligned P ⟨⟨n,a,left⟩,k,p,lab⟩ ⟨⟨n,b,right⟩,l,p,lab⟩

variable {P : Region H} {s : LState R O} {t : LState S O}

theorem Aligned.symm (a : Aligned P s t) : Aligned P t s := by
  cases a with
  | states a b left right p lab k l ok live good =>
    exact .states b a right left p lab l k live ok good

theorem Aligned.solvable (a : Aligned P s t) :
    (frames R).Solvable s.knowledge ∧ (frames S).Solvable t.knowledge := by
  cases a with | states _ _ _ _ _ _ _ _ ok live _ => exact ⟨ok,live⟩

theorem Aligned.present (a : Aligned P s t) : s.present = t.present := by
  cases a; rfl

theorem Aligned.labels (a : Aligned P s t) (i : O) :
    HEq (s.label i) (t.label i) := by
  cases a; rfl

def Forwards (R S : Rules H) (P : Region H) : Prop :=
  ∀ {n : ℕ} {a b : Tm H n}, P a → Reduces R a b → Reduces S a b ∧ P b

variable [DecidableEq O]

abbrev machine (R : Rules H) (O : Type) [DecidableEq O] :=
  (computeStep (rules := R) (O := O)).toStep

theorem Aligned.advance (a : Aligned P s t) (law : Forwards R S P)
    (f : Compute s) (enable : (machine R O).Admits f) :
    ∃ g : Compute t, ∃ ok : (machine S O).Admits g,
      f.taken = g.taken ∧ f.made = g.made ∧ HEq f.target g.target ∧
        Aligned P ((machine R O).result f enable) ((machine S O).result g ok) := by
  cases a with
  | @states n x y l r p lab k q can act good =>
    have active : f.taken ∈ p :=
      enable.2.1.taken_subset (by simp [Compute.selection, Selection.commit])
    obtain ⟨step,new⟩ := law (good f.taken active) f.reduces
    let g : Compute (⟨⟨n,y,r⟩,q,p,lab⟩ : LState S O) :=
      ⟨f.taken,f.made,f.target,step,[]⟩
    have ok : (machine S O).Admits g := by
      refine ⟨enable.1,enable.2.1,act,?_⟩
      intro _ _ _ _ h
      cases h
    refine ⟨g,ok,rfl,rfl,HEq.rfl,?_⟩
    change Aligned P f.after g.after
    apply Aligned.states x y l r _ _ k q can act
    intro i hi
    by_cases made : i = f.made
    · simpa only [made,↓reduceIte] using new
    · have old : i ∈ p := by
        rcases mem_fire.mp hi with ⟨member,_⟩ | born
        · exact member
        · exact absurd (by simpa [Compute.selection,Selection.commit] using born) made
      simpa only [made,↓reduceIte] using good _ old

def trace {s : LState R O} (r : (machine R O).Run s) :=
  r.word.map fun e => (e.2.taken,e.2.made,(⟨e.1.frame.arity,e.2.target⟩ : Σ n, Tm H n))

theorem Aligned.run (a : Aligned P s t) (law : Forwards R S P) (r : (machine R O).Run s) :
    ∃ r' : (machine S O).Run t, trace r = trace r' ∧ Aligned P r.last r'.last := by
  induction r generalizing t with
  | nil => exact ⟨.nil t,rfl,a⟩
  | @cons s f ok rest ih =>
    obtain ⟨g,allowed,taken,made,target,h⟩ := a.advance law f ok
    obtain ⟨later,tail,last⟩ := ih h
    refine ⟨.cons g allowed later,?_,last⟩
    change (f.taken,f.made,_) :: trace rest = (g.taken,g.made,_) :: trace later
    rw [taken,made,tail]
    have arity : s.frame.arity = t.frame.arity := by cases a; rfl
    exact congrArg (fun z => (g.taken,g.made,z) :: trace later) (Sigma.ext arity target)

def Done (s : LState R O) := ∀ f : Compute s, ¬ (machine R O).Admits f

def Next (u s : LState R O) :=
  ∃ f : Compute s, ∃ ok : (machine R O).Admits f, (machine R O).result f ok = u

theorem Aligned.done (a : Aligned P s t) (law : Forwards R S P) (halt : Done t) : Done s := by
  intro f enabled
  obtain ⟨g,allowed,_⟩ := a.advance law f enabled
  exact halt g allowed

theorem Aligned.terminates (a : Aligned P s t) (law : Forwards R S P)
    (halt : Acc Next t) : Acc Next s := by
  induction halt generalizing s with
  | intro t _ ih =>
    constructor
    rintro u ⟨f,ok,rfl⟩
    obtain ⟨g,allowed,_,_,_,next⟩ := a.advance law f ok
    exact ih _ ⟨g,allowed,rfl⟩ next

namespace Controls

open Interface.Dependent Interface.Dependent.Consumer

abbrev here := extend (empty tiny) groundType

def conflict : EquationStore (Entry here) :=
  [(Entry.last (empty tiny) groundType, identityEntry.reindex (projectionHom _ groundType))]

def loaded (k : EquationStore (Entry here)) : LState tiny Bool :=
  ⟨here,k,{false},fun _ => redex⟩

def beta (k : EquationStore (Entry here)) : Compute (loaded k) :=
  ⟨false,true,.lam (.var 0),.betaPi (.var 0) (.lam (.var 0)),[]⟩

theorem typed (k : EquationStore (Entry here)) :
    Typed here (loaded k).present (loaded k).label := by
  intro _ _
  exact ⟨⟨⟨arrow,.universe,rfl,arrow_formed _⟩,⟨_,redex_typed _⟩⟩,rfl⟩

theorem ready : (machine tiny Bool).Admits (beta []) := by
  refine ⟨by simp [beta,Compute.selection],?_,⟨here,𝟙 _,?_⟩,?_⟩
  · constructor <;> simp [loaded,beta,Compute.selection,Selection.commit]
  · intro _ h; cases h
  · intro _ _ _ _ h; cases h

theorem blocked : Done (loaded conflict) :=
  fun _ ok => illTyped_unsolvable ok.2.2.1

theorem not_aligned (good : Region TinyHead) :
    ¬ Aligned good (loaded []) (loaded conflict) := by
  intro h
  exact illTyped_unsolvable h.solvable.2

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.TypingStates.Correspondence
