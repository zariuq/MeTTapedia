module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LocalProgram
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Exact

/-!
# Opening a rule from observed data

A finite board contains numbered live rows and their actual payloads.
A missing slot has no payload. Matching runs only after every selected
slot has been found in the board. The guard interface takes a single
check or collection pattern, with its binding frame and equation store.
There is no primitive operation on a firing or on a complete transition.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule

open Interface (Frames)
open Bulk (Board visible)
open MeTTaCalculus.OccurrenceCommits

universe uObj uExt uSite
variable {Obj : Type uObj} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}

abbrev Opening (E : Extensions.{uObj,0,uExt} Hom) (a b : Obj) :=
  Σ e : E.Ext a, Hom b (E.target e)

def mentioned {T : Type} (s : Board T O Q) (x : T) : Prop :=
  x ∈ (s.facts.map Prod.fst).map Prod.fst ∨ x ∈ (s.facts.map Prod.fst).map Prod.snd ∨
    ∃ o ∈ s.present, s.slot o = some x

variable (X : Frames Tm Hom) {a b : Obj}
  {E : Extensions.{uObj,0,uExt} Hom} {P : Program.{uObj,0,uSite} Tm}

/-- A fresh opening tests extension of the two assignments on precisely
the terms they mention. No inspection of the labels of dead slots. -/
def fresh (s : Board (Tm a) O Q) (terms : List (Tm b)) (m : Opening E a b) : Prop :=
  ∀ c (g : Hom a c) (h : Hom b c), ∃ u : Hom (E.target m.1) c,
    (∀ t, mentioned s t → X.E (X.act u (X.act (E.weaken m.1) t)) (X.act g t)) ∧
    ∀ t ∈ terms, X.E (X.act u (X.act m.2 t)) (X.act h t)

/-- The input of an individual logical request in the extended frame. -/
structure Problem (T O : Type) where
  store : EquationStore T
  present : Finset O
  slot : O → Option T

def Problem.row {T : Type} (p : Problem T O) (fallback : T) (i : O) :=
  (p.slot i).getD fallback

def guard (p : Problem (Tm a) O) (c : Check (Tm a)) : Prop :=
  let defaultTerm := match c with
    | .equal t _ | .predicate _ t | .count t _ => t
  X.Entails p.store fun _ σ => checkHolds X σ (p.row defaultTerm) p.present c

def collects (p : Problem (Tm a) O) (pattern : Tm a) (seen : Finset O) : Prop :=
  X.Entails p.store fun _ σ => matchesAt X σ (p.row pattern) p.present pattern = seen

def matching (slot : O → Option (Tm a)) (ps : List (Tm a)) (atSlots : List O) :=
  ps.zipWith (fun t o => (t,(slot o).getD t)) atSlots

def equations (slot : O → Option (Tm a)) (r : RuleInstance (Tm a)) (sel : Selection O) :=
  matching slot r.take sel.taken ++ matching slot r.read sel.read ++ r.tell

def problem (s : Board (Tm a) O Q) (σ : Hom a b) (r : RuleInstance (Tm b))
    (sel : Selection O) : Problem (Tm b) O :=
  let slot := fun i => (s.slot i).map (X.act σ)
  ⟨X.applyStore σ (s.facts.map Prod.fst) ++ equations slot r sel,s.present,slot⟩

def issue [One Q] (s : Board (Tm a) O Q) (σ : Hom a b) (r : RuleInstance (Tm b))
    (sel : Selection O) : Change Tm Hom O Q a :=
  let slot := fun i => (s.slot i).map (X.act σ)
  ⟨b,σ,sel,(equations slot r sel).map fun e => (e,1),r.produce,[]⟩

variable [DecidableEq O] (s : Snapshot Tm O Q)
  (f : Firing O E P s.frame)

/-- Expose the frame projection to dependent elaboration. -/
abbrev underlying : State Tm O := ⟨s.frame,s.facts.map Prod.fst,s.present,s.label⟩

theorem mentions_iff (t : Tm s.frame) : mentioned (visible s) t ↔ (underlying s).Mentions t := by
  unfold mentioned State.Mentions
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  exact exists_congr fun o => and_congr_right fun h => by
    change (if o ∈ s.present then some (s.label o) else none) = some t ↔ s.label o = t
    change o ∈ s.present at h
    rw [ite_eq_left h,Option.some.injEq]

theorem fresh_iff :
    fresh X (visible s) f.rule.terms (E := E) ⟨f.ext,f.opening⟩ ↔ f.Fresh X (underlying s) := by
  simp only [fresh,Firing.Fresh,mentions_iff,underlying]

abbrev enabled := Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit))

def context : Problem (Tm (E.target f.ext)) O :=
  problem X (visible s) (E.weaken f.ext) (f.opened X) f.selection

theorem row_live (t : Tm (E.target f.ext)) {o : O} (h : o ∈ s.present) :
    (context X s f).row t o = f.row X (underlying s) o := by
  simp [context,problem,Problem.row,visible,Access.atCut,h,Firing.row]

theorem pairs (patterns : List (Tm (E.target f.ext))) (positions : List O)
    (live : ∀ o ∈ positions, o ∈ s.present) :
    matching (context X s f).slot patterns positions =
      f.matching X (underlying s) patterns positions := by
  induction patterns generalizing positions with
  | nil => rfl
  | cons t ts ih =>
    cases positions with
    | nil => rfl
    | cons o os =>
      have first := row_live X s f t (live o List.mem_cons_self)
      have rest := ih os (fun i h => live i (List.mem_cons_of_mem _ h))
      exact congrArg₂ List.cons (congrArg (Prod.mk t) first) rest

theorem equations_match (h : enabled s f) :
    equations (context X s f).slot (f.opened X) f.selection =
      f.matching X (underlying s) (f.opened X).take f.selection.taken ++
        f.matching X (underlying s) (f.opened X).read f.selection.read ++ (f.opened X).tell := by
  rw [equations,pairs,pairs]
  · exact fun _ ht => h.kept_subset (List.mem_toFinset.mpr ht)
  · exact fun _ ht => h.taken_subset (List.mem_toFinset.mpr ht)

theorem stores (h : enabled s f) : (context X s f).store = f.information X (underlying s) := by
  change X.applyStore (E.weaken f.ext) (underlying s).knowledge ++
    equations (context X s f).slot (f.opened X) f.selection = _
  rw [equations_match X s f h]
  simp [Firing.information,List.append_assoc]

theorem edits [One Q] (h : enabled s f) :
    issue X (visible s) (E.weaken f.ext) (f.opened X) f.selection =
      (Exact.delta X (underlying s) f : Change Tm Hom O Q s.frame) := by
  have eq := equations_match X s f h
  unfold issue Exact.delta
  dsimp only
  exact congrArg (fun facts => Change.mk (E.target f.ext) (E.weaken f.ext) f.selection
    (facts.map fun e => (e,(1:Q))) (f.opened X).produce []) eq

theorem matched (t pat : Tm (E.target f.ext)) (σ : Hom (E.target f.ext) b) :
    matchesAt X σ ((context X s f).row t) s.present pat =
      matchesAt X σ (f.row X (underlying s)) s.present pat := by
  ext i
  rw [mem_matchesAt,mem_matchesAt]
  exact and_congr_right fun h => by rw [row_live X s f t h]

theorem guard_iff (h : enabled s f) (c : Check (Tm (E.target f.ext))) :
    guard X (context X s f) c ↔
      X.Entails (f.information X (underlying s)) (fun _ σ => checkHolds X σ (f.row X (underlying s)) s.present c) := by
  unfold guard
  rw [stores X s f h]
  apply forall_congr' ; intro b
  apply forall_congr' ; intro σ
  apply forall_congr' ; intro _
  cases c with
  | equal => rfl
  | predicate q pat =>
    apply Quantifier.holds_congr q
    intro o live
    rw [row_live X s f _ live]
  | count pat n => exact iff_of_eq (congrArg (fun rows : Finset O => rows.card = n)
      (matched X s f pat pat σ))

theorem collects_iff (h : enabled s f) (pat : Tm (E.target f.ext)) (seen : Finset O) :
    collects X (context X s f) pat seen ↔
      X.Entails (f.information X (underlying s)) (fun _ σ => matchesAt X σ (f.row X (underlying s)) s.present pat = seen) := by
  unfold collects
  rw [stores X s f h]
  exact forall_congr' fun _ => forall_congr' fun σ => forall_congr' fun _ =>
    iff_of_eq (congrArg (· = seen) (matched X s f pat pat σ))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule
