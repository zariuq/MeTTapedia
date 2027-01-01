module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementLaws
public import Mettapedia.GSLT.Control.TemplateFrames
public import Mettapedia.GSLT.Compilation.Correctness.ContextualReduction

/-!
# Transport at a carrier whose unit changes name

Packing an empty part reads the declared unit. Splicing the result
erases precisely that unit. On raw terms a second nullary symbol may
acquire the same image, so splicing can erase a member which used to
remain. The criterion below is exact for each actual result. A typed
result satisfies it whenever the receiving name is fresh.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open CollectionLaws (splice)
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (Signature)
open Control (FrameSet packPart)
open Control.OperatorTemplates (term args Frames Slices)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {l k : Syntax.LanguageDef.Source} (signature : Signature l k old new)

def token (old new : GrammarRule) (x : String) := destination old new x 0

def Separates (old new : GrammarRule) (u : Option String) (y : Pattern) :=
  ∀ c, y = .apply c [] → u.map (token old new) = some (token old new c) → u = some c

def Unused (old new : GrammarRule) (l : Syntax.LanguageDef.Source) :=
  ∀ g ∈ l.terms, g.label = new.label → old.label = new.label

def Recognized (l : Syntax.LanguageDef.Source) (y : Pattern) :=
  ∀ c, y = .apply c [] → ∃ g ∈ l.terms, g.label = c ∧ g.params = []

theorem known {Γ F y t} (ok : HasType l F Γ y t) : Recognized l y := by
  rintro c rfl
  cases ok with
  | @constructor _ g _ inside _ h =>
    exact ⟨g,inside,rfl,List.eq_nil_of_length_eq_zero h.length_eq.symm⟩

theorem distinct (free : Unused old new l) {y : Pattern} (ok : Recognized l y) (u : Option String)
    (unit : u = some new.label → old.label = new.label) :
    Separates old new u y := by
  intro c eq same
  obtain ⟨g,member,label,_⟩ := ok c eq
  cases u with
  | none => contradiction
  | some a =>
    have imp : c = new.label → old.label = new.label := fun p => free g member (label.trans p)
    simp only [token,destination,Option.map_some,Option.some.injEq] at same
    have other : a = new.label → old.label = new.label := fun eq => unit (congrArg some eq)
    split_ifs at same <;> simp_all

include named

theorem atomic (c : String) :
    term r.action (.apply c []) = .apply (token old new c) [] := by
  rw [r.acts named,List.length_nil,List.map_nil]
  have perm := reorder.perm (xs := ([] : List Pattern)) (positions named c 0)
  rw [List.Perm.eq_nil perm]
  rfl

theorem part (kind : CollType) (u : Option String) : ∀ xs,
    term r.action (packPart kind u xs) =
      packPart kind (u.map (token old new)) (xs.map (term r.action))
  | [] => by
    cases u with
    | none => rfl
    | some c => exact r.atomic named c
  | [_] => rfl
  | _::_::_ => by simp only [packPart,term,args,List.map_cons]

theorem splice_iff (kind : CollType) (u : Option String) (y : Pattern) :
    (splice ⟨kind,u⟩ y).map (term r.action) =
      splice ⟨kind,u.map (token old new)⟩ (term r.action y) ↔
      Separates old new u y := by
  cases y with
  | apply c xs =>
    cases xs with
    | nil =>
      rw [r.atomic named]
      by_cases was : u = some c
      · simp [splice,was,Separates]
      · by_cases isNow : u.map (token old new) = some (token old new c)
        · simp [splice,was,isNow,Separates]
        · have cleared : Separates old new u (.apply c []) := by
            intro a eq
            cases eq
            exact fun bad => (isNow bad).elim
          simp [cleared,splice,was,isNow,r.atomic named]
    | cons x xs =>
      obtain ⟨op,a,b,present⟩ := Control.OperatorTemplates.nonempty (r.linear_action named) c x xs
      rw [present]
      simp [splice,present,Separates]
  | collection ct xs tail =>
    cases tail <;> by_cases same : ct = kind <;> simp [splice,term,args,same,Separates]
  | _ => simp [splice,term,Separates]

include signature in
/-- Every recognized nullary result is among the exposed constructors. -/
theorem receives {y : Pattern} (ok : Recognized l y) : Recognized k (term r.action y) := by
  intro c eq
  cases y with
  | apply op xs =>
    cases xs with
    | nil =>
      obtain ⟨g,inside,rfl,empty⟩ := ok op rfl
      rw [r.constant named signature inside empty] at eq
      exact ⟨_,headIn signature inside,(label ..).trans (Pattern.apply.inj eq).1,
        nullary named signature inside empty⟩
    | cons x xs =>
      obtain ⟨_,_,_,present⟩ := Control.OperatorTemplates.nonempty (r.linear_action named) op x xs
      rw [present] at eq
      cases eq
  | _ => contradiction

omit named in
def cuts (old new : GrammarRule) (l k : Syntax.LanguageDef.Source) : Bool :=
  [CollType.hashBag,.hashSet,.vec].all fun ct =>
    match (ContextualReduction.compatible l).group () ct [] none with
    | none => true
    | some (u,()) =>
      decide (u = some new.label → old.label = new.label) &&
      decide ((ContextualReduction.compatible k).group () ct [] none =
        some (u.map (token old new),()))

theorem slices {P : Pattern → Pattern → Prop}
    (free : Unused old new l) (good : cuts old new l k) (supports : ∀ x y, P x y → Recognized l y) :
    Slices r.action (ContextualReduction.compatible l) (ContextualReduction.compatible k) P := by
  constructor
  · refine ⟨r.linear_action named,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,?_⟩
    intro _ _ _ _ h
    contradiction
  · intro ct xs tail u frame
    have test := List.all_eq_true.mp good ct (by cases ct <;> simp)
    have read : (ContextualReduction.compatible l).group () ct [] none = some (u,()) := frame
    rw [read] at test
    obtain ⟨unit,group⟩ := Bool.and_eq_true_iff.mp test
    refine ⟨u.map (token old new),of_decide_eq_true group,?_⟩
    intro part y yes
    exact ⟨r.part named ct u part,(r.splice_iff named ct u y).mpr
      (distinct free (supports _ _ yes) u (of_decide_eq_true unit))⟩

#print axioms slices
#print axioms splice_iff
#print axioms receives

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image
