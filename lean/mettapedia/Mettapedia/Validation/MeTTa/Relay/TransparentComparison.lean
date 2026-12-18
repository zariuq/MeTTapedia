module

public import Mettapedia.Languages.MeTTa.Relay.ExpansionCost
public import Mettapedia.Validation.MeTTa.Relay.SignatureFormation

/-!
# Checked evaluation of transparent definitions

The sender chooses a declaration prefix and a list of subsequent
bindings. The receiver checks both, retaining the prefix as an
interface. Only transparent bodies in the list can be unfolded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.TransparentComparison

open Mettapedia.Languages.MeTTa.Relay.SignatureFormation
open Mettapedia.Languages.MeTTa.Relay.TransparentComparison
open Mettapedia.Validation.MeTTa.Relay.SignatureFormation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open NumbersWithIdentity

variable (config : ReviewOptions)

local notation "R" => NumbersWithIdentity.rules config.levels
local notation "S₀" => NumbersWithIdentity.setting config.levels

structure Result (s : Frame) (r : Reading s) (bs : List Binding) where
  context : Frame
  reading : Reading context
  derived : Expand R s r bs context reading

def expand :
    (s : Frame) → CtxFormed R s.context → (r : Reading s) → (bs : List Binding) →
    Except Stop (Result config s r bs)
  | s,_,r,[] => .ok ⟨s,r,.nil⟩
  | s,h,r,b::bs =>
    if fresh : resolve s.names b.name = none then
      match judge config s h ⟨b.type,b.value⟩, got : readSource s b.value with
      | some ok, some z => do
        have typed : ∃ u, readSource s b.type = some ok.val ∧
            ATyped R s.context ok.val (.head u) ∧ (R).isUniverse u ∧
            ATyped R s.context z ok.val.erase := by
          obtain ⟨w,u,B,t,form,hu,body⟩ := ok.property
          have eq := Option.some.inj (t.symm.trans got)
          subst w
          exact ⟨u,B,form,hu,body⟩
        have form : IsType R s.context ok.val.erase := by
          obtain ⟨u,_,a,v,_⟩ := typed
          exact ⟨_,v,a.erase⟩
        let more ← expand (s.add b.name ok.val.erase) (.snoc h form)
          (r.add b ok.val.erase z.erase) bs
        return ⟨more.context,more.reading,by
          obtain ⟨_,tx,formed,hu,body⟩ := typed
          exact .cons fresh tx got formed hu body more.derived⟩
      | _,_ => .error (.body b.name)
    else .error (.clash b.name)

def compare (s : Frame) (valid : CtxFormed R s.context) (r : Reading s)
    (mode : r.Valid R) (c : Comparison) : Option (PLift (Agrees R s r c)) :=
  match judge config s valid ⟨c.type,c.left⟩, judge config s valid ⟨c.type,c.right⟩ with
  | some a, some b =>
    match l : read s.names c.left.erase, k : read s.names c.right.erase,
        u : read s.names c.type.erase with
    | some x, some y, some A =>
      if yes : ExecutableConversion.accepts R (ExecutableNumbersWithIdentity.reducer config.levels)
          config.fuel r.target (subst r.assign x) (subst r.assign y) (subst r.assign A) then
        some ⟨⟨⟨a.val,a.property⟩,⟨b.val,b.property⟩,x,y,A,l,k,u,by
          have typed {value : ATm Nat 0} (proof : Supported R s ⟨c.type,value⟩)
              {z : Tm Tower.Head s.size} (found : read s.names value.erase = some z) :
              Typed R r.target (subst r.assign z) (subst r.assign A) := by
            obtain ⟨B,t,hB,ht,_,val⟩ := proof.realize mode.2
            rw [found,Option.some.injEq] at ht
            rw [u,Option.some.injEq] at hB
            subst B t
            exact val
          have checked := ExecutableConversion.accepts_derivation _ _ yes
          exact Algorithm.sound (S := S₀) (facts _) (roots _) (heads _) (algebra _)
            checked mode.1 (typed ⟨a.val,a.property⟩ l) (typed ⟨b.val,b.property⟩ k)⟩⟩
      else none
    | _,_,_ => none
  | _,_ => none

def Certified (ds : List Item) (bs : List Binding) (c : Comparison) : Prop :=
  ∃ (s v : Frame) (r : Reading v),
    Library R Frame.empty ds s ∧ Expand R s (.initial s) bs v r ∧
    r.Valid R ∧ Agrees R v r c

def replay (ds : List Item) (bs : List Binding) (c : Comparison) :
    Except Stop (PLift (Certified config ds bs c)) := do
  let base ← library config Frame.empty .nil ds
  have good := base.property.formed (S₀).levels .nil
  let applied ← expand config base.val good (.initial base.val) bs
  have final := applied.derived.library.formed (S₀).levels good
  have env := applied.derived.valid (Reading.initial_valid good)
  let some proof := compare config applied.context final applied.reading env c | throw .query
  return ⟨_,_,_,base.property,applied.derived,env,proof.down⟩

theorem certified {ds : List Item} {bs : List Binding} {c : Comparison}
    (pass : (replay config ds bs c).toOption.isSome = true) :
    ∃ (v : Frame) (r : Reading v),
      Library R Frame.empty (ds ++ bs.map Item.definition) v ∧
      CtxFormed R v.context ∧ r.Valid R ∧ Agrees R v r c := by
  cases h : replay config ds bs c with
  | error why => simp [h,Except.toOption] at pass
  | ok checked =>
    obtain ⟨s,v,r,h₁,h₂,form,eq⟩ := checked.down
    have lib := h₁.append h₂.library
    exact ⟨v,r,lib,lib.formed (S₀).levels .nil,form,eq⟩

end Mettapedia.Validation.MeTTa.Relay.TransparentComparison
