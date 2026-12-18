module

public import Mettapedia.GSLT.Compilation.Correctness.MatchingNames

/-!
# Name transport in a premise frame

Applications in a request or result may read earlier answers. An
actual argument therefore travels with the assignment. The binding
site stays the one declared by the rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Substitution (freeVars)
open DeclaredInstantiation (bindingArguments?)

variable (σ : Equiv.Perm String)

theorem call (f : Frame) (bs : Bindings) (d : Nat) (x : String) (args : List Pattern) :
    f.call (values σ bs) d x (args.map (renameFVars σ)) =
      (f.call bs d x args).map (renameFVars σ) := by
  simp only [Frame.call,lookup,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
    Function.comp_def,supply]

theorem splice (f : Frame) (bs : Bindings) (d : Nat) (k : CollType) (tail : Option String) :
    f.splice (values σ bs) d k tail = (f.splice bs d k tail).map (List.map (renameFVars σ)) := by
  cases tail with
  | none => rfl
  | some x =>
    have h := call σ f bs d x []
    rw [List.map_nil] at h
    simp only [Frame.splice,h]
    cases f.call bs d x [] with
    | none => rfl
    | some t =>
      cases t <;> simp only [Option.bind_eq_bind,Option.map_some,Option.bind_some,renameFVars] <;> try rfl
      rename_i rest
      cases rest <;> try rfl
      dsimp only
      split <;> rfl

mutual
theorem argument (f : Frame) (bs : Bindings) (d : Nat) : ∀ t,
    f.expression (values σ bs) d t = (f.expression bs d t).map (renameFVars σ)
  | .fvar x => by
    simpa only [Frame.expression,List.map_nil] using call σ f bs d x []
  | .bvar i => by simp [Frame.expression,renameFVars]
  | .apply op args => by
    have usual := argumentList f bs d args
    cases args with
    | nil => simp [Frame.expression,Frame.expressions,renameFVars]
    | cons t ts =>
      have tail := argumentList f bs d ts
      cases t <;> simp only [Frame.expression,usual,Option.map_map,Function.comp_def,renameFVars]
      split
      · simp only [tail,Option.bind_eq_bind,Option.map_bind,Option.bind_map,Function.comp_def,call]
      · simp only [Option.map_map,Function.comp_def,renameFVars]
  | .lambda _ t | .multiLambda _ _ t => by
    simp only [Frame.expression,argument _ _ _ t,Option.map_map,Function.comp_def,renameFVars]
  | .subst b v => by
    simp only [Frame.expression,argument _ _ _ b,argument _ _ _ v,Option.bind_eq_bind,
      Option.bind_map,Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,openAt]
  | .collection k xs rest => by
    simp only [Frame.expression,argumentList f bs d xs,splice,Option.bind_eq_bind,Option.bind_map,
      Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,renameFVars,List.map_append]
termination_by structural t => t

theorem argumentList (f : Frame) (bs : Bindings) (d : Nat) : ∀ ts,
    f.expressions (values σ bs) d ts = (f.expressions bs d ts).map (List.map (renameFVars σ))
  | [] => rfl
  | t :: ts => by
    simp only [Frame.expressions,argument _ _ _ t,argumentList _ _ _ ts,Option.bind_eq_bind,
      Option.bind_map,Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,List.map_cons]
termination_by structural ts => ts
end

theorem use (f : Frame) (bs : Bindings) (op : Passage) (t : Pattern) :
    (f.resolveUse (values σ bs) op).act (renameFVars σ t) =
      ((f.resolveUse bs op).act t).map (renameFVars σ) := by
  cases op with
  | move => exact move ..
  | apply ds d xs e ys k =>
    rw [Frame.resolveUse,Frame.resolveUse,argumentList]
    cases f.expressions bs e ys with
    | none => rfl
    | some args =>
      simp only [Option.map_some,extra]
      exact apply_at ..
  | _ => rfl

theorem sent (f : Frame) (bs : Bindings) (i : Nat) : Reads σ (fun x p d => (f.sending bs i x p d).act)
    (fun x p d => (f.sending (values σ bs) i x p d).act) :=
  fun _ _ _ _ => use ..

def AtFrame (σ : Equiv.Perm String) (f : Frame) : Prop :=
  ∀ a, f.address = some a → Fixes σ (spelling a.spec)

variable {σ} {f : Frame}

theorem Fixes.start {r : RewriteRule} (ok : Fixes σ (specNames r)) : AtFrame σ (Inputs.schematic.start r) := by
  intro a hit
  simp only [Inputs.start,Address.start] at hit
  cases h : r.bindings with
  | none => simp [h] at hit
  | some b =>
    simp only [h] at hit
    split_ifs at hit
    cases hit
    simpa [specNames,h] using ok

theorem AtFrame.next (ok : AtFrame σ f) : AtFrame σ (Inputs.schematic.next f) := by
  intro a m
  obtain ⟨b,seen,rfl⟩ := Option.map_eq_some_iff.mp m
  exact ok b seen

theorem AtFrame.member (ok : AtFrame σ f) (xs x : String) (p : Premise) :
    AtFrame σ (Inputs.schematic.localSites f xs x p) := by
  intro a m
  obtain ⟨b,seen,rfl⟩ := Option.map_eq_some_iff.mp m
  exact ok b seen

theorem AtFrame.back (ok : AtFrame σ f) (port : Nat) :
    Reads σ (fun x path d => (f.backward port x path d).act)
      (fun x path d => (f.backward port x path d).act) := by
  intro x path d v
  unfold Frame.backward atUse
  dsimp only
  cases a : f.address with
  | none => exact move ..
  | some site =>
    dsimp only
    split
    · exact move ..
    · split
      · rename_i ds origin params args bound _
        have fixed : params.map (renameFVars σ) = params := by
          unfold Address.binding? at bound
          obtain ⟨_,_,end_⟩ := Option.bind_eq_some_iff.mp bound
          split at end_
          · obtain ⟨_,read,same⟩ := Option.bind_eq_some_iff.mp end_
            cases same
            exact (ok site a).binding read
          · cases end_
            exact spine_names ..
        simp only [ite_true]
        have law := apply_at σ ds d args origin params 0 v
        rw [fixed] at law
        exact law
      · rfl

theorem AtFrame.compare (ok : AtFrame σ f) (bs : Bindings) (port : Nat) :
    Reads σ (f.compareAt bs port) (f.compareAt (values σ bs) port) := by
  intro x p d v
  simp only [Frame.compareAt,lookup]
  cases bs.lookup x with
  | none => exact ok.back port x p d v
  | some val =>
    simp only [Option.map_some,sent σ f bs port x p d val,Option.bind_eq_bind,Option.map_bind,
      Option.bind_map,Function.comp_def,agrees]
    congr 1
    funext u
    split <;> rfl

#print axioms AtFrame.compare

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
