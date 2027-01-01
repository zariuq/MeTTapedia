module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeImages

/-!
# Conservation of the pure step observation

When a proof contains just ordered step premises the new marks are
exactly its original children. In particular transporting the proof
cannot acquire or lose a valid placement through an arbitrary change
of the relation environments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable {s : Frame} {bs t : Bindings} {ps : List Premise} {ws : List Witness}
  {cs : List Call} {L K : LanguageDef.Source} {a : Call} {v : View} {E F : RelationEnv} {f : Image}

mutual
theorem tree_map (plan : Plan) : ∀ w, stepTree (plan.proof w) = stepTree w
  | .rule .. => by simp only [Plan.proof,stepTree,children_map]
  | .premiseStep .. | .base .. | .forAll .. => rfl

theorem children_map (plan : Plan) : ∀ ws, stepChildren (plan.proofs ws) = stepChildren ws
  | [] => rfl
  | .premiseStep .. :: _ => by
    simp only [Plan.proofs,Plan.proof,stepChildren,tree_map,children_map]
  | .rule .. :: _ | .base .. :: _ | .forAll .. :: _ => rfl
end

theorem sequence_steps (v : View) (E : RelationEnv) (L : LanguageDef.Source)
    (h : ordered s bs ps ws = some (cs,t)) :
    sequence v E L s bs ps ws = some (cs.map Mark.step,t) := by
  induction ps generalizing s bs ws cs with
  | nil =>
    cases ws with
    | nil => cases h; rfl
    | cons => cases h
  | cons p ps ih =>
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [ordered,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨first,m⟩,head,⟨rest,z⟩,tail,rfl,rfl⟩ := h
      cases w <;> try contradiction
      simp only [sequence,one,head,Option.map_some,Option.bind_eq_bind,Option.bind_some,ih tail,
        Option.pure_def,List.map_cons,List.singleton_append]

theorem read_steps (v : View) (E : RelationEnv) (h : a.read L = some cs) :
    read v E L a = some (cs.map Mark.step) := by
  obtain ⟨d,x,w,y⟩ := a
  change children L x w y = some cs at h
  cases w <;> try contradiction
  case rule i bs ws =>
    simp only [children,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r,site,_,initial,⟨calls,final⟩,seen,_,out,rfl⟩ := h
    simp [read,site,passed initial,passed out,guard,sequence_steps v E L seen]

theorem calls_steps (xs : List Call) : calls (xs.map Mark.step) = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    unfold calls at *
    simp [Mark.step?,ih]

theorem promote (h : Ordered.Linked f.plan L K a) : Linked v f E L F K a := by
  induction h with
  | rule seen moved _ ih =>
    refine .rule (read_steps v E seen) ?_ ?_
    · rw [read_steps v F moved,List.map_map,List.map_map]
      rfl
    · rw [calls_steps]
      exact ih

theorem restrict (h : Linked v f E L F K a) (shape : stepTree a.proof) :
    Ordered.Linked f.plan L K a := by
  induction h with
  | @rule a ms seen moved recurs ih =>
    have h := Linked.rule seen moved recurs
    have target : stepTree (f.plan.send a).proof := by
      change stepTree (f.plan.proof a.proof)
      rw [tree_map]
      exact shape
    obtain ⟨cs,left,_⟩ := children_iff.mpr ⟨stepTree.conditional shape,h.sound.1⟩
    obtain ⟨ds,right,_⟩ := children_iff.mpr ⟨stepTree.conditional target,h.sound.2⟩
    obtain rfl := Option.some.inj (seen.symm.trans (read_steps v E left))
    have same := congrArg calls (Option.some.inj ((read_steps v F right).symm.trans moved))
    rw [calls_steps,Image.call_map,calls_steps] at same
    rw [calls_steps] at ih
    exact .rule left (same ▸ right) (fun c m => ih c m ((children_shape left).mp shape c m))

theorem conservative (v : View) (E F : RelationEnv) (f : Image)
    (L K : LanguageDef.Source) (a : Call) (shape : stepTree a.proof) :
    accepts v f E L F K a = Ordered.accepts f.plan L K a := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff,Ordered.accepts_iff]
  exact ⟨fun h => restrict h shape,promote⟩

#print axioms conservative

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
