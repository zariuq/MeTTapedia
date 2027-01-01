module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeEmbedding

/-!
# Provider growth and the observation of a query

An enlarged provider may offer additional explanations of one answer.
The list of compatible explanations need not be stable. Its projection
to the issued request and the actual resulting bindings is stable, even
inside nested quantified conditions. The statement applies to both
ends of an interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

def erase : Mark → Mark
  | .query d r args z _ => .query d r args z []
  | m => m

theorem calls_erase (ms : List Mark) : calls (ms.map erase) = calls ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold calls at *
    cases m <;> simp [Mark.step?,List.filterMap_cons,erase,ih]

theorem erase_map (f : Image) (ms : List Mark) :
    (ms.map f.mark).map erase = (ms.map erase).map f.mark := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro m _
  cases m <;> rfl

variable {E F E' F' : RelationEnv} {L K : LanguageDef.Source} {v : View} {a : Call}
    {s : Frame} {bs z : Bindings} {p : Premise} {m : Mark} {ms : List Mark}
    {ps : List Premise} {ws : List Witness} {f : Image}

def Extends (E F : RelationEnv) := ∀ rel input, E.tuples rel input ⊆ F.tuples rel input

theorem Extends.refl (E : RelationEnv) : Extends E E := fun _ _ => List.Subset.refl _

variable (growth : Extends E E')

include growth

theorem base_more (h : base v E L s bs z p = some m) :
    base .native E' L s bs z p = some (erase m) := by
  cases p <;> try contradiction
  case freshness =>
    simp only [base,freshness,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t,read,x,found,u,yes,rfl⟩ := h
    exact Option.bind_eq_some_iff.mpr ⟨_,read,Option.bind_eq_some_iff.mpr
      ⟨_,found,Option.bind_eq_some_iff.mpr ⟨_,yes,rfl⟩⟩⟩
  case relationQuery r args =>
    simp only [base,query,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t,read,u,yes,rfl⟩ := h
    have nonempty : replies E' L s bs r args z ≠ [] := by
      obtain ⟨row,present⟩ := List.exists_mem_of_ne_nil _ (passed yes)
      exact List.ne_nil_of_mem (replies_mono growth present)
    simp [base,query,read,nonempty,erase,View.keep,guard]

omit growth

mutual
theorem one_more (extension : Extends E E') : ∀ (w : Witness) {s : Frame} {bs z : Bindings} {p : Premise} {ms : List Mark},
    one v E L s bs p w = some (ms,z) → one .native E' L s bs p w = some (ms.map erase,z)
  | .base result,_,_,_,_,_,h => by
    rw [one] at h
    obtain ⟨m,hit,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    simp [one,base_more extension hit]
  | .premiseStep d y ms result,_,_,_,_,_,h => by
    rw [one] at h
    obtain ⟨⟨c,r⟩,hit,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    simp [one,hit,erase]
  | .rule ..,_,_,_,_,_,h => by cases h
  | .forAll ws,_,_,_,p,_,h => by
    cases p <;> try cases h
    obtain ⟨k,ts,ns,lookup,read,rfl,rfl⟩ := (group_iff v E L).mp h
    exact (group_iff .native E' L).mpr ⟨k,ts,_,lookup,members_more extension ws 0 read,rfl,rfl⟩

theorem members_more (extension : Extends E E') : ∀ (ws : List Witness) (i : Nat) {s : Frame} {bs : Bindings}
    {x : String} {p : Premise} {ts : List Pattern} {ms : List Mark},
    members v E L s bs x p i ts ws = some ms →
      members .native E' L s bs x p i ts ws = some (ms.map erase)
  | [],_,_,_,_,_,ts,_,h => by cases ts <;> cases h; rfl
  | w :: ws,i,_,_,_,_,ts,_,h => by
    cases ts with
    | nil => cases h
    | cons t ts =>
      simp only [members,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨⟨here,z⟩,hit,rest,found,rfl⟩ := h
      simp only [members,one_more extension w hit,members_more extension ws (i+1) found,List.map_append,
        Option.bind_eq_bind,Option.bind_some,List.map_cons,erase,Option.pure_def]
end

include growth

theorem sequence_more (h : sequence v E L s bs ps ws = some (ms,z)) :
    sequence .native E' L s bs ps ws = some (ms.map erase,z) := by
  induction ps generalizing s bs ws ms with
  | nil =>
    cases ws with
    | nil => cases h; rfl
    | cons => cases h
  | cons p ps ih =>
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨here,m⟩,head,⟨rest,t⟩,tail,rfl,rfl⟩ := h
      simp [sequence,one_more growth w head,ih tail]

theorem read_more (h : read v E L a = some ms) :
    read .native E' L a = some (ms.map erase) := by
  obtain ⟨d,x,w,y⟩ := a
  cases w <;> try contradiction
  case rule i bs ws =>
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r,site,_,initial,⟨calls,final⟩,seen,_,out,rfl⟩ := h
    simp [read,site,passed initial,passed out,guard,sequence_more growth seen]

theorem Linked.more (other : Extends F F') (h : Linked v f E L F K a) :
    Linked .native f E' L F' K a := by
  induction h with
  | rule source target _ ih =>
    refine .rule (read_more growth source) ?_ ?_
    · rw [read_more other target,erase_map]
    · rw [calls_erase]
      exact ih

omit growth in
theorem Linked.forget (h : Linked .rows f E L F K a) :
    Linked .native f E L F K a :=
  h.more (.refl _) (.refl _)

theorem growing_iff (L : LanguageDef.Source) (a : Call) :
    accepts .native .identity E L E' L a ↔ checkStep E L a.start a.proof = some a.finish := by
  rw [accepts_iff,checkStep_eq_some_iff]
  exact ⟨fun h => h.sound.1,fun valid =>
    (Linked.identity (v := .native) valid).more (.refl _) growth⟩

#print axioms Linked.more
#print axioms growing_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
