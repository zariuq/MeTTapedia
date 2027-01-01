module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns
public import Mettapedia.GSLT.LanguageDef.TypedSlotCoverage
public import Mettapedia.GSLT.LanguageDef.CollectionRun
import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

/-!
# A sorted interpretation of compiled templates

Only the reads depend on the assignment. A term slot supplies an object
in its local context. A remainder supplies any finite run of objects
at the element type in that same context. The template supplies the
constructors, ordered binders and explicit substitutions. Different
interpreters can have different instructions. Agreement on sorted reads
gives one object simultaneously for the whole family.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedTemplate

open Mettapedia.OSLF.MeTTaIL Syntax
open GeneralPremise (instantiateBVarAt_canonical instantiateBVarAt_objects)
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open CollectionRun (Run raw pack)
open ScopedPatterns

variable {α : Type} {l : LanguageDef.Source} {f δ : FreeTypeContext} {A Γ : List TypeExpr}
    {path : List ℕ} {s t : TypeExpr} {p q : Pattern} {i : ℕ} {xs : List Pattern}
    {k : CollType} {tail : Option String} {ps : List TermParam}
    {write : Writer α} {mark : Annotate α}

structure Reader where
  Slot : Type
  write : Writer Slot
  mark : Annotate Slot

variable {ι : Type} {family : ι → Reader}

/-- Reading a slot in the template. The ambient variables are outside
the binders at the occurrence. -/
def Supplies (l : LanguageDef.Source) (f : FreeTypeContext) (A : List TypeExpr)
    (family : ι → Reader) : Test :=
  fun name pos locals sort kind =>
    match kind with
    | none => ∃ v : OpenPattern l f (locals ++ A) sort, ∀ j,
        (family j).write.value ((family j).mark name pos locals.length) = some v.val
    | some c => ∃ e, sort = .collection c e ∧
        ∃ vs : Run l f (locals ++ A) e, ∀ j,
          (family j).write.rest c ((family j).mark name pos locals.length) = some (raw vs, none)

theorem suffix (h : Covers l δ (Supplies l f A family) path Γ (.collection k xs tail) s)
    (whole : HasType l δ Γ (.collection k xs tail) s) (last : RestAwareTyping.RestHasType δ k t tail) :
    ∃ vs : Run l f (Γ ++ A) t, ∀ j, (family j).write.suffix k
        (tail.map fun x => (family j).mark x (path ++ [xs.length]) Γ.length) = some (raw vs, none) := by
  cases tail with
  | none => exact ⟨[],fun _ => rfl⟩
  | some x =>
    obtain ⟨u, eq, run⟩ := h.tail whole (t := t) last
    cases eq
    exact run

theorem form {a : TermParam} {d : ℕ} (rep : MatchesParameterRepresentation a p)
    (done : build write (lowerAt mark path d p) = some q) : MatchesParameterRepresentation a q := by
  apply DeclaredSchemaTyping.representation_of_instantiate rep
  · rintro binder body rfl
    simp only [lowerAt, build, Option.map_eq_some_iff] at done
    obtain ⟨b,_,rfl⟩ := done
    exact ⟨b,rfl⟩
  · rintro arity binders body rfl
    simp only [lowerAt, build, Option.map_eq_some_iff] at done
    obtain ⟨b,_,rfl⟩ := done
    exact ⟨b,rfl⟩

def object (ht : HasType l f Γ p s) (hc : p.hasCanonicalBinderMetadata)
    (ho : isObjectPattern p) : OpenPattern l f Γ s :=
  ⟨p, ht, hc, ho, ht.isWellScopedAt⟩

def named {r : GrammarRule} {name : String} (rule : r ∈ l.terms)
    (carrier : r.bareParams = [.simple name (.collection k t)])
    (vs : Run l f Γ t) : OpenPattern l f Γ (.base r.category) :=
  let v := pack k vs
  let ht : HasType l f Γ v.val (.base r.category) := .collectionConstructor rule carrier
    (BagNormalForm.elementsHaveType_iff.mpr (fun x hx => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact a.property.1))
  object ht v.property.2.1 v.property.2.2.1

mutual
theorem realize [Nonempty ι] {Γ path p s} (typed : RestAwareTyping.HasType l δ Γ p s)
    (canon : p.hasCanonicalBinderMetadata)
    (h : Covers l δ (Supplies l f A family) path Γ p s) :
    ∃ v : OpenPattern l f (Γ ++ A) s,
      ∀ j, build (family j).write (lowerAt (family j).mark path Γ.length p) = some v.val := by
  cases typed with
  | bvar lookup =>
    have present := (List.getElem?_eq_some_iff.mp lookup).1
    refine ⟨object (.bvar ?_) rfl rfl,fun _ => rfl⟩
    rw [List.getElem?_append_left present]
    exact lookup
  | fvar lookup => exact h.term lookup
  | constructor rule usual args =>
    obtain ⟨vs,ready,typed,canonical,objects⟩ := arguments args canon (h.fields rule usual args.forget)
    refine ⟨object (.constructor rule usual typed) canonical objects, ?_⟩
    intro j
    rw [lowerAt, build, ready, Option.map_some]
    rfl
  | lambda inner =>
    simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canon
    obtain ⟨v,ready⟩ := realize inner canon.2 h.binder
    rw [List.length_cons] at ready
    refine ⟨object (.lambda v.property.1) (Bool.and_eq_true_iff.mpr ⟨canon.1,v.property.2.1⟩)
       v.property.2.2.1, ?_⟩
    intro j
    rw [lowerAt, build, ready, Option.map_some]
    rfl
  | @multiLambda Γ n ns b a u inner =>
    simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canon
    obtain ⟨v,ready⟩ := realize inner canon.2 h.binders
    simp only [List.length_append, List.length_replicate, Nat.add_comm n] at ready
    have body : HasType l f (List.replicate n a ++ (Γ ++ A)) v.val u := by
      rw [← List.append_assoc]
      exact v.property.1
    refine ⟨object (.multiLambda body) (Bool.and_eq_true_iff.mpr ⟨canon.1,v.property.2.1⟩)
      v.property.2.2.1, ?_⟩
    intro j
    rw [lowerAt, build, ready, Option.map_some]
    rfl
  | subst b arg =>
    simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canon
    obtain ⟨v,body⟩ := realize b canon.1 (h.body arg.forget)
    obtain ⟨w,value⟩ := realize arg canon.2 (h.replacement b.forget)
    rw [List.length_cons] at body
    refine ⟨object (HasType.instantiateBVar v.property.1 w.property.1)
      (instantiateBVarAt_canonical 0 v.property.2.1 w.property.2.1)
      (instantiateBVarAt_objects 0 v.property.2.2.1 w.property.2.2.1), ?_⟩
    intro j
    rw [lowerAt, build, value, body]
    rfl
  | @collection Γ k xs tail t entries rest =>
    obtain ⟨vs,front⟩ := elements entries canon (h.members entries.forget)
    obtain ⟨ws,back⟩ := suffix h (.collection entries.forget) rest
    refine ⟨pack k (vs ++ ws), ?_⟩
    intro j
    simp only [lowerAt, build, front, back, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      pack, CollectionRun.raw_append]
  | collectionConstructor rule carrier entries rest =>
    obtain ⟨vs,front⟩ := elements entries canon (h.named rule carrier entries.forget)
    obtain ⟨ws,back⟩ := suffix h (.collectionConstructor rule carrier entries.forget) rest
    refine ⟨named rule carrier (vs ++ ws), ?_⟩
    intro j
    simp only [lowerAt, build, front, back, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      named, object, pack, CollectionRun.raw_append]
termination_by sizeOf p

theorem arguments [Nonempty ι] {Γ path i xs ps} (typed : RestAwareTyping.ArgumentsHaveTypes l δ Γ xs ps)
    (canon : Pattern.hasCanonicalBinderMetadataList xs)
    (h : Fields l δ (Supplies l f A family) path Γ i xs ps) :
    ∃ vs, (∀ j, buildList (family j).write (lowerList (family j).mark path Γ.length i xs) = some vs) ∧
      ArgumentsHaveTypes l f (Γ ++ A) vs ps ∧ Pattern.hasCanonicalBinderMetadataList vs ∧
        isObjectPatternList vs := by
  cases typed with
  | nil => exact ⟨[],fun _ => rfl,.nil,rfl,rfl⟩
  | cons rep ty first rest =>
    simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canon
    obtain ⟨v,got⟩ := realize first canon.1 (h.head ty)
    obtain ⟨vs,tail,all,hc,ho⟩ := arguments rest canon.2 h.tail
    obtain ⟨index⟩ := ‹Nonempty ι›
    refine ⟨v.val :: vs,?_,.cons (form rep (got index)) ty v.property.1 all,
      Bool.and_eq_true_iff.mpr ⟨v.property.2.1,hc⟩,Bool.and_eq_true_iff.mpr ⟨v.property.2.2.1,ho⟩⟩
    intro j
    rw [lowerList, buildList, got, tail]
    rfl
termination_by sizeOf xs

theorem elements [Nonempty ι] {Γ path i xs s} (typed : RestAwareTyping.ElementsHaveType l δ Γ xs s)
    (canon : Pattern.hasCanonicalBinderMetadataList xs)
    (h : Members l δ (Supplies l f A family) path Γ i xs s) :
    ∃ vs : Run l f (Γ ++ A) s, ∀ j,
      buildList (family j).write (lowerList (family j).mark path Γ.length i xs) = some (raw vs) := by
  cases typed with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons first rest =>
    simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canon
    obtain ⟨v,got⟩ := realize first canon.1 h.head
    obtain ⟨vs,tail⟩ := elements rest canon.2 h.tail
    refine ⟨v :: vs,?_⟩
    intro j
    rw [lowerList, buildList, got, tail]
    rfl
termination_by sizeOf xs
end

end Mettapedia.GSLT.Compilation.Correctness.TypedTemplate
