module

public import Mettapedia.OSLF.Framework.QuotientEndpointWords

/-!
# Endpoint reachability and termination on finite words

Iteration preserves the exact number of primitive reductions. At zero steps
the initial class can have many presentations, but the path starts at the
chosen source term. Terminal observations, nontermination, and reachability
at every finite depth transfer in both directions. The Boolean test for an
exhausted region justifies unbounded negative reachability answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.QuotientEndpointWords

open Mettapedia.GSLT Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Binding.WireCodec
open LanguageIndexedModalFunctor.EffectiveStructure

variable {T : GSLT.{0}} (R : QuotientEndpointRuntime T) (C : Codec (SemanticTerm T))

def next (w : Word) : List Word := (run R C w).getD []

theorem next_iff (x : T.Term) (w : Word) :
    w ∈ next R C (put C x) ↔ ∃ y, T.Step x y ∧ put C y = w := by
  have one : w ∈ next R C (put C x) ↔ Fires R C (put C x) w := by
    unfold next Fires put
    rw [run_code]
    simp
  rw [one, put, fires_code]
  constructor
  · rintro ⟨q,h,e⟩
    induction q using Quotient.inductionOn with
    | _ y => exact ⟨y,(semanticStep_mk_iff_step T x y).mp h,e⟩
  · rintro ⟨y,h,e⟩
    exact ⟨_,semanticStep_mk h,e⟩

theorem terminal_iff (x : T.Term) :
    next R C (put C x) = [] ↔ T.IsNormalForm x := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨y, step⟩
    exact h _ ((next_iff _ _ _ _).mpr ⟨y,step,rfl⟩)
  · intro h w mem
    obtain ⟨y, step, _⟩ := (next_iff _ _ _ _).mp mem
    exact h ⟨y,step⟩

def walk : ℕ → Word → List Word
  | 0, w => [w]
  | n+1, w => ((next R C w).flatMap (walk n)).dedup

theorem walk_iff (n : ℕ) (x : T.Term) (w : Word) :
    w ∈ walk R C n (put C x) ↔
      ∃ (y : T.Term) (p : T.RewritePath x y), GSLT.RewritePath.length T p = n ∧ put C y = w := by
  induction n generalizing x with
  | zero =>
    rw [walk, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨x,.nil x,rfl,rfl⟩
    · rintro ⟨y,p,h,e⟩
      cases p with
      | nil => exact e.symm
      | cons => rw [GSLT.RewritePath.length] at h; omega
  | succ n ih =>
    rw [walk, List.mem_dedup, List.mem_flatMap]
    constructor
    · rintro ⟨v,hv,hw⟩
      obtain ⟨y,s,rfl⟩ := (next_iff _ _ _ _).mp hv
      obtain ⟨z,p,h,e⟩ := (ih y).mp hw
      exact ⟨z,.cons s p,by rw [GSLT.RewritePath.length, h, Nat.add_comm],e⟩
    · rintro ⟨z,p,h,e⟩
      cases p with
      | nil => cases h
      | @cons _ y _ s p =>
        rw [GSLT.RewritePath.length] at h
        exact ⟨_,(next_iff _ _ _ _).mpr ⟨y,s,rfl⟩,(ih y).mpr ⟨_,p,by omega,e⟩⟩

def covered (start : Word) (xs : List Word) : Bool :=
  xs.contains start && xs.all fun w => (next R C w).all xs.contains

theorem stays {x : T.Term} {xs : List Word} (h : covered R C (put C x) xs = true)
    {y : T.Term} (p : T.MultiStep x y) : put C y ∈ xs := by
  rw [covered, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨start, stable⟩ := h
  induction p with
  | refl => exact start
  | step step _ ih =>
    exact ih (List.contains_iff_mem.mp (List.all_eq_true.mp (stable _ start) _
      ((next_iff _ _ _ _).mpr ⟨_,step,rfl⟩)))

def through (n : ℕ) (w : Word) : List Word :=
  ((List.range (n+1)).flatMap fun k => walk R C k w).dedup

theorem through_iff (n : ℕ) (x : T.Term) (w : Word) :
    w ∈ through R C n (put C x) ↔
      ∃ (y : T.Term) (p : T.RewritePath x y), GSLT.RewritePath.length T p ≤ n ∧ put C y = w := by
  rw [through,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨y,p,rfl,output⟩ := (walk_iff _ _ _ _ _).mp h
    exact ⟨y,p,Nat.lt_succ_iff.mp (List.mem_range.mp hk),output⟩
  · rintro ⟨y,p,h,output⟩
    exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h),(walk_iff _ _ _ _ _).mpr ⟨_,p,rfl,output⟩⟩

theorem path_reaches {x y : T.Term} (p : T.RewritePath x y) : T.MultiStep x y := by
  induction p with
  | nil => exact .refl _
  | cons step _ ih => exact .step step ih

theorem reach_iff (x : T.Term) (n : ℕ)
    (closed : covered R C (put C x) (through R C n (put C x)) = true) (w : Word) :
    w ∈ through R C n (put C x) ↔ ∃ y, T.MultiStep x y ∧ put C y = w := by
  constructor
  · intro h
    obtain ⟨y,p,_,e⟩ := (through_iff _ _ _ _ _).mp h
    exact ⟨y,path_reaches p,e⟩
  · rintro ⟨y,p,rfl⟩
    exact stays R C closed p

theorem infinite_iff (x : T.Term) :
    (∃ f : ℕ → Word, f 0 = put C x ∧ ∀ n, f (n+1) ∈ next R C (f n)) ↔
      ∃ g : ℕ → T.Term, g 0 = x ∧ ∀ n, T.Step (g n) (g (n+1)) := by
  constructor
  · rintro ⟨f,start,path⟩
    have lifted (n : ℕ) (y : {y : T.Term // put C y = f n}) :
        ∃ z : {z : T.Term // put C z = f (n+1)}, T.Step y.val z.val := by
      have h := path n
      rw [← y.property] at h
      obtain ⟨z,step,e⟩ := (next_iff _ _ _ _).mp h
      exact ⟨⟨z,e⟩,step⟩
    let g : (n : ℕ) → {y : T.Term // put C y = f n} :=
      Nat.rec ⟨x,start.symm⟩ (fun n y => (lifted n y).choose)
    exact ⟨fun n => (g n).val,rfl,fun n => (lifted n (g n)).choose_spec⟩
  · rintro ⟨g,start,path⟩
    exact ⟨fun n => put C (g n),congrArg (put C) start,
      fun n => (next_iff _ _ _ _).mpr ⟨_,path n,rfl⟩⟩

end Mettapedia.OSLF.Framework.QuotientEndpointWords

