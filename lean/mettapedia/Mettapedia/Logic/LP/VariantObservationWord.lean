module

public import Mettapedia.Logic.LP.IncrementalVariantMatching

/-! # A single renaming of a word of labelled observations
Labels are literal; only the indicated term fields vary by namespace.
A word denotes the reported prefix, not completion of the search. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Logic.LP.VariantObservationWord
open Mettapedia.Util.IncrementalNameAlignment
open IncrementalVariantMatching
variable {σ : LPSignature} [DecidableEq σ.vars] [Hashable σ.vars]
  [DecidableEq σ.functionSymbols] [DecidableEq σ.constants] {Label : Type} [DecidableEq Label]

structure Item (σ : LPSignature) (Label : Type) where
  label : Label
  fields : Fields σ

def Related (p : Equiv.Perm σ.vars) (a b : Item σ Label) :=
  a.label = b.label ∧ act p a.fields = b.fields

def step (h : Table σ.vars) (a b : Item σ Label) :=
  if a.label = b.label then check h a.fields b.fields else none

def scan (h : Table σ.vars) : List (Item σ Label) → List (Item σ Label) → Option (Table σ.vars)
  | [],[] => some h
  | a::xs,b::ys => (step h a b).bind (fun h' => scan h' xs ys)
  | _,_ => none

theorem history {h h' : Table σ.vars} {prior : Links σ.vars} (cert : Represents h prior)
    (xs ys : List (Item σ Label)) (yes : scan h xs ys = some h') :
    ∃ delta, Represents h' (delta ++ prior) ∧ ∀ p : Equiv.Perm σ.vars,
      Obeys p delta ↔ List.Forall₂ (Related p) xs ys := by
  induction xs generalizing h prior ys with
  | nil =>
    cases ys <;> cases yes
    exact ⟨[],cert,by simp [Obeys]⟩
  | cons a xs ih =>
    cases ys with
    | nil => cases yes
    | cons b ys =>
      by_cases label : a.label = b.label
      · cases got : check h a.fields b.fields with
        | none => simp [scan,step,label,got] at yes
        | some next =>
          obtain ⟨r,new_,one⟩ := extended cert got
          obtain ⟨t,finish,more⟩ := ih new_ ys (by simpa [scan,step,label,got] using yes)
          refine ⟨t++r,by simpa [List.append_assoc] using finish,fun p => ?_⟩
          rw [obey_append,more,one,List.forall₂_cons]
          simp [Related,label,and_comm]
      · simp [scan,step,label] at yes

theorem accepts {h : Table σ.vars} {prior : Links σ.vars} (cert : Represents h prior)
    (xs ys : List (Item σ Label)) :
    (scan h xs ys).isSome = true ↔ ∃ p : Equiv.Perm σ.vars, Obeys p prior ∧ List.Forall₂ (Related p) xs ys := by
  constructor
  · intro ok
    obtain ⟨h',got⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨delta,fin,rel⟩ := history cert xs ys got
    obtain ⟨p,hp⟩ := fin.possible
    obtain ⟨hd,hs⟩ := (obey_append ..).mp hp
    exact ⟨p,hs,(rel p).mp hd⟩
  · rintro ⟨p,hs,rs⟩
    induction rs generalizing h prior with
    | nil => rfl
    | @cons a b xs ys here _ ih =>
      obtain ⟨next,got⟩ := Option.isSome_iff_exists.mp ((exact_check cert ..).mpr ⟨p,hs,here.2⟩)
      obtain ⟨r,new_,one⟩ := extended cert got
      simpa [scan,step,here.1,got] using ih new_ ((obey_append ..).mpr ⟨(one p).mpr here.2,hs⟩)

theorem append (h : Table σ.vars) (xs ys us vs : List (Item σ Label)) (paired : xs.length = ys.length) :
    scan h (xs++us) (ys++vs) = (scan h xs ys).bind (fun next => scan next us vs) := by
  induction xs generalizing h ys with
  | nil => obtain rfl := List.length_eq_zero_iff.mp paired.symm; rfl
  | cons a xs ih =>
    cases ys with
    | nil => cases paired
    | cons b ys =>
      cases got : step h a b <;> simp [scan,got,ih _ _ (Nat.succ.inj paired)]

end Mettapedia.Logic.LP.VariantObservationWord

