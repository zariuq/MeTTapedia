module

public import Mettapedia.Languages.MeTTa.HE.ReturnAtoms
public import Mettapedia.Languages.MeTTa.HE.ReturnEncoding

/-!
# Validating a recursive family of HE producers

The analysis reads a body under a candidate for its recursive calls.
A successful candidate covers every immediate result, including the
caller with no applicable equation if it can be returned. Validation
lets the caller use the more precise body result. The transfer need
not be monotone and candidates need not be tried in lattice order.

The recursion index is an invocation, so distinct calling shapes,
function arguments or consumers can have different candidates.
A bounded evaluation can be incomplete. A completed evaluation with
zero answers has its own representation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

open EvaluatedValues (MAtom)

abbrev Batch := Option (List MAtom)

def Accounts (d : GroundedDispatch) (q : Info) (v r : MAtom) :=
  ∃ p, Emission d p v r ∧ p ≤ q

def Covered (d : GroundedDispatch) (q : Info) : Batch → Batch → Prop
  | none, none => True
  | some vs, some rs => List.Forall₂ (Accounts d q) vs rs
  | _, _ => False

variable {d : GroundedDispatch} {q r : Info} {vs rs ws ts : Batch}

theorem Covered.weaken (h : Covered d q vs rs) (sub : q ≤ r) : Covered d r vs rs := by
  cases vs <;> cases rs <;> simp only [Covered] at h ⊢
  apply List.Forall₂.imp _ h
  rintro _ _ ⟨p,source,le⟩
  exact ⟨p,source,le.trans sub⟩

theorem Covered.publish (h : Covered d q vs rs) {compat : Bool} {post : Post}
    (ok : deliver compat q = some post) : vs.map (List.map post.apply) = rs := by
  cases vs <;> cases rs <;> simp only [Covered] at h ⊢
  · rfl
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨p,source,sub⟩ := h
    simp only [Option.map_some,Option.some.injEq,List.map_cons] at ih ⊢
    rw [source.publish sub ok,ih]

def concatenate (xs ys : Batch) : Batch :=
  xs.bind fun l => ys.map fun r => l ++ r

theorem Covered.join (left : Covered d q vs rs) (right : Covered d r ws ts) :
    Covered d (q ⊔ r) (concatenate vs ws) (concatenate rs ts) := by
  have a := left.weaken (le_sup_left (b := r))
  have b := right.weaken (le_sup_right (a := q))
  cases vs <;> cases rs <;> cases ws <;> cases ts <;>
    simp only [Covered,concatenate,Option.bind_none,Option.bind_some,Option.map_none,
      Option.map_some] at a b ⊢
  exact List.rel_append a b

variable {I : Type}

/-- The two evaluations can build different marked carriers, even
when they use the same recursive call graph. -/
structure Layer (I : Type) (d : GroundedDispatch) where
  read : (I → Info) → Info
  produce : (I → Batch) → Batch
  reference : (I → Batch) → Batch
  sound : ∀ {guess : I → Info} {left right : I → Batch},
    (∀ i, Covered d (guess i) (left i) (right i)) →
      Covered d (read guess) (produce left) (reference right)

namespace Layer

def ask (i : I) : Layer I d where
  read guess := guess i
  produce left := left i
  reference right := right i
  sound h := h i

def empty : Layer I d where
  read _ := ⊥
  produce _ := some []
  reference _ := some []
  sound _ := List.Forall₂.nil

def answer {v a : MAtom} (src : Emission d q v a) : Layer I d where
  read _ := q
  produce _ := some [v]
  reference _ := some [a]
  sound _ := List.Forall₂.cons ⟨q,src,le_rfl⟩ .nil

def choice (x y : Layer I d) : Layer I d where
  read guess := x.read guess ⊔ y.read guess
  produce left := concatenate (x.produce left) (y.produce left)
  reference right := concatenate (x.reference right) (y.reference right)
  sound h := (x.sound h).join (y.sound h)

def run (program : I → Layer I d) (side : Layer I d → (I → Batch) → Batch) :
    ℕ → I → Batch
  | 0, _ => none
  | n+1, i => side (program i) (run program side n)

def Valid (program : I → Layer I d) (guess : I → Info) :=
  ∀ i, (program i).read guess ≤ guess i

/-- The inferred result can be used, even if a different summary
was assumed for the recursive call. -/
theorem valid_exposes {program : I → Layer I d} {guess : I → Info}
    (ok : Valid program guess) (n : ℕ) (i : I) :
    Covered d ((program i).read guess)
      (run program produce n i) (run program reference n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact (program i).sound fun j => (ih j).weaken (ok j)

theorem validated {program : I → Layer I d} {guess : I → Info}
    (ok : Valid program guess) (n : ℕ) (i : I) {compat : Bool} {post : Post}
    (decision : deliver compat ((program i).read guess) = some post) :
    (run program produce n i).map (List.map post.apply) = run program reference n i :=
  (valid_exposes ok n i).publish decision

/-- Bitwise inclusion on normalized candidates is a sufficient test.
It may lose the specializations permitted by an exact mark. -/
def subset : Info → Info → Prop
  | .cases f m, .cases g n => f ≤ g ∧ (m = .absent ∨ m = n)
  | _, .unknown => True
  | .unknown, .cases _ _ => False

theorem subset_safe (x y : Info) (h : subset x y) : x ≤ y := by
  cases x <;> cases y <;> simp only [subset] at h
  · rcases h with ⟨sub,eq|eq⟩ <;> exact ⟨sub,by simp [Mark.fits,eq]⟩
  · exact le_top
  · exact le_rfl

theorem strict :
    Info.marked .exact ≤ Info.marked .literal ∧
    ¬ subset (Info.marked .exact) (Info.marked .literal) :=
  ⟨⟨le_rfl,rfl⟩,fun h => by rcases h.2 with h|h <;> contradiction⟩

end Layer

end Mettapedia.Languages.MeTTa.HE.Returns
