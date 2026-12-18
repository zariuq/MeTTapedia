module

public import Mettapedia.GSLT.Compilation.Correctness.DependentChannels

/-!
# Comparing finite presentations of dependent maps

A table of constant renamings is read as the identity beyond its finite
domain. Equality of the actual maps is decidable by comparing those
domains, the open images of every judgment and all channel positions.
A composition can still be compared after an intermediate stage has
introduced names unknown to its source.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation (DeclName)

namespace ChannelMap

variable {n : Nat} {A B C : View n}

structure Support (f : A ⟶ B) where
  names : List DeclName
  fixes : ∀ a ∉ names, f.hom.val.names a = a

def Support.identity (A : View n) : Support (𝟙 A) :=
  ⟨[],fun _ _ => rfl⟩

def Support.comp {f : A ⟶ B} {g : B ⟶ C} (first : Support f) (last : Support g) :
    Support (f ≫ g) where
  names := first.names ++ last.names
  fixes a outside := by
    change g.hom.val.names (f.hom.val.names a) = a
    rw [first.fixes a (fun h => outside (List.mem_append_left _ h))]
    exact last.fixes a (fun h => outside (List.mem_append_right _ h))

variable {f g : A ⟶ B}

def same (first : Support f) (last : Support g) : Bool :=
  (first.names ++ last.names).all (fun a => decide (f.hom.val.names a = g.hom.val.names a)) &&
  (List.finRange A.L.judgments.length).all (fun i => decide (f.hom.val.body i = g.hom.val.body i)) &&
  [Role.equation,.reduction].all fun k =>
    (List.finRange (A.profile.roles k).length).all fun i => decide (f.locate k i = g.locate k i)

theorem same_iff (first : Support f) (last : Support g) :
    same first last = true ↔ f = g := by
  constructor
  · intro test
    obtain ⟨⟨names,body⟩,positions⟩ := by
      simpa only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using test
    have symbols : f.hom.val.names = g.hom.val.names := by
      funext a
      by_cases inside : a ∈ first.names ++ last.names
      · exact names a inside
      · exact (first.fixes a (fun h => inside (List.mem_append_left _ h))).trans
          (last.fixes a (fun h => inside (List.mem_append_right _ h))).symm
    refine ChannelMap.ext (Subtype.ext (Templates.ext _ symbols ?_)) ?_
    · intro k q
      simp only [Templates.call,body _ (List.mem_finRange _)]
      unfold Templates.arguments
      rw [symbols]
    · funext k i
      exact positions k (by cases k <;> simp) i (List.mem_finRange i)
  · rintro rfl
    simp [same]

abbrev Table := List (DeclName × DeclName)

def rename (table : Table) (x : DeclName) := (table.lookup x).getD x

theorem fixes_outside (table : Table) (x : DeclName)
    (out : x ∉ table.map Prod.fst) : rename table x = x := by
  unfold rename
  cases h : table.lookup x with
  | none => rfl
  | some y =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact False.elim (out (List.mem_map.mpr ⟨(x,y),by rw [eq]; simp,rfl⟩))

variable (A B)

abbrev Positions := ∀ k, A.At k → B.At k

def positions (k : Role) (xs : List Nat) : Option (A.At k → B.At k) := do
  guard (xs.length = (A.profile.roles k).length)
  Direct.collect fun i => do
    let j ← xs[i.val]?
    if h : j < (B.profile.roles k).length then return ⟨j,h⟩ else none

structure Data where
  constants : Table
  templates : Direct.Data
  equations : List Nat
  moves : List Nat

def profile (h : A.base ⟶ B.base) (p : Positions A B) :=
  decide (A.profile.context.mapConst h.val.names = B.profile.context) &&
  decide (A.profile.sort.mapConst h.val.names = B.profile.sort) &&
  decide (A.profile.assumptions.map h.val.call = B.profile.assumptions) &&
  [Role.equation,.reduction].all fun k =>
    (List.finRange (A.profile.roles k).length).all fun i =>
      decide (h.val.call (A.template k i) = B.template k (p k i))

def ofProfile (h : A.base ⟶ B.base) (p : Positions A B) (ok : profile A B h p) : A ⟶ B := by
  have all := ok
  simp only [profile,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at all
  exact ⟨h,all.1.1.1,all.1.1.2,all.1.2,p,fun k i =>
    all.2 k (by cases k <;> simp) i (List.mem_finRange i)⟩

theorem read_names (d : Data) {r : Direct A.L B.L}
    (seen : Direct.read A.L B.L d.templates (rename d.constants) = some r) :
    r.templates.names = rename d.constants := by
  unfold Direct.read at seen
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,j⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp j
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp m
  cases eq
  rfl

/-- The selected positions and the field expressions are read from
data. Failure of the typing proposal leaves the map unresolved. -/
def read (d : Data) (fuel : Nat) : Option (Σ f : A ⟶ B, Support f) := do
  guard (d.constants.map Prod.fst).Nodup
  let laws ← positions A B .equation d.equations
  let steps ← positions A B .reduction d.moves
  let p : Positions A B := fun k => match k with
    | .equation => laws
    | .reduction => steps
  match found : Direct.read A.L B.L d.templates (rename d.constants) with
  | none => none
  | some r =>
    if valid : r.check fuel then
      let h : A.base ⟶ B.base := ⟨r.templates,r.checked A.base.checked valid⟩
      if ok : profile A B h p then
        return ⟨ofProfile A B h p ok,d.constants.map Prod.fst,by
          intro a outside
          change r.templates.names a = a
          rw [read_names A B d found]
          exact fixes_outside d.constants a outside⟩
      else none
    else none

#print axioms same_iff
#print axioms ofProfile
#print axioms read

end ChannelMap
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
