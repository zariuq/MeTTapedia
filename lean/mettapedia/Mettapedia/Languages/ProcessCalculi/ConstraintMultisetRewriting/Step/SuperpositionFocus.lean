module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionLiftingCompleteness

/-!
# Pointed premises for non-ground superposition

A clause can be permuted and each equality can be read either way.
Only a distinguished literal, or two in factoring, needs enumeration.
The tail obligations are pointwise; solve them independently. No list
of all permutations or of all simultaneous orientations is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Focus

open Mettapedia.Logic.LP

variable {sig : LPSignature}

/-- Choose one occurrence, in either orientation, leaving the other
occurrences in their original order. -/
def single : NClause sig → List (NLit sig × NClause sig)
  | [] => []
  | L :: R => (L,R) :: (L.flip,R) :: (single R).map (fun p => (p.1,L :: p.2))

theorem length_single (C : NClause sig) : (single C).length = 2*C.length := by
  induction C with
  | nil => rfl
  | cons _ _ ih => simp only [single,List.length_cons,List.length_map,ih]; omega

theorem mem_single {L : NLit sig} {C R : NClause sig} :
    (L,R) ∈ single C ↔ ∃ M, (M::R).Perm C ∧ (L = M ∨ L = M.flip) ∧
      ∃ s t, C = s ++ M :: t ∧ R = s ++ t := by
  induction C generalizing R with
  | nil => simp [single]
  | cons X C ih =>
    rw [single,List.mem_cons,List.mem_cons,List.mem_map]
    constructor
    · rintro (eq|eq|⟨⟨Y,T⟩,mem,e⟩)
      · cases eq; exact ⟨_,.refl _,Or.inl rfl,[],_,rfl,rfl⟩
      · cases eq; exact ⟨_,.refl _,Or.inr rfl,[],_,rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨M,perm,choice,s,t,h,h'⟩ := ih.mp mem
        exact ⟨M,(List.Perm.swap _ _ _).trans (perm.cons _),choice,
          X::s,t,by rw [h]; rfl,by rw [h']; rfl⟩
    rintro ⟨M,_,choice,(_|⟨a,s⟩),t,e,r⟩
    · simp only [List.nil_append,List.cons.injEq] at e r
      obtain ⟨rfl,rfl⟩ := e
      subst R
      rcases choice with rfl|rfl <;> simp
    · rw [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact Or.inr (Or.inr ⟨(L,s++t),ih.mpr ⟨M,List.perm_middle.symm,choice,s,t,rfl,rfl⟩,by rw [r]; rfl⟩)

variable {C R S : NClause sig} {L K : NLit sig}

theorem present (chosen : (L,R) ∈ single C) (tail : Reorient S R) :
    Reorient (L :: S) C := by
  obtain ⟨M,perm,choice,_⟩ := mem_single.mp chosen
  obtain ⟨Z,t,relation⟩ := tail
  exact ⟨M::Z,(t.cons _).trans perm,.cons choice relation⟩

theorem select (copy : Reorient (L :: S) C) :
    ∃ R, (L,R) ∈ single C ∧ Reorient S R := by
  obtain ⟨Z,perm,relation⟩ := copy
  obtain ⟨M,T,choice,h,rfl⟩ := List.forall₂_cons_left_iff.mp relation
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (perm.subset List.mem_cons_self)
  exact ⟨_,mem_single.mpr ⟨M,List.perm_middle.symm,choice,s,t,rfl,rfl⟩,
    T,(perm.trans List.perm_middle).cons_inv,h⟩

theorem residual_length (chosen : (L,R) ∈ single C) : R.length + 1 = C.length := by
  obtain ⟨_,perm,_⟩ := mem_single.mp chosen
  exact perm.length_eq

/-- Keep each tail literal if possible, otherwise reverse it. Tests
are performed at the selected most general unifier. -/
def orient (good : NLit sig → Prop) [DecidablePred good] (C : NClause sig) :=
  C.map (fun x => if good x then x else x.flip)

theorem reorients (good : NLit sig → Prop) [DecidablePred good] (C : NClause sig) :
    Reorient (orient good C) C := by
  refine ⟨C,.refl _,?_⟩
  induction C with
  | nil => exact .nil
  | cons a t ih => exact .cons (by dsimp only; split <;> simp) ih

private theorem goodChoice (good : NLit sig → Prop) {Z : NClause sig}
    (aligned : List.Forall₂ (fun L M : NLit sig => L = M ∨ L = M.flip) S Z)
    (allowed : ∀ l ∈ S, good l) {x : NLit sig} (mem : x ∈ Z) : good x ∨ good x.flip := by
  induction aligned with
  | nil => contradiction
  | @cons a b xs ys h _ ih =>
    rcases List.mem_cons.mp mem with rfl|e
    · have ha := allowed _ List.mem_cons_self
      rcases h with rfl|rfl
      · exact Or.inl ha
      · exact Or.inr ha
    exact ih (fun l hl => allowed l (List.mem_cons_of_mem _ hl)) e

theorem accepts (good : NLit sig → Prop) [DecidablePred good]
    (available : Reorient S C) (allowed : ∀ l ∈ S, good l) :
    ∀ x ∈ orient good C, good x := by
  obtain ⟨Z,perm,h⟩ := available
  intro x mem
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
  split
  next e => exact e
  next e => exact (goodChoice good h allowed (perm.symm.subset hl)).resolve_left e

theorem orient_iff (good : NLit sig → Prop) [DecidablePred good] :
    (∀ x ∈ orient good C, good x) ↔ ∃ U, Reorient U C ∧ ∀ x ∈ U, good x :=
  ⟨fun ok => ⟨_,reorients good _,ok⟩,fun ⟨_,h,g⟩ => accepts good h g⟩

/-- Two distinct occurrences, in either order. The literals themselves
may be equal. -/
def pairs (C : NClause sig) :=
  (single C).flatMap fun p => (single p.2).map fun q => (p.1,q.1,q.2)

theorem mem_pairs :
    (L,K,R) ∈ pairs C ↔ ∃ T, (L,T) ∈ single C ∧ (K,R) ∈ single T := by
  simp [pairs,List.mem_flatMap]

theorem length_pairs (C : NClause sig) :
    (pairs C).length = 2*C.length * (2*(C.length-1)) := by
  let f := fun (p : NLit sig × NClause sig) => (single p.2).map fun q => (p.1,q.1,q.2)
  have size (xs : List (NLit sig × NClause sig)) (sub : xs ⊆ single C) :
      (xs.flatMap f).length = xs.length * (2*(C.length-1)) := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have h := residual_length (L := p.1) (R := p.2) (sub List.mem_cons_self)
      rw [List.flatMap_cons,List.length_append,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
        List.length_cons,Nat.succ_mul xs.length, Nat.add_comm (f p).length]
      unfold f
      simp only [List.length_map,length_single]
      omega
  rw [← length_single]
  exact size _ (List.Subset.refl _)

open FirstOrderRewriting (Context)

/-- Retain the hole and the subterm, not every possible filling. -/
def spots : Term sig → List (Context sig × Term sig)
  | .var x => [(.hole,.var x)]
  | .const c => [(.hole,.const c)]
  | .app f args => (.hole,.app f args) :: (List.finRange (sig.functionArity f)).flatMap fun i =>
      (spots (args i)).map fun p => (.app f args i p.1,p.2)

theorem filled : ∀ (t : Term sig) {c : Context sig} {u : Term sig},
    (c,u) ∈ spots t → t = c.fill u
  | .var _,_,_,h => by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rfl
  | .const _,_,_,h => by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rfl
  | .app f args,c,u,h => by
    simp only [spots,List.mem_cons,Prod.mk.injEq,List.mem_flatMap,List.mem_finRange,
      true_and,List.mem_map] at h
    rcases h with ⟨rfl,rfl⟩|⟨i,⟨d,v⟩,inside,e⟩
    · rfl
    obtain ⟨rfl,rfl⟩ := e
    change Term.app f args = Term.app f (Function.update args i (d.fill v))
    rw [← filled _ inside,Function.update_eq_self]

theorem located : ∀ (c : Context sig) (u : Term sig),
    ∃ d, (d,u) ∈ spots (c.fill u) ∧ ∀ t, d.fill t = c.fill t
  | .hole,u => by exact ⟨.hole,by cases u <;> simp [Context.fill,spots],fun _ => rfl⟩
  | .app f args i c,u => by
    obtain ⟨d,mem,e⟩ := located c u
    refine ⟨.app f (Function.update args i (c.fill u)) i d,?_,?_⟩
    · change (_,u) ∈ spots (Term.app f (Function.update args i (c.fill u)))
      simp only [spots,List.mem_cons,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
      exact Or.inr ⟨i,(d,u),by rw [Function.update_self]; exact mem,rfl⟩
    intro t
    change Term.app f (Function.update (Function.update args i (c.fill u)) i (d.fill t)) =
      Term.app f (Function.update args i (c.fill t))
    rw [Function.update_idem,e]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Focus
