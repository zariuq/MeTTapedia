module

public import Mettapedia.Languages.MeTTa.HE.StructuralRead

/-!
# An HE fragment closed under taking and making literal lists

The input of a list operation may be an unmarked expression. A fresh
tail or a newly constructed expression must be safe at every possible
operator position, including the first one. Inert scalar fields give a
uniform sufficient condition. We derive the equation exclusion in the
HE semantics from the *shape* of the stored left sides, even if those
left sides contain variables and the store contains other declarations.

All value observations below are at undefined demand, for enough
source fuel, without changing the bindings. No inference about
interpreting the unevaluated operands of an instruction is made here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.LiteralList

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open CompletedDelivery
open TupleProjection (tuple evaluate_suffix)

def Named (s : Space) :=
  ∀ lhs rhs, Atom.expression [.symbol "=",lhs,rhs] ∈ s.atoms →
    ∃ name args, lhs = .expression (.symbol name :: args)

/-- An executable scalar which always declines reduction also
returns its application intact. The scalar never runs user code. -/
def Inactive (d : GroundedDispatch) (x : GroundedValue) :=
  d.isExecutable (.grounded x) = false ∨ ∀ args, d.execute (.grounded x) args = .noReduce

def Literals (d : GroundedDispatch) (xs : List GroundedValue) :=
  ∀ x ∈ xs, Inactive d x

theorem standard (xs : List GroundedValue) : Literals GroundedDispatch.standard xs := by
  intro x _
  right
  intro args
  cases x <;> rfl

theorem no_dispatch (xs : List GroundedValue) : Literals GroundedDispatch.none xs :=
  fun _ _ => Or.inl rfl

variable {s : Space} {d : GroundedDispatch}
  {xs ys : List GroundedValue} {x : GroundedValue}

private theorem separate (a : GroundedValue) (sym : String) (u v : List Atom) (fuel : ℕ) :
    matchAtoms (.expression (.grounded a :: u)) (.expression (.symbol sym :: v)) fuel = [] := by
  have mismatch (k : ℕ) : matchAtoms (.grounded a) (.symbol sym) k = [] :=
    (matchAtoms_ground_ne k).1 _ _ rfl rfl (by simp)
  have noLists (k : ℕ) :
      matchAtomsList (.grounded a :: u) (.symbol sym :: v) [Bindings.empty] k = [] := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [matchAtomsList, mismatch]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, matchAtomsList_nil_acc]
  cases fuel with
  | zero => rfl
  | succ k =>
    rw [matchAtoms]
    simp [getMetaType, Atom.expressionType, noLists]

theorem excluded (named : Named s) (x : GroundedValue) (rest : List Atom) :
    NoEquationMatch s (.expression (.grounded x :: rest)) := by
  intro avoid fuel
  cases eq : queryEquationsAvoiding avoid s (.expression (.grounded x :: rest)) fuel with
  | nil => rfl
  | cons item tail =>
    obtain ⟨rhs,qb⟩ := item
    obtain ⟨lhs,rhs0,i,stored,_,fits,_⟩ :=
      queryEquationsAvoiding_matchAtoms_witness (eq ▸ List.mem_cons_self)
    rw [List.mem_zipIdx_iff_getElem?] at stored
    obtain ⟨head,args,rfl⟩ := named lhs rhs0 (List.mem_of_getElem? stored)
    simp only [freshenEquationAvoiding,renameAtom,renameAtomList,separate] at fits
    exact (List.not_mem_nil fits).elim

theorem Literals.cons (hd : Inactive d x) (rest : Literals d xs) :
    Literals d (x :: xs) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact hd
  · exact rest _ later

theorem Literals.parts (ok : Literals d (x :: xs)) :
    Inactive d x ∧ Literals d xs :=
  ⟨ok _ List.mem_cons_self,fun _ h => ok _ (List.mem_cons_of_mem _ h)⟩

theorem Literals.append (left : Literals d xs) (right : Literals d ys) : Literals d (xs ++ ys) :=
  fun a h => (List.mem_append.mp h).elim (left a) (right a)

theorem Literals.reverse (ok : Literals d xs) : Literals d xs.reverse :=
  fun a h => ok a (List.mem_reverse.mp h)

private theorem inactive_call (named : Named s) (quiet : Inactive d x)
    (b : Bindings) (n : ℕ) (live args : List Atom) :
    invoke s d (.ordinary Atom.undefinedType) (.expression (.grounded x :: args)) b
      (n+1) live none = [(.expression (.grounded x :: args),b)] := by
  cases status : d.isExecutable (.grounded x) with
  | false => exact invoke_completed status rfl (excluded named _ _) rfl _ _ _ _ _
  | true =>
    have refused := quiet.resolve_left (by simp [status])
    rw [invoke]
    simp [InvocationMode.errorPassthrough, isErrorAtom,status,refused]

theorem own (named : Named s) (ok : Literals d xs) :
    StructuralRead.Value s d (tuple xs) (xs.length + 4) := by
  intro b live fuel enough
  cases xs with
  | nil => exact evaluate_suffix s d b [] (by constructor) live enough
  | cons x xs =>
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n + 3 := ⟨fuel-3,by omega⟩
    have fields := TupleProjection.read_tuple s d b (x :: xs) (Atom.undefinedType :: live)
      (fuel := n+1) (by simp at enough ⊢; omega)
    have call := inactive_call named ok.parts.1 b n live (xs.map Atom.grounded)
    have kind : ∃ name, getAtomTypes s (.grounded x) = [.symbol name] := by
      cases x <;> simp [getAtomTypes,getGroundedType,Atom.undefinedType]
      split <;> simp
    obtain ⟨name,kind⟩ := kind
    simp only [tuple,List.map_cons] at fields ⊢
    apply evalAtom_of_interpretExpression ⟨_,_,rfl⟩ (by rfl) (by rfl)
    · rw [interpretExpression]
      simp only [kind,List.flatMap_cons,isFunctionType,Bool.false_eq_true,
        ↓reduceIte,List.flatMap_nil,List.any_cons,Bool.not_false,Bool.true_or,
        fields,call,List.append_nil]
      rfl
    · simp [isErrorAtom]

theorem construct {A : Type} (named : Named s) (ok : Literals d (x :: xs))
    (b : Bindings) (live : List Atom) {fuel : ℕ} (enough : xs.length + 5 ≤ fuel)
    (k : Atom → Bindings → List A) :
    (minimalStep s d (.expression [.symbol "cons-atom",.grounded x,tuple xs]) b
      (fuel+1) live).flatMap (fun entry =>
        (evalAtom s d entry.1 Atom.undefinedType entry.2 fuel live).flatMap
          fun got => k got.1 got.2) = k (tuple (x :: xs)) b := by
  have ready := own named ok b live fuel (by simp; omega)
  simp only [tuple,List.map_cons] at ready ⊢
  rw [minimalStep]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ready]

theorem project {A : Type} (named : Named s) (ok : Literals d (x :: xs))
    (b : Bindings) (live : List Atom) {fuel : ℕ} (enough : xs.length + 4 ≤ fuel)
    (k : Atom → Atom → Bindings → List A) :
    (minimalStep s d (.expression [.symbol "decons-atom",tuple (x :: xs)]) b
      (fuel+1) live).flatMap (fun entry => match entry with
        | (.expression [a,t],env) =>
          (evalAtom s d a Atom.undefinedType env fuel live).flatMap fun head =>
            (evalAtom s d t Atom.undefinedType head.2 fuel live).flatMap fun tail =>
              k head.1 tail.1 tail.2
        | _ => []) = k (.grounded x) (tuple xs) b := by
  have head := TupleProjection.literal s d b x live (fuel := fuel) (by omega)
  have tail := own named ok.parts.2 b live fuel enough
  simp only [tuple,List.map_cons] at tail ⊢
  rw [minimalStep]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,head,tail]

end Mettapedia.Languages.MeTTa.HE.LiteralList
