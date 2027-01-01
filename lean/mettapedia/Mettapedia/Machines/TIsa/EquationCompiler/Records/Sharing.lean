module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Clauses

/-!
# Shared variables through record decomposition

Opening a term replaces one outstanding pattern by equations on
the actual child words. The observation can be any continuation of
the original scope. A renaming of a clause must reach its body as
well as its outstanding tests. Freshening the tests independently
only works if it adds no possible body result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Clauses

variable {S K A : Type} {h : Heap} {x : Payload} {w : Word} {n : Nat}

/-- A logical reading of the heap, only constrained on represented words. -/
def Reads (h : Heap) (view : Word → Payload) :=
  ∀ {w x}, Holds h w x → view w = x

theorem readable (h : Heap) : ∃ view, Reads h view := by
  classical
  refine ⟨fun w => if existsValue : ∃ x, Holds h w x then existsValue.choose else .tuple [],?_⟩
  intro w x encoded
  have found : ∃ y, Holds h w y := ⟨x,encoded⟩
  simp only [dite_eq_left found]
  exact found.choose_spec.unique encoded

/-- All indices used in the expansion are in bounds. No freshening
of an individual child or of the other tests takes place. -/
theorem open_shared (encoded : Holds h w x) (fit : n < 2^64)
    (yes : test h w (.tuple n) = some true) (view : Word → Payload) (read : Reads h view)
    (patterns : List (Open S)) (arity : patterns.length = n)
    (tests : Tests Word S) (pending : ∀ t ∈ tests, selected w t = false)
    (body : S → A) (answer : A) :
    let full := (⟨w,.form patterns⟩ : Test Word S) :: tests
    let atPart := field h (index w).toNat
    (∀ i < n, fetch h (index w) (i+1) = some (atPart i)) ∧
      (Produces view full body answer ↔
        Produces view (testsFor atPart patterns ++ unasked w full) body answer) := by
  have hit := read encoded
  obtain ⟨p,xs,rfl,rfl,rfl,row,parts⟩ := encoded.seen fit yes
  simp only [ptr_index row.base]
  refine ⟨fun i hi => row.child ⟨i,hi⟩,?_⟩
  unfold Produces
  refine exists_congr fun s => and_congr_left' ?_
  exact expand hit arity (fieldKey := field h p) (fun i => read (parts i)) pending s

/-- A fresh copy of the complete row runs with one change of environment. -/
theorem together {T : Type} (rename : T → S) (cover : Function.Surjective rename)
    (input : K → Payload) (tests : Tests K S) (body : S → A) (a : A) :
    (∃ t, Accepts input tests (rename t) ∧ body (rename t) = a) ↔
      Produces input tests body a := by
  constructor
  · rintro ⟨t,ok,out⟩;exact ⟨_,ok,out⟩
  · rintro ⟨s,ok,out⟩
    obtain ⟨t,rfl⟩ := cover s
    exact ⟨t,ok,out⟩

/-- Forgetting the sharing lets the body and tests see different assignments. -/
def Apart (input : K → Payload) (tests : Tests K S) (body : S → A) (a : A) :=
  ∃ s t, Accepts input tests s ∧ body t = a

theorem apart_iff (input : K → Payload) (tests : Tests K S) (body : S → A) :
    (∀ a, Apart input tests body a ↔ Produces input tests body a) ↔
      ((∃ s, Accepts input tests s) → ∀ t, ∃ u, Accepts input tests u ∧ body u = body t) := by
  constructor
  · rintro equal ⟨s,ok⟩ t
    exact (equal _).mp ⟨s,t,ok,rfl⟩
  · intro cover a
    constructor
    · rintro ⟨s,t,ok,rfl⟩
      exact cover ⟨s,ok⟩ t
    · rintro ⟨s,ok,eq⟩
      exact ⟨s,s,ok,eq⟩

theorem every_body (input : K → Payload) (tests : Tests K S) :
    (∀ (body : S → S) a, Apart input tests body a ↔ Produces input tests body a) ↔
      ∀ s t, Accepts input tests s → Accepts input tests t := by
  constructor
  · intro all s t ok
    obtain ⟨u,accept,eq⟩ := (all id t).mp ⟨s,t,ok,rfl⟩
    exact (show u = t from eq) ▸ accept
  · intro all body
    apply (apart_iff ..).mpr
    rintro ⟨s,ok⟩ t
    exact ⟨t,all s t ok,rfl⟩

namespace Controls

def literal (b : Bool) : Payload := .atom (.truth b)

def tasks : Tests Bool Bool :=
  [⟨false,.literal (.name 3)⟩,⟨true,.form [literal]⟩]

def values (key : Bool) : Payload :=
  if key then .tuple [literal true] else .atom (.name 3)

theorem split_loses_binding :
    let remaining := unasked false tasks
    Produces values remaining id true ∧
    ¬Produces values remaining id false ∧ Apart values remaining id false := by
  have good : Accepts values (unasked false tasks) true := by
    intro t ht
    change t ∈ [⟨true,.form [literal]⟩] at ht
    obtain rfl := List.mem_singleton.mp ht
    rfl
  refine ⟨⟨true,good,rfl⟩,?_,⟨true,false,good,rfl⟩⟩
  rintro ⟨s,h,eq⟩
  have miss := h ⟨true,.form [literal]⟩ (by exact List.mem_singleton_self _)
  change s = false at eq
  subst s
  simp [Pattern.fill,literal,values] at miss

end Controls

end Clauses

end Mettapedia.Machines.TIsa.EquationCompiler.Records
