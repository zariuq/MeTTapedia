module

public import Mathlib.Data.Finset.Union
public import Mettapedia.GSLT.Core.ComputationQuotient

/-! # Certified representative search on a finite region

A finite, closed region can certify its own representative optimization.
For each enabled label the check compares the classes produced before and
after replacing the source by its representative. Once checked, the result
applies to every finite word over the declared labels. Failure still permits
raw exploration followed by the same output projection.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteQuotientSearch

variable {X L : Type*} [DecidableEq X]

def advance (next : L → X → Finset X) (a : L) (front : Finset X) : Finset X :=
  front.biUnion (next a)

def raw (next : L → X → Finset X) : List L → Finset X → Finset X
  | [], front => front
  | a::word, front => raw next word (advance next a front)

def classes (project : X → X) (next : L → X → Finset X) : List L → Finset X → Finset X
  | [], front => front
  | a::word, front => classes project next word ((advance next a front).image project)

/-- The region bounds raw states. Representatives may lie outside it.
Their candidate successors are independently checked on each actual state. -/
def Qualified (region : Finset X) (labels : Finset L) (project : X → X) (next : L → X → Finset X) :=
  ∀ x ∈ region, ∀ a ∈ labels, next a x ⊆ region ∧
    (next a x).image project = (next a (project x)).image project

instance {region : Finset X} {labels : Finset L} {project : X → X} {next : L → X → Finset X} :
    Decidable (Qualified region labels project next) := by unfold Qualified; infer_instance

private theorem one {region labels project next} (qualified : Qualified (X := X) (L := L) region labels project next)
    {a : L} (allowed : a ∈ labels) (front : Finset X) (inside : front ⊆ region) :
    (advance next a (front.image project)).image project = (advance next a front).image project := by
  ext target
  constructor
  · rintro member
    obtain ⟨v, fromRep, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨rep,repListed,edge⟩ := Finset.mem_biUnion.mp fromRep
    obtain ⟨x,xListed,rfl⟩ := Finset.mem_image.mp repListed
    have covered := (qualified x (inside xListed) a allowed).2
    obtain ⟨y,fromX, same⟩ := Finset.mem_image.mp (covered ▸ Finset.mem_image_of_mem project edge)
    exact Finset.mem_image.mpr ⟨y,Finset.mem_biUnion.mpr ⟨x,xListed,fromX⟩,same⟩
  · intro member
    obtain ⟨y,fromFront,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨x,xListed,edge⟩ := Finset.mem_biUnion.mp fromFront
    have covered := (qualified x (inside xListed) a allowed).2
    have target := Finset.mem_image_of_mem project edge
    rw [covered] at target
    obtain ⟨v,fromRep,same⟩ := Finset.mem_image.mp target
    exact Finset.mem_image.mpr ⟨v,Finset.mem_biUnion.mpr ⟨project x,Finset.mem_image_of_mem _ xListed,fromRep⟩,same⟩

theorem word_exact {region labels project next} (qualified : Qualified (X := X) (L := L) region labels project next)
    (word : List L) (allowed : ∀ a ∈ word, a ∈ labels) (front : Finset X) (inside : front ⊆ region) :
    classes project next word (front.image project) = (raw next word front).image project := by
  induction word generalizing front with
  | nil => rfl
  | cons a word ih =>
    have legal := allowed a (.head _)
    rw [classes,raw,one qualified legal front inside]
    apply ih (fun b mem => allowed b (.tail _ mem))
    intro y member
    obtain ⟨x,hx,edge⟩ := Finset.mem_biUnion.mp member
    exact (qualified x (inside hx) a legal).1 edge

/-- Check a region once to choose a runner. Uncertified words or starts
are still answered using raw search, with the same class-valued result. -/
def select [DecidableEq L] (region : Finset X) (labels : Finset L) (project : X → X)
    (next : L → X → Finset X) : List L → Finset X → Finset X :=
  if Qualified region labels project next then
    fun word front => if front ⊆ region ∧ word.all (· ∈ labels) then classes project next word (front.image project)
      else (raw next word front).image project
  else fun word front => (raw next word front).image project

theorem select_exact [DecidableEq L] (region : Finset X) (labels : Finset L) (project : X → X)
    (next : L → X → Finset X) (word : List L) (front : Finset X) :
    select region labels project next word front = (raw next word front).image project := by
  by_cases cert : Qualified region labels project next
  · simp only [select,ite_eq_left cert]
    split
    · rename_i supported
      exact word_exact cert word (fun a h => of_decide_eq_true ((List.all_eq_true.mp supported.2) a h)) front supported.1
    · rfl
  · simp [select, cert]

/-- A complete enumerator for the source edges connects the finite
calculation to the labelled relational semantics. -/
theorem raw_trace_iff (next : L → X → Finset X) (step : L → X → X → Prop)
    (exactNext : ∀ a x y, y ∈ next a x ↔ step a x y)
    (word : List L) (front : Finset X) (t : X) :
    t ∈ raw next word front ↔ ∃ s ∈ front, ComputationQuotient.Split.Trace step s word t := by
  induction word generalizing front with
  | nil =>
    constructor
    · exact fun member => ⟨t,member,.nil t⟩
    · rintro ⟨s,member,path⟩; cases path; exact member
  | cons a word ih =>
    rw [raw,ih]
    constructor
    · rintro ⟨mid,member,tail⟩
      obtain ⟨s,starts,moved⟩ := Finset.mem_biUnion.mp member
      exact ⟨s,starts,.cons ((exactNext _ _ _).mp moved) tail⟩
    · rintro ⟨s,starts,path⟩
      cases path with
      | cons edge tail => exact ⟨_, Finset.mem_biUnion.mpr ⟨s,starts,(exactNext _ _ _).mpr edge⟩,tail⟩

theorem select_trace_iff [DecidableEq L] (region : Finset X) (labels : Finset L)
    (project : X → X) (next : L → X → Finset X) (step : L → X → X → Prop)
    (exactNext : ∀ a x y, y ∈ next a x ↔ step a x y) (word : List L) (front : Finset X) (out : X) :
    out ∈ select region labels project next word front ↔
      ∃ t, (∃ s ∈ front, ComputationQuotient.Split.Trace step s word t) ∧ project t = out := by
  rw [select_exact, Finset.mem_image]
  exact exists_congr fun t => and_congr_left fun _ => raw_trace_iff next step exactNext word front t

private def projectNat (x : Nat) := if x = 1 then 0 else x
private def distinguish (_ : Unit) (x : Nat) : Finset Nat := if x = 1 then {2} else ∅
private def uniform (_ : Unit) (x : Nat) : Finset Nat := if x ≤ 1 then {2} else ∅

/-- Only the noncanonical spelling enables this move. The automatic choice
retains the answer even though naive representative search loses it. -/
example : ¬Qualified {1,2} {()} projectNat distinguish ∧
    classes projectNat distinguish [()] {0} = ∅ ∧
    select {1,2} {()} projectNat distinguish [()] {1} = {2} := by decide

example : Qualified {1,2} {()} projectNat uniform ∧
    select {1,2} {()} projectNat uniform [()] {1} = {2} := by decide

end Mettapedia.GSLT.Compilation.FiniteQuotientSearch
