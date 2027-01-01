module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.BinderMatches

/-!
# Which occurrences can the three sites actually use?

An occurrence cannot silently change from a ticket into a function
under instantiation. The read of a function has exactly one possible
row. The two takes also have exactly one possible row. The count used
by Blue is independent of the function when it counts tickets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.Binder

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Contextual (Terms)
open Interface.Frames (Frame)

open Site

variable {d : Bool}

theorem unpack (f : Firing Bool extensions (program d) start.frame)
    (shape : f.Shapes machine start)
    (sol : machine.Solvable (f.information machine start)) :
    f = (row d f.site).firing := by
  obtain ⟨r,⟨i,eq⟩,ext,opening,⟨ts,rs,ms⟩,seen⟩ := f
  subst r
  cases ext
  obtain ⟨_,_,_,take,read,made,observed⟩ := shape
  obtain ⟨F,u,model⟩ := sol
  cases i with
  | learn =>
    have h : ts = [] := List.length_eq_zero_iff.mp take.symm
    have g : ms = [] := List.length_eq_zero_iff.mp made.symm
    have k : seen = [] := List.length_eq_zero_iff.mp observed.symm
    obtain ⟨o,ho⟩ := List.length_eq_one_iff.mp (show rs.length = 1 from read.symm)
    subst ts ms seen rs
    have init : opening = (row d learn).opening := by funext name; cases name
    subst opening
    cases o with
    | false => rfl
    | true =>
      have bad : ident F = ticket F :=
        model (ident initial,ticket initial) (List.mem_singleton_self _)
      exact (apart bad).elim
  | red | blue =>
    have h : rs = [] := List.length_eq_zero_iff.mp read.symm
    have g : ms = [] := List.length_eq_zero_iff.mp made.symm
    have k : seen = [] := List.length_eq_zero_iff.mp observed.symm
    obtain ⟨o,ho⟩ := List.length_eq_one_iff.mp (show ts.length = 1 from take.symm)
    subst rs ms seen ts
    cases o with
    | true =>
      have init : opening = (row d red).opening := by funext name; cases name
      subst opening
      rfl
    | false =>
      have bad : ticket F = machine.act u request :=
        model (ticket initial,request) (List.mem_singleton_self _)
      exact (separate u bad.symm).elim

theorem present (d : Bool) (i : Site) : Potential machine start (row d i) := by
  have inside : row d i ∈ table.map (row d) := List.mem_map_of_mem (by cases i <;> decide)
  have ready := Bag.fresh_member (s := start) (f := ⟨unit,table.map (row d)⟩)
    machine rooms (fresh d) inside
  refine ⟨⟨ready,?_,?_,?_⟩,?_,⟨initial,solution,?_⟩⟩
  · cases d <;> cases i <;> decide
  · cases d <;> cases i <;> decide
  · cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · cases d <;> cases i <;> exact ⟨by decide,by decide,by decide,by decide,
      fun q h => by simp [Selection.commit] at h⟩
  · intro eq mem
    cases i with
    | learn =>
      have atRow : eq = (ident initial,request) := List.mem_singleton.mp mem
      rw [atRow]
      exact solves.symm
    | red | blue =>
      have atRow : eq = (ticket initial,ticket initial) := List.mem_singleton.mp mem
      rw [atRow]
      rfl

theorem quiet (i : Site) (h : i ≠ learn) : Insensitive machine start (row false i) := by
  constructor
  · intro o picked
    cases i with
    | learn => exact (h rfl).elim
    | red | blue =>
      change o ∈ [true] ∨ o ∈ ([] : List Bool) at picked
      simp only [List.mem_singleton,List.not_mem_nil,or_false] at picked
      subst o
      exact fun _ _ _ => rfl
  · intro p seen o _
    cases i with
    | learn => exact (h rfl).elim
    | red =>
      rcases seen with ⟨_,impossible⟩ | ⟨_,impossible⟩ | impossible <;> cases impossible
    | blue =>
      have eq : p = ticket initial := by
        rcases seen with ⟨_,impossible⟩ | ⟨n,count⟩ | impossible
        · cases List.mem_singleton.mp impossible
        · have e : Check.count p n = Check.count (ticket initial) 1 :=
            List.mem_singleton.mp count
          exact (Check.count.inj e).1
        · cases impossible
      subst p
      cases o
      · exact .inr fun _ σ same => separate σ (Eq.symm same)
      · exact .inl fun _ _ _ => rfl

theorem isolation : Policy machine start (site false) := by
  apply Policy.one learn
  intro y m valid ne
  cases y
  have eq := unpack m.firing valid.1 valid.2.2
  have inj {a b : Row false} (h : a.firing = b.firing) : a = b := by
    cases a; cases b; cases h; rfl
  have eqm : m = row false m.site := inj eq
  have outside : m.site ≠ learn := ne
  exact eqm.symm ▸ quiet m.site outside

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.Binder
