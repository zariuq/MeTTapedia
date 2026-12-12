module

public import Mettapedia.GSLT.Control.ValueRootPartition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup

/-! # Witnesses for the number of positive return patterns

A list of misses gives a lower bound if every positive pattern covering two
of them also accepts a known hit. All positive patterns covering a ground
term can be enumerated by replacing subtrees with holes.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.ResidualShapeLowerBound
variable {V : TermView} [DecidableEq V.Con]

def combinations {A : Type} : List (List A) → List (List A)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (combinations xss).map (x :: ·)

def patterns (t : V.Term) : List (Shape V.Con) :=
  .hole :: match _seen : V.view t with
    | none => []
    | some (c,ts) => (combinations (ts.map patterns)).map (.con c)
termination_by V.size t
decreasing_by exact V.size_arg _seen (by assumption)

mutual
theorem mem_patterns : ∀ (p : Shape V.Con) (t : V.Term), p.fits t = true → p ∈ patterns (V := V) t
  | .hole,t,_ => by rw [patterns]; exact List.mem_cons_self
  | .con c ps,t,fits => by
    obtain ⟨ts,seen,children⟩ := Shape.fits_con.mp fits
    rw [patterns]; apply List.mem_cons_of_mem
    split
    next nope => simp_all
    next h xs got =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans got))
      exact List.mem_map.mpr ⟨ps,mem_combinations ps _ children,rfl⟩
theorem mem_combinations : ∀ (ps : List (Shape V.Con)) (ts : List V.Term),
    Shape.fitsArgs ps ts = true → ps ∈ combinations (ts.map (patterns (V := V)))
  | [],[],_ => by simp [combinations]
  | _::_,[],h | [],_::_,h => by contradiction
  | p::ps,t::ts,h => by
    have both := Bool.and_eq_true_iff.mp h
    exact List.mem_flatMap.mpr ⟨p,mem_patterns p t both.1,List.mem_map.mpr ⟨ps,mem_combinations ps ts both.2,rfl⟩⟩
end

/-- A forbidden sample separates two witnesses whenever every pattern that
fits them both also fits at least one forbidden sample. -/
def separated [DecidableEq V.Term] (misses hits : List V.Term) : Bool :=
  decide misses.Nodup && misses.all fun t => (patterns (V := V) t).all fun p =>
    hits.any (fun x => p.fits x) || misses.all (fun y => !p.fits y || y == t)

theorem bound [DecidableEq V.Term] {misses hits : List V.Term}
    (checked : separated (V := V) misses hits = true) (rows : List (Shape V.Con))
    (cover : ∀ t ∈ misses, ∃ p ∈ rows, p.fits t = true)
    (apart : ∀ p ∈ rows, ∀ t ∈ hits, p.fits t = false) : misses.length ≤ rows.length := by
  obtain ⟨distinct,separating⟩ := Bool.and_eq_true_iff.mp checked
  have nodup : misses.Nodup := of_decide_eq_true distinct
  have chooseRow (i : Fin misses.length) : ∃ j : Fin rows.length, (rows.get j).fits (misses.get i) = true := by
    obtain ⟨row,member,fits⟩ := cover _ (List.get_mem misses i)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
    exact ⟨j,fits⟩
  let row := fun i => (chooseRow i).choose
  have injective : Function.Injective row := by
    intro i j same
    have left := (chooseRow i).choose_spec
    have right := (chooseRow j).choose_spec
    change (rows.get (row i)).fits (misses.get i) = true at left
    change (rows.get (row j)).fits (misses.get j) = true at right
    rw [←same] at right
    have sep := List.all_eq_true.mp (List.all_eq_true.mp separating _ (List.get_mem misses i)) _ (mem_patterns _ _ left)
    have no : hits.any (fun t => (rows.get (row i)).fits t) = false :=
      List.any_eq_false.mpr (fun x mem => Bool.eq_false_iff.mp (apart _ (List.get_mem rows _) x mem))
    simp only [no,Bool.false_or,List.all_eq_true] at sep
    have eq := sep _ (List.get_mem misses j)
    simp only [right,Bool.not_true,Bool.false_or,beq_iff_eq] at eq
    exact nodup.get_inj_iff.mp eq.symm
  simpa using Fintype.card_le_of_injective row injective

/-- A finite certificate that every correct positive cover needs one row
per recorded miss. The source supplies domain and hit decisions independently. -/
def certificate [DecidableEq V.Term] (domain fired : V.Term → Bool) (misses hits : List V.Term) :=
  separated (V := V) misses hits && misses.all (fun t => domain t && !fired t) &&
    hits.all (fun t => domain t && fired t)

theorem required [DecidableEq V.Term] {domain fired : V.Term → Bool} {misses hits : List V.Term}
    (valid : certificate (V := V) domain fired misses hits = true)
    (rows : List (Shape V.Con))
    (correct : ∀ t, domain t = true → rows.any (fun p => p.fits t) = !fired t) :
    misses.length ≤ rows.length := by
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at valid
  obtain ⟨⟨sep,negative⟩,positive⟩ := valid
  apply bound sep rows
  · intro t h
    obtain ⟨dom,no⟩ := negative t h
    have result := correct t dom
    rw [no] at result
    exact List.any_eq_true.mp result
  · intro p member t h
    obtain ⟨dom,yes⟩ := positive t h
    have result := correct t dom
    rw [yes] at result
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp result p member)


end Mettapedia.GSLT.Control.ResidualShapeLowerBound
