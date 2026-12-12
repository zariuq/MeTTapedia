module

public import Mettapedia.GSLT.Control.Shapes

/-! # Checking the returns generated for an explicit root attempt

Hit rows retain every source occurrence. Return rows describe the complement
of their union in the selected constructor. The checks apply to emitted
patterns independently of the algorithm that produced them.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.ValueRootPartition
variable {V : TermView} [DecidableEq V.Con] (sig : SortedSignature V)

mutual
/-- Decide the existing sorted shape judgment. -/
def sorted (s : sig.Sorts) : Shape V.Con → Bool
  | .hole => true
  | .con c ps => (sig.constructors s).contains c && sortedArgs (sig.arguments c) ps
def sortedArgs : List sig.Sorts → List (Shape V.Con) → Bool
  | [],[] => true
  | s::ss,p::ps => sorted s p && sortedArgs ss ps
  | _,_ => false
end

mutual
theorem sorted_iff (s : sig.Sorts) : ∀ p : Shape V.Con, sorted sig s p = true ↔ WellSorted sig s p
  | .hole => ⟨fun _ => .hole,fun _ => rfl⟩
  | .con c ps => by
    simp only [sorted,Bool.and_eq_true,List.contains_iff_mem,sortedArgs_iff]
    exact ⟨fun ⟨known,args⟩ => .con known args,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
theorem sortedArgs_iff : ∀ ss : List sig.Sorts, ∀ ps : List (Shape V.Con),
    sortedArgs sig ss ps = true ↔ WellSortedArgs sig ss ps
  | [],[] => ⟨fun _ => .nil,fun _ => rfl⟩
  | [],_::_ => by constructor <;> intro h <;> cases h
  | _::_,[] => by constructor <;> intro h <;> cases h
  | _::_,_::_ => by
    simp only [sortedArgs,Bool.and_eq_true,sorted_iff,sortedArgs_iff]
    exact ⟨fun ⟨x,xs⟩ => .cons x xs,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
end

abbrev disjoint (p q : Shape V.Con) := (Shape.meet p q).isNone = true

/-- An empty remainder checks coverage. The separate disjointness checks
prevent a fall-through alongside a hit and two returns on the same miss. -/
def check (s : sig.Sorts) (domain : Shape V.Con) (hits returns : List (Shape V.Con)) : Bool :=
  (hits ++ returns).all (sorted sig s) &&
    decide (returns.Pairwise disjoint) &&
    returns.all (fun r => hits.all (fun h => (Shape.meet r h).isNone)) &&
    ((hits ++ returns).foldl (subtract sig s) [domain]).isEmpty

private theorem excludes {p q : Shape V.Con} (apart : disjoint p q) (t : V.Term) :
    ¬ (p.fits t = true ∧ q.fits t = true) :=
  Shape.apart_of_meet p q (Option.isNone_iff_eq_none.mp apart) t

private theorem singleton_at_most (ps : List (Shape V.Con)) (apart : ps.Pairwise disjoint) (t : V.Term) :
    (ps.filter (fun p => p.fits t)).length ≤ 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨others,rest⟩ := List.pairwise_cons.mp apart
    cases fits : p.fits t with
    | false => simpa [fits] using ih rest
    | true =>
      have empty : ps.filter (fun q => q.fits t) = [] := List.filter_eq_nil_iff.mpr fun q member =>
        fun yes => excludes (others q member) t ⟨fits,yes⟩
      simp [fits,empty]

theorem return_count {s domain hits returns} (checked : check sig s domain hits returns = true)
    (t : V.Term) (typed : Conforms sig s t) (inside : domain.fits t = true) :
    (returns.filter (fun p => p.fits t)).length = if hits.any (fun p => p.fits t) then 0 else 1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.isEmpty_iff] at checked
  obtain ⟨⟨⟨sorts,pairs⟩,apart⟩,empty⟩ := checked
  have coverage := foldl_subtract_fits (sig := sig) typed (hits ++ returns)
    (fun p member => (sorted_iff sig s p).mp (sorts p member)) [domain]
  rw [empty] at coverage
  cases test : hits.any (fun p => p.fits t) with
  | true =>
    obtain ⟨p,member,hit⟩ := List.any_eq_true.mp test
    have none_ : returns.filter (fun r => r.fits t) = [] := List.filter_eq_nil_iff.mpr fun r hr =>
      fun yes => excludes (apart r hr p member) t ⟨yes,hit⟩
    simp [none_]
  | false =>
    have some_ : (returns.filter (fun r => r.fits t)).length ≠ 0 := by
      intro none_
      have miss := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp none_)
      have no : ∀ p ∈ hits ++ returns, Shape.fits (V := V) p t = false := by
        intro p member
        rcases List.mem_append.mp member with left | right
        · exact Bool.eq_false_iff.mpr (List.any_eq_false.mp test p left)
        · exact Bool.eq_false_iff.mpr (miss p right)
      obtain ⟨r,impossible,_⟩ := coverage.mpr ⟨⟨domain,List.mem_singleton_self _,inside⟩,no⟩
      cases impossible
    have one := singleton_at_most returns pairs t
    simp only [Bool.false_eq_true,ite_false]
    omega

/-- The order and multiplicity of the source alternatives are preserved.
The event carried by a row can include its original ordinal and captures. -/
theorem ordered {A : Type} {s domain returns} (rows : List (Shape V.Con × A))
    (checked : check sig s domain (rows.map Prod.fst) returns = true)
    (t : V.Term) (typed : Conforms sig s t) (inside : domain.fits t = true) (returned : A) :
    let enabled := (rows.filter (fun r => r.1.fits t)).map Prod.snd
    enabled ++ (returns.filter (fun r => r.fits t)).map (fun _ => returned) =
      if enabled.isEmpty then [returned] else enabled := by
  intro enabled
  have count := return_count sig checked t typed inside
  have yes : (rows.map Prod.fst).any (fun p => p.fits t) = !enabled.isEmpty := by
    dsimp only [enabled]
    clear checked count
    induction rows with
    | nil => rfl
    | cons h more ih => cases hit : h.1.fits t <;> simp [hit,ih]
  rw [yes] at count
  cases h : enabled.isEmpty <;> cases ret : returns.filter (fun r => r.fits t) with
  | nil => simp_all
  | cons a rest => cases rest <;> simp_all

end Mettapedia.GSLT.Control.ValueRootPartition
