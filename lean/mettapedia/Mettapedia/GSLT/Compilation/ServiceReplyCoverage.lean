module

public import Mettapedia.GSLT.Compilation.FiniteServiceReplies

/-! # Exact domain of exhaustive reply enumeration

For a fixed partial successor provider, eventual return at every maximal
source execution and availability of complete finite tables on all prefixes
before a reply characterize successful exhaustive enumeration. Different
children can need different amounts of work. Their finite common bound is
constructed inductively, and every larger budget returns the same list.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteServiceReplies
open InevitableObservation (Inevitable)
variable {X A B : Type*}

def Ready (next : X → Option (List X)) (step : X → X → Prop) (read : X → Option A) (pass : X → Bool) (x : X) : Prop :=
  ∀ y, Relation.ReflTransGen (fun u v => read u = none ∧ step u v) x y →
    read y = none → pass y = true ∧ ∃ successors, next y = some successors

private theorem uniform_map (f : Nat → X → Option B) (xs : List X)
    (each : ∀ x ∈ xs, ∃ n y, ∀ k ≥ n, f k x = some y) :
    ∃ n ys, ∀ k ≥ n, xs.mapM (f k) = some ys := by
  induction xs with
  | nil => exact ⟨0,[],fun _ _ => rfl⟩
  | cons h t ih =>
    obtain ⟨i,y,first⟩ := each h List.mem_cons_self
    obtain ⟨j,ys,rest⟩ := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    refine ⟨max i j,y::ys,fun k hk => ?_⟩
    rw [List.mapM_cons,first k (by omega),rest k (by omega)]
    rfl

theorem prerequisites {step : X → X → Prop} {next : X → Option (List X)}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (pass : X → Bool) {n : Nat} {x : X} {as : List A}
    (ok : collect next read pass n x = some as) :
    Inevitable step (fun t => (read t).isSome = true) x ∧ Ready next step read pass x := by
  have terminal {t : X} {a : A} (v : read t = some a) :
      Inevitable step (fun t => (read t).isSome = true) t ∧ Ready next step read pass t := by
    refine ⟨.hit (by simp [v]),fun y path unseen => ?_⟩
    rcases path.cases_head with rfl | ⟨_,edge,_⟩
    · simp [v] at unseen
    · simp [v] at edge
  induction n generalizing x as with
  | zero =>
    cases h : read x with
    | none => simp [collect,h] at ok
    | some a => exact terminal h
  | succ n ih =>
    cases h : read x with
    | some a => exact terminal h
    | none =>
      obtain ⟨xs,ys,eligible,table,nonempty,paired,_⟩ := children h ok
      have child (y : X) (edge : step x y) :=
        related_left paired ((tables _ _ table _).mp edge)
      obtain ⟨first,inside⟩ := List.exists_mem_of_ne_nil xs nonempty
      refine ⟨.progress ⟨first,(tables _ _ table _).mpr inside⟩ (fun y edge => ?_),?_⟩
      · obtain ⟨rs,_,checked⟩ := child y edge
        exact (ih checked).1
      · intro y prefixPath unseen
        rcases prefixPath.cases_head with rfl | ⟨z,edge,tail⟩
        · exact ⟨eligible,_,table⟩
        · obtain ⟨rs,_,checked⟩ := child z edge.2
          exact (ih checked).2 _ tail unseen

theorem complete_eventually {step : X → X → Prop} {next : X → Option (List X)}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (pass : X → Bool) {x : X}
    (must : Inevitable step (fun t => (read t).isSome = true) x) (ready : Ready next step read pass x) :
    ∃ bound as, ∀ fuel ≥ bound, collect next read pass fuel x = some as := by
  have found {t : X} {a : A} (h : read t = some a) :
      ∃ bound as, ∀ fuel ≥ bound, collect next read pass fuel t = some as :=
    ⟨0,[a],fun fuel _ => by cases fuel <;> simp [collect,h]⟩
  induction must with
  | hit h =>
    obtain ⟨a,seen⟩ := Option.isSome_iff_exists.mp h
    exact found seen
  | @progress t enabled _ ih =>
    cases h : read t with
    | some a => exact found h
    | none =>
      obtain ⟨eligible,xs,table⟩ := ready t .refl h
      obtain ⟨y,edge⟩ := enabled
      have nonempty : xs ≠ [] := by
        intro empty
        have := (tables _ _ table y).mp edge
        simp [empty] at this
      have each (z : X) (inside : z ∈ xs) :=
        ih z ((tables _ _ table _).mpr inside) (fun v path unseen =>
          ready v (Relation.ReflTransGen.head ⟨h,(tables _ _ table _).mpr inside⟩ path) unseen)
      obtain ⟨k,lists,all⟩ := uniform_map (collect next read pass) xs each
      refine ⟨k+1,lists.flatten,fun fuel le => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
        have reached := all fuel (Nat.le_of_succ_le_succ le)
        cases xs with
        | nil => contradiction
        | cons a xs => simp only [collect,h,eligible,table,↓reduceIte,reached,Option.map_some]

theorem coverage {step : X → X → Prop} {next : X → Option (List X)}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (pass : X → Bool) (x : X) :
    (∃ n as, collect next read pass n x = some as) ↔
    Inevitable step (fun t => (read t).isSome = true) x ∧ Ready next step read pass x := by
  constructor
  · rintro ⟨_,_,ok⟩; exact prerequisites tables read pass ok
  · rintro ⟨must,ready⟩
    obtain ⟨n,as,large⟩ := complete_eventually tables read pass must ready
    exact ⟨n,as,large n le_rfl⟩

/-- A legal self-loop prior to any reply can be chosen forever, including
at a state with another edge that gives an immediate answer. -/
theorem avoiding_loop {step : X → X → Prop} {next : X → Option (List X)}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (pass : X → Bool) (x : X) (silent : read x = none) (loop : step x x) (n : Nat) :
    collect next read pass n x = none := by
  cases h : collect next read pass n x with
  | none => rfl
  | some answers =>
    obtain ⟨_,_,hit⟩ := run_hits tables read pass (fun _ => x) (fun _ => loop) h
    simp [silent] at hit

theorem replies_nonempty {next : X → Option (List X)} {read : X → Option A} {pass : X → Bool}
    {x : X} {n : Nat} {xs : List A} (ok : collect next read pass n x = some xs) : xs ≠ [] := by
  induction n generalizing x xs with
  | zero =>
    cases reply : read x <;> simp [collect,reply] at ok
    subst xs; simp
  | succ n ih =>
    cases reply : read x with
    | some a => have eq : [a] = xs := by simpa [collect,reply] using ok
                simp [← eq]
    | none =>
      obtain ⟨cs,rs,_,_,nonempty,paired,rfl⟩ := children reply ok
      obtain ⟨child,inside⟩ := List.exists_mem_of_ne_nil cs nonempty
      obtain ⟨as,member,found⟩ := related_left paired inside
      obtain ⟨a,hit⟩ := List.exists_mem_of_ne_nil as (ih found)
      intro empty
      have mem := List.mem_flatten.mpr ⟨as,member,hit⟩
      simp [empty] at mem

private theorem fanout_le {f : X → Option (List A)} {xs : List X} {ys : List (List A)}
    (paired : List.Forall₂ (fun x as => f x = some as) xs ys)
    (live : ∀ x as, f x = some as → as ≠ []) : xs.length ≤ ys.flatten.length := by
  induction paired with
  | nil => exact le_rfl
  | @cons x as xs zs first rest ih =>
    have positive := List.length_pos_iff.mpr (live _ _ first)
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

/-- Single-path evaluation at a budget succeeds exactly for a complete
branching reply list containing one occurrence. Repeated equal answers
continue to count separately. -/
theorem singleton_iff (next : X → Option (List X)) (read : X → Option A)
    (fuel : Nat) (x : X) (a : A) :
    DeterministicSegments.answer next read fuel x = some a ↔ collect next read (fun _ => true) fuel x = some [a] := by
  induction fuel generalizing x with
  | zero => cases h : read x <;> simp [DeterministicSegments.answer,DeterministicSegments.seek,collect,h]
  | succ n ih =>
    cases h : read x with
    | some r => simp [DeterministicSegments.answer,DeterministicSegments.seek,collect,h]
    | none =>
      cases t : next x with
      | none => simp [DeterministicSegments.answer,DeterministicSegments.seek,collect,h,t]
      | some xs =>
        cases xs with
        | nil => simp [DeterministicSegments.answer,DeterministicSegments.seek,collect,h,t]
        | cons y ys =>
          cases ys with
          | nil =>
            have cheaper : DeterministicSegments.answer next read (n+1) x = DeterministicSegments.answer next read n y := by
              unfold DeterministicSegments.answer
              rw [DeterministicSegments.seek]
              cases Det : DeterministicSegments.seek next read n y <;> simp [h,t,Det]
            rw [cheaper,ih]
            rw [collect,h]
            cases hit : collect next read (fun _ => true) n y <;> simp [t,hit,bind,Option.bind,pure]
          | cons z zs =>
            have no : DeterministicSegments.answer next read (n+1) x = none := by
              simp [DeterministicSegments.answer,DeterministicSegments.seek,h,t]
            rw [no]
            constructor
            · intro falseEq; contradiction
            · intro got
              obtain ⟨cs,rs,_,table,_,paired,exactList⟩ := children h got
              obtain rfl := Option.some.inj (table.symm.trans t)
              have le := fanout_le paired (fun _ _ result => replies_nonempty result)
              rw [exactList] at le
              simp at le

end Mettapedia.GSLT.Compilation.FiniteServiceReplies
