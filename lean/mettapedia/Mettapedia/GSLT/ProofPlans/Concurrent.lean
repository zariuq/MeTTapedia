module

public import Mettapedia.GSLT.ProofPlans.Plan

/-!
# Concurrent refinement of open proofs

A contributor may solve any set of *positions*. The remaining interface
retains its indices until the last discharge. This makes edits independent
of a changing display order. A common instantiation indexes the entire
interface, so that solutions from different fibres cannot be spliced.

An alternative proof of an occupied position is a competing edit. Retain
both branches and choose explicitly. No equality test on proofs is required
to combine disjoint edits.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.ProofPlans

open Mettapedia.GSLT.LanguageDef

universe u v w z

/-- A partial section, used both for shared parameters and for evidence. -/
abbrev Draft {I : Type u} (A : I → Type v) := (i : I) → Option (A i)

namespace Draft
variable {I : Type u} {A : I → Type v} (a b c : Draft A)

def Extends : Prop := ∀ i value, b i = some value → a i = some value

def Agree : Prop := ∀ i x y, a i = some x → b i = some y → x = y

def overlay : Draft A := fun i => (a i).or (b i)

/-- A conflict is exactly an obstruction to extending both edits. -/
theorem joint_iff : (∃ d : Draft A, d.Extends a ∧ d.Extends b) ↔ a.Agree b := by
  constructor
  · rintro ⟨d, left, right⟩ i x y hx hy
    exact Option.some.inj ((left i x hx).symm.trans (right i y hy))
  · intro h
    refine ⟨a.overlay b, fun i x hx => ?_, fun i y hy => ?_⟩
    · simp [overlay, hx]
    · cases e : a i with
      | none => simp [overlay, e, hy]
      | some x => simp [overlay, e, h i x y e hy]

theorem extends_overlay : (c.Extends a ∧ c.Extends b) → c.Extends (a.overlay b) := by
  rintro ⟨ha,hb⟩ i x hx
  unfold overlay at hx
  cases h : a i with
  | none => exact hb i x (by simpa [h] using hx)
  | some y =>
    obtain rfl : y = x := by simpa [h] using hx
    exact ha i y h

theorem overlay_comm_iff : a.overlay b = b.overlay a ↔ a.Agree b := by
  constructor
  · intro h i x y hx hy
    simpa [overlay, hx, hy] using congrFun h i
  · intro h
    funext i
    cases ha : a i with
    | none => simp [overlay, ha]
    | some x =>
      cases hb : b i with
      | none => simp [overlay, hb]
      | some y => simp [overlay, ha, hb, h i x y ha hb]

theorem overlay_assoc : (a.overlay b).overlay c = a.overlay (b.overlay c) := by
  funext i
  cases h : a i <;> simp [overlay, h]

def Fits (s : ∀ i, A i) : Prop := ∀ i x, a i = some x → s i = x

theorem fits_overlay (h : a.Agree b) (s : ∀ i, A i) :
    (a.overlay b).Fits s ↔ a.Fits s ∧ b.Fits s := by
  constructor
  · intro ok
    constructor
    · exact fun i x hx => ok i x (by simp [overlay, hx])
    · rw [(overlay_comm_iff a b).mpr h] at ok
      exact fun i x hx => ok i x (by simp [overlay, hx])
  · rintro ⟨ha,hb⟩ i x hx
    exact Option.some.inj (extends_overlay a b (fun j => some (s j))
      ⟨fun j v hv => congrArg some (ha j v hv), fun j v hv => congrArg some (hb j v hv)⟩
      i x hx)

/-- Every patch in a finite family must agree on each overlap. -/
def combine (parts : List (Draft A)) : Draft A :=
  parts.foldr overlay (fun _ => none)

theorem fits_combine {parts : List (Draft A)} (ok : parts.Pairwise Agree) (s : ∀ i, A i) :
    (combine parts).Fits s ↔ ∀ d ∈ parts, Fits d s := by
  induction parts with
  | nil => simp [combine, Fits]
  | cons d ds ih =>
    obtain ⟨h, rest⟩ := List.pairwise_cons.mp ok
    have common : d.Agree (combine ds) := by
      clear ih rest ok
      induction ds with
      | nil => simp [Agree, combine]
      | cons e es step =>
        intro i x y hx hy
        change ((e i).or (combine es i)) = some y at hy
        cases he : e i with
        | none =>
          exact step (fun t ht => h t (by simp [ht])) i x y hx (by simpa [he] using hy)
        | some z =>
          obtain rfl : z = y := by simpa [he] using hy
          exact h e (by simp) i x z hx he
    change (d.overlay (combine ds)).Fits s ↔ _
    rw [fits_overlay _ _ common, ih rest, List.forall_mem_cons]

end Draft

namespace Concurrent

variable {S : Type u} {C : MultiSortedClone.{u,v} S} {g : S}

abbrev Edits (p : Plan C g) := Draft (fun i => C.Hom [] (p.obligations.get i))

/-- Keep the original numbering. Closed answers may be weakened to any context. -/
def splice (p : Plan C g) (a : Edits p) : C.Environment p.obligations p.obligations :=
  fun i => match a i with
    | none => C.project i
    | some proof => C.substitute proof noPremises

theorem splice_twice (p : Plan C g) (a b : Edits p) (i : Fin p.obligations.length) :
    C.substitute (splice p a i) (splice p b) = splice p (a.overlay b) i := by
  cases ha : a i with
  | none =>
    rw [show splice p a i = C.project i by simp [splice,ha]]
    exact (C.substitute_project (splice p b) i).trans (by simp [splice, Draft.overlay, ha])
  | some x =>
    simp only [splice, ha, Draft.overlay, Option.or]
    exact (C.substitute_assoc x noPremises (splice p b)).trans
      (congrArg (C.substitute x) (funext fun j => Fin.elim0 j))

theorem apply_both (p : Plan C g) (a b : Edits p) :
    (p.refine (splice p a)).refine (splice p b) = p.refine (splice p (a.overlay b)) := by
  exact congrArg (fun body => Plan.mk p.obligations body)
    ((C.substitute_assoc p.body (splice p a) (splice p b)).trans
      (congrArg (C.substitute p.body) (funext (splice_twice p a b))))

theorem order_independent (p : Plan C g) (a b : Edits p) (ok : a.Agree b) :
    (p.refine (splice p a)).refine (splice p b) =
      (p.refine (splice p b)).refine (splice p a) := by
  rw [apply_both, apply_both, (Draft.overlay_comm_iff a b).mpr ok]

/-- Every residual completion agreeing with the contributors reconstructs
the identical proof term by immediate or staged substitution. -/
theorem discharge (p : Plan C g) (a : Edits p) (e : C.Environment [] p.obligations)
    (ok : a.Fits e) :
    C.substitute (p.refine (splice p a)).body e = C.substitute p.body e := by
  refine (C.substitute_assoc p.body (splice p a) e).trans
    (congrArg (C.substitute p.body) (funext fun i => ?_))
  cases ha : a i with
  | none =>
    rw [show splice p a i = C.project i by simp [splice,ha]]
    exact C.substitute_project e i
  | some x =>
    simp only [splice, ha]
    exact (C.substitute_assoc x noPremises e).trans
      ((congrArg (C.substitute x) (funext fun j => Fin.elim0 j)).trans
        ((C.substitute_projects x).trans (ok i x ha).symm))


/-- Every named slot has a contributor. An unused slot in a proof plan
still belongs to its interface until explicitly dropped. -/
def Covered (p : Plan C g) (parts : List (Edits p)) :=
  ∀ i, ∃ d ∈ parts, ∃ value, d i = some value

theorem combined_source {p : Plan C g} (parts : List (Edits p)) (i) (v)
    (h : Draft.combine parts i = some v) : ∃ d ∈ parts, d i = some v := by
  induction parts with
  | nil => cases h
  | cons d ds ih =>
    change (d i).or (Draft.combine ds i) = some v at h
    cases e : d i with
    | none =>
      obtain ⟨t,tin,tx⟩ := ih (by simpa [e] using h)
      exact ⟨t, List.mem_cons_of_mem _ tin, tx⟩
    | some x =>
      obtain rfl : x = v := by simpa [e] using h
      exact ⟨d, List.mem_cons_self, e⟩

theorem all_supplied (p : Plan C g) (parts : List (Edits p)) (cover : Covered p parts)
    (i) : (Draft.combine parts i).isSome := by
  obtain ⟨d,mem,v,eq⟩ := cover i
  clear cover
  induction parts with
  | nil => cases mem
  | cons t ts ih =>
    change ((t i).or (Draft.combine ts i)).isSome
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [eq]
    · cases e : t i <;> simp [ih mem]

def gather (p : Plan C g) (parts : List (Edits p)) (cover : Covered p parts) :
    C.Environment [] p.obligations :=
  fun i => (Draft.combine parts i).get (all_supplied p parts cover i)

theorem gather_fits (p : Plan C g) (parts : List (Edits p)) (cover : Covered p parts)
    (ok : parts.Pairwise Draft.Agree) :
    ∀ d ∈ parts, Draft.Fits d (gather p parts cover) := by
  apply (Draft.fits_combine ok _).mp
  intro i x hx
  exact Option.some.inj ((Option.some_get (all_supplied p parts cover i)).trans hx)

private theorem pairwise_of_mem {T : Type*} {R : T → T → Prop} {ts : List T}
    (h : ∀ a ∈ ts, ∀ b ∈ ts, R a b) : ts.Pairwise R := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    exact .cons (fun x mem => h t List.mem_cons_self x (List.mem_cons_of_mem _ mem))
      (ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- The decision is exact, including an incompatibility at an unused
occurrence. A full assembly is determined by the contributors alone. -/
theorem unique_assembly (p : Plan C g) (parts : List (Edits p)) (cover : Covered p parts) :
    (∃! e : C.Environment [] p.obligations, ∀ d ∈ parts, Draft.Fits d e) ↔
      parts.Pairwise Draft.Agree := by
  constructor
  · rintro ⟨e, fits, _⟩
    exact pairwise_of_mem fun a ha b hb i x y hx hy =>
      (fits a ha i x hx).symm.trans (fits b hb i y hy)
  · intro ok
    have h := gather_fits p parts cover ok
    refine ⟨_, h, fun e he => funext fun i => ?_⟩
    obtain ⟨d,mem,v,eq⟩ := cover i
    exact (he d mem i v eq).trans (h d mem i v eq).symm

/-- A shared parameter assignment selects a whole telescope. Each edit
also prescribes a partial assignment. An assignment can change the number
of obligations as well as their types. -/
structure Contribution {I : Type w} {A : I → Type z} (plans : (∀ i, A i) → Plan C g) where
  required : Draft A
  supply : ∀ s, Edits (plans s)

variable {I : Type w} {A : I → Type z} (plans : (∀ i, A i) → Plan C g)
  (team : List (Contribution plans))

def offers (s : ∀ i, A i) := team.map (fun d => d.supply s)

/-- One common assignment must pass *all* constraints before discharge.
The theorem neither guesses the assignment nor assumes solutions to
arbitrary constraints can be decided. -/
theorem reconcile_iff (s : ∀ i, A i) (full : Covered (plans s) (offers plans team s)) :
    (∃ e : C.Environment [] (plans s).obligations,
      ∀ d ∈ team, d.required.Fits s ∧ (d.supply s).Fits e) ↔
    (∀ d ∈ team, d.required.Fits s) ∧ (offers plans team s).Pairwise Draft.Agree := by
  constructor
  · rintro ⟨e, fits⟩
    refine ⟨fun d member => (fits d member).1, ?_⟩
    apply pairwise_of_mem
    intro a ha b hb i x y hx hy
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    exact ((fits d hd).2 i x hx).symm.trans ((fits f hf).2 i y hy)
  · rintro ⟨constraints, ok⟩
    exact ⟨gather _ _ full, fun d mem => ⟨constraints d mem,
      gather_fits _ _ full ok _ (List.mem_map.mpr ⟨d,mem,rfl⟩)⟩⟩

theorem reconcile_sound (s : ∀ i, A i) (full : Covered (plans s) (offers plans team s))
    (ok : (offers plans team s).Pairwise Draft.Agree)
    (required : ∀ d ∈ team, d.required.Fits s) :
    ∃ proof ∈ completions C (plans s), ∀ d ∈ team, d.required.Fits s ∧
      C.substitute ((plans s).refine (splice (plans s) (d.supply s))).body
        (gather _ _ full) = proof := by
  exact ⟨_, substitute_mem_completions _ (gather _ _ full), fun d mem =>
    ⟨required d mem, discharge _ _ _ (gather_fits _ _ full ok _ (List.mem_map.mpr ⟨d,mem,rfl⟩))⟩⟩


end Concurrent
end Mettapedia.GSLT.ProofPlans
