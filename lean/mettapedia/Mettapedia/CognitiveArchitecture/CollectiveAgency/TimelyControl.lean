module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.TeamInformation

/-!
# Where must a fresh decision be made?

A round transmits along one directed edge or retains a local value.
A circuit may combine all incident messages; its ports may carry
different types. There is no bandwidth, memory or computation limit.
The exact bound is therefore about information flow, not running time
in an implementation. The wiring and policies may all be planned
centrally before the fresh observations arrive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.TimelyControl

open Mettapedia.Cybernetics

variable {I : Type} (edge : I → I → Prop) (input : I → Type)

/-- A node can always retain its own previous message. -/
abbrev Incoming (i : I) := { j : I // j = i ∨ edge j i }

def reaches : ℕ → I → I → Prop
  | 0, j, i => j = i
  | d + 1, j, i => ∃ k : Incoming edge i, reaches d j k.val

/-- A decision may use raw local input or arbitrarily encoded
    messages from the preceding round. -/
inductive Circuit : ℕ → I → Type → Type 1 where
  | localRead {i A} (read : input i → A) : Circuit 0 i A
  | gather {d i A} {B : Incoming edge i → Type}
      (previous : ∀ j, Circuit d j.val (B j))
      (combine : (∀ j, B j) → A) : Circuit (d+1) i A

abbrev World := ∀ j, input j

variable {edge input} {d : ℕ} {i j : I} {A : Type}

def Circuit.run : {d : ℕ} → {i : I} → {A : Type} →
    Circuit edge input d i A → World input → A
  | _, _, _, .localRead f, x => f (x _)
  | _, _, _, .gather previous combine, x => combine fun j => (previous j).run x

def respects (edge : I → I → Prop) (d : ℕ) (i : I) (f : World input → A) :=
  ∀ x y, (∀ j, reaches edge d j i → x j = y j) → f x = f y

theorem Circuit.locality (p : Circuit edge input d i A) : respects edge d i p.run := by
  induction p with
  | @localRead i _ f =>
    exact fun x y e => congrArg f (e i rfl)
  | gather _ combine ih =>
    intro x y e
    exact congrArg combine (funext fun k => ih k x y (fun j h => e j ⟨k,h⟩))

/-- The uncompressed transcript sent by a flooding implementation.
    A datum reaching the same destination over two routes can occur twice. -/
def Inbox (edge : I → I → Prop) (input : I → Type) : ℕ → I → Type
  | 0, i => input i
  | d + 1, i => ∀ j : Incoming edge i, Inbox edge input d j.val

def flood (edge : I → I → Prop) (input : I → Type) :
    (d : ℕ) → (i : I) → Circuit edge input d i (Inbox edge input d i)
  | 0, _ => .localRead id
  | d + 1, i => .gather (B := fun j : Incoming edge i => Inbox edge input d j.val)
    (fun j => flood edge input d j.val) id

theorem flood_iff (x y : World input) :
    (flood edge input d i).run x = (flood edge input d i).run y ↔
      ∀ j, reaches edge d j i → x j = y j := by
  refine ⟨?_,(flood edge input d i).locality x y⟩
  induction d generalizing i with
  | zero =>
    intro h j hj
    change j = i at hj
    subst j
    exact h
  | succ d ih =>
    intro h j hj
    obtain ⟨k,path⟩ := hj
    apply ih (i := k.val) _ j path
    change (fun u : Incoming edge i => (flood edge input d u.val).run x) =
          (fun u : Incoming edge i => (flood edge input d u.val).run y) at h
    exact congrFun h k

def Circuit.map {B : Type} (f : A → B) :
    Circuit edge input d i A → Circuit edge input d i B
  | .localRead read => .localRead (f ∘ read)
  | .gather previous combine => .gather previous (f ∘ combine)

theorem Circuit.run_map {B : Type} (f : A → B) (p : Circuit edge input d i A) (x : World input) :
    (p.map f).run x = f (p.run x) := by cases p <;> rfl

def computes (edge : I → I → Prop) (d : ℕ) (i : I) (f : World input → A) :=
  ∃ p : Circuit edge input d i A, ∀ x, p.run x = f x

/-- Characterization for arbitrary deterministic output functions.
    The circuit realizing an abstract function need not be computable. -/
theorem computes_iff [Nonempty (World input)] (f : World input → A) :
    computes edge d i f ↔ respects edge d i f := by
  constructor
  · rintro ⟨p,h⟩ x y eq
    rw [← h, ← h]
    exact p.locality x y eq
  intro stable
  let send := flood edge input d i
  refine ⟨send.map (f ∘ Function.invFun send.run), fun x => ?_⟩
  rw [Circuit.run_map,Function.comp_apply]
  exact stable _ _ ((flood_iff ..).mp (Function.invFun_eq ⟨x,rfl⟩))

/-- A fixed route can transport the returned value without recomputing
    it. This is separate from knowing its type or seeing the destination. -/
theorem forward [Nonempty (World input)] {e : ℕ} (link : reaches edge e j i)
    (p : Circuit edge input d j A) :
    ∃ q : Circuit edge input (d + e) i A, ∀ x, q.run x = p.run x := by
  classical
  induction e generalizing i with
  | zero =>
    change j = i at link
    subst i
    exact ⟨p,fun _ => rfl⟩
  | succ e ih =>
    obtain ⟨k,path⟩ := link
    obtain ⟨q,ok⟩ := ih path
    let dummy := p.run (Classical.arbitrary (World input))
    let previous : (a : Incoming edge i) → Circuit edge input (d + e) a.val A :=
      fun a => (flood edge input (d + e) a.val).map fun _ => dummy
    refine ⟨.gather (B := fun _ => A) (Function.update previous k q)
      (fun v => v k), ?_⟩
    intro x
    change (Function.update previous k q k).run x = _
    rw [Function.update_self]
    exact ok x

def centered (edge : I → I → Prop) (centers : Set I) (d : ℕ)
    (f : I → World input → A) :=
  ∀ i, ∃ c ∈ centers, ∃ t ≤ d, computes edge t c (f i) ∧ reaches edge (d-t) c i

theorem delivers [Nonempty (World input)] {centers : Set I}
    {f : I → World input → A} (plan : centered edge centers d f) (i : I) :
    computes edge d i (f i) := by
  obtain ⟨_,_,t,le,⟨p,ok⟩,link⟩ := plan i
  obtain ⟨q,eq⟩ := forward link p
  have delivered : computes edge (t + (d-t)) i (f i) := ⟨q,fun x => (eq x).trans (ok x)⟩
  rwa [Nat.add_sub_of_le le] at delivered

/-- A requested value is completely fresh: the two worlds differing only
    there are both permitted. A predictor cannot substitute for its arrival. -/
theorem fresh [Nontrivial A] (source : I) :
    computes (input := fun _ => A) edge d i (fun x => x source) ↔ reaches edge d source i := by
  classical
  have inhabited : Nonempty (World (fun _ : I => A)) :=
    ⟨fun _ => Classical.arbitrary A⟩
  rw [computes_iff]
  constructor
  · intro respect
    by_contra tooLate
    obtain ⟨a,b,ne⟩ := exists_pair_ne A
    have eq := respect (fun _ => a) (fun j => if j = source then b else a) (by
      intro j early
      have diff : j ≠ source := fun e => tooLate (e ▸ early)
      simp [diff])
    exact ne (by simpa using eq)
  exact fun path _ _ same => same _ path

def roundTrip (edge : I → I → Prop) (d : ℕ) (site hub : I) :=
  ∃ t ≤ d, reaches edge t site hub ∧ reaches edge (d-t) hub site

/-- Exact location constraint: selection of one designated decision
    point per site, with an executable message to the site, is possible
    precisely under round-trip coverage. -/
theorem coverage [Nontrivial A] (centers : Set I) :
    centered (input := fun _ => A) edge centers d (fun i x => x i) ↔
      ∀ i, ∃ c ∈ centers, roundTrip edge d i c := by
  unfold centered roundTrip
  simp only [fresh]

theorem retain (i : I) (d : ℕ) : reaches edge d i i := by
  induction d with
  | zero => rfl
  | succ _ h => exact ⟨⟨i,.inl rfl⟩,h⟩

theorem everyone [Nontrivial A] :
    centered (input := fun _ => A) edge Set.univ d (fun i x => x i) :=
  (coverage _).mpr fun i => ⟨i,Set.mem_univ _,0,Nat.zero_le _,rfl,retain i d⟩

theorem one_round (i j : I) : roundTrip edge 1 i j ↔ i = j := by
  constructor
  · rintro ⟨t,le,toCenter,back⟩
    interval_cases t
    · exact toCenter
    exact Eq.symm back
  rintro rfl
  exact ⟨0,by decide,rfl,retain _ 1⟩

theorem all_sites [Nontrivial A] (centers : Set I) :
    centered (input := fun _ => A) edge centers 1 (fun i x => x i) ↔ centers = Set.univ := by
  rw [coverage]
  simp only [one_round]
  exact ⟨fun h => Set.eq_univ_of_forall (fun i => by obtain ⟨_,m,rfl⟩ := h i; exact m),
    by rintro rfl i; exact ⟨i,Set.mem_univ _,rfl⟩⟩

/-- A single timely hub is a positive control for centralization. -/
theorem hub [Nontrivial A] (c : I) (into : ∀ i, i = c ∨ edge i c) (out : ∀ i, c = i ∨ edge c i) :
    centered (input := fun _ => A) edge {c} 2 (fun i x => x i) := by
  apply (coverage _).mpr
  intro i
  exact ⟨c,rfl,1,by decide,⟨⟨i,into i⟩,rfl⟩,⟨⟨c,out i⟩,rfl⟩⟩

namespace Rooms

def adjacent (i j : Bool) := i ≠ j

theorem deadline :
    ¬ centered (input := fun _ => Fin 3) adjacent {false} 1 (fun i x => x i) ∧
    centered (input := fun _ => Fin 3) adjacent Set.univ 1 (fun i x => x i) ∧
    centered (input := fun _ => Fin 3) adjacent {false} 2 (fun i x => x i) := by
  refine ⟨?_,everyone,hub _ (fun _ => eq_or_ne ..) (fun _ => eq_or_ne ..)⟩
  intro plan
  have wrong : true ∈ ({false} : Set Bool) := (all_sites _).mp plan ▸ Set.mem_univ _
  cases wrong

def parity (x : World (fun _ : Bool => Bool)) := xor (x false) (x true)

theorem local_does_not_suffice : ¬ computes adjacent 0 false parity ∧ computes adjacent 1 false parity := by
  constructor
  · intro p
    have forced := (computes_iff _).mp p (fun _ => false) id (by
      intro j path
      change j = false at path
      exact path.symm)
    cases forced
  apply (computes_iff _).mpr
  intro x y knows
  have eq : x = y := funext fun j => knows _ ⟨⟨j,eq_or_ne ..⟩,rfl⟩
  rw [eq]

end Rooms

section Contracts

open TeamInformation

variable {H : Type*} (views : ∀ j, Observer H (input j)) (good : H → A → Prop)

def observeAt (h : H) : World input := fun j => (views j).observe h

/-- The available histories may now be correlated and several
    actions may be acceptable at a given history. -/
def achieves (edge : I → I → Prop) (d : ℕ) (i : I) :=
  ∃ p : Circuit edge input d i A, ∀ h, good h (p.run (observeAt views h))

theorem achieves_iff [Nonempty H] :
    achieves views good edge d i ↔
      possible (pool views {j | reaches edge d j i}) good := by
  let full := flood edge input d i
  let raw := fun h => full.run (observeAt views h)
  let summary := pool views {j | reaches edge d j i}
  constructor
  · rintro ⟨p,ok⟩
    refine ⟨fun v => p.run (observeAt views (Function.invFun summary.observe v.val)),fun h => ?_⟩
    have same := p.locality (observeAt views (Function.invFun summary.observe (summary.observe h)))
      (observeAt views h) ((pooled_eq views {j | reaches edge d j i} _ h).mp
        (Function.invFun_eq ⟨h,rfl⟩))
    change good h (p.run (observeAt views (Function.invFun summary.observe (summary.observe h))))
    rw [same]
    exact ok h
  rintro ⟨policy,safe⟩
  let output := fun t => policy (summary.toVariety (Function.invFun raw t))
  refine ⟨full.map output,fun h => ?_⟩
  rw [Circuit.run_map]
  have sends : raw (Function.invFun raw (raw h)) = raw h := Function.invFun_eq ⟨h,rfl⟩
  have equal : summary.toVariety (Function.invFun raw (raw h)) = summary.toVariety h :=
    Subtype.ext ((pooled_eq ..).mpr ((flood_iff ..).mp sends))
  change good h (policy (summary.toVariety (Function.invFun raw (raw h))))
  rw [equal]
  exact safe h

theorem conflict_test [Nonempty H] :
    achieves views good edge d i ↔
    ∀ c, conflict good c → ∃ j, reaches edge d j i ∧ distinguishes views c j :=
  (achieves_iff views good).trans (pooling_iff ..)

end Contracts

end Mettapedia.CognitiveArchitecture.CollectiveAgency.TimelyControl
