module

public import Mettapedia.Languages.MeTTa.Relay.RequestPaths
public import Mettapedia.GSLT.Causality.OrderedRequests

/-!
# Realizing a typed request program by atomic resource firings

The source reaches a return by a sequence of typed interactions.
Each answer can require a read or a consumption. Only the complete
path publishes. The observation includes the result, the transcript,
and the exact remaining resources, but not a physical copy number.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths

open Handler Mettapedia.GSLT.Causality.ResourceInteraction

variable {Q A X : Type} {R : Q → Type}

abbrev Use (R : Q → Type) (X : Type) := (q : Q) → R q → Request X

variable (menu : Menu R) (use : Use R X)

variable (offer : (q : Q) → R q → Prop)

inductive Perform : Program Q R A → Multiset X → Row R A → Multiset X → Prop
  | done (a : A) (M) : Perform (.ret a) M ([],a) M
  | left {p q M u N} : Perform p M u N → Perform (.choose p q) M u N
  | right {p q M u N} : Perform q M u N → Perform (.choose p q) M u N
  | ask {q : Q} {k : R q → Program Q R A} {M U u N} (r : R q) :
      offer q r → Request.Step (use q r) M U → Perform (k r) U u N →
      Perform (.ask q k) M (record q r u) N

abbrev Journey : Program Q R A → Multiset X → Row R A → Multiset X → Prop :=
  Perform use (fun q r => r ∈ menu q)

def requests (ts : List (Sigma R)) : List (Request X) := ts.map (fun v => use v.1 v.2)

theorem catalogued {p : Program Q R A} {M N : Multiset X} {u : Row R A}
    (j : Journey menu use p M u N) :
    u ∈ table menu p ∧ Request.Runs (requests use u.1) M N := by
  induction j with
  | done a M => exact ⟨List.mem_singleton_self _,rfl⟩
  | left _ ih => exact ⟨List.mem_append_left _ ih.1,ih.2⟩
  | right _ ih => exact ⟨List.mem_append_right _ ih.1,ih.2⟩
  | ask r allowed step _ ih =>
    rw [table,List.mem_flatMap,record,requests,List.map_cons,Request.Runs]
    exact ⟨⟨r,allowed,List.mem_map.mpr ⟨_,ih.1,rfl⟩⟩,_,step,ih.2⟩

theorem journey_iff (p : Program Q R A) (M : Multiset X) (u : Row R A) (N : Multiset X) :
    Journey menu use p M u N ↔ u ∈ table menu p ∧ Request.Runs (requests use u.1) M N := by
  refine ⟨catalogued menu use,?_⟩
  induction p generalizing M u with
  | ret a =>
    rintro ⟨eq,h⟩
    obtain rfl := List.mem_singleton.mp eq
    change N = M at h
    exact h.symm ▸ Perform.done a M
  | fail => simp [table]
  | choose p q ip iq =>
    rintro ⟨member,run⟩
    rcases List.mem_append.mp member with l|r
    · exact .left (ip _ _ ⟨l,run⟩)
    · exact .right (iq _ _ ⟨r,run⟩)
  | ask q k ih =>
    rintro ⟨member,run⟩
    obtain ⟨r,allowed,inRow⟩ := List.mem_flatMap.mp member
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp inRow
    obtain ⟨U,step,more⟩ := run
    exact .ask r allowed step (ih _ _ _ ⟨h,more⟩)

variable [DecidableEq X] {J : Type} (clients : J → Program Q R A)
  (ready : J → X) (send : J → ℕ → A → X)

abbrev Slot (j : J) := Fin (table menu (clients j)).length

section

variable {F : J → Type} (route : (j : J) → F j → Row R A) (emit : (j : J) → F j → A → X)

def demand (j : J) (i : F j) : WaveDemand X :=
  Request.compile (requests use (route j i).1)

def machine : System X where
  Site := J
  Instance := F
  consume := fun {j} i => {ready j} + (demand use route j i).consume
  read := fun {j} i => (demand use route j i).read
  produce := fun {j} i => {emit j i (route j i).2}

theorem machine_iff (j : J) (i : F j) (M N : Multiset X) :
    let S := machine use ready route emit
    (S.Enables M (site := j) i ∧ N = S.fire M (site := j) i) ↔
      ∃ U V, M = {ready j} + U ∧ Request.Runs (requests use (route j i).1) U V ∧
        N = {emit j i (route j i).2} + V := by
  intro S
  rw [← System.endpoints_iff S ⟨j,i⟩]
  constructor
  · rintro ⟨f,rfl,rfl⟩
    let need := demand use route j i
    refine ⟨need.consume+need.read+f,need.read+f,?_,?_,?_⟩
    · simp [S,System.endpoints,machine,need,add_assoc]
    · rw [← Request.compile_iff]
      exact ⟨f,rfl,rfl⟩
    · simp [S,System.endpoints,machine,need]
  · rintro ⟨U,V,rfl,good,rfl⟩
    obtain ⟨f,rfl,rfl⟩ := (Request.compile_iff _ _ _).mpr good
    exact ⟨f,by simp [S,System.endpoints,machine,demand,Request.span,add_assoc],
      by simp [S,System.endpoints,machine,demand,Request.span]⟩

end

def live : System X :=
  machine use ready (F := Slot menu clients)
    (fun j i => (table menu (clients j)).get i) (fun j i => send j i.val)

omit [DecidableEq X] in
def Publishes (j : J) (i : Slot menu clients j) (M N : Multiset X) :=
  ∃ U V, M = {ready j} + U ∧
    Journey menu use (clients j) U ((table menu (clients j)).get i) V ∧
    N = {send j i.val ((table menu (clients j)).get i).2} + V

theorem instance_iff (j : J) (i : Slot menu clients j) (M N : Multiset X) :
    let S := live menu use clients ready send
    (S.Enables M (site := j) i ∧ N = S.fire M (site := j) i) ↔
      Publishes menu use clients ready send j i M N := by
  intro S
  refine (machine_iff use ready (F := Slot menu clients)
    (fun j i => (table menu (clients j)).get i) (fun j i => send j i.val)
    j i M N).trans ?_
  simp only [Publishes,journey_iff,List.get_mem,true_and]

theorem firing_iff (M N : Multiset X) :
    (live menu use clients ready send).theory.rewrites M N ↔
      ∃ (j : J) (i : Slot menu clients j), Publishes menu use clients ready send j i M N :=
  exists_congr fun j => exists_congr fun i => instance_iff menu use clients ready send j i M N

theorem no_invention {M N : Multiset X} {P : A → Type}
    (law : ∀ j, AllResults.Reasons P (clients j))
    (step : (live menu use clients ready send).theory.rewrites M N) :
    ∃ (j : J) (i : ℕ) (u : Row R A) (U V : Multiset X),
      M = {ready j} + U ∧ Journey menu use (clients j) U u V ∧
      Nonempty (P u.2) ∧ N = {send j i u.2} + V := by
  obtain ⟨j,i,U,V,m,ok,n⟩ := (firing_iff menu use clients ready send M N).mp step
  exact ⟨j,i.val,_,U,V,m,ok,⟨reasonAt menu (clients j) (law j) i⟩,n⟩

theorem realizes {j : J} {U V : Multiset X} {u : Row R A}
    (ok : Journey menu use (clients j) U u V) :
    ∃ i : ℕ, (live menu use clients ready send).theory.rewrites
      ({ready j} + U) ({send j i u.2} + V) := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp (catalogued menu use ok).1
  refine ⟨i.val,(firing_iff _ _ _ _ _ _ _).mpr ⟨j,i,U,V,rfl,?_,?_⟩⟩
  · rw [e]; exact ok
  · rw [e]; rfl

/-- The selected branch and every menu position are still recoverable
at the rule-instance observation, even if the answer erases the index. -/
theorem occurrence_iff (j : J) (i : Slot menu clients j) (M N : Multiset X) :
    let S := live menu use clients ready send
    let u := row menu (visitAt menu (clients j) i)
    (S.Enables M (site := j) i ∧ N = S.fire M (site := j) i) ↔
      ∃ U V, M = {ready j} + U ∧
        Request.Runs (requests use u.1) U V ∧ N = {send j i.val u.2} + V := by
  dsimp only
  refine (instance_iff menu use clients ready send j i M N).trans ?_
  simp only [at_iff,Publishes,journey_iff,List.get_mem,true_and]

end Mettapedia.Languages.MeTTa.Relay.RequestPaths
