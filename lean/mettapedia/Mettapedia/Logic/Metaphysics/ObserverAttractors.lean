module

public import Mettapedia.Logic.Metaphysics.ObserverDependencies

/-!
# Can two update orders select different solutions from one start?

The comparison fixes the external input, initial vector, and finite
Boolean program at each coordinate. It compares only schedules whose
answers actually settle, with fair updates and eventually fresh reads.
The dependency relation is a permission bound rather than a requirement
to use every edge. The converse witnesses use current reads throughout.

The Boolean classification also has a version for arbitrary reply types
indexed by participant. In that case only links between types with two
distinguishable replies matter. The guarantee that every execution settles
is strictly stronger than agreement between settled executions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback.Schedule.Attractors

open DecisionTree Presentations

def between (r : ℕ → ℕ → Prop) (j i : ℕ) := r j i ∧ j ≠ i

def isolated (r : ℕ → ℕ → Prop) := ∀ i, r i i → ∀ j, r j i → j = i

def settles (s : Schedule) (N : Tests) (x seed y : Stream) :=
  s.Fair ∧ s.Fresh ∧ Tends (s.run N x seed) y

def unambiguous (r : ℕ → ℕ → Prop) :=
  ∀ N, Respects r N → ∀ x seed y z s t,
    settles s N x seed y → settles t N x seed z → y = z

variable {N : Tests} {x seed y z : Stream} {r : ℕ → ℕ → Prop} {s t : Schedule}

theorem settles.solves (h : settles s N x seed y) : Solves N x y :=
  s.limit_solves h.1 h.2.1 h.2.2

namespace Families

universe u

variable {A : ℕ → Type u}

abbrev State (A : ℕ → Type u) := ∀ i, A i

/-- Only cells with a distinguishable pair of replies can transmit
a distinction. Timing and the fact of receiving a message are not
observed by the rules here. -/
def effective (A : ℕ → Type u) (r : ℕ → ℕ → Prop) (j i : ℕ) :=
  r j i ∧ Nontrivial (A j) ∧ Nontrivial (A i)

def respects (r : ℕ → ℕ → Prop) (F : State A → State A) :=
  ∀ y z i, (∀ j, r j i → y j = z j) → F y i = F z i

def localReads (F : State A → State A) :=
  ∀ y i, ∃ d : ℕ, ∀ v, (∀ j < d, v j = y j) → F v i = F y i

def reaches (F : State A → State A) (a b : State A) :=
  ∃ (s : Schedule) (h : ℕ → State A),
    s.Fair ∧ s.Fresh ∧ h 0 = a ∧ s.Follows F h ∧ Tends h b

def uniqueFrom (a : State A) (r : ℕ → ℕ → Prop) :=
  ∀ F : State A → State A, localReads F → respects r F →
    ∀ b c, reaches F a b → reaches F a c → b = c

variable {F : State A → State A} {a b c : State A}

theorem reaches.fixed (h : reaches F a b) (fin : localReads F) : F b = b := by
  obtain ⟨p,_,fair,fresh,_,moves,settled⟩ := h
  exact p.limit_fixed fair fresh moves settled (fin b)

theorem respects.effective_edges (ok : respects r F) : respects (effective A r) F := by
  intro v w i same
  by_contra changed
  apply changed
  apply ok
  intro j e
  by_contra diff
  exact diff (same j ⟨e,⟨v j,w j,diff⟩,⟨F v i,F w i,changed⟩⟩)

theorem reaches.orbit (h : reaches F a b) (i : ℕ) {f : A i → A i}
    (unary : ∀ v, F v i = f (v i)) : ∃ n : ℕ, f^[n] (a i) = b i := by
  obtain ⟨p,v,_,_,start,moves,settled⟩ := h
  have invariant (n : ℕ) : ∃ m : ℕ, f^[m] (a i) = v n i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact ⟨0,congrFun start.symm i⟩
      | succ n =>
        rw [moves]
        split
        · obtain ⟨m,hm⟩ := ih _ (p.read n i i).isLt
          exact ⟨m+1,by rw [Function.iterate_succ_apply',hm,unary]⟩
        exact ih n (by omega)
  obtain ⟨n,done⟩ := settled i
  exact (done n le_rfl) ▸ invariant n

/-- An orbit of a deterministic function contains at most one fixed
point. This works even for an infinite reply type. -/
theorem orbit_unique {X : Type u} {a b c : X} {f : X → X}
    (bFix : f b = b) (cFix : f c = c)
    (bReach : ∃ n : ℕ, f^[n] a = b) (cReach : ∃ m : ℕ, f^[m] a = c) : b = c := by
  obtain ⟨n,h⟩ := bReach
  obtain ⟨m,g⟩ := cReach
  have one : f^[m+n] a = b := by
    rw [Function.iterate_add_apply,h]
    exact Function.iterate_fixed bFix _
  have two : f^[m+n] a = c := by
    rw [Nat.add_comm,Function.iterate_add_apply,g]
    exact Function.iterate_fixed cFix _
  exact one.symm.trans two

theorem sufficient (start : State A) (wf : WellFounded (between (effective A r)))
    (iso : isolated (effective A r)) : uniqueFrom start r := by
  intro T fin valid y z hy hz
  have ok := valid.effective_edges
  have yFix := hy.fixed fin
  have zFix := hz.fixed fin
  funext i
  induction i using wf.induction with
  | h i earlier =>
    by_cases loop : effective A r i i
    · let f : A i → A i := fun bit => T (Function.update start i bit) i
      have unary : ∀ v, T v i = f (v i) := by
        intro v
        apply ok
        intro j e
        rw [iso i loop j e,Function.update_self]
      exact orbit_unique ((unary y).symm.trans (congrFun yFix i))
        ((unary z).symm.trans (congrFun zFix i)) (hy.orbit i unary) (hz.orbit i unary)
    refine (congrFun yFix i).symm.trans ((ok y z i ?_).trans (congrFun zFix i))
    intro j e
    exact earlier j ⟨e,by rintro rfl; exact loop e⟩

theorem bool_reaches (h : settles s N x seed y) :
    reaches (A := fun _ => Bool) (update N x) seed y :=
  ⟨s,s.run N x seed,h.1,h.2.1,s.run_zero ..,s.follows_run N x seed,h.2.2⟩

end Families

theorem agree (wf : WellFounded (between r)) (self : isolated r) :
    unambiguous r := by
  intro T ok u init a b p q hit miss
  have full : Families.effective (fun _ => Bool) r = r := by
    funext j i
    exact propext ⟨fun h => h.1,fun e => ⟨e,inferInstance,inferInstance⟩⟩
  apply Families.sufficient (A := fun _ => Bool) (r := r) init
    (by rwa [full]) (by rwa [full]) (update T u) _ (ok u) _ _
    (Families.bool_reaches hit) (Families.bool_reaches miss)
  exact fun v i => ⟨(T i).reach,fun z eq => finite_reads i z v eq⟩

def step (mask : ℕ → Bool) (N : Tests) (x u : Stream) : Stream :=
  fun i => if mask i then update N x u i else u i

/-- After two chosen parallel rounds, update all cells forever. -/
def two (a b : ℕ → Bool) := current fun
  | 0 => a
  | 1 => b
  | _ => fun _ => true

theorem two_fair (a b : ℕ → Bool) : (two a b).Fair :=
  fun _ n => ⟨n+2,by omega,rfl⟩

theorem two_settles {a b : ℕ → Bool} (sol : Solves N x y)
    (endpoints : step b N x (step a N x seed) = y) :
    settles (two a b) N x seed y := by
  refine ⟨two_fair _ _,current_fresh _,?_⟩
  have done (n : ℕ) (le : 2 ≤ n) : (two a b).run N x seed n = y := by
    induction n, le using Nat.le_induction with
    | base =>
      have first : (two a b).run N x seed 1 = step a N x seed := by
        funext i
        rw [two,current_round,run_zero]
        rfl
      funext i
      unfold two at first ⊢
      rw [current_round,first]
      exact congrFun endpoints i
    | succ n le h =>
      funext i
      unfold two at h ⊢
      rw [current_round,h,show update N x y = y from sol,ite_self]
  exact fun i => ⟨2,fun n le => congrFun (done n le) i⟩

/-- A separated pair of assignments reached by two rounds from the
same start. This is stronger than existence of different abstract limits. -/
def fork (r : ℕ → ℕ → Prop) :=
  ∃ N, Respects r N ∧ ∃ init y z, y ≠ z ∧ ∀ x,
    (Solves N x y ∧ ∃ a b, step b N x (step a N x init) = y) ∧
    (Solves N x z ∧ ∃ a b, step b N x (step a N x init) = z)

theorem fork.not_unique (h : fork r) : ¬ unambiguous r := by
  obtain ⟨T,ok,u,a,b,ne,hit⟩ := h
  obtain ⟨⟨sol₁,_,_,one⟩,sol₂,_,_,other⟩ := hit (fun _ => false)
  exact fun all => ne (all T ok _ u a b _ _ (two_settles sol₁ one) (two_settles sol₂ other))

namespace Lock

/-- An open latch writes true. Once j is set, i keeps its state. -/
def system (i j k : ℕ) : DecisionTree Bool :=
  if k = i then (peer j).bind fun closed => if closed then peer i else .answer true
  else .answer true

theorem reads (i j k : ℕ) (u v : Stream) :
    update (system i j) u v k = if k = i then (if v j then v i else true) else true := by
  by_cases e : k = i
  · subst k
    unfold update reports system
    rw [ite_eq_left rfl,run_bind,peer_correct,inner_pair]
    cases v j
    · simp [DecisionTree.run]
    simp [peer_correct]
  simp [update,reports,system,e,DecisionTree.run]

theorem race {i j : ℕ} (loop : r i i) (edge : r j i) (ne : j ≠ i) : fork r := by
  let target (b : Bool) : Stream := fun k => if k = i then b else true
  let start : Stream := fun _ => false
  let T := system i j
  have ok : Respects r T := by
    intro u v w k same
    unfold T
    rw [reads,reads]
    split
    next e =>
      subst k
      rw [same _ edge, same _ loop]
    rfl
  have sol (b) (u) : Solves T u (target b) := by
    funext k
    simp [T,reads,target,ne]
  have reaches (b) (u) : ∃ a c, step c T u (step a T u start) = target b := by
    have first : step (target b) T u start = target b := by
      funext k
      by_cases e : k = i <;> cases b <;> simp [step,T,reads,start,target,e]
    refine ⟨target b,fun _ => false,?_⟩
    rw [first]
    rfl
  refine ⟨T,ok,start,target false,target true,?_,fun u =>
    ⟨⟨sol false u,reaches false u⟩,sol true u,reaches true u⟩⟩
  intro eq
  simpa [target] using congrFun eq i

end Lock

namespace Relay

/- An orbit, possibly infinite, with a colour given by parity of the
first visit. This works even when it runs into an odd cycle. -/
variable (p : ℕ → ℕ) (a : ℕ)

def onPath (i : ℕ) := ∃ n : ℕ, p^[n] a = i

open Classical in
noncomputable def index (i : ℕ) := if h : onPath p a i then Nat.find h else 0

theorem at_index {i : ℕ} (h : onPath p a i) : p^[index p a i] a = i := by
  rw [index,dite_eq_left h]
  exact Nat.find_spec h

theorem le_index {n i : ℕ} (h : p^[n] a = i) : index p a i ≤ n := by
  rw [index,dite_eq_left (show onPath p a i from ⟨n,h⟩)]
  exact Nat.find_min' _ h

theorem next_path {i : ℕ} (h : onPath p a i) : onPath p a (p i) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n+1,Function.iterate_succ_apply' ..⟩

theorem fresh_prefix {i : ℕ} (hit : onPath p a i) {k : ℕ} (le : k ≤ index p a i) :
    index p a (p^[k] a) = k := by
  let m := index p a (p^[k] a)
  have visited : onPath p a (p^[k] a) := ⟨k,rfl⟩
  have same : p^[m] a = p^[k] a := at_index p a visited
  have h : p^[index p a i - k + m] a = i := by
    rw [Function.iterate_add_apply,same,← Function.iterate_add_apply,
      Nat.sub_add_cancel le,at_index p a hit]
  have low := le_index p a h
  have high : m ≤ k := le_index p a (i := p^[k] a) (n := k) rfl
  change m = k
  omega

noncomputable def colour (i : ℕ) := decide (index p a i % 2 = 1)

/-- Both colours occur within at most two steps down a loop-free
successor chain (the chain may have cycles of length two or more). -/
theorem colours {i : ℕ} (hit : onPath p a i) (ne : p i ≠ i) (b : Bool) :
    colour p a i = b ∨ colour p a (p i) = b ∨ colour p a (p (p i)) = b := by
  have step {j : ℕ} (h : onPath p a j) : p^[index p a j + 1] a = p j := by
    rw [Function.iterate_succ_apply',at_index p a h]
  have diff : index p a (p i) ≠ index p a i := by
    intro eq
    have e := at_index p a (next_path p a hit)
    rw [eq,at_index p a hit] at e
    exact ne e.symm
  have succs : index p a (p i) = index p a i + 1 ∨
      index p a (p (p i)) = index p a (p i) + 1 := by
    have le := le_index p a (step hit)
    by_cases earlier : index p a (p i) < index p a i
    · have h := fresh_prefix p a hit (k := index p a (p i)+1) earlier
      rw [step (next_path p a hit)] at h
      exact Or.inr h
    exact Or.inl (by omega)
  cases b <;> simp only [colour,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega

open Classical in
noncomputable def copy (i : ℕ) : DecisionTree Bool :=
  if onPath p a i then peer (p i) else .answer false

theorem relay {i : ℕ} (hit : onPath p a i) (x y : Stream) :
    update (copy p a) x y i = y (p i) := by
  simp [update,reports,copy,hit,peer_correct]

theorem off {i : ℕ} (miss : ¬ onPath p a i) (x y : Stream) :
    update (copy p a) x y i = false := by
  simp [update,reports,copy,miss,DecisionTree.run]

theorem race (edges : ∀ i, onPath p a i → between r (p i) i) : fork r := by
  classical
  let T := copy p a
  let target (b : Bool) : Stream := fun i => if onPath p a i then b else false
  let init : Stream := fun i => if onPath p a i then colour p a i else false
  have ok : Respects r T := by
    intro u v w i same
    by_cases h : onPath p a i
    · exact (relay p a h u v).trans ((same _ (edges i h).1).trans (relay p a h u w).symm)
    exact (off p a h u v).trans (off p a h u w).symm
  have sol (b) (u) : Solves T u (target b) := by
    funext i
    by_cases h : onPath p a i
    · rw [relay p a h]
      simp only [target,h,next_path p a h,↓reduceIte]
    rw [off p a h]
    simp [target,h]
  have reaches (b) (u) : ∃ f g, step g T u (step f T u init) = target b := by
    let mask (j : ℕ) := colour p a (p j) == b
    refine ⟨mask,fun j => mask j || mask (p j),?_⟩
    funext i
    by_cases h : onPath p a i
    · have h' := next_path p a h
      have h'' := next_path p a h'
      have c := colours p a h (edges _ h).2 b
      simp only [step,mask,T,relay p a h,relay p a h',target,init,h,h',h'',↓reduceIte,
        Bool.or_eq_true,beq_iff_eq]
      split_ifs <;> grind
    simp [step,T,off p a h,target,init,h]
  refine ⟨T,ok,init,target false,target true,?_,fun u =>
    ⟨⟨sol false u,reaches false u⟩,sol true u,reaches true u⟩⟩
  have start : onPath p a a := ⟨0,rfl⟩
  intro eq
  simpa [target,start] using congrFun eq a

end Relay

theorem relay_of_not_wf (bad : ¬ WellFounded (between r)) : fork r := by
  classical
  have some_bad : ∃ a, ¬ Acc (between r) a := by
    by_contra! h
    exact bad ⟨h⟩
  obtain ⟨a,ha⟩ := some_bad
  have predecessor (i : ℕ) (h : ¬ Acc (between r) i) :
      ∃ j, between r j i ∧ ¬ Acc (between r) j := by
    by_contra fail
    exact h (.intro _ (fun j e => by_contra fun hj => fail ⟨j,e,hj⟩))
  let p (i : ℕ) := if h : ¬ Acc (between r) i then (predecessor i h).choose else i
  have keep (i : ℕ) (h : ¬ Acc (between r) i) :
      between r (p i) i ∧ ¬ Acc (between r) (p i) := by
    simp only [p,dite_eq_left h]
    exact (predecessor i h).choose_spec
  have stays (n : ℕ) : ¬ Acc (between r) (p^[n] a) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (keep _ ih).2
  apply Relay.race p a
  rintro _ ⟨n,rfl⟩
  exact (keep _ (stays n)).1

/-- Either ambiguity is impossible, or two parallel rounds suffice to
exhibit it. This bounds rounds, not the number of updated cells. -/
theorem fork_iff (r : ℕ → ℕ → Prop) :
    fork r ↔ ¬ (WellFounded (between r) ∧ isolated r) := by
  refine ⟨fun h ⟨wf,iso⟩ => h.not_unique (agree wf iso),?_⟩
  intro bad
  by_cases wf : WellFounded (between r)
  · have no : ¬ isolated r := fun iso => bad ⟨wf,iso⟩
    unfold isolated at no
    push Not at no
    obtain ⟨i,loop,j,edge,ne⟩ := no
    exact Lock.race loop edge ne
  exact relay_of_not_wf wf

/-- No termination promise: the implication compares two *settled* runs.
Self-loops are harmless here only on cells which cannot read other cells. -/
theorem criterion (r : ℕ → ℕ → Prop) :
    unambiguous r ↔ WellFounded (between r) ∧ isolated r := by
  refine ⟨fun h => ?_,fun ⟨wf,iso⟩ => agree wf iso⟩
  by_contra bad
  exact ((fork_iff r).mpr bad).not_unique h

theorem same_start_iff (r : ℕ → ℕ → Prop) :
    ¬ unambiguous r ↔ fork r := by rw [criterion, fork_iff]

namespace Families

variable {A : ℕ → Type*} {F : State A → State A}

theorem reaches.map {H : Stream → Stream} (e : ∀ i, Bool → A i)
    (commute : ∀ w : Stream, F (fun i => e i (w i)) = fun i => e i (H w i))
    (h : reaches (A := fun _ => Bool) H seed y) :
    reaches F (fun i => e i (seed i)) (fun i => e i (y i)) := by
  obtain ⟨p,v,fair,fresh,start,moves,done⟩ := h
  refine ⟨p,fun n i => e i (v n i),fair,fresh,by simp [start],?_,?_⟩
  · intro n i
    dsimp only
    rw [moves,congrFun (commute (fun j => v (p.read n i j) j)) i]
    split <;> rfl
  · intro i
    obtain ⟨t,eq⟩ := done i
    exact ⟨t,fun n le => congrArg (e i) (eq n le)⟩

/-- A nonempty reply type need not be observable. For each cell with
at least two replies we may encode a bit. The decoding need be exact
only on those cells. -/
theorem necessary (start : State A) (good : uniqueFrom start r) :
    WellFounded (between (effective A r)) ∧ isolated (effective A r) := by
  classical
  by_contra fail
  obtain ⟨T,ok,u,a,b,ne,split⟩ := (fork_iff _).mpr fail
  let input : Stream := fun _ => false
  obtain ⟨⟨fa,m,n,first⟩,fb,p,q,second⟩ := split input
  have choose (i : ℕ) : ∃ v : A i, Nontrivial (A i) → v ≠ start i := by
    by_cases h : Nontrivial (A i)
    · obtain ⟨v,hv⟩ := exists_ne (start i)
      exact ⟨v,fun _ => hv⟩
    exact ⟨start i,fun e => (h e).elim⟩
  choose other sep using choose
  let e (i : ℕ) (v : Bool) := if v = u i then start i else other i
  let code (w : Stream) : State A := fun i => e i (w i)
  let d (v : State A) : Stream := fun i => if v i = start i then u i else !u i
  let H := update T input
  let G := code ∘ H ∘ d
  have roundtrip (w : Stream) : H (d (code w)) = H w := by
    funext i
    apply ok
    intro j edge
    have := sep j edge.2.1
    cases t : w j <;> cases b : u j <;> simp [code,e,d,t,b,this]
  have commute (w : Stream) : G (code w) = code (H w) :=
    congrArg code (roundtrip w)
  have read : localReads G := by
    intro v i
    refine ⟨(T i).reach,?_⟩
    intro z eq
    exact congrArg (e i) (finite_reads (N := T) (x := input) i (d z) (d v)
      (fun j lt => by simp [d,eq j lt]))
  have valid : respects r G := by
    intro v w i same
    exact congrArg (e i) (ok input (d v) (d w) i fun j edge =>
      by simp [d,same j edge.1])
  have initial : code u = start := funext fun i => by simp [code,e]
  have fromU : uniqueFrom (code u) r := initial.symm ▸ good
  have eq : code a = code b := fromU G read valid _ _
    (reaches.map e commute (bool_reaches (two_settles fa first)))
    (reaches.map e commute (bool_reaches (two_settles fb second)))
  apply ne
  exact (show H a = a from fa).symm.trans ((roundtrip a).symm.trans
    ((congrArg (H ∘ d) eq).trans ((roundtrip b).trans fb)))

theorem criterion (start : State A) (r : ℕ → ℕ → Prop) :
    uniqueFrom start r ↔ WellFounded (between (effective A r)) ∧ isolated (effective A r) :=
  ⟨necessary start,fun ⟨wf,iso⟩ => sufficient start wf iso⟩

/-- Two agents can publish only to each other. When is a scheduling
choice invisible for all value-only clients of their reply types? -/
def mutualRead (j i : ℕ) := j + i = 1

theorem pair_iff (start : State A) : uniqueFrom start mutualRead ↔
    Subsingleton (A 0) ∨ Subsingleton (A 1) := by
  rw [criterion start]
  constructor
  · intro h
    by_contra fail
    push Not at fail
    have d₀ := fail.1
    have d₁ := fail.2
    have bad : ∀ i, Acc (between (effective A mutualRead)) i → i ≤ 1 → False := by
      intro i acc
      induction acc with
      | intro i _ ih =>
        intro small
        interval_cases i
        · exact ih 1 ⟨⟨rfl,d₁,d₀⟩,by decide⟩ le_rfl
        · exact ih 0 ⟨⟨rfl,d₀,d₁⟩,by decide⟩ (by decide)
    exact bad 0 (h.1.apply 0) (by decide)
  intro one
  have none (j i) (e : effective A mutualRead j i) : False := by
    rcases e with ⟨eq,u,v⟩
    unfold mutualRead at eq
    have : j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 0 := by omega
    rcases this with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rcases one with a|b <;>
      first | exact (not_subsingleton_iff_nontrivial.mpr u) (by assumption)
            | exact (not_subsingleton_iff_nontrivial.mpr v) (by assumption)
  exact ⟨⟨fun i => .intro _ fun j e => (none j i e.1).elim⟩,
    fun i e => (none i i e).elim⟩

def Reply (k i : ℕ) := Fin (if i = 1 then k+1 else 2)

def idle (k : ℕ) : State (Reply k) := fun i =>
  ⟨0,by split <;> omega⟩

theorem acknowledgement :
    uniqueFrom (idle 0) mutualRead ∧ ¬ uniqueFrom (idle 1) mutualRead := by
  rw [pair_iff,pair_iff]
  change (Subsingleton (Fin 2) ∨ Subsingleton (Fin 1)) ∧
    ¬ (Subsingleton (Fin 2) ∨ Subsingleton (Fin 2))
  exact ⟨Or.inr inferInstance,fun h => (not_subsingleton_iff_nontrivial.mpr
    (inferInstance : Nontrivial (Fin 2))) (h.elim id id)⟩

/-- Well-foundedness yields a single solution, with the supplied start
used only to fill inaccessible arguments of the recursion. -/
theorem solves (start : State A) (wf : WellFounded r) (ok : respects r F) :
    ∃! y, F y = y := by
  classical
  let y : State A := wf.fix fun i earlier =>
    F (fun j => if e : r j i then earlier j e else start j) i
  have sol : F y = y := by
    funext i
    conv => rhs; unfold y; rw [WellFounded.fix_eq]
    apply ok
    intro j e
    simp only [dite_eq_left e]
    rfl
  refine ⟨y,sol,?_⟩
  intro z eq
  funext i
  induction i using wf.induction with
  | h i ih =>
    exact (congrFun eq i).symm.trans ((ok z y i ih).trans (congrFun sol i))

/-- A bound for one coordinate, valid for every starting vector. -/
theorem converges {b : State A} (wf : WellFounded r) (ok : respects r F) (fin : localReads F)
    (live : s.Fair) (fresh : s.Fresh) (sol : F b = b) (i : ℕ) :
    ∃ n, ∀ t ≥ n, ∀ init : State A, s.evolve F init t i = b i := by
  classical
  induction i using wf.induction with
  | h i ih =>
    obtain ⟨d,seen⟩ := fin b i
    let P (j n : ℕ) := s.active n i = true → r j i →
      ∀ init, s.evolve F init (s.read n i j) j = b j
    have ready (j : ℕ) : ∃ t, ∀ n ≥ t, P j n := by
      by_cases edge : r j i
      · obtain ⟨u,h⟩ := ih j edge
        obtain ⟨t,recent⟩ := fresh i j u
        exact ⟨t, fun n le act _ => h _ (recent n le act)⟩
      exact ⟨0,fun _ _ _ e => (edge e).elim⟩
    obtain ⟨t,valid⟩ := together (P := P) d (fun j _ => ready j)
    obtain ⟨u,late,active⟩ := live i t
    have good (n : ℕ) (large : n ≥ t) (act : s.active n i = true) :
        ∀ init : State A, s.evolve F init (n+1) i = b i := by
      intro init
      let v : State A := fun j => s.evolve F init (s.read n i j) j
      let w : State A := fun j => if r j i then v j else b j
      rw [s.follows_evolve,ite_eq_left act]
      refine (ok v w i ?_).trans ((seen w ?_).trans (congrFun sol i))
      · intro j e
        simp [w,e]
      · intro j lt
        by_cases e : r j i
        · exact (ite_eq_left e).trans (valid n large j lt act e init)
        exact ite_eq_right e
    refine ⟨u+1,?_⟩
    intro n le
    induction n, le using Nat.le_induction with
    | base => exact good u late active
    | succ n le h =>
      by_cases acts : s.active n i = true
      · exact good n (by omega) acts
      intro init
      rw [s.follows_evolve, ite_eq_right acts]
      exact h init

def alwaysSettles (start : State A) (r : ℕ → ℕ → Prop) :=
  ∀ F : State A → State A, localReads F → respects r F →
    ∀ p : Schedule, p.Fair → p.Fresh → ∃ y, Tends (p.evolve F start) y

/-- If accessibility fails, each failed coordinate can negate the
start/non-start status of another failed coordinate. This needs just
one read per affected coordinate, and no delays at all. -/
theorem oscillation (start : State A) (bad : ¬ WellFounded (effective A r)) :
    ∃ G : State A → State A, localReads G ∧ respects r G ∧
      ∀ y, ¬ Tends (synchronous.evolve G start) y := by
  classical
  let D := effective A r
  have some_bad : ∃ a, ¬ Acc D a := by
    by_contra! h
    exact bad ⟨h⟩
  obtain ⟨root,fail⟩ := some_bad
  have prev (i : ℕ) (h : ¬ Acc D i) : ∃ j, D j i ∧ ¬ Acc D j := by
    by_contra empty
    exact h (.intro _ (fun j e => by_contra fun hj => empty ⟨j,e,hj⟩))
  have alt (i : ℕ) (h : ¬ Acc D i) : ∃ v, v ≠ start i := by
    have := (prev i h).choose_spec.1.2.2
    exact exists_ne (start i)
  choose value ne using alt
  let G (v : State A) : State A := fun i =>
    if h : ¬ Acc D i then
      let j := (prev i h).choose
      if v j = start j then value i h else start i
    else start i
  refine ⟨G,?_,?_,?_⟩
  · intro y i
    by_cases h : ¬ Acc D i
    · refine ⟨(prev i h).choose+1, fun v e => ?_⟩
      simp only [G,dite_eq_left h,e _ (Nat.lt_succ_self _)]
    exact ⟨0,fun _ _ => by simp only [G,dite_eq_right h]⟩
  · intro v w i same
    by_cases h : ¬ Acc D i
    · simp only [G,dite_eq_left h,same _ (prev i h).choose_spec.1.1]
    simp only [G,dite_eq_right h]
  intro y done
  let h := synchronous.evolve G start
  have flips (i : ℕ) (empty : ¬ Acc D i) (n : ℕ) :
      h (n+1) i = start i ↔ h n (prev i empty).choose ≠ start (prev i empty).choose := by
    have e : h (n+1) i = G (h n) i := by
      exact synchronous.follows_evolve G start _ _ |>.trans (ite_eq_left rfl)
    rw [e]
    simp only [G,dite_eq_left empty]
    split
    next yes => exact iff_of_false (ne i empty) (fun nope => nope yes)
    next nope => exact iff_of_true rfl nope
  have toggle (n : ℕ) (i : ℕ) (empty : ¬ Acc D i) : h n i = start i ↔ n % 2 = 0 := by
    induction n generalizing i with
    | zero => simp [h,evolve]
    | succ n ih =>
      rw [flips i empty,ne_eq,ih _ (prev i empty).choose_spec.2]
      omega
  obtain ⟨n,stable⟩ := done root
  have e : h (2*n) root = h (2*n+1) root :=
    (stable _ (by omega)).trans (stable _ (by omega)).symm
  have yes := (toggle (2*n) root fail).mpr (by omega)
  rw [e,toggle _ root fail] at yes
  omega

theorem always_iff (start : State A) (r : ℕ → ℕ → Prop) :
    alwaysSettles start r ↔ WellFounded (effective A r) := by
  constructor
  · intro all
    by_contra fail
    obtain ⟨G,fin,ok,never⟩ := oscillation start fail
    obtain ⟨y,h⟩ := all G fin ok synchronous sync_fair (current_fresh _)
    exact never y h
  intro wf G fin ok p live fresh
  obtain ⟨y,sol,_⟩ := solves start wf ok.effective_edges
  refine ⟨y,?_⟩
  intro i
  obtain ⟨n,done⟩ := converges wf ok.effective_edges fin live fresh sol i
  exact ⟨n,fun t le => done t le start⟩

/-- Excluding divergence makes a strict difference even when
the only dependency permitted is local storage. -/
theorem memory (start : Stream) :
    uniqueFrom (A := fun _ => Bool) start Eq ∧
    ¬ alwaysSettles (A := fun _ => Bool) start Eq := by
  have full : effective (fun _ => Bool) Eq = Eq := by
    funext j i
    exact propext ⟨fun h => h.1,fun e => ⟨e,inferInstance,inferInstance⟩⟩
  rw [criterion,always_iff,full]
  exact ⟨⟨⟨fun i => .intro i fun _ e => (e.2 e.1).elim⟩,fun _ _ _ e => e⟩,
    fun wf => wf.irrefl.irrefl 0 rfl⟩

end Families

namespace Triangle

def neighbour : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ => 0

def ring (j i : ℕ) := i < 3 ∧ j = neighbour i

theorem two_rounds : fork ring := by
  apply relay_of_not_wf
  intro wf
  have bad (i : ℕ) (acc : Acc (between ring) i) : i < 3 → False := by
    induction acc with
    | intro i _ ih =>
      intro small
      apply ih (neighbour i)
      · unfold between ring
        interval_cases i <;> decide
      interval_cases i <;> decide
  exact bad 0 (wf.apply _) (by decide)

variable {a b : ℕ → Bool}

theorem forced (ok : Respects ring N) (sol : Solves N x y) (i : ℕ)
    (here : seed i = y i) (there : seed (neighbour i) = y (neighbour i)) :
    step a N x seed i = y i := by
  unfold step
  split
  · exact (ok x seed y i (fun j e => e.2.symm ▸ there)).trans (congrFun sol i)
  exact here

theorem alternate (ok : Respects ring N) (sy : Solves N x y) (sz : Solves N x z)
    (ey : step a N x seed = y) (ez : step b N x seed = z)
    (i : ℕ) (diff : y i ≠ z i) :
    y (neighbour i) ≠ z (neighbour i) ∧
      (seed i = y i ↔ seed (neighbour i) ≠ y (neighbour i)) := by
  have nextDiff : y (neighbour i) ≠ z (neighbour i) := by
    intro he
    exact diff ((congrFun sy i).symm.trans ((ok x y z i (fun j e =>
      by rw [e.2]; exact he)).trans (congrFun sz i)))
  refine ⟨nextDiff,fun h h' => diff ((forced (a := b) ok sy i h h').symm.trans
    (congrFun ez i)),?_⟩
  have other (k : ℕ) (ne : y k ≠ z k) (notFirst : seed k ≠ y k) : seed k = z k := by
    revert ne notFirst
    cases y k <;> cases z k <;> cases seed k <;> decide
  intro notThere
  by_contra notHere
  exact diff ((congrFun ey i).symm.trans (forced ok sz i
    (other _ diff notHere) (other _ nextDiff notThere)))

/-- The round bound is sharp, even allowing arbitrary permitted rules.
Two different settled targets would require alternating the start
around an odd cycle. -/
theorem one_insufficient (ok : Respects ring N) (sy : Solves N x y) (sz : Solves N x z)
    (ey : step a N x seed = y) (ez : step b N x seed = z) : y = z := by
  have move := alternate ok sy sz ey ez
  have agree0 : y 0 = z 0 := by
    by_contra diff
    obtain ⟨d₁,c₀⟩ := move 0 diff
    obtain ⟨d₂,c₁⟩ := move 1 d₁
    have c₂ := (move 2 d₂).2
    simp only [neighbour] at c₀ c₁ c₂
    tauto
  have agree2 : y 2 = z 2 := by_contra fun ne => (move 2 ne).1 agree0
  have agree1 : y 1 = z 1 := by_contra fun ne => (move 1 ne).1 agree2
  funext i
  exact (congrFun sy i).symm.trans ((ok x y z i (fun j e => by
    rw [e.2]
    match i with
    | 0 => exact agree1
    | 1 => exact agree2
    | _+2 => exact agree0)).trans (congrFun sz i))

end Triangle

/-- Agreement from the same start can hold without erasing the start. -/
theorem self_only : unambiguous Eq ∧ ¬ ∃ s : Schedule, s.Forgets Eq := by
  constructor
  · exact agree ⟨fun i => .intro i fun _ e => (e.2 e.1).elim⟩ (fun _ _ _ e => e)
  rintro ⟨s,h⟩
  exact h.wellFounded.irrefl.irrefl 0 rfl

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback.Schedule.Attractors
