module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedAddressedCommit

/-! # A retained declaration is not a new member of the guest space

The even and odd injections below witness a disjoint sum in the existing
natural-number addressed checker. They are not a runtime layout. Only the
specific declaration read can refer into the retained side. Every guest
read, including an adaptive read of an absent address, and every write
permission is interpreted on the current side. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RetainedSpace
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Publication StrategyReads

def savedId (i : Nat) := 2*i
def liveId (i : Nat) := 2*i+1
def liveAt (a : Address Nat) : Address Nat := (liveId a.1,a.2)
def logical (a : Address Nat) : Address Nat := (a.1/2,a.2)
private theorem live_inj : Function.Injective liveId := by intro a b h; unfold liveId at h; omega
private theorem saved_inj : Function.Injective savedId := by intro a b h; unfold savedId at h; omega
theorem apart (i j : Nat) : savedId i ≠ liveId j := by unfold savedId liveId; omega

def join (pins guest : Store Nat) : Store Nat :=
  ⟨pins.live.image savedId ∪ guest.live.image liveId,
    fun j => if j % 2 = 0 then pins.label (j/2) else guest.label (j/2)⟩

@[simp] theorem live_mem (p s : Store Nat) (i : Nat) : liveId i ∈ (join p s).live ↔ i ∈ s.live := by
  simp [join,Finset.mem_image,apart,live_inj.eq_iff]

@[simp] theorem saved_mem (p s : Store Nat) (i : Nat) : savedId i ∈ (join p s).live ↔ i ∈ p.live := by
  simp [join,Finset.mem_image,fun j => (apart i j).symm,saved_inj.eq_iff]

@[simp] theorem live_label (p s : Store Nat) (i : Nat) : (join p s).label (liveId i) = s.label i := by
  simp [join,liveId,Nat.add_div]
@[simp] theorem saved_label (p s : Store Nat) (i : Nat) : (join p s).label (savedId i) = p.label i := by
  simp [join,savedId]
@[simp] theorem read_live (p s : Store Nat) (a : Address Nat) : (join p s).read (liveAt a) = s.read a := by
  simp [Store.read,liveAt]
@[simp] theorem read_pin (p s : Store Nat) (i : Nat) (path : Path) :
    (join p s).read (savedId i,path) = p.read (i,path) := by simp [Store.read]

theorem join_injective (p : Store Nat) : Function.Injective (join p) := by
  intro s t eq
  have membership : s.live = t.live := Finset.ext fun i => by rw [← live_mem p s i,eq,live_mem]
  have values : s.label = t.label := funext fun i => by rw [← live_label p s i,eq,live_label]
  cases s; cases t; congr

private theorem update_label (p s : Store Nat) (i : Nat) (x : Tree) :
    Function.update (join p s).label (liveId i) x = (join p {s with label := Function.update s.label i x}).label := by
  funext n
  by_cases odd : n % 2 = 1
  · have eq : n = liveId (n / 2) := by unfold liveId; omega
    generalize h : n / 2 = j at eq
    rw [eq,live_label]
    by_cases same : j = i
    · simp [same]
    · rw [Function.update_of_ne (fun h => same (live_inj h)),live_label]
      exact (Function.update_of_ne same ..).symm
  · have eq : n = savedId (n / 2) := by unfold savedId; omega
    generalize h : n / 2 = j at eq
    rw [eq,Function.update_of_ne (apart j i),saved_label,saved_label]

theorem put_live (p s : Store Nat) (a : Address Nat) (x : Tree) :
    apply? (join p s) (.put (liveAt a) x) = (apply? s (.put a x)).map (join p) := by
  rcases a with ⟨i,path⟩
  simp only [liveAt,apply?,live_mem,live_label]
  split
  · cases h : replace? (s.label i) path x with
    | none => rfl
    | some v => simp only [Option.map_some,Option.some.injEq]; rw [update_label]; rfl
  · rfl

def key (k : Key Nat) : Key Nat := (liveAt k.1,k.2)

def liftQ {A : Type} : Q Nat A → Q Nat A
  | .pure a => .pure a
  | .read k next => .read (key k) (fun v => liftQ (next v))

theorem query_exact {A : Type} (p s : Store Nat) (q : Q Nat A) :
    run (store (join p s)) (liftQ q) = ⟨(run (store s) q).answer,
      (run (store s) q).reads.map (fun (k,v) => (key k,v))⟩ := by
  induction q with
  | pure => rfl
  | read k next ih => simp [liftQ,run,store,key,ih]

def strategy {C : Type} (p : TracedFiringPolicy.Strategy Nat C) : TracedFiringPolicy.Strategy Nat C where
  config := liftQ p.config
  descend := p.descend
  contracts := fun c a t => if a.1 % 2 = 1 then liftQ (p.contracts c (logical a) t) else .pure false

@[simp] theorem from_live (a : Address Nat) : logical (liveAt a) = a := by
  rcases a with ⟨i,path⟩; simp [logical,liveAt,liveId,Nat.add_div]

private theorem lift_bind {A B : Type} (q : Q Nat A) (next : A → Q Nat B) :
    liftQ (Mettapedia.Machines.ReadOnlyQuery.bind q next) =
      Mettapedia.Machines.ReadOnlyQuery.bind (liftQ q) (fun x => liftQ (next x)) := by
  induction q with
  | pure => rfl
  | read k follow ih => simp only [Mettapedia.Machines.ReadOnlyQuery.bind,liftQ]; exact congrArg (Mettapedia.Machines.ReadOnlyQuery.Program.read (key k)) (funext ih)

private theorem lift_map {A B : Type} (q : Q Nat A) (fn : A → B) :
    liftQ (map fn q) = map fn (liftQ q) := by
  induction q with
  | pure => rfl
  | read k follow ih => exact congrArg (Mettapedia.Machines.ReadOnlyQuery.Program.read (key k)) (funext ih)

private theorem lift_relocate {A : Type} (a : Address Nat) (q : TracedFiringPolicy.Local A) :
    liftQ (TracedFiringPolicy.relocate a q) = TracedFiringPolicy.relocate (liveAt a) q := by
  induction q with
  | pure => rfl
  | read k follow ih => exact congrArg (Mettapedia.Machines.ReadOnlyQuery.Program.read (key ((a.1,a.2++k.1),k.2))) (funext ih)

private theorem lift_walk {C : Type} (q : TracedFiringPolicy.Strategy Nat C) (c : C)
    (a : Address Nat) (path : Path) :
    liftQ (TracedFiringPolicy.walk q c a path) = TracedFiringPolicy.walk (strategy q) c (liveAt a) path := by
  induction path generalizing a with
  | nil => rfl
  | cons i path ih =>
    simp only [TracedFiringPolicy.walk,liftQ]
    congr 1; funext reply
    cases reply with
    | none => rfl
    | some v => cases v with
      | value => rfl
      | shape head => cases head with
        | leaf => rfl
        | node tag n =>
          by_cases h : i<n
          · simp only [h,ite_true,lift_bind,lift_relocate,strategy]
            congr 1; funext yes
            cases yes with
            | false => rfl
            | true => exact ih (a.1,a.2++[i])
          · simp [h,liftQ]

private theorem lift_program {C : Type} (q : TracedFiringPolicy.Strategy Nat C) (a : Address Nat) :
    liftQ (TracedFiringPolicy.program q a) = TracedFiringPolicy.program (strategy q) (liveAt a) := by
  simp only [TracedFiringPolicy.program,lift_bind,strategy]
  congr 1; funext c
  rw [lift_walk]
  congr 1; funext target
  cases target with
  | none => rfl
  | some t =>
    simp only [lift_map]
    have odd : (liveAt a).1 % 2 = 1 := by unfold liveAt liveId; omega
    rw [ite_eq_left odd,from_live]

/-- Every guest demand read is carried with the same reply and order,
including failed and indirect reads. The private pin is not consulted
by the guest's strategy. -/
theorem decision_word {C : Type} (p s : Store Nat) (q : TracedFiringPolicy.Strategy Nat C) (a : Address Nat) :
    TracedFiringPolicy.decision (strategy q) (join p s) (liveAt a) =
      ⟨(TracedFiringPolicy.decision q s a).answer,
       (TracedFiringPolicy.decision q s a).reads.map (fun (k,v) => (key k,v))⟩ := by
  unfold TracedFiringPolicy.decision; rw [← lift_program,query_exact]

theorem decision_exact {C : Type} (p s : Store Nat) (q : TracedFiringPolicy.Strategy Nat C) (a : Address Nat) :
    (TracedFiringPolicy.decision (strategy q) (join p s) (liveAt a)).answer =
    (TracedFiringPolicy.decision q s a).answer := by
  exact congrArg (·.answer) (decision_word p s q a)

def request : Write Nat → Option (Write Nat)
  | .erase n => if n % 2 = 1 then some (.erase (n/2)) else none
  | .insert n t => if n % 2 = 1 then some (.insert (n/2) t) else none
  | .put a t => if a.1 % 2 = 1 then some (.put (logical a) t) else none

def writer (permit : Write Nat → Q Nat Bool) (w : Write Nat) : Q Nat Bool :=
  match request w with
  | some original => liftQ (permit original)
  | none => .pure false

theorem writer_live (p s : Store Nat) (permit : Write Nat → Q Nat Bool) (a : Address Nat) (x : Tree) :
    (run (store (join p s)) (writer permit (.put (liveAt a) x))).answer = (run (store s) (permit (.put a x))).answer := by
  simp [writer,request,liveAt,logical,liveId,Nat.add_div,query_exact]

theorem writer_never_changes_pin (p s : Store Nat) (permit : Write Nat → Q Nat Bool) (i : Nat) (path : Path) (x : Tree) :
    (run (store (join p s)) (writer permit (.put (savedId i,path) x))).answer = false := by
  simp [writer,request,savedId,run]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RetainedSpace
