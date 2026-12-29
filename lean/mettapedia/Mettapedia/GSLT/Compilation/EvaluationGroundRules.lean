module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordMeteredStore
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-! # The ground set-store program used by a CEK observation

Rules read a common snapshot, test absence and ground disequality, and
publish all their conclusions in the next snapshot. Variables of every
test and conclusion must occur in a read. Reads can share a fact.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.GroundRules
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (atomFreeVars isGroundAtom)
open EvaluationLocalWords
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.FiniteRounds (Scan begin_ stopped Meter)

structure Rule where
  name : String
  reads : List Atom
  absent : List Atom
  apart : List (Atom × Atom)
  makes : List Atom

def Rule.checkedAtoms (r : Rule) := r.absent ++ r.apart.flatMap (fun (x,y) => [x,y]) ++ r.makes
def Rule.covered (r : Rule) :=
  (r.checkedAtoms.flatMap atomFreeVars).all ((atomFreeVars (.expression r.reads)).contains ·)

def inequality : Atom → Except String (Atom × Atom)
  | .expression [.symbol "/=",x,y] => .ok (x,y)
  | _ => .error "expected a ground disequality"

def readRule : Atom → Except String Rule
  | .expression (.symbol "transform" :: .symbol label :: clauses) => do
    let mut r : Rule := ⟨label,[],[],[],[]⟩
    for clause in clauses do
      match clause with
      | .expression (.symbol "read" :: rows) => r := {r with reads := r.reads ++ rows}
      | .expression (.symbol "absent" :: rows) => r := {r with absent := r.absent ++ rows}
      | .expression (.symbol "check" :: rows) => r := {r with apart := r.apart ++ (← rows.mapM inequality)}
      | .expression (.symbol "make" :: rows) => r := {r with makes := r.makes ++ rows}
      | _ => throw s!"{label}: expected read, absent, check or make"
    unless r.covered do throw s!"{label}: a guard or conclusion contains a variable introduced outside its reads"
    return r
  | _ => .error "expected a named Transform rule"

structure Program where
  rules : List Rule
  initial : List Atom
  budget : Nat

def Program.checked (p : Program) := p.rules.all Rule.covered && p.initial.all isGroundAtom

def reserved := ["transform","space","step","budget","halt","ask","matches","solver","region",
  "observe","schedule","tcalc","put"]

/-- Read the actual set/every text without a halt. Other interpretations
are handled by their own engine. Ordinary rows are retained at their
literal syntax. Only the budget affects the observer, not the rules. -/
def read (forms : List Atom) : Except String Program := do
  let mut storeSeen := false
  let mut stepSeen := false
  let mut budget := none
  let mut rules := []
  let mut facts := []
  for a in forms do
    match a with
    | .expression [.symbol "space",.symbol "set"] =>
      if storeSeen then throw "two store declarations"
      storeSeen := true
    | .expression [.symbol "step",.symbol "every"] =>
      if stepSeen then throw "two step declarations"
      stepSeen := true
    | .expression [.symbol "budget",.grounded (.int (.ofNat cap))] =>
      if budget.isSome then throw "two budget declarations"
      if cap == 0 then throw "native work budgets in program text are positive"
      budget := some cap
    | .expression (.symbol "transform" :: _) => rules := (← readRule a) :: rules
    | .expression (.symbol head :: _) =>
      if reserved.contains head then throw s!"unsupported Transform declaration {head}"
      unless isGroundAtom a do throw "expected a ground initial row"
      facts := a :: facts
    | _ => throw "expected a Transform declaration, rule or row"
  let some cap := budget | throw "expected a work budget"
  unless storeSeen && stepSeen do throw "expected explicit set space and synchronous steps"
  unless (rules.map Rule.name).Nodup do throw "duplicate Transform rule name"
  return ⟨rules.reverse,facts.reverse,cap⟩

def readText (text : String) : Except String Program := do
  read (← Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource text)

def Enables (r : Rule) (rows : Set Atom) (θ : String → Atom) :=
  (∀ a ∈ r.reads, substitute θ a ∈ rows) ∧
  (∀ a ∈ r.absent, substitute θ a ∉ rows) ∧
  (∀ xy ∈ r.apart, substitute θ xy.1 ≠ substitute θ xy.2)

def Emits (rs : List Rule) (rows : Set Atom) (a : Atom) :=
  ∃ r ∈ rs, ∃ θ : String → Atom, Enables r rows θ ∧ a ∈ r.makes.map (substitute θ)

def round (rs : List Rule) (rows : Set Atom) : Set Atom :=
  {a | a ∈ rows ∨ Emits rs rows a}

def set (rows : List Atom) : Set Atom := {a | a ∈ rows}

private theorem filled_list_ground {θ : String → Atom} {xs : List Atom}
    (ground : ∀ a ∈ xs, isGroundAtom (substitute θ a) = true) :
    isGroundAtom (.expression (xs.map (substitute θ))) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change isGroundAtom (substitute θ a) && isGroundAtom.isGroundList (xs.map (substitute θ)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ground a List.mem_cons_self,ih (fun x mem => ground x (List.mem_cons_of_mem _ mem))⟩

private theorem captured_ground (θ : String → Atom) (a : Atom) (ground : isGroundAtom (substitute θ a) = true) :
    ∀ x ∈ atomFreeVars a, isGroundAtom (θ x) = true := by
  cases a with
  | symbol | grounded => simp [atomFreeVars]
  | var x => simpa [atomFreeVars,substitute] using ground
  | expression xs =>
    rw [GroundJoin.sub_expr] at ground
    have children : ∀ y ∈ xs, isGroundAtom (substitute θ y) = true := by
      change isGroundAtom.isGroundList (xs.map (substitute θ)) = true at ground
      induction xs with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons,isGroundAtom.isGroundList,Bool.and_eq_true] at ground
        intro z inside
        rcases List.mem_cons.mp inside with rfl | m
        · exact ground.1
        · exact ih ground.2 _ m
    intro x h
    obtain ⟨y,inside,key⟩ := List.mem_flatMap.mp (by simpa only [atomFreeVars,GroundJoin.listVars] using h)
    exact captured_ground θ y (children y inside) x key
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem inside; simp_wf; omega

private theorem ground_fill (θ : String → Atom) (a : Atom)
    (ground : ∀ x ∈ atomFreeVars a, isGroundAtom (θ x) = true) :
    isGroundAtom (substitute θ a) = true := by
  cases a with
  | symbol | grounded => simp [substitute,isGroundAtom]
  | var x => simpa [substitute] using ground x (List.mem_singleton_self _)
  | expression xs =>
    rw [GroundJoin.sub_expr]
    apply filled_list_ground
    intro y m
    exact ground_fill θ y (fun x h => ground x (by
      simp only [atomFreeVars,GroundJoin.listVars]; exact List.mem_flatMap.mpr ⟨y,m,h⟩))
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem m; simp_wf; omega

private theorem Rule.inReads {r : Rule} (ok : r.covered = true) {a : Atom} (checked : a ∈ r.checkedAtoms) :
    ∀ k ∈ atomFreeVars a, k ∈ atomFreeVars (.expression r.reads) := by
  intro k hk
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ok _ (List.mem_flatMap.mpr ⟨a,checked,hk⟩))

def Rule.tests (r : Rule) (rows : List Atom) (θ : String → Atom) :=
  r.absent.all (fun a => !(rows.contains (substitute θ a))) &&
  r.apart.all (fun (a,b) => decide (substitute θ a ≠ substitute θ b))

private theorem Rule.tests_iff {r : Rule} {rows : List Atom} {θ : String → Atom} :
    r.tests rows θ = true ↔ (∀ a ∈ r.absent, substitute θ a ∉ set rows) ∧
      (∀ ab ∈ r.apart, substitute θ ab.1 ≠ substitute θ ab.2) := by
  simp [Rule.tests,set,List.all_eq_true]

def Rule.outputs (r : Rule) (rows : List Atom) : List Atom :=
  (GroundJoin.solutions rows [] r.reads).flatMap fun env =>
    if r.tests rows (GroundJoin.env env) then r.makes.map (substitute (GroundJoin.env env)) else []

theorem Rule.outputs_iff {r : Rule} (ok : r.covered = true) {rows : List Atom}
    (ground : ∀ a ∈ rows, isGroundAtom a = true) (a : Atom) :
    a ∈ r.outputs rows ↔ ∃ θ, Enables r (set rows) θ ∧ a ∈ r.makes.map (substitute θ) := by
  constructor
  · intro read
    obtain ⟨env,chosen,output⟩ := List.mem_flatMap.mp read
    by_cases test : r.tests rows (GroundJoin.env env) = true
    · obtain ⟨miss,diff⟩ := Rule.tests_iff.mp test
      exact ⟨_,⟨GroundJoin.sound ground chosen,miss,diff⟩,by simpa [test] using output⟩
    · simp [test] at output
  · rintro ⟨θ,⟨reads,absent,apart⟩,out⟩
    obtain ⟨env,chosen,agrees⟩ := GroundJoin.complete ground θ reads
    have same (x : Atom) (member : x ∈ r.checkedAtoms) : substitute (GroundJoin.env env) x = substitute θ x :=
      GroundJoin.sub_ext x _ θ (fun k hk => agrees k (r.inReads ok member k hk))
    have test : r.tests rows (GroundJoin.env env) = true := Rule.tests_iff.mpr ⟨
      fun x m => by rw [same x (List.mem_append_left _ (List.mem_append_left _ m))]; exact absent x m,
      fun ab m => by
        have pair (x : Atom) (inside : x ∈ [ab.1,ab.2]) : x ∈ r.checkedAtoms :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ab,m,inside⟩))
        rw [same ab.1 (pair _ List.mem_cons_self),same ab.2 (pair _ (List.mem_cons_of_mem _ List.mem_cons_self))]
        exact apart ab m⟩
    obtain ⟨x,yes,rfl⟩ := List.mem_map.mp out
    refine List.mem_flatMap.mpr ⟨env,chosen,?_⟩
    simp only [test,↓reduceIte]
    exact List.mem_map.mpr ⟨x,yes,same x (List.mem_append_right _ yes)⟩

def sweep (rs : List Rule) (rows : List Atom) :=
  (rows ++ rs.flatMap (Rule.outputs · rows)).eraseDups

theorem sweep_iff {rs : List Rule} (ok : rs.all Rule.covered = true) {rows : List Atom}
    (ground : ∀ a ∈ rows, isGroundAtom a = true) (a : Atom) :
    a ∈ sweep rs rows ↔ a ∈ round rs (set rows) := by
  simp only [sweep,List.mem_eraseDups,List.mem_append,List.mem_flatMap,round,Set.mem_ofPred,Emits,set]
  apply or_congr_right
  exact exists_congr fun r => and_congr_right fun member => Rule.outputs_iff (List.all_eq_true.mp ok r member) ground a

theorem sweep_ground {rs : List Rule} (ok : rs.all Rule.covered = true) {rows : List Atom}
    (ground : ∀ a ∈ rows, isGroundAtom a = true) (a : Atom) (member : a ∈ sweep rs rows) : isGroundAtom a = true := by
  rcases (sweep_iff ok ground a).mp member with existing | ⟨r,rule,θ,uses,output⟩
  · exact ground a existing
  · obtain ⟨x,found,rfl⟩ := List.mem_map.mp output
    apply ground_fill
    intro k hk
    have declared := r.inReads (List.all_eq_true.mp ok r rule) (List.mem_append_right _ found) k hk
    have applied := filled_list_ground (fun y h => ground _ (uses.1 y h))
    rw [← GroundJoin.sub_expr] at applied
    exact captured_ground θ (.expression r.reads) applied k declared

def advance (rs : List Rule) (s : Scan) : Scan := ⟨some s.rows,sweep rs s.rows⟩

def rounds (rs : List Rule) (initial : Set Atom) : Nat → Set Atom
  | 0 => initial
  | n+1 => round rs (rounds rs initial n)

def Program.meter (p : Program) : Meter := FiniteRounds.Observer.run (advance p.rules) [] p.budget (begin_ p.initial)

private theorem round_last (rs : List Rule) (s : Scan) (n : Nat) :
    (advance rs)^[n+1] s = advance rs ((advance rs)^[n] s) := Function.iterate_succ_apply' _ _ _

theorem Program.snapshots (p : Program) (ok : p.checked = true) (n : Nat) :
    set (((advance p.rules)^[n] (begin_ p.initial)).rows) = rounds p.rules (set p.initial) n := by
  obtain ⟨rules,seed⟩ := Bool.and_eq_true_iff.mp ok
  have allGround (i : Nat) : ∀ a ∈ ((advance p.rules)^[i] (begin_ p.initial)).rows, isGroundAtom a = true := by
    induction i with
    | zero => simpa [begin_,List.all_eq_true] using seed
    | succ i ih => rw [round_last]; exact sweep_ground rules ih
  induction n with
  | zero => ext; simp [begin_,rounds,set]
  | succ n ih =>
    rw [rounds,← ih,round_last]
    ext a
    exact sweep_iff rules (allGround n) a

/-- A published store is a reached fixed point of the synchronous rule
relation. Budget exhaustion does not certify closure. -/
theorem Program.closed_outcome (p : Program) (ok : p.checked = true) {rows : List Atom}
    (result : p.meter.outcome = some rows) :
    ∃ n < p.budget, set rows = rounds p.rules (set p.initial) n ∧
      round p.rules (set rows) = set rows := by
  obtain ⟨n,limit,stop,_,rfl⟩ := FiniteRounds.Observer.outcome_iff.mp result
  have current := p.snapshots ok n
  refine ⟨n,limit,current,?_⟩
  have next := p.snapshots ok (n+1)
  rw [rounds,← current,round_last] at next
  rw [← next]
  apply Set.Subset.antisymm
  · simpa [FiniteRounds.Observer.terminalAt,stopped,round_last,advance,set,List.all_eq_true] using stop
  · intro a m
    exact List.mem_eraseDups.mpr (List.mem_append_left _ m)

end Mettapedia.GSLT.Compilation.GroundRules
