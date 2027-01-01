module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedCoverage

/-!
# Finite observations of presented calls

One exploration retains entire derivation trees. The other shares
answers by source, rule position and result. In both, readiness of a
state requires every request reached in executing its continuations to
be covered. A table also replays each recorded answer and checks that
firing the rules cannot add another key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedCalls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open Hosting.Premises.CallReturn
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers traverse)
open PatternEnumeration (initial)
open scoped PatternEnumeration

variable {size : Nat} (image : Image size) (present : Present) (hints : List Pattern)

/-- A finite level counts rule applications along the deepest call path. -/
def explore : Nat → Stepper
  | 0 => fun _ => []
  | n+1 => round image (replies image present hints n (explore n))

def enough : Nat → Pattern → Bool
  | 0, s => (starts image s).isEmpty
  | n+1, s =>
    let read := replies image present hints n (explore image present hints n)
    (needs image present read s).all fun d => d.any (enough n)

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

theorem explore_sound (n : Nat) :
    Valid env lang present (explore (code env lang) present hints n) := by
  induction n with
  | zero => exact fun _ _ _ m => by cases m
  | succ n ih => exact round_sound env lang present hints n _ ih

theorem explore_complete {n : Nat} {s t : Pattern} {w : Witness}
    (done : enough (code env lang) present hints n s)
    (valid : StepValid env lang s w t (.presented present)) :
    (w,t) ∈ explore (code env lang) present hints n s := by
  induction n generalizing s t w with
  | zero =>
    cases valid with
    | presentedRule decl m =>
      have hit := (started env lang).mpr ⟨_,_,_,decl,m,rfl⟩
      rw [List.isEmpty_iff.mp done] at hit
      cases hit
  | succ n ih =>
    have covers : ∀ d ∈ needs (code env lang) present
        (ask env lang present hints n (explore (code env lang) present hints n)) s,
        Supplied env lang present (explore (code env lang) present hints n) n true (depth w) d := by
      intro d m
      have h := List.all_eq_true.mp done d m
      cases d with
      | none => cases h
      | some v => exact fun w _ _ ev => ⟨w,ih h ev,fun _ => rfl⟩
    obtain ⟨w',seen,_,same⟩ := round_complete hints n _ valid covers
    rw [same rfl] at seen
    exact seen

/-- Every finite proof appears at every sufficiently large level, including
proofs that introduce an input at a recursive call. No global completion
test or initial hints are required. -/
theorem explore_from {n : Nat} {s t : Pattern} {w : Witness}
    (valid : StepValid env lang s w t (.presented present)) (large : depth w < n) :
    (w,t) ∈ explore (code env lang) present hints n s := by
  induction n generalizing s t w with
  | zero => exact (Nat.not_lt_zero _ large).elim
  | succ n ih =>
    have supply : ∀ d ∈ needs (code env lang) present
        (ask env lang present hints n (explore (code env lang) present hints n)) s,
        Supplied env lang present (explore (code env lang) present hints n) n true (depth w) d := by
      intro d _
      cases d with
      | none => exact Nat.le_of_lt_succ large
      | some v =>
        intro u y smaller child
        exact ⟨u,ih child (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ large)),fun _ => rfl⟩
    obtain ⟨other,seen,_,eq⟩ := round_complete hints n _ valid supply
    rw [eq rfl] at seen
    exact seen

/-- The order and choice of the initial proposals do not change the
set of reachable derivations, including distinct proofs of one result. -/
theorem seen_iff {s t : Pattern} {w : Witness} :
    (∃ n, (w,t) ∈ explore (code env lang) present hints n s) ↔
      StepValid env lang s w t (.presented present) := by
  constructor
  · rintro ⟨n,seen⟩
    exact explore_sound _ _ _ _ n s w t seen
  · intro valid
    exact ⟨_,explore_from _ _ _ _ valid (Nat.lt_succ_self _)⟩

/-- All direct answers to visited inputs known at this table. -/
def extend (todo : List Pattern) (table : List Entry) : List Entry :=
  let read := replies image present hints 0 (tableStepper table)
  todo.flatMap fun s => (round image read s).map fun result => (s,result)

def dependencies (todo : List Pattern) (table : List Entry) (found : List Entry) :
    List (Option Pattern) :=
  let read := replies image present hints 0 (tableStepper table)
  todo.flatMap (needs image present read) ++ found.flatMap fun e => (present e.2.2).map some

def stable (todo : List Pattern) (table : List Entry) : Bool :=
  let found := extend image present hints todo table
  (dependencies image present hints todo table found).all (fun d => d.any (fun s => s ∈ todo)) &&
    found.all fun entry => table.any fun kept => kept.key == entry.key

/-- Omitting an outstanding choice from the work list can never certify
a table. The stability test still sees the unsolved request. -/
def grow : Nat → List Pattern → List Entry → List Pattern × List Entry
  | 0, todo, table => (todo,table)
  | n+1, todo, table =>
    let found := extend image present hints todo table
    let requested := (dependencies image present hints todo table found).filterMap id
    match regionNextFrom todo table found requested with
    | none => (todo,table)
    | some next => grow n next.1 next.2

def certified (todo : List Pattern) (table : List Entry) : Bool :=
  (table.all fun entry =>
    checkPresentedStep env lang present .schematic entry.1 entry.2.1 == some entry.2.2) &&
    stable (code env lang) present hints todo table

variable {env lang present hints} {todo : List Pattern} {table : List Entry}

theorem checked (cert : certified present hints env lang todo table) :
    Valid env lang present (tableStepper table) := by
  intro s w t m
  obtain ⟨entry,member,result⟩ := List.mem_map.mp m
  obtain ⟨inside,same⟩ := List.mem_filter.mp member
  have check := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).1 entry inside)
  rw [beq_iff_eq.mp same,result] at check
  exact stepValid_of_checkPresentedStep _ check

/-- A closed table has an entry at the actual rule position of every
derivation on a visited subject, even when calls form cycles. -/
theorem covers
    (closed : stable (code env lang) present hints todo table)
    {s t : Pattern} {w : Witness} (visited : s ∈ todo)
    (valid : StepValid env lang s w t (.presented present)) :
    ∃ other, (other,t) ∈ tableStepper table s ∧ other.ruleIndex = w.ruleIndex := by
  obtain ⟨targets,stored⟩ := Bool.and_eq_true_iff.mp closed
  have all : ∀ d ∈ needs (code env lang) present
      (ask env lang present hints 0 (tableStepper table)) s,
      Supplied env lang present (tableStepper table) 0 false (depth w) d := by
    intro d m
    have target := List.all_eq_true.mp targets d
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,visited,m⟩))
    cases d with
    | none => cases target
    | some v =>
      have child : v ∈ todo := of_decide_eq_true target
      intro u y smaller seen
      obtain ⟨other,offered,_⟩ := covers closed child seen
      exact ⟨other,offered,fun impossible => by cases impossible⟩
  obtain ⟨next,proposed,idx,_⟩ := round_complete hints 0 _ valid all
  have member : (s,next,t) ∈ extend (code env lang) present hints todo table :=
    List.mem_flatMap.mpr ⟨s,visited,List.mem_map.mpr ⟨_,proposed,rfl⟩⟩
  obtain ⟨entry,m,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp stored _ member)
  obtain ⟨src,lab,target⟩ : entry.1 = s ∧ entry.2.1.ruleIndex = next.ruleIndex ∧ entry.2.2 = t := by
    simpa only [Entry.key,beq_iff_eq,Prod.mk.injEq] using eq
  refine ⟨entry.2.1,List.mem_map.mpr ⟨entry,List.mem_filter.mpr ⟨m,beq_iff_eq.mpr src⟩,?_⟩,
    lab.trans idx⟩
  exact Prod.ext rfl target
termination_by depth w

#print axioms explore_sound
#print axioms explore_complete
#print axioms seen_iff
#print axioms checked
#print axioms covers

/-!
## Executing declared lists of presentations in a single Transform program

An internal step selects one displayed input and one displayed result.
The matcher sees exactly that result. The lists may have repetitions,
be empty or fail symmetry and transitivity. Relation results are
displayed field by field after reading the provider at its original
arguments. Missing inputs receive a single shared assignment.

The interpreter is fixed by the compiled instruction vector and the
listing. Its rule sites carry the original match, presentation sites
carry the two selected positions, and local reads retain their selected
reply. Work, depth and hints enter only the enumeration theorem.
-/

section

variable {size : ℕ} (present : Present) (image : Image size) (hints : List Pattern)
    (env : Engine.RelationEnv) (lang : LanguageDef.Source)

open CallConversion (RequestAt Block Runs nested)
open ScopedSearch (Eventually)

namespace Machine

structure Pairing where
  input : Pattern
  before : Fin (present input).length
  contractum : Pattern
  after : Fin (present contractum).length

def Pairing.proceed (p : Pairing present) : Response → Block
  | .inl (.reduced (w,t)) =>
    if t = p.contractum then .yield (answer (w,(present p.contractum).get p.after))
    else .refuse
  | _ => .refuse

/-- The extra assignment is validated as a whole. There is one entry
for its restriction to the names of this request. -/
structure Supply where
  current : Bindings
  names : List String
  known : Bindings
  checked : ∃ bs, assign? current names bs = some known

def localReplies : Question → List Response
  | .inl (.step _) | .inr (.supply ..) => []
  | .inl (.relation name known args) => ScopedSearch.query image present name known args
  | .inr op => op.results.map Sum.inr

inductive Site (n : ℕ) where
  | rule (i : Fin n)
  | display
  | read
  | supply

def Arguments : Site size → Type
  | .rule i => Input (image.rules.get i)
  | .display => Pairing present
  | .read => Σ q, Fin (localReplies present image q).length
  | .supply => Supply

abbrev Label := Σ i, Arguments present image i

def entries (i : Site size) : CallFirings.Entry RequestAt Response (Label present image) where
  Param := Arguments present image i
  name x := ⟨i,x⟩
  request := match i with
    | .rule _ => fun x => .inl x.1
    | .display => fun p => .inr (.inl (.step p.input))
    | .read => fun x => .inr x.1
    | .supply => fun x => .inr (.inr (.supply x.current x.names))
  body := match i with
    | .rule k => fun x =>
      let code := image.rules.get k
      nested (code.start k.val (bindingsAt (code := code) x))
    | .display => fun p => .invoke (.inl ((present p.input).get p.before)) (p.proceed present)
    | .read => fun x => .yield ((localReplies present image x.1).get x.2)
    | .supply => fun x => .yield (.inr x.known)

def interpreter := CallFirings.program (CallFirings.Entry.machine (entries present image))
abbrev calls := CallFirings.Entry.calls (entries present image)

theorem issue (i : Site size) (p : (entries present image i).Param)
    (v : Response) (h : Runs (calls present image).leastModel ((entries present image i).body p) v) :
    (calls present image).leastModel ((entries present image i).request p) v := by
  have one : (calls present image).consequence (calls present image).leastModel
      ((entries present image i).request p) v :=
    ⟨_,_,⟨i,p,rfl,rfl,rfl⟩,h⟩
  rwa [Program.consequence_leastModel] at one

theorem read {q : Question} {v : Response} (h : v ∈ localReplies present image q) :
    (calls present image).leastModel (.inr q) v := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp h
  exact issue present image .read ⟨q,i⟩ v e

theorem passage (A : RequestAt → Response → Prop) (p : Pairing present) (v : Response) :
    Runs A ((entries present image .display).body p) v ↔
      ∃ w, A (.inl ((present p.input).get p.before)) (answer (w,p.contractum)) ∧
        answer (w,(present p.contractum).get p.after) = v := by
  change Runs A (.invoke (.inl ((present p.input).get p.before)) (p.proceed present)) v ↔ _
  rw [CallConversion.invocation]
  constructor
  · rintro ⟨((pair|tuple)|bs),seen,ok⟩ <;> try exact False.elim ok
    obtain ⟨w,t⟩ := pair
    rw [Pairing.proceed] at ok
    split at ok
    · subst t
      exact ⟨w,seen,ok⟩
    · exact False.elim ok
  · rintro ⟨w,h,rfl⟩
    exact ⟨_,h,by simp only [answer,Pairing.proceed,ite_true,CallConversion.returned]⟩

abbrev repliesAt (n : ℕ) := replies image present hints n (explore image present hints n)

def level (n : ℕ) : ScopedSearch.Replies
  | .inl s => (starts image s).flatMap (bodyAnswers (repliesAt present image hints n))
  | .inr q => repliesAt present image hints n q

theorem root_iff (n : ℕ) (s : Pattern) (w : Witness) (t : Pattern) :
    answer (w,t) ∈ level present image hints n (.inl s) ↔
      (w,t) ∈ explore image present hints (n+1) s := by
  simp only [level,explore,round,List.mem_flatMap,outputs_iff,repliesAt]

theorem supplies {bs : Bindings} {names : List String} {known : Bindings} {n : ℕ}
    (mem : known ∈ proposals hints n bs names) :
    ∃ choice, assign? bs names choice = some known := by
  unfold proposals at mem
  split at mem
  · rename_i h
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨[],by rw [List.isEmpty_iff.mp h];rfl⟩
  · obtain ⟨choice,_,ok⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
    exact ⟨choice,ok⟩

theorem replies_sound (n : ℕ) (root : ∀ s w t, (w,t) ∈ explore image present hints n s →
    (calls present image).leastModel (.inl s) (answer (w,t)))
    (q : Question) (v : Response) (seen : v ∈ repliesAt present image hints n q) :
    (calls present image).leastModel (.inr q) v := by
  rcases q with (s|table)|(⟨out,value⟩|⟨known,x,term⟩|⟨current,names⟩)
  · obtain ⟨a,left,more⟩ := List.mem_flatMap.mp seen
    obtain ⟨⟨w,b⟩,hit,last⟩ := List.mem_flatMap.mp more
    obtain ⟨t,right,rfl⟩ := List.mem_map.mp last
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp left
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp right
    let p : Pairing present := ⟨s,i,b,j⟩
    exact issue present image .display p _ ((passage ..).mpr ⟨w,root _ _ _ hit,rfl⟩)
  · exact read present image seen
  · exact read present image seen
  · exact read present image seen
  · obtain ⟨known,h,rfl⟩ := List.mem_map.mp seen
    exact issue present image .supply ⟨current,names,known,supplies hints h⟩ _ rfl

theorem root_sound (n : ℕ) (s : Pattern) (w : Witness) (t : Pattern)
    (seen : (w,t) ∈ explore image present hints n s) :
    (calls present image).leastModel (.inl s) (answer (w,t)) := by
  induction n generalizing s w t with
  | zero => cases seen
  | succ n ih =>
    obtain ⟨b,site,result⟩ := List.mem_flatMap.mp ((root_iff present image hints n s w t).mpr seen)
    obtain ⟨i,_,matchAt⟩ := List.mem_flatMap.mp site
    obtain ⟨bs,found,rfl⟩ := List.mem_map.mp matchAt
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp found
    let ask : ScopedSearch.Replies := Sum.elim (fun _ => []) (repliesAt present image hints n)
    have all (q : RequestAt) (v : Response) (h : v ∈ ask q) :
        (calls present image).leastModel q v := by
      cases q with
      | inl => cases h
      | inr q => exact replies_sound present image hints n ih q v h
    exact issue present image (.rule i) ⟨s,j⟩ _
      (ScopedSearch.body_sound _ _ all _ _ result)

theorem local_hit {q : Question} {v : Response} (seen : v ∈ localReplies present image q) (k : ℕ) :
    v ∈ repliesAt present image hints k q := by
  rcases q with (s|table)|(⟨out,value⟩|⟨known,x,term⟩|⟨current,names⟩)
  · cases seen
  · exact seen
  · exact seen
  · exact seen
  · cases seen

theorem complete :
    (calls present image).leastModel ≤ Eventually (level present image hints) := by
  apply Program.leastModel_le
  rintro q v ⟨_,_,⟨i,p,rfl,rfl,rfl⟩,good⟩
  change Runs _ ((entries present image i).body p) v at good
  cases i with
  | rule i =>
    obtain ⟨n,eventual⟩ := ScopedSearch.body_complete _ _ _ good
    refine ⟨n,fun k le => List.mem_flatMap.mpr ⟨_,?_,eventual k le⟩⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨_,List.get_mem _ p.2,rfl⟩⟩
  | display =>
    obtain ⟨w,⟨m,hit⟩,rfl⟩ := (passage ..).mp good
    refine ⟨m+1,?_⟩
    rintro (_|k) le
    · omega
    exact List.mem_flatMap.mpr ⟨_,List.get_mem _ p.before,List.mem_flatMap.mpr
      ⟨_,(root_iff present image hints k _ _ _).mp (hit k (by omega)),
        List.mem_map.mpr ⟨_,List.get_mem _ p.after,rfl⟩⟩⟩
  | read =>
    change (localReplies present image p.1).get p.2 = v at good
    subst v
    exact ⟨0,fun k _ => local_hit present image hints (List.get_mem _ p.2) k⟩
  | supply =>
    change Sum.inr p.known = v at good
    subst v
    obtain ⟨bs,ready⟩ := p.checked
    refine ⟨Encodable.encode bs,fun k le => List.mem_map.mpr ⟨_,?_,rfl⟩⟩
    unfold proposals
    split
    · rename_i h
      rw [List.isEmpty_iff.mp h] at ready
      exact List.mem_singleton.mpr (Option.some.inj ready).symm
    · exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr
        ⟨bs,List.mem_append_right _ (PatternEnumeration.covered bs le),ready⟩)

/-- The executable reading reaches exactly the full witnesses of the
fixed Transform program. Equality of targets never merges proofs. -/
theorem finite_run (s t : Pattern) (w : Witness) :
    CallFirings.Returns (interpreter present image) (.inl s) (answer (w,t)) ↔
      ∃ n, (w,t) ∈ explore image present hints n s := by
  rw [interpreter,CallFirings.Entry.returns_iff,← Program.leastModel_iff_derivable]
  constructor
  · intro h
    obtain ⟨n,eventual⟩ := complete present image hints _ _ h
    exact ⟨n+1,(root_iff present image hints n s w t).mp (eventual n le_rfl)⟩
  · rintro ⟨n,seen⟩
    exact root_sound present image hints n s w t seen

theorem returns_iff (s t : Pattern) (w : Witness) :
    CallFirings.Returns (interpreter present (code env lang)) (.inl s) (answer (w,t)) ↔
      StepValid env lang s w t (.presented present) :=
  (finite_run present _ [] s t w).trans (seen_iff present [] env lang)

/-- The finite observation is exact as soon as the reached calls close. -/
theorem at_enough {depth : ℕ} {s : Pattern} (done : enough (code env lang) present hints depth s)
    (t : Pattern) (w : Witness) :
    (w,t) ∈ explore (code env lang) present hints depth s ↔
      CallFirings.Returns (interpreter present (code env lang)) (.inl s) (answer (w,t)) := by
  rw [returns_iff]
  exact ⟨explore_sound present hints env lang depth _ _ _,explore_complete present hints env lang done⟩

#print axioms finite_run
#print axioms returns_iff
#print axioms at_enough

end Machine

end

end Mettapedia.GSLT.Compilation.Correctness.PresentedCalls
