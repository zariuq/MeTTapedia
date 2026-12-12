module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRelativeClauseOrder
public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes
public import Std.Data.HashSet.Lemmas

/-! # Conjunctive postings for stored clause occurrences
Coordinates may be proposed by any rival clause. Each candidate is
classified using its own admissible prefixes. Postings store ordinals,
never results or RHSs. Pending probes keep all candidates. Intersection
uses one stable posting as the pivot, retaining its order and copies. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClausePostings
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics ValuePatternProbes
open PeTTaStoredApplication (Slot Hit select hits named)
open Mettapedia.Util
open PeTTaRelativeClauseOrder (shape gather)

structure Probe where
  argument : Nat
  path : Path
  deriving Repr, DecidableEq
abbrev Allow := Nat → Nat → Path → Atom → Bool

def question (q : Probe) (vs : List Atom) : Answer :=
  ((vs[q.argument]?).map (fun v => observe v q.path)).getD .absent

def field (allow : Allow) (r : Nat) (ps : List Atom) (q : Probe) : Option Key := do
  let p ← ps[q.argument]?
  compile (allow r q.argument) [] p q.path


theorem field_sound (allow : Allow) (rank : Nat) (q : Probe) {s : Slot} {v : Hit} {vs : List Atom}
    (issued : select vs s=some v) (reply : Answer) (live : reply=.pending ∨ reply=question q vs) :
    keep (field allow rank s.2.arguments q) reply=true := by
  obtain ⟨out,h,_⟩ := Option.map_eq_some_iff.mp issued
  cases found : s.2.arguments[q.argument]? with
  | none => simp [field,found,keep]
  | some p =>
    obtain ⟨x,mid,last,hx,m⟩ := element (matchValues_sound h) _ found
    have answer : question q vs=observe x q.path := by simp [question,hx]
    simpa [field,found] using no_false_negative (allow rank q.argument) m q.path reply (answer ▸ live)

variable {n : Nat}
def needle (hash : Key → Fin n) : Answer → Option (Fin (n+1))
  | .pending => none
  | .absent => some 0
  | .known k => some (hash k).succ
def posting (hash : Key → Fin n) (allow : Allow) (heads : Array (List Atom)) (q : Probe) (rank : Nat) :=
  ((heads[rank]? >>= (fun ps => field allow rank ps q)).map (fun k => (hash k).succ))

theorem hashed_safe (hash : Key → Fin n) (k : Option Key) (answer : Answer) (ok : keep k answer=true) :
    StableCandidatePostings.keep (k.map (fun x => (hash x).succ)) (needle hash answer)=true := by
  cases k with
  | none => cases answer <;> rfl
  | some k =>
    cases answer with
    | pending => rfl
    | absent => cases ok
    | known y =>
      have eq : k=y := by simpa [keep] using ok
      subst y; simp [needle,StableCandidatePostings.keep]

abbrev Table := StableCandidatePostings.Table Nat

def build (hash : Key → Fin n) (allow : Allow) (heads : List (List Atom)) (q : Probe) : Table :=
  StableCandidatePostings.prepare (posting hash allow heads.toArray q) (List.range heads.length)
def probe (hash : Key → Fin n) (t : Table) (r : Answer) :=
  StableCandidatePostings.probe id t (needle hash r)

theorem one_posting (hash : Key → Fin n) (allow : Allow) (heads : List (List Atom)) (q : Probe) (reply : Answer) :
    probe hash (build hash allow heads q) reply =
      (List.range heads.length).filter (fun i => StableCandidatePostings.keep
        (posting hash allow heads.toArray q i) (needle hash reply)) :=
  StableCandidatePostings.probe_exact _ id _ List.pairwise_lt_range _

def compiled (hash : Key → Fin n) (allow : Allow) (heads : List (List Atom)) (axes : List Probe) :=
  axes.map (fun q => (q,build hash allow heads q))

def indices (hash : Key → Fin n) (width : Nat) (tables : List (Probe × Table)) (reply : Probe → Answer) : List Nat :=
  match tables with
  | [] => List.range width
  | (key,t)::rest =>
    let masks := rest.map fun (q,p) => Std.HashSet.ofList (probe hash p (reply q))
    (probe hash t (reply key)).filter (fun i => masks.all (fun seen => seen.contains i))


private theorem filter_exact {A B : Type} (ls : List A) (take_ : A → Bool) (f : A → Option B)
    (kept : ∀ a ∈ ls, ∀ b, f a=some b → take_ a=true) :
    (ls.filter take_).filterMap f=ls.filterMap f := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih (fun x mem => kept x (List.mem_cons_of_mem _ mem))
    cases h : f a with
    | none => cases z : take_ a <;> simp [z,h,tail]
    | some b => simp [kept a (List.mem_cons_self ..) b h,h,tail]

def offerAt {A : Type} (ss : Array Slot) (visit : Slot → Option A) (i : Nat) := (ss[i]?).bind visit

def collect {A : Type} (hash : Key → Fin n) (tables : List (Probe × Table)) (ss : List Slot) (visit : Slot → Option A)
    (reply : Probe → Answer) := (indices hash ss.length tables reply).filterMap (offerAt ss.toArray visit)

def offers (hash : Key → Fin n) (tables : List (Probe × Table)) (ss : List Slot) (vs : List Atom) (reply : Probe → Answer) :=
  collect hash tables ss (select vs) reply

private theorem full {A : Type} (ss : List Slot) (visit : Slot → Option A) :
    (List.range ss.length).filterMap (offerAt ss.toArray visit)=ss.filterMap visit := by
  have eq : gather ss (List.range ss.length)=ss := PeTTaRelativeClauseOrder.gather_all ss
  unfold offerAt
  simpa only [gather,List.filterMap_filterMap] using congrArg (List.filterMap visit) eq

theorem collect_exact {A : Type} (hash : Key → Fin n) (allow : Allow) (ss : List Slot) (visit : Slot → Option A)
    (axes : List Probe) (reply : Probe → Answer)
    (law : ∀ q ∈ axes, ∀ i s, ss[i]?=some s → ∀ value, visit s=some value →
      keep (field allow i s.2.arguments q) (reply q)=true) :
    collect hash (compiled hash allow (shape ss) axes) ss visit reply=ss.filterMap visit := by
  rw [← full ss visit]
  cases axes with
  | nil => rfl
  | cons q qs =>
    unfold collect; simp only [compiled,List.map_cons,indices,one_posting,List.filter_filter]
    simp only [shape,List.length_map]
    apply filter_exact
    intro i mem h hit
    obtain ⟨s,get,issued⟩ := Option.bind_eq_some_iff.mp hit
    have orig : ss[i]?=some s := by simpa using get
    have row (axis : Probe) (used : axis ∈ q::qs) : StableCandidatePostings.keep
        (posting hash allow (shape ss).toArray axis i) (needle hash (reply axis))=true := by
      simpa [posting,shape,orig] using hashed_safe hash _ _ (law axis used i s orig h issued)
    simp only [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro set present
      obtain ⟨⟨a,t⟩,inside,rfl⟩ := List.mem_map.mp present
      obtain ⟨axis,member,same⟩ := List.mem_map.mp inside
      cases same
      rw [Std.HashSet.contains_ofList,List.contains_iff_mem,one_posting]
      exact List.mem_filter.mpr ⟨by simpa [shape] using mem,row _ (List.mem_cons_of_mem _ member)⟩
    · exact row q (List.mem_cons_self ..)

theorem exact (hash : Key → Fin n) (allow : Allow) (ss : List Slot) (vs : List Atom) (axes : List Probe)
    (reply : Probe → Answer) (live : ∀ q ∈ axes, reply q=.pending ∨ reply q=question q vs) :
    offers hash (compiled hash allow (shape ss) axes) ss vs reply=ss.filterMap (select vs) :=
  collect_exact hash allow ss _ axes reply (fun q mem i _ _ _ hit => field_sound allow i q hit _ (live q mem))

/-- Compile from patterns and relative traversal ordinals only. In
particular, changing a body cannot make a returned hit stale. -/
def preindex (hash : Key → Fin n) (allow : Allow) (p : PeTTaRelativeClauseOrder.Prepared) (axes : List Probe) :=
  compiled hash allow (gather p.heads p.order) axes

def enter (hash : Key → Fin n) (p : PeTTaRelativeClauseOrder.Prepared) (tables : List (Probe × Table))
    (log : PeTTaHeadReplayAdmission.Recorded) (atoms : List Atom) (head : String) (vs : List Atom)
    (reply : Probe → Answer) :=
  PeTTaRelativeClauseOrder.enterWith p log atoms head vs (fun slots => offers hash tables slots vs reply)

theorem enter_exact (hash : Key → Fin n) (allow : Allow) (p : PeTTaRelativeClauseOrder.Prepared) (axes : List Probe)
    (log : PeTTaHeadReplayAdmission.Recorded) (atoms : List Atom) (head : String) (vs : List Atom)
    (reply : Probe → Answer) (live : ∀ q ∈ axes, reply q=.pending ∨ reply q=question q vs) :
    enter hash p (preindex hash allow p axes) log atoms head vs reply =
      PeTTaRelativeClauseOrder.execute p log atoms head vs := by
  by_cases same : shape (named atoms head)=p.heads
  · have sh : shape (gather (named atoms head) p.order)=gather p.heads p.order := by
      rw [← same]; exact PeTTaRelativeClauseOrder.gather_map _ _ _
    simp only [enter,PeTTaRelativeClauseOrder.execute,PeTTaRelativeClauseOrder.enterWith,preindex,← sh,exact hash allow _ vs axes reply live]
  · simp [enter,PeTTaRelativeClauseOrder.execute,PeTTaRelativeClauseOrder.enterWith,same]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClausePostings

