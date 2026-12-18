module

public import Mettapedia.GSLT.Compilation.Correctness.DependentListings
public import Mettapedia.GSLT.Compilation.Correctness.DependentLogTransport

/-!
# Translating a dependent execution through derived rules

A ticket in the submitted log gives an actual rule instance, with its
arguments, scope and ordered child requests. Interpret that instance
by a target derivation relative to the images of those children. Read
the original instructions backwards to recover their nesting. Each
child is substituted at the citation positions used by its parent.
A parent can ignore an argument or use it more than once.

`translate` enumerates checked choices. The direct checker
`install` accepts exactly the combinations eventually offered. Both
retain the choices of the original uses even for an erased argument.
`along` lifts this construction to arbitrary representatives between
filtered diagrams of public dependent inference stages. The judgment
is natural. Separate translations can choose different proofs of it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Hosting.Premises
open Hosting.Premises.ReturnReplay (Move)
open CallReturn (Frame Body)
open Public (inputs)
open Direct (Instruction)

namespace Graft

variable {L K : Language} {book : Book L} {q : Request L.judgments} {xs : Record L}
abbrev Stack (L : Language) := List (Frame (Request L.judgments) Unit Packet)

def Runs (book : Book L) (before : Direct.State L) (xs : Record L) (after : Direct.State L) :=
  ∃ k, ReturnReplay.replay (reader L) book (fun _ _ => 1) xs before = some (after,k)

theorem review_iff : review L book q xs ↔
    Runs book ⟨.call q,[]⟩ xs ⟨.returned (),[]⟩ := by
  constructor
  · intro ok
    unfold review at ok
    split at ok
    · exact ⟨_,by assumption⟩
    · contradiction
  · rintro ⟨_,ok⟩
    simp [review,ok]

variable {s u v : Direct.State L} {m : Instruction L} {ys : Record L}

theorem Runs.single (h : ReturnReplay.step (reader L) book s m = some u) :
    Runs book s [m] u :=
  ⟨1,by simp [ReturnReplay.replay,h]⟩

theorem Runs.append (a : Runs book s xs u) (b : Runs book u ys v) :
    Runs book s (xs ++ ys) v := by
  obtain ⟨i,left⟩ := a
  obtain ⟨j,right⟩ := b
  exact ⟨i+j,by rw [ReturnReplay.replay_append,left]; simp [right]⟩

def under (s : Direct.State L) (extra : Stack L) : Direct.State L :=
  ⟨s.control,s.stack ++ extra⟩

theorem under_step (extra : Stack L) (h : ReturnReplay.step (reader L) book s m = some u) :
    ReturnReplay.step (reader L) book (under s extra) m = some (under u extra) := by
  obtain ⟨act,stack⟩ := s
  cases act with
  | call q =>
    cases m <;> try contradiction
    case enter ticket =>
      simp only [ReturnReplay.step,under] at h ⊢
      cases e : (reader L).clause q ticket with
      | none => rw [e] at h; contradiction
      | some p => rw [e] at h; cases h; rfl
    case cite pos req value =>
      simp only [ReturnReplay.step,under] at h ⊢
      split at h <;> try contradiction
      rename_i e; rw [ite_eq_left e]; cases h; rfl
  | run b =>
    cases b <;> cases m <;> try contradiction
    all_goals
      simp only [under,ReturnReplay.step] at h ⊢
      split at h <;> try contradiction
      rename_i e; rw [ite_eq_left e]; cases h; rfl
  | returned value =>
    cases stack with
    | nil => cases m <;> contradiction
    | cons k ks =>
      cases m <;> try contradiction
      case pop a =>
        simp only [under,ReturnReplay.step,List.cons_append] at h ⊢
        split at h <;> try contradiction
        rename_i e; rw [ite_eq_left e]; cases h; rfl

theorem Runs.underStack (a : Runs book s xs u) (extra : Stack L) :
    Runs book (under s extra) xs (under u extra) := by
  induction xs generalizing s with
  | nil => obtain ⟨k,ok⟩ := a; cases ok; exact ⟨0,rfl⟩
  | cons m xs ih =>
    obtain ⟨k,h⟩ := a
    rw [ReturnReplay.replay] at h
    obtain ⟨middle,seen,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,cost⟩,ok,endEq⟩ := Option.bind_eq_some_iff.mp tail
    cases endEq
    exact (Runs.single (under_step extra seen)).append (ih ⟨_,ok⟩)

/-- Replace each local premise reference by its own supplied proof,
using the ordered occurrence number. -/
def plug (proofs : List (Record L)) (xs : Record L) : Record L :=
  xs.flatMap fun move =>
    match move with
    | .cite i _ _ => proofs[i]?.getD []
    | _ => [move]

variable {requests : List (Request L.judgments)} {proofs : List (Record L)}

def Proves (book : Book L) (qs : List (Request L.judgments)) (ps : List (Record L)) :=
  List.Forall₂ (fun q p => review L book q p = true) qs ps

theorem Proves.at_index {i : ℕ} (supplied : Proves book requests proofs)
    (seen : (inputs L requests)[i]? = some (q,())) :
    ∃ p, proofs[i]? = some p ∧ review L book q p := by
  have found : requests[i]? = some q := by simpa [inputs] using seen
  clear seen
  induction supplied generalizing i with
  | nil => simp at found
  | cons yes _ ih =>
    cases i with
    | zero => cases found; exact ⟨_,rfl,yes⟩
    | succ i => exact ih found

theorem graft_step (valid : Proves book requests proofs)
    (h : ReturnReplay.step (reader L) (inputs L requests) s m = some u) :
    Runs book s (plug proofs [m]) u := by
  cases m with
  | cite i r value =>
    cases value
    obtain ⟨ctrl,stack⟩ := s
    cases ctrl with
    | call q =>
      simp only [ReturnReplay.step,reader,decide_eq_true_eq] at h
      split at h <;> try contradiction
      rename_i seen
      cases h
      obtain ⟨rfl,atIndex⟩ := seen
      obtain ⟨p,hp,good⟩ := valid.at_index atIndex
      simp only [plug,List.flatMap_cons,List.flatMap_nil,List.append_nil,hp,Option.getD_some]
      exact (review_iff.mp good).underStack stack
    | _ => simp [ReturnReplay.step] at h
  | _ =>
    apply Runs.single
    obtain ⟨act,stack⟩ := s
    cases act with
    | call => exact h
    | run body => cases body <;> exact h
    | returned => cases stack <;> exact h

theorem graft (valid : Proves book requests proofs)
    (h : review L (inputs L requests) q xs) :
    review L book q (plug proofs xs) := by
  suffices ∀ {s u : Direct.State L} {xs : Record L}, Runs (inputs L requests) s xs u →
      Runs book s (plug proofs xs) u from review_iff.mpr (this (review_iff.mp h))
  intro s u log
  induction log generalizing s with
  | nil => intro t; obtain ⟨_,ok⟩ := t; cases ok; exact ⟨0,rfl⟩
  | cons m ms ih =>
    rintro ⟨k,h⟩
    rw [ReturnReplay.replay] at h
    obtain ⟨middle,seen,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,cost⟩,ok,endEq⟩ := Option.bind_eq_some_iff.mp tail
    cases endEq
    simpa only [plug,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      (graft_step valid seen).append (ih ⟨_,ok⟩)

#print axioms graft

variable (f : Templates L.judgments K.judgments)

def premises (t : Ticket L) := (activate L t.citation).obligations.children.map f.request

def Local (t : Ticket L) (plan : Record K) :=
  review K (inputs K (premises f t)) (f.request (activate L t.citation).result) plan

theorem at_use (h : Realizes (L := L) (K := K) f) (t : Ticket L) (ok : Direct.Passed t) :
    ∃ plan, Local f t plan := by
  have valid : Valid L.entry (activate L t.citation).obligations.checks :=
    (replay_iff ..).mp ⟨_,ok⟩
  have formed : ∀ q ∈ premises f t, Valid K.entry q.guards := by
    intro q inside
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp inside
    apply h.toTyped.guards
    generalize t.citation = id at valid seen
    cases id with
    | hypothesis => cases seen
    | rule => exact fun g mem => valid g (instance_covers _ _ _ _ x seen g mem)
  apply (Public.review_open K _ formed _).mpr
  unfold premises
  generalize t.citation = id at valid ⊢
  cases id with
  | hypothesis Γ hs i =>
    have inside : (hs.get i) ∈ hs := List.get_mem _ _
    exact .hypothesis (Γ.mapConst f.names) (hs.map f.call) _
      (List.mem_map_of_mem inside) (h.toTyped.guards valid)
  | rule i Γ hs σ => exact h.rule i Γ hs σ valid

abbrev Job (L : Language) := Body (Request L.judgments) Unit Packet

def todo : Job L → List (Request L.judgments)
  | .invoke q next => q :: todo (next ())
  | .check _ b => todo b
  | _ => []

theorem todo_children (qs : List (Request L.judgments)) : todo (L := L) (children qs) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [children,todo,ih]

def pending (s : Direct.State L) :=
  let rest := s.stack.flatMap (fun k => todo (L := L) (k ()))
  match s.control with
  | .call q => q :: rest
  | .run b => todo (L := L) b ++ rest
  | .returned _ => rest

def transportBook (b : Book L) : Book K := b.map fun p => (f.request p.1,p.2)

/-- A signed rule use can be implemented by a whole target derivation
relative to the images of its ordered premises. All choices remain
available to the enumeration, including ignoring and reusing a child. -/
def plans (t : Ticket L) (r : ℕ) :=
  (List.range (r+1)).filterMap fun n =>
    ((Listing.records K).atRank n).filter (Local f t)

theorem plans_iff (t : Ticket L) (p : Record K) :
    Local f t p ↔ ∃ k, ∀ n ≥ k, p ∈ plans f t n := by
  constructor
  · intro yes
    obtain ⟨i,atI⟩ := (Listing.records K).reaches p
    exact ⟨i,fun n le => List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (by omega),
      Option.filter_eq_some_iff.mpr ⟨atI,yes⟩⟩⟩
  · rintro ⟨k,ready⟩
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp (ready k le_rfl)
    exact (Option.filter_eq_some_iff.mp h).2

#print axioms at_use
#print axioms plans_iff

/-- Keep the open proof of every rule application in source order.
The other instructions require no choice. -/
def Allowed : Instruction L → Record K → Prop
  | .enter t,p => Local f t p
  | _,p => p = []

def offers (r : ℕ) : Instruction L → List (Record K)
  | .enter t => plans f t r
  | _ => [[]]

def schedules (r : ℕ) (xs : Record L) := (xs.map (offers f r)).sections

theorem offered {m : Instruction L} {p : Record K} {n : ℕ} (hit : p ∈ offers f n m) :
    Allowed f m p := by
  cases m with
  | enter t =>
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp hit
    exact (Option.filter_eq_some_iff.mp h).2
  | _ => exact List.mem_singleton.mp hit

theorem schedules_ok {ps : List (Record K)} {r : ℕ}
    (seen : ps ∈ schedules f r xs) : List.Forall₂ (Allowed f) xs ps := by
  rw [schedules,List.mem_sections,List.forall₂_map_right_iff] at seen
  induction seen with
  | nil => exact .nil
  | cons h _ ih => exact .cons (offered f h) ih

theorem scheduled {ps : List (Record K)} (ok : List.Forall₂ (Allowed f) xs ps) :
    ∃ k, ∀ n ≥ k, ps ∈ schedules f n xs := by
  simp only [schedules,List.mem_sections,List.forall₂_map_right_iff]
  induction ok with
  | nil => exact ⟨0,fun _ _ => .nil⟩
  | @cons m p ms ps h _ ih =>
    obtain ⟨i,tail⟩ := ih
    have head : ∃ k, ∀ n ≥ k, p ∈ offers f n m := by
      cases m with
      | enter t => exact (plans_iff f t p).mp h
      | _ => exact ⟨0,fun _ _ => List.mem_singleton.mpr h⟩
    obtain ⟨j,front⟩ := head
    exact ⟨max i j,fun n le => .cons (front n ((le_max_right ..).trans le))
      (tail n ((le_max_left ..).trans le))⟩

theorem exists_schedule (h : Realizes (L := L) (K := K) f)
    (checked : review L book q xs) :
    ∃ ps, List.Forall₂ (Allowed f) xs ps := by
  have go (ms : Record L) (sub : ms ⊆ xs) : ∃ ps, List.Forall₂ (Allowed f) ms ps := by
    induction ms with
    | nil => exact ⟨[],.nil⟩
    | cons m ms ih =>
      obtain ⟨tail,rest⟩ := ih (fun {_} yes => sub (List.mem_cons_of_mem _ yes))
      cases m with
      | enter t =>
        obtain ⟨plan,ok⟩ := at_use f h t (Direct.used checked (sub List.mem_cons_self))
        exact ⟨plan::tail,.cons ok rest⟩
      | _ => exact ⟨[]::tail,.cons rfl rest⟩
  exact go xs (fun {_} p => p)

/-- A reverse pass through the original trace assembles the children
before substituting them into the selected open proof of their parent.
Caller citations keep their original index. -/
def combine (m : Instruction L) (plan : Record K) (ps : List (Record K)) :=
  match m with
  | .enter t =>
      let n := (activate L t.citation).obligations.children.length
      plug (ps.take n) plan :: ps.drop n
  | .cite index q u => [.cite index (f.request q) u] :: ps
  | _ => ps

def assemble (xs : Record L) (parts : List (Record K)) :=
  (xs.zip parts).foldr (fun step => combine f step.1 step.2) []

theorem split {head tail : List (Request L.judgments)} (h : Proves book (head ++ tail) proofs) :
    Proves book head (proofs.take head.length) ∧ Proves book tail (proofs.drop head.length) := by
  induction head generalizing proofs with
  | nil => exact ⟨.nil,h⟩
  | cons q qs ih =>
    cases h with
    | cons yes rest =>
      obtain ⟨a,b⟩ := ih rest
      exact ⟨.cons yes a,b⟩

theorem assemble_step {s u : Direct.State L} {m : Instruction L} {plan : Record K}
    {rest : List (Record K)} (permitted : Allowed f m plan)
    (step : ReturnReplay.step (reader L) book s m = some u)
    (ready : Proves (transportBook f book) ((pending u).map f.request) rest) :
    Proves (transportBook f book) ((pending s).map f.request) (combine f m plan rest) := by
  obtain ⟨ctrl,stack⟩ := s
  cases ctrl with
  | call r =>
    cases m <;> try contradiction
    case enter ticket =>
      simp only [ReturnReplay.step,reader] at step
      split at step <;> try contradiction
      rename_i called
      cases step
      subst r
      simp only [pending,instructions,todo,todo_children,List.map_append] at ready
      obtain ⟨parts,rest⟩ := split ready
      rw [List.length_map] at parts rest
      exact .cons (graft parts permitted) rest
    case cite i req val =>
      cases val
      simp only [ReturnReplay.step,reader,decide_eq_true_eq] at step
      split at step <;> try contradiction
      rename_i seen; cases step
      obtain ⟨rfl,atIndex⟩ := seen
      refine .cons ?_ ready
      exact review_iff.mpr (Runs.single (by simp [reader,ReturnReplay.step,transportBook,atIndex]))
  | run body =>
    cases body <;> cases m <;> try contradiction
    all_goals
      simp only [ReturnReplay.step] at step
      split at step <;> try contradiction
      cases step
      exact ready
  | returned v =>
    cases stack with
    | nil => cases m <;> contradiction
    | cons k ks =>
      cases m <;> try contradiction
      case pop val =>
        cases v
        cases val
        cases step
        exact ready

theorem assembled {s : Direct.State L} {ps : List (Record K)}
    (alignment : List.Forall₂ (Allowed f) xs ps)
    (ok : Runs book s xs ⟨.returned (),[]⟩) :
    Proves (transportBook f book) ((pending s).map f.request) (assemble f xs ps) := by
  induction alignment generalizing s with
  | nil =>
    obtain ⟨_,ok⟩ := ok
    cases ok
    exact .nil
  | cons head _ ih =>
    obtain ⟨_,h⟩ := ok
    rw [ReturnReplay.replay] at h
    obtain ⟨middle,seen,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,cost⟩,ok,endEq⟩ := Option.bind_eq_some_iff.mp tail
    cases endEq
    exact assemble_step f head seen (ih ⟨_,ok⟩)

/-- Record both the local translation at every original use and
the assembled replay log. Erasure in a later rule cannot remove
a requirement that its source children are valid. -/
def Image (book : Book L) (q : Request L.judgments) (xs : Record L)
    (plans : List (Record K)) (out : Record K) :=
  review L book q xs ∧ List.Forall₂ (Allowed f) xs plans ∧ assemble f xs plans = [out]

theorem complete {ps : List (Record K)} (ok : review L book q xs)
    (all : List.Forall₂ (Allowed f) xs ps) :
    ∃ ys, Image f book q xs ps ys ∧ review K (transportBook f book) (f.request q) ys := by
  have ready := assembled f all (review_iff.mp ok)
  generalize he : assemble f xs ps = answer at ready
  change Proves (transportBook f book) [f.request q] answer at ready
  cases ready with
  | cons head rest =>
    cases rest
    exact ⟨_,⟨ok,all,he⟩,head⟩

theorem sound {ps : List (Record K)} {out : Record K} (h : Image f book q xs ps out) :
    review K (transportBook f book) (f.request q) out := by
  obtain ⟨ys,⟨_,_,eq⟩,checked⟩ := complete f h.1 h.2.1
  cases (List.cons.inj (h.2.2.symm.trans eq)).1
  exact checked

def translate (book : Book L) (q : Request L.judgments) (xs : Record L) (rank : ℕ) :=
  if review L book q xs then
    (schedules f rank xs).filterMap fun parts =>
      match assemble f xs parts with
      | [ys] => some (parts,ys)
      | _ => none
  else []

theorem translate_iff (ps : List (Record K)) (out : Record K) :
    Image f book q xs ps out ↔ ∃ k, ∀ n ≥ k, (ps,out) ∈ translate f book q xs n := by
  constructor
  · rintro ⟨given,alignment,eq⟩
    obtain ⟨k,ready⟩ := scheduled f alignment
    refine ⟨k,fun n le => ?_⟩
    rw [translate,ite_eq_left given]
    exact List.mem_filterMap.mpr ⟨ps,ready n le,by rw [eq]⟩
  · rintro ⟨k,ready⟩
    have h := ready k le_rfl
    unfold translate at h
    split at h
    · rename_i checked
      obtain ⟨data,listed,carried⟩ := List.mem_filterMap.mp h
      split at carried <;> try contradiction
      cases carried
      exact ⟨checked,schedules_ok f listed,by assumption⟩
    · contradiction

/-- An arbitrary open interpretation of dependent rules admits
executable translation of every accepted source log. A direct map
is unnecessary. -/
theorem eventual (h : Realizes (L := L) (K := K) f)
    (checked : review L book q xs) :
    ∃ ps out k, (∀ n ≥ k, (ps,out) ∈ translate f book q xs n) ∧
      review K (transportBook f book) (f.request q) out := by
  obtain ⟨ps,ok⟩ := exists_schedule f h checked
  obtain ⟨ys,image,replayed⟩ := complete f checked ok
  obtain ⟨k,found⟩ := (translate_iff f ps ys).mp image
  exact ⟨ps,ys,k,found,replayed⟩

#print axioms sound
#print axioms translate_iff
#print axioms eventual

/-- Check proposed local readings without searching. The rows follow
the source moves, so two occurrences of the same ticket can choose
different open proofs. -/
def verifyPart : Instruction L → Record K → Bool
  | .enter t,p => Local f t p
  | _,p => p.isEmpty

def install (book : Book L) (q : Request L.judgments) (xs : Record L)
    (ps : List (Record K)) : Option (Record K) :=
  if review L book q xs && xs.length == ps.length &&
      (xs.zip ps).all (fun p => verifyPart f p.1 p.2) then
    match assemble f xs ps with
    | [ys] => some ys
    | _ => none
  else none

theorem verifyPart_iff (m : Instruction L) (p : Record K) :
    verifyPart f m p ↔ Allowed f m p := by
  cases m <;> simp [verifyPart,Allowed]

theorem install_iff (ps : List (Record K)) (out : Record K) :
    install f book q xs ps = some out ↔ Image f book q xs ps out := by
  have agreement : (xs.length = ps.length ∧ (xs.zip ps).all (fun p => verifyPart f p.1 p.2)) ↔
      List.Forall₂ (Allowed f) xs ps := by
    induction xs generalizing ps with
    | nil => cases ps <;> simp
    | cons x xs ih =>
      cases ps with
      | nil => simp
      | cons p ps =>
        simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.all_cons,
          Bool.and_eq_true,verifyPart_iff,List.forall₂_cons,← ih]
        exact and_left_comm
  unfold install
  constructor
  · intro yes
    split at yes
    · rename_i good
      simp only [Bool.and_eq_true,beq_iff_eq,and_assoc,agreement] at good
      split at yes <;> try contradiction
      cases yes
      exact ⟨good.1,good.2,by assumption⟩
    · contradiction
  · rintro ⟨h,u,eq⟩
    split
    · rw [eq]
    · rename_i bad
      simp only [Bool.and_eq_true,beq_iff_eq,and_assoc,agreement] at bad
      exact False.elim (bad ⟨h,u⟩)

theorem found (ps : List (Record K)) (out : Record K) :
    install f book q xs ps = some out ↔
      ∃ k, ∀ n ≥ k, (ps,out) ∈ translate f book q xs n :=
  (install_iff ..).trans (translate_iff ..)

#print axioms found

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Public (Stage Fact systems interpret)

noncomputable section

variable {X Y : IndDiagram Stage}

abbrev resultAt (X : IndDiagram Stage) (i : X.I) (q : Fact (X.F.obj i).language) :=
  InferenceTheory.inject (X.F ⋙ systems) i q

/-- Arbitrary ind-morphisms of dependent inference stages, including
maps given by derived rules. For each representative, the program
constructs a replay of the image of the given source execution. -/
theorem along {m : X.value ⟶ Y.value} {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}
    (leg : Represents m i j a) (q : Fact (X.F.obj i).language)
    {log : Record (X.F.obj i).language} (checked : review _ #[] q.val log) :
    ∃ ps out k, (∀ n ≥ k, (ps,out) ∈ translate a.val #[] q.val log n) ∧
      install a.val #[] q.val log ps = some out ∧
      review _ #[] (interpret a q).val out ∧
      resultAt Y j (interpret a q) =
        (InferenceTheory.transport (IndDiagram.mapHom systems m)).map (resultAt X i q) := by
  obtain ⟨ps,out,k,ready,accepted⟩ := eventual a.val a.property checked
  exact ⟨ps,out,k,ready,(found ..).mpr ⟨k,ready⟩,
    by simpa [transportBook,interpret] using accepted,
    (InferenceTheory.transport_inject (leg.map systems) q).symm⟩

/-- Two representatives can construct different proofs. Eventually
their whole judgments, including the assumptions, coincide. -/
theorem agree {m : X.value ⟶ Y.value} {i : X.I} {j l : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i ⟶ Y.F.obj l}
    (first : Represents m i j a) (second : Represents m i l b)
    (q : Fact (X.F.obj i).language) :
    ∃ (r : Y.I) (u : j ⟶ r) (v : l ⟶ r),
      interpret (Y.F.map u) (interpret a q) = interpret (Y.F.map v) (interpret b q) := by
  obtain ⟨r,u,v,e⟩ := (second.iff _).mp first
  refine ⟨r,u,v,Subtype.ext ?_⟩
  have eq := congrArg (fun t => (interpret t q).val) e
  exact (a.val.composite_request (Y.F.map u).val q.val).symm.trans
    (eq.trans (b.val.composite_request (Y.F.map v).val q.val))

#print axioms along
#print axioms agree
end

end Graft
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
