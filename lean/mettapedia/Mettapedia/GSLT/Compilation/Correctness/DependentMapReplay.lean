module

public import Mettapedia.GSLT.Compilation.Correctness.DependentDirectMaps
public import Mettapedia.GSLT.Compilation.Correctness.DependentRecords

/-!
# Reading a dependent interpretation and transporting its proof

The names port0, port1, ... denote the source arguments in declaration
order. A template can use them more than once, under a binder, or in a
later dependent field. Actual binder names take lexical precedence.

Transport maps every citation and every caller frame. Only the typing
evidence for the receiving context is synthesized anew. The ordinary
proposal is backed by an enumeration of formation receipts.

Each accepted source log has a receiving log at all sufficiently
large ranks for an approved interpretation. The simulation includes
calls still on the stack, ordered children and references into a book
of earlier answers. One common bound works for a finite submission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Hosting.Premises
open Hosting.Premises.ReturnReplay (Move)

namespace Direct

variable {L K : Language} {n : Nat}

/-- The list of rule images is in source order. The target position
identifies a rule even when its label is shared by several declarations. -/
structure Data where
  judgments : List (String × Judgments.Call)
  instances : List (Nat × List Pattern)

def ports (e : Entry) (n : Nat) : Names n := fun x =>
  match (List.finRange n).find? (fun i => x == s!"port{i.val}") with
  | none => (globals e x).map liftClosed
  | some i => some (.var i.rev)

def header (L K : Language) (data : Data) (i : Fin L.judgments.length) :
    Option (Call K.judgments (L.judgments.get i).count) := do
  let src := L.judgments.get i
  readCall K.entry K.judgments (ports K.entry src.count) (← data.judgments.lookup src.header.name)

def instanceAt (L K : Language) (data : Data) (i : Index L) : Option (Image L K i) := do
  let (j,args) ← data.instances[i.val]?
  if available : j < K.instructions.length then
    let pos : Index K := ⟨j,available⟩
    let values ← expressions K.entry (ports K.entry (atIndex L i).size) args
    return ⟨pos,← vector (atIndex K pos).size values⟩
  else none

def collect {k : Nat} {A : Fin k → Type} (f : (i : Fin k) → Option (A i)) :
    Option ((i : Fin k) → A i) :=
  if all : (List.finRange k).all (fun i => (f i).isSome) then
    some fun i => (f i).get (List.all_eq_true.mp all i (List.mem_finRange _))
  else none

def read (L K : Language) (data : Data) (names : DeclName → DeclName := fun x => x) :
    Option (Direct L K) := do
  guard (data.judgments.map Prod.fst).Nodup
  guard (data.judgments.length == L.judgments.length)
  guard (data.instances.length == L.instructions.length)
  return ⟨⟨names,← collect (header L K data)⟩,← collect (instanceAt L K data)⟩

variable (d : Direct L K)

def citation : Citation L → Citation K
  | .hypothesis Γ hs i => .hypothesis (Γ.mapConst d.templates.names) (hs.map d.templates.call)
      ⟨i.val,by simp⟩
  | .rule i Γ hs σ => .rule (d.image i).position (Γ.mapConst d.templates.names)
      (hs.map d.templates.call) (d.templates.apply σ (d.image i).arguments)

theorem at_citation (ok : d.compares) (id : Citation L) :
    d.templates.request (activate L id).result = (activate K (d.citation id)).result := by
  cases id with
  | hypothesis Γ hs i => simp [citation,activate,Templates.request]
  | rule i Γ hs σ =>
    have same := List.all_eq_true.mp ok i (List.mem_finRange _)
    have head : d.templates.call (atIndex L i).conclusion =
        (atIndex K (d.image i).position).conclusion.atSub (d.image i).arguments :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp same).1
    simp only [activate,citation,instantiate,Templates.request,d.templates.agrees head σ]

abbrev Instruction (L : Language) := Move (Request L.judgments) Unit (Ticket L)

/-- These are checks on the two signatures and the finite set of
generic images. No premise concerns the log to be translated. -/
structure Approved : Prop where
  typed : Typed (L := L) (K := K) d.templates
  instances : Valid K.entry d.checks
  compared : d.compares

theorem approved_iff (source : Formed L) :
    (∃ h, d.verify h) ↔ d.Approved := by
  constructor
  · rintro ⟨h,ok⟩
    obtain ⟨⟨t,c⟩,v⟩ := by simpa only [Direct.verify,Bool.and_eq_true] using ok
    exact ⟨(Templates.verify_iff L K d.templates source).mp ⟨_,t⟩,(replay_iff _ _).mp ⟨_,v⟩,c⟩
  · rintro ⟨typed,valid,ok⟩
    obtain ⟨h,cert⟩ := (Templates.verify_iff L K d.templates source).mpr typed
    obtain ⟨t,check⟩ := (replay_iff _ _).mpr valid
    exact ⟨⟨h,t⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨cert,ok⟩,check⟩⟩

theorem carries (h : d.Approved) (id : Citation L) :
    Carries (L := L) (K := K) d.templates (activate L id).obligations
      (activate K (d.citation id)).obligations := by
  cases id with
  | hypothesis Γ hs i =>
    refine ⟨?_,rfl⟩
    intro ok
    have result := h.typed.guards (q := (activate L (.hypothesis Γ hs i)).result) ok
    rw [d.at_citation h.compared] at result
    exact result
  | rule i Γ hs σ =>
    have valid : Valid K.entry ((d.image i).checks d.templates) :=
      fun c mem => h.instances c (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,mem⟩)
    exact ((d.image i).carries _ h.typed valid
      (List.all_eq_true.mp h.compared _ (List.mem_finRange i)) Γ hs σ).2

#print axioms carries

abbrev State (L : Language) := CallReturn.State (Request L.judgments) Unit Packet

def Passed (t : Ticket L) :=
  replay L.entry (activate L t.citation).obligations.checks t.evidence

theorem used {book : Book L} {q : Request L.judgments} {log : Record L} {t : Ticket L}
    (ok : review L book q log) (inside : Move.enter t ∈ log) : Passed t := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp inside
  unfold review at ok
  split at ok
  · rename_i _ hit
    rw [ReturnReplay.replay_append] at hit
    obtain ⟨⟨⟨state,stack⟩,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,steps,ends⟩ := Option.bind_eq_some_iff.mp rest
    simp only [Option.pure_def, Option.some.injEq,Prod.mk.injEq] at ends
    obtain ⟨rfl,_⟩ := ends
    cases state with
    | call query =>
      rw [ReturnReplay.replay] at steps
      obtain ⟨reached,step,tail⟩ := Option.bind_eq_some_iff.mp steps
      simp only [ReturnReplay.step,reader] at step
      split at step <;> try contradiction
      cases step
      obtain ⟨⟨b,_⟩,continues,finished⟩ := Option.bind_eq_some_iff.mp tail
      cases after with
      | nil =>
        cases continues
        cases finished
      | cons a xs =>
        rw [ReturnReplay.replay] at continues
        obtain ⟨_,passed,_⟩ := Option.bind_eq_some_iff.mp continues
        cases a <;> try contradiction
        simp only [ReturnReplay.step,reader,instructions,Packet.verify] at passed
        unfold Passed
        by_contra miss
        simp [miss] at passed
    | _ => simp [ReturnReplay.replay,ReturnReplay.step] at steps
  · contradiction

/-- Fill the checks of the interpreted instance. All its parameters
and the entire stack of assumptions come from the citation. -/
def issue (rank : ℕ) (source : Ticket L) : Option (Ticket K) := do
  let id := d.citation source.citation
  return ⟨id,← resolveChecks K.entry (activate K id).obligations.checks rank⟩

theorem issued {rank : ℕ} {u : Ticket L} {v : Ticket K} (ok : d.issue rank u = some v) :
    v.citation = d.citation u.citation ∧ Passed v := by
  simp only [issue,Option.pure_def] at ok
  obtain ⟨e,good,same⟩ := Option.bind_eq_some_iff.mp ok
  cases same
  exact ⟨rfl,resolves _ _ good⟩

theorem issues (h : d.Approved) (u : Ticket L) (yes : Passed u) :
    ∃ k, ∀ n ≥ k, ∃ v, d.issue n u = some v := by
  have valid := (d.carries h u.citation).valid ((replay_iff ..).mp ⟨_,yes⟩)
  obtain ⟨k,ready⟩ := (resolves_iff ..).mp valid
  refine ⟨k,fun n le => ?_⟩
  obtain ⟨w,ok⟩ := ready n le
  exact ⟨⟨_,w⟩,by simp [issue,ok]⟩

#print axioms used
#print axioms issues

abbrev Pending (L : Language) := List (List (Request L.judgments))

def frames (tasks : Pending L) :=
  tasks.map fun qs => fun _ : Unit => children qs

def taskMap (s : Pending L) : Pending K := s.map (List.map d.templates.request)

def bookMap (b : Book L) : Book K := b.map fun p => (d.templates.request p.1,p.2)

/-- A pause can occur inside any call, or between entering a rule
and checking the evidence of its dependent substitution. -/
inductive Together : State L → State K → Prop where
  | ask (q : Request L.judgments) (s : Pending L) :
      Together ⟨.call q,frames s⟩ ⟨.call (d.templates.request q),frames (d.taskMap s)⟩
  | obligations (qs : List (Request L.judgments)) (s : Pending L) :
      Together ⟨.run (children qs),frames s⟩
        ⟨.run (children (qs.map d.templates.request)),frames (d.taskMap s)⟩
  | check (ps : Packet) (pt : Packet) (ok : pt.verify K.entry)
      (qs : List (Request L.judgments)) (s : Pending L) :
      Together ⟨.run (.check ps (children qs)),frames s⟩
        ⟨.run (.check pt (children (qs.map d.templates.request))),frames (d.taskMap s)⟩
  | returned (s : Pending L) :
      Together ⟨.returned (),frames s⟩ ⟨.returned (),frames (d.taskMap s)⟩

def move (rank : ℕ) : Instruction L → Option (Instruction K)
  | .enter t => (d.issue rank t).map Move.enter
  | .push q => some (.push (d.templates.request q))
  | .cite n q u => some (.cite n (d.templates.request q) u)
  | .test => some .test
  | .pop u => some (.pop u)
  | .yield u => some (.yield u)

def transport (fuel : Nat) (source : Record L) : Option (Record K) :=
  source.mapM (d.move fuel)

theorem length {fuel : Nat} {xs : Record L} {ys : Record K}
    (stored : d.transport fuel xs = some ys) : xs.length = ys.length :=
  (List.mapM_eq_some_iff_forall₂.mp stored).length_eq

/-- A successful read, interpretation and replay certify both the
open rule interpretation and the two particular derivations. -/
def transfer (fuel : Nat) (q : Request L.judgments)
    (source : Receipts L.declarations) (target : Receipts K.declarations)
    (log : Record L) : Option (Record K) := do
  guard (accept L q source log)
  guard (d.check fuel)
  let result ← d.transport fuel log
  guard (accept K (d.templates.request q) target result)
  return result

theorem transferred {fuel : Nat} {q : Request L.judgments}
    {source : Receipts L.declarations} {target : Receipts K.declarations}
    {log : Record L} {result : Record K}
    (ok : d.transfer fuel q source target log = some result) :
    Realizes (L := L) (K := K) d.templates ∧
      (Formed L ∧ Derives L q) ∧ (Formed K ∧ Derives K (d.templates.request q)) ∧
      log.length = result.length := by
  have hits : accept L q source log ∧ d.check fuel ∧
      d.transport fuel log = some result ∧ accept K (d.templates.request q) target result := by
    simpa [transfer,Option.bind_eq_some_iff] using ok
  have given := (accept_iff L q).mp ⟨source,log,hits.1⟩
  exact ⟨d.checked given.1 hits.2.1,given,
    (accept_iff K _).mp ⟨target,result,hits.2.2.2⟩,d.length hits.2.2.1⟩

theorem one (h : d.Approved) (book : Book L)
    {s s' : State L} {t : State K} {m : Instruction L} {v : Instruction K} {r : ℕ}
    (paired : d.Together s t) (moved : d.move r m = some v)
    (step : ReturnReplay.step (reader L) book s m = some s') :
    ∃ t', ReturnReplay.step (reader K) (d.bookMap book) t v = some t' ∧ d.Together s' t' := by
  cases paired with
  | ask q stack =>
    cases m <;> try contradiction
    case enter ticket =>
      simp only [move,Option.map_eq_some_iff] at moved
      obtain ⟨sent,issued,rfl⟩ := moved
      obtain ⟨eq,ok⟩ := d.issued issued
      simp only [ReturnReplay.step,reader] at step
      split at step <;> try contradiction
      rename_i called
      cases step
      have request : d.templates.request q = (activate K sent.citation).result := by
        rw [called,d.at_citation h.compared,eq]
      have pending := (d.carries h ticket.citation).calls
      rw [← eq] at pending
      simp only [ReturnReplay.step,reader,request,↓reduceIte]
      refine ⟨_,rfl,?_⟩
      rw [instructions,instructions,pending]
      apply Together.check
      exact ok
    case cite ix req val =>
      cases moved
      simp only [ReturnReplay.step,reader,decide_eq_true_eq] at step
      split at step <;> try contradiction
      rename_i valid
      cases step
      obtain ⟨rfl,found⟩ := valid
      refine ⟨_,?_,.returned stack⟩
      simp [ReturnReplay.step,reader,bookMap,found]
  | obligations qs stack =>
    cases qs with
    | nil =>
      cases m <;> try contradiction
      case yield u =>
        cases moved
        cases u
        cases step
        exact ⟨_,rfl,.returned stack⟩
    | cons q qs =>
      cases m <;> try contradiction
      case push claim =>
        cases moved
        simp only [ReturnReplay.step,reader,children,decide_eq_true_eq] at step
        split at step <;> try contradiction
        rename_i agree
        subst claim
        cases step
        refine ⟨_,?_,.ask q (qs::stack)⟩
        simp [ReturnReplay.step,reader,children,frames,taskMap]
  | check old fresh checked qs stack =>
    cases m <;> try contradiction
    case test =>
      cases moved
      simp only [ReturnReplay.step] at step
      split at step <;> try contradiction
      cases step
      exact ⟨_,by simp [ReturnReplay.step,reader,checked],.obligations qs stack⟩
  | returned stack =>
    cases stack with
    | nil => cases m <;> contradiction
    | cons qs stack =>
      cases m <;> try contradiction
      case pop value =>
        cases moved
        cases value
        cases step
        exact ⟨_,rfl,.obligations _ _⟩

theorem finish {x : State K} (h : d.Together ⟨.returned (),[]⟩ x) : x = ⟨.returned (),[]⟩ := by
  generalize he : ([] : List (CallReturn.Frame (Request L.judgments) Unit Packet)) = stk at h
  cases h with
  | returned tasks =>
    cases tasks with
    | nil => rfl
    | cons => contradiction

theorem sequence (h : d.Approved) (book : Book L)
    {s : State L} {t : State K} {n r : ℕ} {a : Record L} {b : Record K}
    (paired : d.Together s t) (moved : a.mapM (d.move r) = some b)
    (steps : ReturnReplay.replay (reader L) book (fun _ _ => 1) a s =
      some (⟨.returned (),[]⟩,n)) :
    ReturnReplay.replay (reader K) (d.bookMap book) (fun _ _ => 1) b t =
      some (⟨.returned (),[]⟩,n) := by
  have both := List.mapM_eq_some_iff_forall₂.mp moved
  clear moved
  induction both generalizing s t n with
  | nil =>
    cases steps
    rw [d.finish paired]
    rfl
  | cons ready _ ih =>
    rw [ReturnReplay.replay] at steps
    obtain ⟨after,hit,rest⟩ := Option.bind_eq_some_iff.mp steps
    obtain ⟨⟨last,k⟩,run,endEq⟩ := Option.bind_eq_some_iff.mp rest
    cases endEq
    obtain ⟨next,went,same⟩ := d.one h book paired ready hit
    rw [ReturnReplay.replay,went]
    exact Option.bind_eq_some_iff.mpr ⟨_,rfl,Option.bind_eq_some_iff.mpr ⟨_,ih same run,rfl⟩⟩

theorem reconstruct (h : d.Approved) {book : Book L} {q : Request L.judgments} {log : Record L}
    (checked : review L book q log) :
    ∃ k, ∀ n ≥ k, ∃ result, log.mapM (d.move n) = some result ∧
      review K (d.bookMap book) (d.templates.request q) result := by
  have possible (part : Record L) (sub : part ⊆ log) :
      ∃ k, ∀ n ≥ k, ∃ result, part.mapM (d.move n) = some result := by
    induction part with
    | nil => exact ⟨0,fun _ _ => ⟨[],rfl⟩⟩
    | cons a xs ih =>
      have first : ∃ k, ∀ n ≥ k, ∃ t, d.move n a = some t := by
        cases a with
        | enter ticket =>
          obtain ⟨k,yes⟩ := d.issues h ticket (used checked (sub List.mem_cons_self))
          refine ⟨k,fun n le => ?_⟩
          obtain ⟨t,ok⟩ := yes n le
          exact ⟨.enter t,by simp [move,ok]⟩
        | _ => exact ⟨0, fun _ _ => ⟨_,rfl⟩⟩
      obtain ⟨k,g⟩ := first
      obtain ⟨l,u⟩ := ih (fun {_} ok => sub (List.mem_cons_of_mem _ ok))
      refine ⟨max k l,fun n le => ?_⟩
      obtain ⟨t,a⟩ := g n ((le_max_left ..).trans le)
      obtain ⟨ys,b⟩ := u n ((le_max_right ..).trans le)
      exact ⟨t::ys,by simp [a,b]⟩
  obtain ⟨k,can⟩ := possible log (fun {_} ok => ok)
  refine ⟨k,fun n le => ?_⟩
  obtain ⟨result,moved⟩ := can n le
  refine ⟨result,moved,?_⟩
  unfold review at checked
  split at checked
  · rename_i _ steps
    have target := d.sequence h book (.ask q []) moved steps
    unfold review
    erw [target]
  · contradiction

#print axioms sequence
#print axioms reconstruct

theorem eventual_check {c : Certificate d} (ok : d.verify c) :
    ∃ k, ∀ n ≥ k, d.check n := by
  obtain ⟨⟨t,matched⟩,v⟩ := by simpa only [Direct.verify,Bool.and_eq_true] using ok
  obtain ⟨recognized,proved⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨a,fields⟩ := (resolves_iff K.entry (Templates.checks L K d.templates)).mp
    ((replay_iff ..).mp ⟨c.templates,proved⟩)
  obtain ⟨b,instances⟩ := (resolves_iff K.entry d.checks).mp
    ((replay_iff ..).mp ⟨c.instances,v⟩)
  refine ⟨max a b,fun n le => ?_⟩
  obtain ⟨x,hx⟩ := fields n ((le_max_left ..).trans le)
  obtain ⟨y,hy⟩ := instances n ((le_max_right ..).trans le)
  rw [Direct.check,hx,hy]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨recognized,resolves _ _ hx⟩,matched⟩,resolves _ _ hy⟩

theorem check_iff (source : Formed L) : d.Approved ↔ ∃ k, ∀ n ≥ k, d.check n := by
  rw [← d.approved_iff source]
  constructor
  · exact fun ⟨_,ok⟩ => d.eventual_check ok
  · rintro ⟨k,h⟩
    have ok := h k le_rfl
    unfold Direct.check at ok
    split at ok
    · exact ⟨_,ok⟩
    · contradiction

/-- The receiving log comes from this very source record. This
includes the original addresses of citations and the exact stack
of open assumptions. No proof search over alternate rules is needed. -/
theorem transfer_complete (ok : d.Approved)
    {q : Request L.judgments} {source : Receipts L.declarations}
    {target : Receipts K.declarations} {log : Record L}
    (given : accept L q source log)
    (registered : replay K.entry K.declarations target) :
    ∃ k, ∀ n ≥ k, ∃ result, d.transfer n q source target log = some result := by
  have formed := ((accept_iff L q).mp ⟨_,_,given⟩).1
  obtain ⟨i,checked⟩ := (d.check_iff formed).mp ok
  obtain ⟨j,moved⟩ := d.reconstruct ok (Bool.and_eq_true_iff.mp given).2
  refine ⟨max i j,fun n le => ?_⟩
  have verified := checked n ((le_max_left ..).trans le)
  obtain ⟨out,sent,valid⟩ := moved n ((le_max_right ..).trans le)
  have ready : accept K (d.templates.request q) target out :=
    Bool.and_eq_true_iff.mpr ⟨registered,by simpa [bookMap] using valid⟩
  have step : d.transport n log = some out := sent
  exact ⟨out,by simp [transfer,given,verified,ready,step]⟩

#print axioms check_iff
#print axioms transfer_complete

/-- Rebuild entries in their original order, preserving references
to earlier entries even if the request map identifies their contents. -/
def entries (rank : ℕ) (xs : List (Submission L)) : Option (List (Submission K)) :=
  xs.mapM fun pair => do
    return (d.templates.request pair.1, ← d.transport rank pair.2)

theorem mapped (h : d.Approved) {before after : Book L} {xs : List (Submission L)}
    (ok : xs.foldlM (fun book pair => store L book pair.1 pair.2) before = some after) :
    ∃ k, ∀ n ≥ k, ∃ ys, d.entries n xs = some ys ∧
      ys.foldlM (fun book pair => store K book pair.1 pair.2) (d.bookMap before) =
        some (d.bookMap after) := by
  induction xs generalizing before with
  | nil =>
    cases ok
    exact ⟨0,fun _ _ => ⟨[],rfl,rfl⟩⟩
  | cons pair tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,h₁,h₂⟩ := Option.bind_eq_some_iff.mp ok
    unfold store at h₁
    split at h₁
    · rename_i yes
      obtain rfl := Option.some.inj h₁
      obtain ⟨i,first⟩ := d.reconstruct h yes
      obtain ⟨j,later⟩ := ih h₂
      refine ⟨max i j,fun n le => ?_⟩
      obtain ⟨record,hit,reviewed⟩ := first n ((le_max_left ..).trans le)
      obtain ⟨rest,assigned,run⟩ := later n ((le_max_right ..).trans le)
      refine ⟨(d.templates.request pair.1,record)::rest,?_,?_⟩
      · have result : d.transport n pair.2 = some record := hit
        unfold entries at assigned ⊢
        simp [result] at assigned ⊢
        rw [assigned]
        rfl
      · rw [List.foldlM_cons]
        refine Option.bind_eq_some_iff.mpr ⟨_,?_,run⟩
        simp only [store,reviewed,↓reduceIte]
        simp [bookMap]
    · contradiction

/-- A single level suffices for the whole finite submission.
Its checked book has the original address space. -/
theorem submitted_at (ok : d.Approved)
    {source : Receipts L.declarations} {target : Receipts K.declarations}
    {xs : List (Submission L)} {book : Book L}
    (given : submit L source xs = some book)
    (registered : replay K.entry K.declarations target) :
    ∃ k, ∀ n ≥ k, ∃ ys, d.entries n xs = some ys ∧
      submit K target ys = some (d.bookMap book) := by
  obtain ⟨_,_,valid⟩ := Option.bind_eq_some_iff.mp given
  obtain ⟨k,ready⟩ := d.mapped ok valid
  refine ⟨k,fun n le => ?_⟩
  obtain ⟨ys,sent,accepted⟩ := ready n le
  refine ⟨ys,sent,?_⟩
  simp [submit,registered]
  simpa [bookMap] using accepted

#print axioms submitted_at

end Direct

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Direct.at_citation
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Direct.transferred
