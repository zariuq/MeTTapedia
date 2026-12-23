module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RuleExpansion

/-!
# Canonical reply records for an opened firing

The list of requests is reconstructed from syntax, a presentation of the
live addresses and the chosen firing. The list records individual guard
visits, ordered uses of a slot, and each set of observed occurrences.
The count concerns the number of answered requests. Solving an entailment
or enumerating an opening need not take constant or even finite time.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule

open Interface (Frames)
open Bulk (Board visible)
open Adaptive (History admits entry done ask thenDo asks)
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe uObj uExt uSite
variable {Obj : Type uObj} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {a b : Obj} {E : Extensions.{uObj,0,uExt} Hom} {P : Program.{uObj,0,uSite} Tm}
  [DecidableEq O] (X : Frames Tm Hom) (order : Bulk.Listing O)

abbrev Tape (Tm : Obj → Type) (E : Extensions.{uObj,0,uExt} Hom) (O Q : Type) (a : Obj) :=
  History (Ops Tm E O Q a)

theorem read_many (read : Access.Readout (Tm a) O Q) (keys : List O)
    {log : Tape Tm E O Q a} {value : O → Option (Tm a)}
    (run : Authorized (admits (interp X E a read)) (Bulk.gather keys) log value) :
    log = keys.map (fun i => entry .slot i (read.slot i)) := by
  induction keys generalizing log value with
  | nil => exact ((records_pure ..).mp run.1).1
  | cons i keys ih =>
    rw [Bulk.gather,asks] at run
    obtain ⟨v,ys,h,rfl,tail⟩ := run
    change read.slot i = v at h
    subst v
    obtain ⟨next,us,vs,more,ret,rfl⟩ := (authorized_bind ..).mp tail
    have e : vs = [] := ((records_pure ..).mp ret.1).1
    rw [ih more,e,List.append_nil]
    rfl

variable (s : Snapshot Tm O Q)

def scanLog (E : Extensions.{uObj,0,uExt} Hom) : Tape Tm E O Q s.frame :=
  entry .knowledge PUnit.unit s.facts ::
  entry .region (fun _ => true) s.present ::
  (order.elements s.present).map (fun i => entry .slot i ((Access.atCut s).slot i))

theorem scanned {log : Tape Tm E O Q s.frame} {board : Board (Tm s.frame) O Q}
    (run : Authorized (admits (interp X E s.frame (Access.atCut s))) (Bulk.whole order) log board) :
    log = scanLog order s E ∧ visible s = board := by
  refine ⟨?_,(Bulk.whole_iff _ _ _ _).mp ⟨log,run⟩⟩
  rw [Bulk.whole,asks] at run
  obtain ⟨facts,us,known,rfl,next⟩ := run
  change s.facts = facts at known
  subst facts
  obtain ⟨rows,vs,found,rfl,tail⟩ := (asks ..).mp next
  change (Access.atCut s).region (fun _ => true) = rows at found
  have eq : rows = s.present := by rw [← found]; ext i; simp [Access.atCut]
  clear found
  subst rows
  obtain ⟨f,ls,ts,more,ret,rfl⟩ := (authorized_bind ..).mp tail
  have e : ts = [] := ((records_pure ..).mp ret.1).1
  rw [read_many X _ _ more,e,List.append_nil]
  rfl

def pickLog (r : Rule Tm) (live : Finset O) (sel : Selection O) : Tape Tm E O Q a :=
  [entry (.call .take) (r.body.take.length,live) sel.taken,
   entry (.call .read) (r.body.read.length,live,sel.taken) sel.read,
   entry (.call .create) (r.body.produce.length,live) sel.made]

theorem picked (read : Access.Readout (Tm a) O Q) (r : Rule Tm) (live : Finset O)
    {log : Tape Tm E O Q a} {sel : Selection O}
    (run : Authorized (admits (interp X E a read)) (locations r live) log sel) :
    log = pickLog r live sel := by
  rw [locations,asks] at run
  obtain ⟨l,_,_,rfl,u⟩ := run
  obtain ⟨v,_,_,rfl,w⟩ := (asks ..).mp u
  obtain ⟨m,_,_,rfl,h⟩ := (asks ..).mp w
  obtain ⟨rfl,rfl⟩ := (records_pure ..).mp h.1
  rfl

def testLog (pr : Problem (Tm b) O) (cs : List (Check (Tm b))) : Tape Tm E O Q a :=
  cs.map fun c => entry (.call (.checkAt b)) (pr,c) PUnit.unit

theorem tested (read : Access.Readout (Tm a) O Q) (pr : Problem (Tm b) O)
    (cs : List (Check (Tm b))) {log : Tape Tm E O Q a} {x : PUnit.{1}}
    (run : Authorized (admits (interp X E a read)) (checkAll pr cs) log x) :
    log = testLog pr cs := by
  induction cs generalizing log with
  | nil => exact ((records_pure ..).mp run.1).1
  | cons c cs ih =>
    rw [checkAll,asks] at run
    obtain ⟨⟨⟩,_,_,rfl,u⟩ := run
    rw [ih u]
    rfl

def regionLog (pr : Problem (Tm b) O) (ps : List (Tm b)) (seen : List (Finset O)) :
    Tape Tm E O Q a :=
  ps.zipWith (fun pat v => entry (.call (.collectAt b)) (pr,pat) v) seen

theorem gathered (read : Access.Readout (Tm a) O Q) (pr : Problem (Tm b) O)
    (ps : List (Tm b)) {log : Tape Tm E O Q a} {seen : List (Finset O)}
    (run : Authorized (admits (interp X E a read)) (gatherAll pr ps) log seen) :
    log = regionLog pr ps seen := by
  induction ps generalizing log seen with
  | nil => exact ((records_pure ..).mp run.1).1
  | cons p ps ih =>
    rw [gatherAll,asks] at run
    obtain ⟨v,_,_,rfl,tail⟩ := run
    obtain ⟨rest,us,vs,more,ret,rfl⟩ := (authorized_bind ..).mp tail
    obtain ⟨rfl,rfl⟩ := (records_pure ..).mp ret.1
    rw [ih more,List.append_nil]
    rfl


variable [One Q]

def receipt (f : Firing O E P s.frame) : Tape Tm E O Q s.frame :=
  scanLog order s E ++
    (entry (.call (.openAt f.ext f.rule.locals)) (visible s,f.rule.terms) f.opening ::
      (pickLog f.rule s.present f.selection ++
        (testLog (context X s f) (f.opened X).checks ++
          regionLog (context X s f) (f.collectOpened X) f.seen)))

theorem canonical {f : Firing O E P s.frame} {p : Change Tm Hom O Q s.frame}
    {i : P.Site} {ext : E.Ext s.frame} {log : Tape Tm E O Q s.frame}
    (h : offered X order s f p i ext log) : log = receipt X order s f := by
  unfold offered prepare at h
  obtain ⟨board,us,vs,read,go,rfl⟩ := (authorized_bind ..).mp h
  obtain ⟨eqS,rfl⟩ := scanned X order s read
  subst us
  obtain ⟨opening,ts,_,rfl,tail⟩ := (asks ..).mp go
  obtain ⟨sel,picks,more,choice,next,rfl⟩ := (authorized_bind ..).mp tail
  obtain ⟨⟨⟩,checks,extra,conditions,last,rfl⟩ := (authorized_bind ..).mp next
  obtain ⟨seen,regions,rest,collections,ret,rfl⟩ := (authorized_bind ..).mp last
  obtain ⟨rfl,eq⟩ := (records_pure ..).mp ret.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have a := picked X _ _ _ choice
  have b := tested X _ _ _ conditions
  have c := gathered X _ _ _ collections
  rw [a,b,c,List.append_nil]
  rfl

theorem issued_iff {p : Change Tm Hom O Q s.frame} (i : P.Site) (ext : E.Ext s.frame) (log : Tape Tm E O Q s.frame) :
    LocalProgram.issued (machine X order Q E P) s i ext log p ↔
      ∃ f : Firing O E P s.frame, f.site = i ∧ f.ext = ext ∧ Ready X s f ∧
        Exact.delta X (underlying s) f = p ∧ log = receipt X order s f := by
  rw [projects]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨site,frame,ok,eq⟩ := (prepare_iff X order s f p i ext).mp ⟨log,h⟩
    exact ⟨f,site,frame,ok,eq,canonical X order s h⟩
  · rintro ⟨f,site,frame,ready,eq,rfl⟩
    obtain ⟨ys,h⟩ := (prepare_iff X order s f p i ext).mpr ⟨site,frame,ready,eq⟩
    exact ⟨f,canonical X order s h ▸ h⟩

omit [One Q] in
theorem count (f : Firing O E P s.frame) (shape : f.Shapes X (underlying s)) :
    (receipt X order s f).length =
      s.present.card + 6 + f.rule.body.checks.length + f.rule.collect.length := by
  have size : (order.elements s.present).length = s.present.card := by
    have once := order.once s.present
    exact (List.toFinset_card_of_nodup once).symm.trans (congrArg Finset.card (order.faithful _))
  have seen : f.rule.collect.length = f.seen.length := shape.2.2.2.2.2.2
  simp only [receipt,scanLog,pickLog,testLog,regionLog,List.length_append,
    List.length_cons,List.length_map,List.length_nil,List.length_zipWith,size,
    Firing.collectOpened,Firing.opened,RuleInstance.map]
  omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule
