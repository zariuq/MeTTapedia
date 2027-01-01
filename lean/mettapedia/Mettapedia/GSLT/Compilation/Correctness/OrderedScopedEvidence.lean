module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScheduleFactorization
public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionImages

/-!
# Capture depths on the fields of a native proof

Every actual term in a witness is paired with the number of binders
between the ambient context and its binding occurrence. A candidate
uses the depth of the step request. The captured results can have
different depths even on that same step premise. Erasure gives the
native witness including every assignment and every local member.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

structure Term where
  depth : Nat
  value : Pattern
  deriving DecidableEq

abbrev Fields := List (String × Term)

inductive Proof where
  | rule (i : Nat) (bs : Fields) (ws : List Proof)
  | base (z : Fields)
  | step (child : Proof) (candidate : Term) (matched result : Fields)
  | group (ws : List Proof)

mutual
def equal : (w t : Proof) → Decidable (w = t)
  | .rule i b ws,.rule j c ts => by
    letI := equalList ws ts
    exact decidable_of_iff _ (eq_iff_iff.mp (Proof.rule.injEq ..)).symm
  | .base b,.base c => decidable_of_iff _ (eq_iff_iff.mp (Proof.base.injEq ..)).symm
  | .step w y b z,.step t y' c r => by
    letI := equal w t
    exact decidable_of_iff _ (eq_iff_iff.mp (Proof.step.injEq ..)).symm
  | .group ws,.group ts => by
    letI := equalList ws ts
    exact decidable_of_iff _ (eq_iff_iff.mp (Proof.group.injEq ..)).symm
  | .rule ..,.base .. | .rule ..,.step .. | .rule ..,.group ..
  | .base ..,.rule .. | .base ..,.step .. | .base ..,.group ..
  | .step ..,.rule .. | .step ..,.base .. | .step ..,.group ..
  | .group ..,.rule .. | .group ..,.base .. | .group ..,.step .. =>
    isFalse (fun h => nomatch h)

def equalList : (ws ts : List Proof) → Decidable (ws = ts)
  | [],[] => isTrue rfl
  | [],_ :: _ | _ :: _,[] => isFalse (fun h => nomatch h)
  | w :: ws,t :: ts => by
    letI := equal w t
    letI := equalList ws ts
    exact decidable_of_iff _ (eq_iff_iff.mp (List.cons.injEq ..)).symm
end

instance : DecidableEq Proof := equal

structure Application where
  depth : Nat
  start : Pattern
  proof : Proof
  finish : Pattern
  deriving DecidableEq

def values (bs : Fields) : Bindings := bs.map fun t => (t.1,t.2.value)

mutual
def Proof.erase : Proof → Witness
  | .rule i bs ws => .rule i (values bs) (eraseList ws)
  | .base z => .base (values z)
  | .step d y ms z => .premiseStep d.erase y.value (values ms) (values z)
  | .group ws => .forAll (eraseList ws)

def eraseList : List Proof → List Witness
  | [] => []
  | w :: ws => w.erase :: eraseList ws
end

def Application.erase (a : Application) : Call :=
  ⟨a.depth,a.start,a.proof.erase,a.finish⟩

def capture (d : Nat) (s : Frame) (bs : Bindings) : Fields :=
  bs.map fun t => (t.1,⟨d + (captureDepth t.1 0 s.sites).getD 0,t.2⟩)

theorem values_capture (d : Nat) (s : Frame) (bs : Bindings) :
    values (capture d s bs) = bs := by
  simp [values,capture,List.map_map,Function.comp_def]

/- Recover the annotations directly from the selected rule and the
written premise frames. A nested rule starts in its caller's local
context, so a sequence of scope openings accumulates. -/
mutual
def record (L : LanguageDef.Source) (d : Nat) : Witness → Option Proof
  | .rule i bs ws => do
    let r ← L.rewrites[i]?
    let s := schematic.start r
    return .rule i (capture d s bs) (← recordList L d s r.premises ws)
  | _ => none

def recordOne (L : LanguageDef.Source) (d : Nat) (s : Frame) (p : Premise) : Witness → Option Proof
  | .rule .. => none
  | .base z => if isBase p then some (.base (capture d s z)) else none
  | .premiseStep child y ms z => do
    guard (stepEndpoints p).isSome
    let depth := d + schematic.level s p
    return .step (← record L depth child) ⟨depth,y⟩ (capture d s ms) (capture d s z)
  | .forAll ws => do
    let .forAll col x body := p | none
    return .group (← recordMembers L d (schematic.localSites s col x body) body ws)

def recordMembers (L : LanguageDef.Source) (d : Nat) (s : Frame) (p : Premise) :
    List Witness → Option (List Proof)
  | [] => some []
  | w :: ws => do
    let first ← recordOne L d s p w
    return first :: (← recordMembers L d s p ws)

def recordList (L : LanguageDef.Source) (d : Nat) (s : Frame) (ps : List Premise) :
    List Witness → Option (List Proof)
  | [] => if ps.isEmpty then some [] else none
  | w :: ws => do
    let p :: ps := ps | none
    let first ← recordOne L d s p w
    return first :: (← recordList L d (schematic.next s) ps ws)
end

def annotate (L : LanguageDef.Source) (a : Call) : Option Application := do
  return ⟨a.depth,a.start,← record L a.depth a.proof,a.finish⟩

variable {L : LanguageDef.Source}

mutual
theorem erase_record : ∀ (w : Witness) {d : Nat} {t : Proof},
    record L d w = some t → t.erase = w
  | .rule i bs ws,_,_,ok => by
    simp only [record,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨r,_,ts,hit,rfl⟩ := ok
    rw [Proof.erase,values_capture,erase_recordList ws hit]
  | .base ..,_,_,ok | .premiseStep ..,_,_,ok | .forAll ..,_,_,ok => by cases ok

theorem erase_recordOne : ∀ (w : Witness) {d : Nat} {s : Frame} {p : Premise} {t : Proof},
    recordOne L d s p w = some t → t.erase = w
  | .rule ..,_,_,_,_,ok => by cases ok
  | .base ..,_,_,_,_,ok => by
    rw [recordOne] at ok
    split at ok
    · cases ok
      rw [Proof.erase,values_capture]
    · contradiction
  | .premiseStep child y ms z,_,_,_,_,ok => by
    simp only [recordOne,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,_,_,hit,rfl⟩ := ok
    rw [Proof.erase,erase_record child hit,values_capture,values_capture]
  | .forAll ws,_,_,p,_,ok => by
    cases p <;> try cases ok
    simp only [recordOne,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    rw [Proof.erase,erase_recordMembers ws hit]

theorem erase_recordMembers : ∀ (ws : List Witness) {d : Nat} {s : Frame} {p : Premise}
    {ts : List Proof}, recordMembers L d s p ws = some ts → eraseList ts = ws
  | [],_,_,_,_,ok => by cases ok; rfl
  | w :: ws,_,_,_,_,ok => by
    simp only [recordMembers,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,_,rest,rfl⟩ := ok
    rw [eraseList,erase_recordOne w hit,erase_recordMembers ws rest]

theorem erase_recordList : ∀ (ws : List Witness) {d : Nat} {s : Frame} {ps : List Premise}
    {ts : List Proof}, recordList L d s ps ws = some ts → eraseList ts = ws
  | [],_,_,ps,_,ok => by cases ps <;> cases ok; rfl
  | w :: ws,_,_,ps,_,ok => by
    cases ps <;> try cases ok
    simp only [recordList,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,_,rest,rfl⟩ := ok
    rw [eraseList,erase_recordOne w hit,erase_recordList ws rest]
end

theorem erase_annotate {a : Call} {t : Application} (h : annotate L a = some t) : t.erase = a := by
  simp only [annotate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_,hit,rfl⟩ := h
  rw [Application.erase,erase_record _ hit]

#print axioms erase_annotate

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
