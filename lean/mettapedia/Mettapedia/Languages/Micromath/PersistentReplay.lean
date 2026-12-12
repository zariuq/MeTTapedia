module

public import Mettapedia.GSLT.Compilation.Correctness.SetHistory
public import Mettapedia.Languages.Micromath.InstructionSemantics

/-!
# Micromath instructions as insertions into a persistent set

The instruction specifies the ordered citations. Its rule instance is
written with shared variables, as in the superposition presentation.
No rule can inspect an uncited slot. The slot interpretation reads all
arguments before overwriting a destination, whereas the set interpretation
keeps every occurrence, even when two occurrences assert the same claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.PersistentReplay

open InstructionSemantics ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

/-- The selected instance of each rule, without a surrounding carrier. -/
inductive Apply : Instruction → Nat → List Claim → Nat → Option Claim → Prop
  | first {w a b d} : Apply (.infer (.proj1 a b) d) w [] w (some ⟨a,0,a,b⟩)
  | second {w a b d} : Apply (.infer (.proj2 a b) d) w [] w (some ⟨b,1,a,b⟩)
  | refl {w a d} : Apply (.infer (.refl a) d) w [] w (some ⟨a,a,0,1⟩)
  | sub1 {n i j k l d x t u w v a b r y} :
      Apply (.infer (.subst1 i j k l) d) n [⟨x,t,u,w⟩,⟨v,u,a,b⟩,⟨r,w,a,b⟩,⟨y,x,a,b⟩]
        n (some ⟨y,t,v,r⟩)
  | sub2 {n i j k l d x t u w v a b r y} :
      Apply (.infer (.subst2 i j k l) d) n [⟨x,t,u,w⟩,⟨v,u,a,b⟩,⟨r,w,a,b⟩,⟨y,t,v,r⟩]
        n (some ⟨y,x,a,b⟩)
  | allocate {w} : Apply .opaque w [] (w+1) none
  | define {w f x y d} : f ≤ w → x ≤ w → y ≤ w →
      Apply (.define f x y d) w [] (w+1) (some ⟨w+1,f,x,y⟩)

def inputs : Instruction → List Nat
  | .infer (.subst1 i j k l) _ | .infer (.subst2 i j k l) _ => [i,j,k,l]
  | _ => []

def written : Instruction → Option Nat
  | .infer _ d | .define _ _ _ d => some d
  | .opaque => none

def observed (s : State) (op : Instruction) := (written op).map s.slot

theorem sub1 {a b c d : Claim} {i j k l dest n z : Nat} {e : Option Claim} :
    Apply (.infer (.subst1 i j k l) dest) n [a,b,c,d] z e ↔
      z = n ∧ ∃ q, substitute1? a b c d = some q ∧ e = some q := by
  constructor
  · intro h
    cases h
    simp [substitute1?, Substitute1Guard]
  · rintro ⟨rfl,q,h,rfl⟩
    unfold substitute1? at h
    split at h
    · rename_i ok
      cases a; cases b; cases c; cases d
      simp only [Substitute1Guard] at ok
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
      cases h
      exact .sub1
    · contradiction

theorem sub2 {a b c d : Claim} {i j k l dest n z : Nat} {e : Option Claim} :
    Apply (.infer (.subst2 i j k l) dest) n [a,b,c,d] z e ↔
      z = n ∧ ∃ q, substitute2? a b c d = some q ∧ e = some q := by
  constructor
  · intro h
    cases h
    simp [substitute2?, Substitute2Guard]
  · rintro ⟨rfl,q,h,rfl⟩
    unfold substitute2? at h
    split at h
    · rename_i ok
      cases a; cases b; cases c; cases d
      simp only [Substitute2Guard] at ok
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
      cases h
      exact .sub2
    · contradiction

theorem inference {s : State} {op : Inference} {d z : Nat} {e : Option Claim} :
    Apply (.infer op d) s.frontier ((inputs (.infer op d)).map s.slot) z e ↔
      z = s.frontier ∧ ∃ q, op.result s.slot = some q ∧ e = some q := by
  cases op with
  | subst1 => exact sub1
  | subst2 => exact sub2
  | proj1 | proj2 | refl =>
    constructor
    · intro r
      cases r
      exact ⟨rfl,_,rfl,rfl⟩
    · rintro ⟨rfl, q, eq, rfl⟩
      cases eq
      constructor

theorem instruction_iff {s : State} {op : Instruction} {z : Nat} {e : Option Claim} :
    Apply op s.frontier ((inputs op).map s.slot) z e ↔
      ∃ t, step s op = some t ∧ z = t.frontier ∧ e = observed t op := by
  cases op with
  | infer arg d =>
    rw [inference]
    cases h : arg.result s.slot <;> simp [step, h, observed, written]
  | «opaque» =>
    constructor
    · intro r
      cases r
      exact ⟨_,rfl,rfl,rfl⟩
    · rintro ⟨t,h,rfl,rfl⟩
      cases h
      exact .allocate
  | define f x y d =>
    constructor
    · intro r
      cases r with
      | define hf hx hy => simp [step,hf,hx,hy,observed,written,definition]
    · rintro ⟨t,h,rfl,rfl⟩
      simp only [step] at h
      split at h
      · rename_i ok
        cases h
        simp only [inputs, List.map_nil, observed, written, Option.map, Function.update_self]
        exact .define ok.1 ok.2.1 ok.2.2
      · contradiction

def Addresses (h : List (Option Claim)) (p : Nat → Nat) (s : State) : Prop :=
  ∀ i, h[p i]? = some (some (s.slot i))

def advance (p : Nat → Nat) (length : Nat) (op : Instruction) : Nat → Nat :=
  match written op with
  | none => p
  | some d => Function.update p d length

theorem fetch {h p s} (ok : Addresses h p s) (is : List Nat) :
    resolve h (is.map p) = some (is.map s.slot) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [resolve,ok i,ih]

theorem advances {h p s op t} (ok : Addresses h p s) (eq : step s op = some t) :
    Addresses (h ++ [observed t op]) (advance p h.length op) t := by
  intro i
  have keep (e : t.slot i = s.slot i) (a : advance p h.length op i = p i) :
      (h ++ [observed t op])[advance p h.length op i]? = some (some (t.slot i)) := by
    have old := ok i
    have bound := (List.getElem?_eq_some_iff.mp old).choose
    rw [a, List.getElem?_append_left bound, old, e]
  have put {d : Nat} (a : written op = some d) (atDest : i = d) :
      (h ++ [observed t op])[advance p h.length op i]? = some (some (t.slot i)) := by
    subst i
    simp [advance, a, observed]
  cases op with
  | «opaque» =>
    apply keep _ rfl
    cases eq
    rfl
  | infer arg d =>
    by_cases id : i = d
    · exact put rfl id
    apply keep _ (by simp [advance,written,id])
    cases r : arg.result s.slot with
    | none => simp [step,r] at eq
    | some c =>
      simp [step,r] at eq
      subst t
      simp [id]
  | define f x y d =>
    by_cases id : i = d
    · exact put rfl id
    apply keep _ (by simp [advance,written,id])
    simp only [step] at eq
    split at eq
    · cases eq
      simp [id]
    · contradiction

/-- The compiler knows only slot addresses, the stream and the proposed
outputs. Its only information about the evolving store is where to look. -/
def events (p : Nat → Nat) (length : Nat) :
    List (Instruction × Option Claim) → List (Event Instruction Claim)
  | [] => []
  | (op,e) :: rest =>
    ⟨op,(inputs op).map p,e⟩ :: events (advance p length op) (length+1) rest

inductive Trace : State → List (Instruction × Option Claim) → State → Prop
  | stop {s} : Trace s [] s
  | next {s op t es u} : step s op = some t → Trace t es u →
      Trace s ((op,observed t op) :: es) u

theorem replay_iff (C : Carrier Claim) {h p s} (ok : Addresses h p s)
    (log : List (Instruction × Option Claim)) (z : Nat) :
    Cited Apply C s.frontier h (events p h.length log) z ↔
      ∃ t, Trace s log t ∧ z = t.frontier := by
  induction log generalizing h p s with
  | nil =>
    constructor
    · intro r
      cases r
      exact ⟨_, .stop, rfl⟩
    · rintro ⟨t,r,rfl⟩
      cases r
      exact .stop
  | cons entry es ih =>
    obtain ⟨op,e⟩ := entry
    rw [events]
    constructor
    · intro r
      cases r with
      | fire read _ act tail =>
        have same := Option.some.inj (read.symm.trans (fetch ok (inputs op)))
        subst_vars
        obtain ⟨t,eq,rfl,rfl⟩ := (instruction_iff (op := op) (e := e)).mp act
        obtain ⟨u,run,final⟩ := (ih (advances ok eq)).mp (by simpa using tail)
        exact ⟨u,.next eq run,final⟩
    · rintro ⟨u,run,final⟩
      cases run with
      | next eq tail =>
        refine .fire (fetch ok (inputs op)) (positions_iff.mpr fun x m =>
          (C.members _ x).mpr m) (instruction_iff.mpr ⟨_,eq,rfl,rfl⟩) ?_
        simpa using (ih (advances ok eq)).mpr ⟨u,tail,final⟩

theorem full_iff (C : Carrier Claim) {h p s} (ok : Addresses h p s)
    (log : List (Instruction × Option Claim)) (z : Nat) (t : Set Claim) :
    Full Apply s.frontier h (contents h) (events p h.length log) z t ↔
      (∃ u, Trace s log u ∧ z = u.frontier) ∧
        t = contents (h ++ (events p h.length log).map Event.emission) := by
  rw [trace_iff Apply C, replay_iff C ok]

theorem trace_run {s t log} (r : Trace s log t) :
    (log.map Prod.fst).foldlM step s = some t := by
  induction r with
  | stop => rfl
  | next eq _ ih => simp [eq,ih]

theorem replay_extends {D : Type} (C : Carrier Claim)
    {s : State} {base : Assignment D} (v : Valid s base)
    (choices : Symbol → BinaryOperation D) {h p} (ok : Addresses h p s)
    {log : List (Instruction × Option Claim)} {z : Nat}
    (proof : Cited Apply C s.frontier h (events p h.length log) z) :
    ∃ t final, z = t.frontier ∧ AgreesThrough s.frontier base final ∧ Valid t final := by
  obtain ⟨t,r,e⟩ := (replay_iff C ok log z).mp proof
  obtain ⟨final,agree,valid⟩ := run_extends choices _ v (trace_run r)
  exact ⟨t,final,e,agree,valid⟩

#print axioms full_iff
#print axioms replay_extends

end Mettapedia.Languages.Micromath.PersistentReplay
