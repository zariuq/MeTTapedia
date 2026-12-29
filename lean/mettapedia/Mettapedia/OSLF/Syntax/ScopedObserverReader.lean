module

public import Mettapedia.OSLF.Syntax.ScopedObserverReconstruction
public import Mettapedia.GSLT.Logic.HigherOrderModalEvaluation

/-!
# Finite evaluation at the observer's binding interfaces

A finite catalogue is local to a head request and a subject. It need only
represent the possible *joint* argument classes, even when the subject has
infinitely many syntactic representatives. A separate enumerator supplies
ordinary dynamics. Correctness covers arbitrary nested finite formulas.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ScopedObservers

open ArgumentSlots ScopedEncoding
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

variable {S : Signature} {K : List (MetaArity S)} {E : List (EqAxiom S K)}
  {Γ Δ : Ctx S} {s : S.Srt} {o : S.Op s} {i j : Scope S}

variable {D : Dynamics E} {allow : Policy S}

structure Search (D : Dynamics E) (allow : Policy S) where
  variableAt : {i : Scope S} → Atoms S i → Value E i → Bool
  permitted : {i : Scope S} → Request S i → Bool
  constructors : {i : Scope S} → (r : Request S i) → Value E i →
    List (Args S (S.arity r.head) i.1)
  successors : {i j : Scope S} → D.Action i j → Value E i → List (Value E j)
  variable_iff : ∀ {i} (v : Atoms S i) x, variableAt v x = true ↔ Quotient.mk _ (.var v) = x
  permitted_iff : ∀ {i} (r : Request S i), permitted r = true ↔ allow i r
  sound : ∀ {i} (r : Request S i) x, allow i r →
    ∀ a ∈ constructors r x, Quotient.mk _ (.op r.head a) = x
  complete : ∀ {i} (r : Request S i) x, allow i r →
    ∀ a : Args S (S.arity r.head) i.1, Quotient.mk _ (.op r.head a) = x →
      ∃ b ∈ constructors r x, EqArgs E a b
  next_iff : ∀ {i j} (k : D.Action i j) x y, y ∈ successors k x ↔ D.runs k x y

namespace Search

variable (R : Search D allow)

def next (k : D.Action i j) (y : Value E j) :
    Reply (V := vocabulary D) (i := i) (j := j) (Value E) (Shape.step k) :=
  reply (V := vocabulary D) (i := i) (j := j) (X := Value E) (Shape.step k)
    (fun f => nomatch f) y

def list : {i j : Scope S} → (k : Shape D i j) → Value E i →
    List (Reply (V := vocabulary D) (i := i) (j := j) (Value E) k)
  | _, _, .step k, x => (R.successors k x).map (next k)
  | _, _, .inspect r, x =>
    if R.permitted r then (R.constructors r x).map (bundle D r x) else []

def reader : Reader (vocabulary D) (Value E) (Atoms S) where
  atom := R.variableAt
  list := R.list

theorem bundle_congr (r : Request S i) (x : Value E i)
    {a b : Args S (S.arity r.head) i.1} (h : EqArgs E a b) :
    bundle D r x a = bundle D r x b := by
  funext p
  cases p with
  | none => rfl
  | some f =>
    exact Quotient.sound (eqClosure_bind (r.supply f) (fields_of_args h f))

theorem open_iff (r : Request S i) (x : Value E i)
    (z : Reply (Value E) (opening D r)) :
    z ∈ R.list (.inspect r) x ↔ responds (system D allow) (opening D r) x z := by
  rw [responds_iff, list]
  split
  · rename_i h
    have ok := R.permitted_iff r |>.mp h
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact ⟨ok, a, R.sound r x ok a ha, rfl⟩
    · rintro ⟨_, a, e, rfl⟩
      obtain ⟨b, hb, hab⟩ := R.complete r x ok a e
      exact List.mem_map.mpr ⟨b, hb, (bundle_congr r x hab).symm⟩
  · rename_i h
    exact ⟨fun hz => False.elim (List.not_mem_nil hz), fun hz =>
      False.elim (h ((R.permitted_iff r).mpr hz.1))⟩

theorem next_exact (k : D.Action i j) (x : Value E i)
    (z : Reply (V := vocabulary D) (i := i) (j := j) (Value E) (Shape.step k)) :
    z ∈ R.list (.step k) x ↔ D.runs k x (z none) := by
  rw [list]
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact (R.next_iff _ _ _).mp hy
  · intro h
    refine List.mem_map.mpr ⟨z none, (R.next_iff _ _ _).mpr h, ?_⟩
    funext p
    cases p with
    | none => rfl
    | some f => nomatch f

theorem correct : Correct (system D allow) R.reader := by
  constructor
  · exact R.variable_iff
  · intro i j k x z
    change Shape D i j at k
    cases k with
    | step a => exact R.next_exact a x z
    | inspect r => exact R.open_iff r x z

theorem eval_iff (f : Test D i) (x : Value E i) :
    R.reader.eval f x = true ↔ Holds (system D allow) f x :=
  R.correct.eval_iff f x

theorem compare_iff (exposed : Exposes allow) (t u : Term S Γ s) :
    R.reader.eval ((Probe.localNames S).describe D t) (Quotient.mk _ u) = true ↔
      EqClosure E t u :=
  (R.eval_iff _ _).trans (((Probe.localNames S).characteristic exposed
    (Probe.localNames_reflects E) t _).trans
      ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩)

end Search

end Mettapedia.OSLF.Binding.ScopedObservers

