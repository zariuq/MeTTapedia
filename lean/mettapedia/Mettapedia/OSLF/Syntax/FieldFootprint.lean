module

public import Mettapedia.OSLF.Syntax.FieldStages

/-!
# Which changes of scope can affect this term?

Collect free positions from the leaves upwards. When passing a field,
remove its own binders. Any remaining read makes this field sensitive
to a reset. This computation takes no policy as input.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Footprint

variable {K : Type} {Δ : List K} {S : Signature} {Γ : Ctx S} {s : S.Srt}

abbrev Read (Δ : List K) := (s : K) × Var Δ s

def readAt (p : Access Δ) (x : Read Δ) := p x.1 x.2

def outer : (bs : List K) → Read (bs ++ Δ) → Option (Read Δ)
  | [], x => some x
  | _ :: _, ⟨_, .zero⟩ => none
  | _ :: bs, ⟨s, .succ x⟩ => outer bs ⟨s, x⟩

theorem read_outer (p : Access Δ) :
    ∀ (bs : List K) (x : Read (bs ++ Δ)),
    readAt (under p bs) x = (outer bs x).all (readAt p)
  | [], _ => rfl
  | _ :: _, ⟨_, .zero⟩ => rfl
  | _ :: bs, ⟨s, .succ x⟩ => read_outer p bs ⟨s, x⟩

theorem discharge (p : Access Δ) (bs : List K) (xs : List (Read (bs ++ Δ))) :
    (xs.filterMap (outer bs)).all (readAt p) = xs.all (readAt (under p bs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.all_cons, read_outer, ← ih]
    cases outer (Δ := Δ) bs x <;> simp

structure Port (S : Signature) where
  sort : S.Srt
  op : S.Op sort
  index : Fin (S.arity op).length

def cut (P : Policy S) (k : Port S) := P k.op k.index

structure Needs (S : Signature) (Γ : Ctx S) where
  reads : List (Read Γ)
  ports : List (Port S)

def allows (P : Policy S) (p : Access Γ) (xs : Needs S Γ) :=
  xs.reads.all (readAt p) && xs.ports.all (fun k => !(cut P k))

def combine (x y : Needs S Γ) : Needs S Γ :=
  ⟨x.reads ++ y.reads, x.ports ++ y.ports⟩

def cross (k : Port S) (bs : Ctx S) (x : Needs S (bs ++ Γ)) : Needs S Γ :=
  let xs := x.reads.filterMap (outer bs)
  ⟨xs, if xs.isEmpty then x.ports else k :: x.ports⟩

theorem allows_combine (P : Policy S) (p : Access Γ) (xs ys : Needs S Γ) :
    allows P p (combine xs ys) = (allows P p xs && allows P p ys) := by
  simp only [allows, combine, List.all_append]
  ac_rfl

theorem allows_cross (P : Policy S) (p : Access Γ) (k : Port S)
    (bs : Ctx S) (x : Needs S (bs ++ Γ)) :
    allows P p (cross k bs x) =
      allows P (under (if cut P k then shut else p) bs) x := by
  simp only [allows, cross, ← discharge]
  cases x.reads.filterMap (outer (Δ := Γ) bs) <;> cases h : cut P k <;>
    simp [h, readAt, shut]

mutual
def collect : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Needs S Γ
  | _, s, .var x => ⟨[⟨s, x⟩], []⟩
  | _, s, .op o args => fields (fun i => ⟨s, o, i⟩) args

def fields : {Γ : Ctx S} → {as : List (MetaArity S)} →
    (Fin as.length → Port S) → Args S as Γ → Needs S Γ
  | _, _, _, .nil => ⟨[], []⟩
  | _, (bs, _) :: _, keys, .cons x xs =>
    combine (cross (keys 0) bs (collect x)) (fields (fun i => keys i.succ) xs)
end

variable (P : Policy S)

mutual
theorem correct : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) (p : Access Γ),
    allows P p (collect t) = check P p t
  | _, _, .var _, _ => by simp [collect, allows, readAt, check]
  | _, _, .op o args, p => by
    rw [collect, correct_fields, check]
    rfl

theorem correct_fields : ∀ {Γ : Ctx S} {as : List (MetaArity S)}
    (keys : Fin as.length → Port S) (args : Args S as Γ) (p : Access Γ),
    allows P p (fields keys args) = checkArgs P p (fun i => cut P (keys i)) args
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ _, _ => by
    rw [fields, allows_combine, allows_cross, correct, correct_fields, checkArgs]
end

theorem scope_iff (t : Term S Γ s) :
    check P full t = true ↔ ∀ k ∈ (collect t).ports, cut P k = false := by
  rw [← correct]
  simp [allows, List.all_eq_true, readAt, full]

/-- At the root the same finite test predicts derivability at any starting stage. -/
theorem visit_iff (j : Nat) (t : Term S Γ s) :
    (∃ d : Stages.Visit P Stages.fresh (Stages.constant Γ j) j s, Stages.subject d = t) ↔
      ∀ k ∈ (collect t).ports, cut P k = false := by
  rw [Stages.at_root, scope_iff]

/-- Any more compressed observation that still answers every policy query
must still distinguish different sets of required ports. The collector
itself and its correctness proof do not need equality of operators. -/
theorem observable_iff {Ω : Ctx S} {r : S.Srt} (t : Term S Γ s) (u : Term S Ω r) :
    (∀ Q : Policy S, check Q full t = check Q full u) ↔
      ∀ k, k ∈ (collect t).ports ↔ k ∈ (collect u).ports := by
  constructor
  · intro h k
    classical
    let only : Policy S := fun {a} op i => decide ((⟨a, op, i⟩ : Port S) = k)
    have one {Θ : Ctx S} {a : S.Srt} (v : Term S Θ a) :
        check only full v = true ↔ k ∉ (collect v).ports := by
      rw [scope_iff]
      constructor
      · intro accepts mem
        have no := accepts k mem
        simp [cut, only] at no
      · intro missing j mem
        have diff : j ≠ k := fun e => missing (e ▸ mem)
        simp [cut, only, diff]
    exact not_iff_not.mp ((one t).symm.trans ((h only) ▸ one u))
  · intro h Q
    apply Bool.eq_iff_iff.mpr
    simp only [scope_iff, h]

end Mettapedia.OSLF.Binding.FieldScopes.Footprint
