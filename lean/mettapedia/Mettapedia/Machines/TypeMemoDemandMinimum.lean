module

public import Mettapedia.Machines.TypeMemoDemandSeries

/-!
# Least information for a successful typing request

A client may ask adaptively for a type, validation, or both. Its
knowledge about the current key is precisely the recorded row. On
an input that checks, every exact client must obtain each requested
component it lacks. The argument varies the check while keeping
the type, then varies the type while keeping the successful check.

This is an oracle bound. Specialized knowledge of a syntax tree, or
an earlier refusal that already settles the question, can change it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TypeMemo.Demand

open ReadOnlyQuery (Program run run_agrees run_eq_of_agrees)

variable {K T V E : Type}

abbrev Probe (E T : Type) :=
  Program Ask (Except E (Option T)) (Except E (Option T))

def Solves (k : K) (row : Row T) (q : Ask) (client : Probe E T) (V : Type) : Prop :=
  ∀ a : Procedure K T V E, Good a k row →
    (run (reference a k) client).answer = reference a k q

variable {a : Procedure K T V E} {k : K} {row : Row T} {q : Ask} {t : T}
    {client : Probe E T}

/-- Changing validation alone leaves every preview intact. -/
def rejects (a : Procedure K T V E) (err : E) : Procedure K T V E where
  infer i checking := if checking then .error err else a.infer i false
  close := a.close
  forget := by intro _ _ hit; contradiction

/-- A second successful service with a different result type. -/
def otherType (a : Procedure K T V E) (u : T) : Procedure K T V E :=
  afterInference (fun _ => .ok u) (fun _ _ => none) a.close

def uses (component : Ask → Bool) (qs : List (Ask × Except E (Option T))) :=
  (qs.filter fun p => component p.1).length

private theorem inspected (b : Procedure K T V E) (component : Ask → Bool)
    (correct : Solves k row q client V) (initial : Good a k row) (changed : Good b k row)
    (distinguish : reference a k q ≠ reference b k q)
    (equal : ∀ i, component i = false → reference a k i = reference b k i) :
    1 ≤ uses component (run (reference a k) client).reads := by
  by_contra few
  apply distinguish
  have same := run_eq_of_agrees (reference a k) (reference b k) client (by
    intro pair found
    have inactive : component pair.1 = false := by
      by_contra active
      have mem : pair ∈ (run (reference a k) client).reads.filter (fun p => component p.1) :=
        List.mem_filter.mpr ⟨found, Bool.eq_true_of_not_eq_false active⟩
      exact few (List.length_pos_of_mem mem)
    exact (equal _ inactive).symm.trans (run_agrees _ _ pair found))
  rw [← correct _ initial, ← correct _ changed, same]

theorem check_required (err : E) (correct : Solves k row q client V)
    (initial : Good a k row) (success : a.infer k true = .ok t)
    (needed : q.check = true) (missing : row.verified = false) :
    1 ≤ uses Ask.check (run (reference a k) client).reads := by
  apply inspected (rejects a err) _ correct initial
  · exact ⟨fun h => by rw [missing] at h; contradiction, initial.2⟩
  · simp [reference, needed, success, rejects, project]
  · intro i preview
    simp [reference, preview, rejects]

theorem type_required {u : T} (different : t ≠ u) (correct : Solves k row q client V)
    (initial : Good a k row) (success : a.infer k true = .ok t)
    (needed : q.want = true) (missing : row.known = none) :
    1 ≤ uses Ask.want (run (reference a k) client).reads := by
  apply inspected (otherType a u) _ correct initial
  · exact ⟨fun _ => ⟨u, rfl⟩, fun _ h => by rw [missing] at h; contradiction⟩
  · cases h : q.check <;>
      simp [reference, needed, h, success, a.forget success, otherType, afterInference,
        project, different]
  · intro i hidden
    cases i with
    | validate => simp [reference, Ask.check, Ask.want, success, otherType, afterInference, project]
    | _ => contradiction

theorem least {u : T} (different : t ≠ u) (err : E) (correct : Solves k row q client V)
    (initial : Good a k row) (success : a.infer k true = .ok t)
    (test : K → Except E (Option T)) :
    let r := resolve a test k q row
    let requests := (run (reference a k) client).reads
    r.checks ≤ uses Ask.check requests ∧ r.types ≤ uses Ask.want requests := by
  dsimp only
  rw [(charges a test k q row).1, (charges a test k q row).2]
  constructor
  · cases want : q.check <;> cases was : row.verified
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact check_required err correct initial success want was
    · exact Nat.zero_le _
  · cases want : q.want <;> cases was : row.known
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact type_required different correct initial success want was
    · exact Nat.zero_le _

end Mettapedia.Machines.TypeMemo.Demand
