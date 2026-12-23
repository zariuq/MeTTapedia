module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedDisplayedPaths

/-!
# Partial transport by a checked section

The input must be the specialization of the selected family member.
The same section is used at the other end. This gives composition
and reversal on its domain. Substitution preserves a successful
action and can bring additional inputs into the domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open FormationSensitive (ContextFormation)
open Motion (Theory)

variable {T : Theory} {n m : Nat} {Γ : Context n} {Δ : Context m}
  {A x y z u v w : Term n} {hs : List (Call T.judgments n)}

structure Section (T : Theory) (Γ : Context n) (A : Term n) where
  fibre : Term (n+1)
  member : Term (n+1)
  valid : At T (Γ.snoc A) member fibre

namespace Section

variable (s : Section T Γ A)

def point (x : Term n) := inst0 x s.member
def fibreAt (x : Term n) := inst0 x s.fibre

theorem at_point (ok : At T Γ x A) : At T Γ (s.point x) (s.fibreAt x) :=
  at_inst s.valid ok

/-- A receipt retains the entire path, including every original
movement certificate and the order in which it was used. -/
structure Receipt (s : Section T Γ A) (hs : List (Call T.judgments n)) (x y : Term n) where
  path : Path T Γ hs A x y
  before : Term n
  after : Term n
  input : before = s.point x
  output : after = s.point y

def visit (p : Path T Γ hs A x y) (u : Term n) : Option (s.Receipt hs x y) :=
  if eq : u = s.point x then some ⟨p,u,s.point y,eq,rfl⟩ else none

theorem visit_iff (p : Path T Γ hs A x y) (u : Term n) (r : s.Receipt hs x y) :
    s.visit p u = some r ↔ r.path = p ∧ r.before = u := by
  unfold visit
  split
  · rename_i eq
    constructor
    · rintro same
      cases Option.some.inj same
      exact ⟨rfl,rfl⟩
    · cases r
      rintro ⟨rfl,rfl⟩
      simp_all
  · refine ⟨(fun h => nomatch h),?_⟩
    rintro ⟨_,rfl⟩
    exact False.elim (by apply ‹¬ _›; exact r.input)

theorem domain (p : Path T Γ hs A x y) (u : Term n) :
    (s.visit p u).isSome ↔ u = s.point x := by
  unfold visit
  split <;> simp_all

variable {s}

theorem Receipt.typed (r : s.Receipt hs x y) :
    At T Γ r.before (s.fibreAt x) ∧ At T Γ r.after (s.fibreAt y) := by
  rw [r.input,r.output]
  exact ⟨s.at_point r.path.typed.1,s.at_point r.path.typed.2⟩

def Receipt.reverse (r : s.Receipt hs x y) : s.Receipt hs y x :=
  ⟨r.path.reverse,r.after,r.before,r.output,r.input⟩

theorem Receipt.reverse_visit (r : s.Receipt hs x y) :
    s.visit r.path.reverse r.after = some r.reverse :=
  (visit_iff ..).mpr ⟨rfl,rfl⟩

theorem Receipt.link (r : s.Receipt hs x y) (q : s.Receipt hs y z) : r.after = q.before :=
  r.output.trans q.input.symm

def Receipt.thenDo (r : s.Receipt hs x y) (q : s.Receipt hs y z) : s.Receipt hs x z :=
  ⟨r.path.trans q.path,r.before,q.after,r.input,q.output⟩

theorem Receipt.composed (r : s.Receipt hs x y) (q : s.Receipt hs y z) :
    s.visit (r.path.trans q.path) r.before = some (r.thenDo q) ∧
    (r.thenDo q).path.origins = r.path.origins ++ q.path.origins :=
  ⟨(visit_iff ..).mpr ⟨rfl,rfl⟩,rfl⟩

theorem Receipt.factor (p : Path T Γ hs A x y) (q : Path T Γ hs A y z)
    (r : s.Receipt hs x z) :
    s.visit (p.trans q) u = some r ↔
      ∃ (l : s.Receipt hs x y) (k : s.Receipt hs y z),
        s.visit p u = some l ∧ s.visit q l.after = some k ∧ l.thenDo k = r := by
  constructor
  · rintro ok
    obtain ⟨same,input⟩ := (visit_iff ..).mp ok
    let l : s.Receipt hs x y := ⟨p,u,s.point y,input.symm.trans r.input,rfl⟩
    let k : s.Receipt hs y z := ⟨q,s.point y,r.after,rfl,r.output⟩
    refine ⟨l,k,(visit_iff ..).mpr ⟨rfl,rfl⟩,(visit_iff ..).mpr ⟨rfl,rfl⟩,?_⟩
    exact Option.some.inj ((l.composed k).1.symm.trans ok)
  · rintro ⟨l,k,first,second,rfl⟩
    obtain ⟨rfl,rfl⟩ := (visit_iff ..).mp first
    obtain ⟨rfl,_⟩ := (visit_iff ..).mp second
    exact (l.composed k).1

variable (s) (σ : Assignment n m) (formed : ContextFormation (rules T.entry) Δ)
  (typed : FormationSensitive.CtxMor (rules T.entry) Γ Δ σ)

def change : Section T Δ (subst σ A) where
  fibre := subst (liftSub σ) s.fibre
  member := subst (liftSub σ) s.member
  valid := s.valid.substitute (by
    cases s.valid.context with
    | snoc _ a hu => exact .snoc formed (a.substitute typed) hu) (typed.lift A)

theorem point_change (x : Term n) :
    (s.change σ formed typed).point (subst σ x) = subst σ (s.point x) :=
  (subst_inst0 σ x s.member).symm

theorem over_change (x : Term n) :
    (s.change σ formed typed).fibreAt (subst σ x) = subst σ (s.fibreAt x) :=
  (subst_inst0 σ x s.fibre).symm

variable {s}

def Receipt.change (r : s.Receipt hs x y) :
    (s.change σ formed typed).Receipt (hs.map (Call.atSub σ)) (subst σ x) (subst σ y) :=
  ⟨r.path.change σ formed typed,subst σ r.before,subst σ r.after,
    by rw [r.input,point_change],by rw [r.output,point_change]⟩

theorem Receipt.change_visit (r : s.Receipt hs x y) :
    (s.change σ formed typed).visit (r.path.change σ formed typed) (subst σ r.before) =
      some (r.change σ formed typed) ∧
    (r.change σ formed typed).path.origins = r.path.origins :=
  ⟨(visit_iff ..).mpr ⟨rfl,rfl⟩,rfl⟩

end Section

#print axioms Section.visit_iff
#print axioms Section.Receipt.typed
#print axioms Section.Receipt.factor
#print axioms Section.Receipt.change_visit

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport
