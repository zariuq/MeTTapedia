module

public import Mettapedia.Machines.Cursor.RigidPosting
public import Mettapedia.Machines.IntegerLeafReuse

/-!
# Canonical integers in indexed PeTTa matches

Word and decimal records occupy disjoint ranges. This lets a query give
a rigid key to both, even inside another term. Other numeric representations
stay in the uncertain posting. A value comparison can identify an integer
with a float, without making their physical keys identical.

The classification concerns the payloads observed by a read. Addresses,
arena lifetimes and complete matching of private carriers are outside it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.IntegerPosting

open TermPathPosting (Term)
open IntegerLeafReuse (Leaf Represents spelling equal)
open PeTTaLeafEquality (valueEq)
open RigidPosting (Projection Admissible)

inductive Data where
  | symbol (id : Nat)
  | string (bytes : List UInt8)
  | truth (b : Bool)
  deriving DecidableEq

inductive Scalar where
  | data (item : Data)
  | word (n : Int)
  | wide (n : Int) (view : Leaf)
  | other (value : PeTTaLeafEquality.Num)

/-- Keys use the representation kept in a record. -/
inductive Token where
  | data (item : Data)
  | word (n : Int)
  | decimal (text : String)
  deriving DecidableEq

def fits (n : Int) := -(2^63) ≤ n ∧ n < 2^63

def WellFormed : Scalar → Prop
  | .word n => fits n
  | .wide n l => ¬ fits n ∧ Represents n l
  | .data _ | .other _ => True

def number : Scalar → Option PeTTaLeafEquality.Num
  | .data _ => none
  | .word n | .wide n _ => some (.int n)
  | .other n => some n

/-- Admitting all equal values is conservative for a consumer using a
stricter notion of matching. -/
def meets (x y : Scalar) : Prop :=
  match x, y with
  | .data a, .data b => a = b
  | _, _ => ∃ a b, number x = some a ∧ number y = some b ∧ valueEq a b = true

def token : Scalar → Option Token
  | .data a => some (.data a)
  | .word n => some (.word n)
  | .wide _ l => some (.decimal (spelling l))
  | .other _ => none

variable {x y : Scalar} {a b : Token}

/-- Numbers outside the word range must have a unique spelling. -/
theorem common_key (vx : WellFormed x) (vy : WellFormed y) (ok : meets x y)
    (left : token x = some a) (right : token y = some b) : a = b := by
  cases x <;> cases y <;> simp [token] at left right
  all_goals subst a; subst b
  all_goals simp [meets,number,valueEq,WellFormed] at vx vy ok
  · rw [ok]
  · rw [ok]
  · exact (vy.1 (ok ▸ vx)).elim
  · exact (vx.1 (ok.symm ▸ vy)).elim
  · rw [(IntegerLeafReuse.views.mp vx.2).1,(IntegerLeafReuse.views.mp vy.2).1,ok]

/-- Comparison with an existing decimal record. The untrusted spelling
has already been normalized at insertion. A bit mask or a bucket number
is insufficient to return a positive answer here. -/
theorem compare_record {x y : Int} {l : Leaf} {bytes : String}
    (query : WellFormed (.wide x l)) (row : WellFormed (.wide y (.decimal bytes))) :
    (spelling l == bytes) = valueEq (.int x) (.int y) := by
  cases l <;> exact IntegerLeafReuse.numeric_agreement query.2 row.2

theorem word_clash {x y : Int} {l : Leaf}
    (query : WellFormed (.word x)) (row : WellFormed (.wide y l)) :
    ¬ meets (.word x) (.wide y l) := by
  intro ok
  have bad := common_key query row ok rfl rfl
  cases bad

/-- Labels can have collisions, both at individual leaves and when
combining them into a term fingerprint. -/
structure Plan where
  table : Nat → Scalar
  leaf : Token → Nat
  bucket : Term → Nat
  path : List Nat

def Plan.projection (p : Plan) : Projection where
  label i := (token (p.table i)).map p.leaf
  bucket := p.bucket
  path := p.path

def Plan.agree (p : Plan) (i j : Nat) := meets (p.table i) (p.table j)

theorem Plan.admissible (p : Plan) (valid : ∀ i, WellFormed (p.table i)) :
    Admissible p.agree p.projection := by
  intro i j k l ok hl hr
  obtain ⟨a,ka,rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨b,kb,rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [common_key (valid i) (valid j) ok ka kb]

theorem Plan.observations {State : Type} (p : Plan) (valid : ∀ i, WellFormed (p.table i))
    {q : RigidPosting.Read State} (quiet : RigidPosting.Silent p.agree q) :
    RigidPosting.run p.projection q = RigidPosting.scan q :=
  RigidPosting.ordered (p.admissible valid) quiet

end Mettapedia.Machines.Cursor.IntegerPosting

