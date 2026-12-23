module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptIdentity

/-!
# Proof positions under a change of judgment

The key records both the declared answer and its entire proof.
A rank within that key distinguishes repeated submissions of one tree.
A change preserves all positions for a key exactly when no distinct
key in the source batch is identified with it. Subsequent insertion
may change a raw position even though every old rank survives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

instance : DecidableEq Receipt := fun x y =>
  if h : x.same y then .isTrue ((Receipt.same_iff x y).mp h)
  else .isFalse (mt (Receipt.same_iff x y).mpr h)

abbrev Key := Answer × Receipt
abbrev Ticket := Key × Nat

def key (r : Row) : Key := (r.toAnswer,r.origin.receipt)

def Change.key (m : Change) (k : Key) : Key := (m.answer k.1,m.send k.2)

def Change.ticket (m : Change) (t : Ticket) : Ticket := (m.key t.1,t.2)

theorem Change.key_id (k : Key) : identity.key k = k := by
  simp [key,answer_id,send_id]

theorem Change.ticket_id (t : Ticket) : identity.ticket t = t := by
  simp [ticket,key_id]

theorem Change.key_comp (m n : Change) (k : Key) :
    (m.comp n).key k = n.key (m.key k) := by
  simp [key,answer_comp,send_comp]

theorem Change.ticket_comp (m n : Change) (t : Ticket) :
    (m.comp n).ticket t = n.ticket (m.ticket t) := by
  simp [ticket,key_comp]

namespace Family

variable (f : Family) (ps : List Receipt) (k : Key) (t : Ticket)

def positions := f.locations ps k.1 k.2
def fetch := (f.positions ps t.1)[t.2]?

theorem fetch_valid {i : Nat} (h : f.fetch ps t = some i) :
    f.cites ps t.1.1 ⟨i,t.1.2⟩ :=
  (f.location_iff ..).mp (List.mem_of_getElem? h)

theorem positions_key :
    f.positions ps k = (f.rows ps).filterMap fun r =>
      if key r = k then some r.origin.position else none := by
  unfold positions locations
  apply List.filterMap_congr
  intro r _
  cases k
  simp [key,Receipt.same_iff]

def keys := (f.rows ps).map key

theorem keys_eq : f.keys ps =
    ps.filterMap (fun p => (f.check p).map fun a => (a,p)) := by
  unfold keys rows
  rw [List.map_filterMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 ps,List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨p,i⟩ _
  cases h : f.check p <;> simp [h,key]

theorem positions_length :
    (f.positions ps k).length = ((f.keys ps).filter (fun x => decide (x = k))).length := by
  rw [positions_key, List.length_filterMap_eq_countP, ← List.countP_eq_length_filter,keys,List.countP_map]
  apply congrArg (fun fn => (f.rows ps).countP fn)
  funext r
  by_cases h : key r = k <;> simp [h]

theorem available :
    (f.fetch ps t).isSome ↔
      t.2 < ((f.keys ps).filter (fun x => decide (x = t.1))).length := by
  rw [← positions_length]
  simp [fetch,Option.isSome_iff_exists,List.getElem?_eq_some_iff]

theorem keep {qs : List Receipt} (growth : ps.Sublist qs) (seen : (f.fetch ps t).isSome) :
    (f.fetch qs t).isSome := by
  rw [available,keys_eq] at seen ⊢
  exact Nat.lt_of_lt_of_le seen ((growth.filterMap _).filter _).length_le

end Family

variable {m : Change} {A B : Family} {ps qs : List Receipt}

/-- Reflection is local to the observation. Collisions elsewhere are
allowed and do not change this proof's list of positions. -/
def Reflects (m : Change) (A : Family) (ps : List Receipt) (k : Key) :=
  ∀ r ∈ A.rows ps, m.key (key r) = m.key k → key r = k

theorem Carries.positions_iff (all : Carries m A B ps) (k : Key) :
    B.positions (ps.map m.send) (m.key k) = A.positions ps k ↔ Reflects m A ps k := by
  constructor
  · intro eq r mem same
    have mapped : m.row r ∈ B.rows (ps.map m.send) := by
      rw [all.rows]
      exact List.mem_map_of_mem mem
    have here : r.origin.position ∈ B.positions (ps.map m.send) (m.key k) := by
      rw [B.positions_key]
      exact List.mem_filterMap.mpr ⟨_,mapped,by rw [ite_eq_left (show key (m.row r) = _ from same)]; rfl⟩
    rw [eq] at here
    obtain ⟨found,ok⟩ := (A.cites_iff ..).mp ((A.location_iff ..).mp here)
    obtain ⟨position,checked⟩ := (A.rows_iff _).mp mem
    have receipt : r.origin.receipt = k.2 := Option.some.inj (position.symm.trans found)
    rw [receipt] at checked
    exact Prod.ext (Option.some.inj (checked.symm.trans ok)) receipt
  · intro reflect
    rw [B.positions_key,A.positions_key,all.rows,List.filterMap_map]
    apply List.filterMap_congr
    intro r mem
    have iff : key (m.row r) = m.key k ↔ key r = k :=
      ⟨reflect r mem,fun e => congrArg m.key e⟩
    change (if key (m.row r) = m.key k then some (m.row r).origin.position else none) = _
    rw [if_congr iff rfl rfl]
    rfl

theorem Carries.natural (all : Carries m A B ps) (t : Ticket)
    (reflect : Reflects m A ps t.1) :
    B.fetch (ps.map m.send) (m.ticket t) = A.fetch ps t := by
  simp only [Family.fetch,Change.ticket,(all.positions_iff _).mpr reflect]

theorem Carries.keys (all : Carries m A B ps) :
    B.keys (ps.map m.send) = (A.keys ps).map m.key := by
  rw [Family.keys,all.rows,List.map_map,Family.keys,List.map_map]
  rfl

private theorem count_image (m : Change) (k : Key) (xs : List Key) :
    (xs.filter fun x => decide (x = k)).length ≤
      ((xs.map m.key).filter fun y => decide (y = m.key k)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases same : x = k
    · subst x
      simpa using ih
    · by_cases collapse : m.key x = m.key k
      · simpa [same,collapse] using ih.trans (Nat.le_succ _)
      · simpa [same,collapse] using ih

/-- A collision can only increase the number of tickets available
for the resulting key. It may change which occurrence a ticket names. -/
theorem Carries.survives (all : Carries m A B ps) (t : Ticket)
    (growth : (ps.map m.send).Sublist qs) (used : (A.fetch ps t).isSome) :
    (B.fetch qs (m.ticket t)).isSome := by
  apply B.keep _ _ growth
  rw [Family.available,all.keys]
  exact ((A.available _ _).mp used).trans_le (count_image _ _ _)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
