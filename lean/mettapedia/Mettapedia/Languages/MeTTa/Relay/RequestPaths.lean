module

public import Mettapedia.Languages.MeTTa.Relay.AllResults
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange

/-!
# Tabulating a typed request program

A response menu is a list of positions, not a set of values.
Returning from the left branch and returning the same value with
the same history on the right are two different executions. The
table contains the transcript and result at each such position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths

open Handler

variable {Q A B : Type} {R : Q → Type}

abbrev Menu (R : Q → Type) := (q : Q) → List (R q)
abbrev Row (R : Q → Type) (A : Type) := List (Sigma R) × A

def record (q : Q) (r : R q) (u : Row R A) : Row R A :=
  (⟨q,r⟩ :: u.1,u.2)

variable (menu : Menu R)

def table : Program Q R A → List (Row R A)
  | .ret a => [([],a)]
  | .fail => []
  | .choose p q => table p ++ table q
  | .ask q k => (menu q).flatMap fun r => (table (k r)).map (record q r)

inductive Visit : Program Q R A → Type
  | ret (a : A) : Visit (.ret a)
  | left {p q} : Visit p → Visit (.choose p q)
  | right {p q} : Visit q → Visit (.choose p q)
  | ask {q : Q} {k : R q → Program Q R A} (i : Fin (menu q).length) :
      Visit (k ((menu q).get i)) → Visit (.ask q k)

def visits : (p : Program Q R A) → List (Visit menu p)
  | .ret a => [.ret a]
  | .fail => []
  | .choose p q => (visits p).map .left ++ (visits q).map .right
  | .ask q k => (List.finRange (menu q).length).flatMap fun i =>
    (visits (k ((menu q).get i))).map (.ask i)

def row : {p : Program Q R A} → Visit menu p → Row R A
  | _,.ret a => ([],a)
  | _,.left d | _,.right d => row d
  | _,.ask (q := q) i d => record q ((menu q).get i) (row d)

theorem covered {p : Program Q R A} (d : Visit menu p) : d ∈ visits menu p := by
  induction d with
  | ret a => simp [visits]
  | left d h => simp [visits,h]
  | right d h => simp [visits,h]
  | ask i d h =>
    rw [visits,List.mem_flatMap]
    exact ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨d,h,rfl⟩⟩

theorem unique (p : Program Q R A) : (visits menu p).Nodup := by
  induction p with
  | ret a | fail => simp [visits]
  | choose p q ip iq =>
    rw [visits,List.nodup_append]
    refine ⟨ip.map (by intro a b h; cases h; rfl),iq.map (by intro a b h; cases h; rfl),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    intro impossible
    cases impossible
  | ask q k ih =>
    rw [visits,List.nodup_flatMap]
    refine ⟨fun i _ => (ih _).map (by intro a b h; cases h; rfl),?_⟩
    refine List.Pairwise.imp ?_ (List.nodup_finRange (menu q).length)
    intro i j ne
    apply List.disjoint_left.mpr
    intro v h g
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,same⟩ := List.mem_map.mp g
    cases same
    exact ne rfl

theorem rows (p : Program Q R A) : (visits menu p).map (row menu) = table menu p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq =>
    rw [visits,table,List.map_append,← ip,← iq,List.map_map,List.map_map]
    rfl
  | ask q k ih =>
    rw [visits,table,List.map_flatMap]
    conv => rhs; arg 2; rw [← List.map_get_finRange (menu q)]
    rw [List.flatMap_map]
    congr 1
    funext i
    rw [← ih,List.map_map,List.map_map]
    rfl

def visitAt (p : Program Q R A) (i : Fin (table menu p).length) : Visit menu p :=
  (visits menu p).get (Fin.cast (by simp [← rows menu p]) i)

theorem at_iff (p : Program Q R A) (i : Fin (table menu p).length) :
    row menu (visitAt menu p i) = (table menu p).get i := by
  unfold visitAt
  have eq := rows menu p
  simp only [List.get_eq_getElem]
  have enough : i.val < ((visits menu p).map (row menu)).length := by rw [eq]; exact i.isLt
  have cmp := List.getElem_map (row menu) (l := visits menu p) (h := enough)
  have he : ((visits menu p).map (row menu))[i.val]'enough = (table menu p)[i.val] := by
    simp only [eq]
  exact cmp.symm.trans he

theorem bijective (p : Program Q R A) : Function.Bijective (visitAt menu p) := by
  constructor
  · intro i j h
    have eq := (unique menu p).get_inj_iff.mp h
    exact Fin.ext (congrArg (@Fin.val (visits menu p).length) eq)
  · intro d
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (covered menu d)
    have same : (visits menu p).length = (table menu p).length := by simp [← rows menu p]
    exact ⟨Fin.cast same i,hi⟩

noncomputable def positions (p : Program Q R A) :
    Fin (table menu p).length ≃ Visit menu p :=
  Equiv.ofBijective _ (bijective menu p)

def paste (xs : List (Sigma R)) (u : Row R B) : Row R B := (xs ++ u.1,u.2)

/-- The table of a composite retains choice order and multiplicity.
The second tree is selected by the first result. -/
theorem bind (p : Program Q R A) (f : A → Program Q R B) :
    table menu (continueWith f p) =
      (table menu p).flatMap fun u => (table menu (f u.2)).map (paste u.1) := by
  induction p with
  | ret a =>
    have plain : (paste [] : Row R B → Row R B) = id := by
      funext x
      simp [paste]
    simp [continueWith,table,plain]
  | fail => rfl
  | choose p q ip iq => simp only [continueWith,table,List.flatMap_append,ip,iq]
  | ask q k ih =>
    rw [continueWith,table,table,List.flatMap_assoc]
    congr 1
    funext r
    rw [ih,List.map_flatMap,List.flatMap_map]
    congr 1
    funext u
    rw [List.map_map]
    rfl

theorem certified (p : Program Q R A) {P : A → Type} (h : AllResults.Reasons P p) :
    (table menu (AllResults.certify P p h)).map (fun row => (row.1,row.2.fst)) =
      table menu p := by
  have law := bind menu (AllResults.certify P p h) (fun z => .ret z.fst)
  rw [AllResults.forget] at law
  rw [law]
  induction table menu (AllResults.certify P p h) with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.flatMap_cons,← ih]
    simp [table,paste]

/-- A proof for this occurrence, rather than a proof that some result
with its value is allowed. -/
def reason {P : A → Type} : {p : Program Q R A} → (d : Visit menu p) →
    AllResults.Reasons P p → P (row menu d).2
  | _,.ret _,h => h
  | _,.left d,h => reason d h.1
  | _,.right d,h => reason d h.2
  | _,.ask i d,h => reason d (h ((menu _).get i))

def reasonAt {P : A → Type} (p : Program Q R A)
    (h : AllResults.Reasons P p) (i : Fin (table menu p).length) :
    P ((table menu p).get i).2 :=
  (congrArg (fun u : Row R A => P u.2) (at_iff menu p i)) ▸ reason menu (visitAt menu p i) h

end Mettapedia.Languages.MeTTa.Relay.RequestPaths
