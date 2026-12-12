module

public import Mettapedia.Logic.TierZero.ScopedSharing

/-! # Reusing a checked finite flat image with a schematic fallback

A proposed address is only a hint. A hit matches the complete authored
witness and scope. A miss runs the guest instance operation, so a fixed
specialization may be reused across proofs of an infinite guest. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Flat.Specialization
universe u
variable {T : Theory.{u}}

structure Row (T : Theory.{u}) where
  key : Key T
  result : Option (List (Sequent T) × Sequent T)

structure Cache (T : Theory.{u}) where
  entries : Array (Row T)
  licensed : ∀ row ∈ entries, row.result = (presentation T).inst row.key.1 row.key.2

variable [DecidableEq T.Decl] [DecidableEq T.J]

/-- Import a proposed foreign table by verifying every claimed primitive
result. A checked negative row represents a genuine refusal in this world. -/
def install? (entries : Array (Row T)) : Option (Cache T) :=
  if h : ∀ row ∈ entries, row.result = (presentation T).inst row.key.1 row.key.2
  then some ⟨entries,h⟩ else none

def build (T : Theory.{u}) (keys : List (Key T)) : Cache T :=
  ⟨(keys.map fun k => Row.mk k ((presentation T).inst k.1 k.2)).toArray,by
    intro row mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
    rfl⟩

variable [DecidableEq T.Rule]

def resolve (c : Cache T) (key : Key T) (hint : Option Nat) : Option (List (Sequent T) × Sequent T) :=
  match hint.bind (fun i => c.entries[i]?) with
  | some row => if row.key = key then row.result else (presentation T).inst key.1 key.2
  | none => (presentation T).inst key.1 key.2

omit [DecidableEq T.J] in
theorem resolve_eq (c : Cache T) (key : Key T) (hint : Option Nat) :
    resolve c key hint = (presentation T).inst key.1 key.2 := by
  cases hint with
  | none => rfl
  | some i =>
    cases h : c.entries[i]? with
    | none => simp [resolve,h]
    | some row =>
      by_cases good : row.key = key
      · have checked := c.licensed row (Array.mem_of_getElem? h)
        simpa [resolve,h,good] using good ▸ checked
      · simp [resolve,h,good]

abbrev machine (c : Cache T) : Presentation where
  J := Sequent T
  R := Option Nat × Reason T.Rule
  A := List T.Decl
  side _ := false
  inst w Γ := resolve c (w.2,Γ) w.1

def erase (c : Cache T) (tape : List (Node (machine c))) : Graph T :=
  tape.map fun n => (n.1.2,n.2)

private theorem parents_eq (c : Cache T) (look : Kid → Option (Sequent T))
    (ps : List (Sequent T)) (ks : List Kid) :
    discharge (P := machine c) look ps ks = discharge (P := presentation T) look ps ks := by
  induction ps generalizing ks with
  | nil => cases ks <;> rfl
  | cons _ _ ih => cases ks <;> simp [discharge,machine,presentation,ih]

theorem run_eq (c : Cache T) (lib done : List (Sequent T)) (tape : List (Node (machine c))) :
    run (P := machine c) lib done tape = run (P := presentation T) lib done (erase c tape) := by
  induction tape generalizing done with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨⟨hint,r⟩,Γ,ks⟩ := row
    have look : lookup (P := machine c) lib done = lookup (P := presentation T) lib done := by
      funext k; cases k <;> rfl
    change run (P := machine c) lib done (((hint,r),Γ,ks) :: rest) =
      run (P := presentation T) lib done ((r,Γ,ks) :: erase c rest)
    have get : (machine c).inst (hint,r) Γ = (presentation T).inst r Γ := resolve_eq c (r,Γ) hint
    cases hit : (presentation T).inst r Γ with
    | none => rw [run_miss _ _ (get.trans hit),run_miss _ _ hit]
    | some row =>
      obtain ⟨ps,j⟩ := row
      rw [run_hit _ _ (get.trans hit),run_hit _ _ hit,parents_eq,look,ih]

theorem check_eq (c : Cache T) (lib : List (Sequent T)) (tape : List (Node (machine c)))
    (root : Kid) (j : Sequent T) :
    check lib tape root j = checkGraph lib (erase c tape) root j := by
  unfold checkGraph check
  rw [run_eq]; cases run (P := presentation T) lib [] (erase c tape) <;> rfl

def link (c : Cache T) (hint : Key T → Option Nat) (g : Graph T) : List (Node (machine c)) :=
  g.map fun n => ((hint (n.1,n.2.1),n.1),n.2)

omit [DecidableEq T.J] in
theorem linked (c : Cache T) (hint : Key T → Option Nat) (g : Graph T) :
    erase c (link c hint g) = g := by simp [erase,link,List.map_map,Function.comp_def]

/-- Even the fixed empty specialization checks every derivable member of the
sharing example. A constant, out-of-range hint is sufficient. -/
theorem infinite_fallback (n : Nat) :
    let c := build Sharing.theory []
    check [] (link c (fun _ => some 0) (Sharing.dag n)) (.node n) (Sharing.goal n) = true := by
  dsimp only
  have h := check_eq (T := Sharing.theory) (build Sharing.theory []) []
    (link (build Sharing.theory []) (fun _ => some 0) (Sharing.dag n)) (.node n) (Sharing.goal n)
  rw [linked (T := Sharing.theory) (build Sharing.theory []) (fun _ => some 0) (Sharing.dag n)] at h
  exact h.trans (Sharing.dag_accepts n)

theorem forged_start_refused :
    install? (T := Sharing.theory) #[⟨(.applyRule 0,[]),some ([],Sharing.goal 7)⟩] = none := by
  decide +kernel

#print axioms check_eq
#print axioms infinite_fallback
end Mettapedia.Logic.TierZero.Scoped.Flat.Specialization
