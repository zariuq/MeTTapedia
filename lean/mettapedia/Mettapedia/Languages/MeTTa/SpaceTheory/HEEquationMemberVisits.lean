module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationVisitCoverage

/-! # Compose member-local lookup receipts in the captured visibility order
A rank is local to the space instance and entry view which issued it.
Member keys below are supplied by the actual lookup. This is not a new
module-resolution algorithm. End of one member is not end of the lookup,
and a visitor cut cannot be followed by events from a later member. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.EquationMemberVisits
open EquationVisits
variable {M E : Type} [DecidableEq M]

def tag (m : M) (xs : List E) := xs.map (fun x => (m,x))
def prepend (xs : List E) : Verdict E → Verdict E
  | .complete ys => .complete (xs++ys)
  | .prefix_ why ys => .prefix_ why (xs++ys)
  | .unchecked => .unchecked

def assess : List M → List (M × Verdict E) → Verdict (M × E)
  | [],[] => .complete []
  | m::ms,(member,out)::reports =>
    if member ≠ m then .unchecked else match out with
    | .complete xs => prepend (tag m xs) (assess ms reports)
    | .prefix_ why xs => if reports.isEmpty then .prefix_ why (tag m xs) else .unchecked
    | .unchecked => .unchecked
  | _,_ => .unchecked

def closed (parts : List (M × List E)) := parts.map (fun (m,xs) => (m,Verdict.complete xs))
def observations (parts : List (M × List E)) := parts.flatMap (fun (m,xs) => tag m xs)

private theorem before_complete (xs : List E) (v : Verdict E) (word : List E) :
    prepend xs v = .complete word ↔ ∃ rest, v = .complete rest ∧ word = xs++rest := by
  cases v <;> simp [prepend,eq_comm (a:=word)]

private theorem before_cut (xs : List E) (v : Verdict E) (why : Reason) (word : List E) :
    prepend xs v = .prefix_ why word ↔ ∃ rest, v = .prefix_ why rest ∧ word = xs++rest := by
  cases v <;> simp [prepend,eq_comm (a:=word)]

private theorem close_all (parts : List (M × List E)) :
    assess (parts.map Prod.fst) (closed parts) = .complete (observations parts) := by
  induction parts with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨m,xs⟩
    change assess (m::_) ((m,.complete xs)::closed tail) = _
    simp only [assess,ne_eq,not_true_eq_false,ite_false,ih,prepend]
    rfl

theorem complete_exact (plan : List M) (reports : List (M × Verdict E)) (word : List (M × E)) :
    assess plan reports = .complete word ↔ ∃ parts, plan = parts.map Prod.fst ∧
      reports = closed parts ∧ word = observations parts := by
  constructor
  · intro yes
    induction plan generalizing reports word with
    | nil =>
      cases reports with
      | nil => cases yes; exact ⟨[],rfl,rfl,rfl⟩
      | cons => cases yes
    | cons m ms ih =>
      cases reports with
      | nil => cases yes
      | cons p reports =>
        rcases p with ⟨member,v⟩
        by_cases same : member=m
        · subst member
          cases v with
          | unchecked => simp [assess] at yes
          | prefix_ why xs => cases reports <;> simp [assess] at yes
          | complete xs =>
            obtain ⟨later,h,rfl⟩ := (before_complete ..).mp (by simpa only [assess,ne_eq,not_true_eq_false,ite_false] using yes)
            obtain ⟨parts,rfl,rfl,rfl⟩ := ih _ _ h
            exact ⟨(m,xs)::parts,rfl,rfl,rfl⟩
        · simp [assess,same] at yes
  · rintro ⟨parts,rfl,rfl,rfl⟩; exact close_all parts

private theorem close_then_cut (before : List (M × List E)) (m : M) (tail : List M) (why : Reason) (xs : List E) :
    assess (before.map Prod.fst ++ m::tail) (closed before ++ [(m,.prefix_ why xs)]) =
      .prefix_ why (observations before ++ tag m xs) := by
  induction before with
  | nil => simp [closed,observations,assess]
  | cons p ps ih =>
    rcases p with ⟨n,first⟩
    change assess (n::(ps.map Prod.fst ++ m::tail)) ((n,.complete first)::(closed ps ++ _)) = _
    simp only [assess,ne_eq,not_true_eq_false,ite_false,ih,prepend]
    simp [observations,List.append_assoc]

theorem cut_exact (plan : List M) (reports : List (M × Verdict E)) (why : Reason) (word : List (M × E)) :
    assess plan reports = .prefix_ why word ↔ ∃ before m tail xs,
      plan = before.map Prod.fst ++ m::tail ∧ reports = closed before ++ [(m,.prefix_ why xs)] ∧
      word = observations before ++ tag m xs := by
  constructor
  · intro yes
    induction plan generalizing reports word with
    | nil => cases reports <;> cases yes
    | cons m ms ih =>
      cases reports with
      | nil => cases yes
      | cons p reports =>
        rcases p with ⟨member,v⟩
        by_cases same : member=m
        · subst member
          cases v with
          | unchecked => simp [assess] at yes
          | prefix_ cause xs =>
            cases reports with
            | nil => obtain ⟨rfl,rfl⟩ := (by simpa [assess] using yes : cause=why ∧ tag m xs=word)
                     exact ⟨[],m,ms,xs,rfl,rfl,rfl⟩
            | cons => simp [assess] at yes
          | complete xs =>
            obtain ⟨later,h,rfl⟩ := (before_cut ..).mp (by simpa only [assess,ne_eq,not_true_eq_false,ite_false] using yes)
            obtain ⟨parts,at_,tail,last,rfl,rfl,rfl⟩ := ih _ _ h
            exact ⟨(m,xs)::parts,at_,tail,last,rfl,rfl,by simp [observations,List.append_assoc]⟩
        · simp [assess,same] at yes
  · rintro ⟨before,m,tail,xs,rfl,rfl,rfl⟩; exact close_then_cut before m tail why xs

end Mettapedia.Languages.MeTTa.SpaceTheory.EquationMemberVisits
