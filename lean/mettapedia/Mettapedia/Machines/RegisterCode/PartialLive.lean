module

public import Mettapedia.Machines.RegisterCode.PartialCompare
public import Mettapedia.Machines.RegisterCode.PartialBlocks

/-!
# Live registers across a call with two return addresses

Keep the comparison slots and the ordinary continuation's live
registers except the slots it is about to write. Add the entire
live-in of the absence arm. This last union matters even for the
destination of the ordinary return. The absence path writes no
result there.

Local inequalities on code labels suffice for cyclic programs.
The machine can retain the caller's registers as a sparse frame.
Both the number of transfers and the choice of exit are preserved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.Partial.Live

variable {V L O P H J : Type}

abbrev Code (L O P H : Type) := List (Instr L O P H)
abbrev Blocks (V L O P H J : Type) := Graph V L P H J (Code L O P H)

def Agree (slots : Finset ℕ) (r t : Regs V) := ∀ i ∈ slots, r i = t i

def keep (slots : Finset ℕ) (t : Regs V) : Regs V :=
  fun i => if i ∈ slots then t i else none

theorem retained {slots : Finset ℕ} {r t : Regs V} (agree : Agree slots r t) :
    Agree slots r (keep slots t) :=
  fun i hi => by rw [keep, ite_eq_left hi, agree i hi]

def across (π : Patterns P) (live : J → Finset ℕ) (p : P) (body : J) (miss : Absence V J) :=
  (((live body) \ (π.patSlots p).toFinset) ∪ (π.patReads p).toFinset) ∪
    match miss with
    | .arm label => live label
    | _ => ∅

def needed (π : Patterns P) (live : J → Finset ℕ) :
    Site V L P H J (Code L O P H) → Finset ℕ
  | .block body => liveIn π body ∅
  | .empty => ∅
  | .invoke _ args => operandRegs args
  | .test k a b => live k ∪ (live a ∪ live b)
  | .bind k p body miss => live k ∪ across π live p body miss

def Le (π : Patterns P) (live : J → Finset ℕ) (blocks : Blocks V L O P H J) :=
  ∀ j, needed π live (blocks j) ⊆ live j

variable (S : Sem V L O P H) (enter : Entry V H J)
  (blocks : Blocks V L O P H J) (ask : H → List V → Option V) (live : J → Finset ℕ)

/-- Retain only slots needed after the protected operand. The operand
itself still starts with the original input. -/
def compact : Flow V (PC V J)
  | none => .finish .decline
  | some (j,r) =>
    match blocks j with
    | .bind key p body miss =>
      .ask (some (key,r)) (exits S p body (keep (across S.toPatterns live p body miss) r) miss)
    | .test key a b =>
      let saved := keep (live a ∪ live b) r
      .ask (some (key,r)) ⟨fun v => (S.truth v).map fun t => (if t then a else b,saved),none⟩
    | _ => flow S enter blocks (fun body r => answer (exec S ask body r)) (some (j,r))

inductive Together (live : J → Finset ℕ) : PC V J → PC V J → Prop where
  | missed : Together live none none
  | atLabel {j r t} : Agree (live j) r t → Together live (some (j,r)) (some (j,t))

theorem same_pc (pc : PC V J) : Together live pc pc := by
  match pc with
  | none => exact .missed
  | some _ => exact .atLabel fun _ _ => rfl

theorem write {r t : Regs V} {p : P} {body : J} {miss : Absence V J}
    (saved : Agree (across S.toPatterns live p body miss) r t) (v : V) :
    Together live (normal S p body r v) (normal S p body t v) := by
  have paired := S.bindLet_local (p := p) (v := v) (R₁ := r) (R₂ := t)
    (fun i hi => saved i (Finset.mem_union_left _
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))))
  unfold normal
  generalize left : S.bindLet p v r = r' at *
  generalize right : S.bindLet p v t = t' at *
  cases paired with
  | none => exact .missed
  | some bound =>
    apply Together.atLabel
    intro i hi
    by_cases writes : i ∈ S.patSlots p
    · exact bound i writes
    · rw [S.bindLet_frame left i writes, S.bindLet_frame right i writes]
      exact saved i (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hi,fun mem => writes (List.mem_toFinset.mp mem)⟩)))

private theorem answered {left right : Option (Outcome V)}
    (pair : Option.Rel (Outcome.Agree ∅) left right) : answer left = answer right := by
  cases pair with
  | none => rfl
  | @some a b eq =>
    cases a <;> cases b <;> simp only [Outcome.Agree] at eq
    · rfl
    · exact congrArg some eq

theorem preserves (checked : Le S.toPatterns live blocks) :
    Coupled (Together live)
      (flow S enter blocks (fun body r => answer (exec S ask body r)))
      (compact S enter blocks ask live) := by
  intro i j matchPC
  cases matchPC with
  | missed => rfl
  | @atLabel loc r t agree =>
    have fits : Agree (needed S.toPatterns live (blocks loc)) r t :=
      fun i member => agree i (checked _ member)
    cases eq : blocks loc with
    | block body =>
      rw [eq,needed] at fits
      have same := answered (exec_live S ask body ∅ r t fits)
      simp only [compact,flow,eq,same,Relates]
    | empty => simp only [compact,flow,eq,Relates]
    | invoke h args =>
      rw [eq,needed] at fits
      simp only [compact,flow,eq,Relates,readAll_congr S fits]
      exact same_pc live _
    | test key a b =>
      rw [eq,needed] at fits
      have saved := retained (slots := live a ∪ live b) (r := r) (t := t)
        (fun i h => fits i (Finset.mem_union_right _ h))
      simp only [compact,flow,eq,Relates]
      refine ⟨.atLabel (fun i h => fits i (Finset.mem_union_left _ h)),?_,.none⟩
      intro v
      cases S.truth v with
      | none => exact .missed
      | some bval =>
        cases bval with
        | false => exact .atLabel fun i h => saved i (Finset.mem_union_right _ h)
        | true => exact .atLabel fun i h => saved i (Finset.mem_union_left _ h)
    | bind key p body miss =>
      rw [eq,needed] at fits
      have saved := retained (slots := across S.toPatterns live p body miss) (r := r) (t := t)
        (fun i h => fits i (Finset.mem_union_right _ h))
      simp only [compact,flow,eq,Relates]
      refine ⟨.atLabel (fun i h => fits i (Finset.mem_union_left _ h)),write S live saved,?_⟩
      cases miss with
      | escape => exact .none
      | token v => exact .some (write S live saved v)
      | arm label => exact .some (.atLabel fun i h => saved i (Finset.mem_union_right _ h))

end Mettapedia.Machines.RegisterCode.Partial.Live
