module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterDispatchTIsa

/-!
# A finite prepared register program

Compilation walks the deterministic register prefix, recording only the
operands of each instruction. It stops at the first open choice. The
next record's input handle must be the previous instruction's actual
reply; terminal results are not copied into dispatch code.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan

open Derivation (Matcher Store)
open Derivation.Conditions (PointedMatch Answers RegisterCode)
open RegisterInstruction
open PackedOccurrences (Codes)

variable {F T V B : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V} {codec : Codes (PointedMatch V B)}

inductive Plan (M : Matcher T V B) (A : Answers F T V B) (s : Store V) (codec : Codes (PointedMatch V B)) :
    RegisterCode F T → PointedMatch V B → RegisterCode.Exit F T V B → Type where
  | last {code seed exit} (fields : Fields) (packed : pack codec (prepare M A s code seed) seed = some fields)
      (stops : transfer (prepare M A s code seed) code seed (classify (prepare M A s code seed)) =
        some (.leave exit)) : Plan M A s codec code seed exit
  | next {code seed exit} (fields : Fields) (packed : pack codec (prepare M A s code seed) seed = some fields)
      (seed' : PointedMatch V B)
      (walks : transfer (prepare M A s code seed) code seed (classify (prepare M A s code seed)) =
        some (.continue code.tail seed'))
      (rest : Plan M A s codec code.tail seed' exit) : Plan M A s codec code seed exit

omit [DecidableEq V] in
theorem continues {op : Operands F T V B} {code rest : RegisterCode F T}
    {seed next : PointedMatch V B} {tag : Tag} (walks : transfer op code seed tag = some (.continue rest next)) :
    tag = .advance ∧ code.tail = rest ∧ op.update = some next := by
  cases tag with
  | failed | returned | wrongMatch => cases walks
  | choice =>
    obtain ⟨⟨cond, answers⟩, _, impossible⟩ := Option.map_eq_some_iff.mp walks
    cases impossible
  | advance =>
    obtain ⟨result, found, equal⟩ := Option.map_eq_some_iff.mp walks
    cases equal
    exact ⟨rfl, rfl, found⟩

omit [DecidableEq V] in
theorem stops {op : Operands F T V B} {code : RegisterCode F T}
    {seed : PointedMatch V B} {exit : RegisterCode.Exit F T V B} {tag : Tag}
    (leaves : transfer op code seed tag = some (.leave exit)) : tag ≠ .advance := by
  rintro rfl
  obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp leaves
  cases impossible

def compile (M : Matcher T V B) (A : Answers F T V B) (s : Store V)
    (codec : Codes (PointedMatch V B)) (code : RegisterCode F T) (seed : PointedMatch V B) :
    Option (Σ exit, Plan M A s codec code seed exit) :=
  let op := prepare M A s code seed
  match packed : pack codec op seed with
  | none => none
  | some fields =>
    match movement : transfer op code seed (classify op) with
    | none => none
    | some (.leave exit) => some ⟨exit, .last fields packed movement⟩
    | some (.continue next seed') =>
      have shape := continues movement
      let nextPlan := compile M A s codec code.tail seed'
      nextPlan.map fun ⟨exit, rest⟩ =>
        ⟨exit, .next fields packed seed' (shape.2.1.symm ▸ movement) rest⟩
termination_by code.length
decreasing_by
  have nonempty : code ≠ [] := by
    intro empty
    subst code
    cases movement
  cases code with
  | nil => exact False.elim (nonempty rfl)
  | cons head rest => simp

variable {code : RegisterCode F T} {seed : PointedMatch V B} {exit : RegisterCode.Exit F T V B}

def Plan.fields : Plan M A s codec code seed exit → Fields
  | .last fields _ _ | .next fields _ _ _ _ => fields

def Plan.records : ∀ {code seed exit}, Plan M A s codec code seed exit → List Fields
  | _, _, _, .last fields _ _ => [fields]
  | _, _, _, .next fields _ _ _ rest => fields :: rest.records

theorem Plan.seed_code (plan : Plan M A s codec code seed exit) :
    codec.encode seed = some plan.fields.expected := by
  cases plan with
  | last fields packed _ => exact (packed_operands codec _ seed packed).1
  | next fields packed _ _ _ => exact (packed_operands codec _ seed packed).1

theorem next_tag {fields : Fields} {seed' : PointedMatch V B}
    (packed : pack codec (prepare M A s code seed) seed = some fields)
    (walks : transfer (prepare M A s code seed) code seed (classify (prepare M A s code seed)) =
      some (.continue code.tail seed')) :
    fields.route fields.expected = .advance ∧ codec.encode seed' = some fields.update := by
  obtain ⟨advance, _, found⟩ := continues walks
  have encoded := (packed_operands codec _ seed packed).2
  rw [found, wordUpdate, Option.filter_eq_some_iff] at encoded
  exact ⟨(route_exact codec _ seed packed).2.2.trans advance, encoded.1⟩

theorem last_tag {fields : Fields}
    (packed : pack codec (prepare M A s code seed) seed = some fields)
    (leaves : transfer (prepare M A s code seed) code seed (classify (prepare M A s code seed)) =
      some (.leave exit)) : fields.route fields.expected ≠ .advance := by
  rw [(route_exact codec _ seed packed).2.2]
  exact stops leaves

theorem Plan.exact_exit (plan : Plan M A s codec code seed exit) :
    RegisterCode.execute M A s code seed = exit := by
  induction plan with
  | @last code seed exit fields packed done =>
    have exactLocal := local_exact M A s code seed
    rw [done] at exactLocal
    exact (Option.some.inj exactLocal).symm
  | @next code seed exit fields packed nextSeed walks rest ih =>
    have exactLocal := local_exact M A s code seed
    rw [walks] at exactLocal
    exact (Option.some.inj exactLocal).symm.trans ih

theorem passes_value {fields : Fields} {seed' : PointedMatch V B}
    (packed : pack codec (prepare M A s code seed) seed = some fields)
    (walks : transfer (prepare M A s code seed) code seed (classify (prepare M A s code seed)) =
      some (.continue code.tail seed'))
    (rest : Plan M A s codec code.tail seed' exit) :
    fields.update = rest.fields.expected :=
  Option.some.inj ((next_tag packed walks).2.symm.trans rest.seed_code)

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan
