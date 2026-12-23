module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedStatements

/-!
# The program with stored readings

An inference of the page of a definition knows its place and its sort arguments. The sorts of its unknowns are not
stored in it: the reader computes them, and it computes them again whenever they are asked for. The program that finds
the statement of a proof asks for them many times at every step. For an inference with many unknowns this takes nearly
all of its time.

`approvesFrom` is the same program, with the readings taken from somewhere else, for example from the table `readings d`,
which is computed once (`StoredReadings.read`). Its answer does not depend on where they come from (`approvesFrom_eq`).
So every theorem about `approves` is a theorem about `approvesFrom` too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open ParametricDecode (Declarations)
open ParametricSource (objects)
open RecordedProofs (Known)
open FamilyFormation

variable {H : Sorts} {name : String} {d : Declarations H}

/-- A function that gives the reading of every inference. -/
abbrev StoredReadings (d : Declarations H) := ∀ s : Site d, {r : Reading d // s.reading = r}

/-- The readings as the reader computes them. -/
abbrev StoredReadings.computed (d : Declarations H) : StoredReadings d := fun s => ⟨s.reading, rfl⟩

/-- **There is one such function.** Only the ways to compute it differ. -/
theorem StoredReadings.eq_computed (stored : StoredReadings d) : stored = .computed d :=
  funext fun s => Subtype.ext (stored s).2.symm

/-! ## The page -/

section Page
set_option smartUnfolding false
variable (stored : StoredReadings d)

/-- The inferences of a definition, with the readings from `stored`. -/
def inferencesFrom : ElaboratedFamily (.ofList d.constructors) (table (declared d.judgments) (claims H)) where
  Site := Site d
  Parameters s := Parameter (stored s).1.names
  frame s := ParametricSource.frame (stored s).1.scope
  premises s := (stored s).1.body.1
  conclusion s := (stored s).1.body.2

/-- **The page of a definition, with the readings from `stored`.** -/
abbrev pageFrom : Page (.ofList d.constructors) (declared d.judgments) (claims H) := split (inferencesFrom stored)

/-- It is the page of the definition. -/
theorem pageFrom_eq : pageFrom stored = pageOf d := by
  obtain rfl := stored.eq_computed
  rfl

instance : DecidableEq (pageFrom stored).Site := inferInstanceAs (DecidableEq (Site d))
instance : ∀ s, DecidableEq ((pageFrom stored).Parameters s) :=
  fun s => inferInstanceAs (DecidableEq (Parameter (stored s).1.names))
instance : ∀ s, DecidableEq ((pageFrom stored).frame s).Names := fun _ => inferInstanceAs (DecidableEq (Fin _))

/-- The names of the operations for proofs, as in `spelling`. -/
def spellingFrom : (pageFrom stored).Spelling where
  label s := "proof:" ++ (d.rules.get s.position).body.label
  names s := (stored s).1.names
  distinct s := (stored s).2 ▸ (d.rules.get s.position).distinct
  read _ x := x
  write _ u := u
  read_write _ _ := rfl

/-- Every sort parameter and every unknown, as in `shownOf`. -/
abbrev shownFrom : ∀ s, Known ((pageFrom stored).Parameters s) ((pageFrom stored).frame s).Names :=
  fun s => ⟨(stored s).1.names.attach, List.finRange _⟩

theorem mem_shownFrom (s : (pageFrom stored).Site) (n : ((pageFrom stored).frame s).Names) :
    n ∈ (shownFrom stored s).terms := List.mem_finRange n

/-! ## The program -/

variable (fresh : H name = none) {V : Type} {B : Frame (objects d V)}

theorem proofFrom_eq (q : Query (ParametricSource.relations d) B) :
    ProofIn fresh q = (pageFrom stored).ProofFor fresh (shownFrom stored) (spellingFrom stored) q := by
  obtain rfl := stored.eq_computed
  rfl

theorem equationFrom_eq :
    (pageFrom stored).TestOf fresh (shownFrom stored) (spellingFrom stored) B = Equation fresh B := by
  obtain rfl := stored.eq_computed
  rfl

variable [DecidableEq V] [DecidableEq B.Names]

/-- **Whether `p` proves the sequent `q`**, computed with the readings from `stored`. -/
def approvesFrom (q : Query (ParametricSource.relations d) B) (p : ProofIn fresh q)
    (holds : Equation fresh B → Bool := fun _ => false) : Bool :=
  (pageFrom stored).isProof fresh (shownFrom stored) (spellingFrom stored) (mem_shownFrom stored) q
    (cast (proofFrom_eq stored fresh q) p) fun test => holds (cast (equationFrom_eq stored fresh) test)

/-- **The answer is the same**, wherever the readings come from. -/
theorem approvesFrom_eq (q : Query (ParametricSource.relations d) B) (p : ProofIn fresh q)
    (holds : Equation fresh B → Bool) : approvesFrom stored fresh q p holds = approves fresh q p holds := by
  obtain rfl := stored.eq_computed
  rfl

end Page

/-! ## The table of a definition -/

/-- In the table that is read from a definition every inference has its reading at its place. -/
theorem getElem_readings {rs : List (Reading d)} (read : readings d = .ok rs) (s : Site d) :
    ∃ inside : s.position.val < rs.length, s.reading = rs[s.position.val] := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp read)
  have inside : s.position.val < (List.finRange d.rules.length).length := by simp
  have found := all.2 s.position.val inside (all.1 ▸ inside)
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at found
  exact ⟨all.1 ▸ inside, reading_site s found⟩

/-- **The readings from the table of the definition.** -/
def StoredReadings.table (rows : Array (Reading d)) (read : readings d = .ok rows.toList) : StoredReadings d := fun s =>
  ⟨rows[s.position.val]'(getElem_readings read s).1, (getElem_readings read s).2⟩

/-- **Read a definition once**, and take all readings from the table. -/
def StoredReadings.read (d : Declarations H) : Except String (StoredReadings d) :=
  match found : readings d with
  | .ok rs => .ok (.table rs.toArray (by rw [found]))
  | .error message => .error message

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
