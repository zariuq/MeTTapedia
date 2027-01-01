module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Certificates
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ClosedExploration
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BackwardReach
public import Mettapedia.OSLF.Framework.FiniteModelSearch
public import Mettapedia.Machines.LevinSearch.BinaryCodes

/-!
# Searching for explanations

A verdict's explanation is a certificate, and a certificate has a description: a bit string that
decodes to it. Levin search runs every code in rounds, giving a code of description length `ℓ` the work
`2^(r - ℓ)` in round `r` (`Machines/LevinSearch`).

- **Certificates as candidates** (`CertificateCandidate`): a carrier size, a junk value and the cells
  of a model, written in unary (`decode_encode`). The certificate's preorder is the one its rules force
  (`Certificate.ofContextualCells`).
- **Asking** (`ask`): a hinted candidate first, such as one the cell finder produced; then the region the
  term reaches, a closed region grown from it, a closed canonical region when canonical forms are given,
  and a proof search and a refutation search over codes, all within the same rounds. The answer is
  proved, refuted, or open with its rounds.
  Proved and refuted answers are sound (`ask_proved`, `ask_refuted`). An open answer bounds every
  explanation (`ask_open`). Every certificate that decides the question is reached by enough rounds
  (`ask_complete`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.Framework.FiniteModels (Certificate Cells Signature)
open Mettapedia.Machines.LevinSearch

/-! ## Certificates as candidates -/

/-- **A candidate certificate**: a carrier `Fin (size + 1)`, a junk value, and the cells of a model. -/
structure CertificateCandidate where
  size : ℕ
  junk : Fin (size + 1)
  cells : Cells (Fin (size + 1))
  deriving DecidableEq, Repr

namespace CertificateCandidate

/-- The certificate a candidate describes, with the preorder its rules force. -/
def certificate (candidate : CertificateCandidate) (signature : Signature) (language : LanguageDef.Source) :
    Certificate (Fin (candidate.size + 1)) :=
  Certificate.ofContextualCells (List.finRange (candidate.size + 1)) (fun entry => List.mem_finRange entry)
    candidate.junk signature candidate.cells language

/-- A declared bound on the cost of checking a candidate. -/
def cost (candidate : CertificateCandidate) : ℕ := (candidate.size + 1) ^ 4 + candidate.cells.length

/-- A number in unary: that many `true`s, then `false`. -/
def unary (number : ℕ) : List Bool := List.replicate number true ++ [false]

/-- Read a number in unary. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun read => (read.1 + 1, read.2)

theorem readUnary_replicate (rest : List Bool) :
    ∀ number, readUnary (List.replicate number true ++ false :: rest) = some (number, rest)
  | 0 => rfl
  | number + 1 => by
    simp [List.replicate_succ, readUnary, readUnary_replicate rest number]

theorem readUnary_unary (number : ℕ) (rest : List Bool) : readUnary (unary number ++ rest) = some (number, rest) := by
  rw [unary, List.append_assoc, List.singleton_append]
  exact readUnary_replicate rest number

/-- Read cells: each a slot, an input and a value below the carrier size. -/
def readCells (size : ℕ) : ℕ → List Bool → Option (Cells (Fin (size + 1)) × List Bool)
  | 0, bits => some ([], bits)
  | count + 1, bits =>
    match readUnary bits with
    | none => none
    | some (slot, bits) =>
      match readUnary bits with
      | none => none
      | some (input, bits) =>
        match readUnary bits with
        | none => none
        | some (value, bits) =>
          if inside : value < size + 1 then
            (readCells size count bits).map fun read => (((slot, input), ⟨value, inside⟩) :: read.1, read.2)
          else none

/-- Write cells. -/
def writeCells {size : ℕ} : Cells (Fin (size + 1)) → List Bool
  | [] => []
  | ((slot, input), value) :: cells => unary slot ++ unary input ++ unary value.val ++ writeCells cells

theorem readCells_writeCells {size : ℕ} : ∀ (cells : Cells (Fin (size + 1))) (rest : List Bool),
    readCells size cells.length (writeCells cells ++ rest) = some (cells, rest)
  | [], rest => rfl
  | ((slot, input), value) :: cells, rest => by
    simp only [writeCells, List.length_cons, List.append_assoc, readCells, readUnary_unary, value.isLt, dite_true,
      readCells_writeCells cells rest, Option.map_some]

/-- **Decode a candidate**: its size, its junk value, its number of cells, and the cells, using every bit. -/
def decode (bits : List Bool) : Option CertificateCandidate :=
  match readUnary bits with
  | none => none
  | some (size, bits) =>
    match readUnary bits with
    | none => none
    | some (junk, bits) =>
      if inside : junk < size + 1 then
        match readUnary bits with
        | none => none
        | some (count, bits) =>
          match readCells size count bits with
          | some (cells, []) => some ⟨size, ⟨junk, inside⟩, cells⟩
          | _ => none
      else none

/-- Encode a candidate. -/
def encode (candidate : CertificateCandidate) : List Bool :=
  unary candidate.size ++ unary candidate.junk.val ++ unary candidate.cells.length ++ writeCells candidate.cells

/-- **Every candidate has a code.** -/
theorem decode_encode (candidate : CertificateCandidate) : decode (encode candidate) = some candidate := by
  obtain ⟨size, junk, cells⟩ := candidate
  have read := readCells_writeCells cells []
  rw [List.append_nil] at read
  simp only [encode, decode, List.append_assoc, readUnary_unary, junk.isLt, dite_true, read]

end CertificateCandidate

/-! ## Asking -/

/-- **Evidence** about a formula at a term: a candidate certificate, which maps the language onto a finite
structure; the region the term reaches in some rounds, which sits inside the language; a closed region
grown in some rounds, which decides forward formulas exactly in an equation-free language; a closed
canonical region, which decides behavioural formulas exactly modulo the equations; a backward search from named
goals, which decides reaching them in a first-order language; or a certified decider the language provides
(`Decider`), exact where it answers. -/
inductive Evidence where
  | certificate (candidate : CertificateCandidate)
  | exploration (rounds : ℕ)
  | closedRegion (rounds : ℕ)
  | canonicalRegion (rounds : ℕ)
  | backward (rounds : ℕ)
  | decided
  deriving DecidableEq, Repr

/-- **An answer**: proved or refuted with its evidence, or open after some rounds. -/
inductive Answer where
  | proved (evidence : Evidence)
  | refuted (evidence : Evidence)
  | unknown (rounds : ℕ)
  deriving DecidableEq, Repr

variable (relEnv : RelationEnv) (signature : Signature) (language : LanguageDef.Source) (fuel : ℕ) (formula : Formula 0)
  (term : Pattern)

/-- A candidate proves the formula at the term. -/
def provesBy (candidate : CertificateCandidate) : Bool :=
  proves (candidate.certificate signature language) language formula term

/-- A candidate refutes the formula at the term. -/
def refutesBy (candidate : CertificateCandidate) : Bool :=
  refutes (candidate.certificate signature language) language formula term

/-- Whether evidence establishes the formula at the term, given canonical forms or none. -/
def Evidence.establishes (forms : Option (CanonicalForms relEnv language fuel)) : Evidence → Bool
  | .certificate candidate => formsReference forms && provesBy signature language formula term candidate
  | .exploration rounds => formsReference forms && exploresFrom relEnv language fuel formula term rounds
  | .closedRegion rounds => formsReference forms && language.isEquationFree && formula.forward &&
      decideFrom relEnv language fuel formula term rounds == some true
  | .canonicalRegion rounds => match forms with
    | some forms => formula.behaviouralIn forms.labels &&
        decideCanonical relEnv language fuel forms.canon forms.domain forms.presentations formula term rounds
          forms.reading.rules ==
          some true
    | none => false
  | .backward rounds => formsReference forms && backwardEstablishes language formula term rounds
  | .decided => false

/-- Whether evidence refutes the formula at the term, given canonical forms or none. -/
def Evidence.refutes (forms : Option (CanonicalForms relEnv language fuel)) : Evidence → Bool
  | .certificate candidate => formsReference forms && refutesBy signature language formula term candidate
  | .exploration rounds => formsReference forms && exploresAgainstFrom relEnv language fuel formula term rounds
  | .closedRegion rounds => formsReference forms && language.isEquationFree && formula.forward &&
      decideFrom relEnv language fuel formula term rounds == some false
  | .canonicalRegion rounds => match forms with
    | some forms => formula.behaviouralIn forms.labels &&
        decideCanonical relEnv language fuel forms.canon forms.domain forms.presentations formula term rounds
          forms.reading.rules ==
          some false
    | none => false
  | .backward rounds => formsReference forms && backwardRefutes language formula term rounds
  | .decided => false

/-- The evidence `ask` weighs: the hint, the region the term reaches, a closed region grown from the term,
a closed canonical region grown from it, what Levin search finds for a proof and for a refutation, and a backward
search from the goals the formula names. -/
def gathered (hint : Option CertificateCandidate) (rounds : ℕ) : List Evidence :=
  hint.toList.map .certificate ++ [.exploration rounds, .closedRegion rounds, .canonicalRegion rounds] ++
    (explain CertificateCandidate.decode CertificateCandidate.cost (provesBy signature language formula term)
      rounds).toList.map (.certificate ·.1) ++
    (explain CertificateCandidate.decode CertificateCandidate.cost (refutesBy signature language formula term)
      rounds).toList.map (.certificate ·.1) ++ [.backward rounds]

/-- **Ask** whether a formula holds at a term: the first gathered evidence that establishes it, or else
the first that refutes it, or an open answer. Canonical forms, when given, read the language modulo its
equations. -/
def ask (hint : Option CertificateCandidate) (rounds : ℕ) (forms : Option (CanonicalForms relEnv language fuel) := none) :
    Answer :=
  match (gathered signature language formula term hint rounds).find?
      (Evidence.establishes relEnv signature language fuel formula term forms) with
  | some evidence => .proved evidence
  | none =>
    match (gathered signature language formula term hint rounds).find?
        (Evidence.refutes relEnv signature language fuel formula term forms) with
    | some evidence => .refuted evidence
    | none => .unknown rounds

variable {relEnv signature language fuel formula term}

/-- **Evidence that establishes holds**, in every reading the canonical forms are for. -/
theorem Evidence.establishes_sound {forms : Option (CanonicalForms relEnv language fuel)} {reading : LanguageReading}
    (compatible : FormsFor forms reading) {evidence : Evidence}
    (checked : evidence.establishes relEnv signature language fuel formula term forms = true) :
    (referenceStructure relEnv language reading).sat Env.closed formula term := by
  cases evidence with
  | certificate candidate =>
    simp only [Evidence.establishes, Bool.and_eq_true] at checked
    exact proves_sound checked.2 (reference_of_formsFor compatible checked.1)
  | exploration rounds =>
    simp only [Evidence.establishes, Bool.and_eq_true] at checked
    exact exploresFrom_sound checked.2 (reference_of_formsFor compatible checked.1)
  | closedRegion rounds =>
    simp only [Evidence.establishes, Bool.and_eq_true, beq_iff_eq] at checked
    exact (decideFrom_sound checked.1.1.2 checked.1.2 checked.2 (reference_of_formsFor compatible checked.1.1.1)).mp
      rfl
  | canonicalRegion rounds =>
    cases forms with
    | none => cases checked
    | some forms =>
      simp only [Evidence.establishes, Bool.and_eq_true, beq_iff_eq] at checked
      rw [← show forms.reading = reading from compatible]
      exact (decideCanonical_sound_on forms.canonical forms.coherent checked.1 checked.2).mp rfl
  | backward rounds =>
    simp only [Evidence.establishes, Bool.and_eq_true] at checked
    exact backwardEstablishes_sound checked.2 (reference_of_formsFor compatible checked.1)
  | decided => cases checked

/-- **Evidence that refutes fails**, in every reading the canonical forms are for. -/
theorem Evidence.refutes_sound {forms : Option (CanonicalForms relEnv language fuel)} {reading : LanguageReading}
    (compatible : FormsFor forms reading) {evidence : Evidence}
    (checked : evidence.refutes relEnv signature language fuel formula term forms = true) :
    ¬ (referenceStructure relEnv language reading).sat Env.closed formula term := by
  cases evidence with
  | certificate candidate =>
    simp only [Evidence.refutes, Bool.and_eq_true] at checked
    exact GeneratedLogic.refutes_sound checked.2 (reference_of_formsFor compatible checked.1)
  | exploration rounds =>
    simp only [Evidence.refutes, Bool.and_eq_true] at checked
    exact exploresAgainstFrom_sound checked.2 (reference_of_formsFor compatible checked.1)
  | closedRegion rounds =>
    simp only [Evidence.refutes, Bool.and_eq_true, beq_iff_eq] at checked
    exact fun holds => Bool.false_ne_true ((decideFrom_sound checked.1.1.2 checked.1.2 checked.2
      (reference_of_formsFor compatible checked.1.1.1)).mpr holds)
  | canonicalRegion rounds =>
    cases forms with
    | none => cases checked
    | some forms =>
      simp only [Evidence.refutes, Bool.and_eq_true, beq_iff_eq] at checked
      rw [← show forms.reading = reading from compatible]
      exact fun holds =>
        Bool.false_ne_true ((decideCanonical_sound_on forms.canonical forms.coherent checked.1 checked.2).mpr holds)
  | backward rounds =>
    simp only [Evidence.refutes, Bool.and_eq_true] at checked
    exact backwardRefutes_sound checked.2 (reference_of_formsFor compatible checked.1)
  | decided => cases checked

/-- **A proved answer holds**, in every reading the canonical forms are for: without them, in every reading. -/
theorem ask_proved_in {hint : Option CertificateCandidate} {rounds : ℕ} {forms : Option (CanonicalForms relEnv language fuel)}
    {reading : LanguageReading} (compatible : FormsFor forms reading) {evidence : Evidence}
    (answered : ask relEnv signature language fuel formula term hint rounds forms = .proved evidence) :
    (referenceStructure relEnv language reading).sat Env.closed formula term := by
  unfold ask at answered
  split at answered
  · rename_i found
    cases answered
    exact Evidence.establishes_sound compatible (List.find?_some found)
  · split at answered <;> cases answered

/-- **A refuted answer fails**, in every reading the canonical forms are for: without them, in every reading. -/
theorem ask_refuted_in {hint : Option CertificateCandidate} {rounds : ℕ}
    {forms : Option (CanonicalForms relEnv language fuel)} {reading : LanguageReading} (compatible : FormsFor forms reading)
    {evidence : Evidence} (answered : ask relEnv signature language fuel formula term hint rounds forms = .refuted evidence) :
    ¬ (referenceStructure relEnv language reading).sat Env.closed formula term := by
  unfold ask at answered
  split at answered
  · cases answered
  · split at answered
    · rename_i found
      cases answered
      exact Evidence.refutes_sound compatible (List.find?_some found)
    · cases answered

/-- **A proved answer holds** in the reading of the canonical forms, the syntax theory without them. -/
theorem ask_proved {hint : Option CertificateCandidate} {rounds : ℕ} {forms : Option (CanonicalForms relEnv language fuel)}
    {evidence : Evidence} (answered : ask relEnv signature language fuel formula term hint rounds forms = .proved evidence) :
    (referenceStructure relEnv language (formsReading forms)).sat Env.closed formula term :=
  ask_proved_in (formsFor_formsReading forms) answered

/-- **A refuted answer fails** in the reading of the canonical forms, the syntax theory without them. -/
theorem ask_refuted {hint : Option CertificateCandidate} {rounds : ℕ} {forms : Option (CanonicalForms relEnv language fuel)}
    {evidence : Evidence} (answered : ask relEnv signature language fuel formula term hint rounds forms = .refuted evidence) :
    ¬ (referenceStructure relEnv language (formsReading forms)).sat Env.closed formula term :=
  ask_refuted_in (formsFor_formsReading forms) answered

/-- **An open answer bounds every explanation**: every candidate that proves or refutes the formula at the
term has `ℓ + ⌈log₂ t⌉ + 1 > rounds` for its code. -/
theorem ask_open {hint : Option CertificateCandidate} {rounds : ℕ} {forms : Option (CanonicalForms relEnv language fuel)}
    (answered : ask relEnv signature language fuel formula term hint rounds forms = .unknown rounds)
    (candidate : CertificateCandidate)
    (decides : provesBy signature language formula term candidate = true ∨
      refutesBy signature language formula term candidate = true)
    (reference : formsReference forms = true := by rfl) :
    rounds < Codes.codeLength candidate.encode + Nat.clog 2 candidate.cost + 1 := by
  unfold ask at answered
  split at answered
  · cases answered
  · rename_i noProof
    split at answered
    · cases answered
    · rename_i noRefutation
      have noProofSearch : explain CertificateCandidate.decode CertificateCandidate.cost
          (provesBy signature language formula term) rounds = none := by
        cases found : explain CertificateCandidate.decode CertificateCandidate.cost
            (provesBy signature language formula term) rounds with
        | none => rfl
        | some answer =>
          have member : Evidence.certificate answer.1 ∈ gathered signature language formula term hint rounds := by
            simp [gathered, found]
          have rejected := List.find?_eq_none.mp noProof _ member
          simp [Evidence.establishes, answer.2, reference] at rejected
      have noRefutationSearch : explain CertificateCandidate.decode CertificateCandidate.cost
          (refutesBy signature language formula term) rounds = none := by
        cases found : explain CertificateCandidate.decode CertificateCandidate.cost
            (refutesBy signature language formula term) rounds with
        | none => rfl
        | some answer =>
          have member : Evidence.certificate answer.1 ∈ gathered signature language formula term hint rounds := by
            simp [gathered, found]
          have rejected := List.find?_eq_none.mp noRefutation _ member
          simp [Evidence.refutes, answer.2, reference] at rejected
      rcases decides with proving | refuting
      · exact exhausted_bound _ _ _ noProofSearch (CertificateCandidate.decode_encode candidate) proving
      · exact exhausted_bound _ _ _ noRefutationSearch (CertificateCandidate.decode_encode candidate) refuting

/-- **Asking is complete in the limit** for certificates: if some candidate proves or refutes the formula
at the term, enough rounds answer. -/
theorem ask_complete (hint : Option CertificateCandidate) (forms : Option (CanonicalForms relEnv language fuel))
    {candidate : CertificateCandidate}
    (decides : provesBy signature language formula term candidate = true ∨
      refutesBy signature language formula term candidate = true)
    (reference : formsReference forms = true := by rfl) :
    ∃ rounds, ∀ more, rounds ≤ more → ask relEnv signature language fuel formula term hint more forms ≠ .unknown more := by
  refine ⟨Codes.codeLength candidate.encode + Nat.clog 2 candidate.cost + 1, fun more enough answered => ?_⟩
  have := ask_open answered candidate decides reference
  omega

/-! ## Certified deciders -/

/-- **A certified decider** for a language: a decision procedure on some formulas and terms, exact in the
language's reference structure wherever it answers. A language whose canonical regions do not reach a former (the
parts of a set, for splits) can supply one built on its own semantics. -/
structure Decider (relEnv : RelationEnv) (language : LanguageDef.Source) (reading : LanguageReading := .syntax) where
  decide : Formula 0 → Pattern → Option Bool
  exact : ∀ {formula : Formula 0} {term : Pattern} {answer : Bool}, decide formula term = some answer →
    ((referenceStructure relEnv language reading).sat Env.closed formula term ↔ answer = true)

variable (relEnv signature language fuel formula term) in
/-- **Ask, with a certified decider**: the decider's answer when it gives one, and otherwise `ask`. -/
def askWith {reading : LanguageReading} (decider : Decider relEnv language reading) (hint : Option CertificateCandidate)
    (rounds : ℕ)
    (forms : Option (CanonicalForms relEnv language fuel) := none) : Answer :=
  match decider.decide formula term with
  | some true => .proved .decided
  | some false => .refuted .decided
  | none => ask relEnv signature language fuel formula term hint rounds forms

/-- **A proved answer holds**, with a certified decider, in its reading when the canonical forms are for it too. -/
theorem askWith_proved {reading : LanguageReading} {decider : Decider relEnv language reading}
    {hint : Option CertificateCandidate} {rounds : ℕ} {forms : Option (CanonicalForms relEnv language fuel)}
    (compatible : FormsFor forms reading) {evidence : Evidence}
    (answered : askWith relEnv signature language fuel formula term decider hint rounds forms = .proved evidence) :
    (referenceStructure relEnv language reading).sat Env.closed formula term := by
  unfold askWith at answered
  split at answered
  · rename_i decided
    exact (decider.exact decided).mpr rfl
  · cases answered
  · exact ask_proved_in compatible answered

/-- **A refuted answer fails**, with a certified decider, in its reading when the canonical forms are for it too. -/
theorem askWith_refuted {reading : LanguageReading} {decider : Decider relEnv language reading}
    {hint : Option CertificateCandidate} {rounds : ℕ} {forms : Option (CanonicalForms relEnv language fuel)}
    (compatible : FormsFor forms reading) {evidence : Evidence}
    (answered : askWith relEnv signature language fuel formula term decider hint rounds forms = .refuted evidence) :
    ¬ (referenceStructure relEnv language reading).sat Env.closed formula term := by
  unfold askWith at answered
  split at answered
  · cases answered
  · rename_i decided
    exact fun holds => Bool.false_ne_true ((decider.exact decided).mp holds)
  · exact ask_refuted_in compatible answered

end Mettapedia.OSLF.NativeTypes.GeneratedLogic
