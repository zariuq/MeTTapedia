module

public import Mettapedia.GSLT.Compilation.BottomUp.Transport
public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedModules

/-!
# Admitting a slice of a joined language

A dispatcher sees a full question, including its inputs and hypotheses.
The key used for its coarse index can be smaller, for example the
judgment, mode and outer constructor. A lexical variable has no key
and remains a candidate for *every* dispatch. Finer pattern tests
still belong to the row. Declaration order and duplicate occurrences
survive extraction. The source reads every row independently of its
advertised head. A separate local theorem checks the index against
that source.

A conversion is any path of local laws on questions. The edge relation
must already include contextual uses, including below a binder. Checking
only the outer symbol would be insufficient. Isolation at a question
makes every such path inert there, regardless of the path chosen by the
normalizer. This is a sufficient criterion. A separately proved semantic
law can justify more replacements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Dispatch

open AnswerSearch AnswerSearch.PortUse AnswerSearch.Stratified

universe u

variable {Q R V W H K : Type u}

/-- Every single step out of or into this question has the same endpoint. -/
def Isolated (step : Q → Q → Prop) (q : Q) :=
  ∀ j, step q j ∨ step j q → j = q

theorem Isolated.fixed {step : Q → Q → Prop} {q : Q} (h : Isolated step q)
    {r : Q} (walk : Relation.EqvGen step q r) : r = q := by
  suffices same : ∀ a b, Relation.EqvGen step a b → (a = q ↔ b = q) from
    (same q r walk).mp rfl
  intro a b w
  induction w with
  | rel x y e =>
    constructor
    · rintro rfl; exact h y (.inl e)
    · rintro rfl; exact h x (.inr e)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

/-- A head index is only an overapproximation. One input can have
several proof occurrences in a module, even with identical bodies. -/
structure Row (H Q V : Type u) where
  head : Option H
  enter : Q → List (Clause Q V)

namespace Row

variable [DecidableEq H]

def applies (k : H) (r : Row H Q V) : Bool :=
  match r.head with
  | none => true
  | some h => decide (h = k)

def raw (rs : List (Row H Q V)) : Block Q V :=
  ⟨fun q => rs.flatMap fun r => r.enter q⟩

def candidates (key : Q → H) (rs : List (Row H Q V)) : Block Q V :=
  ⟨fun q => (rs.filter (applies (key q))).flatMap fun r => r.enter q⟩

/-- No key mismatch may hide an applicable clause. This premise
can be checked just at the questions of the selected component. -/
def Covers (key : Q → H) (rs : List (Row H Q V)) (q : Q) :=
  ∀ r ∈ rs, r.applies (key q) = false → r.enter q = []

private theorem count_check (key : Q → H) (rs : List (Row H Q V)) (q : Q) :
    ((candidates key rs).rows q).length ≤ ((raw rs).rows q).length ∧
    (((candidates key rs).rows q).length = ((raw rs).rows q).length ↔ Covers key rs q) := by
  induction rs with
  | nil => simp [raw,candidates,Covers]
  | cons r rs ih =>
    have step : Covers key (r::rs) q ↔
        (r.applies (key q) = false → r.enter q = []) ∧ Covers key rs q := by
      simp only [Covers,List.forall_mem_cons]
    rw [step]
    obtain ⟨bound,same⟩ := ih
    rw [← same]
    cases e : r.applies (key q) <;>
      simp only [candidates,raw,List.filter_cons,e,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
        List.flatMap_cons,List.length_append,true_implies,false_implies,
        true_and,← List.length_eq_zero_iff] at * <;> omega

/-- Deletion cannot be offset by adding another equal row elsewhere
in the scan. Count each proof opportunity before any evaluator runs. -/
theorem exact_iff (key : Q → H) (rs : List (Row H Q V)) (q : Q) :
    (candidates key rs).rows q = (raw rs).rows q ↔ Covers key rs q := by
  constructor
  · intro same
    exact (count_check key rs q).2.mp (congrArg List.length same)
  · intro enough
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have tail := ih (fun row mem => enough row (List.mem_cons_of_mem _ mem))
      cases e : r.applies (key q) with
      | true =>
        simp only [candidates,raw,List.filter_cons,e,↓reduceIte,List.flatMap_cons] at tail ⊢
        rw [tail]
      | false =>
        have empty := enough r List.mem_cons_self e
        simpa only [candidates,raw,List.filter_cons,e,Bool.false_eq_true,↓reduceIte,
          List.flatMap_cons,empty,List.nil_append] using tail

/-- Use a conservative uniform test for all extensions. In particular
a repeated head is retained until its deeper tests are justified. -/
def Clear (key : Q → H) (rs : List (Row H Q V)) (q : Q) :=
  ∀ r ∈ rs, r.applies (key q) = false

theorem empty_of_clear {key : Q → H} {rs : List (Row H Q V)} {q : Q}
    (clear : Clear key rs q) : (candidates key rs).rows q = [] := by
  have none : rs.filter (applies (key q)) = [] := by
    exact List.filter_eq_nil_iff.mpr fun r hr hit => by rw [clear r hr] at hit; cases hit
  simp [candidates,none]

theorem wildcard {key : Q → H} {rs : List (Row H Q V)} {q : Q}
    {r : Row H Q V} (hr : r ∈ rs) (openHead : r.head = none) : ¬ Clear key rs q := by
  intro clear
  simpa [applies,openHead] using clear r hr

end Row

/-- The basis is a list of applicable source clauses. Local imports
can precede and follow it. Their code is free to call back into it. -/
structure Table (H Q V : Type u) where
  key : Q → H
  core : Block Q V
  earlier : List (Row H Q V)
  later : List (Row H Q V)
  law : Q → Q → Prop
  normal : Q → Q
  path : ∀ i, Relation.EqvGen law i (normal i)

namespace Table

variable (t : Table H Q V)

/-- The authored meaning. Even an incorrectly indexed row is used. -/
def language : Definition Q V :=
  let all := ((Row.raw t.earlier).join t.core).join (Row.raw t.later)
  fun q => all.definition (t.normal q)

variable [DecidableEq H]

def indexed : Definition Q V :=
  let all := ((Row.candidates t.key t.earlier).join t.core).join (Row.candidates t.key t.later)
  fun q => all.definition (t.normal q)

def Covered (q : Q) :=
  Row.Covers t.key t.earlier q ∧ Row.Covers t.key t.later q

theorem index_correct {q : Q} (covered : t.Covered (t.normal q)) :
    t.indexed q = t.language q := by
  simp only [indexed,language,Block.definition,Block.join,
    (Row.exact_iff ..).mpr covered.1,(Row.exact_iff ..).mpr covered.2]

def Clean (q : Q) :=
  Isolated t.law q ∧ t.Covered q ∧ Row.Clear t.key t.earlier q ∧ Row.Clear t.key t.later q

theorem extract_index {q : Q} (clean : t.Clean q) : t.indexed q = t.core.definition q := by
  obtain ⟨iso,_,l,r⟩ := clean
  simp only [indexed,iso.fixed (t.path q),Block.definition,Block.join,Row.empty_of_clear l,
    Row.empty_of_clear r,List.nil_append,List.append_nil]

theorem extract {q : Q} (clean : t.Clean q) : t.language q = t.core.definition q := by
  have access : t.Covered (t.normal q) := by rw [clean.1.fixed (t.path q)]; exact clean.2.1
  rw [← t.index_correct access,t.extract_index clean]

end Table

/-- Check each clause in order. A checked body can still exchange two
subtrees underneath a bag collector or eliminate a return binder. -/
theorem match_rows {edges : Q → R → Need → Prop} {n : Need}
    {xs : List (Clause Q V)} {ys : List (Clause R W)} {e : V ≃ W}
    (check : List.Forall₂
      (fun x y => Matches edges n (Transport.recode e (translate x)) (translate y)) xs ys) :
    Matches edges n (Transport.recode e (translate (xs.foldr .alt .fail)))
      (translate (ys.foldr .alt .fail)) := by
  induction check with
  | nil => exact .empty
  | cons h _ ih => exact .alternatives h ih

variable [DecidableEq H] [DecidableEq K]

/-- Obligations are local to the footprint. A name map is merely one
way to choose the edges. Noninjective internal maps can also be safe
when the shared body passes every demand separately. -/
structure Selection (s : Table H Q V) (t : Table K R W) (e : V ≃ W) where
  ports : Q → R → Need → Prop
  noLawOrOverlap : ∀ i j n, ports i j n → s.Clean i ∧ t.Clean j
  rows : ∀ i j n, ports i j n → List.Forall₂
    (fun x y => Matches ports n (Transport.recode e (translate x)) (translate y))
    (s.core.rows i) (t.core.rows j)

namespace Selection
variable {s : Table H Q V} {t : Table K R W} {e : V ≃ W}

def certificate (ok : Selection s t e) :
    Slice (Transport.recode e ∘ compile s.language) (compile t.language) where
  ports := ok.ports
  close i j n port := by
    obtain ⟨l,r⟩ := ok.noLawOrOverlap i j n port
    simp only [compile,Function.comp_apply,s.extract l,t.extract r]
    exact match_rows (e := e) (ok.rows i j n port)

def indexedCertificate (ok : Selection s t e) :
    Slice (Transport.recode e ∘ compile s.language) (compile t.indexed) where
  ports := ok.ports
  close i j n port := by
    obtain ⟨l,r⟩ := ok.noLawOrOverlap i j n port
    simp only [compile,Function.comp_apply,s.extract l,t.extract_index r]
    exact match_rows (e := e) (ok.rows i j n port)

theorem indexed_iff (ok : Selection s t e) {i : Q} {j : R}
    (root : ok.ports i j .bag) (o : Order) (b : Multiset V) :
    t.indexed.Ends o j (b.map e) ↔ s.language.Ends o i b := by
  rw [← compile_iff]
  exact Transport.selected e ok.indexedCertificate root o b

theorem iff_ends (ok : Selection s t e) {i : Q} {j : R}
    (root : ok.ports i j .bag) (o : Order) (b : Multiset V) :
    t.language.Ends o j (b.map e) ↔ s.language.Ends o i b := by
  rw [← compile_iff]
  exact Transport.selected e ok.certificate root o b

end Selection

end Mettapedia.GSLT.Compilation.BottomUp.Dispatch
