module

public import Mettapedia.Languages.MeTTa.Relay.EquationTemplate

/-!
# Constructor firings at a local induction operation

The source looks up a method and walks a dependent telescope. The
target opens the two sides of a single paired template against the
arguments it found in an application and its final subject. Even
though the operand walk can stop early, an accepted match determines
the whole call, including the selected constructor occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorFiring

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid Entry arity)
open InductionClient (Request)
open InductionEquations (Equation law)
open ConstructorLayer (children at_constructor more)
open EquationTemplate

variable {n w : Nat} {q : Request} {J : Term n → Term n → Prop}
    {i : Fin q.family.constructors.length} {t u : Term n}

/-- Constructor and operation keys are rigid local names. The relation
on varying coordinates can refer to the ambient context. -/
def Layer (J : Term n → Term n → Prop) (q : Request)
    (i : Fin q.family.constructors.length) (t u : Term n) : Prop :=
  let d := q.family
  let row := d.constructors[i]
  ∃ header fields tail arm indices supplied jobs,
    header.length = headerSize q ∧ fields.length = row.printed.length ∧
    InductionPrinciple.specialize (liftClosed row.body) (header.take d.params) = some tail ∧
    header[d.params+1+i.val]? = some arm ∧
    children d (applyArgs (.const q.key) header) row.printed tail fields = some (indices, jobs) ∧
    List.Forall₂ J supplied indices ∧
    t = .app (applyArgs (applyArgs (.const q.key) header) supplied)
       (applyArgs (.const row.label) (header.take d.params ++ fields)) ∧
    u = applyArgs arm (fields ++ jobs)

/-- Reading operands can stop at any head, not only a known constructor.
The final equation check is therefore essential. -/
inductive Operands : Term n → List (Term n) → List (Term n) → Prop where
  | stop (v xs) : Operands v xs xs
  | more {g v xs ys} : Operands g (v :: xs) ys → Operands (.app g v) xs ys

theorem operands (name : DeclName) (xs acc : List (Term n)) :
    Operands (applyArgs (.const name) xs) acc (xs ++ acc) := by
  induction xs using List.reverseRecOn generalizing acc with
  | nil => exact .stop ..
  | append_singleton ys y ih =>
    rw [more, applyArgs_cons, applyArgs_nil, List.append_assoc]
    exact .more (ih (y :: acc))

/-- Relational reading of the local iota rule. At the resolved operation
the self slot has already been filled with the same rigid name as in
the checked law. The two feeding steps are separate premises. -/
def Reads (read : Term n → List (Term n) → Prop) (J : Term n → Term n → Prop) (q : Request)
    (i : Fin q.family.constructors.length) (t u : Term n) : Prop :=
  ∃ w eq template f v xs ys intermediate g,
    arity q.family.kind = some w ∧ law q i.val = some eq ∧
    pack w q.family.constructors[i].printed.length (headerSize q) eq = some template ∧
    t = .app f v ∧ spine q.key f [] = some xs ∧ read v ys ∧
    feed (subst Fin.elim0 template) xs = some intermediate ∧
    feed intermediate ys = some (.pair (.app g v) u) ∧
    Same J (w - q.family.params) f g

def Fires (J : Term n → Term n → Prop) (q : Request)
    (i : Fin q.family.constructors.length) (t u : Term n) :=
  Reads (fun x args => Operands x [] args) J q i t u

theorem realizes_with {read : Term n → List (Term n) → Prop}
    (complete : ∀ args, read (applyArgs (.const q.family.constructors[i].label) args) args)
    (ok : Valid q.family) (src : Layer J q i t u) : Reads read J q i t u := by
  obtain ⟨header, fields, tail, arm, indices, supplied, jobs, len, count, opened, selected,
    used, joins, rfl, rfl⟩ := src
  have ⟨w, width, le, _⟩ := ok
  have axes := declared_count ok width (List.getElem_mem i.isLt) len opened used
  obtain ⟨eq, _, _, _, _, _, built, read, _, picked, recursed, applied⟩ :=
    at_constructor ok i header fields len count
  cases Option.some.inj (read.symm.trans opened)
  cases Option.some.inj (picked.symm.trans selected)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (recursed.symm.trans used))
  obtain ⟨template, made, _⟩ := pack_for (law_binds i built) w
  let ps := header.take q.family.params
  have padded : (supplied ++ ps).length = w := by
    have := joins.length_eq
    unfold headerSize at len
    simp only [ps, List.length_append, List.length_take]
    omega
  have data := pack_reads (e := eq) (t := template) (Fin.elim0 : Sub Nat 0 n) header (supplied ++ ps) fields
    (by rw [padded, count, len]; exact made)
  rw [applied, Option.map_some, List.append_assoc, List.append_assoc, ← List.append_assoc header,
    feed_append] at data
  obtain ⟨middle, h, done⟩ := Option.bind_eq_some_iff.mp data
  refine ⟨w, eq, template, _, _, _, _, middle, _, width, built, made, rfl, ?_, ?_, h, done, ?_⟩
  · simp [spine_apply, spine]
  · exact complete _
  · rw [← axes]
    exact Same.apply joins _

theorem realizes (ok : Valid q.family) (src : Layer J q i t u) : Fires J q i t u :=
  realizes_with (read := fun x args => Operands x [] args)
    (fun args => by
      simpa only [List.append_nil] using operands q.family.constructors[i].label args []) ok src

private theorem splitArgs {α : Type} {h w k : Nat} {xs : List α}
    (size : xs.length = k+w+h) :
    ∃ header skip fields, header.length = h ∧ skip.length = w ∧ fields.length = k ∧
      xs = header ++ skip ++ fields := by
  refine ⟨xs.take h, (xs.drop h).take w, (xs.drop h).drop w, ?_, ?_, ?_, ?_⟩
  · rw [List.length_take]; omega
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.length_drop, List.length_drop]; omega
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Every successful match is an actual source layer. The law chosen
from the table, not a reconstruction from the normal answer, fixes the
number of arguments and the method that was selected. -/
theorem no_invention (ok : Valid q.family) (step : Fires J q i t u) : Layer J q i t u := by
  obtain ⟨w, eq, template, f, v, xs, ys, intermediate, g,
    width, built, made, rfl, _, _, first, second, coord⟩ := step
  have fed : feed (subst Fin.elim0 template) (xs ++ ys) = some (.pair (.app g v) u) := by
    rw [feed_append, first, Option.bind_some, second]
  obtain ⟨_, other, bounded⟩ := pack_for (law_binds i built) w
  cases Option.some.inj (other.symm.trans made)
  obtain ⟨header, skip, fields, len, skipped, count, split⟩ :=
    splitArgs ((bounded.change Fin.elim0).exactly fed)
  have read := pack_reads (e := eq) (t := template) (Fin.elim0 : Sub Nat 0 n) header skip fields
    (by rw [skipped, count, len]; exact made)
  obtain ⟨actual, tail, motive, arm, indices, jobs, selected, opened, _, picked,
    used, applied⟩ := at_constructor ok i header fields len count
  cases Option.some.inj (selected.symm.trans built)
  rw [split, read, applied, Option.map_some, outputs] at fed
  have axes := declared_count ok width (List.getElem_mem i.isLt) len opened used
  rw [← axes] at coord
  obtain ⟨lhs, rfl⟩ := Tm.pair.inj (Option.some.inj fed)
  obtain ⟨rfl, rfl⟩ := Tm.app.inj lhs
  obtain ⟨supplied, joins, rfl⟩ := coord.decompose
  exact ⟨header, fields, tail, arm, indices, supplied, jobs, len, count, opened, picked,
    used, joins, rfl, rfl⟩

theorem fires_iff (ok : Valid q.family) :
    Fires J q i t u ↔ Layer J q i t u := ⟨no_invention ok, realizes ok⟩

private theorem rigid {a b : DeclName} {xs ys : List (Term n)}
    (h : applyArgs (.const a) xs = applyArgs (.const b) ys) : a = b ∧ xs = ys := by
  have look := congrArg (fun t => spine a t []) h
  by_cases same : a = b
  · subst b
    simp [spine_apply, spine] at look
    exact ⟨rfl, look⟩
  simp [spine_apply, spine, same] at look

private theorem label_injective (ok : Valid q.family) {j : Fin q.family.constructors.length}
    (names : q.family.constructors[i].label = q.family.constructors[j].label) : i = j := by
  obtain ⟨_, _, _, _, unique, _⟩ := ok
  have labels := (List.nodup_cons.mp unique).2
  apply Fin.ext
  exact labels.getElem_inj_iff (i := i.val) (j := j.val)
    (hi := by simp) (hj := by simp) |>.mp (by simpa using names)

/-- Even different joining relations or multiple successful joining
derivations cannot change the row or residual of the same request. -/
theorem deterministic (ok : Valid q.family)
    {K : Term n → Term n → Prop} {j : Fin q.family.constructors.length} {v : Term n}
    (p : Fires J q i t u) (r : Fires K q j t v) : i = j ∧ u = v := by
  obtain ⟨hs, fs, tail, a, is, js, jobs, len, _, op, pick, children₁, _, rfl, rfl⟩ :=
    no_invention ok p
  obtain ⟨hs', fs', tail', b, is', js', jobs', len', _, op', pick', children₂, _, same, rfl⟩ :=
    no_invention ok r
  obtain ⟨heads, subjects⟩ := Tm.app.inj same
  rw [← more, ← more] at heads
  obtain ⟨rfl, _⟩ := List.append_inj (rigid heads).2 (len.trans len'.symm)
  obtain ⟨labels, args⟩ := rigid subjects
  obtain rfl := label_injective ok labels
  obtain ⟨_, rfl⟩ := List.append_inj args rfl
  cases Option.some.inj (op.symm.trans op')
  cases Option.some.inj (pick.symm.trans pick')
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (children₁.symm.trans children₂))
  exact ⟨rfl, rfl⟩

/-- The selected book keeps the original positions. Selection does
not change the method vector or the induction principle. -/
def Selected (J : Term n → Term n → Prop) (q : Request) (keep : DeclName → Prop)
    (t u : Term n) :=
  ∃ i : Fin q.family.constructors.length,
    keep q.family.constructors[i].label ∧ Fires J q i t u

/-- At each enabled call there is exactly one necessary name in the
book for this step, even for an observer forgetting the result. -/
theorem necessary_and_sufficient (ok : Valid q.family) (keep : DeclName → Prop)
    (src : Layer J q i t u) :
    (∃ v, Selected J q keep t v) ↔ keep q.family.constructors[i].label := by
  constructor
  · rintro ⟨_, j, kept, p⟩
    cases (deterministic ok (realizes ok src) p).1
    exact kept
  exact fun kept => ⟨u, i, kept, realizes ok src⟩

/-- Advertising a head in the support of a written term is a sufficient
overestimate for an immediate step. No claim about a new redex after
substitution or a different context is implied. -/
def Covers (keep : DeclName → Prop) (t : Term n) :=
  ∀ c, ¬ FreeOf c t → keep c

theorem selected_iff (ok : Valid q.family) {keep : DeclName → Prop}
    (covers : Covers keep t) :
    Selected J q keep t u ↔ ∃ i, Layer J q i t u := by
  constructor
  · rintro ⟨i, _, step⟩
    exact ⟨i, no_invention ok step⟩
  rintro ⟨i, src⟩
  refine ⟨i, covers _ ?_, realizes ok src⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := src
  intro absent
  cases absent with
  | app _ subject =>
    have impossible := FreeOf.function_of_applyArgs subject
    cases impossible
    contradiction


open SignatureFormation (Frame sortAt)
open TransparentComparison (Reading Agrees)
open ConstructorLayer (meaning supply_agrees at_reading reindex_call)
open ProductRecursion (send)
open InductionEquations (Arguments)
open TypedEquality TypedEquality.Normalization
open ConstantSubstitution

variable {m : Nat} {s : Frame} {r : Reading s} {θ : Sub Tower.Head r.size m}
    {ρ : Sub Tower.Head n m} {S : Setting Tower.Head Nat} {Γ : Ctx Tower.Head m}

private theorem read_spine (op : Term n) (xs : List (Term n)) :
    let read := send sortAt (meaning r θ) ρ
    read (applyArgs op xs) = applyArgs (read op) (xs.map read) := by
  intro read
  induction xs generalizing op with
  | nil => rfl
  | cons x xs ih =>
    rw [applyArgs_cons, List.map_cons, applyArgs_cons]
    exact ih (.app op x)

/-- A match is not itself a license for conversion. At a checked
reading only the equation of the selected constructor is needed.
The joins of the indices must denote equalities at their successive
domains, independently of whatever relation found them. -/
theorem at_checked_row (ok : Valid q.family) (matchStep : Fires J q i t u)
    (facts : FormFacts S.R S.roles) (wf : CtxFormed S.R Γ)
    (env : SubstMor S.R r.target Γ θ) (locals : Sub Tower.Head n m) :
    let read := send sortAt (meaning r θ) locals
    ∃ eq header fields indices supplied subject,
      law q i.val = some eq ∧
      List.Forall₂ J supplied indices ∧
      t = .app (applyArgs (applyArgs (.const q.key) header) supplied) subject ∧
      ∀ A D (B : Tm Tower.Head (m+1)),
        let args := (header ++ fields).map read
        Agrees S.R s r eq.compare →
        Typed S.R Γ (read (applyArgs (.const q.key) header)) A →
        Arguments S.R Γ A (indices.map read) (supplied.map read) (.pi D B) →
        Typed S.R Γ (read subject) D →
        Arguments S.R Γ (read (eq.change Fin.elim0).type) args args (inst0 (read subject) B) →
        Equal S.R Γ (read t) (read u) (inst0 (read subject) B) := by
  intro read
  obtain ⟨header, fields, tail, arm, indices, supplied, jobs, len, count, opened, chosen,
    used, joins, rfl, rfl⟩ := no_invention ok matchStep
  obtain ⟨eq, _, _, _, _, _, built, readAt, _, picked, recursed, applied⟩ :=
    at_constructor ok i header fields len count
  cases Option.some.inj (readAt.symm.trans opened)
  cases Option.some.inj (picked.symm.trans chosen)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (recursed.symm.trans used))
  refine ⟨eq, header, fields, _, supplied, _, built, joins, rfl, ?_⟩
  intro A D B args lawGood op changes major typed
  have original := at_reading (S := S) lawGood env locals
  obtain ⟨atType, step⟩ := supply_agrees facts wf original typed applied
  unfold ConstructorLayer.EquationAt at step
  rw [atType] at step
  have along (xs : List (Term n)) :
      read (applyArgs (applyArgs (.const q.key) header) xs) =
        applyArgs (read (applyArgs (.const q.key) header)) (xs.map read) :=
    read_spine (r := r) (θ := θ) (ρ := locals) _ _
  simp only [read, send, Tm.mapHead, interpret] at along step ⊢
  rw [along] at step ⊢
  exact reindex_call op changes major step

end Mettapedia.Languages.MeTTa.Relay.ConstructorFiring
