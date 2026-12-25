module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementReading
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCarriers
public import Mettapedia.GSLT.LanguageDef.ModuleSource.PriorityLines
public import Mettapedia.Data.Except.BindOk

/-!
# Constructor keys throughout source assembly

The elaborator constructs the key of a term declaration from its label.
A join checks that equal keys or equal origins have the same declaration.
Both properties survive a change of vocabulary and every prefix of a block.
In particular they hold immediately before a replacement, independently
of whether that replacement is accepted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport
  (TermLabelsCoherent checkTermLabelsCoherent checkTermLabelsCoherent_iff)
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule)
open Mettapedia.OSLF.Binding (Term)
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open SignatureInterpretation (SourceInterpretation ValueSort buildReplacementPlan)
open ReplacementInterpretations (Image)

abbrev Edit := LanguageDef.ModuleSource.Replacement

/-! Preservation for partial computations, used for both evaluators. -/

section

variable {α β ε : Type} {P : α → Prop} {Q : β → Prop}

def Returns (m : Except ε α) (P : α → Prop) := ∀ y, m = .ok y → P y

theorem done {x : α} (h : P x) : Returns (ε := ε) (pure x) P :=
  fun _ eq => Except.ok.inj eq ▸ h

theorem error (e : ε) : Returns (.error e) P := fun _ h => nomatch h

theorem next {m : Except ε α} {k : α → Except ε β} (hm : Returns m P)
    (hk : ∀ x, P x → Returns (k x) Q) : Returns (m >>= k) Q := by
  intro y h
  obtain ⟨x,first,last⟩ := Except.bind_eq_ok (step := m) (next := k) h
  exact hk x (hm x first) y last

theorem after {m : Except ε α} {k : α → Except ε β}
    (hk : ∀ x, Returns (k x) Q) : Returns (m >>= k) Q := by
  cases m with
  | error e => exact error e
  | ok x => exact hk x

theorem fold {step : α → β → Except ε α} {x : α} (start : P x)
    (pres : ∀ v, P v → ∀ b, Returns (step v b) P) (xs : List β) :
    Returns (xs.foldlM step x) P := by
  induction xs generalizing x with
  | nil => exact done start
  | cons a xs ih => exact next (pres x start a) fun _ h => ih h

theorem loop {step : β → α → Except ε (ForInStep α)} {x : α} (start : P x)
    (xs : List β) (pres : ∀ b v, P v → Returns (step b v) (fun u => P u.value)) :
    Returns (forIn xs x step) P := by
  induction xs generalizing x with
  | nil => exact done start
  | cons b xs ih =>
    rw [List.forIn_cons]
    refine next (pres b x start) ?_
    intro y h
    cases y with
    | done => exact done h
    | yield => exact ih h

abbrev Run (ε α : Type) := StateT Nat (Except ε) α

def Produces (c : Run ε α) (P : α → Prop) := ∀ n, Returns (c n) (fun x => P x.1)

theorem pureRun {x : α} (h : P x) : Produces (ε := ε) (pure x) P := fun _ => done h

theorem lift {m : Except ε α} (h : Returns m P) : Produces (StateT.lift m) P :=
  fun _ => next h fun _ ok => done ok

theorem thenRun {c : Run ε α} {k : α → Run ε β}
    (h : Produces c P) (cont : ∀ x, P x → Produces (k x) Q) :
    Produces (c >>= k) Q := fun n => next (h n) fun (x,i) ok => cont x ok i

theorem afterRun {c : Run ε α} {k : α → Run ε β}
    (cont : ∀ x, Produces (k x) Q) : Produces (c >>= k) Q :=
  fun _ => after fun (x,i) => cont x i

theorem result {c : Run ε α} (h : Produces c P) (n : Nat) :
    Returns (c.run' n) P := by
  intro x seen
  cases step : c n with
  | error err => simp [StateT.run', step, Functor.map, Except.map] at seen
  | ok y =>
    have eq : y.1 = x := Except.ok.inj (by
      simpa only [StateT.run', step, Functor.map, Except.map] using seen)
    exact eq ▸ h n y step

end

def Keyed (entries : List Item) :=
  ∀ item ∈ entries, ∀ rule, item.body = .term rule → item.label = (.term,rule.label)

structure Admitted (v : Value) : Prop where
  labels : TermLabelsCoherent v
  valid : LanguageDef.ModuleAlgebra.Valid v.entries.toFinset

theorem Admitted.keys {v : Value} (h : Admitted v) : checkTermLabelsCoherent v :=
  (checkTermLabelsCoherent_iff v).mpr h.labels

theorem empty : Admitted {entries := []} := by
  constructor
  · intro _ h
    cases h
  · intro _ h
    simp at h

private theorem admitted {xs ys : List Item} (keys : Keyed xs)
    (check : LanguageDef.ModuleAlgebra.orderedCheck? xs = some ys)
    {v : Value} (same : v.entries = ys) : Admitted v := by
  have valid := (LanguageDef.ModuleAlgebra.orderedCheck_isSome_iff xs).mp
    (Option.isSome_iff_exists.mpr ⟨_,check⟩)
  have eq : v.entries.toFinset = xs.toFinset := by
    rw [same,LanguageDef.ModuleAlgebra.orderedCheck_toFinset _ _ check]
  refine ⟨fun i mem => keys i ?_, by rw [eq]; exact valid⟩
  exact List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr mem)

theorem joined {x y : Value} (a : Admitted x) (b : Admitted y) : Returns (joinValues x y) Admitted := by
  unfold joinValues joinEntries
  split
  · rename_i items check
    refine next (P := (· = items)) (done rfl) fun _ same => after fun _ => done ?_
    subst same
    refine admitted (xs := x.entries ++ y.entries) ?_ check rfl
    intro i hi
    exact (List.mem_append.mp hi).elim (a.labels i) (b.labels i)
  · exact error _

private theorem add {v : Value} (a : Admitted v) (xs : List Item) (keys : Keyed xs) :
    Returns (applyBlock.add v xs) Admitted := by
  unfold applyBlock.add joinEntries
  split
  · rename_i ys check
    apply done
    refine admitted (xs := v.entries ++ xs) ?_ check rfl
    intro i hi
    exact (List.mem_append.mp hi).elim (a.labels i) (keys i)
  · exact error _

private theorem declare {v : Value} (a : Admitted v) (xs : List Item) (keys : Keyed xs) :
    Returns (applyBlock.declare v xs) Admitted :=
  add (v := {v with literalScopes := Lexical.Collections.scopes v xs}) ⟨a.labels,a.valid⟩ xs keys

private theorem renamed {src tgt : List GrammarRule} {a b : List (String × Nat)}
    (I : SourceInterpretation src tgt a b) (old fresh : String) (xs : List Item) (keys : Keyed xs) :
    Returns (xs.mapM (applyRenameItem I old fresh)) Keyed := by
  induction xs with
  | nil => exact done (fun _ mem => nomatch mem)
  | cons item rest ih =>
    rw [List.mapM_cons]
    refine next (P := fun y => Keyed [y]) ?_ fun y hy =>
      next (ih fun i hi => keys i (List.mem_cons_of_mem _ hi)) fun ys hys => done ?_
    · intro y run i mem
      obtain rfl := List.mem_singleton.mp mem
      intro rule body
      unfold applyRenameItem at run
      cases oldBody : item.body with
      | term g =>
        have key := keys item List.mem_cons_self g oldBody
        simp only [oldBody, key, pure, Except.pure, Except.ok.injEq] at run
        subst i
        cases body
        rfl
      | sort =>
        simp only [oldBody] at run
        cases run
        cases body
      | equation | rewrite =>
        simp only [oldBody] at run
        split at run <;> cases run
        cases body
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact hy _ List.mem_cons_self
      · exact hys i later

theorem exportRow (inst : Nat) {v : Value} (a : Admitted v) (row : Export) :
    Returns (elaborateExport inst v row) Admitted := by
  unfold elaborateExport
  split
  · split
    · exact done ⟨a.labels,a.valid⟩
    · unfold joinEntries
      split
      · rename_i ys check
        apply done
        refine admitted (xs := v.entries ++ [_]) ?_ check rfl
        intro i mem
        rcases List.mem_append.mp mem with left | right
        · exact a.labels i left
        · obtain rfl := List.mem_singleton.mp right
          intro _ h
          cases h
      · exact error _
  · dsimp only
    split
    · refine next (renamed _ _ _ _ a.labels) fun ys h => ?_
      unfold recheck
      split
      · rename_i _ check
        exact done (admitted h check rfl)
      · exact error _
    · exact error _

theorem edit {v : Value} (a : Admitted v) (row : Edit) :
    Returns (elaborateReplacement v row) Admitted := by
  intro y ok
  obtain ⟨_,image,_,_,checked,_⟩ :=
    ReplacementInterpretations.replacement ok a.labels a.valid "" ""
  obtain ⟨labels,valid⟩ := image.accepted_value (result := y) a.labels checked
  exact ⟨labels,valid⟩

theorem block (inst : Nat) {v : Value} (a : Admitted v) (b : Block) :
    Returns (applyBlock inst v b) Admitted := by
  cases b with
  | types | equations | rewrites =>
    first | apply add a | apply declare a
    intro item mem rule body
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    cases body
  | terms | presentation =>
    refine next (add a _ ?_) fun _ h _ ordered => ?_
    · intro item mem rule body
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      cases body
      rfl
    · obtain ⟨_,rfl⟩ := order_ok ordered
      exact ⟨h.labels,h.valid⟩
  | operations => exact done ⟨a.labels,a.valid⟩
  | inductives => exact error _
  | exports xs => exact fold a (fun _ h => exportRow inst h) xs
  | replacements xs => exact fold a (fun _ h => edit h) xs

theorem blocks (inst : Nat) {v : Value} (a : Admitted v) (bs : List Block) :
    Returns (bs.foldlM (applyBlock inst) v) Admitted :=
  fold a (fun _ h => block inst h) bs

theorem rows {v : Value} (a : Admitted v) (rs : List Edit) :
    Returns (rs.foldlM elaborateReplacement v) Admitted :=
  fold a (fun _ h => edit h) rs

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource
