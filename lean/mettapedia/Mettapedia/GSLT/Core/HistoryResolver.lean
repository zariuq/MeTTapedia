module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Set.Basic

/-!
# Resolving occurrences over typed execution histories

A graph specifies possible occurrences. A resolver reads an execution prefix,
permits individual next occurrences and may publish a typed result at that
prefix. Permission and publication are independent. The finite prefix
representation follows Bourdier, Cirstea, Dougherty and Kirchner,
*Extensional and Intensional Strategies* (2010).

For published finite runs, prefixing by viable continuations gives a canonical
realization of every specified trace/output language. The construction is
semantic. A decidable or computably enumerable implementation needs evidence
appropriate to the observation. Residual languages describe exactly the
distinctions a deterministic control memory must retain.
-/

@[expose] public section

namespace Mettapedia.GSLT.HistoryResolver

open Quiver
universe u v w

variable {V : Type u} [Quiver.{v} V] {start : V} {O : Type w}

structure Policy (start : V) (O : Type w) where
  permit : ∀ {s t : V}, Path start s → (s ⟶ t) → Prop
  publish : ∀ {s : V}, Path start s → O → Prop

namespace Policy

variable (p : Policy start O)

def Live (p : Policy start O) : {s : V} → Path start s → Prop
  | _, .nil => True
  | _, .cons h e => p.Live h ∧ p.permit h e

def Reports {s : V} (h : Path start s) (o : O) := p.Live h ∧ p.publish h o

theorem live_prefix {s t : V} (h : Path start s) (k : Path s t) :
    p.Live (h.comp k) → p.Live h := by
  induction k with
  | nil => exact id
  | cons _ _ ih => exact fun valid => ih valid.1

/-- A policy for taking the first report along the selected history.
The underlying policy still orders or permits competing occurrences. -/
def stopAtReport : Policy start O where
  permit h e := p.permit h e ∧ ¬ ∃ o, p.publish h o
  publish h := p.publish h

def noEarlierReport (p : Policy start O) : {s : V} → Path start s → Prop
  | _, .nil => True
  | _, .cons h _ => p.noEarlierReport h ∧ ¬ ∃ o, p.publish h o

theorem live_stopAtReport {s : V} (h : Path start s) :
    p.stopAtReport.Live h ↔ p.Live h ∧ p.noEarlierReport h := by
  induction h with
  | nil => simp [Live, noEarlierReport]
  | cons h e ih =>
    change (p.stopAtReport.Live h ∧ p.permit h e ∧ ¬ ∃ o, p.publish h o) ↔
      (p.Live h ∧ p.permit h e) ∧ p.noEarlierReport h ∧ ¬ ∃ o, p.publish h o
    rw [ih]
    exact ⟨fun ⟨⟨live, quiet⟩, permit, silent⟩ => ⟨⟨live, permit⟩, quiet, silent⟩,
      fun ⟨⟨live, permit⟩, quiet, silent⟩ => ⟨⟨live, quiet⟩, permit, silent⟩⟩

/-- A report from this policy is a report of the underlying policy with
no report at a proper prefix of its history. -/
theorem reports_stopAtReport {s : V} (h : Path start s) (o : O) :
    p.stopAtReport.Reports h o ↔ p.Reports h o ∧ p.noEarlierReport h := by
  change (p.stopAtReport.Live h ∧ p.publish h o) ↔ (p.Live h ∧ p.publish h o) ∧ p.noEarlierReport h
  rw [live_stopAtReport]
  exact ⟨fun ⟨⟨live, quiet⟩, report⟩ => ⟨⟨live, report⟩, quiet⟩,
    fun ⟨⟨live, report⟩, quiet⟩ => ⟨⟨live, quiet⟩, report⟩⟩

theorem stopAtReport_blocks {s t : V} {h : Path start s} {o : O}
    (reported : p.Reports h o) (following : s ⟶ t) : ¬ p.stopAtReport.Live (h.cons following) := by
  intro advanced
  exact advanced.2.2 ⟨o, reported.2⟩

/-- Pull a policy back along any typed occurrence map. -/
def pull {W : Type*} [Quiver W] (F : V ⥤q W) (q : Policy (F.obj start) O) :
    Policy start O where
  permit h e := q.permit (F.mapPath h) (F.map e)
  publish h := q.publish (F.mapPath h)

theorem live_pull {W : Type*} [Quiver W] (F : V ⥤q W) (q : Policy (F.obj start) O)
    {s : V} (h : Path start s) : (pull F q).Live h ↔ q.Live (F.mapPath h) := by
  induction h with
  | nil => rfl
  | cons h e ih => exact and_congr ih Iff.rfl

theorem reports_pull {W : Type*} [Quiver W] (F : V ⥤q W) (q : Policy (F.obj start) O)
    {s : V} (h : Path start s) (o : O) : (pull F q).Reports h o ↔ q.Reports (F.mapPath h) o :=
  and_congr (live_pull F q h) Iff.rfl

theorem pull_id : pull (𝟭q V) p = p := by
  cases p
  simp only [pull, Prefunctor.mapPath_id]
  rfl

theorem pull_comp {W U : Type*} [Quiver W] [Quiver U] (F : V ⥤q W) (G : W ⥤q U)
    (q : Policy (G.obj (F.obj start)) O) :
    pull (F ⋙q G) q = pull F (pull G q) := by
  simp only [pull, Prefunctor.mapPath_comp_apply]
  rfl

end Policy

abbrev PrefixProperty (start : V) := ∀ {s : V}, Path start s → Prop
abbrev Language (start : V) (O : Type w) := ∀ {s : V}, Path start s → O → Prop

/-- All and only the rooted prefix-closed finite histories are live under
some history-dependent resolver. -/
theorem live_representation (L : PrefixProperty start) :
    (∃ p : Policy start Unit, ∀ {s} (h : Path start s), p.Live h ↔ L h) ↔
      L (.nil : Path start start) ∧
        ∀ {s t} (h : Path start s) (e : s ⟶ t), L (h.cons e) → L h := by
  constructor
  · rintro ⟨p, same⟩
    exact ⟨(same .nil).mp trivial, fun h e he => (same h).mp ((same (h.cons e)).mpr he).1⟩
  · rintro ⟨empty, closed⟩
    let p : Policy start Unit := ⟨fun h e => L (h.cons e), fun h _ => L h⟩
    refine ⟨p, fun {s} h => ?_⟩
    induction h with
    | nil => exact iff_of_true trivial empty
    | cons h e ih =>
        exact ⟨And.right, fun allowed => ⟨ih.mpr (closed h e allowed), allowed⟩⟩

/-- All possible continuations at this endpoint, retaining publication. -/
def residual (L : Language start O) {s : V} (h : Path start s) : Language s O :=
  fun k o => L (h.comp k) o

def viable (L : Language start O) {s : V} (h : Path start s) : Prop :=
  ∃ (t : V) (k : Path s t) (o : O), residual L h k o

def realizing (L : Language start O) : Policy start O where
  permit h e := viable L (h.cons e)
  publish h := L h

theorem viable_prefix (L : Language start O) {s t : V} (h : Path start s) (e : s ⟶ t) :
    viable L (h.cons e) → viable L h := by
  rintro ⟨last, k, o, accepted⟩
  exact ⟨last, e.toPath.comp k, o, by simpa [residual, ← Path.comp_assoc] using accepted⟩

theorem live_of_viable (L : Language start O) {s : V} (h : Path start s) :
    viable L h → (realizing L).Live h := by
  induction h with
  | nil => exact fun _ => trivial
  | cons h e ih => exact fun v => ⟨ih (viable_prefix L h e v), v⟩

theorem reports_realizing (L : Language start O) {s : V} (h : Path start s) (o : O) :
    (realizing L).Reports h o ↔ L h o :=
  ⟨And.right, fun accepted => ⟨live_of_viable L h ⟨s, .nil, o, accepted⟩, accepted⟩⟩

/-- Deterministic memory updates follow the actual occurrence, even when
two occurrences have the same endpoints. -/
def foldMemory {M : V → Type*} (update : ∀ {s t : V}, M s → (s ⟶ t) → M t)
    {s : V} (initial : M s) : ∀ {t}, Path s t → M t
  | _, .nil => initial
  | _, .cons h e => update (foldMemory update initial h) e

theorem foldMemory_comp {M : V → Type*} (update : ∀ {s t : V}, M s → (s ⟶ t) → M t)
    (initial : M start) {s t : V} (h : Path start s) (k : Path s t) :
    foldMemory update initial (h.comp k) = foldMemory update (foldMemory update initial h) k := by
  induction k with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun m => update m _) ih

/-- A deterministic implementation that merges two histories must give
the same answers on every continuation, including an immediate publication. -/
theorem merged_memories_agree {M : V → Type*} (L : Language start O)
    (update : ∀ {s t : V}, M s → (s ⟶ t) → M t) (initial : M start)
    (output : ∀ {s}, M s → O → Prop)
    (correct : ∀ {s} (h : Path start s) o, output (foldMemory update initial h) o ↔ L h o)
    {s : V} {h h' : Path start s}
    (merge : foldMemory update initial h = foldMemory update initial h') :
    @residual _ _ _ _ L _ h = @residual _ _ _ _ L _ h' := by
  funext t k o
  apply propext
  simp only [residual, ← correct, foldMemory_comp, merge]

def advance {s t : V} (m : Language s O) (e : s ⟶ t) : Language t O :=
  residual (@m) e.toPath

/-- Residuals attain the memory bound: the updated memory is precisely the
behavior on all remaining continuations. -/
theorem residual_machine (L : Language start O) {s : V} (h : Path start s)
    {t : V} (k : Path s t) (o : O) :
    (foldMemory (M := fun a => Language a O) (fun m e => @advance _ _ _ _ _ (@m) e) (@L) h) k o ↔
      L (h.comp k) o := by
  induction h with
  | nil => simp [foldMemory]
  | cons h e ih =>
      exact (ih (e.toPath.comp k)).trans (by rw [← Path.comp_assoc]; rfl)

end Mettapedia.GSLT.HistoryResolver
