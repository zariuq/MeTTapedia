module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCheckedHealth
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache

/-! # Exact lexical requirements of shared HOL graph rows

A loose slot is witnessed by an actual path ending at a bound variable.
Crossing a lambda discharges slot zero. Two occurrences meeting at a shared
application must agree on every common slot in their enclosing scope.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeTermGraph.SummaryChecker
open HOLNativeCompleteness HOLNativeInference

/-- A typed demand follows a finite occurrence path through the original
graph. Each lambda crossed changes the de Bruijn address by one. -/
inductive Slot (g : Graph) : Id → Nat → Id → Prop where
  | bound : keyAt? g i = some (.bound k ty) → Slot g i k ty
  | left : keyAt? g i = some (.app f x) → Slot g f k ty → Slot g i k ty
  | right : keyAt? g i = some (.app f x) → Slot g x k ty → Slot g i k ty
  | outer : keyAt? g i = some (.lam d b) → Slot g b (k+1) ty → Slot g i k ty

theorem Slot.fits (path : Slot g i k ty) (loc : Located τ κ g ctx i t) : ctx[k]? = some ty := by
  induction path generalizing ctx t with
  | bound read => cases loc <;> simp_all
  | left read _ ih | right read _ ih =>
    cases loc <;> simp_all
    apply ih
    assumption
  | outer read _ ih =>
    cases loc <;> simp_all
    exact ih (by assumption)

theorem Slot.later (path : Slot g i k ty) (e : Extends g h) : Slot h i k ty := by
  induction path with
  | bound r => exact .bound (e.key r)
  | left r _ ih => exact .left (e.key r) ih
  | right r _ ih => exact .right (e.key r) ih
  | outer r _ ih => exact .outer (e.key r) ih

theorem mem_outer {ds : Demands} : (k,t) ∈ outerDemands ds ↔ (k+1,t) ∈ ds := by
  constructor
  · intro mem
    obtain ⟨⟨j,u⟩,ok,h⟩ := Finset.mem_image.mp mem
    obtain ⟨old,nz⟩ := Finset.mem_filter.mp ok
    have eq := Prod.mk.inj h
    change j-1 = k ∧ u = t at eq
    change j ≠ 0 at nz
    obtain ⟨e,rfl⟩ := eq
    have js : k+1 = j := by omega
    simpa [js] using old
  · intro mem
    exact Finset.mem_image.mpr ⟨(k+1,t),Finset.mem_filter.mpr ⟨mem,by simp⟩,by simp⟩

private abbrev Exact (g : Graph) (i : Id) (ds : Demands) :=
  ∀ k t, (k,t) ∈ ds ↔ Slot g i k t

private theorem atomic_free (r : keyAt? g i = some (.free n d)) : Exact g i ∅ := by
  intro k t
  constructor
  · simp
  · intro path; cases path <;> simp_all

private theorem atomic_const (r : keyAt? g i = some (.const c d)) : Exact g i ∅ := by
  intro k t
  constructor
  · simp
  · intro path; cases path <;> simp_all

private theorem atomic_bound (r : keyAt? g i = some (.bound n d)) : Exact g i {(n,d)} := by
  intro k t
  constructor
  · intro mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp mem)
    exact .bound r
  · intro path; cases path <;> simp_all

private theorem branches (r : keyAt? g i = some (.app f x)) (l : Exact g f a) (a' : Exact g x b) :
    Exact g i (a∪b) := by
  intro k t
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with left | right
    · exact .left r ((l ..).mp left)
    · exact .right r ((a' ..).mp right)
  · intro path
    cases path <;> simp_all

private theorem binder (r : keyAt? g i = some (.lam d b)) (child : Exact g b a) :
    Exact g i (outerDemands a) := by
  intro k t
  rw [mem_outer,child]
  constructor
  · exact .outer r
  · intro path; cases path <;> simp_all

private structure Entry (g : Graph) (i : Id) (s : Summary) : Prop where
  node : ∃ n, g.terms[i]? = some n ∧ n.ty = s.ty ∧ n.need = need s.demands
  slots : Exact g i s.demands

private def Prefix (g : Graph) (a : Array Summary) :=
  ∀ i s, a[i]? = some s → Entry g i s

private theorem inferred {a : Array Summary} (prior : Prefix g a) (read : g.terms[i]? = some n)
    (formed : rowSummary g a n = some s) : Exact g i s.demands := by
  obtain ⟨k,ty,sz⟩ := n
  have observed : keyAt? g i = some k := by simp [keyAt?,read]
  cases k with
  | free name dom | const name dom | bound name dom =>
    by_cases v : dom < g.types.size
    · simp [rowSummary,v] at formed
      subst s
      first | exact atomic_free observed | exact atomic_const observed | exact atomic_bound observed
    · simp [rowSummary,v] at formed
  | app f x =>
    obtain ⟨l,lf,rest⟩ := Option.bind_eq_some_iff.mp formed
    obtain ⟨r,rx,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest <;> try contradiction
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    exact branches observed (prior _ _ lf).slots (prior _ _ rx).slots
  | lam d b =>
    obtain ⟨body,rb,rest⟩ := Option.bind_eq_some_iff.mp formed
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    exact binder observed (prior _ _ rb).slots

private theorem push (prev : Prefix g a) (entry : Entry g a.size s) : Prefix g (a.push s) := by
  intro i r atR
  by_cases last : i = a.size
  · subst i; cases (by simpa using atR : s = r); exact entry
  · exact prev _ _ (by simpa [Array.getElem?_push,last] using atR)

private theorem checked_prefix (fuel : Nat) (prior : Prefix g a) (ok : plainRun g fuel a = some b) :
    Prefix g b := by
  induction fuel generalizing a with
  | zero => cases Option.some.inj ok; exact prior
  | succ n ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨node,seen,head⟩ := Option.bind_eq_some_iff.mp head
    obtain ⟨s,wrote,head⟩ := Option.bind_eq_some_iff.mp head
    obtain ⟨_,fine,ret⟩ := Option.bind_eq_some_iff.mp head
    cases Option.some.inj ret
    have valid := guard_true fine
    exact ih (push prior ⟨⟨node,seen,valid.1,valid.2.1⟩,inferred prior seen wrote⟩) tail

/-- The inferred set has a path for every reported requirement, and every
loose-slot occurrence in the graph is reported with its original type. -/
theorem checked_exact {g : Graph} (checked : checkTerms g = some summaries) (read : summaries[i]? = some s) :
    ∀ k t, (k,t) ∈ s.demands ↔ Slot g i k t := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,run,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj ret
  exact (checked_prefix _ (by intro i s r; simp at r) run _ _ read).slots

/-- Different allocated rows may belong to different branch-local contexts. -/
def Scoped (g : Graph) (i : Id) : Prop :=
  ∃ (τ : Id → Ty) (κ : Id → Const) (ctx : List Id) (t : DBTerm), Located τ κ g ctx i t

private theorem consistent (sc : Scoped g i) (exactSlots : Exact g i ds) : Consistent ds := by
  obtain ⟨_,_,_,_,l⟩ := sc
  rintro ⟨k,t⟩ mt ⟨j,u⟩ mu e
  change k = j at e; subst j
  exact Option.some.inj (((exactSlots ..).mp mt).fits l |>.symm.trans (((exactSlots ..).mp mu).fits l))

private theorem lambda_slots (sc : Scoped g i) (r : keyAt? g i = some (.lam d b)) :
    d < g.types.size ∧ ∀ t, Slot g b 0 t → t = d := by
  obtain ⟨_,_,_,_,loc⟩ := sc
  cases loc <;> simp_all
  intro t path
  have x := path.fits (by assumption)
  simpa using x.symm

private theorem getChild {a : Array Summary} (prev : Prefix g a) (read : g.terms[j]? = some n)
    (early : j < a.size) :
    ∃ s, a[j]? = some s ∧ n.ty = s.ty ∧ n.need = need s.demands ∧ Exact g j s.demands := by
  let s := a[j]
  have atS : a[j]? = some s := Array.getElem?_eq_getElem early
  have atI := prev _ s atS
  obtain ⟨row,r,ty,sz⟩ := atI.node
  cases Option.some.inj (read.symm.trans r)
  exact ⟨s,atS,ty,sz,atI.slots⟩

private theorem next (health : Healthy g) {a : Array Summary} (prev : Prefix g a)
    (read : g.terms[a.size]? = some n) (sc : Scoped g a.size) :
    ∃ b, plainStep g a = some b ∧ Prefix g b ∧ b.size = a.size+1 := by
  suffices proposed : ∃ s, rowSummary g a n = some s ∧ n.ty = s.ty ∧ n.need = need s.demands by
    obtain ⟨s,made,ty,sz⟩ := proposed
    have slots := inferred prev read made
    have live := type_live (health.rows _ _ read)
    have valid : rowOK g n s := ⟨ty,sz,ty ▸ live,consistent sc slots⟩
    exact ⟨a.push s,by simp [plainStep,read,made,guard,valid],push prev ⟨⟨n,read,ty,sz⟩,slots⟩,by simp⟩
  cases health.rows _ _ read with
  | free name dom live | const name dom live =>
    exact ⟨⟨dom,∅⟩,by simp [rowSummary,live],rfl,by simp [need]⟩
  | bound k dom live =>
    exact ⟨⟨dom,{(k,dom)}⟩,by simp [rowSummary,live],rfl,by simp [need]⟩
  | app f x dom cod rf rx shape same live =>
    have earlier := health.prior a.size
    obtain ⟨fl,lf,tf,df,_⟩ := getChild prev rf (earlier f (by simp [termChildren,read]))
    obtain ⟨ar,ra,ta,da,_⟩ := getChild prev rx (earlier x (by simp [termChildren,read]))
    exact ⟨⟨cod,fl.demands∪ar.demands⟩,by simp [rowSummary,lf,ra,←tf,shape,same,ta],rfl,
      by simp [need_union,df,da]⟩
  | lam d b ty row arr =>
    obtain ⟨body,rb,bt,bn,path⟩ := getChild prev row (health.prior a.size b (by simp [termChildren,read]))
    have key : keyAt? g a.size = some (.lam d b) := by simp [keyAt?,read]
    obtain ⟨valid,domain⟩ := lambda_slots sc key
    have inner : ∀ p ∈ body.demands, p.1=0 → p.2=d := by
      rintro ⟨k,t⟩ mem rfl
      exact domain t ((path ..).mp mem)
    exact ⟨⟨ty,outerDemands body.demands⟩,by
      simp [rowSummary,rb,valid,guard,←bt,arr]
      rw [ite_eq_left inner]
      rfl,rfl,
      by simp [need_outer,bn]⟩

private theorem suffix_run (g : Graph) (health : Healthy g) (a : Array Summary) (fuel : Nat)
    (prev : Prefix g a) (bound : a.size + fuel = g.terms.size)
    (scopeOf : ∀ i, a.size ≤ i → i < g.terms.size → Scoped g i) :
    ∃ b, plainRun g fuel a = some b ∧ b.size = g.terms.size := by
  induction fuel generalizing a with
  | zero => exact ⟨a,rfl,by simpa using bound⟩
  | succ n ih =>
    have here : a.size < g.terms.size := by omega
    obtain ⟨m,step,valid,len⟩ := next health prev (Array.getElem?_eq_getElem here) (scopeOf _ le_rfl here)
    obtain ⟨b,rest,endSize⟩ := ih m valid (by omega) (fun i lo hi => scopeOf i (by omega) hi)
    exact ⟨b,by simp [plainRun,step,rest],endSize⟩

open private plainRun_later run_add cold_data from Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache

/-- A scoped constructive readback of every newly allocated row discharges
the complete structural scan, including cross-child type conflicts and inner
binder-domain mismatch. The previous bank remains available as a prefix. -/
theorem suffix_checked (initial : checkTerms g = some summaries) (writes : Interns g h) (health : Healthy h)
    (scopeOf : ∀ i, g.terms.size ≤ i → i < h.terms.size → Scoped h i) :
    ∃ out, checkTerms h = some out := by
  obtain ⟨keys,run,len⟩ := cold_data initial
  have later := plainRun_later writes.grows _ run
  have prior := checked_prefix _ (by intro i s r; simp at r) later
  have le := writes.grows.terms_size_le
  obtain ⟨b,tail,sz⟩ := suffix_run h health summaries (h.terms.size-g.terms.size) prior (by omega)
    (fun i lo hi => scopeOf i (by omega) hi)
  have joined := run_add h g.terms.size (h.terms.size - g.terms.size) #[]
  rw [show g.terms.size+(h.terms.size-g.terms.size)=h.terms.size by omega,later] at joined
  have whole : plainRun h h.terms.size #[] = some b := joined.trans tail
  have fullKeys := writes.typeKeys (checkTerms_spec initial).1 keys
  exact ⟨b,by simp [checkTerms,fullKeys,health.canonical.terms,whole,sz]⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
