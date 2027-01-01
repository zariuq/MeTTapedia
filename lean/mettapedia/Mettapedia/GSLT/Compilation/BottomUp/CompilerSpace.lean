module

public import Mettapedia.GSLT.Compilation.BottomUp.ImportChecks
public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking

/-!
# Compiling in the compiler's own space

A compiler may ask for the rules of a word in its own language, even
when it expects the word to denote data. It may also ask for a module,
and choose later requests from earlier replies. Appending guest rules
to the first dictionary can change compilation without any change to
the files. Prefixing just the defined functions leaves this problem
for words with no definition.

Specializing the compiler's dictionary removes exactly the internal
requests from each trace. Only imports remain dynamic. The result can
be linked into a caller whose words need not be fresh for the compiler.
The private dictionary is fixed for the lifetime of a compiled entry.
An edit to it needs a separate version check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.CompilerSpace

open Mettapedia.GSLT.Memo
open Mettapedia.GSLT.Memo.ReadFootprints
open ImportViews

variable {H R P K T A : Type}

/-- An internal dictionary returns an ordered list. No rule is one
of its possible answers. The other input is an import reply. -/
abbrev Reader (H R P K T A : Type) :=
  Calls (H ⊕ P) (List R ⊕ Option (K × T)) A

def environment (own : H → List R) (files : View P K T) :
    H ⊕ P → List R ⊕ Option (K × T)
  | .inl h => .inl (own h)
  | .inr p => .inr (files.lookup p)

def specialize (own : H → List R) : Reader H R P K T A → Source P K T A
  | .pure a => .pure a
  | .call (.inl h) next => specialize own (next (.inl (own h)))
  | .call (.inr p) next => .call p fun value => specialize own (next (.inr value))

def external : H ⊕ P → Option P
  | .inl _ => none
  | .inr p => some p

variable (own guest : H → List R) (s : Reader H R P K T A) (v : View P K T)

/-- Both statements are about the executed path, including repeated
imports, aliases and unsuccessful lookups. -/
theorem private_run :
    (specialize own s).run v.lookup = s.run (environment own v) ∧
      (specialize own s).trace v.lookup =
        (s.trace (environment own v)).filterMap external := by
  induction s with
  | pure _ => exact ⟨rfl,rfl⟩
  | call key next ih =>
    cases key with
    | inl h => simpa [specialize,Calls.run,Calls.trace,environment,List.filterMap_cons,external]
        using ih (.inl (own h))
    | inr p => simpa [specialize,Calls.run,Calls.trace,environment,List.filterMap_cons,external]
        using ih (.inr (v.lookup p))

def log (q : Reader H R P K T A) (e : H ⊕ P → List R ⊕ Option (K × T)) :=
  (q.trace e).map fun key => (key,e key)

/-- Equality of the complete query logs is equivalent to agreement
on the old path. The path can depend on previous answers. -/
theorem log_iff (e e' : H ⊕ P → List R ⊕ Option (K × T)) :
    log s e' = log s e ↔ ∀ i ∈ s.trace e, e' i = e i := by
  constructor
  · intro same i hi
    have mem : (i,e i) ∈ log s e := List.mem_map.mpr ⟨i,hi,rfl⟩
    rw [← same] at mem
    obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,h⟩ := Prod.mk.inj eq
    exact h
  · intro ok
    unfold log
    rw [trace_agrees s e e' ok]
    exact List.map_congr_left fun i hi => congrArg (Prod.mk i) (ok i hi)

/-- Sharing a dictionary preserves every observed reply exactly when
the new equations have no head consulted by this compilation. An
individual result could be less sensitive than this full observation. -/
theorem shared_iff :
    log s (environment (fun i => own i ++ guest i) v) = log s (environment own v) ↔
      ∀ h, Sum.inl h ∈ s.trace (environment own v) → guest h = [] := by
  rw [log_iff]
  constructor
  · intro h i hi
    simpa [environment] using h (.inl i) hi
  · rintro ok (i|p) hi
    · simp [environment,ok i hi]
    · rfl

theorem shared_run (clear : ∀ h, Sum.inl h ∈ s.trace (environment own v) → guest h = []) :
    s.run (environment (fun h => own h ++ guest h) v) = (specialize own s).run v.lookup := by
  rw [(private_run own s v).1]
  exact s.run_congr ((log_iff s _ _).mp ((shared_iff own guest s v).mpr clear))

/-- These paths, in order with duplicates, are precisely the dynamic
requests left by specializing the internal dictionary. -/
def imports := (s.trace (environment own v)).filterMap external

theorem private_log (w : View P K T) :
    log s (environment own w) = log s (environment own v) ↔
      Same v w (imports own s v) := by
  rw [log_iff]
  constructor
  · intro h p hp
    obtain ⟨i,hi,e⟩ := List.mem_filterMap.mp hp
    cases i with
    | inl => simp [external] at e
    | inr j =>
      obtain rfl : j = p := Option.some.inj e
      exact Sum.inr.inj (h (.inr _) hi)
  · rintro ok (i|p) hi
    · rfl
    · exact congrArg Sum.inr (ok p (List.mem_filterMap.mpr ⟨.inr p,hi,rfl⟩))

section Cache

variable [DecidableEq P] [DecidableEq K] [DecidableEq T] (w : View P K T)

def accepts := (validate v (imports own s v)).run w.observe

theorem accepts_iff :
    accepts own s v w = true ↔ log s (environment own w) = log s (environment own v) :=
  (validates ..).trans (private_log ..).symm

theorem cached (ok : accepts own s v w) :
    s.run (environment own w) = (specialize own s).run v.lookup ∧
      imports own s w = imports own s v := by
  have stable := (log_iff s _ _).mp ((accepts_iff ..).mp ok)
  rw [(private_run ..).1]
  exact ⟨s.run_congr stable,congrArg (List.filterMap external) (trace_agrees s _ _ stable)⟩

/-- Among testers for this full observation, no accepting run can use
fewer name and file probes. Repeated reads of one file share a probe.
A digest supplied by an outside authority changes this cost model. -/
theorem optimal [Nonempty K] [Nontrivial T] (ok : accepts own s v w) :
    let paths := imports own s v
    ((validate v paths).trace w.observe).length = (locations v paths).dedup.length ∧
      ∀ t : Test P K T,
        (∀ u, t.run u.observe = true → log s (environment own u) = log s (environment own v)) →
        t.run w.observe = true →
        ((validate v paths).trace w.observe).length ≤ (t.trace w.observe).length := by
  obtain ⟨exactCost,lower⟩ := ImportViews.optimal v w (imports own s v)
    ((validates ..).mp ok)
  exact ⟨exactCost,fun t valid => lower t (fun u hit => (private_log ..).mp (valid u hit))⟩

open AnswerSearch

variable {Q V I L : Type} (reader : Reader H R P K T (Definition Q V))
  (ports : I → Q) (guestCode : L → Code (I ⊕ L) V)

/-- Transfer only the generated equations. An installed guest may
itself be recursive and use the library under binders. -/
def installed :=
  (compile ((specialize own reader).run v.lookup)).link ports guestCode

theorem library (ok : accepts own reader v w) (o : Order) (q : Q) :
    (installed own v reader ports guestCode).runs o (.inl q) =
      Reported (Definition.step (reader.run (environment own w)) o) q := by
  rw [installed,Equations.library_runs,compile_reports,(cached own reader v w ok).1]

/-- The caller sees the current private compilation at all exported
ports, including its finite prefixes and any unfinished observations. -/
theorem client (ok : accepts own reader v w) (o : Order) (l : L) :
    (installed own v reader ports guestCode).runs o (.inr l) =
      Reported (Equations.clientStep
        (Reported (Definition.step (reader.run (environment own w)) o) ∘ ports)
        guestCode o) l := by
  rw [installed,Equations.link_iff,compile_reports,(cached own reader v w ok).1]

end Cache

end Mettapedia.GSLT.Compilation.BottomUp.CompilerSpace
