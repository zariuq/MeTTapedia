module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedModules
public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedGuards

/-!
# Range-restricted rule schemata with negative premises

One structural atom can carry a tuple of inputs or outputs. Head inputs
and successful positive output patterns make their variables available.
A negative call has no output pattern and supplies no variables.
The source check is executable. Its justification uses the actual
unifier and its joint interpretation of repeated variables.

Questions at this interface have ground inputs. More permissive guarded
queries use the observer-specific stability criterion in StratifiedGuards.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Schema

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst isGroundAtom atomFreeVars)
open Mettapedia.Languages.MeTTa.PeTTa
open EagerDFS
open Unifying (Idempotent resolve unify)
open UnifyingConstraintPresentation (environment read_environment read_expression
  successful_models_iff)
open OpenAnswers

def Ground (a : Atom) := isGroundAtom a = true

/-- All occurrences are inspected, including occurrences in the head
of a compound term. -/
theorem ground_read (σ : Env) : ∀ a : Atom, Ground (Destination.read σ a) ↔
    ∀ x ∈ atomFreeVars a, Ground (Destination.read σ (.var x))
  | .symbol _ => by rw [read_ground σ _ rfl]; simp [Ground,isGroundAtom,atomFreeVars]
  | .grounded _ => by rw [read_ground σ _ rfl]; simp [Ground,isGroundAtom,atomFreeVars]
  | .var x => by simp [atomFreeVars]
  | .expression xs => by
    rw [read_expression]
    exact items xs
where
  items : ∀ xs : List Atom,
      isGroundAtom.isGroundList (xs.map (Destination.read σ)) = true ↔
        ∀ x ∈ atomFreeVars.atomFreeVarsList xs, Ground (Destination.read σ (.var x))
    | [] => by simp [isGroundAtom.isGroundList,atomFreeVars.atomFreeVarsList]
    | a :: xs => by
      rw [List.map_cons,isGroundAtom.isGroundList,Bool.and_eq_true,
        atomFreeVars.atomFreeVarsList,List.forall_mem_append,items xs]
      exact and_congr_left' (ground_read σ a)

def Bound (b : Subst) (names : List String) : Prop :=
  ∀ x ∈ names, Ground (resolve b (.var x))

theorem bound_iff (b : Subst) (a : Atom) :
    Bound b (atomFreeVars a) ↔ Ground (resolve b a) := by
  simpa only [read_environment,Bound] using (ground_read (environment b) a).symm

def covered (names : List String) (a : Atom) : Bool :=
  (atomFreeVars a).all fun x => names.contains x

variable {b c : Subst} {names : List String} {a v : Atom}

theorem Bound.ground (bound : Bound b names) (ok : covered names a = true) :
    Ground (resolve b a) := by
  apply (bound_iff ..).mp
  intro x mem
  exact bound _ (by simpa using List.all_eq_true.mp ok x mem)

theorem Bound.extend (bound : Bound b names) (valid : Idempotent b) (ground : Ground v)
    (step : unify b a v = .ok c) : Idempotent c ∧ Bound c (names ++ atomFreeVars a) := by
  have next := (Unifying.unifyTerms_sound _ b c a v valid step).1
  have fixed : Determined c a := by
    intro σ τ s t
    rw [((successful_models_iff _ _ _ _ _ valid step σ).mp s).2,
        ((successful_models_iff _ _ _ _ _ valid step τ).mp t).2,
        read_ground _ _ ground,read_ground _ _ ground]
  refine ⟨next,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with old|fresh
  · exact (determined_iff next _).mp
      (determined_after valid step ((determined_iff valid _).mpr (bound x old)))
  · exact (bound_iff c a).mpr ((determined_iff next _).mp fixed) x fresh

/-- Every atom predicate has a stable decision at a checked negative call. -/
theorem Bound.guard (bound : Bound b names) (valid : Idempotent b)
    (known : covered names a = true) (test : Atom → Prop) :
    Guard.Invariant test (resolve b a) :=
  (Guard.every_guard valid _).mpr (bound.ground known) test

abbrev Query (H : Type) := H × Atom

def ports (H : Type) : Ports (Query H) Atom where
  supplied q := Ground q.2
  produced _ v := Ground v

inductive Body (H : Type) where
  | answer (output : Atom)
  | ask (head : H) (input pattern : Atom) (rest : Body H)
  | absent (head : H) (input : Atom) (rest : Body H)

variable {H : Type}

namespace Body

def safe : Body H → List String → Bool
  | .answer out, ns => covered ns out
  | .ask _ arg pat rest, ns => covered ns arg && rest.safe (ns ++ atomFreeVars pat)
  | .absent _ arg rest, ns => covered ns arg && rest.safe ns

def dependencies (positive negative : H → Prop) : Body H → Prop
  | .answer _ => True
  | .ask h _ _ rest => positive h ∧ rest.dependencies positive negative
  | .absent h _ rest => negative h ∧ rest.dependencies positive negative

/-- The validity proof below excludes exhaustion on every reached match. -/
def emit : Body H → Subst → Clause (Query H) Atom
  | .answer out, env => .give (resolve env out)
  | .ask h arg pat rest, env =>
    .use (h,resolve env arg) fun reply =>
      match unify env pat reply with
      | .ok next => rest.emit next
      | .clash | .exhausted => .fail
  | .absent h arg rest, env => .absent (h,resolve env arg) (rest.emit env)

theorem restricted {body : Body H} (ok : body.safe names = true)
    (valid : Idempotent b) (known : Bound b names) :
    Restricted (ports H) Ground (body.emit b) := by
  induction body generalizing names b with
  | answer out => exact .give (known.ground ok)
  | ask h arg pat rest ih =>
    rw [safe,Bool.and_eq_true] at ok
    obtain ⟨input,next⟩ := ok
    rw [emit]
    refine .use (known.ground input) ?_
    intro reply good
    cases un : unify b pat reply with
    | clash => exact .fail
    | exhausted => exact (Unifying.unify_decides b pat reply valid un).elim
    | ok c =>
      obtain ⟨valid',known'⟩ := known.extend valid good un
      exact ih next valid' known'
  | absent h arg rest ih =>
    rw [safe,Bool.and_eq_true] at ok
    obtain ⟨input,next⟩ := ok
    exact .absent (known.ground input) (ih next valid known)

theorem reads {body : Body H} {pos neg : H → Prop}
    (ok : body.dependencies pos neg) (b : Subst) :
    Reads (fun q => pos q.1) (fun q => neg q.1) (body.emit b) := by
  induction body generalizing b with
  | answer => exact .give
  | ask h arg pat rest ih =>
    rw [emit]
    refine .use ok.1 ?_
    intro reply
    cases unify b pat reply with
    | clash | exhausted => exact .fail
    | ok c => exact ih ok.2 c
  | absent h arg rest ih => exact .absent ok.1 (ih ok.2 b)

end Body

structure Rule (H : Type) where
  head : H
  input : Atom
  body : Body H

def Rule.safe (r : Rule H) : Bool := r.body.safe (atomFreeVars r.input)

def safe (rules : List (Rule H)) : Bool := rules.all Rule.safe

def levels (rules : List (Rule H)) (level : H → Nat) :=
  ∀ r ∈ rules, r.body.dependencies (fun i => level i ≤ level r.head) (fun i => level i < level r.head)

def closed (rules : List (Rule H)) (s : H → Prop) :=
  ∀ r ∈ rules, s r.head → r.body.dependencies s s

def avoids (rules : List (Rule H)) (s : H → Prop) :=
  ∀ r ∈ rules, ¬s r.head

variable [DecidableEq H]

def select (q : Query H) (r : Rule H) : Option (Clause (Query H) Atom) :=
  if r.head = q.1 then
    match unify [] r.input q.2 with
    | .ok env => some (r.body.emit env)
    | .clash | .exhausted => none
  else none

def block (rules : List (Rule H)) : Block (Query H) Atom :=
  ⟨fun q => rules.filterMap (select q)⟩

theorem append (L R : List (Rule H)) :
    block (L ++ R) = (block L).join (block R) := by
  simp [block,Block.join,List.filterMap_append]

variable {rules : List (Rule H)} {q : Query H}

theorem row_iff (c : Clause (Query H) Atom) :
    c ∈ (block rules).rows q ↔ ∃ r ∈ rules, r.head = q.1 ∧
      ∃ env, unify [] r.input q.2 = .ok env ∧ r.body.emit env = c := by
  rw [block,List.mem_filterMap]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  unfold select
  split
  · rename_i h
    cases unify [] r.input q.2 <;> simp [h]
  · rename_i h
    simp [h]

theorem empty_valid : Idempotent [] := by intro x a h; cases h

theorem input_bound (ground : Ground v) (found : unify [] a v = .ok c) :
    Idempotent c ∧ Bound c (atomFreeVars a) :=
  Bound.extend (names := []) (fun _ m => by cases m) empty_valid ground found

theorem range_safe (ok : safe rules = true) : (block rules).Safe (ports H) := by
  intro q supplied c mem
  obtain ⟨r,inside,_,env,hit,rfl⟩ := (row_iff _).mp mem
  obtain ⟨valid,known⟩ := input_bound supplied hit
  exact Body.restricted (List.all_eq_true.mp ok _ inside) valid known

theorem ranked {level : H → Nat} (ok : levels rules level) :
    Ranked (block rules).definition (fun q => level q.1) := by
  intro q
  rw [Block.definition,Block.reads_rows]
  intro c mem
  obtain ⟨r,inside,eq,env,_,rfl⟩ := (row_iff _).mp mem
  have dep := ok r inside
  rw [eq] at dep
  exact Body.reads dep env

theorem protected_heads {s : H → Prop} (ok : closed rules s) :
    ClosedOn (block rules).definition (fun q => s q.1) := by
  intro q hq
  rw [Block.definition,Block.reads_rows]
  intro c mem
  obtain ⟨r,inside,eq,env,_,rfl⟩ := (row_iff _).mp mem
  exact Body.reads (ok r inside (eq.symm ▸ hq)) env

theorem disjoint_heads {s : H → Prop} (ok : avoids rules s) :
    (block rules).Avoids (fun q => s q.1) := by
  intro q hq
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mem
  obtain ⟨r,inside,eq,_⟩ := (row_iff _).mp mem
  exact ok r inside (eq.symm ▸ hq)

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Schema
