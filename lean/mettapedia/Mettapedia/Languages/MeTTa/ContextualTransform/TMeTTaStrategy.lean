module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa
public import Mettapedia.GSLT.Control.NamedFields

/-!
# Named operand demand for TMeTTa

A sequential declaration lists ordinary fields of the signature in
evaluation order. Omitted fields are held unless a declaration or a mark
requires a value. Those additional demands follow in presentation order.
The argument positions of the application never change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Strategy

open Mettapedia.OSLF.MeTTaIL.Syntax (TermParam)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Named (field field_sound)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration

def resolve (head : String) (ps : List TermParam) (names : List String) :
    Option (List (Fin ps.length)) := do
  let order ← names.mapM fun name => (field head ps name).toOption
  guard order.Nodup
  return order

theorem resolve_spec (head : String) (ps : List TermParam) (names : List String)
    (order : List (Fin ps.length)) (resolved : resolve head ps names = some order) :
    order.Nodup ∧ order.map (fun i => (ps.get i).bodyName) = names ∧
    ∀ i ∈ order, ∃ t, ps.get i = .simple (ps.get i).bodyName t := by
  have checked : ∀ (ns : List String) (is : List (Fin ps.length)),
      ns.mapM (fun name => (field head ps name).toOption) = some is →
      is.map (fun i => (ps.get i).bodyName) = ns ∧
      ∀ i ∈ is, ∃ t, ps.get i = .simple (ps.get i).bodyName t := by
    intro ns
    induction ns with
    | nil => intro is h; simp at h; subst is; simp
    | cons n ns ih =>
      intro is h
      cases one : field head ps n with
      | error _ => simp [List.mapM_cons, Except.toOption, one] at h
      | ok i =>
        have hit : (field head ps n).toOption = some i := by rw [one]; rfl
        cases rest : ns.mapM (fun name => (field head ps name).toOption) with
        | none => simp [List.mapM_cons, hit, rest] at h
        | some js =>
          simp [List.mapM_cons, hit, rest] at h
          subst is
          obtain ⟨t, shape⟩ := (field_sound one).1
          obtain ⟨eq, all⟩ := ih js rest
          constructor
          · rw [List.map_cons, eq, shape]; rfl
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · exact ⟨t, by rw [shape]; rfl⟩
            · exact all j hj
  cases h : names.mapM (fun name => (field head ps name).toOption) with
  | none => simp [resolve, h] at resolved
  | some is =>
    by_cases good : is.Nodup
    · simp [resolve, h, good] at resolved
      subst order
      exact ⟨good, checked names is h⟩
    · simp [resolve, h, good] at resolved

variable {n : Nat}

def visit (order : List (Fin n)) : List (Fin n) :=
  order ++ (List.finRange n).filter (fun i => decide (i ∉ order))

theorem visit_perm (order : List (Fin n)) (unique : order.Nodup) :
    (visit order).Perm (List.finRange n) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).mpr ?_
  · rw [visit, List.nodup_append]
    refine ⟨unique, (List.nodup_finRange _).filter _, ?_⟩
    intro i inOrder j after same
    subst j
    exact (of_decide_eq_true (List.mem_filter.mp after).2) inOrder
  · intro i
    simp [visit, em]

def params (preset : Preset) (primitive : String → Bool) (head : String)
    (order : List (Fin n)) : Params :=
  { preset.params primitive with
    strategy := fun f i => if f = head ∧ i < n then
      if i ∈ order.map Fin.val then .value else .data
    else (preset.params primitive).strategy f i }

/-- Marked arguments do not depend on either the named order or the profile. -/
theorem marks (p : Preset) (ops head ds i a u v) (order : List (Fin n)) :
    passOf (params p ops head order) ds head i (.holdMark a u) = .text u ∧
    passOf (params p ops head order) ds head i (.runMark a v) = .evaluate none :=
  ⟨rfl, rfl⟩

theorem unmarked (p : Preset) (ops head t) (order : List (Fin n)) (i : Fin n) :
    passOf (params p ops head order) [] head i.val (.inert t) =
      if i ∈ order then .evaluate none else .text t := by
  by_cases h : i ∈ order <;> simp [passOf, declOf, params, i.isLt, h, View.orig, Fin.val_inj]

/-- Every evaluated field can change the world or fork alternatives.
A continuation receives each successor independently. -/
def evaluate {ι W : Type} (step : ι → W → List W) : List ι → W → List W
  | [], w => [w]
  | i :: rest, w => (step i w).flatMap (evaluate step rest)

/-- Accumulating a frontier implements ordered demand. Equality of lists
preserves the multiplicity and order of all effectful alternatives. -/
theorem frontier_eq {ι W : Type} (step : ι → W → List W) (order : List ι) (ws : List W) :
    order.foldl (fun pending i => pending.flatMap (step i)) ws =
      ws.flatMap (evaluate step order) := by
  induction order generalizing ws with
  | nil => simp [evaluate]
  | cons i rest ih => simp [List.foldl_cons, ih, List.flatMap_assoc, evaluate]

namespace Sequence

variable {α β W : Type}

/-- An element can branch or perform effects before emitting or dropping
one value. The accumulator of a left fold is part of the state. -/
def traverse (body : α → W → List (W × Option β)) : List α → W → List (W × List β)
  | [], w => [(w, [])]
  | x :: xs, w => (body x w).flatMap fun (next, answer) =>
    (traverse body xs next).map fun (last, tail) => (last, answer.toList ++ tail)

/-- An iteration step shares its previous prefix among all alternatives. -/
def push (body : α → W → List (W × Option β)) (x : α) (input : W × List β) :
    List (W × List β) :=
  (body x input.1).map fun (next, answer) => (next, answer.toList ++ input.2)

def finishPrefix (input : W × List β) : W × List β := (input.1, input.2.reverse)

theorem iterate (body : α → W → List (W × Option β)) (xs : List α) (w : W) (rev : List β) :
    (evaluate (push body) xs (w, rev)).map finishPrefix =
      (traverse body xs w).map fun r => (r.1, rev.reverse ++ r.2) := by
  induction xs generalizing w rev with
  | nil => simp [evaluate, traverse, finishPrefix]
  | cons x xs ih =>
    simp only [evaluate, push, traverse, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨next, answer⟩ _
    rw [ih]
    cases answer <;> simp [Function.comp_def]

/-- Saving pending alternatives between element visits preserves the
whole result list, including duplicate outputs and order of writes. -/
theorem frontier (body : α → W → List (W × Option β)) (xs : List α) (w : W) :
    (xs.foldl (fun pending x => pending.flatMap (push body x)) [(w, [])]).map finishPrefix =
      traverse body xs w := by
  rw [frontier_eq]
  simp [iterate]

/-- Without effects or branching, emitting one value gives map and
emitting the original element conditionally gives filter. -/
theorem pure_traversal (f : α → Option β) (xs : List α) (w : W) :
    traverse (fun x state => [(state, f x)]) xs w = [(w, xs.filterMap f)] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [traverse, ih, h]

theorem left_fold (f : W → α → W) (xs : List α) (w : W) :
    traverse (β := α) (fun x state => [(f state x, none)]) xs w = [(xs.foldl f w, [])] := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp [traverse, ih]

end Sequence

/-- The syntax to pass and the computation producing a demanded value.
An explicit activation can be a computation with effects. -/
structure Operand where
  source : View
  compute : Comp mkeys [] () MTy

def passed (site : List Nat) (a : Operand) : Pass → MData
  | .text t => t
  | .byName => a.source.orig
  | .evaluate _ | .byNeed => slot site

def demand (site : List Nat) (a : Operand) (body : Comp mkeys [] () MTy) :
    Pass → Comp mkeys [] () MTy
  | .text _ | .byName => body
  | .evaluate none => .let_ site (slot site) a.compute body
  | .evaluate (some type) => .let_ site (slot site) (.check type a.compute) body
  | .byNeed => .delay site (slot site) a.compute body

/-- Fill application fields in signature order and nest their producers
in strategy order. A slot belongs to its field even after a reorder. -/
def application (p : Preset) (ops : String → Bool) (decls : List Decl)
    (head : String) (path : List Nat) (args : Fin n → Operand)
    (order : List (Fin n)) : Comp mkeys [] () MTy :=
  let site := fun i : Fin n => path ++ [i.val]
  let how := fun i : Fin n => passOf (params p ops head order) decls head i.val (args i).source
  let body := finish decls head ((List.finRange n).map fun i => passed (site i) (args i) (how i))
  (visit order).foldr (fun i k => demand (site i) (args i) k (how i)) body

def readApplication (p : Preset) (ops : String → Bool) (ds : List Decl)
    (head : String) (ps : List TermParam) (names : List String) (path : List Nat)
    (args : Fin ps.length → Operand) : Option (Comp mkeys [] () MTy) :=
  (resolve head ps names).map (application p ops ds head path args)

/-- With every operand unmarked and no type demand, exactly the listed
computations run. The untouched expressions remain in their own fields. -/
theorem application_unmarked (p : Preset) (ops head path) (order : List (Fin n))
    (text : Fin n → MData) (work : Fin n → Comp mkeys [] () MTy) :
    application p ops [] head path (fun i => ⟨.inert (text i), work i⟩) order =
      order.foldr (fun i k => .let_ (path ++ [i.val]) (slot (path ++ [i.val])) (work i) k)
        (.apply (tuple (sym head :: (List.finRange n).map fun i =>
          if i ∈ order then slot (path ++ [i.val]) else text i))) := by
  let wrap := fun (i : Fin n) (k : Comp mkeys [] () MTy) =>
    if i ∈ order then Comp.let_ (path ++ [i.val]) (slot (path ++ [i.val])) (work i) k else k
  have skipped (tail : List (Fin n)) (k : Comp mkeys [] () MTy) :
      (tail.filter fun i => decide (i ∉ order)).foldr wrap k = k := by
    induction tail with
    | nil => rfl
    | cons i rest ih => by_cases h : i ∈ order <;> simpa [h, wrap] using ih
  have demanded (xs : List (Fin n)) (sub : xs ⊆ order) (k : Comp mkeys [] () MTy) :
      xs.foldr wrap k =
      xs.foldr (fun i b => .let_ (path ++ [i.val]) (slot (path ++ [i.val])) (work i) b) k := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      rw [List.foldr_cons, List.foldr_cons, ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      simp only [wrap, sub (List.mem_cons_self ..), ↓reduceIte]
  have given (i : Fin n) :
      passed (path ++ [i.val]) ⟨.inert (text i), work i⟩
        (passOf (params p ops head order) [] head i.val (.inert (text i))) =
        if i ∈ order then slot (path ++ [i.val]) else text i := by
    rw [unmarked]; split <;> rfl
  have each (i : Fin n) (k : Comp mkeys [] () MTy) :
      demand (path ++ [i.val]) ⟨.inert (text i), work i⟩ k
        (passOf (params p ops head order) [] head i.val (.inert (text i))) = wrap i k := by
    rw [unmarked]; unfold wrap; split <;> rfl
  simp only [application, each, given, visit, List.foldr_append, skipped, demanded order (by exact fun _ h => h)]
  rfl

open Hosting

/-- A named sequence introduces only lexical bindings around the root
application. Its called operands may themselves recurse or branch. -/
theorem application_arrows (p : Preset) (ops head path) (order : List (Fin n))
    (text : Fin n → MData) (work : Fin n → Comp mkeys [] () MTy)
    (eligible : ∀ i ∈ order, ArrowComp (work i)) :
    ArrowComp (application p ops [] head path (fun i => ⟨.inert (text i), work i⟩) order) := by
  rw [application_unmarked]
  generalize tuple _ = call
  induction order with
  | nil => simp [ArrowComp]
  | cons i rest ih =>
    rw [List.foldr_cons, ArrowComp]
    exact ⟨eligible i (List.mem_cons_self ..), ih (fun j hj => eligible j (List.mem_cons_of_mem _ hj))⟩

/-- An authored sequential application on the scoped arrow fragment.
Only selected operands have an execution obligation. The frontier carries
a separate instance for each live alternative, including equal answers. -/
theorem named_runs (p : Preset) (ops head path) (ps : List TermParam)
    (names : List String) (order : List (Fin ps.length)) (resolved : resolve head ps names = some order)
    (text : Fin ps.length → MData) (work : Fin ps.length → Comp mkeys [] () MTy)
    (eligible : ∀ name ∈ names, ∀ i : Fin ps.length, (ps.get i).bodyName = name → ArrowComp (work i))
    (program : SourceLanguage.Program mkeys [] () MTy)
    (spaces : MClosed → Multiset (Row mkeys [] ())) (supply : Nat → MClosed)
    (site : List Nat) (q : Comp mkeys [] () MTy)
    (read : readApplication p ops [] head ps names path (fun i => ⟨.inert (text i), work i⟩) = some q)
    (equations : ∀ e ∈ program.equations, e.Scoped ∧ (e.site :: e.rhs.sites).Nodup ∧ ArrowComp e.rhs)
    (scope : q.Scoped [site]) (distinct : (site :: q.sites).Nodup) :
    (∀ C, Runs numbers.discipline program supply (Config.initial spaces q) C →
      ∃ L : Multiset (Branch mkeys [] () MTy × HostState MSig × Nat),
        C.answers (D := numbers.discipline) = frontierAnswers (D := numbers.discipline) mettaNodes L ∧
        ∀ x ∈ L, Relation.ReflTransGen (Fires mettaNodes program) (start mettaNodes program q) x.2.1) ∧
    (∀ s, Relation.ReflTransGen (Fires mettaNodes program) (start mettaNodes program q) s →
      ∃ C b a, Runs numbers.discipline program supply (Config.initial spaces q) C ∧ b ∈ C.branches ∧
        Represents mettaNodes program C.world.scope b s a ∧ ArrowBranch b) := by
  have arrow : ArrowComp q := by
    simp [readApplication, resolved] at read
    rw [← read]
    apply application_arrows
    intro i hi
    apply eligible _ _ i rfl
    rw [← (resolve_spec head ps names order resolved).2.1]
    exact List.mem_map_of_mem hi
  exact ⟨fun _ run => arrow_answers_of_scoped (D := numbers.discipline) (P := program) (supply := supply)
      mettaNodes spaces q equations scope distinct arrow run,
    fun _ run => arrow_runs_reflected_of_scoped (D := numbers.discipline) (P := program) (supply := supply)
      mettaNodes spaces q equations scope distinct arrow run⟩

namespace Overloads

/-- All the matching arrows enter the call together. The same field can
therefore be held or evaluated on different branches of the same call. -/
def enter (head : String) (arity : Nat) (decls : List Decl) : List Decl :=
  decls.filter fun d => d.head == head && d.params.length == arity

def demandAt (fallback : Mode) (port : Nat) (standing : List Decl) : Mode :=
  let types := standing.filterMap fun d => d.params[port]?
  if types.any (fun t => !t.held && t != .undefined) then .value
  else if !types.isEmpty && types.all MTy.held then .data
  else fallback

/-- A value check retains every passing declaration without splitting
the operand computation into one invocation per declaration. -/
def survives (typing : Typing) (check : Nat × MClosed) (d : Decl) : Prop :=
  ∃ t, d.params[check.1]? = some t ∧ typing.admits t check.2

open Classical in
noncomputable def standing (typing : Typing) (decls : List Decl)
    (checks : List (Nat × MClosed)) : List Decl :=
  checks.foldl (fun ds check => ds.filter (fun d => decide (survives typing check d))) decls

/-- No earlier failure can be forgotten when checking a later field. -/
theorem standing_eq (typing : Typing) (decls : List Decl) (checks : List (Nat × MClosed)) :
    standing typing decls checks =
      open Classical in decls.filter fun d => decide (∀ c ∈ checks, survives typing c d) := by
  classical
  unfold standing
  induction checks generalizing decls with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, List.filter_filter]
    apply List.filter_congr
    intro d _
    simp [Bool.and_comm]

/-- At fixed argument results, the order in which the checks run does
not change the surviving declarations. Operand effects can still differ. -/
theorem standing_perm (typing : Typing) (decls : List Decl)
    {xs ys : List (Nat × MClosed)} (perm : xs.Perm ys) :
    standing typing decls xs = standing typing decls ys := by
  rw [standing_eq, standing_eq]
  apply List.filter_congr
  intro d _
  apply decide_eq_decide.mpr
  exact forall_congr' fun c => ⟨fun h mem => h (perm.mem_iff.mpr mem),
    fun h mem => h (perm.mem_iff.mp mem)⟩

/-- A result is accepted only if one and the same declaration accounts
for every observed argument and for the returned value. -/
theorem result_iff (typing : Typing) (decls : List Decl)
    (checks : List (Nat × MClosed)) (value : MClosed) :
    (∃ d ∈ standing typing decls checks, typing.admits d.result value) ↔
      ∃ d ∈ decls, (∀ c ∈ checks, survives typing c d) ∧ typing.admits d.result value := by
  classical
  rw [standing_eq]
  simp [and_assoc]

def lazySecond : Decl := ⟨"sx", [.value "Number", .atom], .atom⟩
def strictSecond : Decl := ⟨"sx", [.value "Bool", .value "Number"], .atom⟩

theorem first_operand_decides_second (fallback : Mode) :
    let ds := [lazySecond, strictSecond]
    demandAt fallback 1 (standing numbers ds [(0, cnum 2)]) = .data ∧
    demandAt fallback 1 (standing numbers ds [(0, csym "True")]) = .value := by
  have n : survives numbers (0, cnum 2) lazySecond :=
    ⟨.value "Number", rfl, (show ∃ k, cnum 2 = cnum k from ⟨2, rfl⟩)⟩
  have b : survives numbers (0, csym "True") strictSecond :=
    ⟨.value "Bool", rfl, (show csym "True" = csym "True" ∨ _ from .inl rfl)⟩
  have nb : ¬ survives numbers (0, cnum 2) strictSecond := by
    rintro ⟨t, h, fits⟩
    change some (MTy.value "Bool") = some t at h
    cases h
    change cnum 2 = csym "True" ∨ cnum 2 = csym "False" at fits
    rcases fits with eq | eq <;> cases eq
  have bn : ¬ survives numbers (0, csym "True") lazySecond := by
    rintro ⟨t, h, fits⟩
    change some (MTy.value "Number") = some t at h
    cases h
    change ∃ k, csym "True" = cnum k at fits
    obtain ⟨k, eq⟩ := fits
    cases eq
  simp only [standing, List.foldl_cons, List.foldl_nil, List.filter_cons, n, b, nb, bn,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
  exact ⟨rfl, rfl⟩

end Overloads

namespace Observation
open Mettapedia.Machines.Cursor.StampedSnapshots

/-- Both orders of `see(write, observe)` start at the same space and
insert exactly one atom. Only the time of the count changes. -/
def fields : List TermParam := [.simple "write" (.base "Atom"), .simple "observe" (.base "Atom")]

def step (i : Fin fields.length) (input : Store MClosed × Option Nat) :
    List (Store MClosed × Option Nat) :=
  if i.val = 0 then [(add input.1 (csym "tick"), input.2)]
  else [(input.1, some (Query.Versioned.liveRows input.1).length)]

def observe (names : List String) : Option (List (Nat × Option Nat)) := do
  let order ← resolve "see" fields names
  return (evaluate step order (empty, none)).map fun o =>
    ((Query.Versioned.liveRows o.1).length, o.2)

theorem order_visible :
    observe ["write", "observe"] = some [(1, some 1)] ∧
    observe ["observe", "write"] = some [(1, some 0)] ∧
    observe ["write", "write"] = none ∧ observe ["missing"] = none := by
  decide +kernel

end Observation

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Strategy
