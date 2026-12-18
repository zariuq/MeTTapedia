module

public import Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
public import Mettapedia.OSLF.MeTTaIL.PremiseQueries

/-!
# Simultaneous matching at contextual occurrences

An occurrence with distinct local variables as arguments can determine
a body. Other occurrences test that body by application. For example
F(x,x) does not determine F, but F(x,y) can. It is immaterial which
test comes first in the subject.

A structural alignment gives an ordered list of observations. Keep the
lists for distinct alignments separate even when their observations
agree, as for two copies of a bag element. Every comparison uses the
scope and argument list of the corresponding occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ContextualMatching

open Syntax RuleBinding ScopedRuleMatching

/-- All information needed at an occurrence after the binding
declaration has been read. Missing or ambiguous declarations stay
unusable. -/
structure Site where
  name : String
  depth : Nat
  domains : Option (List TypeExpr)
  args : Option (List Pattern)
  deriving Repr

def locate (r : RewriteRule) (b : RuleBindingSpec) (side : RulePatternSite)
    (x : String) (path : List Nat) (d : Nat) : Site :=
  ⟨x,d,dependencies? b x,arguments? r b x side path⟩

abbrev Test := Site × Pattern
abbrev Choices := List (List Test)

def both (left right : Choices) : Choices :=
  left.flatMap fun a => right.map (a ++ ·)

variable (read : String → List Nat → Nat → Site)

mutual
/-- Each constructor fixes the shape of the obligations. Only
unordered collections branch on which element is selected. -/
def align (path : List Nat) (d : Nat) : Pattern → Pattern → Choices
  | .fvar x,t => [[(read x path d,t)]]
  | .bvar i,.bvar j => if i == j then [[]] else []
  | .apply op xs,.apply c ys => if op == c then ordered path d 0 xs ys else []
  | .lambda _ t,.lambda _ u => align (path ++ [0]) (d+1) t u
  | .multiLambda k _ t,.multiLambda l _ u =>
    if k == l then align (path ++ [0]) (d+k) t u else []
  | .subst t u,.subst v w =>
    both (align (path ++ [0]) (d+1) t v) (align (path ++ [1]) d u w)
  | .collection k xs rest,.collection l ys tail =>
    if k == l && tail.isNone then
      if k == .vec then
        match rest with
        | none => ordered path d 0 xs ys
        | some x => both (ordered path d 0 xs (ys.take xs.length))
            [[(read x (path ++ [xs.length]) d,.collection k (ys.drop xs.length) none)]]
      else unordered path d 0 xs rest k ys
    else []
  | _,_ => []
termination_by structural p _ => p

def ordered (path : List Nat) (d i : Nat) : List Pattern → List Pattern → Choices
  | [],[] => [[]]
  | x::xs,y::ys => both (align (path ++ [i]) d x y) (ordered path d (i+1) xs ys)
  | _,_ => []
termination_by structural xs _ => xs

def unordered (path : List Nat) (d i : Nat) :
    List Pattern → Option String → CollType → List Pattern → Choices
  | [],none,_,ys => if ys.isEmpty then [[]] else []
  | [],some x,k,ys => [[(read x (path ++ [i]) d,.collection k ys none)]]
  | x::xs,rest,k,ys =>
    ys.zipIdx.flatMap fun (y,j) =>
      both (align (path ++ [i]) d x y) (unordered path d (i+1) xs rest k (ys.eraseIdx j))
termination_by structural xs _ _ _ => xs
end

abbrev Compare := String → Pattern → Pattern → Bool

def Test.action (cmp : Compare) (ambient : Nat) (known : Assignment) (q : Test) :
    Option Assignment := do
  let domains ← q.1.domains
  let args ← q.1.args
  let value ← recoverValue? domains ambient q.1.depth args q.2
  assignWith cmp known q.1.name value

/-- The immediate reader processes each test as soon as its occurrence
is selected. This is the special case used for invertible spines. -/
def immediate (cmp : Compare) (d : Nat) (known : Assignment) (choices : Choices) : List Assignment :=
  choices.filterMap (fun xs => xs.foldlM (Test.action cmp d) known)

section Immediate

variable (cmp : Compare) (d : Nat) (known : Assignment)

theorem one (x : Test) : immediate cmp d known [[x]] = (Test.action cmp d known x).toList := by
  simp only [immediate,List.filterMap_cons,List.foldlM_cons,List.foldlM_nil]
  cases Test.action cmp d known x <;> rfl

theorem joined (xs ys : Choices) :
    immediate cmp d known (both xs ys) =
      (immediate cmp d known xs).flatMap (fun more => immediate cmp d more ys) := by
  induction xs with
  | nil => simp [both,immediate]
  | cons x xs ih =>
    simp only [immediate,both,List.flatMap_cons,List.filterMap_append,List.filterMap_cons,List.filterMap_map] at *
    cases h : x.foldlM (Test.action cmp d) known with
    | none => simp [h,ih]
    | some more => simp [h,ih]

theorem freely {α : Type} (choices : List α) (f : α → Choices) :
    immediate cmp d known (choices.flatMap f) =
      choices.flatMap (fun x => immediate cmp d known (f x)) := by
  induction choices with
  | nil => rfl
  | cons x xs ih => simp only [immediate,List.flatMap_cons,List.filterMap_append] at *; rw [ih]

end Immediate

section Direct

variable (cmp : Compare) (r : RewriteRule) (b : RuleBindingSpec) (d : Nat)

abbrev here := locate r b .left

theorem single (x : String) (path : List Nat) (k : Nat) (known : Assignment) (t : Pattern) :
    immediate cmp d known [[(here r b x path k,t)]] =
      (captureWith? cmp r b d k .left path known x t).toList := one ..

private theorem withRest (a : Choices) (name : String) (path : List Nat)
    (k : Nat) (known : Assignment) (kind : CollType) (ts : List Pattern) :
    immediate cmp d known (both a [[(here r b name path k,.collection kind ts none)]]) =
      (immediate cmp d known a).filterMap fun values =>
        captureRestWith? cmp r b d k .left path values name kind ts := by
  rw [joined,List.filterMap_eq_flatMap_toList]
  simp only [single,captureRestWith?]

mutual
theorem immediate_term (path : List Nat) (k : Nat) (known : Assignment) : ∀ p t,
    immediate cmp d known (align (here r b) path k p t) =
      matchAtWith cmp r b d .left path k known p t
  | .fvar x,t => by rw [align,single,matchAtWith]
  | .bvar i,t => by
    cases t <;> simp only [align,matchAtWith] <;> try rfl
    split <;> rfl
  | .apply op xs,t => by
    cases t <;> simp only [align,matchAtWith] <;> try rfl
    split
    · exact immediate_ordered _ _ _ _ xs _
    · rfl
  | .lambda _ t,u => by
    cases u <;> simp only [align,matchAtWith] <;> try rfl
    exact immediate_term _ _ _ t _
  | .multiLambda _ _ t,u => by
    cases u <;> simp only [align,matchAtWith] <;> try rfl
    split
    · exact immediate_term _ _ _ t _
    · rfl
  | .subst t u,v => by
    cases v <;> simp only [align,matchAtWith] <;> try rfl
    simp only [joined,immediate_term _ _ _ t,immediate_term _ _ _ u]
  | .collection ct xs rest,v => by
    cases v <;> simp only [align, matchAtWith.eq_def] <;> try rfl
    split
    · split
      · cases rest <;> simp only [withRest,immediate_ordered _ _ _ _ xs]
      · exact immediate_unordered _ _ _ _ xs _ _ _
    · rfl
termination_by structural p _ => p

theorem immediate_ordered (path : List Nat) (k i : Nat) (known : Assignment) : ∀ ps ts,
    immediate cmp d known (ordered (here r b) path k i ps ts) =
      matchArgsAtWith cmp r b d .left path k known i ps ts
  | [],ts => by cases ts <;> simp only [ordered,matchArgsAtWith] <;> rfl
  | p::ps,ts => by
    cases ts with
    | nil => simp only [ordered,matchArgsAtWith]; rfl
    | cons t ts =>
      simp only [ordered,matchArgsAtWith,joined,immediate_term _ _ _ p,immediate_ordered _ _ _ _ ps]
termination_by structural ps _ => ps

theorem immediate_unordered (path : List Nat) (k i : Nat) (known : Assignment) :
    ∀ ps rest kind ts,
    immediate cmp d known (unordered (here r b) path k i ps rest kind ts) =
      matchBagAtWith cmp r b d .left path k known i ps rest kind ts
  | [],none,kind,ts => by
    rw [unordered,matchBagAtWith]
    split <;> rfl
  | [],some x,kind,ts => by
    rw [unordered,matchBagAtWith,single]
    rfl
  | p::ps,rest,kind,ts => by
    simp only [unordered,matchBagAtWith,freely,joined,immediate_term _ _ _ p,
      immediate_unordered _ _ _ _ ps]
termination_by structural ps _ _ _ => ps
end

theorem immediate_rule (s : Pattern) :
    immediate cmp d [] (align (here r b) [] 0 r.left s) = matchRuleWithAt cmp r b d s :=
  immediate_term ..

end Direct

#print axioms immediate_rule

/-- A pattern spine determines a candidate. Its recovery still
checks the target for illicit dependencies. -/
def invertible (q : Test) : Bool :=
  q.1.args.any fun xs => (variableSpine? q.1.depth xs).isSome

/-- An observation at a non-invertible use is checked by applying
an already determined value, in the original occurrence context. -/
def check (cmp : Compare) (d : Nat) (known : Assignment) (q : Test) : Bool :=
  let site := q.1
  match lookup known site.name,site.domains,site.args with
  | some value,some ds,some args =>
    value.dependencies == ds &&
      (instantiateValue? value d site.depth args).any (fun actual => cmp site.name actual q.2)
  | _,_,_ => false

def solve (cmp : Compare) (d : Nat) (known : Assignment) (tests : List Test) : Option Assignment := do
  let values ← (tests.filter invertible).foldlM (Test.action cmp d) known
  guard (tests.all fun q => invertible q || check cmp d values q)
  return values

/-- Exact evidence for the checked part. A missing head can never
satisfy an application simply because its inverse was unavailable. -/
theorem check_iff {cmp : Compare} {d : Nat} {values : Assignment} {q : Test} :
    check cmp d values q ↔ ∃ v args actual, lookup values q.1.name = some v ∧
      q.1.domains = some v.dependencies ∧ q.1.args = some args ∧
      instantiateValue? v d q.1.depth args = some actual ∧ cmp q.1.name actual q.2 := by
  have any (v : Option Pattern) (p : Pattern → Bool) :
      v.any p ↔ ∃ x, v = some x ∧ p x := by cases v <;> simp
  cases v : lookup values q.1.name <;> cases ds : q.1.domains <;> cases a : q.1.args <;>
    simp [check,v,ds,a,any]
  exact fun _ _ _ => eq_comm

theorem solve_iff {cmp : Compare} {d : Nat} {tests : List Test} {known values : Assignment} :
    solve cmp d known tests = some values ↔
      (tests.filter invertible).foldlM (Test.action cmp d) known = some values ∧
      ∀ q ∈ tests, invertible q = false →
        ∃ v args actual, lookup values q.1.name = some v ∧ q.1.domains = some v.dependencies ∧
          q.1.args = some args ∧ instantiateValue? v d q.1.depth args = some actual ∧
          cmp q.1.name actual q.2 := by
  simp only [← check_iff]
  unfold solve
  cases action : (tests.filter invertible).foldlM (Test.action cmp d) known with
  | none => simp
  | some ys =>
    simp only [Option.bind_eq_bind,Option.bind_some,guard]
    split
    · rename_i all
      have valid := List.all_eq_true.mp all
      constructor
      · intro same
        have eq : ys = values := Option.some.inj same
        subst values
        refine ⟨rfl,fun q h bad => ?_⟩
        simpa [bad] using valid q h
      · rintro ⟨h,_⟩
        exact h
    · rename_i missing
      constructor
      · intro h; cases h
      · rintro ⟨h,checks⟩
        cases h
        apply False.elim
        apply missing
        refine List.all_eq_true.mpr fun q member => ?_
        cases i : invertible q with
        | true => simp
        | false => simp [checks q member i]

theorem Test.must_invert {cmp d known q values}
    (ok : Test.action cmp d known q = some values) : invertible q := by
  unfold Test.action at ok
  obtain ⟨ds,_,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,args,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨v,recovered,_⟩ := Option.bind_eq_some_iff.mp more
  unfold recoverValue? at recovered
  split at recovered
  · contradiction
  · obtain ⟨_,spine,_⟩ := Option.bind_eq_some_iff.mp recovered
    simp [invertible,args,spine]

theorem immediate_solved {cmp d known tests values}
    (ok : List.foldlM (Test.action cmp d) known tests = some values) :
    solve cmp d known tests = some values := by
  have inv : ∀ q ∈ tests, invertible q = true := by
    induction tests generalizing known with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldlM_cons] at ok
      obtain ⟨mid,bind,tail⟩ := Option.bind_eq_some_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨Test.must_invert bind,ih tail⟩
  rw [solve_iff,List.filter_eq_self.mpr inv]
  exact ⟨ok,fun q h failed => by rw [inv q h] at failed; contradiction⟩

/-- The order and multiplicity of the immediate cases are retained. -/
theorem immediate_sublist (cmp : Compare) (d : Nat) (known : Assignment) (choices : Choices) :
    (immediate cmp d known choices).Sublist (choices.filterMap (solve cmp d known)) := by
  unfold immediate
  induction choices with
  | nil => exact .refl _
  | cons xs tail ih =>
    rw [List.filterMap_cons,List.filterMap_cons]
    cases h : xs.foldlM (Test.action cmp d) known with
    | none =>
      cases solve cmp d known xs with
      | none => exact ih
      | some v => exact .cons v ih
    | some v =>
      rw [immediate_solved h]
      exact .cons_cons v ih

def solutions (cmp : Compare) (r : RewriteRule) (b : RuleBindingSpec) (d : Nat) (s : Pattern) :
    List Assignment :=
  (align (here r b) [] 0 r.left s).filterMap (solve cmp d [])

theorem retained (cmp : Compare) (r : RewriteRule) (b : RuleBindingSpec) (d : Nat) (s : Pattern) :
    (matchRuleWithAt cmp r b d s).Sublist (solutions cmp r b d s) := by
  rw [← immediate_rule]
  exact immediate_sublist ..

#print axioms solve_iff
#print axioms retained

end Mettapedia.OSLF.MeTTaIL.ContextualMatching
