module

public import Mettapedia.GSLT.Compilation.ProgramText.Cancellation

/-!
# Ordered suffixes of a receiver

An open sequence consists of a fixed prefix and one final `(@rest t)`.
Cut at that position, retaining the actual syntax of the remaining
clauses under the same binders. The value given to `t` is a tuple
headed by `clauses`. Only the outer tuple is opened. No clause is
commuted, contracted, or taken out of its parameter context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped.ClauseSuffix

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {a b : Frame sig} {Γ Δ : Ctx sig}

inductive Kind
  | await | whenever | clauses

def Kind.name : Kind → String
  | .await => "await"
  | .whenever => "whenever"
  | .clauses => "clauses"

/-- All fields have the same object context. The arity of the tuple
is carried with its dependent argument spine. -/
structure Fields (a : Frame sig) (Γ : Ctx sig) where
  width : Nat
  args : Args (signature sig a.arity) (sig.arity (s := ()) (.tuple width)) Γ

def Fields.cons (x : Under a Γ) (xs : Fields a Γ) : Fields a Γ :=
  ⟨xs.width + 1,.cons x xs.args⟩

def pack : List (Under a Γ) → Fields a Γ
  | [] => ⟨0,.nil⟩
  | x :: xs => (pack xs).cons x

def Fields.items : Fields a Γ → List (Under a Γ)
  | ⟨0,.nil⟩ => []
  | ⟨n+1,.cons x rest⟩ => x :: Fields.items ⟨n,rest⟩
termination_by xs => xs.width

theorem items_cons (x : Under a Γ) (xs : Fields a Γ) :
    (xs.cons x).items = x :: xs.items := by
  cases xs
  unfold Fields.cons
  dsimp only
  erw [Fields.items]

theorem items_pack (xs : List (Under a Γ)) : (pack xs).items = xs := by
  induction xs with
  | nil => rw [pack,Fields.items]
  | cons _ _ ih => rw [pack,items_cons,ih]

theorem pack_items : ∀ xs : Fields a Γ, pack xs.items = xs
  | ⟨0,.nil⟩ => by rw [Fields.items,pack]
  | ⟨n+1,.cons x rest⟩ => by
    rw [Fields.items,pack,pack_items ⟨n,rest⟩]
    rfl
termination_by xs => xs.width

def Fields.tuple (xs : Fields a Γ) : Under a Γ :=
  .op (.inl (.tuple xs.width)) xs.args

def seq (k : Kind) (xs : List (Under a Γ)) : Under a Γ :=
  (pack (symbol k.name :: xs)).tuple

def contents (k : Kind) : Under a Γ → Option (List (Under a Γ))
  | .op (.inl (.tuple n)) args =>
    match (Fields.mk n args : Fields a Γ).items with
    | .op (.inl (.symbol h)) .nil :: rest => if h = k.name then some rest else none
    | _ => none
  | _ => none

theorem contents_seq (k : Kind) (xs : List (Under a Γ)) :
    contents k (seq k xs) = some xs := by
  unfold seq Fields.tuple
  rw [contents]
  change (match (pack (symbol k.name :: xs)).items with
    | .op (.inl (.symbol h)) .nil :: rest => if h = k.name then some rest else none
    | _ => none) = some xs
  rw [items_pack]
  exact ite_eq_left rfl

theorem seq_contents (k : Kind) {x : Under a Γ} {xs : List (Under a Γ)}
    (ok : contents k x = some xs) : seq k xs = x := by
  unfold contents at ok
  split at ok
  · rename_i n args
    split at ok
    · rename_i h rest eq
      split at ok
      · rename_i head
        obtain rfl := Option.some.inj ok
        subst h
        unfold seq symbol
        rw [← eq,pack_items]
        rfl
      · contradiction
    · contradiction
  · contradiction

/-- Cut immediately before the final rest variable. -/
def cut (k : Kind) (i : Nat) (x : Under a Γ) :
    Option (List (Under a Γ) × Under a Γ) := do
  let fields ← contents k x
  guard (i ≤ fields.length)
  return (fields.take i, seq .clauses (fields.drop i))

/-- Splicing rejects a remainder with a different tag. -/
def splice (k : Kind) (front : List (Under a Γ)) (tail : Under a Γ) : Option (Under a Γ) := do
  return seq k (front ++ (← contents .clauses tail))

theorem cut_append (k : Kind) (front rest : List (Under a Γ)) :
    cut k front.length (seq k (front ++ rest)) = some (front,seq .clauses rest) := by
  simp [cut,contents_seq]

theorem splice_clauses (k : Kind) (front rest : List (Under a Γ)) :
    splice k front (seq .clauses rest) = some (seq k (front ++ rest)) := by
  simp [splice,contents_seq]

theorem splice_cut (k : Kind) (i : Nat) {x : Under a Γ} {front : List (Under a Γ)} {tail : Under a Γ}
    (found : cut k i x = some (front,tail)) : splice k front tail = some x := by
  unfold cut at found
  cases fields : contents k x with
  | none => rw [fields] at found; contradiction
  | some xs =>
    rw [fields] at found
    by_cases ok : i ≤ xs.length
    · simp [ok] at found
      obtain ⟨rfl,rfl⟩ := found
      rw [splice_clauses,List.take_append_drop,seq_contents k fields]
    · simp [ok] at found

theorem cut_splice (k : Kind) (front : List (Under a Γ)) {tail x : Under a Γ}
    (built : splice k front tail = some x) : cut k front.length x = some (front,tail) := by
  unfold splice at built
  cases fields : contents .clauses tail with
  | none => rw [fields] at built; contradiction
  | some xs =>
    rw [fields] at built
    obtain rfl := Option.some.inj built
    rw [cut_append,seq_contents .clauses fields]

def Fields.assign (σ : Assignment a.arity b.arity) (xs : Fields a Γ) : Fields b Γ :=
  ⟨xs.width,instantiateArgs σ xs.args⟩

def Fields.subst (ρ : Sub (signature sig a.arity) Γ Δ) (xs : Fields a Γ) : Fields a Δ :=
  ⟨xs.width,bindArgs ρ xs.args⟩

theorem assign_pack (σ : Assignment a.arity b.arity) (xs : List (Under a Γ)) :
    (pack xs).assign σ = pack (xs.map (instantiate σ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,pack,pack,← ih]
    rfl

theorem subst_pack (ρ : Sub (signature sig a.arity) Γ Δ) (xs : List (Under a Γ)) :
    (pack xs).subst ρ = pack (xs.map (bind ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,pack,pack,← ih]
    rfl

theorem seq_instantiate (σ : Assignment a.arity b.arity) (k : Kind) (xs : List (Under a Γ)) :
    instantiate σ (seq k xs) = seq k (xs.map (instantiate σ)) :=
  congrArg Fields.tuple (assign_pack σ (symbol k.name :: xs))

theorem seq_bind (ρ : Sub (signature sig a.arity) Γ Δ) (k : Kind) (xs : List (Under a Γ)) :
    bind ρ (seq k xs) = seq k (xs.map (bind ρ)) :=
  congrArg Fields.tuple (subst_pack ρ (symbol k.name :: xs))

/-- Once a clause value has been assigned it can be spliced in any
context. Further assignment before or after splicing agrees. -/
theorem splice_instantiate (σ : Assignment a.arity b.arity) (k : Kind)
    (front : List (Under a Γ)) {tail x : Under a Γ} (ok : splice k front tail = some x) :
    splice k (front.map (instantiate σ)) (instantiate σ tail) = some (instantiate σ x) := by
  obtain ⟨ys,rfl⟩ : ∃ ys, tail = seq .clauses ys := by
    unfold splice at ok
    cases fields : contents .clauses tail with
    | none => rw [fields] at ok; contradiction
    | some ys => exact ⟨ys,(seq_contents _ fields).symm⟩
  rw [splice_clauses] at ok
  obtain rfl := Option.some.inj ok
  rw [seq_instantiate,seq_instantiate,List.map_append,splice_clauses]

/-- The suffix pattern is solved in exactly the same scope as the
prefix. Both equalities are those of the native scoped action. -/
def Matches (k : Kind) (front : List (Under a Γ)) (tail subject : Under a Γ) : Prop :=
  ∃ initial rest, cut k front.length subject = some (initial,rest) ∧
    action.E (observe (seq k front)) (observe (seq k initial)) ∧
    action.E (observe tail) (observe rest)

theorem matches_append (k : Kind) (front actual rest : List (Under a Γ))
    (tail : Under a Γ) (length : front.length = actual.length) :
    Matches k front tail (seq k (actual ++ rest)) ↔
      action.E (observe (seq k front)) (observe (seq k actual)) ∧
      action.E (observe tail) (observe (seq .clauses rest)) := by
  unfold Matches
  rw [length,cut_append]
  constructor
  · rintro ⟨initial,ys,eq,p,q⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨p,q⟩
  · exact fun ⟨p,q⟩ => ⟨actual,_,rfl,p,q⟩

theorem unique (k : Kind) (front : List (Under a Γ)) {x y subject : Under a Γ}
    (p : Matches k front x subject) (q : Matches k front y subject) :
    action.E (observe x) (observe y) := by
  obtain ⟨xs,t,h,_,l⟩ := p
  obtain ⟨ys,u,g,_,r⟩ := q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans g))
  exact (action.equivalence _).trans l ((action.equivalence _).symm r)

noncomputable def Fields.visible (σ : Assignment a.arity (frame []).arity) (xs : Fields a Γ) :=
  views compareValues (projectArgs (instantiateArgs σ xs.args))

theorem visible_pack (σ : Assignment a.arity (frame []).arity) (xs : List (Under a Γ)) :
    (pack xs).visible σ = xs.map (atPoint σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,← ih]
    rfl

theorem seq_at (σ : Assignment a.arity (frame []).arity) (k : Kind) (xs : List (Under a Γ)) :
    atPoint σ (seq k xs) = .list (.sym k.name :: xs.map (atPoint σ)) :=
  congrArg Form.list (visible_pack σ (symbol k.name :: xs))

theorem same_length (k : Kind) {xs ys : List (Under a Γ)}
    (same : action.E (observe (seq k xs)) (observe (seq k ys))) : xs.length = ys.length := by
  have eq := (equal_iff _ _).mp same (point _)
  rw [seq_at,seq_at] at eq
  simpa only [List.length_map] using congrArg List.length (List.cons.inj (Form.list.inj eq)).2

/-- Two occurrences of the same clause cannot be represented by one. -/
theorem cannot_contract (k : Kind) (front : List (Under a Γ)) (x : Under a Γ) :
    ¬ Matches k front (seq .clauses [x]) (seq k (front ++ [x,x])) := by
  intro matched
  have eq := (matches_append _ _ _ _ _ rfl).mp matched
  have impossible := same_length _ eq.2
  exact Nat.succ_ne_self 1 impossible.symm

theorem cannot_swap (k : Kind) (front : List (Under a Γ)) (x y : Under a Γ)
    (different : ¬ action.E (observe x) (observe y)) :
    ¬ Matches k front (seq .clauses [x,y]) (seq k (front ++ [y,x])) := by
  intro matched
  have eq := (matches_append _ _ _ _ _ rfl).mp matched
  apply different
  apply (equal_iff _ _).mpr
  intro σ
  have opposed := (equal_iff _ _).mp eq.2 σ
  rw [seq_at,seq_at] at opposed
  exact (List.cons.inj (List.cons.inj (Form.list.inj opposed)).2).1

def marker (k : Kind) (front : List (Under a Γ)) (v : Under a Γ) : Under a Γ :=
  seq k (front ++ [unary "@rest" v])

def readReverse : List (Under a Γ) → Option (List (Under a Γ) × Under a Γ)
  | .op (.inl (.tuple 2)) (.cons (.op (.inl (.symbol "@rest")) .nil) (.cons x .nil))
      :: rest => some (rest.reverse,x)
  | _ => none

def openRest (k : Kind) (tree : Under a Γ) : Option (List (Under a Γ) × Under a Γ) := do
  let fields ← contents k tree
  readReverse fields.reverse

theorem open_marker (k : Kind) (front : List (Under a Γ)) (v : Under a Γ) :
    openRest k (marker k front v) = some (front,v) := by
  unfold openRest marker
  rw [contents_seq]
  change readReverse (front ++ [unary "@rest" v]).reverse = _
  rw [List.reverse_append]
  exact congrArg (fun xs => some (xs,v)) (List.reverse_reverse front)

def rebuild (k : Kind) (tree : Under a Γ) : Option (Under a Γ) := do
  let (front,t) ← openRest k tree
  splice k front t

theorem open_instantiate (σ : Assignment a.arity b.arity) (k : Kind)
    (front : List (Under a Γ)) (t : Under a Γ) :
    openRest k (instantiate σ (marker k front t)) =
      some (front.map (instantiate σ),instantiate σ t) := by
  unfold marker
  rw [seq_instantiate,List.map_append]
  exact open_marker _ _ _

theorem rebuild_after_assignment (σ : Assignment a.arity b.arity) (k : Kind)
    (front : List (Under a Γ)) (t : Under a Γ) {rest : List (Under b Γ)}
    (found : instantiate σ t = seq .clauses rest) :
    rebuild k (instantiate σ (marker k front t)) =
      some (seq k (front.map (instantiate σ) ++ rest)) := by
  unfold rebuild
  rw [open_instantiate,found]
  exact splice_clauses _ _ _

/-- A variable of one parameter, with the same declaration used by
the surface elaborator for `(@apply $cs x)`. -/
def slots := [(Key.free "cs",1)]
abbrev locals := frame slots

def request (v : Under locals Γ) : Under locals Γ :=
  .op (.inr (.mk ⟨0,by decide⟩)) (.cons v .nil)

def capture (xs : List (Under a [()])) : Assignment locals.arity a.arity
  | ⟨0,_⟩ => seq .clauses xs

def put (v : Under a Γ) : Sub (signature sig a.arity) [()] Γ :=
  argsToSub (S := signature sig a.arity) (Γ := Γ) (bs := [()]) (.cons v .nil)

/-- Opening the captured family at a new argument substitutes that
argument in each clause, using lifted substitution under any binders. -/
theorem reapply (xs : List (Under a [()])) (v : Under locals Γ) :
    instantiate (capture xs) (request v) =
      seq .clauses (xs.map (bind (put (instantiate (capture xs) v)))) :=
  seq_bind (put (instantiate (capture xs) v)) .clauses xs

/-- At the binder where it was captured the suffix is recovered
unchanged, with no weakening or extrusion of the formal parameter. -/
theorem recover (xs : List (Under a [()])) :
    instantiate (capture xs) (request (.var .zero)) = seq .clauses xs :=
  instantiate_generator (capture xs) ⟨0,by decide⟩

theorem beneath_binder (front : List (Under locals [()])) (xs : List (Under a [()])) :
    let σ := capture xs
    let pattern := marker .clauses front (request (.var .zero))
    let body := seq .clauses (front.map (instantiate σ) ++ xs)
    Matches .clauses (front.map (instantiate σ)) (instantiate σ (request (.var .zero))) body ∧
    rebuild .clauses (instantiate σ pattern) = some body := by
  dsimp only
  constructor
  · rw [matches_append _ _ _ _ _ rfl,recover]
    exact ⟨(action.equivalence _).refl _,(action.equivalence _).refl _⟩
  · exact rebuild_after_assignment _ _ _ _ (recover xs)

/-- A form has no occurrence of the newest variable outside a further
lambda. This necessary condition suffices to rule out extrusion of
an unguarded argument. -/
inductive NoExposedZero : Form → Prop where
  | sym (s) : NoExposedZero (.sym s)
  | literal (v) : NoExposedZero (.literal v)
  | bound (i) (pos : i ≠ 0) : NoExposedZero (.bound i)
  | lam (body) : NoExposedZero (.lam body)
  | quote {p} (ok : NoExposedZero p) : NoExposedZero (.quote p)
  | drop {p} (ok : NoExposedZero p) : NoExposedZero (.drop p)
  | list {xs} (ok : ∀ x ∈ xs, NoExposedZero x) : NoExposedZero (.list xs)

theorem NoExposedZero.quoted {p} (h : NoExposedZero p) : NoExposedZero (quoteForm p) := by
  cases p <;> try exact .quote h
  cases h with | drop ok => exact ok

theorem NoExposedZero.dropped {p} (h : NoExposedZero p) : NoExposedZero (dropForm p) := by
  cases p <;> try exact .drop h
  cases h with | quote ok => exact ok

mutual
  theorem weakened (a : Frame sig) {Γ : Ctx sig} {s : sig.Srt} :
      ∀ tree : Term (signature sig a.arity) Γ s,
        NoExposedZero (meaning (project (instantiate (point a) (weaken (t := ()) tree))))
    | .var w => .bound (1 + index w) (by omega)
    | .op (.inr (.mk _)) _ => .sym "unit"
    | .op (.inl (.symbol name)) _ => .sym name
    | .op (.inl (.literal v)) _ => .literal v
    | .op (.inl .lambda) (.cons _ _) => .lam _
    | .op (.inl (.test _)) (.cons _ (.cons _ _)) => .literal _
    | .op (.inl .quote) (.cons p _) => .quoted (weakened a p)
    | .op (.inl .drop) (.cons p _) => .dropped (weakened a p)
    | .op (.inl (.tuple n)) xs => .list (weakened_args a xs (by
        intro y member
        change y ∈ (List.replicate n ()).map (fun s => ([],s)) at member
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
        rfl))

  theorem weakened_args (a : Frame sig) {Γ : Ctx sig} {arities} :
      ∀ xs : Args (signature sig a.arity) arities Γ, (∀ ar ∈ arities, ar.1 = []) →
        ∀ x ∈ views compareValues (projectArgs (instantiateArgs (point a)
          (renameArgs (S := signature sig a.arity) (Δ := () :: Γ) (fun _ v => .succ v) xs))), NoExposedZero x
    | .nil, _, _, h => nomatch h
    | .cons (bs := []) t ts, plain, x, h =>
      (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ weakened a t)
        (weakened_args a ts (fun ar mem => plain ar (List.mem_cons_of_mem _ mem)) x)
    | .cons (bs := _ :: _) _ _, plain, _, _ => by
      have impossible := plain _ List.mem_cons_self
      contradiction
end

abbrev nullary := frame [(.free "cs",0)]

def unparameterized : Under nullary [()] := .op (.inr (.mk ⟨0,by decide⟩)) .nil

theorem no_parameter (σ : Assignment nullary.arity a.arity) :
    instantiate σ unparameterized = weaken (σ ⟨0,by decide⟩) := by
  let body : Under a [] := σ ⟨0,by decide⟩
  let ρ : Ren (signature sig a.arity) [] [()] := fun _ v => .succ v
  have move := rename_bind (fun _ w => .var w) ρ body
  erw [bind_id] at move
  change bind (argsToSub (S := signature sig a.arity) (bs := []) (Γ := [()]) .nil) body =
    rename ρ body
  rw [move]
  congr 1
  funext _ v
  nomatch v

/-- Under x, matching `(@rest $cs)` against a suffix `(take x)` would
let a local escape. This is impossible even up to cancellation. -/
theorem cannot_extrude (σ : Assignment nullary.arity a.arity) (front : List (Under a [()])) :
    ¬ Matches .clauses front (instantiate σ unparameterized)
      (seq .clauses (front ++ [unary "take" (.var .zero)])) := by
  intro matched
  have eq := (matches_append _ _ _ _ _ rfl).mp matched
  have same := (equal_iff _ _).mp eq.2 (point a)
  rw [no_parameter] at same
  have hidden : NoExposedZero (atPoint (point a) (weaken (t := ()) (σ ⟨0,by decide⟩))) :=
    weakened a _
  erw [same] at hidden
  change NoExposedZero (.list [.sym "clauses",.list [.sym "take",.bound 0]]) at hidden
  cases hidden with
  | list ok =>
    cases ok _ (List.mem_cons_of_mem _ List.mem_cons_self) with
    | list inside =>
      cases inside _ (List.mem_cons_of_mem _ List.mem_cons_self) with
      | bound _ pos => exact pos rfl

end Mettapedia.GSLT.Compilation.ProgramText.Scoped.ClauseSuffix
