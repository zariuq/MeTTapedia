module

public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.OSLF.Syntax.ContextualFamily
public import Mettapedia.GSLT.LanguageDef.InferenceChecker
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ContextualInference

/-!
# Raw patterns as terms of a binding signature

Authored judgments and rule schemas are written as raw patterns: locally nameless terms with de Bruijn
indices, constructor applications, binders of one or several variables, explicit substitution nodes and
collections. This module reads them as terms of a binding signature (`signature`), so that their binders
are native: a binder extends the object context of its body, and substitution is capture-avoiding
instantiation of the signature.

* **Two sorts**: a pattern, and the ordered list of a node's children (`Kind`). A constructor
  application has one child, the list of its arguments; so an application of any length is one operator
  and no term of the signature is junk.
* **Binders are canonical**: they carry no display names. A pattern whose binder has a display name has
  no reading here (`translate` returns nothing); canonical binder metadata is what the authored rule
  checker requires of schemas and of the arguments of their instances.
* **Reading and writing back** (`translate`, `untranslate`): a pattern is read in an object context, with a
  handler for its free names. Writing back forgets the object context and keeps only de Bruijn positions.
  Writing back after reading gives the pattern (`untranslate_translate`); reading back a term of object
  syntax gives the term (`translate_untranslate`), in a context of patterns.
* **Positions are all that writing back reads** (`untranslate_bind`): a substitution that sends each
  variable to a variable at the same position does not change what is written back.

OSLF's presentation of all patterns as a binding signature (`PatternPresentation`) has free names as
constants, collection rests, binder labels and operators indexed by their length. The signature here is the
object syntax of authored judgments instead: the authored rule checker admits only ground arguments with
canonical binders and no rests, and in a context of patterns the terms here are exactly those, so an assignment
of a schema's formals ranges over exactly the valid arguments. The substitution laws of `PatternPresentation`
are restated for this signature, reusing its pattern-level lemmas, in `SubstitutionReading`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RawPatterns

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (Operator)

/-- The two sorts of raw patterns: a pattern, and the ordered children of a node. -/
inductive Kind where
  | pattern
  | list
  deriving DecidableEq

/-- The operators of raw patterns. Binders carry no display names. -/
inductive Op : Kind → Type where
  | apply (label : String) : Op .pattern
  | lambda : Op .pattern
  | multiLambda (count : Nat) : Op .pattern
  | subst : Op .pattern
  | collection (kind : CollType) : Op .pattern
  | nil : Op .list
  | cons : Op .list

/-- **The binding signature of raw patterns.** A binder of `count` variables binds `count` patterns in
its body; an explicit substitution binds one pattern in its body and none in its replacement. -/
abbrev signature : Signature where
  Srt := Kind
  Op := Op
  arity
    | .apply _ => [([], .list)]
    | .lambda => [([.pattern], .pattern)]
    | .multiLambda count => [(List.replicate count .pattern, .pattern)]
    | .subst => [([.pattern], .pattern), ([], .pattern)]
    | .collection _ => [([], .list)]
    | .nil => []
    | .cons => [([], .pattern), ([], .list)]

/-- What a term of a sort writes back to: a pattern, or a list of patterns. -/
abbrev Written : Kind → Type
  | .pattern => Pattern
  | .list => List Pattern

/-- The de Bruijn position of a variable. -/
def varIndex {Γ : Ctx signature} {s : Kind} : Var Γ s → Nat
  | .zero => 0
  | .succ v => varIndex v + 1

/-- The pattern variable at a de Bruijn position, when there is one. -/
def varAt? : (Γ : Ctx signature) → Nat → Option (Var Γ .pattern)
  | [], _ => none
  | s :: _, 0 => match s with
    | .pattern => some .zero
    | .list => none
  | _ :: Γ, index + 1 => (varAt? Γ index).map .succ

@[simp] theorem varAt?_succ (s : Kind) (Γ : Ctx signature) (index : Nat) :
    varAt? (s :: Γ) (index + 1) = (varAt? Γ index).map .succ := rfl

theorem varAt?_varIndex : ∀ {Γ : Ctx signature} (v : Var Γ .pattern), varAt? Γ (varIndex v) = some v
  | _, .zero => rfl
  | _ :: _, .succ v => by
      rw [varIndex, varAt?_succ, varAt?_varIndex v, Option.map_some]

theorem varIndex_of_varAt? : ∀ {Γ : Ctx signature} {index : Nat} {v : Var Γ .pattern},
    varAt? Γ index = some v → varIndex v = index
  | [], _, _, found => by simp [varAt?] at found
  | .pattern :: _, 0, v, found => by
      simp only [varAt?, Option.some.injEq] at found
      subst found
      rfl
  | .list :: _, 0, _, found => by simp [varAt?] at found
  | _ :: _, index + 1, v, found => by
      rw [varAt?_succ, Option.map_eq_some_iff] at found
      obtain ⟨w, inner, rfl⟩ := found
      rw [varIndex, varIndex_of_varAt? inner]

theorem varAt?_lt : ∀ {Γ : Ctx signature} {index : Nat} {v : Var Γ .pattern},
    varAt? Γ index = some v → index < Γ.length
  | [], _, _, found => by simp [varAt?] at found
  | .pattern :: _, 0, _, _ => by simp
  | .list :: _, 0, _, found => by simp [varAt?] at found
  | _ :: _, index + 1, _, found => by
      rw [varAt?_succ, Option.map_eq_some_iff] at found
      obtain ⟨w, inner, rfl⟩ := found
      simpa using varAt?_lt inner

/-- A context of patterns: every variable a binder of raw patterns introduces is a pattern. -/
def Patterns (Γ : Ctx signature) : Prop := ∀ s ∈ Γ, s = Kind.pattern

theorem Patterns.cons {Γ : Ctx signature} (all : Patterns Γ) : Patterns (Kind.pattern :: Γ) := by
  intro s member
  rcases List.mem_cons.mp member with rfl | inside
  · rfl
  · exact all s inside

theorem Patterns.replicate_append {Γ : Ctx signature} (count : Nat) (all : Patterns Γ) :
    Patterns (List.replicate count Kind.pattern ++ Γ) := by
  intro s member
  rcases List.mem_append.mp member with inside | inside
  · exact (List.eq_of_mem_replicate inside)
  · exact all s inside

theorem Patterns.replicate (count : Nat) : Patterns (List.replicate count Kind.pattern) := by
  intro s member
  exact List.eq_of_mem_replicate member

theorem Patterns.no_list : ∀ {Γ : Ctx signature}, Patterns Γ → Var Γ .list → False
  | _ :: _, all, .zero => by cases all _ (List.mem_cons_self ..)
  | _ :: _, all, .succ v => Patterns.no_list (fun s inside => all s (List.mem_cons_of_mem _ inside)) v

theorem varAt?_isSome {Γ : Ctx signature} (all : Patterns Γ) :
    ∀ {index : Nat}, index < Γ.length → (varAt? Γ index).isSome := by
  induction Γ with
  | nil => intro index inside; simp at inside
  | cons s Γ ih =>
      intro index inside
      have rest : Patterns Γ := fun t member => all t (List.mem_cons_of_mem _ member)
      cases index with
      | zero =>
          obtain rfl : s = Kind.pattern := all s (List.mem_cons_self ..)
          rfl
      | succ index =>
          have later := ih rest (by simpa using inside)
          rw [varAt?_succ, Option.isSome_map]
          exact later

variable {V : Type} {decl : V → MetaArity signature}

/-! ## Reading and writing back -/

/-- The signature of raw patterns with the metavariables of a declaration family. -/
abbrev Sig (decl : V → MetaArity signature) : Signature := ContextualFamily.signature signature decl

mutual

/-- **Reading a raw pattern** in an object context. A free name is read by the handler; a binder with
a display name and a collection with a rest have no reading. -/
def translate (free : (Γ : Ctx signature) → String → Option (Term (Sig decl) Γ .pattern)) :
    (Γ : Ctx signature) → Pattern → Option (Term (Sig decl) Γ .pattern)
  | Γ, .bvar index => (varAt? Γ index).map .var
  | Γ, .fvar name => free Γ name
  | Γ, .apply label arguments =>
      (translateList free Γ arguments).map fun children =>
        .op (.inl (.apply label)) (.cons children .nil)
  | Γ, .lambda none body =>
      (translate free (.pattern :: Γ) body).map fun inside => .op (.inl .lambda) (.cons inside .nil)
  | _, .lambda (some _) _ => none
  | Γ, .multiLambda count [] body =>
      (translate free (List.replicate count .pattern ++ Γ) body).map fun inside =>
        .op (.inl (.multiLambda count)) (.cons inside .nil)
  | _, .multiLambda _ (_ :: _) _ => none
  | Γ, .subst body replacement =>
      (translate free (.pattern :: Γ) body).bind fun inside =>
        (translate free Γ replacement).map fun outside =>
          .op (.inl .subst) (.cons inside (.cons outside .nil))
  | Γ, .collection kind elements none =>
      (translateList free Γ elements).map fun children =>
        .op (.inl (.collection kind)) (.cons children .nil)
  | _, .collection _ _ (some _) => none

/-- Reading the children of a node. -/
def translateList (free : (Γ : Ctx signature) → String → Option (Term (Sig decl) Γ .pattern)) :
    (Γ : Ctx signature) → List Pattern → Option (Term (Sig decl) Γ .list)
  | _, [] => some (.op (.inl .nil) .nil)
  | Γ, pattern :: patterns =>
      (translate free Γ pattern).bind fun head =>
        (translateList free Γ patterns).map fun tail => .op (.inl .cons) (.cons head (.cons tail .nil))

end

/-- A variable written back: a pattern variable is its de Bruijn position. -/
def writeVar {Γ : Ctx signature} : (s : Kind) → Var Γ s → Written s
  | .pattern, v => .bvar (varIndex v)
  | .list, _ => []

theorem sizeOf_lt_cons {S : Signature} {binders : List S.Srt} {s : S.Srt}
    {arities : List (List S.Srt × S.Srt)} {Γ : Ctx S} (head : Term S (binders ++ Γ) s)
    (tail : Args S arities Γ) : sizeOf head < sizeOf (Args.cons head tail) := by
  have size := Args.cons.sizeOf_spec head tail
  omega

theorem sizeOf_lt_cons_cons {S : Signature} {first second : List S.Srt} {s t : S.Srt}
    {arities : List (List S.Srt × S.Srt)} {Γ : Ctx S} (head : Term S (first ++ Γ) s)
    (next : Term S (second ++ Γ) t) (tail : Args S arities Γ) :
    sizeOf next < sizeOf (Args.cons head (Args.cons next tail)) := by
  have outer := Args.cons.sizeOf_spec head (Args.cons next tail)
  have inner := Args.cons.sizeOf_spec next tail
  omega

mutual

/-- **Writing a term back** as a raw pattern: a variable becomes its de Bruijn position and a
metavariable is written by the handler. -/
def untranslate (written : (name : V) → Written (decl name).2) :
    {Γ : Ctx signature} → {s : Kind} → Term (Sig decl) Γ s → Written s
  | _, s, .var v => writeVar s v
  | _, _, .op (.inl operator) children => untranslateNode written operator children
  | _, _, .op (.inr (.mk name)) _ => written name
termination_by _ _ term => sizeOf term
decreasing_by simp_wf

/-- Writing back one node of raw-pattern syntax, given its children. -/
def untranslateNode (written : (name : V) → Written (decl name).2) :
    {Γ : Ctx signature} → {s : Kind} → (operator : Op s) →
      Args (Sig decl) (signature.arity operator) Γ → Written s
  | _, _, .apply label, .cons children .nil => .apply label (untranslate written children)
  | _, _, .lambda, .cons body .nil => .lambda none (untranslate written body)
  | _, _, .multiLambda count, .cons body .nil => .multiLambda count [] (untranslate written body)
  | _, _, .subst, .cons body (.cons replacement .nil) =>
      .subst (untranslate written body) (untranslate written replacement)
  | _, _, .collection kind, .cons children .nil => .collection kind (untranslate written children) none
  | _, _, .nil, .nil => []
  | _, _, .cons, .cons head (.cons tail .nil) => untranslate written head :: untranslate written tail
termination_by _ _ _ children => sizeOf children
decreasing_by all_goals (simp_wf; first | exact sizeOf_lt_cons _ _ | exact sizeOf_lt_cons_cons _ _ _)

end

/-! ## Writing back, node by node -/

section Equations

variable (written : (name : V) → Written (decl name).2) {Γ : Ctx signature}

@[simp] theorem untranslate_var (v : Var Γ .pattern) :
    untranslate written (Term.var v : Term (Sig decl) Γ .pattern) = .bvar (varIndex v) :=
  untranslate.eq_1 written Γ .pattern v

@[simp] theorem untranslate_apply (label : String) (children : Term (Sig decl) ([] ++ Γ) .list) :
    untranslate written (Term.op (.inl (Op.apply label)) (.cons children .nil) : Term (Sig decl) Γ .pattern) =
      .apply label (untranslate written children) :=
  (untranslate.eq_2 written Γ _ (Op.apply label) _).trans (untranslateNode.eq_1 written Γ label children)

@[simp] theorem untranslate_lambda (body : Term (Sig decl) ([.pattern] ++ Γ) .pattern) :
    untranslate written (Term.op (.inl Op.lambda) (.cons body .nil) : Term (Sig decl) Γ .pattern) =
      .lambda none (untranslate written body) :=
  (untranslate.eq_2 written Γ _ Op.lambda _).trans (untranslateNode.eq_2 written Γ body)

@[simp] theorem untranslate_multiLambda (count : Nat)
    (body : Term (Sig decl) (List.replicate count .pattern ++ Γ) .pattern) :
    untranslate written (Term.op (.inl (Op.multiLambda count)) (.cons body .nil) : Term (Sig decl) Γ .pattern) =
      .multiLambda count [] (untranslate written body) :=
  (untranslate.eq_2 written Γ _ (Op.multiLambda count) _).trans (untranslateNode.eq_3 written Γ count body)

@[simp] theorem untranslate_subst (body : Term (Sig decl) ([.pattern] ++ Γ) .pattern)
    (replacement : Term (Sig decl) ([] ++ Γ) .pattern) :
    untranslate written
        (Term.op (.inl Op.subst) (.cons body (.cons replacement .nil)) : Term (Sig decl) Γ .pattern) =
      .subst (untranslate written body) (untranslate written replacement) :=
  (untranslate.eq_2 written Γ _ Op.subst _).trans (untranslateNode.eq_4 written Γ body replacement)

@[simp] theorem untranslate_collection (kind : CollType) (children : Term (Sig decl) ([] ++ Γ) .list) :
    untranslate written
        (Term.op (.inl (Op.collection kind)) (.cons children .nil) : Term (Sig decl) Γ .pattern) =
      .collection kind (untranslate written children) none :=
  (untranslate.eq_2 written Γ _ (Op.collection kind) _).trans (untranslateNode.eq_5 written Γ kind children)

@[simp] theorem untranslate_nil :
    untranslate written (Term.op (.inl Op.nil) .nil : Term (Sig decl) Γ .list) = [] :=
  (untranslate.eq_2 written Γ _ Op.nil _).trans (untranslateNode.eq_6 written Γ)

@[simp] theorem untranslate_cons (head : Term (Sig decl) ([] ++ Γ) .pattern) (tail : Term (Sig decl) ([] ++ Γ) .list) :
    untranslate written (Term.op (.inl Op.cons) (.cons head (.cons tail .nil)) : Term (Sig decl) Γ .list) =
      untranslate written head :: untranslate written tail :=
  (untranslate.eq_2 written Γ _ Op.cons _).trans (untranslateNode.eq_7 written Γ head tail)

end Equations

/-! ## Writing back after reading -/

/-- Reading at a sort: a pattern, or the children of a node. -/
def translateAt (free : (Γ : Ctx signature) → String → Option (Term (Sig decl) Γ .pattern))
    (Γ : Ctx signature) : (s : Kind) → Written s → Option (Term (Sig decl) Γ s)
  | .pattern, pattern => translate free Γ pattern
  | .list, patterns => translateList free Γ patterns

variable (free : (Γ : Ctx signature) → String → Option (Term (Sig decl) Γ .pattern))
  (written : (name : V) → Written (decl name).2)

mutual

/-- **Writing back after reading gives the pattern**, when the handlers of free names are inverse. -/
theorem untranslate_translate
    (inverse : ∀ Γ name (term : Term (Sig decl) Γ .pattern), free Γ name = some term →
      untranslate written term = .fvar name) :
    ∀ {Γ : Ctx signature} {pattern : Pattern} {term : Term (Sig decl) Γ .pattern},
      translate free Γ pattern = some term → untranslate written term = pattern
  | Γ, .bvar index, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨v, found, rfl⟩ := read
      simp only [untranslate_var, varIndex_of_varAt? found]
  | Γ, .fvar name, term, read => inverse Γ name term read
  | Γ, .apply label arguments, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨children, inside, rfl⟩ := read
      rw [untranslate_apply written label children]
      rw [untranslateList_translateList inverse inside]
  | Γ, .lambda none body, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨inside, found, rfl⟩ := read
      rw [untranslate_lambda written inside, untranslate_translate inverse found]
  | Γ, .lambda (some _) _, term, read => by simp [translate] at read
  | Γ, .multiLambda count [] body, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨inside, found, rfl⟩ := read
      rw [untranslate_multiLambda written _ inside, untranslate_translate inverse found]
  | Γ, .multiLambda _ (_ :: _) _, term, read => by simp [translate] at read
  | Γ, .subst body replacement, term, read => by
      simp only [translate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨inside, foundBody, outside, foundReplacement, rfl⟩ := read
      rw [untranslate_subst written inside outside, untranslate_translate inverse foundBody,
        untranslate_translate inverse foundReplacement]
  | Γ, .collection kind elements none, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨children, inside, rfl⟩ := read
      rw [untranslate_collection written kind children, untranslateList_translateList inverse inside]
  | Γ, .collection _ _ (some _), term, read => by simp [translate] at read

theorem untranslateList_translateList
    (inverse : ∀ Γ name (term : Term (Sig decl) Γ .pattern), free Γ name = some term →
      untranslate written term = .fvar name) :
    ∀ {Γ : Ctx signature} {patterns : List Pattern} {term : Term (Sig decl) Γ .list},
      translateList free Γ patterns = some term → untranslate written term = patterns
  | Γ, [], term, read => by
      simp only [translateList, Option.some.injEq] at read
      subst read
      exact untranslate_nil written
  | Γ, pattern :: patterns, term, read => by
      simp only [translateList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨head, foundHead, tail, foundTail, rfl⟩ := read
      rw [untranslate_cons written head tail, untranslate_translate inverse foundHead,
        untranslateList_translateList inverse foundTail]

end

/-! ## Reading back after writing, for object syntax -/

/-- Object syntax: no metavariables. -/
abbrev objects : Empty → MetaArity signature := fun name => name.elim

/-- Object syntax reads no free name. -/
def noFree : (Γ : Ctx signature) → String → Option (Term (Sig objects) Γ .pattern) := fun _ _ => none

/-- Object syntax writes no metavariable. -/
def noWritten : (name : Empty) → Written (objects name).2 := fun name => name.elim

mutual

/-- **Reading back a written object term gives the term**, in a context of patterns. -/
theorem translateAt_untranslate : ∀ {Γ : Ctx signature} {s : Kind}, Patterns Γ →
    (term : Term (Sig objects) Γ s) → translateAt noFree Γ s (untranslate noWritten term) = some term
  | _, s, all, .var v => by
      cases s with
      | pattern =>
          rw [untranslate_var]
          show (varAt? _ (varIndex v)).map (Term.var (S := Sig objects)) = some (Term.var v)
          rw [varAt?_varIndex]
          rfl
      | list => exact (Patterns.no_list all v).elim
  | _, _, all, .op (.inl operator) children => by
      rw [untranslate.eq_2]
      exact translateAt_untranslateNode all operator children
  | _, _, _, .op (.inr (.mk name)) _ => name.elim
termination_by _ _ _ term => sizeOf term

theorem translateAt_untranslateNode : ∀ {Γ : Ctx signature} {s : Kind}, Patterns Γ →
    (operator : Op s) → (children : Args (Sig objects) (signature.arity operator) Γ) →
      translateAt noFree Γ s (untranslateNode noWritten operator children) = some (.op (.inl operator) children)
  | Γ, _, all, .apply label, .cons children .nil => by
      rw [untranslateNode.eq_1]
      have inner : translateList noFree Γ (untranslate noWritten children) = some children :=
        translateAt_untranslate (Γ := Γ) (s := .list) all children
      show (translateList noFree Γ (untranslate noWritten children)).map _ = _
      rw [inner]
      rfl
  | Γ, _, all, .lambda, .cons body .nil => by
      rw [untranslateNode.eq_2]
      have inner : translate noFree (.pattern :: Γ) (untranslate noWritten body) = some body :=
        translateAt_untranslate (Γ := .pattern :: Γ) (s := .pattern) all.cons body
      show (translate noFree (.pattern :: Γ) (untranslate noWritten body)).map _ = _
      rw [inner]
      rfl
  | Γ, _, all, .multiLambda count, .cons body .nil => by
      rw [untranslateNode.eq_3]
      have inner : translate noFree (List.replicate count .pattern ++ Γ) (untranslate noWritten body) =
          some body :=
        translateAt_untranslate (s := .pattern) (Patterns.replicate_append count all) body
      show (translate noFree (List.replicate count .pattern ++ Γ) (untranslate noWritten body)).map _ = _
      rw [inner]
      rfl
  | Γ, _, all, .subst, .cons body (.cons replacement .nil) => by
      rw [untranslateNode.eq_4]
      have inside : translate noFree (.pattern :: Γ) (untranslate noWritten body) = some body :=
        translateAt_untranslate (Γ := .pattern :: Γ) (s := .pattern) all.cons body
      have outside : translate noFree Γ (untranslate noWritten replacement) = some replacement :=
        translateAt_untranslate (Γ := Γ) (s := .pattern) all replacement
      show (translate noFree (.pattern :: Γ) (untranslate noWritten body)).bind
        (fun inside => (translate noFree Γ (untranslate noWritten replacement)).map _) = _
      rw [inside, outside]
      rfl
  | Γ, _, all, .collection kind, .cons children .nil => by
      rw [untranslateNode.eq_5]
      have inner : translateList noFree Γ (untranslate noWritten children) = some children :=
        translateAt_untranslate (Γ := Γ) (s := .list) all children
      show (translateList noFree Γ (untranslate noWritten children)).map _ = _
      rw [inner]
      rfl
  | Γ, _, _, .nil, .nil => by
      rw [untranslateNode.eq_6]
      rfl
  | Γ, _, all, .cons, .cons head (.cons tail .nil) => by
      rw [untranslateNode.eq_7]
      have first : translate noFree Γ (untranslate noWritten head) = some head :=
        translateAt_untranslate (Γ := Γ) (s := .pattern) all head
      have rest : translateList noFree Γ (untranslate noWritten tail) = some tail :=
        translateAt_untranslate (Γ := Γ) (s := .list) all tail
      show (translate noFree Γ (untranslate noWritten head)).bind
        (fun head => (translateList noFree Γ (untranslate noWritten tail)).map _) = _
      rw [first, rest]
      rfl
termination_by _ _ _ _ children => sizeOf children
decreasing_by all_goals first | exact sizeOf_lt_cons _ _ | exact sizeOf_lt_cons_cons _ _ _

end

/-! ## Positions are all that writing back reads -/

/-- A substitution that sends each variable to a variable at the same de Bruijn position. -/
def Positional {Δ Γ : Ctx signature} (ρ : Sub (Sig decl) Δ Γ) : Prop :=
  ∀ (s : Kind) (v : Var Δ s), ∃ w : Var Γ s, ρ s v = .var w ∧ varIndex w = varIndex v

theorem Positional.lift {Δ Γ : Ctx signature} {ρ : Sub (Sig decl) Δ Γ} (positional : Positional ρ) :
    ∀ binders : List Kind, Positional (liftSub ρ binders)
  | [] => positional
  | _ :: binders => by
      intro s v
      cases v with
      | zero => exact ⟨.zero, rfl, rfl⟩
      | succ v =>
          obtain ⟨w, same, index⟩ := Positional.lift positional binders s v
          refine ⟨.succ w, ?_, ?_⟩
          · change weaken (liftSub ρ binders s v) = _
            rw [same]
            rfl
          · simp only [varIndex, index]

mutual

/-- **Writing back reads only positions**: a positional substitution does not change it. -/
theorem untranslate_bind : ∀ {Δ Γ : Ctx signature} {s : Kind} (ρ : Sub (Sig decl) Δ Γ), Positional ρ →
    (term : Term (Sig decl) Δ s) → untranslate written (bind ρ term) = untranslate written term
  | _, _, s, ρ, positional, .var v => by
      obtain ⟨w, same, index⟩ := positional s v
      change untranslate written (ρ s v) = _
      rw [same, untranslate.eq_1, untranslate.eq_1]
      cases s with
      | pattern => exact congrArg Pattern.bvar index
      | list => rfl
  | _, _, _, ρ, positional, .op (.inl operator) children => by
      change untranslate written (Term.op (.inl operator) (bindArgs ρ children)) = _
      rw [untranslate.eq_2, untranslate.eq_2]
      exact untranslateNode_bindArgs ρ positional operator children
  | _, _, _, ρ, _, .op (.inr (.mk name)) children => by
      change untranslate written (Term.op (.inr (.mk name)) (bindArgs ρ children)) = _
      rw [untranslate.eq_3, untranslate.eq_3]
termination_by _ _ _ _ _ term => sizeOf term
decreasing_by simp_wf

theorem untranslateNode_bindArgs : ∀ {Δ Γ : Ctx signature} {s : Kind} (ρ : Sub (Sig decl) Δ Γ), Positional ρ →
    (operator : Op s) → (children : Args (Sig decl) (signature.arity operator) Δ) →
      untranslateNode written operator (bindArgs ρ children) = untranslateNode written operator children
  | _, _, _, ρ, positional, .apply label, .cons children .nil => by
      change untranslateNode written (.apply label) (.cons (bind (liftSub ρ []) children) .nil) = _
      rw [untranslateNode.eq_1, untranslateNode.eq_1,
        untranslate_bind (liftSub ρ []) (positional.lift []) children]
  | _, _, _, ρ, positional, .lambda, .cons body .nil => by
      change untranslateNode written .lambda (.cons (bind (liftSub ρ [.pattern]) body) .nil) = _
      rw [untranslateNode.eq_2, untranslateNode.eq_2,
        untranslate_bind (liftSub ρ [.pattern]) (positional.lift [.pattern]) body]
  | _, _, _, ρ, positional, .multiLambda count, .cons body .nil => by
      change untranslateNode written (.multiLambda count)
        (.cons (bind (liftSub ρ (List.replicate count .pattern)) body) .nil) = _
      rw [untranslateNode.eq_3, untranslateNode.eq_3,
        untranslate_bind (liftSub ρ (List.replicate count .pattern))
          (positional.lift (List.replicate count .pattern)) body]
  | _, _, _, ρ, positional, .subst, .cons body (.cons replacement .nil) => by
      change untranslateNode written .subst
        (.cons (bind (liftSub ρ [.pattern]) body) (.cons (bind (liftSub ρ []) replacement) .nil)) = _
      rw [untranslateNode.eq_4, untranslateNode.eq_4,
        untranslate_bind (liftSub ρ [.pattern]) (positional.lift [.pattern]) body,
        untranslate_bind (liftSub ρ []) (positional.lift []) replacement]
  | _, _, _, ρ, positional, .collection kind, .cons children .nil => by
      change untranslateNode written (.collection kind) (.cons (bind (liftSub ρ []) children) .nil) = _
      rw [untranslateNode.eq_5, untranslateNode.eq_5,
        untranslate_bind (liftSub ρ []) (positional.lift []) children]
  | _, _, _, _, _, .nil, .nil => by
      change untranslateNode written .nil .nil = _
      rw [untranslateNode.eq_6, untranslateNode.eq_6]
  | _, _, _, ρ, positional, .cons, .cons head (.cons tail .nil) => by
      change untranslateNode written .cons
        (.cons (bind (liftSub ρ []) head) (.cons (bind (liftSub ρ []) tail) .nil)) = _
      rw [untranslateNode.eq_7, untranslateNode.eq_7,
        untranslate_bind (liftSub ρ []) (positional.lift []) head,
        untranslate_bind (liftSub ρ []) (positional.lift []) tail]
termination_by _ _ _ _ _ _ children => sizeOf children
decreasing_by all_goals (simp_wf; first | exact sizeOf_lt_cons _ _ | exact sizeOf_lt_cons_cons _ _ _)

end

/-! ## What reads as object syntax: the ground patterns with canonical binders -/

mutual

/-- **A pattern that reads as object syntax is ground** at the depth of the context, with canonical
binder metadata. -/
theorem ground_of_translate : ∀ {Γ : Ctx signature} {pattern : Pattern} {term : Term (Sig objects) Γ .pattern},
    translate noFree Γ pattern = some term →
      pattern.isGroundAt Γ.length = true ∧ pattern.hasCanonicalBinderMetadata = true
  | Γ, .bvar index, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨v, found, _⟩ := read
      simp [Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, varAt?_lt found]
  | Γ, .fvar name, term, read => by simp [translate, noFree] at read
  | Γ, .apply label arguments, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨children, inside, _⟩ := read
      obtain ⟨ground, canonical⟩ := groundList_of_translateList inside
      simp [Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, ground, canonical]
  | Γ, .lambda none body, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨inside, found, _⟩ := read
      obtain ⟨ground, canonical⟩ := ground_of_translate found
      simp only [List.length_cons] at ground
      simp [Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, ground, canonical]
  | Γ, .lambda (some _) _, term, read => by simp [translate] at read
  | Γ, .multiLambda count [] body, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨inside, found, _⟩ := read
      obtain ⟨ground, canonical⟩ := ground_of_translate found
      simp only [List.length_append, List.length_replicate] at ground
      rw [Nat.add_comm] at ground
      simp [Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, ground, canonical]
  | Γ, .multiLambda _ (_ :: _) _, term, read => by simp [translate] at read
  | Γ, .subst body replacement, term, read => by
      simp only [translate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨inside, foundBody, outside, foundReplacement, _⟩ := read
      obtain ⟨groundBody, canonicalBody⟩ := ground_of_translate foundBody
      obtain ⟨groundReplacement, canonicalReplacement⟩ := ground_of_translate foundReplacement
      simp only [List.length_cons] at groundBody
      simp [Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, groundBody, canonicalBody,
        groundReplacement, canonicalReplacement]
  | Γ, .collection kind elements none, term, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨children, inside, _⟩ := read
      obtain ⟨ground, canonical⟩ := groundList_of_translateList inside
      simp [Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, ground, canonical]
  | Γ, .collection _ _ (some _), term, read => by simp [translate] at read

theorem groundList_of_translateList : ∀ {Γ : Ctx signature} {patterns : List Pattern}
    {term : Term (Sig objects) Γ .list}, translateList noFree Γ patterns = some term →
      Pattern.isGroundListAt Γ.length patterns = true ∧ Pattern.hasCanonicalBinderMetadataList patterns = true
  | Γ, [], term, read => by simp [Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadataList]
  | Γ, pattern :: patterns, term, read => by
      simp only [translateList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨head, foundHead, tail, foundTail, _⟩ := read
      obtain ⟨groundHead, canonicalHead⟩ := ground_of_translate foundHead
      obtain ⟨groundTail, canonicalTail⟩ := groundList_of_translateList foundTail
      simp [Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadataList, groundHead, canonicalHead,
        groundTail, canonicalTail]

end

mutual

/-- **A ground pattern with canonical binders reads as object syntax** in any context of patterns of its
depth. -/
theorem translate_of_ground : ∀ {Γ : Ctx signature} {pattern : Pattern}, Patterns Γ →
    pattern.isGroundAt Γ.length = true → pattern.hasCanonicalBinderMetadata = true →
      ∃ term, translate noFree Γ pattern = some term
  | Γ, .bvar index, all, ground, _ => by
      simp only [Pattern.isGroundAt, decide_eq_true_eq] at ground
      obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp (varAt?_isSome all ground)
      exact ⟨.var v, by simp [translate, found]⟩
  | Γ, .fvar name, _, ground, _ => by simp [Pattern.isGroundAt] at ground
  | Γ, .apply label arguments, all, ground, canonical => by
      simp only [Pattern.isGroundAt] at ground
      simp only [Pattern.hasCanonicalBinderMetadata] at canonical
      obtain ⟨children, inside⟩ := translateList_of_ground all ground canonical
      exact ⟨.op (.inl (.apply label)) (.cons children .nil), by simp [translate, inside]⟩
  | Γ, .lambda binder body, all, ground, canonical => by
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
      obtain ⟨rfl, canonicalBody⟩ := canonical
      simp only [Pattern.isGroundAt] at ground
      obtain ⟨inside, found⟩ := translate_of_ground (Γ := .pattern :: Γ) all.cons ground canonicalBody
      exact ⟨.op (.inl .lambda) (.cons inside .nil), by simp [translate, found]⟩
  | Γ, .multiLambda count binders body, all, ground, canonical => by
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
      obtain ⟨rfl, canonicalBody⟩ := canonical
      simp only [Pattern.isGroundAt] at ground
      have depth : (List.replicate count Kind.pattern ++ Γ).length = Γ.length + count := by
        simp [Nat.add_comm]
      obtain ⟨inside, found⟩ := translate_of_ground (Patterns.replicate_append count all)
        (depth ▸ ground) canonicalBody
      exact ⟨.op (.inl (.multiLambda count)) (.cons inside .nil), by simp [translate, found]⟩
  | Γ, .subst body replacement, all, ground, canonical => by
      simp only [Pattern.isGroundAt, Bool.and_eq_true] at ground
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
      obtain ⟨inside, foundBody⟩ := translate_of_ground (Γ := .pattern :: Γ) all.cons ground.1 canonical.1
      obtain ⟨outside, foundReplacement⟩ := translate_of_ground all ground.2 canonical.2
      exact ⟨.op (.inl .subst) (.cons inside (.cons outside .nil)),
        by simp [translate, foundBody, foundReplacement]⟩
  | Γ, .collection kind elements rest, all, ground, canonical => by
      simp only [Pattern.isGroundAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at ground
      obtain ⟨groundElements, rfl⟩ := ground
      simp only [Pattern.hasCanonicalBinderMetadata] at canonical
      obtain ⟨children, inside⟩ := translateList_of_ground all groundElements canonical
      exact ⟨.op (.inl (.collection kind)) (.cons children .nil), by simp [translate, inside]⟩

theorem translateList_of_ground : ∀ {Γ : Ctx signature} {patterns : List Pattern}, Patterns Γ →
    Pattern.isGroundListAt Γ.length patterns = true → Pattern.hasCanonicalBinderMetadataList patterns = true →
      ∃ term, translateList noFree Γ patterns = some term
  | Γ, [], _, _, _ => ⟨_, rfl⟩
  | Γ, pattern :: patterns, all, ground, canonical => by
      simp only [Pattern.isGroundListAt, Bool.and_eq_true] at ground
      simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
      obtain ⟨head, foundHead⟩ := translate_of_ground all ground.1 canonical.1
      obtain ⟨tail, foundTail⟩ := translateList_of_ground all ground.2 canonical.2
      exact ⟨.op (.inl .cons) (.cons head (.cons tail .nil)), by simp [translateList, foundHead, foundTail]⟩

end

/-! ## Rule schemas as contextual inferences

An authored rule schema declares its formals: names with the exact binder depth of their occurrences.
Read in the binding signature of raw patterns, a formal is a metavariable whose parameters are the
patterns bound above its occurrences (`formalArity`), and an occurrence is that metavariable applied to
those variables, innermost first (`schemaFree`). A judgment is a closed pattern (`asJudgment`). A rule
schema, with the solution of its side conditions substituted (`SideConditions`), is then an ordered inference
over these judgments (`Extensions.elaborate`). -/

section RuleSchemas

open Mettapedia.OSLF.MeTTaIL.Syntax (RuleSchema)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.LanguageDef.InferenceChecker

/-- A formal of a rule schema: a name declared at an exact binder depth. -/
abbrev Formal (formals : List (String × Nat)) : Type := {formal : String × Nat // formal ∈ formals}

/-- **The arity of a formal**: its parameters are the patterns bound above its occurrences. -/
abbrev formalArity (formals : List (String × Nat)) : Formal formals → MetaArity signature :=
  fun formal => (List.replicate formal.1.2 .pattern, .pattern)

/-- The frame of a rule schema's formals. -/
abbrev formalFrame (formals : List (String × Nat)) : Frame signature := ⟨Formal formals, formalArity formals⟩

/-- The frame of object syntax: no metavariables. -/
abbrev objectFrame : Frame signature := ⟨Empty, objects⟩

/-- The variables of a context of patterns, innermost first: the arguments of a metavariable whose
parameters are the whole context. -/
def selfVars? {decl : V → MetaArity signature} : (Γ : Ctx signature) →
    Option (Args (Sig decl) ((List.replicate Γ.length Kind.pattern).map (fun s => ([], s))) Γ)
  | [] => some .nil
  | .pattern :: Γ => (selfVars? Γ).map fun rest =>
      .cons (Term.var Var.zero : Term (Sig decl) ([] ++ (Kind.pattern :: Γ)) .pattern)
        (renameArgs (fun _ v => .succ v) rest)
  | .list :: _ => none

/-- **Reading a schema**: a free name declared at the depth of its occurrence is that formal, applied to
the variables bound above the occurrence. Any other free name has no reading. -/
def schemaFree (formals : List (String × Nat)) :
    (Γ : Ctx signature) → String → Option (Term (Sig (formalArity formals)) Γ .pattern) :=
  fun Γ name =>
    if inside : (name, Γ.length) ∈ formals then
      (selfVars? Γ).map fun arguments => .op (.inr (.mk ⟨(name, Γ.length), inside⟩)) arguments
    else none

/-- Writing a formal back: its name. -/
def schemaWritten (formals : List (String × Nat)) :
    (formal : Formal formals) → Written (formalArity formals formal).2 :=
  fun formal => .fvar formal.1.1

/-- The one judgment head: its one argument is the whole judgment, a closed pattern. -/
abbrev judgmentArity : Unit → List (Ctx signature × Kind) := fun _ => [([], .pattern)]

/-- A closed pattern as a judgment. -/
def asJudgment {F : Frame signature} (term : Term (Sig F.arity) [] .pattern) : Judgment judgmentArity F :=
  ⟨(), [], .cons term .nil⟩

/-- The written pattern of a judgment. -/
def writeJudgment {F : Frame signature} (written : (name : F.Names) → Written (F.arity name).2) :
    Judgment judgmentArity F → Pattern
  | ⟨_, _, .cons term .nil⟩ => untranslate written term

/-- Reading the premises of a schema, in order. -/
def readPremises (formals : List (String × Nat)) :
    List Pattern → Option (List (Judgment judgmentArity (formalFrame formals)))
  | [] => some []
  | premise :: premises =>
      (translate (schemaFree formals) [] premise).bind fun term =>
        (readPremises formals premises).map fun judgments => asJudgment term :: judgments

/-- A ground judgment pattern read as an object judgment. -/
def objectJudgment? (pattern : Pattern) : Option (Judgment judgmentArity objectFrame) :=
  (translate noFree [] pattern).map asJudgment

/-! ### The variables of a context -/

theorem selfVars?_isSome {decl : V → MetaArity signature} : ∀ {Γ : Ctx signature}, Patterns Γ →
    (selfVars? (decl := decl) Γ).isSome
  | [], _ => rfl
  | s :: Γ, all => by
      obtain rfl : s = Kind.pattern := all s (List.mem_cons_self ..)
      have rest : Patterns Γ := fun t member => all t (List.mem_cons_of_mem _ member)
      simp only [selfVars?, Option.isSome_map]
      exact selfVars?_isSome rest

/-- Instantiation fixes the variables of a context. -/
theorem instantiateArgs_selfVars? {V W : Type} {source : V → MetaArity signature}
    {target : W → MetaArity signature} (τ : Assignment source target) :
    ∀ {Γ : Ctx signature} {first second},
      selfVars? (decl := source) Γ = some first → selfVars? (decl := target) Γ = some second →
        ContextualFamily.instantiateArgs τ first = second
  | [], first, second, one, two => by
      simp only [selfVars?, Option.some.injEq] at one two
      subst one two
      rfl
  | .pattern :: Γ, first, second, one, two => by
      simp only [selfVars?, Option.map_eq_some_iff] at one two
      obtain ⟨restOne, foundOne, rfl⟩ := one
      obtain ⟨restTwo, foundTwo, rfl⟩ := two
      simp only [ContextualFamily.instantiateArgs, ContextualFamily.instantiate,
        ContextualFamily.instantiateArgs_renameArgs, instantiateArgs_selfVars? τ foundOne foundTwo]
  | .list :: _, _, _, one, _ => by simp [selfVars?] at one

/-- The variables of a context, read as a substitution, are positional. -/
theorem positional_selfVars? {decl : V → MetaArity signature} :
    ∀ {Γ : Ctx signature} {arguments}, selfVars? (decl := decl) Γ = some arguments → Positional (argsToSub arguments)
  | [], arguments, found => by
      intro s v
      exact nomatch v
  | .pattern :: Γ, arguments, found => by
      simp only [selfVars?, Option.map_eq_some_iff] at found
      obtain ⟨rest, inner, rfl⟩ := found
      intro s v
      cases v with
      | zero => exact ⟨.zero, rfl, rfl⟩
      | succ v =>
          obtain ⟨w, same, index⟩ := positional_selfVars? inner s v
          refine ⟨.succ w, ?_, ?_⟩
          · change argsToSub (renameArgs (fun _ v => Var.succ v) rest) s v = _
            rw [argsToSub_renameArgs, same]
            rfl
          · simp only [varIndex, index]
  | .list :: _, _, found => by simp [selfVars?] at found

/-! ### Lookups of formals -/

theorem lookup_map (formals : List (String × Nat)) (entry : String × Nat → Pattern) {name : String}
    {depth : Nat} (inside : (name, depth) ∈ formals) :
    lookupArgumentAt? formals (formals.map entry) name depth = some (entry (name, depth)) := by
  induction formals with
  | nil => cases inside
  | cons formal formals ih =>
      simp only [List.map_cons, lookupArgumentAt?]
      split
      · rename_i same
        rw [same]
      · rename_i different
        rcases List.mem_cons.mp inside with same | later
        · exact absurd same.symm different
        · exact ih later

theorem lookup_eq_none {formals : List (String × Nat)} {arguments : List Pattern} {name : String}
    {depth : Nat} (outside : (name, depth) ∉ formals) : lookupArgumentAt? formals arguments name depth = none := by
  induction formals generalizing arguments with
  | nil => cases arguments <;> rfl
  | cons formal formals ih =>
      cases arguments with
      | nil => rfl
      | cons argument arguments =>
          simp only [lookupArgumentAt?]
          split
          · rename_i same
            exact absurd (same ▸ List.mem_cons_self ..) outside
          · exact ih (fun inside => outside (List.mem_cons_of_mem _ inside))

theorem lookup_isSome {formals : List (String × Nat)} {arguments : List Pattern}
    (lengths : formals.length = arguments.length) {name : String} {depth : Nat}
    (inside : (name, depth) ∈ formals) : (lookupArgumentAt? formals arguments name depth).isSome := by
  induction formals generalizing arguments with
  | nil => cases inside
  | cons formal formals ih =>
      cases arguments with
      | nil => simp at lengths
      | cons argument arguments =>
          simp only [lookupArgumentAt?]
          split
          · rfl
          · rename_i different
            rcases List.mem_cons.mp inside with same | later
            · exact absurd same.symm different
            · exact ih (by simpa using lengths) later

/-- **The arguments an assignment of the formals gives**, in the formals' order: each written back. -/
def argumentsOf (formals : List (String × Nat)) (τ : Assignment (formalArity formals) objects) :
    List Pattern :=
  formals.map fun formal => if inside : formal ∈ formals then untranslate noWritten (τ ⟨formal, inside⟩) else .bvar 0

theorem lookup_argumentsOf (formals : List (String × Nat)) (τ : Assignment (formalArity formals) objects)
    {name : String} {depth : Nat} (inside : (name, depth) ∈ formals) :
    lookupArgumentAt? formals (argumentsOf formals τ) name depth =
      some (untranslate noWritten (τ ⟨(name, depth), inside⟩)) := by
  unfold argumentsOf
  rw [lookup_map formals _ inside]
  simp [inside]

/-! ### Contextual instances are authored instances -/

/-- **The free-name case of writing back**, for a reading of free names, an assignment and a list of
arguments: each free name the reading reads, once instantiated and written back, is an authored instance
of that name at those arguments. -/
def WritesNames {decl : V → MetaArity signature} (formals : List (String × Nat))
    (free : (Γ : Ctx signature) → String → Option (Term (Sig decl) Γ .pattern))
    (τ : Assignment decl objects) (arguments : List Pattern) : Prop :=
  ∀ {Γ : Ctx signature} {name : String} {term : Term (Sig decl) Γ .pattern}, Patterns Γ →
    free Γ name = some term →
      InstantiatesAt formals arguments Γ.length (.fvar name)
        (untranslate noWritten (ContextualFamily.instantiate τ term))

mutual

/-- **Writing back a contextual instance of a read schema gives an authored instance**, for any reading of
free names whose free-name case does (`WritesNames`). -/
theorem instantiatesAt_written_of {decl : V → MetaArity signature} (formals : List (String × Nat))
    {free : (Γ : Ctx signature) → String → Option (Term (Sig decl) Γ .pattern)}
    (τ : Assignment decl objects) {arguments : List Pattern} (writes : WritesNames formals free τ arguments) :
    ∀ {Γ : Ctx signature} {schema : Pattern} {term : Term (Sig decl) Γ .pattern},
      Patterns Γ → translate free Γ schema = some term →
        InstantiatesAt formals arguments Γ.length schema
          (untranslate noWritten (ContextualFamily.instantiate τ term))
  | Γ, .bvar index, term, _, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨v, found, rfl⟩ := read
      simp only [ContextualFamily.instantiate]
      rw [untranslate_var, varIndex_of_varAt? found]
      exact .bvar _ _
  | Γ, .fvar name, term, all, read => by
      simp only [translate] at read
      exact writes all read
  | Γ, .apply label arguments, term, all, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨children, inside, rfl⟩ := read
      simp only [ContextualFamily.instantiate, ContextualFamily.instantiateArgs]
      rw [untranslate_apply]
      exact .apply (instantiatesListAt_written_of formals τ writes all inside)
  | Γ, .lambda none body, term, all, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨inside, found, rfl⟩ := read
      simp only [ContextualFamily.instantiate, ContextualFamily.instantiateArgs]
      rw [untranslate_lambda]
      exact .lambda (instantiatesAt_written_of formals τ writes all.cons found)
  | Γ, .lambda (some _) _, term, _, read => by simp [translate] at read
  | Γ, .multiLambda count [] body, term, all, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨inside, found, rfl⟩ := read
      simp only [ContextualFamily.instantiate, ContextualFamily.instantiateArgs]
      rw [untranslate_multiLambda]
      have inner := instantiatesAt_written_of formals τ writes (Patterns.replicate_append count all) found
      rw [List.length_append, List.length_replicate, Nat.add_comm] at inner
      exact .multiLambda inner
  | Γ, .multiLambda _ (_ :: _) _, term, _, read => by simp [translate] at read
  | Γ, .subst body replacement, term, all, read => by
      simp only [translate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨inside, foundBody, outside, foundReplacement, rfl⟩ := read
      simp only [ContextualFamily.instantiate, ContextualFamily.instantiateArgs]
      rw [untranslate_subst]
      exact .subst (instantiatesAt_written_of formals τ writes all.cons foundBody)
        (instantiatesAt_written_of formals τ writes all foundReplacement)
  | Γ, .collection kind elements none, term, all, read => by
      simp only [translate, Option.map_eq_some_iff] at read
      obtain ⟨children, inside, rfl⟩ := read
      simp only [ContextualFamily.instantiate, ContextualFamily.instantiateArgs]
      rw [untranslate_collection]
      exact .collection (instantiatesListAt_written_of formals τ writes all inside)
  | Γ, .collection _ _ (some _), term, _, read => by simp [translate] at read

theorem instantiatesListAt_written_of {decl : V → MetaArity signature} (formals : List (String × Nat))
    {free : (Γ : Ctx signature) → String → Option (Term (Sig decl) Γ .pattern)}
    (τ : Assignment decl objects) {arguments : List Pattern} (writes : WritesNames formals free τ arguments) :
    ∀ {Γ : Ctx signature} {schemas : List Pattern} {term : Term (Sig decl) Γ .list},
      Patterns Γ → translateList free Γ schemas = some term →
        InstantiatesListAt formals arguments Γ.length schemas
          (untranslate noWritten (ContextualFamily.instantiate τ term))
  | Γ, [], term, _, read => by
      simp only [translateList, Option.some.injEq] at read
      subst read
      simp only [ContextualFamily.instantiate, ContextualFamily.instantiateArgs]
      rw [untranslate_nil]
      exact .nil _
  | Γ, schema :: schemas, term, all, read => by
      simp only [translateList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨head, foundHead, tail, foundTail, rfl⟩ := read
      simp only [ContextualFamily.instantiate, ContextualFamily.instantiateArgs]
      rw [untranslate_cons]
      exact .cons (instantiatesAt_written_of formals τ writes all foundHead)
        (instantiatesListAt_written_of formals τ writes all foundTail)

end

/-- **A schema's own formals write their arguments**: a formal read at its depth, instantiated and written
back, is the argument the assignment gives it. -/
theorem schemaFree_writesNames (formals : List (String × Nat)) (τ : Assignment (formalArity formals) objects) :
    WritesNames formals (schemaFree formals) τ (argumentsOf formals τ) := by
  intro Γ name term all read
  simp only [schemaFree] at read
  split at read
  · rename_i inside
    simp only [Option.map_eq_some_iff] at read
    obtain ⟨arguments, found, rfl⟩ := read
    obtain ⟨objectArguments, objectFound⟩ :=
      Option.isSome_iff_exists.mp (selfVars?_isSome (decl := objects) all)
    simp only [ContextualFamily.instantiate]
    rw [instantiateArgs_selfVars? τ found objectFound,
      untranslate_bind noWritten _ (positional_selfVars? objectFound)]
    exact .fvar (lookup_argumentsOf formals τ inside)
  · cases read

/-- **Writing back a contextual instance of a read schema gives an authored instance**: at the arguments an
assignment of the formals gives, the schema instantiates to the written-back instance. -/
theorem instantiatesAt_written (formals : List (String × Nat)) (τ : Assignment (formalArity formals) objects)
    {Γ : Ctx signature} {schema : Pattern} {term : Term (Sig (formalArity formals)) Γ .pattern}
    (all : Patterns Γ) (read : translate (schemaFree formals) Γ schema = some term) :
    InstantiatesAt formals (argumentsOf formals τ) Γ.length schema
      (untranslate noWritten (ContextualFamily.instantiate τ term)) :=
  instantiatesAt_written_of formals τ (schemaFree_writesNames formals τ) all read

theorem instantiatesListAt_written (formals : List (String × Nat)) (τ : Assignment (formalArity formals) objects)
    {Γ : Ctx signature} {schemas : List Pattern} {term : Term (Sig (formalArity formals)) Γ .list}
    (all : Patterns Γ) (read : translateList (schemaFree formals) Γ schemas = some term) :
    InstantiatesListAt formals (argumentsOf formals τ) Γ.length schemas
      (untranslate noWritten (ContextualFamily.instantiate τ term)) :=
  instantiatesListAt_written_of formals τ (schemaFree_writesNames formals τ) all read

/-! ### Authored instances are contextual instances -/

/-- A closed object pattern, used only where an assignment has nothing to read. -/
def defaultObject (Γ : Ctx signature) : Term (Sig objects) Γ .pattern :=
  .op (.inl (.apply "")) (.cons (.op (.inl .nil) .nil) .nil)

/-- **The assignment that arguments give**: each formal is assigned the reading of its argument. -/
def assignmentOf (formals : List (String × Nat)) (arguments : List Pattern) :
    Assignment (formalArity formals) objects :=
  fun formal =>
    match (lookupArgumentAt? formals arguments formal.1.1 formal.1.2).bind
        (translate noFree (List.replicate formal.1.2 .pattern)) with
    | some term => term
    | none => defaultObject _

/-- Valid arguments are read back from the assignment they give, formal by formal. -/
theorem lookup_argumentsOf_assignmentOf (formals : List (String × Nat)) {arguments : List Pattern}
    (valid : argumentsValidAt formals arguments = true) (name : String) (depth : Nat) :
    lookupArgumentAt? formals (argumentsOf formals (assignmentOf formals arguments)) name depth =
      lookupArgumentAt? formals arguments name depth := by
  by_cases inside : (name, depth) ∈ formals
  · rw [lookup_argumentsOf formals _ inside]
    obtain ⟨argument, found⟩ := Option.isSome_iff_exists.mp
      (lookup_isSome (argumentsValidAt_length valid) inside)
    obtain ⟨ground, canonical⟩ := argument_valid_of_lookup valid found
    obtain ⟨term, read⟩ := translate_of_ground (Γ := List.replicate depth Kind.pattern)
      (Patterns.replicate depth) (by simpa using ground) canonical
    have assigned : assignmentOf formals arguments ⟨(name, depth), inside⟩ = term := by
      unfold assignmentOf
      simp only [found, Option.bind_some, read]
    rw [assigned, found, untranslate_translate noFree noWritten (fun _ _ _ none => by cases none) read]
  · rw [lookup_eq_none inside, lookup_eq_none inside]

mutual

/-- Instantiation reads its arguments only through lookups. -/
theorem instantiatesAt_congr {formals : List (String × Nat)} {first second : List Pattern}
    (agree : ∀ name depth, lookupArgumentAt? formals first name depth = lookupArgumentAt? formals second name depth) :
    ∀ {depth : Nat} {schema result : Pattern},
      InstantiatesAt formals first depth schema result → InstantiatesAt formals second depth schema result
  | _, _, _, .bvar depth index => .bvar depth index
  | _, _, _, .fvar lookup => .fvar ((agree _ _).symm.trans lookup)
  | _, _, _, .apply items => .apply (instantiatesListAt_congr agree items)
  | _, _, _, .lambda inner => .lambda (instantiatesAt_congr agree inner)
  | _, _, _, .multiLambda inner => .multiLambda (instantiatesAt_congr agree inner)
  | _, _, _, .subst left right => .subst (instantiatesAt_congr agree left) (instantiatesAt_congr agree right)
  | _, _, _, .collection items => .collection (instantiatesListAt_congr agree items)

theorem instantiatesListAt_congr {formals : List (String × Nat)} {first second : List Pattern}
    (agree : ∀ name depth, lookupArgumentAt? formals first name depth = lookupArgumentAt? formals second name depth) :
    ∀ {depth : Nat} {schemas results : List Pattern},
      InstantiatesListAt formals first depth schemas results → InstantiatesListAt formals second depth schemas results
  | _, _, _, .nil depth => .nil depth
  | _, _, _, .cons head tail => .cons (instantiatesAt_congr agree head) (instantiatesListAt_congr agree tail)

end

/-- **An authored instance is the written-back contextual instance**, at any assignment whose arguments agree
with the instance's at every formal; for valid arguments, the assignment they give is one
(`lookup_argumentsOf_assignmentOf`). -/
theorem written_eq_of_instantiates (formals : List (String × Nat)) {arguments : List Pattern}
    (τ : Assignment (formalArity formals) objects)
    (agree : ∀ name depth,
      lookupArgumentAt? formals (argumentsOf formals τ) name depth = lookupArgumentAt? formals arguments name depth)
    {schema result : Pattern} (instantiated : Instantiates formals arguments schema result)
    {term : Term (Sig (formalArity formals)) [] .pattern}
    (read : translate (schemaFree formals) [] schema = some term) :
    untranslate noWritten (ContextualFamily.instantiate τ term) = result := by
  have written := instantiatesAt_written formals τ (Γ := []) (fun _ member => by cases member) read
  exact InstantiatesAt.functional (instantiatesAt_congr agree written) instantiated

/-- The written-back premises of a read schema list, at an assignment, are an authored instance. -/
theorem instantiatesList_writtenPremises (formals : List (String × Nat))
    (τ : Assignment (formalArity formals) objects) :
    ∀ {schemas : List Pattern} {premises : List (Judgment judgmentArity (formalFrame formals))},
      readPremises formals schemas = some premises →
        InstantiatesList formals (argumentsOf formals τ) schemas
          (premises.map fun premise => writeJudgment noWritten (Judgment.instantiate (G := objectFrame) τ premise))
  | [], premises, read => by
      simp only [readPremises, Option.some.injEq] at read
      subst read
      exact .nil 0
  | schema :: schemas, premises, read => by
      simp only [readPremises, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨term, found, rest, foundRest, rfl⟩ := read
      exact .cons (instantiatesAt_written formals τ (Γ := []) (fun _ member => by cases member) found)
        (instantiatesList_writtenPremises formals τ foundRest)

/-- An authored instance of a read schema list is the written-back premises, at any assignment whose arguments
agree with the instance's at every formal. -/
theorem writtenPremises_eq_of_instantiatesList (formals : List (String × Nat)) {arguments : List Pattern}
    (τ : Assignment (formalArity formals) objects)
    (agree : ∀ name depth,
      lookupArgumentAt? formals (argumentsOf formals τ) name depth = lookupArgumentAt? formals arguments name depth) :
    ∀ {schemas results : List Pattern} {premises : List (Judgment judgmentArity (formalFrame formals))},
      InstantiatesList formals arguments schemas results → readPremises formals schemas = some premises →
        premises.map (fun premise => writeJudgment noWritten (Judgment.instantiate (G := objectFrame) τ premise)) =
          results
  | [], results, premises, instantiated, read => by
      simp only [readPremises, Option.some.injEq] at read
      subst read
      cases instantiated
      rfl
  | schema :: schemas, results, premises, instantiated, read => by
      simp only [readPremises, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨term, found, rest, foundRest, rfl⟩ := read
      cases instantiated with
      | cons head tail =>
          simp only [List.map_cons]
          rw [writtenPremises_eq_of_instantiatesList formals τ agree tail foundRest]
          exact congrArg (· :: _) (written_eq_of_instantiates formals τ agree head found)

/-- **The arguments an assignment gives are valid**: each is ground at its formal's depth, with canonical
binders. -/
theorem argumentsValidAt_argumentsOf (formals : List (String × Nat))
    (τ : Assignment (formalArity formals) objects) : argumentsValidAt formals (argumentsOf formals τ) = true := by
  have each : ∀ (subset : List (String × Nat)), (∀ formal ∈ subset, formal ∈ formals) →
      argumentsValidAt subset (subset.map fun formal =>
        if inside : formal ∈ formals then untranslate noWritten (τ ⟨formal, inside⟩) else .bvar 0) = true := by
    intro subset within
    induction subset with
    | nil => rfl
    | cons formal rest ih =>
        have inside : formal ∈ formals := within formal (List.mem_cons_self ..)
        simp only [List.map_cons, argumentsValidAt, Bool.and_eq_true]
        refine ⟨?_, ih (fun other member => within other (List.mem_cons_of_mem _ member))⟩
        have entry : (if member : formal ∈ formals then untranslate noWritten (τ ⟨formal, member⟩) else .bvar 0) =
            untranslate noWritten (τ ⟨formal, inside⟩) := by simp [inside]
        rw [entry]
        have readBack := translateAt_untranslate (Γ := List.replicate formal.2 Kind.pattern) (s := .pattern)
          (Patterns.replicate formal.2) (τ ⟨formal, inside⟩)
        obtain ⟨ground, canonical⟩ := ground_of_translate readBack
        simp only [List.length_replicate] at ground
        simp [argumentValidAt, ground, canonical]
  exact each formals (fun _ member => member)

/-! ### Valid authored schemas read -/

mutual

/-- **A valid authored schema reads**: a well-wellScoped pattern with canonical binders, no collection rest,
and every free name declared at the depth of its occurrence reads in the signature of raw patterns. -/
theorem translate_schema_isSome (formals : List (String × Nat)) :
    ∀ {Γ : Ctx signature} {schema : Pattern}, Patterns Γ → schema.isWellScopedAt Γ.length = true →
      patternHasNoCollectionRest schema = true → schema.hasCanonicalBinderMetadata = true →
      (∀ occurrence ∈ patternMetavariableOccurrencesAt Γ.length schema, occurrence ∈ formals) →
        (translate (schemaFree formals) Γ schema).isSome
  | Γ, .bvar index, all, wellScoped, _, _, _ => by
      simp only [Pattern.isWellScopedAt, decide_eq_true_eq] at wellScoped
      obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp (varAt?_isSome all wellScoped)
      simp [translate, found]
  | Γ, .fvar name, all, _, _, _, declared => by
      have inside : (name, Γ.length) ∈ formals := declared _ (by simp [patternMetavariableOccurrencesAt])
      obtain ⟨arguments, found⟩ := Option.isSome_iff_exists.mp
        (selfVars?_isSome (decl := formalArity formals) all)
      simp [translate, schemaFree, inside, found]
  | Γ, .apply label arguments, all, wellScoped, rests, canonical, declared => by
      simp only [Pattern.isWellScopedAt] at wellScoped
      simp only [patternHasNoCollectionRest] at rests
      simp only [Pattern.hasCanonicalBinderMetadata] at canonical
      simp only [patternMetavariableOccurrencesAt] at declared
      obtain ⟨children, inside⟩ := Option.isSome_iff_exists.mp
        (translateList_schema_isSome formals all wellScoped rests canonical declared)
      simp [translate, inside]
  | Γ, .lambda binder body, all, wellScoped, rests, canonical, declared => by
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
      obtain ⟨rfl, canonicalBody⟩ := canonical
      simp only [Pattern.isWellScopedAt] at wellScoped
      simp only [patternHasNoCollectionRest] at rests
      simp only [patternMetavariableOccurrencesAt] at declared
      obtain ⟨inside, found⟩ := Option.isSome_iff_exists.mp
        (translate_schema_isSome formals (Γ := .pattern :: Γ) all.cons wellScoped rests canonicalBody declared)
      simp [translate, found]
  | Γ, .multiLambda count binders body, all, wellScoped, rests, canonical, declared => by
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
      obtain ⟨rfl, canonicalBody⟩ := canonical
      simp only [Pattern.isWellScopedAt] at wellScoped
      simp only [patternHasNoCollectionRest] at rests
      simp only [patternMetavariableOccurrencesAt] at declared
      have depth : (List.replicate count Kind.pattern ++ Γ).length = Γ.length + count := by
        simp [Nat.add_comm]
      obtain ⟨inside, found⟩ := Option.isSome_iff_exists.mp
        (translate_schema_isSome formals (Patterns.replicate_append count all) (depth ▸ wellScoped) rests canonicalBody
          (depth ▸ declared))
      simp [translate, found]
  | Γ, .subst body replacement, all, wellScoped, rests, canonical, declared => by
      simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at wellScoped
      simp only [patternHasNoCollectionRest, Bool.and_eq_true] at rests
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
      simp only [patternMetavariableOccurrencesAt, List.mem_append] at declared
      obtain ⟨inside, foundBody⟩ := Option.isSome_iff_exists.mp
        (translate_schema_isSome formals (Γ := .pattern :: Γ) all.cons wellScoped.1 rests.1 canonical.1
          (fun occurrence member => declared occurrence (.inl member)))
      obtain ⟨outside, foundReplacement⟩ := Option.isSome_iff_exists.mp
        (translate_schema_isSome formals all wellScoped.2 rests.2 canonical.2
          (fun occurrence member => declared occurrence (.inr member)))
      simp [translate, foundBody, foundReplacement]
  | Γ, .collection kind elements rest, all, wellScoped, rests, canonical, declared => by
      simp only [patternHasNoCollectionRest, Bool.and_eq_true, Option.isNone_iff_eq_none] at rests
      obtain ⟨rfl, restsElements⟩ := rests
      simp only [Pattern.isWellScopedAt] at wellScoped
      simp only [Pattern.hasCanonicalBinderMetadata] at canonical
      simp only [patternMetavariableOccurrencesAt] at declared
      obtain ⟨children, inside⟩ := Option.isSome_iff_exists.mp
        (translateList_schema_isSome formals all wellScoped restsElements canonical declared)
      simp [translate, inside]

theorem translateList_schema_isSome (formals : List (String × Nat)) :
    ∀ {Γ : Ctx signature} {schemas : List Pattern}, Patterns Γ → Pattern.isWellScopedListAt Γ.length schemas = true →
      patternsHaveNoCollectionRest schemas = true → Pattern.hasCanonicalBinderMetadataList schemas = true →
      (∀ occurrence ∈ patternsMetavariableOccurrencesAt Γ.length schemas, occurrence ∈ formals) →
        (translateList (schemaFree formals) Γ schemas).isSome
  | Γ, [], _, _, _, _, _ => rfl
  | Γ, schema :: schemas, all, wellScoped, rests, canonical, declared => by
      simp only [Pattern.isWellScopedListAt, Bool.and_eq_true] at wellScoped
      simp only [patternsHaveNoCollectionRest, Bool.and_eq_true] at rests
      simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
      simp only [patternsMetavariableOccurrencesAt, List.mem_append] at declared
      obtain ⟨head, foundHead⟩ := Option.isSome_iff_exists.mp
        (translate_schema_isSome formals all wellScoped.1 rests.1 canonical.1
          (fun occurrence member => declared occurrence (.inl member)))
      obtain ⟨tail, foundTail⟩ := Option.isSome_iff_exists.mp
        (translateList_schema_isSome formals all wellScoped.2 rests.2 canonical.2
          (fun occurrence member => declared occurrence (.inr member)))
      simp [translateList, foundHead, foundTail]

end

/-- The premises of a schema read when each premise reads. -/
theorem readPremises_isSome (formals : List (String × Nat)) :
    ∀ {schemas : List Pattern}, (∀ schema ∈ schemas, (translate (schemaFree formals) [] schema).isSome) →
      (readPremises formals schemas).isSome
  | [], _ => rfl
  | schema :: schemas, each => by
      obtain ⟨term, found⟩ := Option.isSome_iff_exists.mp (each schema (List.mem_cons_self ..))
      obtain ⟨rest, foundRest⟩ := Option.isSome_iff_exists.mp
        (readPremises_isSome formals fun other member => each other (List.mem_cons_of_mem _ member))
      simp [readPremises, found, foundRest]

theorem occurrence_mem_of_mem {depth : Nat} {pattern : Pattern} {occurrence : String × Nat} :
    ∀ {patterns : List Pattern}, pattern ∈ patterns →
      occurrence ∈ patternMetavariableOccurrencesAt depth pattern →
        occurrence ∈ patternsMetavariableOccurrencesAt depth patterns
  | [], member, _ => by cases member
  | head :: tail, member, inside => by
      simp only [patternsMetavariableOccurrencesAt, List.mem_append]
      rcases List.mem_cons.mp member with rfl | later
      · exact .inl inside
      · exact .inr (occurrence_mem_of_mem later inside)

/-- **A locally valid authored schema reads**: its conclusion and its premises read in the signature of
raw patterns. -/
theorem reads_of_locallyValid (rule : RuleSchema) (valid : RuleSchema.isLocallyValid rule = true) :
    (translate (schemaFree rule.metavariables) [] rule.conclusion).isSome ∧
      (readPremises rule.metavariables rule.premises).isSome := by
  simp only [RuleSchema.isLocallyValid, Bool.and_eq_true, List.all_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, declared⟩, _⟩, wellScoped⟩, rests⟩, canonical⟩ := valid
  have each : ∀ pattern ∈ RuleSchema.patterns rule, (translate (schemaFree rule.metavariables) [] pattern).isSome := by
    intro pattern member
    refine translate_schema_isSome rule.metavariables (Γ := []) (fun _ none => by cases none)
      (wellScoped pattern member) (rests pattern member) (canonical pattern member) ?_
    intro occurrence inside
    have found := declared occurrence (occurrence_mem_of_mem member inside)
    simpa using found
  refine ⟨each _ (by simp [RuleSchema.patterns]), readPremises_isSome _ fun schema member => each _ ?_⟩
  simp [RuleSchema.patterns, member]

end RuleSchemas

end Mettapedia.GSLT.Compilation.Correctness.RawPatterns
