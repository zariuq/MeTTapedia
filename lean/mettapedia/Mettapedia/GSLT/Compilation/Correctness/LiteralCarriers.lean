module

public import Mettapedia.GSLT.Compilation.Correctness.FiringCompactness
public import Mettapedia.GSLT.Compilation.Correctness.LiteralHeads
public import Mathlib.Computability.DFA

/-!
# Literal carriers, token languages and finite firing evidence

Interpret an arbitrary family of values by its directed diagram of finite
nullary extensions of the object signature. The original constructor and
rule labels are unchanged. The reserved encoding of a value is disjoint
from the encoding of every authored operation, even at the same sort.

For a regular language the test for an identity on values is language
inclusion. Failure has a distinguishing word shorter than the number of
states in the product. The carrier and firing results do not require
regularity, decidable membership, or closed object terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.LiteralCarriers

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open WellSorted (FreeTypeContext)
open LiteralHeads (Value)
open TypedFirings (Fires)

abbrev Carriers := String → Set Value

def rule (name : String) (value : Value) : GrammarRule where
  label := value.code
  category := name
  params := []
  syntaxPattern := []

/-- A finite collection of witnessed memberships. -/
abbrev Fragment (C : Carriers) := List { p : String × Value // p.2 ∈ C p.1 }

variable {C D : Carriers} {l : Syntax.LanguageDef.Source} {F : FreeTypeContext} {Γ : List TypeExpr}

def stage (l : Syntax.LanguageDef.Source) (xs : Fragment C) : Syntax.LanguageDef.Source :=
  { l with terms := l.terms ++ xs.map (fun p => rule p.val.1 p.val.2) }

def typing (l : Syntax.LanguageDef.Source) (F : FreeTypeContext) (C : Carriers) : TypedFirings.Typing :=
  fun ctx t a => ∃ xs : Fragment C, WellSorted.HasType (stage l xs) F ctx t a

theorem includes {xs ys : Fragment C} (h : xs ⊆ ys) :
    (stage l xs).terms ⊆ (stage l ys).terms := by
  intro r m
  rcases List.mem_append.mp m with old | added
  · exact List.mem_append_left _ old
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp added
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p,h hp,rfl⟩)

theorem directed (l : Syntax.LanguageDef.Source) (F : FreeTypeContext) (C : Carriers) :
    Directed (· ≤ ·) (fun xs : Fragment C => WellSorted.HasType (stage l xs) F) := by
  intro xs ys
  refine ⟨xs ++ ys,?_,?_⟩
  · exact fun _ _ _ => WellSorted.HasType.of_terms_subset (includes (fun _ m => List.mem_append_left ys m))
  · exact fun _ _ _ => WellSorted.HasType.of_terms_subset (includes (fun _ m => List.mem_append_right xs m))

/-- The same finite extension supports all occurrences in one source
trace, including local assignments used only inside a subderivation. -/
theorem compiled {env : Engine.RelationEnv} {sites : TypedOccurrences.Sites l}
    {a b s w t} {ids : List sites.Site} :
    (∃ tr : TypedOccurrences.WithTyping.Trace env l sites (typing l F C) Γ a b s w t,
      TypedFirings.visits tr = ids) ↔
    ∃ xs : Fragment C, Fires (TypedFirings.compile env sites)
      (TypedFirings.typing (stage l xs) F) Γ a b s w t ids := by
  rw [← TypedFirings.exact_trace]
  exact TypedFirings.Compactness.fires_iff (directed l F C) (fun _ _ _ => Iff.rfl)

def transport (sub : C ≤ D) (xs : Fragment C) : Fragment D :=
  xs.map fun p => ⟨p.val,sub p.val.1 p.property⟩

theorem same_stage (sub : C ≤ D) (xs : Fragment C) :
    stage l (transport sub xs) = stage l xs := by
  simp [stage,transport,Function.comp_def]

theorem monotone (sub : C ≤ D) : typing l F C ≤ typing l F D := by
  rintro ctx t a ⟨xs,h⟩
  exact ⟨transport sub xs,by rwa [same_stage]⟩

theorem move (sub : C ≤ D) {n : Nat} {P : TypedFirings.Program n} {a b s w t ids}
    (h : Fires P (typing l F C) Γ a b s w t ids) :
    Fires P (typing l F D) Γ a b s w t ids :=
  TypedFirings.Compactness.weaken (monotone sub) h

/-- All base heads are in the ordinary operation namespace. -/
def Canonical (l : Syntax.LanguageDef.Source) : Prop :=
  ∀ r ∈ l.terms, ∃ h : Pattern.Head, h.code = r.label

theorem value_iff (base : Canonical l) (v : Value) (name : String) :
    typing l F C Γ (.apply v.code []) (.base name) ↔ v ∈ C name := by
  constructor
  · rintro ⟨xs,h⟩
    generalize hp : Pattern.apply v.code [] = p at h
    generalize ht : TypeExpr.base name = a at h
    cases h <;> try contradiction
    case constructor r args member rep elements =>
      obtain ⟨eq,_⟩ := Pattern.apply.inj hp
      have out := TypeExpr.base.inj ht
      rcases List.mem_append.mp member with old | added
      · obtain ⟨op,code⟩ := base r old
        exact False.elim (LiteralHeads.distinct op v (code.trans eq.symm))
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp added
        have same : v = q.val.2 := by
          simpa only [LiteralHeads.Value.roundtrip,Option.some.injEq] using
            congrArg LiteralHeads.Value.read? (show v.code = q.val.2.code from eq)
        rw [same,out]
        exact q.property
  · intro ok
    let x : { p : String × Value // p.2 ∈ C p.1 } := ⟨(name,v),ok⟩
    refine ⟨[x],.constructor (rule := rule name v) (List.mem_append_right _ ?_) ?_ .nil⟩
    · exact List.mem_map.mpr ⟨x,List.mem_cons_self,rfl⟩
    · simp [WellSorted.UsesBareCollection,GrammarRule.bareParams,rule]

theorem inclusion_iff (base : Canonical l) :
    C ≤ D ↔ typing l F C ≤ typing l F D := by
  refine ⟨monotone,?_⟩
  intro h name v ok
  have source := (value_iff (F := F) (Γ := []) (C := C) base v name).mpr ok
  exact (value_iff base v name).mp (h _ _ _ source)

section Tokens

variable {S T : Type}

def words (name : String) (M : DFA Char S) : Carriers :=
  fun sort => {v | sort = name ∧ ∃ s : String, v = Value.text s ∧ s.toList ∈ M.accepts}

theorem word_iff (base : Canonical l) (M : DFA Char S) (name : String) (s : String) :
    typing l F (words name M) Γ (.apply (Value.text s).code []) (.base name) ↔
      s.toList ∈ M.accepts := by
  rw [value_iff base]
  simp [words]

theorem preserves_iff (base : Canonical l) (name : String) (M : DFA Char S) (N : DFA Char T) :
    typing l F (words name M) ≤ typing l F (words name N) ↔ M.accepts ≤ N.accepts := by
  rw [← inclusion_iff base]
  constructor
  · intro h w accept
    have mem : Value.text (String.ofList w) ∈ words name M name :=
      ⟨rfl,_,rfl,by rw [String.toList_ofList]; exact accept⟩
    obtain ⟨_,s,eq,ok⟩ := h name mem
    cases eq
    rw [String.toList_ofList] at ok
    exact ok
  · rintro h sort _ ⟨eq,s,rfl,ok⟩
    exact ⟨eq,s,rfl,h ok⟩

/-- If a language accepts a word, deleting cycles yields a short word.
The same reasoning applies to the product with the complement. -/
theorem shorter [Fintype S] (M : DFA Char S) (w : List Char) (ok : w ∈ M.accepts) :
    ∃ u ∈ M.accepts, u.length < Fintype.card S := by
  by_cases small : w.length < Fintype.card S
  · exact ⟨w,ok,small⟩
  obtain ⟨q,a,b,c,parts,_,ne,first,_,last⟩ :=
    M.evalFrom_split (s := M.start) (x := w) (Nat.le_of_not_gt small) rfl
  have accepted : a ++ c ∈ M.accepts := by
    rw [DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append,first,last]
    exact ok
  exact shorter M (a ++ c) accepted
termination_by w.length
decreasing_by simp only [parts,List.length_append]; have := List.length_pos_of_ne_nil ne; omega

/-- Counting accepted words by length may stop after one full block
of missing lengths. Apply cycle deletion to the suffix after the first
k characters. This also covers automata with unreachable cycles. -/
theorem length_window [Fintype S] (M : DFA Char S) (k : Nat)
    (w : List Char) (accepted : w ∈ M.accepts) (long : k ≤ w.length) :
    ∃ u ∈ M.accepts, k ≤ u.length ∧ u.length < k + Fintype.card S := by
  let suffix : DFA Char S := {M with start := M.eval (w.take k)}
  have admits : w.drop k ∈ suffix.accepts := by
    change M.evalFrom (M.evalFrom M.start (w.take k)) (w.drop k) ∈ M.accept
    rw [← DFA.evalFrom_of_append,List.take_append_drop]
    exact accepted
  obtain ⟨v,h,short⟩ := shorter suffix _ admits
  refine ⟨w.take k ++ v,?_,?_⟩
  · rw [DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append]
    exact h
  · simp [List.length_take,min_eq_left long,short]

theorem separating_word [Fintype S] [Fintype T]
    (base : Canonical l) (name : String) (M : DFA Char S) (N : DFA Char T)
    (fails : ¬ typing l F (words name M) ≤ typing l F (words name N)) :
    ∃ s : String, s.toList.length < Fintype.card (S × T) ∧
      typing l F (words name M) Γ (.apply (Value.text s).code []) (.base name) ∧
      ¬ typing l F (words name N) Γ (.apply (Value.text s).code []) (.base name) := by
  rw [preserves_iff base] at fails
  have counter : ∃ w, w ∈ M.accepts ∧ w ∉ N.accepts := by
    by_contra! h
    exact fails fun w hw => h w hw
  obtain ⟨w,m,n⟩ := counter
  have member : w ∈ (M.inter Nᶜ).accepts := by
    rw [DFA.accepts_inter,DFA.accepts_compl]
    exact ⟨m,n⟩
  obtain ⟨u,h,bound⟩ := shorter (M.inter Nᶜ) w member
  rw [DFA.accepts_inter,DFA.accepts_compl] at h
  refine ⟨String.ofList u,?_⟩
  rw [word_iff base,word_iff base,String.toList_ofList]
  exact ⟨bound,h⟩

/-- A language extension may add words without changing any constructor.
The converse already fails on a one-character term. -/
def endsWith (p : Char → Bool) : DFA Char Bool where
  start := false
  step _ c := p c
  accept := {true}

theorem widening (base : Canonical l) (name : String) :
    let a := words name (endsWith (· == 'a'))
    let ab := words name (endsWith (fun c => c == 'a' || c == 'b'))
    typing l F a ≤ typing l F ab ∧
    typing l F ab Γ (.apply (Value.text "b").code []) (.base name) ∧
    ¬ typing l F a Γ (.apply (Value.text "b").code []) (.base name) := by
  dsimp only
  rw [preserves_iff base,word_iff base,word_iff base]
  refine ⟨?_,?_,?_⟩
  · intro w hw
    change w ∈ (endsWith (· == 'a')).accepts at hw
    change w ∈ (endsWith (fun c => c == 'a' || c == 'b')).accepts
    rw [DFA.mem_accepts] at hw ⊢
    induction w using List.reverseRecOn with
    | nil => exact hw
    | append_singleton w c _ =>
      rw [DFA.eval_append_singleton] at hw ⊢
      change (c == 'a') = true at hw
      change (c == 'a' || c == 'b') = true
      simp [hw]
  · rw [DFA.mem_accepts]
    rfl
  · rw [DFA.mem_accepts]
    exact Bool.false_ne_true

end Tokens

#print axioms compiled
#print axioms value_iff
#print axioms preserves_iff
#print axioms separating_word
#print axioms widening
#print axioms move
#print axioms length_window

end Mettapedia.GSLT.Compilation.Correctness.LiteralCarriers
