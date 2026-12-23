module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionMeaning

/-!
# Referents and literal slots in open operands

A scalar is in the parameter telescope. A nominal literal, with its sort
and word, is a nullary declaration. Both retain their meaning under
local binders and extension of the table of saved literals.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open SourceOperands (value boundName scalar nominal)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)

abbrev Binders := List (Option String)

variable {T : Motion.Theory} {n : Nat} {names : Binders} {a : Atom} {v : Term n}
  {saved next : Leaves}

theorem decimal (i : Nat) : (toString i).toNat? = some i := Nat.toNat?_repr _

theorem indexText (n i : Nat) (names : Binders) :
    boundName n names s!"^{i}" =
      if h : i < n then .ok (.bvar i,.var ⟨i,h⟩) else .error "index escapes the scope" := by
  have hat : (s!"^{i}").startsWith "^" := by
    apply String.startsWith_string_iff.mpr
    exact ⟨(toString i).toList,(String.toList_append (s := "^") (t := toString i)).symm⟩
  have tail : ((s!"^{i}").drop 1).toString = toString i := by
    apply String.toList_inj.mp
    rw [String.Slice.toString_eq,String.toList_copy_drop,show toString "^" = "^" by rfl]
    simp
  simp only [boundName,hat,ite_true,tail,decimal,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false]
  split <;> rfl

theorem indexValue (T : Motion.Theory) (names : Binders) (i : Fin n) :
    value T n names (.symbol s!"^{i.val}") = .ok (.bvar i.val,.var i) := by
  rw [value,indexText,dite_eq_left i.isLt]

theorem storeReference {name : String} {p : Pattern}
    (read : boundName n names name = .ok (p,v)) :
    ∃ i : Fin n, p = .bvar i.val ∧ v = .var i ∧ store names (.symbol name) = pure p := by
  unfold boundName at read
  by_cases hat : name.startsWith "^"
  · rw [ite_eq_left hat] at read
    split at read
    · rename_i i found
      split at read
      · rename_i inside
        split at read
        · contradiction
        · rename_i canonical
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj read)
          have spelling : name = s!"^{i}" := by simpa [hat] using canonical
          refine ⟨⟨i,inside⟩,rfl,rfl,?_⟩
          simp only [store,hat,ite_true,found,beq_iff_eq]
          rw [ite_eq_left spelling]
      · split at read <;> contradiction
    · contradiction
  · rw [ite_eq_right hat] at read
    split at read
    · rename_i i found
      simp only [hat,Bool.false_and,Bool.false_eq_true,ite_false] at read
      split at read
      · rename_i inside
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj read)
        exact ⟨⟨i,inside⟩,rfl,rfl,by simp [store,hat,found]⟩
      · contradiction
    · contradiction

/-- Scalar parameter tags cannot be supplied by an object-language
binder. The hypothesis only concerns the spelling of a local name. -/
def Local (T : Motion.Theory) (hint : Option String) : Prop :=
  ∀ a s tag, scalar T a = some (s,tag) → hint ≠ some tag

theorem Local.anonymous (T : Motion.Theory) : Local T none := by
  intro a s tag _ bad
  contradiction

theorem Local.named {x : String} (plain : x.startsWith "^" = false) : Local T (some x) := by
  intro a s tag read same
  obtain rfl := Option.some.inj same
  unfold scalar at read
  split at read <;> simp only [bind,pure,Option.bind_some,Option.bind_none] at read <;>
    try contradiction
  all_goals
    split at read <;> try contradiction
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj read)
    simp at plain

/-- Entries outside the class of literal leaves have no slot meaning. -/
def atomic : Atom → Bool
  | .grounded _ | .expression [.expression [.symbol "Free",_],_] => true
  | _ => false

def literal (T : Motion.Theory) (n : Nat) (names : Binders) (a : Atom) : Option (Term n) :=
  if atomic a then (value T n names a).toOption.map Prod.snd else none

private theorem nullary_under (e : Entry) (label : String) :
    readHead e (n := n+1) label [] = (readHead e (n := n) label []).map (rename wk) := by
  cases prior : readHead e (n := n) label [] with
  | some t =>
    simpa only [List.map_nil,subst_renSub,Option.map_some] using substitute_head (renSub wk) prior
  | none =>
    cases later : readHead e (n := n+1) label [] with
    | none => rfl
    | some t =>
      have back := substitute_head (subst0 (.const .anonymous : Term n)) later
      rw [List.map_nil,prior] at back
      contradiction

theorem literal_under (n : Nat) (names : Binders) {hint : Option String} (fresh : Local T hint)
    (a : Atom) :
    literal T (n+1) (hint :: names) a = (literal T n names a).map (rename wk) := by
  unfold literal
  split
  · rename_i atom
    unfold atomic at atom
    split at atom
    · rename_i g
      rw [value,value]
      cases stored : scalar T (.grounded g) with
      | none => rfl
      | some st =>
        obtain ⟨s,tag⟩ := st
        have apart := fresh _ _ _ stored
        simp only [List.reverse_cons,List.findIdx?_append]
        cases pos : names.reverse.findIdx? (· == some tag) with
        | none =>
          simp [List.findIdx?_cons,apart,Option.or]; rfl
        | some j =>
          have before : j < names.length := by
            simpa using (List.findIdx?_eq_some_iff_getElem.mp pos).choose
          have shift : (hint :: names).length - 1 - j = names.length - 1 - j + 1 := by
            simp only [List.length_cons]; omega
          simp only [Option.or,shift,indexText]
          split <;> split <;> first | rfl | omega
    · rename_i sort word
      rw [value,value]
      cases nominal T sort word with
      | none => rfl
      | some label =>
        dsimp only
        rw [nullary_under]
        cases readHead T.entry (n := n) label [] <;> rfl
    · contradiction
  · rfl

/-- The table interprets only the referenced slot. Repeated literal
spellings are not used to identify its entries. -/
def table (T : Motion.Theory) (n : Nat) (names : Binders) (saved : Leaves) : Names n :=
  fun key => do
    let i ← key.toNat?
    literal T n names (← saved[i]?)

theorem table_under (n : Nat) (names : Binders) {hint : Option String} (fresh : Local T hint)
    (saved : Leaves) : table T (n+1) (hint :: names) saved = under (table T n names saved) := by
  funext x
  simp only [table,under]
  cases x.toNat? with
  | none => rfl
  | some i =>
    simp only [bind,Option.bind_some]
    cases saved[i]? with
    | none => rfl
    | some a => exact literal_under n names fresh a

def Extends (saved next : Leaves) : Prop := ∀ (i : Nat) a, saved[i]? = some a → next[i]? = some a

theorem Extends.push (saved : Leaves) (a : Atom) : Extends saved (saved.push a) := by
  intro i b seen
  have inside := (Array.getElem?_eq_some_iff.mp seen).1
  rw [Array.getElem?_push_lt inside,← Array.getElem?_eq_getElem inside]
  exact seen

theorem Extends.trans {last : Leaves} (h : Extends saved next) (k : Extends next last) :
    Extends saved last := fun i a ok => k i a (h i a ok)

theorem Denotes.keep {p : Pattern}
    (d : Denotes T.entry (table T n names saved) p v) (more : Extends saved next) :
    Denotes T.entry (table T n names next) p v := by
  have richer : AssignmentMeaning T.entry (table T n names saved) (table T n names next)
      Pattern.bvar ids := by
    refine ⟨fun i => .index i,?_⟩
    intro x t read
    simp only [table,Bind.bind,Option.bind_eq_some_iff,subst_ids] at read ⊢
    obtain ⟨i,hi,a,atI,seen⟩ := read
    exact ⟨i,hi,a,more i a atI,seen⟩
  simpa only [ContextSubstitution.substitute_id,subst_ids] using d.substitution richer

theorem table_push (seen : literal T n names a = some v) (saved : Leaves) :
    Denotes T.entry (table T n names (saved.push a)) (.fvar (toString saved.size)) v := by
  apply Denotes.leaf
  simp only [table,decimal,bind,Option.bind_some,Array.getElem?_push_size,seen]

theorem table_value {key : String} (seen : table T n names saved key = some v) :
    ∃ a p, emit saved (.fvar key) = .ok a ∧ value T n names a = .ok (p,v) ∧ atomic a := by
  simp only [table,bind,Option.bind_eq_some_iff] at seen
  obtain ⟨i,hi,a,atI,stored⟩ := seen
  unfold literal at stored
  split at stored
  · rename_i good
    cases read : value T n names a with
    | error err => rw [read] at stored; contradiction
    | ok pair =>
      obtain ⟨p,t⟩ := pair
      rw [read] at stored
      cases stored
      exact ⟨a,p,by simp [emit,hi,atI]; rfl,read,good⟩
  · contradiction

#print axioms table_under
#print axioms table_value

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
