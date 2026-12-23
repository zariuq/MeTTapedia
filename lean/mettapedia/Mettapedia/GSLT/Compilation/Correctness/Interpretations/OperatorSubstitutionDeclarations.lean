module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionReadback

/-!
# Reading open operator declarations at the generic arguments

The receiving signature already provides an expression reader over
dependent telescopes. Read a declaration once at its formal arguments,
then reverse the indices into telescope order. The display checks below
are sufficient conditions for using direct constructor syntax. They are
independent of formation and of the types later assigned to operands.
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

open Pattern (literalHead displayHead)
open SourceOperands (value values)
open IndCompiler.Contextual
open CoreReduction (wrapBinders)

variable {T : Motion.Theory} {e : Entry} {op : Rule} {n k j : Nat}
  {p : Pattern} {scope : Names n} {v : Term n}
  {xs : List Pattern} {ys : List (Term n)} {a : Atom}

/-- The first slash separates a block width vector from the entire
authored label, which may contain slashes itself. -/
def variant (label code : String) : Bool :=
  code.toList.take 3 == ['$','$','b'] &&
    code.toList.dropWhile (· != '/') == '/' :: label.toList

private theorem delimiter (xs : List String) (clean : ∀ s ∈ xs, '/' ∉ s.toList) :
    '/' ∉ (String.intercalate "." xs).toList := by
  induction xs with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp clean
    have tail := ih rest
    cases ss with
    | nil => simpa
    | cons t ts =>
      rw [String.intercalate_cons_cons]
      simp only [String.toList_append,List.mem_append,String.reduceToList,
        List.mem_singleton,first,tail]
      decide

theorem variant_code_iff (label source : String) (s : Blocks.Shape) :
    variant label (Blocks.code source s) ↔ source = label := by
  let fields := s.map fun
    | none => "-"
    | some k => Nat.repr k
  have clean : ∀ name ∈ fields, '/' ∉ name.toList := by
    intro name mem
    obtain ⟨width,_,rfl⟩ := List.mem_map.mp mem
    cases width with
    | none => decide
    | some k =>
      intro slash
      change '/' ∈ (Nat.repr k).toList at slash
      rw [Nat.toList_repr] at slash
      have digit := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) slash
      contradiction
  have all : ∀ c ∈ (String.intercalate "." fields).toList, (c != '/') = true := by
    intro c mem
    exact bne_iff_ne.mpr fun eq => delimiter fields clean (eq ▸ mem)
  let rest := (String.intercalate "." fields).toList ++ '/' :: source.toList
  have cut : rest.dropWhile (· != '/') = '/' :: source.toList := by
    unfold rest
    rw [List.dropWhile_append_of_pos all]
    rfl
  change (variant label (String.ofList ('$' :: '$' :: 'b' :: rest))) ↔ _
  rw [variant,String.toList_ofList]
  change ((true && (rest.dropWhile (· != '/') == '/' :: label.toList)) = true) ↔ _
  rw [cut]
  simp [String.toList_inj]

theorem variant_code (label : String) (s : Blocks.Shape) :
    variant label (Blocks.code label s) :=
  (variant_code_iff ..).mpr rfl

def direct (T : Motion.Theory) (label : String) : Bool :=
  (SourceOperands.carrier T label).isNone &&
    T.entry.view.all (fun i => !(i.source.available && variant label i.source.label))

theorem direct_sound {label : String} (ok : direct T label) : Direct T label := by
  obtain ⟨plain,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Option.isNone_iff_eq_none.mp plain,?_⟩
  intro shape
  have absent (kind) : ConstructorNames.lookup T.entry.view kind (Blocks.code label shape) = none := by
    cases found : ConstructorNames.lookup T.entry.view kind (Blocks.code label shape) with
    | none => rfl
    | some i =>
      obtain ⟨mem,active,_,name⟩ := ConstructorNames.available found
      have impossible := List.all_eq_true.mp all i mem
      simp only [active,name,variant_code,Bool.and_self,Bool.not_true] at impossible
      contradiction
  simp [constructor,absent]

/-- Every variable in a declaration must have been resolved to a slot.
The expression reader supplies the dependent types of constructor fields. -/
def directImage (T : Motion.Theory) : Pattern → Bool
  | .bvar _ => true
  | .apply op xs =>
    (op == Pattern.evalHead || (literalHead (displayHead op) == op && direct T op)) &&
      xs.all (directImage T)
  | .lambda _ body | .multiLambda _ _ body => directImage T body
  | .subst body arg => directImage T body && directImage T arg
  | _ => false

theorem directImage_display (ok : directImage T p) : Display T true p := by
  induction p using Pattern.inductionOn with
  | hbvar => exact .index _
  | hfvar | hcollection => simp [directImage] at ok
  | happly op xs ih =>
    rw [directImage,Bool.and_eq_true,Bool.or_eq_true] at ok
    refine .head (ok.1.imp beq_iff_eq.mp (fun h => direct_sound (Bool.and_eq_true_iff.mp h).2))
      (fun x mem => ih _ mem (List.all_eq_true.mp ok.2 x mem))
  | hlambda _ _ ih => exact .bind (ih (by rwa [directImage] at ok))
  | hmultiLambda _ _ _ ih => exact .block (ih (by rwa [directImage] at ok))
  | hsubst _ _ left right =>
    rw [directImage,Bool.and_eq_true] at ok
    exact .replace rfl (left ok.1) (right ok.2)

def directOperand (T : Motion.Theory) : Atom → Bool
  | .symbol _ | .grounded _ | .expression [.expression [.symbol "Free",_],_] => true
  | .expression (.grounded (.string raw) :: args) =>
    direct T (literalHead raw) && args.all (directOperand T)
  | .expression (.symbol "@apply" :: head :: args) =>
    directOperand T head && args.all (directOperand T)
  | .expression [.symbol "@bind",_,body] => directOperand T body
  | .expression [.symbol tag,body] =>
    match SourceOperands.binder tag with
    | .error _ => false
    | .ok hint => !hint.any (·.startsWith "^") && directOperand T body
  | _ => false

theorem directOperand_sound (ok : directOperand T a) : Operand T a := by
  revert ok
  induction a using Atom.rec (motive_2 := fun atoms =>
      ∀ a ∈ atoms, directOperand T a → Operand T a) with
  | symbol => exact fun _ => .reference _
  | grounded => exact fun _ => .literal rfl
  | expression xs ih =>
    intro ok
    unfold directOperand at ok
    split at ok <;> try contradiction
    all_goals rename_i eq; cases eq
    · exact .literal rfl
    · obtain ⟨plain,each⟩ := Bool.and_eq_true_iff.mp ok
      exact .head (direct_sound plain) (fun x mem =>
        ih x (List.mem_cons_of_mem _ mem) (List.all_eq_true.mp each _ mem))
    · obtain ⟨head,each⟩ := Bool.and_eq_true_iff.mp ok
      exact .apply (ih _ (by simp) head) (fun x mem =>
        ih x (by simp [mem]) (List.all_eq_true.mp each _ mem))
    · exact .group (ih _ (by simp) ok)
    · split at ok <;> try contradiction
      rename_i hint seen
      obtain ⟨localName,inside⟩ := Bool.and_eq_true_iff.mp ok
      refine .bind seen ?_ (ih _ (by simp) inside)
      cases hint with
      | none => exact Local.anonymous T
      | some x => exact Local.named (by simpa using localName)
  | nil => contradiction
  | cons _ _ ih rest =>
    rename_i x mem ok
    exact (List.forall_mem_cons.mpr ⟨ih,rest⟩) x mem ok
  | _ => simp [directOperand]

private theorem readArguments {Δ : Context k} {σ : Assignment j n}
    (each : ∀ x ∈ xs, ∀ {expected t},
      expressionAt e expected scope x = some t → Denotes e (fun _ => none) x t)
    (read : readTelescope e scope Δ σ xs = some ys) :
    List.Forall₂ (Denotes e (fun _ => none)) xs ys := by
  induction xs generalizing j ys with
  | nil => cases read; exact .nil
  | cons x xs ih =>
    rw [readTelescope] at read
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,later,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    exact .cons (each x List.mem_cons_self first)
      (ih (fun a mem => each a (List.mem_cons_of_mem _ mem)) later)

private theorem readFields
    (each : ∀ x ∈ xs, ∀ {expected t},
      expressionAt e expected scope x = some t → Denotes e (fun _ => none) x t)
    (read : expressionsAt e scope xs = some ys) :
    List.Forall₂ (Denotes e (fun _ => none)) xs ys :=
  readArguments each (readTelescope_of_expressions (Δ := .nil) (σ := Fin.elim0) read)

private theorem readBinders {hints : Binders}
    (each : ∀ {m} {env : Names m} {t}, expression e env p = some t →
      Denotes e (fun _ => none) p t)
    (read : DependentBinders.under (fun env => expression e env p) scope hints = some v) :
    Denotes e (fun _ => none) (wrapBinders hints.length p) v := by
  induction hints generalizing n with
  | nil => exact each read
  | cons hint hs ih =>
    rw [DependentBinders.under] at read
    obtain ⟨_,first,eq⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj eq
    exact .bind (ih first)

theorem directImage_denotes {expected : Option (Term n)} (ok : directImage T p)
    (read : expressionAt T.entry expected scope p = some v) :
    Denotes T.entry (fun _ => none) p v := by
  induction p using Pattern.inductionOn generalizing n with
  | hfvar | hcollection => simp [directImage] at ok
  | hbvar i =>
    rw [expressionAt] at read
    split at read <;> try contradiction
    rename_i inside
    cases Option.some.inj read
    exact .index ⟨i,inside⟩
  | happly op xs ih =>
    rw [directImage,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    have args : ∀ x ∈ xs, ∀ {expected t},
        expressionAt T.entry expected scope x = some t → Denotes T.entry (fun _ => none) x t :=
      fun x mem => ih x mem (List.all_eq_true.mp ok.2 x mem)
    rw [expressionAt] at read
    split at read
    · rename_i eval
      subst op
      obtain ⟨ys,seen,finish⟩ := Option.bind_eq_some_iff.mp read
      cases ys with
      | nil => contradiction
      | cons f ys =>
        cases Option.some.inj finish
        have ds := readFields (fun a mem => args a mem) seen
        cases ds with
        | cons d rest => exact .spine d rest
    · rename_i ordinary
      have label : literalHead (displayHead op) = op :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (ok.1.resolve_left ordinary)).1
      have fields : ∃ ys, List.Forall₂ (Denotes T.entry (fun _ => none)) xs ys ∧
          readHead T.entry op ys = some v := by
        cases found : constructor T.entry op with
        | some d =>
          rw [found] at read
          obtain ⟨ys,seen,terminal⟩ := Option.bind_eq_some_iff.mp read
          exact ⟨ys,readArguments (fun a mem => args a mem) seen,
            by rw [readHead,found]; exact terminal⟩
        | none =>
          rw [found] at read
          obtain ⟨ys,seen,terminal⟩ := Option.bind_eq_some_iff.mp read
          exact ⟨ys,readFields (fun a mem => args a mem) seen,
            by rw [readHead,found]; exact terminal⟩
      obtain ⟨ys,ds,selected⟩ := fields
      rw [← label] at selected ⊢
      exact .operation ds selected
  | hlambda hint body ih =>
    rw [directImage] at ok
    rw [expressionAt] at read
    obtain ⟨t,seen,eq⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj eq
    exact .bind (ih ok seen)
  | hsubst body arg left right =>
    rw [directImage,Bool.and_eq_true] at ok
    rw [expressionAt] at read
    obtain ⟨t,first,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨x,seen,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    exact .replace (left ok.1 seen) (right ok.2 first)
  | hmultiLambda count hints body ih =>
    rw [directImage] at ok
    rw [expressionAt,DependentBinders.group] at read
    apply Denotes.block
    split at read <;> try contradiction
    split at read
    · simpa only [List.length_replicate] using readBinders (p := body) (fun h => ih ok h) read
    · split at read <;> try contradiction
      rename_i size
      simpa only [List.length_map,size] using readBinders (p := body) (fun h => ih ok h) read

/-- Only the boundary uses argument order. The receiving term is an
ordinary term of the dependent language. -/
def openTerm (e : Entry) (op : Rule) : Option (Term op.arity) :=
  (expression e (n := op.arity) (fun _ => none) op.image).map (rename Fin.rev)

theorem openTerm_denotes {body : Term op.arity}
    (ok : directImage T op.image) (read : openTerm T.entry op = some body) :
    OpenBody T.entry op body := by
  obtain ⟨v,seen,rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨v,directImage_denotes ok seen,rfl⟩

#print axioms directOperand_sound
#print axioms openTerm_denotes

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
