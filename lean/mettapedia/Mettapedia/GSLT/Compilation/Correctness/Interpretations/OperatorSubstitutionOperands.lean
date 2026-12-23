module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionGroups

/-!
# Storing the values of open operands

The source reading fixes the ordered list of actual dependent terms.
Passing through the literal table changes neither that order nor the
meaning of any field. Named binders and explicit indices can be mixed.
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

open SourceOperands (value values)
open LanguageDef.ModuleSource.LbnfDecode (Decode)
open LanguageDef.ModuleSource.SortReadback (bind_ok)
open Pattern (literalHead)

variable {T : Motion.Theory} {n : Nat} {names : Binders} {a : Atom} {v : Term n}
  {p : Pattern} {raw : String} {xs : List Atom} {fields : List (SourceOperands.Member n)}

/-- The restriction on an operand concerns its form. Scope, declaration
lookup and the canonical spelling of indices still come from the reader. -/
inductive Operand (T : Motion.Theory) : Atom → Prop where
  | reference (x : String) : Operand T (.symbol x)
  | literal {a : Atom} (ok : atomic a) : Operand T a
  | head {raw : String} {args : List Atom} (direct : Direct T (literalHead raw))
      (each : ∀ a ∈ args, Operand T a) :
      Operand T (.expression (.grounded (.string raw) :: args))
  | apply {a : Atom} {args : List Atom} (head : Operand T a)
      (each : ∀ a ∈ args, Operand T a) : Operand T (.expression (.symbol "@apply" :: a :: args))
  | bind {tag : String} {hint : Option String} {body : Atom}
      (bound : SourceOperands.binder tag = .ok hint) (fresh : Local T hint) (inside : Operand T body) :
      Operand T (.expression [.symbol tag,body])
  | group {count body : Atom} (inside : Operand T body) :
      Operand T (.expression [.symbol "@bind",count,body])

theorem Direct.read (d : Direct T (literalHead raw)) (n : Nat) (names : Binders) (xs : List Atom) :
    value T n names (.expression (.grounded (.string raw) :: xs)) = (do
      let fields ← values T n names xs
      let some t := readHead T.entry (literalHead raw) (fields.map Prod.snd)
        | throw s!"invalid constructor application {literalHead raw}"
      return (.apply (literalHead raw) (fields.map Prod.fst),t)) := by
  rw [value]
  simp only [d.unpacked,d.fixed,Option.isSome_none,Bool.false_eq_true,ite_false,ite_self]
  congr 1

private theorem runAfter {α β : Type} {saved next : Leaves} {x : Save α} {a : α}
    (seen : x.run saved = .ok (a,next)) (f : α → Save β) :
    (x >>= f).run saved = (f a).run next := by
  rw [StateT.run_bind,seen]
  rfl

/-- All information needed by a surrounding application or binder. -/
def Stored (T : Motion.Theory) (names : Binders) (a : Atom) (p : Pattern) (v : Term n) : Prop :=
  ∀ saved, ∃ q next, (store names a).run saved = .ok (q,next) ∧ Extends saved next ∧
    Display T true q ∧ Denotes T.entry (table T n names next) q v ∧ Lambdas id p q

private theorem atomic_store (atom : atomic a) (names : Binders) :
    store names a = leaf a := by
  unfold atomic at atom
  split at atom
  · rw [store]
    all_goals simp
  · rw [store]
  · contradiction

private theorem storedAll
    (each : ∀ a ∈ xs, ∀ {p : Pattern} {v : Term n},
      value T n names a = .ok (p,v) → Stored T names a p v)
    (read : values T n names xs = .ok fields) (saved : Leaves) :
    ∃ ps next, (storeAll names xs).run saved = .ok (ps,next) ∧ Extends saved next ∧
      (∀ p ∈ ps, Display T true p) ∧
      List.Forall₂ (Denotes T.entry (table T n names next)) ps (fields.map Prod.snd) := by
  induction xs generalizing saved fields with
  | nil =>
    cases read
    exact ⟨[],saved,rfl,fun _ _ h => h,by simp,.nil⟩
  | cons a xs ih =>
    rw [values] at read
    obtain ⟨⟨p,v⟩,first,tail⟩ := bind_ok read
    obtain ⟨ts,rest,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    obtain ⟨q,mid,h₁,e₁,d₁,m₁,_⟩ := each a List.mem_cons_self first saved
    obtain ⟨qs,last,h₂,e₂,d₂,m₂⟩ := ih (fun x mem => each x (List.mem_cons_of_mem _ mem)) rest mid
    refine ⟨q :: qs,last,?_,e₁.trans e₂,List.forall_mem_cons.mpr ⟨d₁,d₂⟩,.cons (m₁.keep e₂) m₂⟩
    rw [storeAll,runAfter h₁,runAfter h₂]
    rfl

theorem Operand.stored (w : Operand T a) (read : value T n names a = .ok (p,v)) :
    Stored T names a p v := by
  induction w generalizing n names p with
  | reference x =>
    rw [value] at read
    obtain ⟨i,rfl,rfl,eq⟩ := storeReference read
    intro saved
    rw [eq]
    exact ⟨_,saved,rfl,fun _ _ h => h,.index _,.index i,.other (by simp)⟩
  | @literal a atom =>
    have seen : OperatorSubstitution.literal T n names a = some v := by
      simp only [OperatorSubstitution.literal,atom,ite_true,read]; rfl
    have other : ∀ h u, p ≠ .lambda h u := by
      unfold atomic at atom
      split at atom
      · rw [value] at read
        split at read <;> try contradiction
        split at read <;> try contradiction
        obtain ⟨_,rfl,_,_⟩ := storeReference read
        simp
      · rw [value] at read
        split at read <;> try contradiction
        split at read <;> try contradiction
        cases Except.ok.inj read
        simp
      · contradiction
    intro saved
    rw [atomic_store atom]
    exact ⟨_,_,rfl,.push _ _,.leaf _,table_push seen saved,.other other⟩
  | head direct _ ih =>
    rw [direct.read] at read
    obtain ⟨fields,seen,terminal⟩ := bind_ok read
    split at terminal <;> try contradiction
    rename_i t selected
    cases Except.ok.inj terminal
    intro saved
    obtain ⟨qs,next,ok,more,display,ds⟩ := storedAll (fun a mem => ih a mem) seen saved
    refine ⟨_,next,?_,more,.head (.inr direct) display,.operation ds selected,.other (by simp)⟩
    rw [store,runAfter ok]
    rfl
  | apply _ _ fn ih =>
    rw [value] at read
    obtain ⟨⟨q,f⟩,first,tail⟩ := bind_ok read
    obtain ⟨fields,seen,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    intro saved
    obtain ⟨r,mid,h₁,e₁,d₁,m₁,_⟩ := fn first saved
    obtain ⟨qs,last,h₂,e₂,d₂,m₂⟩ := storedAll (fun a mem => ih a mem) seen mid
    refine ⟨_,last,?_,e₁.trans e₂,.head (.inl rfl) (List.forall_mem_cons.mpr ⟨d₁,d₂⟩),
      .spine (m₁.keep e₂) m₂,.other (by simp)⟩
    rw [store,runAfter h₁,runAfter h₂]
    rfl
  | @bind tag hint body bound fresh _ ih =>
    have notApp : tag ≠ "@apply" := by
      rintro rfl
      have bad : SourceOperands.binder "@apply" = .error "expected a binder" := by
        have miss : "@apply".endsWith "." = false := by
          rw [String.endsWith_eq_endsWith_toSlice,String.Slice.endsWith_string_eq_false_iff,
            String.copy_toSlice]
          decide
        simp [SourceOperands.binder,miss]
        rfl
      rw [bad] at bound
      contradiction
    rw [value.eq_8 _ _ _ _ _ notApp] at read
    obtain ⟨name,nameOk,tail⟩ := bind_ok read
    cases Except.ok.inj (bound.symm.trans nameOk)
    obtain ⟨⟨q,t⟩,inside,eq⟩ := bind_ok tail
    cases Except.ok.inj eq
    intro saved
    obtain ⟨r,last,ok,more,display,d,hints⟩ := ih inside saved
    rw [table_under _ _ fresh] at d
    refine ⟨.lambda hint r,last,?_,more,.bind display,.bind d,hints.bind hint⟩
    rw [store.eq_4 _ _ _ notApp,bound]
    dsimp only
    rw [runAfter ok]
    rfl
  | @group count body _ ih =>
    rw [value] at read
    obtain ⟨⟨q,t⟩,first,tail⟩ := bind_ok read
    obtain ⟨k,width,next⟩ := bind_ok tail
    obtain ⟨r,seen,eq⟩ := bind_ok next
    cases Except.ok.inj eq
    intro saved
    obtain ⟨u,last,ok,more,display,d,hints⟩ := ih first saved
    obtain ⟨p,grouped,shape,meaning,printed⟩ := hints.grouped seen d display
    refine ⟨p,last,?_,more,printed,meaning,shape⟩
    rw [store.eq_6,runAfter ok,width]
    change (liftM (SourceOperands.group k u) : Save Pattern).run last = _
    rw [grouped]
    rfl

theorem storeOperands (syntaxOk : ∀ a ∈ xs, Operand T a)
    (read : values T n names xs = .ok fields) :
    ∃ ps saved, (storeAll names xs).run #[] = .ok (ps,saved) ∧
      (∀ p ∈ ps, Display T true p) ∧
      List.Forall₂ (Denotes T.entry (table T n names saved)) ps (fields.map Prod.snd) := by
  obtain ⟨ps,saved,ok,_,display,ds⟩ := storedAll (fun a mem => (syntaxOk a mem).stored)
    read #[]
  exact ⟨ps,saved,ok,display,ds⟩

#print axioms storeOperands

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
