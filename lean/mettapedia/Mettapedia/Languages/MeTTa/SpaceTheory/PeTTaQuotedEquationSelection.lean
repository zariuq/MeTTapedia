module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch

/-! # From a stored equation occurrence to a word of inert data
At an entered user call, matching is PeTTa's matching. When *each selected*
body is a quotation, it returns the instantiated payload in its own binding
environment without evaluating that payload. This is a partial specialization:
a miss, a nonquotation, and a selected empty collection are different cases.
The general evaluator still handles effects and non-data bodies. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaQuotedEquationSelection
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (applySubst Subst)
open PeTTaStoredApplication (Hit hits activate dispatch)
open SpaceSemantics (Program matchValue)

def literal : Atom → Option Atom
  | .expression [.symbol "quote",t] => some t
  | _ => none

theorem literal_exact (body data_ : Atom) :
    literal body=some data_ ↔ body=.expression [.symbol "quote",data_] := by
  constructor
  · intro h; unfold literal at h; split at h
    · cases h; rfl
    · contradiction
  · rintro rfl; rfl

def returnAt (h : Hit) :=
  (literal h.equation.body).map (fun a => (h.id,applySubst h.bindings a))

def word (atoms : List Atom) (head : String) (values : List Atom) : Option (List (Nat × Atom)) :=
  match hits atoms head values with
  | [] => none
  | h::hs => (h::hs).mapM returnAt

theorem entry_word (atoms : List Atom) (head : String) (vs : List Atom) (offers : List (Nat × Atom)) :
    word atoms head vs=some offers ↔ (hits atoms head vs)≠[] ∧
      List.Forall₂ (fun h x => ∃ a, h.equation.body=.expression [.symbol "quote",a] ∧
        x=(h.id,applySubst h.bindings a)) (hits atoms head vs) offers := by
  have all_ (hs : List Hit) (out : List (Nat × Atom)) :
      hs.mapM returnAt=some out ↔ List.Forall₂ (fun h x => ∃ a, h.equation.body=.expression [.symbol "quote",a] ∧
        x=(h.id,applySubst h.bindings a)) hs out := by
    induction hs generalizing out with
    | nil => cases out <;> simp
    | cons h hs ih =>
      cases eq : literal h.equation.body with
      | none =>
        have bad : ∀ a, h.equation.body ≠ .expression [.symbol "quote",a] := fun a yes => by
          have := (literal_exact _ a).mpr yes; simp_all
        cases out <;> simp [List.mapM_cons,returnAt,eq,bad]
      | some a =>
        have real := (literal_exact ..).mp eq
        cases out with
        | nil => cases tail : hs.mapM returnAt <;> simp [List.mapM_cons,returnAt,real,literal,tail]
        | cons x xs =>
          simp only [List.forall₂_cons]
          rw [← ih xs]
          cases tail : hs.mapM returnAt <;> simp [List.mapM_cons,returnAt,real,literal,tail,eq_comm]
  cases eq : hits atoms head vs with
  | nil => simp [word,eq]
  | cons h hs => simpa [word,eq] using all_ (h::hs) offers

theorem cited (atoms : List Atom) (head : String) (vs : List Atom) {offers : List (Nat × Atom)}
    (ok : word atoms head vs=some offers) {id : Nat} {data_ : Atom} (member : (id,data_) ∈ offers) :
    ∃ (h : Hit) (a src : Atom), atoms[id]?=some src ∧ PeTTaPresentation.readEquation src=some h.equation ∧
      h.equation.head=head ∧ matchValue.matchValues [] h.equation.arguments vs=some h.bindings ∧
      h.equation.body=.expression [.symbol "quote",a] ∧ applySubst h.bindings a=data_ := by
  have rel := ((entry_word ..).mp ok).2
  have pick {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
      (related : List.Forall₂ P xs ys) (y : β) (inside : y∈ys) : ∃ x ∈ xs, P x y := by
    induction related with
    | nil => cases inside
    | cons hd _ ih =>
      rcases List.mem_cons.mp inside with rfl|tail
      · exact ⟨_,List.mem_cons_self ..,hd⟩
      · obtain ⟨x,mem,ok_⟩ := ih tail
        exact ⟨x,List.mem_cons_of_mem _ mem,ok_⟩
  obtain ⟨h,in_,a,form,pair⟩ := pick rel _ member
  obtain ⟨at_,matchHead,binds⟩ := (PeTTaStoredApplication.hit_iff ..).mp in_
  obtain ⟨src,atId,dec⟩ := at_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  exact ⟨h,a,src,atId,dec,matchHead,binds,form,rfl⟩

private theorem sequence_ (program : Program) (state : Effects.State) (hs : List Hit) (out : List (Nat × Atom))
    (rel : List.Forall₂ (fun (h : Hit) x => ∃ a, h.equation.body=.expression [.symbol "quote",a] ∧
      x=(h.id,applySubst h.bindings a)) hs out) (acc : List Atom) :
    (Eval.theory program).MultiStep {state,control := .sequence (hs.map activate) acc}
      (Eval.finished state (acc++out.map Prod.snd) [] []) := by
  induction rel generalizing acc with
  | nil => simpa using (.step (Eval.step_transition rfl) (.refl _) : (Eval.theory program).MultiStep
      {state,control := .sequence [] acc} (Eval.finished state acc [] []))
  | @cons h x hs xs hx _ ih =>
    obtain ⟨a,body,rfl⟩ := hx
    apply Eval.sequence_cons_answers (middle:=state) (answers:=[applySubst h.bindings a])
    · unfold activate; rw [body]; exact Eval.quote_returns ..
    · simpa only [List.append_assoc,List.singleton_append,List.map_cons] using ih (acc++[applySubst h.bindings a])

/-- An independent run of the existing evaluator, including its whole answer
word and unmodified world. Do not evaluate a returned rule as an effect. -/
theorem application (atoms : List Atom) (head : String) (vs : List Atom) (state : Effects.State)
    (env : Subst) (index : Nat) (io : Eval.ioHead head=false) (lib : StdLib.known head=false)
    {offers : List (Nat × Atom)} (ok : word atoms head vs=some offers) :
    (Eval.theory (SpaceSemantics.index atoms)).MultiStep
      {state,control := .arguments env (.function head) [] vs index}
      (Eval.finished state (offers.map Prod.snd) [] []) := by
  obtain ⟨nonempty,rel⟩ := (entry_word ..).mp ok
  have next := PeTTaAddressedEquationBranch.schedules atoms
    {state,control := .arguments env (.function head) [] vs index} head vs rfl io lib
  refine .step (Eval.step_transition next) ?_
  cases eq : hits atoms head vs with
  | nil => exact False.elim (nonempty eq)
  | cons h hs => simpa [dispatch,eq] using sequence_ (SpaceSemantics.index atoms) state (h::hs) _ (eq ▸ rel) []

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaQuotedEquationSelection
