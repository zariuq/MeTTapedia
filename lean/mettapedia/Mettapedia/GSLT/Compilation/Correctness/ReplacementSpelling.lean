module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementBlocks

/-!
# Visible names and the typing judgment

The declaration map remembers field origins for proof transport. The
grammar shown to a client uses the names of the latest declaration.
The two views admit exactly the same typed patterns. The representation
of a binder and the wrapper of a collection are material to this law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.SignatureInterpretation (paramName)
open LanguageDef.ModuleSource.PositionalReplacement (display nameField)
open LanguageDef.ModuleSource.ReplacementTransport (raw_term_member)

def Respells (before after : GrammarRule) :=
  ∃ words : List String, words.length = before.params.length ∧ after = display words before

private theorem round_trip (ps : List TermParam) (ws : List String) (same : ws.length = ps.length) :
    List.zipWith nameField (ps.map paramName) (List.zipWith nameField ws ps) = ps := by
  induction ps generalizing ws with
  | nil => rfl
  | cons p ps ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [List.length_cons,Nat.succ.injEq] at same
      simp only [List.map_cons,List.zipWith_cons_cons,ih ws same,
        PositionalReplacement.name_roundtrip]

theorem Respells.symm {g h : GrammarRule} (step : Respells g h) : Respells h g := by
  obtain ⟨words,size,rfl⟩ := step
  exact ⟨g.params.map paramName,by simp [display,size],by simp [display,round_trip _ _ size]⟩

theorem Respells.bare {g h : GrammarRule} (step : Respells g h) {name c t}
    (shape : g.bareParams = [.simple name (.collection c t)]) :
    ∃ n, h.bareParams = [.simple n (.collection c t)] := by
  obtain ⟨words,size,rfl⟩ := step
  unfold GrammarRule.bareParams at shape
  cases mode : g.collectionRepresentation with
  | wrapped => simp [mode] at shape
  | bare =>
    simp [mode] at shape
    rw [shape] at size
    obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp size
    exact ⟨w,by simp [display,GrammarRule.bareParams,mode,shape,nameField]⟩

theorem Respells.uses {g h : GrammarRule} (step : Respells g h)
    (bare : UsesBareCollection g) : UsesBareCollection h := by
  obtain ⟨_,c,t,shape⟩ := bare
  obtain ⟨n,eq⟩ := step.bare shape
  exact ⟨n,c,t,eq⟩

def Covers (source target : Syntax.LanguageDef.Source) :=
  ∀ g ∈ source.terms, ∃ h ∈ target.terms, Respells g h

theorem spine {l : Syntax.LanguageDef.Source} {f Γ} {xs : List Pattern} {ps : List TermParam}
    (args : ArgumentsHaveTypes l f Γ xs ps) (ws : List String) (size : ws.length = ps.length) :
    ArgumentsHaveTypes l f Γ xs (List.zipWith nameField ws ps) := by
  induction xs generalizing ps ws with
  | nil => cases args; rw [List.zipWith_nil_right]; exact .nil
  | cons x xs ih =>
    cases args with
    | @cons _ _ _ p ps _ represented ty body tail =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        simp only [List.length_cons,Nat.succ.injEq] at size
        rw [List.zipWith_cons_cons]
        have rep : MatchesParameterRepresentation (nameField w p) x := by
          cases p <;> cases x <;> exact represented
        have same : parameterType? (nameField w p) = parameterType? p := by
          cases p with
          | simple => rfl
          | abstractionNamed _ _ type => cases type <;> rfl
          | multiAbstractionNamed _ _ type =>
            cases type with
            | arrow domain _ => cases domain <;> rfl
            | _ => rfl
        exact .cons rep (same.trans ty) body (ih tail ws size)

variable {src dst : Syntax.LanguageDef.Source} {F : FreeTypeContext} {Γ : List TypeExpr}

mutual
  theorem Covers.typed (map : Covers src dst) {Γ : List TypeExpr} {p : Pattern} {t : TypeExpr}
      (proof : HasType src F Γ p t) : HasType dst F Γ p t := by
    cases proof with
    | bvar atSlot => exact .bvar atSlot
    | fvar lookup => exact .fvar lookup
    | @constructor _ rule _ mem rep args =>
      obtain ⟨h,known,step⟩ := map _ mem
      have mode := mt step.symm.uses rep
      obtain ⟨words,size,rfl⟩ := step
      exact .constructor (rule := display words rule) known mode (spine (map.arguments args) words size)
    | lambda p => exact .lambda (map.typed p)
    | multiLambda p => exact .multiLambda (map.typed p)
    | subst p q => exact .subst (map.typed p) (map.typed q)
    | collection xs => exact .collection (map.elements xs)
    | @collectionConstructor _ rule _ _ _ _ _ mem shape xs =>
      obtain ⟨h,known,step⟩ := map _ mem
      obtain ⟨_,out⟩ := step.bare shape
      obtain ⟨words,_,rfl⟩ := step
      exact .collectionConstructor (rule := display words rule) known out (map.elements xs)
  termination_by sizeOf p

  theorem Covers.arguments (map : Covers src dst) {Γ : List TypeExpr} {ps : List Pattern} {ts : List TermParam}
      (args : ArgumentsHaveTypes src F Γ ps ts) : ArgumentsHaveTypes dst F Γ ps ts := by
    cases args with
    | nil => exact .nil
    | cons rep exp p tail => exact .cons rep exp (map.typed p) (map.arguments tail)
  termination_by sizeOf ps

  theorem Covers.elements (map : Covers src dst) {Γ : List TypeExpr} {ps : List Pattern} {t : TypeExpr}
      (args : ElementsHaveType src F Γ ps t) : ElementsHaveType dst F Γ ps t := by
    cases args with
    | nil => exact .nil _ _
    | cons p tail => exact .cons (map.typed p) (map.elements tail)
  termination_by sizeOf ps
end

def Scope.expose (s : Scope) (item : Item) : Option Item := do
  let .term g := item.body | return item
  guard ((s.visible item.origin g).length = g.params.length)
  return {item with body := .term (s.view item.origin g)}

def Scope.written (s : Scope) : Option Value := do
  return {s.grammar with entries := ← s.grammar.entries.mapM s.expose}

private theorem exposed {s : Scope} {a b : Item} (ok : s.expose a = some b) :
    (∀ g, a.body = .term g → ∃ h, b.body = .term h ∧ Respells g h) ∧
    (∀ h, b.body = .term h → ∃ g, a.body = .term g ∧ Respells h g) := by
  unfold Scope.expose at ok
  cases hx : a.body <;> rw [hx] at ok <;> try
    (cases ok; simp [hx])
  rename_i g
  simp only [guard] at ok
  split at ok
  · rename_i size
    cases ok
    have step : Respells g (s.view a.origin g) := ⟨_,size,rfl⟩
    constructor
    · intro r hr
      cases hr
      exact ⟨_,rfl,step⟩
    · intro r hr
      cases hr
      exact ⟨_,rfl,step.symm⟩
  · contradiction

private theorem paired {X : Type} {R : X → X → Prop} {xs ys : List X}
    (pairs : List.Forall₂ R xs ys) (x : X) (mem : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction pairs with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.head _,head⟩
    obtain ⟨y,found,ok⟩ := ih tail
    exact ⟨_,.tail _ found,ok⟩

theorem Scope.written_iff {s : Scope} {v : Value} (formed : s.written = some v)
    (name : String) (p : Pattern) (t : TypeExpr) :
    HasType (flattenRaw name v) F Γ p t ↔ HasType (flattenRaw name s.grammar) F Γ p t := by
  obtain ⟨items,rows,eq⟩ := Option.bind_eq_some_iff.mp formed
  cases eq
  have matched := List.mapM_eq_some_iff_forall₂.mp rows
  constructor
  · apply Covers.typed
    intro g mem
    obtain ⟨x,seen,body⟩ := (raw_term_member _ _ _).mp mem
    obtain ⟨y,there,ok⟩ := paired matched.flip x seen
    obtain ⟨r,out,step⟩ := (exposed ok).2 g body
    exact ⟨r,(raw_term_member _ _ _).mpr ⟨y,there,out⟩,step⟩
  · apply Covers.typed
    intro g mem
    obtain ⟨x,seen,body⟩ := (raw_term_member _ _ _).mp mem
    obtain ⟨y,there,ok⟩ := paired matched x seen
    obtain ⟨r,out,step⟩ := (exposed ok).1 g body
    exact ⟨r,(raw_term_member _ _ _).mpr ⟨y,there,out⟩,step⟩

/-- Clients may check the written source and receiving terms directly.
The persistent keys never become names of free or bound variables. -/
theorem typed_written {s final : Scope} {initial result : Value}
    {a : Mettapedia.Languages.MeTTa.OSLFCore.Atom} {ops : List Operation}
    {p : Pattern} {T : TypeExpr} (name : String)
    (fromSource : s.written = some initial)
    (toTarget : final.written = some result)
    (compiled : compileBlock s a = some (final,ops))
    (coherent : ReplacementTransport.TermLabelsCoherent s.grammar)
    (valid : LanguageDef.ModuleAlgebra.Valid s.grammar.entries.toFinset)
    (input : HasType (flattenRaw name initial) F Γ p T) :
    HasType (flattenRaw name result) F Γ (transfer ops p) T := by
  obtain ⟨_,_,_,mapped⟩ := typed_block compiled coherent valid name
  exact (Scope.written_iff toTarget _ _ _).mpr
    (mapped ((Scope.written_iff fromSource _ _ _).mp input))

#print axioms typed_written
#print axioms Scope.written_iff

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed
