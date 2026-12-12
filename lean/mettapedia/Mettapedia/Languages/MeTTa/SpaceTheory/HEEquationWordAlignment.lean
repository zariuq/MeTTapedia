module

public import Mettapedia.Languages.MeTTa.HE.ContextualData
public import Mettapedia.Languages.MeTTa.SpaceTheory.HETraceExtension
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment

/-! # One name correspondence for an ordered HE equation transcript

The declaration ID, address and the raw stored equation are literal. Only
opened syntax and binding records change namespace. A prior correspondence
may include names of other still-live alternatives. The checker extends
its finite graph; it need not keep an arbitrary earlier permutation on
names nobody has yet observed. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationWordAlignment
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Steps (EquationWork)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation.ScopeObservation (typeVars_renameTypeVars renameTypeVars_congr_on_typeVars)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_id)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings renameBindings_id renameBindings_perm_inverse)
open Spec.Bindings.ScopeObservation (renameTypeVars_perm_inverse)
open Spec.Eval.Renaming (unify_candidate)
open Spec.Eval.Steps (UnifyCandidateRel)
open HEWorldStepRenaming.TraceExtension (bindingNames assignmentNames bindings_agree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Address)
abbrev Moves := NameAlignment.Word String
abbrev Item (O : Type) := O × Address O × EquationWork
variable {O : Type}

def opened (p : Equiv.Perm String) (w : EquationWork) : EquationWork :=
  {w with pattern := renameTypeVars p w.pattern, body := renameTypeVars p w.body,
          bindings := renameBindings p w.bindings}
def act (p : Equiv.Perm String) (e : Item O) : Item O := (e.1,e.2.1,opened p e.2.2)
def data (e : Item O) := (e.1,e.2.1,ContextualData.equationWorkData e.2.2)
def names (e : Item O) := typeVars e.2.2.pattern ++ typeVars e.2.2.body ++ bindingNames e.2.2.bindings

theorem data_injective : Function.Injective (data (O := O)) := by
  rintro ⟨i,d,w⟩ ⟨j,t,v⟩ h
  obtain ⟨rfl,rest⟩ := Prod.mk.inj h
  obtain ⟨rfl,hw⟩ := Prod.mk.inj rest
  exact congrArg (fun z => (i,d,z)) (ContextualData.equationWorkData_injective hw)

private theorem record_names (p : Equiv.Perm String) (b : Bindings) :
    bindingNames (renameBindings p b) = (bindingNames b).map p := by
  simp [bindingNames,assignmentNames,renameBindings,List.flatMap_map,List.map_flatMap,
    typeVars_renameTypeVars]

theorem names_act (p : Equiv.Perm String) (e : Item O) :
    names (act p e) = (names e).map p := by
  simp [names,act,opened,record_names,typeVars_renameTypeVars]

theorem act_agrees (p q : Equiv.Perm String) (e : Item O)
    (same : ∀ a ∈ names e, p a = q a) : act p e = act q e := by
  rcases e with ⟨i,d,w⟩
  have hp := renameTypeVars_congr_on_typeVars w.pattern (fun a h => same a (by simp [names,h]))
  have hb := renameTypeVars_congr_on_typeVars w.body (fun a h => same a (by simp [names,h]))
  have hr := bindings_agree p q w.bindings (fun a h => same a (by simp [names,h]))
  simp [act,opened,hp,hb,hr]

abbrev History := List (String × String)
def extendsOn (p : Equiv.Perm String) (old : History) := ∀ pair ∈ old, p pair.1 = pair.2
def enter (id : Nat → O) (dst : Address O)
    (ws : List EquationWork) : List (Item O) := ws.map (fun w => (id w.position,dst,w))

def align [DecidableEq O] (protected_ : Finset String) (old : History)
    (xs ys : List (Item O)) : Option Moves := do
  let ms ← NameAlignment.align protected_ (old.map Prod.fst ++ xs.flatMap names)
    (old.map Prod.snd ++ ys.flatMap names)
  let actual := xs.map (act (NameAlignment.perm ms))
  if actual.map data = ys.map data then some ms else none

theorem sound [DecidableEq O] {F : Finset String} {old : History} {xs ys : List (Item O)} {ms : Moves}
    (h : align F old xs ys = some ms) :
    NameAlignment.Fixes (NameAlignment.perm ms) F ∧ extendsOn (NameAlignment.perm ms) old ∧
      xs.map (act (NameAlignment.perm ms)) = ys := by
  unfold align at h
  cases a : NameAlignment.align F (old.map Prod.fst ++ xs.flatMap names) (old.map Prod.snd ++ ys.flatMap names) with
  | none => simp [a] at h
  | some m =>
    simp only [a] at h
    change (if (xs.map (act (NameAlignment.perm m))).map data = ys.map data then some m else none) = some ms at h
    split at h
    · rename_i eq
      obtain rfl := Option.some.inj h
      obtain ⟨word,fix⟩ := NameAlignment.sound _ _ _ a
      have prior := congrArg (List.take old.length) word
      simp [List.map_append,List.map_map] at prior
      exact ⟨fix,fun ⟨x,y⟩ hxy => prior x y hxy,List.map_injective_iff.mpr data_injective eq⟩
    · contradiction

theorem exact_alignment [DecidableEq O] (F : Finset String) (old : History) (xs ys : List (Item O)) :
    (align F old xs ys).isSome = true ↔ ∃ p : Equiv.Perm String,
      NameAlignment.Fixes p F ∧ extendsOn p old ∧ xs.map (act p) = ys := by
  constructor
  · intro h; obtain ⟨ms,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,sound ok⟩
  · rintro ⟨p,fix,oldOK,rfl⟩
    have prior : (old.map Prod.fst).map p = old.map Prod.snd := by
      rw [List.map_map]; exact List.map_eq_map_iff.mpr oldOK
    have tail : (xs.flatMap names).map p = (xs.map (act p)).flatMap names := by
      simp [List.map_flatMap,List.flatMap_map,names_act]
    have word : (old.map Prod.fst ++ xs.flatMap names).map p =
        old.map Prod.snd ++ (xs.map (act p)).flatMap names := by rw [List.map_append,prior,tail]
    obtain ⟨ms,a⟩ := Option.isSome_iff_exists.mp (NameAlignment.complete F _ _ p word fix)
    have all := (NameAlignment.sound _ _ _ a).1
    have eq : ((old.map Prod.fst ++ xs.flatMap names).map (NameAlignment.perm ms)) =
        (old.map Prod.fst ++ xs.flatMap names).map p := by simpa only [List.map_append,prior,tail] using all
    have same := List.map_eq_map_iff.mp eq
    have action : xs.map (act (NameAlignment.perm ms)) = xs.map (act p) := by
      apply List.map_congr_left; intro e he
      exact act_agrees _ _ e (fun x hx => same _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,hx⟩)))
    simp [align,a,action]

/-- Before running a planned match there are no returned caller bindings.
The declaration and occurrence stay literal; the preparer supplies just the
new head and body. Both operands must use the same local name correspondence. -/
def preparedOffer (owner : O) (at_ : Address O) (rank : Nat) (left right pattern body : Atom) :
    Item O :=
  (owner,at_,⟨rank,left,right,pattern,body,Bindings.empty⟩)

def checkPrepared [DecidableEq O] (protected_ : Finset String) (owner : O) (at_ : Address O)
    (rank : Nat) (left right pattern body : Atom) : Option Moves :=
  align protected_ []
    [preparedOffer owner at_ rank left right left right]
    [preparedOffer owner at_ rank left right pattern body]

theorem prepared_iff_common [DecidableEq O] (protected_ : Finset String) (owner : O)
    (at_ : Address O) (rank : Nat) (left right pattern body : Atom) :
    (checkPrepared protected_ owner at_ rank left right pattern body).isSome = true ↔
      ∃ p : Equiv.Perm String, NameAlignment.Fixes p protected_ ∧
        renameTypeVars p left = pattern ∧ renameTypeVars p right = body := by
  rw [checkPrepared,exact_alignment]
  constructor
  · rintro ⟨p,fix,_,both⟩
    have same := List.singleton_inj.mp (by simpa only [List.map_singleton] using both)
    exact ⟨p,fix,congrArg (fun e : Item O => e.2.2.pattern) same,
      congrArg (fun e : Item O => e.2.2.body) same⟩
  · rintro ⟨p,fix,headOK,bodyOK⟩
    refine ⟨p,fix,by simp [extendsOn],?_⟩
    simp [act,opened,preparedOffer,headOK,bodyOK,renameBindings,Bindings.empty]

/-- The accepted plan transports every surviving match and merge through
the same renaming as its body. The query and its incoming constraints
retain their caller identities. No evaluation of the body is involved. -/
theorem prepared_candidates [DecidableEq O] (protected_ : Finset String) (owner : O)
    (at_ : Address O) (rank : Nat) (left right pattern body target : Atom) (incoming : Bindings)
    (caller : ∀ name ∈ typeVars target ++ bindingNames incoming, name ∈ protected_)
    (accepted : (checkPrepared protected_ owner at_ rank left right pattern body).isSome = true) :
    ∃ p : Equiv.Perm String, NameAlignment.Fixes p protected_ ∧ renameTypeVars p right = body ∧
      ∀ output, UnifyCandidateRel target left incoming output ↔
        UnifyCandidateRel target pattern incoming (renameBindings p output) := by
  obtain ⟨p,fix,headOK,bodyOK⟩ := (prepared_iff_common ..).mp accepted
  have targetOK : renameTypeVars p target = target := by
    calc
      renameTypeVars p target = renameTypeVars id target :=
        renameTypeVars_congr_on_typeVars target fun name mem =>
          fix name (caller name (List.mem_append_left _ mem))
      _ = target := renameTypeVars_id target
  have incomingOK : renameBindings p incoming = incoming := by
    have same := bindings_agree p (Equiv.refl String) incoming fun name mem =>
      fix name (caller name (List.mem_append_right _ mem))
    exact same.trans (renameBindings_id incoming)
  refine ⟨p,fix,bodyOK,fun output => ⟨?_,?_⟩⟩
  · intro step
    simpa only [targetOK,headOK,incomingOK] using unify_candidate p step
  · intro step
    have renamed : UnifyCandidateRel (renameTypeVars p target) (renameTypeVars p left)
        (renameBindings p incoming) (renameBindings p output) := by
      simpa only [targetOK,headOK,incomingOK] using step
    simpa only [renameTypeVars_perm_inverse,renameBindings_perm_inverse] using
      unify_candidate p.symm renamed

namespace PreparedControls

def addr : Address Nat := (0,[])
def left := Atom.expression [.symbol "call", .var "x"]
def right := Atom.expression [.symbol "out", .var "x", .var "y"]
def headPlan := Atom.expression [.symbol "call", .var "second"]
def goodBody := Atom.expression [.symbol "out", .var "second", .var "first"]
def splitBody := Atom.expression [.symbol "out", .var "first", .var "second"]
def literal := Atom.symbol "held"

theorem common_permutation :
    (checkPrepared ∅ 0 addr 0 left right headPlan goodBody).isSome = true := by
  decide_cbv

/-- The two separate checks succeed; their renamings disagree on the name
shared by the source head and body. The actual one-pass check refuses. -/
theorem separate_checks_are_insufficient :
    (checkPrepared ∅ 0 addr 0 left literal headPlan literal).isSome = true ∧
    (checkPrepared ∅ 0 addr 0 literal right literal splitBody).isSome = true ∧
    checkPrepared ∅ 0 addr 0 left right headPlan splitBody = none := by
  decide_cbv

end PreparedControls

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationWordAlignment
