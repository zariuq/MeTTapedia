module

public import Mettapedia.Logic.TierZero.InterpretationFiring
public import Mettapedia.Logic.TierZero.MetagraphInterpretation
public import Mettapedia.Languages.Micromath.SharedChecking

/-! # Interpretations of static superposition theories

Relabel binary operation symbols while fixing the two projections. Selected
axioms must map to licensed target axioms. The seven equations of each
superposition guard are preserved, so an interpretation implements the actual
source rules. Reflection requires additional evidence: identifying distinct
operations can turn an underivable equation into reflexivity.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.SuperpositionInterpretation
open Mettapedia.Languages.Micromath Mettapedia.Logic.TierZero.PresentationTransport
open Mettapedia.Languages

structure SymbolMap where
  map : Symbol → Symbol
  fst : map 0 = 0
  snd : map 1 = 1

def act (f : SymbolMap) (c : Claim) : Claim :=
  ⟨f.map c.out,f.map c.f,f.map c.x,f.map c.y⟩

def reduct {D : Type*} (f : SymbolMap) (model : Assignment D) : Assignment D :=
  fun i => model (f.map i)

theorem reduct_projects {D : Type*} (f : SymbolMap) (model : Assignment D) (p : Projects model) :
    Projects (reduct f model) :=
  ⟨by simpa [reduct,f.fst] using p.first,by simpa [reduct,f.snd] using p.second⟩

theorem satisfaction {D : Type*} (f : SymbolMap) (model : Assignment D) (c : Claim) :
    Holds model (act f c) ↔ Holds (reduct f model) c := Iff.rfl

theorem rule_image (f : SymbolMap) (ax bx : List Claim)
    (basis : ∀ a ∈ ax, act f a ∈ bx) {ps : List Claim} {c : Claim}
    (r : Checking.RuleInstance ax ps c) : Checking.RuleInstance bx (ps.map (act f)) (act f c) := by
  cases r with
  | assumption h => exact .assumption (basis _ h)
  | projectionFirst a b => simpa [act,projectionFirst,f.fst] using
      Checking.RuleInstance.projectionFirst (axioms := bx) (f.map a) (f.map b)
  | projectionSecond a b => simpa [act,projectionSecond,f.snd] using
      Checking.RuleInstance.projectionSecond (axioms := bx) (f.map a) (f.map b)
  | reflexivity a => simpa [act,reflexivity,f.fst,f.snd] using
      Checking.RuleInstance.reflexivity (axioms := bx) (f.map a)
  | substitute1 a b c d h =>
    apply Checking.RuleInstance.substitute1 (act f a) (act f b) (act f c) (act f d)
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨congrArg f.map h1,congrArg f.map h2,congrArg f.map h3,congrArg f.map h4,
      congrArg f.map h5,congrArg f.map h6,congrArg f.map h7⟩
  | substitute2 a b c d h =>
    apply Checking.RuleInstance.substitute2 (act f a) (act f b) (act f c) (act f d)
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨congrArg f.map h1,congrArg f.map h2,congrArg f.map h3,congrArg f.map h4,
      congrArg f.map h5,congrArg f.map h6,congrArg f.map h7⟩

private theorem sub1_image (f : SymbolMap) (a b c d out : Claim)
    (ok : substitute1? a b c d = some out) :
    substitute1? (act f a) (act f b) (act f c) (act f d) = some (act f out) := by
  unfold substitute1? at *
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    simp [Substitute1Guard,act,h1,h2,h3,h4,h5,h6,h7]
  · contradiction

private theorem sub2_image (f : SymbolMap) (a b c d out : Claim)
    (ok : substitute2? a b c d = some out) :
    substitute2? (act f a) (act f b) (act f c) (act f d) = some (act f out) := by
  unfold substitute2? at *
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    simp [Substitute2Guard,act,h1,h2,h3,h4,h5,h6,h7]
  · contradiction

theorem witness_image (f : SymbolMap) (ax bx : List Claim) (basis : ∀ a ∈ ax, act f a ∈ bx)
    (tag : Checking.RuleTag) (ps : List Claim) (c : Claim) (ok : Checking.validate ax tag ps c = true) :
    Checking.validate bx tag (ps.map (act f)) (act f c) = true := by
  cases tag with
  | assumption =>
    obtain ⟨rfl,h⟩ := of_decide_eq_true ok
    exact decide_eq_true ⟨rfl,basis _ h⟩
  | projectionFirst | projectionSecond | reflexivity =>
    obtain ⟨rfl,e⟩ := of_decide_eq_true ok
    apply decide_eq_true
    exact ⟨rfl,by rw [e]; simp [act,projectionFirst,projectionSecond,reflexivity,f.fst,f.snd]⟩
  | substitute1 =>
    match ps with
    | [a,b,x,d] => exact decide_eq_true (sub1_image f a b x d c (of_decide_eq_true ok))
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => contradiction
  | substitute2 =>
    match ps with
    | [a,b,x,d] => exact decide_eq_true (sub2_image f a b x d c (of_decide_eq_true ok))
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => contradiction

def translateRow {O : Type*} (f : SymbolMap) (n : SharedChecking.Node O) : SharedChecking.Node O :=
  {n with conclusion := act f n.conclusion}

/-- The receiving theory has the next theory key. The four ordered evidence
marks are the operation symbols in the submitted equation. -/
def diagram (O : Type*) (f : SymbolMap) :
    MetagraphReplay.Interpretation Nat Claim Checking.RuleTag O Symbol Nat Claim Checking.RuleTag O Symbol :=
  ⟨Nat.succ,act f,id,id,f.map⟩

def ports : MetagraphReplay.Schema Claim Checking.RuleTag Symbol :=
  fun _ c => [c.out,c.f,c.x,c.y]

theorem replay_image {O : Type*} (f : SymbolMap) (ax bx : List Claim) (basis : ∀ a ∈ ax, act f a ∈ bx)
    (rs : List (SharedChecking.Node O)) (before after : Array Claim)
    (ok : DerivationGraph.replayFrom (Checking.interface ax) before rs = some after) :
    DerivationGraph.replayFrom (Checking.interface bx) (before.map (act f)) (rs.map (translateRow f)) =
      some (after.map (act f)) :=
  MetagraphReplay.Interpretation.node_image (Checking.interface ax) (Checking.interface bx)
    (diagram O f) (witness_image f ax bx basis) rs before after ok

private theorem undo (f g : SymbolMap) (sectionMap : Function.LeftInverse g.map f.map) (c : Claim) :
    act g (act f c) = c := by cases c; simp [act,sectionMap _]

/-- At a retracting symbol interpretation the two actual source checkers agree
on the entire metagraph, including every rejection and the order of its outputs. -/
theorem metagraph_square {O : Type*} (f g : SymbolMap) (sectionMap : Function.LeftInverse g.map f.map)
    (ax bx : List Claim) (forward : ∀ a ∈ ax, act f a ∈ bx) (back : ∀ b ∈ bx, act g b ∈ ax)
    (key : Nat) (cache : Array Claim) (vs : List (MetagraphReplay.Vertex Nat Claim Checking.RuleTag O Symbol)) :
    MetagraphReplay.replay (Checking.interface bx) (key+1) ports (cache.map (act f))
        (vs.map (diagram O f).mapVertex) =
      (MetagraphReplay.replay (Checking.interface ax) key ports cache vs).map (Array.map (act f)) := by
  apply MetagraphReplay.Interpretation.replay_square (Checking.interface ax) (Checking.interface bx)
      (diagram O f) ports ports _ Nat.succ_injective sectionMap.injective _ key cache vs
  · intro w j; rfl
  · intro w ps j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro valid
      have reflected := witness_image g bx ax back w (ps.map (act f)) (act f j) valid
      have restore (qs : List Claim) : (qs.map (act f)).map (act g) = qs := by
        induction qs with
        | nil => rfl
        | cons h t ih => simp only [List.map_cons,undo f g sectionMap,ih]
      rw [restore,undo f g sectionMap] at reflected
      exact reflected
    · exact witness_image f ax bx forward w ps j

abbrev pres (ax : List Claim) := ofWitness (Checking.interface ax)

def translation (f : SymbolMap) (ax bx : List Claim) (basis : ∀ a ∈ ax, act f a ∈ bx) :
    Pushout.Translation (pres ax) (pres bx) := by
  refine InterpretationFiring.ofRules (act f) ?_
  intro r a ps c ok
  change (if (Checking.interface ax).isInstance r a.1 a.2 then some a else none) = some (ps,c) at ok
  split at ok
  · rename_i valid
    obtain rfl := Option.some.inj ok
    obtain ⟨w, hw⟩ := (Checking.interface bx).complete _ _
      (rule_image f ax bx basis ((Checking.interface ax).sound _ _ _ valid))
    apply Derivable.rule (r := w) (a := (ps.map (act f),act f c)) (ps := ps.map (act f))
    · change (if (Checking.interface bx).isInstance w (ps.map (act f)) (act f c) then _ else _) = _
      rw [hw]; rfl
    · intro p member _
      apply Derivable.hyp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨q,mem_obligations.mpr ⟨hq,rfl⟩,rfl⟩
  · contradiction

/-- Renaming with a licensed retraction reflects open judgments as well. -/
theorem reflects_of_section (f g : SymbolMap) (ax bx : List Claim)
    (back : ∀ b ∈ bx, act g b ∈ ax) (sectionMap : Function.LeftInverse g.map f.map) :
    Reflects (pres ax) (pres bx) (act f) := by
  intro Γ j h
  have inv (c : Claim) : act g (act f c) = c := by cases c; simp [act, sectionMap _]
  have transported := (translation g bx ax back).property _ _ h
  change Derivable (pres ax) ((Γ.map (act f)).map (act g)) (act g (act f j)) at transported
  have restore (ps : List Claim) : (ps.map (act f)).map (act g) = ps := by
    induction ps with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons, inv, ih]
  exact (restore Γ ▸ inv j ▸ transported)

def merge : SymbolMap := ⟨fun i => if i = 3 then 2 else i,rfl,rfl⟩

def separate : Assignment Bool
  | 0 => fun a _ => a
  | 1 => fun _ b => b
  | 2 => fun _ _ => false
  | _ => fun _ _ => true

theorem merge_loses_reflection :
    ¬ Micromath.Derives ∅ (symbolEquality 2 3) ∧
      Micromath.Derives ∅ (act merge (symbolEquality 2 3)) := by
  constructor
  · intro d
    have sound := derives_sound (axioms := (∅ : Set Claim)) separate ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (fun _ m => False.elim (Set.notMem_empty _ m)) d
    exact Bool.noConfusion (sound false false)
  · exact .reflexivity 2

/-- Identifying two operation symbols preserves the source text's shape but
turns the same invalid reflexivity witness into a licensed target witness. -/
theorem merged_graph_loses_refusal :
    let n : SharedChecking.Node Nat := ⟨symbolEquality 2 3,.reflexivity,[],18⟩
    let v := MetagraphReplay.decorate 0 ports (fun _ => [0]) n
    MetagraphReplay.replay (Checking.interface []) 0 ports #[] [v] = none ∧
      MetagraphReplay.replay (Checking.interface []) 1 ports #[] [(diagram Nat merge).mapVertex v] =
        some #[reflexivity 2] := by decide +kernel

#print axioms metagraph_square
#print axioms merged_graph_loses_refusal
end Mettapedia.Logic.TierZero.Adequacy.SuperpositionInterpretation
