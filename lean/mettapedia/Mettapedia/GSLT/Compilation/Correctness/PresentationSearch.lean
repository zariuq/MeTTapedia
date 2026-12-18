module

public import Mettapedia.GSLT.Compilation.Correctness.Presentation
public import Mettapedia.Logic.OfferedDerivations
public import Mettapedia.Machines.LevinSearch.BinaryCodes
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Logic.Equiv.List

/-!
# Searching the shared proofs of a contextual presentation

A proposed local instance selects a rule occurrence and one contextual
assignment. The same assignment determines all the ports, including
the terms known only to two premises. No input direction is assumed.
The certificate lists instance numbers and ordered citations. Its reader
recovers every judgment from the presentation.

Completeness requires coverage of the observable instances, up to their
conclusion and ordered list of premises. A model may have assignments
which are indistinguishable by any particular rule. There is no need to
encode all such assignments, or to have a finite set of rule sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentationSearch

open Mettapedia.Logic
open Mettapedia.OSLF.Binding (Signature Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Machines.LevinSearch (explain explanations explain_finds exhausted_bound)

variable {S : Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
  (G : Presentation arity) (B : Frame S)

structure Choice where
  site : G.Site
  values : Assignment (G.rule site).frame.arity B.arity

variable {G B}

def Choice.conclusion (r : Choice G B) := (G.rule r.site).conclusion.instantiate r.values

def Choice.premises (r : Choice G B) := (G.rule r.site).premises.map (·.instantiate r.values)

abbrev Supply (G : Presentation arity) (B : Frame S) := Nat → Option (Choice G B)

variable (read : Supply G B)

def Covers : Prop :=
  ∀ r : Choice G B, ∃ n r', read n = some r' ∧ r'.site = r.site ∧
    r'.conclusion = r.conclusion ∧ r'.premises = r.premises

def licensed := OfferedDerivations.licensed read Choice.premises Choice.conclusion

theorem derives {j} (h : Derives (licensed read) j) : G.Holds j := by
  induction h with
  | node ps out enabled _ ih =>
    obtain ⟨_,r,_,rfl,rfl⟩ := enabled
    exact .rule r.site r.values fun p m => ih _ (List.mem_map.mpr ⟨p,m,rfl⟩)

theorem adequate (all : Covers read) (j : Judgment arity B) :
    Derives (licensed read) j ↔ G.Holds j := by
  refine ⟨derives read, ?_⟩
  intro h
  induction h with
  | rule site assignment _ ih =>
    let r : Choice G B := ⟨site,assignment⟩
    obtain ⟨n,q,got,_,answer,ports⟩ := all r
    refine .node r.premises _ ⟨n,q,got,ports,answer⟩ ?_
    intro p m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact ih a ma

variable [DecidableEq (Judgment arity B)]

def rules : RuleWitness (licensed read) :=
  OfferedDerivations.rules read Choice.premises Choice.conclusion

abbrev Instructions := OfferedDerivations.Instructions
abbrev Code := OfferedDerivations.Code

def expand := OfferedDerivations.expand read Choice.conclusion

def check := OfferedDerivations.check read Choice.premises Choice.conclusion

theorem checked {j code} (h : check read j code = true) : G.Holds j :=
  derives read (OfferedDerivations.checked read Choice.premises Choice.conclusion h)

#print axioms checked

abbrev Graph (J : Type) := OfferedDerivations.Graph J

def indices {J : Type} (graph : Graph J) : Instructions :=
  OfferedDerivations.indices graph

/-- Reconstruct every conclusion at the same cache addresses. -/
theorem reconstruction {xs : Graph (Judgment arity B)} {start finish}
    (ok : DerivationGraph.replayFrom (rules read) start xs = some finish) :
    ∃ ys, expand read (indices xs) = some ys ∧
      DerivationGraph.replayFrom (rules read) start ys = some finish :=
  OfferedDerivations.reconstruction read Choice.premises Choice.conclusion ok

theorem certificate_iff (all : Covers read) (j : Judgment arity B) :
    (∃ code, check read j code = true) ↔ G.Holds j :=
  (OfferedDerivations.certificate_iff read Choice.premises Choice.conclusion j).trans
    (adequate read all j)

/-- A concrete complete numbering. A caller may use any denser description
by providing a decoder with the same coverage. -/
def decode (bits : List Bool) : Option Code :=
  Encodable.decode (Nat.ofDigits 2 (bits.map Bool.toNat))

def encode (code : Code) :=
  (Nat.digits 2 (Encodable.encode code)).map (fun n => decide (n = 1))

theorem decode_encode (code : Code) : decode (encode code) = some code := by
  unfold decode encode
  rw [List.map_map]
  have binary (n : Nat) : ((Nat.digits 2 n).map
      (Bool.toNat ∘ fun k => decide (k = 1))) = Nat.digits 2 n := by
    refine List.map_congr_left ?_ |>.trans (List.map_id _)
    intro k h
    have le : k < 2 := Nat.digits_lt_base (by decide : 1 < 2) h
    interval_cases k <;> rfl
  rw [binary, Nat.ofDigits_digits]
  exact Encodable.encodek _

#print axioms reconstruction
#print axioms certificate_iff
#print axioms decode_encode

open Mettapedia.Machines.LevinSearch.Codes (codeLength)

omit [DecidableEq (Judgment arity B)] in
/-- A finite description of local choices is enough even for infinite
presentations. In particular any effective numbering onto choices works. -/
theorem of_onto (all : ∀ r : Choice G B, ∃ n, read n = some r) : Covers read := by
  intro r
  obtain ⟨i,h⟩ := all r
  exact ⟨i,r,h,rfl,rfl,rfl⟩

/-- Count a root request, the selected sites and the cited ports. This is
a structural measure. The cost of the local interpreter can instead be
given explicitly, for example to charge for higher-order instantiation. -/
def size (code : Code) :=
  1 + code.2.length + (code.2.map fun item => item.2.length).sum

abbrev Guide := List Bool → Option Code

/-- Local proposals and exhaustive search share one checker. Reserving
one leading bit for the complete decoder keeps even a bad guide honest. -/
def proposal (guide : Guide) : Guide
  | false :: bits => decode bits
  | other => guide other

theorem fallback (guide : Guide) (code : Code) :
    proposal guide (false :: encode code) = some code := decode_encode code

variable (guide : Guide) (cost : Code → Nat) (j : Judgment arity B)

def search (rounds : Nat) := explain (proposal guide) cost (check read j) rounds

theorem sound {rounds} (hit : (search read guide cost j rounds).isSome) : G.Holds j := by
  obtain ⟨result,_⟩ := Option.isSome_iff_exists.mp hit
  exact checked read result.property

theorem finds {bits : List Bool} {code : Code} (given : proposal guide bits = some code)
    (ok : check read j code = true) :
    let l := codeLength bits
    let deadline := l + Nat.clog 2 (cost code) + 1
    (search read guide cost j deadline).isSome ∧
      (explanations (proposal guide) cost (check read j)).cost deadline ≤
        4 * 2 ^ l * max (cost code) 1 :=
  explain_finds (proposal guide) cost (check read j) given ok

theorem lower_bound {rounds} (noneYet : search read guide cost j rounds = none)
    {bits : List Bool} {code : Code} (given : proposal guide bits = some code)
    (ok : check read j code = true) :
    rounds < codeLength bits + Nat.clog 2 (cost code) + 1 :=
  exhausted_bound (proposal guide) cost (check read j) noneYet given ok

theorem search_iff (all : Covers read) :
    (∃ rounds, (search read guide cost j rounds).isSome) ↔ G.Holds j := by
  refine ⟨fun ⟨_,h⟩ => sound read guide cost j h, ?_⟩
  intro h
  obtain ⟨code,ok⟩ := (certificate_iff read all j).mpr h
  exact ⟨_,(finds read guide cost j (fallback guide code) ok).1⟩

variable {Request Value : Type} [DecidableEq Value] (label : Request → Value → Judgment arity B)
  (labels : ∀ j, ∃ q v, label q v = j)

include labels in
theorem transform_iff (all : Covers read) (q : Request) (v : Value) :
    (G.firings label).calls.leastModel q v ↔
      ∃ rounds, (search read guide cost (label q v) rounds).isSome :=
  (G.transform_iff_holds label labels q v).trans (search_iff read guide cost _ all).symm

include labels in
/-- No advance knowledge of the stage containing a proof is required. -/
theorem directed_iff (all : Covers read) {Index : Type} [Nonempty Index]
    (stages : Index → Set G.Site) (directed : Directed (· ⊆ ·) stages)
    (covers : ∀ site, ∃ index, site ∈ stages index) (q : Request) (v : Value) :
    (∃ rounds, (search read guide cost (label q v) rounds).isSome) ↔
      ∃ i, ((G.restrict (stages i)).firings label).calls.leastModel q v :=
  (transform_iff read guide cost label labels all q v).symm.trans
    (G.transform_iff_directed label labels stages directed covers q v)

#print axioms sound
#print axioms finds
#print axioms lower_bound
#print axioms transform_iff
#print axioms directed_iff

section Equality

open Mettapedia.OSLF.Binding (Args)

variable [DecidableEq Head] [DecidableEq S.Srt] [DecidableEq B.Names]
  [∀ s, DecidableEq (S.Op s)]

/-- Decide equality on judgments by comparing heads, scopes and native
arguments. No comparison of whole rule assignments is required. -/
def judgmentEq (arity : Head → List (Ctx S × S.Srt)) (B : Frame S) [DecidableEq B.Names] :
    DecidableEq (Judgment arity B) := by
  letI : ∀ s, DecidableEq ((signature S B.arity).Op s) := fun s =>
    inferInstanceAs (DecidableEq (S.Op s ⊕ Operator B.arity s))
  let pack : Judgment arity B →
      (Σ head : Head, Σ scope : Ctx S, Args (signature S B.arity) (arity head) scope) :=
    fun j => ⟨j.head,j.context,j.arguments⟩
  have inj : Function.Injective pack := by
    rintro ⟨h,c,a⟩ ⟨k,d,b⟩ eq
    cases eq
    rfl
  exact inj.decidableEq

end Equality

namespace Examples

open Mettapedia.OSLF.Binding (Term)
open Hosting.Premises (ContextualInference)

inductive Point where | a | b | c | d deriving DecidableEq
inductive Predicate where | edge | path | twice deriving DecidableEq
inductive Site where | ab | bc | base | chain | repeatPath

abbrev nodes : Signature := ⟨Unit, fun _ => Point, fun _ => []⟩
abbrev arities : Predicate → List (Ctx nodes × nodes.Srt) := fun _ => [([],()),([],())]
abbrev frame (n : Nat) : Frame nodes := ⟨Fin n,fun _ => ([],())⟩
abbrev point (n : Nat) := Term (signature nodes (frame n).arity) [] ()
def name {n : Nat} (p : Point) : point n := .op (.inl p) .nil

def atPair {n : Nat} (p : Predicate) (a b : point n) : Judgment arities (frame n) :=
  ⟨p,[],.cons a (.cons b .nil)⟩

def rule : Site → ContextualInference (S := nodes) arities
  | .ab => ⟨frame 0,[],atPair .edge (name .a) (name .b)⟩
  | .bc => ⟨frame 0,[],atPair .edge (name .b) (name .c)⟩
  | .base =>
    let x : Fin 2 → point 2 := generator (frame 2).arity
    ContextualInference.mk (frame 2) [atPair .edge (x 0) (x 1)] (atPair .path (x 0) (x 1))
  | .chain =>
    let x : Fin 3 → point 3 := generator (frame 3).arity
    ContextualInference.mk (frame 3) [atPair .edge (x 0) (x 1), atPair .path (x 1) (x 2)] (atPair .path (x 0) (x 2))
  | .repeatPath =>
    let x : Fin 2 → point 2 := generator (frame 2).arity
    let p := atPair .path (x 0) (x 1)
    ContextualInference.mk (frame 2) [p,p] (atPair .twice (x 0) (x 1))

def language : Presentation (S := nodes) arities := ⟨Site,rule⟩

/-- Two guesses for the intermediate node, at the same rule site. -/
def proposals : Supply language (frame 0)
  | 0 => some ⟨.ab,fun i => Fin.elim0 i⟩
  | 1 => some ⟨.bc,fun i => Fin.elim0 i⟩
  | 2 => some ⟨.base,fun i : Fin 2 => name (n := 0) (if i.val = 0 then .b else .c)⟩
  | 3 => some ⟨.chain,fun i : Fin 3 => name (n := 0) (if i.val = 0 then .a else if i.val = 1 then .b else .c)⟩
  | 4 => some ⟨.chain,fun i : Fin 3 => name (n := 0) (if i.val = 0 then .a else if i.val = 1 then .d else .c)⟩
  | 5 => some ⟨.repeatPath,fun i : Fin 2 => name (n := 0) (if i.val = 0 then .a else .c)⟩
  | _ => none

local instance : DecidableEq (Judgment arities (frame 0)) :=
  judgmentEq arities (frame 0)

def goal := atPair (n := 0) .twice (name .a) (name .c)

def proof (bridge : Nat) (ports final : List Nat) : Code :=
  (4,[(0,[]),(1,[]),(2,[1]),(bridge,ports),(5,final)])

set_option maxHeartbeats 400000 in
theorem controls :
    check proposals goal (proof 3 [0,2] [3,3]) = true ∧
    check proposals goal (proof 4 [0,2] [3,3]) = false ∧
    check proposals goal (proof 3 [2,0] [3,3]) = false ∧
    check proposals goal (proof 3 [0,2] [3]) = false ∧
    check proposals goal (proof 3 [0,2] [3,4]) = false := by decide +kernel

def guesses : Guide
  | [] => some (proof 4 [0,2] [3,3])
  | [true] => some (proof 3 [0,2] [3,3])
  | _ => none

theorem eventual (guide : Guide) : ∃ rounds, (search proposals guide size goal rounds).isSome :=
  ⟨_,(finds proposals guide size goal (fallback guide _) controls.1).1⟩

set_option maxHeartbeats 600000 in
theorem first_answer :
    (search proposals guesses size goal 8).isSome = false ∧
    (search proposals guesses size goal 9).map Subtype.val = some (proof 3 [0,2] [3,3]) := by
  decide +kernel

#print axioms first_answer

#print axioms controls
#print axioms eventual

end Examples

end Mettapedia.GSLT.Compilation.Correctness.PresentationSearch
