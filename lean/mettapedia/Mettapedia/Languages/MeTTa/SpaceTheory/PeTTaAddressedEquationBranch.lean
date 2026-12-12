module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplication
public import Mettapedia.Languages.MeTTa.PeTTa.ConfigurationEncoding
public import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication

/-! # The PeTTa entered application as one addressed firing

Read the pinned catalogue, match with the source list-view matcher, and
replace one ready call slot by its classified control. This scope ends
before evaluating the bodies and excludes I/O and standard-library heads.
It preserves the source's frames, store, input and output on this step.
It does not route arbitrary raw term positions as ready calls. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.OSLFCore.Bridge.GroundData (encode encode_injective)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues (tree tree_injective)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RuleDomains.ClosedValues (ground)
open PeTTaStoredApplication (dispatch)
open SpaceSemantics (index)

def atomCode (a : Atom) := tree (encode a)
def packet (c : Eval.Control) := atomCode (ConfigurationEncoding.controlData c)
theorem packet_injective : Function.Injective packet :=
  tree_injective.comp (encode_injective.comp ConfigurationEncoding.controlData_injective)

theorem schedules (atoms : List Atom) (c : Eval.Configuration) (head : String) (values : List Atom)
    {binds : Subst} {i : Nat} (site : c.control = .arguments binds (.function head) [] values i)
    (io : Eval.ioHead head = false) (lib : StdLib.known head = false) :
    Eval.step (index atoms) c = some {c with control := dispatch atoms head values} := by
  simp only [PeTTaStoredApplication.dispatch_exact,Eval.step,site,io,lib,Bool.false_eq_true,ite_false]

variable {O : Type} [DecidableEq O]

def reads (origin : Nat → O) (atoms : List Atom) : List (CataloguePublication.Read O) :=
  atoms.zipIdx.map (fun x => ((origin x.2,[]),atomCode x.1))

/-- The observer provides an independently captured atom list. Each
occurrence read is identified, not reconstructed from a body that might
equal the body of a different rule. -/
theorem replay_iff (atoms : List Atom) (c : Eval.Configuration) (head : String) (values : List Atom)
    {binds : Subst} {i : Nat} (site : c.control = .arguments binds (.function head) [] values i)
    (io : Eval.ioHead head = false) (lib : StdLib.known head = false)
    (m : RulePositions.Policy) (s out : Store O) (origin : Nat → O) (dst : Address O)
    (can : Write O → Bool) (k : EquationStore Tree)
    (consistent : ground.Models (a := ()) (b := ()) () k)
    (pins : CataloguePublication.Pinned m s (reads origin atoms) dst) (live : dst.1 ∈ s.live)
    (focus : RulePositions.probe m (s.label dst.1) dst.2 = some (packet c.control)) :
    let rs := reads origin atoms
    let next := dispatch atoms head values
    (∃ k', Fires (E := Extensions.identity.{0,0,0,0} ground)
      (.parts m (CataloguePublication.code (rs.map Prod.snd) (packet c.control) (packet next))) ground
      (Interchange.state () k s) (Interchange.state () k' out) (CataloguePublication.onlyAt dst can)) ↔
      ∃ (result : Eval.Control) (updated : Tree), Eval.step (index atoms) c = some {c with control := result} ∧
        can (.put dst (packet result)) = true ∧
        replace? (s.label dst.1) dst.2 (packet result) = some updated ∧
        out = {s with label := Function.update s.label dst.1 updated} := by
  intro rs next
  rw [CataloguePublication.replay_iff _ _ _ _ _ _ _ _ _ consistent pins live focus]
  have ran := schedules atoms c head values site io lib
  constructor
  · rintro ⟨allow,t,edit,rfl⟩; exact ⟨next,t,ran,allow,edit,rfl⟩
  · rintro ⟨result,t,actual,allow,edit,rfl⟩
    have same := congrArg Eval.Configuration.control (Option.some.inj (ran.symm.trans actual))
    change next=result at same; subst result
    exact ⟨allow,t,edit,rfl⟩

def roots (atoms : List Atom) (control : Tree) : Store Nat :=
  ⟨Finset.range (atoms.length+1),fun i => (atoms[i]?.map atomCode).getD control⟩

private theorem pins_at_root (atoms : List Atom) (control : Tree) :
    CataloguePublication.Pinned RulePositions.top (roots atoms control) (reads id atoms) (atoms.length,[]) := by
  intro x mem
  obtain ⟨⟨a,i⟩,atI,rfl⟩ := List.mem_map.mp mem
  have val := List.mem_zipIdx_iff_getElem?.mp atI
  have lt := (List.getElem?_eq_some_iff.mp val).1
  exact ⟨fun h => (Nat.ne_of_lt lt) (congrArg Prod.fst h),
    Finset.mem_range.mpr (Nat.lt_succ_of_lt lt),by simp [roots,RulePositions.probe,val]⟩

/-- Realization for every raw finite input (including no declarations):
an observer can distinguish two different returned controls; a denied
write cannot yield even an otherwise correct alternative word. -/
theorem root_replay (atoms : List Atom) (c : Eval.Configuration) (head : String) (values : List Atom)
    {binds : Subst} {i : Nat} (site : c.control = .arguments binds (.function head) [] values i)
    (io : Eval.ioHead head = false) (lib : StdLib.known head = false)
    (can : Write Nat → Bool) (result : Eval.Control) :
    let dst : Address Nat := (atoms.length,[])
    let st := roots atoms (packet c.control)
    let out := {st with label := Function.update st.label atoms.length (packet result)}
    let next := dispatch atoms head values
    (∃ k', Fires (E := Extensions.identity.{0,0,0,0} ground)
      (.parts RulePositions.top (CataloguePublication.code ((reads id atoms).map Prod.snd)
        (packet c.control) (packet next))) ground (Interchange.state () [] st) (Interchange.state () k' out)
      (CataloguePublication.onlyAt dst can)) ↔
      Eval.step (index atoms) c = some {c with control := result} ∧ can (.put dst (packet result)) = true := by
  intro dst st out next
  have relation := replay_iff atoms c head values site io lib RulePositions.top st out id dst can []
    (fun _ h => nomatch h) (pins_at_root atoms (packet c.control)) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    (by simp [dst,st,roots,RulePositions.probe])
  dsimp only at relation
  rw [relation]
  constructor
  · rintro ⟨v,t,step,grant,edit,equal⟩
    have lit : packet v=t := Option.some.inj edit
    have viewed := congrArg (fun store : Store Nat => store.label atoms.length) equal
    have pk : packet result=t := by simpa [out,dst] using viewed
    obtain rfl := packet_injective (lit.trans pk.symm)
    exact ⟨step,grant⟩
  · rintro ⟨step,grant⟩; exact ⟨result,packet result,step,grant,rfl,rfl⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch
