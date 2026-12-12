module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionWire
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundDomain
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringInterchange

/-! # Publish collection reactions as one existing Transform firing
An admitted local contraction is staged as one replacement of the *enclosing*
collection. This preserves constructor arities without introducing temporary
members of the space. The exposed footprint is that collection, not an
unproved fine-grained right to replay all edits to disjoint members. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication
open RuleDomains RulePositions Publication Interface
open RuleDomains.ClosedValues (ground)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.RedexPosition (Position plug)
abbrev E := Extensions.identity.{0,0,0,0} ground

def clause (old value : Tree) : Clause Unit :=
  {core := ⟨(),⟨[old],[],[],[],[value]⟩,[]⟩,outputs := [.atTake 0]}

/-- The residual program depends on the local rule, not on the host's
current initial state or the expected final answer. -/
def program (localRule : Pattern → List Pattern) : Rules Unit :=
  {clauses := {c | ∃ a b, b ∈ localRule a ∧ c = clause (wire a) (wire b)}}

/-- Issue one literal replacement at a permitted part, irrespective of how
the host's program presented this particular clause. -/
theorem putLiteral {O : Type} [DecidableEq O] (s : Store O) (k : EquationStore Tree)
    (can : Write O → Bool) (m : Policy) (rules : Rules Unit) (a b : Tree) (allowed : clause a b ∈ rules.clauses)
    (dst : Address O) (result : Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (live : dst.1 ∈ s.live) (read : probe m (s.label dst.1) dst.2 = some a)
    (change : Edit (s.label dst.1) dst.2 b result) (authority : can (.put dst b) = true) :
    Fires (E := E) (.parts m rules) ground ⟨(),k,s.live,s.label⟩
      ⟨(),k ++ [(a,a)],s.live,Function.update s.label dst.1 result⟩ can := by
  let c := clause a b
  let source : State ClosedValues.T O := ⟨(),k,s.live,s.label⟩
  let members := expose m source
  have decl : c ∈ rules.clauses := allowed
  let f : Firing (Slot O) E (rulesOf rules) () :=
    ⟨c.core,⟨⟨(c,[]),decl⟩,rfl⟩,PUnit.unit,(),⟨[.site dst],[],[.output dst]⟩,[]⟩
  have atD : probe m (s.label dst.1) dst.2 = some a := read
  have member : Slot.site dst ∈ members.present :=
    (site_iff m source dst.1 dst.2).mpr ⟨live,by simp [source,atD]⟩
  have fresh := output_not_present m source dst
  have eq : members.label (.site dst) = a := by
    change (probe m (s.label dst.1) dst.2).getD _ = _; simp [atD]
  have info : f.information ground members = k ++ [(a,a)] := by
    change k.map (fun p => (p.1,p.2)) ++ [(a,members.label (.site dst))] ++ [] ++ [] = _
    simp [eq]
  have admitted : f.Admits ground members := by
    apply (admits_iff (X := ground) (s := members) f).mpr
    refine ⟨fun _ _ _ => ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩,?_,(RootCommit.validate_iff ..).mp ?_,?_,?_,?_⟩
    · simp [c,clause,f]
    · change Slot.output dst ∉ members.present at fresh
      simp [RootCommit.validate,f,member,fresh]
    · rw [info]
      exact ⟨(),(),(Frames.models_append (X := ground) () _ _).mpr ⟨valid,fun e hm => by
        obtain rfl := List.mem_singleton.mp hm; rfl⟩⟩
    · intro test mem; cases mem
    · intro test mem; cases mem
  let out : Store O := {s with label := Function.update s.label dst.1 result}
  refine ⟨f,c,[],[.put dst b],out,decl,rfl,⟨by simp [c,clause],.nil⟩,by simp,?_,
    admitted,Interchange.stable_of_admitted ground m k s f admitted,?_,?_,?_⟩
  · simp [f,c,clause,placed]
  · simp [f,c,clause,Firing.opened,RuleInstance.map,ground,writes?,takeWrite,makeWrite]
  · apply (batch_exact ..).mpr
    exact .cons authority (.put live change) .nil
  · change (⟨(),k ++ [(a,a)],out.live,out.label⟩ : State ClosedValues.T O) =
      ⟨(),f.information ground members,out.live,out.label⟩
    rw [info]

theorem put {O : Type} [DecidableEq O] (s : Store O) (k : EquationStore Tree)
    (can : Write O → Bool) (rule : Pattern → List Pattern) (a b : Pattern) (allowed : b ∈ rule a)
    (dst : Address O) (result : Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (live : dst.1 ∈ s.live) (read : part? (s.label dst.1) dst.2 = some (wire a))
    (change : Edit (s.label dst.1) dst.2 (wire b) result) (authority : can (.put dst (wire b)) = true) :
    Fires (E := E) (.parts anywhere (program rule)) ground ⟨(),k,s.live,s.label⟩
      ⟨(),k ++ [(wire a,wire a)],s.live,Function.update s.label dst.1 result⟩ can := by

  exact putLiteral s k can anywhere (program rule) (wire a) (wire b) ⟨a,b,allowed,rfl⟩ dst result valid live
    ((anywhere_exact ..).trans read) change authority

/-- Every checked semantic selection supplies the permissions and the same
source port to the wire; the host still grants or denies the final write. -/
theorem issue {O : Type} [DecidableEq O] (s : Store O) (k : EquationStore Tree)
    (valid : ground.Models (a := ()) (b := ()) () k) (rule : Pattern → List Pattern) (o : O) (live : o ∈ s.live)
    {host a b result : Pattern} {keys : List CollectionRoutes.Selector} {p : Position}
    (root : s.label o = wire host) (site : CollectionRoutes.Selects host keys p a)
    (step : b ∈ rule a) (publish : plug host p b = some result) (can : Write O → Bool) :
    ∃ path, CollectionWire.resolve host p = some path ∧
      (can (.put (o,path) (wire b)) = true →
        Fires (E := E) (.parts anywhere (program rule)) ground ⟨(),k,s.live,s.label⟩
          ⟨(),k ++ [(wire a,wire a)],s.live,Function.update s.label o (wire result)⟩ can) := by
  obtain ⟨path,route,focus⟩ := CollectionWire.read_exact (CollectionRoutes.selects_reads site)
  exact ⟨path,route,fun grant => put s k can rule a b step (o,path) (wire result) valid live
    (root ▸ focus) (root ▸ CollectionWire.put_exact p b route publish) grant⟩
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication
