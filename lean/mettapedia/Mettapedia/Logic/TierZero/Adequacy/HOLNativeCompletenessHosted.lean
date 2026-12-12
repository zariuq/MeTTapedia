module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessLink
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession

/-! Compile a source certificate against an externally chosen declaration and
axiom manifest. The same receiving session validates original types,
polymorphic constant instances, all named rows and each newly issued row. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Compiler
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeHosted HOLNativeInference

structure Manifest where
  operators : Array (TypeOp × Nat)
  constants : Array (Const × Ty)
  grants : Array Sequent := #[]

def Manifest.vocabulary (m : Manifest) : Vocabulary :=
  ⟨m.operators.map Prod.fst,m.constants.map Prod.fst⟩

def Manifest.prim : Manifest :=
  ⟨#[(TypeOp.function,2),(TypeOp.bool,0)],#[(Const.equality,Ty.equality (.var (.global "A")))],#[]⟩

def Manifest.prepare (m : Manifest) (claim : Theorem) (cert : ProofSystem.Certificate) :
    Option (World × Image) := do
  let v := m.vocabulary
  guard (v.operators.toList.Pairwise fun a b => a.same b = false)
  guard (v.constants.toList.Pairwise fun a b => a.same b = false)
  let img ← compile v m.grants claim cert
  let (tys,g) ← (emitTypes v (m.constants.toList.map Prod.snd)).run img.graph
  let w : World := ⟨⟨m.operators.map Prod.snd,tys.toArray⟩,g,img.grants⟩
  return (w,{img with graph := g})

inductive Route where | dag | flat | frames deriving DecidableEq

def fixedReplay (r : Route) (m : Manifest) (claim : Theorem) (cert : ProofSystem.Certificate) :
    Option State := do
  let (w,img) ← m.prepare claim cert
  let initial ← start w
  let codes := img.events.map Event.code
  let result ← match r with
    | .dag => codes.foldlM (fun (s : Session w) i => s.dag i) initial
    | .flat =>
      let keys := (codes.map Instruction.rule).toArray
      (Link.flatTape 0 codes).foldlM (fun (s : Session w) i => s.flat keys i) initial
    | .frames => (codes.flatMap frameBlock).foldlM (fun (s : Session w) c => s.frame c) initial
  guard result.frames.isEmpty
  guard (img.events.zipIdx.all fun (e,k) => accepts result.store k e.expected)
  guard (accepts result.store img.root img.expected)
  return result.store

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Compiler
