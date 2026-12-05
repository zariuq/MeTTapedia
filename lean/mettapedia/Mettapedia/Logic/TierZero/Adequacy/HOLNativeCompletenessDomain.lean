import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessReplay

/-! # Checking the source domain before native compilation

This pass consumes the source vocabulary, grant manifest, claim and receipts.
It computes formation witnesses without building a native graph or running
a native inference. Source HOL proof admission remains a separate checker.
-/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Domain
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler
open Mettapedia.OSLF.Binding.WireCodec.Binary

private def located {α : Type} (o : Option α) : Option {x : α // o = some x} :=
  match o with | none => none | some x => some ⟨x,rfl⟩

mutual
  def type? (v : Vocabulary) (ops : Builtins) : (t : Ty) → Option (PLift (SourceType v ops t))
    | .var n => some ⟨.var n⟩
    | .op o args => do
      let ⟨k,read⟩ ← located (v.operators.findIdx? (TypeOp.same · o))
      if f : k = ops.fnOp → args.length = 2 then
        if b : k = ops.boolOp → args = [] then return ⟨.op read f b (← types? v ops args).down⟩ else none
      else none
  def types? (v : Vocabulary) (ops : Builtins) : (ts : List Ty) → Option (PLift (SourceTypes v ops ts))
    | [] => some ⟨.nil⟩
    | t :: ts => do return ⟨.cons (← type? v ops t).down (← types? v ops ts).down⟩
end

private def sameTy (a b : Ty) : Option (PLift (a = b)) :=
  if e : a.same b = true then some ⟨(Ty.same_eq_true_iff ..).mp e⟩ else none

def term? (v : Vocabulary) (ops : Builtins) (ctx : List Ty) : (t : DBTerm) →
    Option { a : Ty // Formed v ops ctx t a }
  | .const c a => do
    let ⟨_,sym⟩ ← located (v.constants.findIdx? (Const.same · c))
    return ⟨a,.const sym (← type? v ops a).down⟩
  | .free x => do return ⟨x.ty,.free (← type? v ops x.ty).down⟩
  | .bound n => do let ⟨a,r⟩ ← located ctx[n]?; return ⟨a,.bound r⟩
  | .abs ty body => do
    let ⟨a,b⟩ ← term? v ops (ty::ctx) body
    return ⟨Ty.function ty a,.abs (← type? v ops ty).down b⟩
  | .app f x => do
    let ⟨ft,fn⟩ ← term? v ops ctx f
    let ⟨at',arg⟩ ← term? v ops ctx x
    let ⟨⟨dom,cod⟩,isFn⟩ ← located ft.destFunction?
    let eq ← sameTy at' dom
    return ⟨cod,.app ((Ty.eq_function_of_destFunction? isFn) ▸ fn) (eq.down ▸ arg)⟩

def named? (v : Vocabulary) (ops : Builtins) : (t : SourceTerm) → Option {a : Ty // NamesFormed v ops t a}
  | .const c ty => do
    let ⟨_,r⟩ ← located (v.constants.findIdx? (Const.same · c))
    return ⟨ty,.const r (← type? v ops ty).down⟩
  | .var _ ty => do return ⟨ty,.var (← type? v ops ty).down⟩
  | .abs _ t b => do
    let ⟨c,body⟩ ← named? v ops b
    return ⟨Ty.function t c,.abs (← type? v ops t).down body⟩
  | .app f x => do
    let ⟨ft,fn⟩ ← named? v ops f
    let ⟨at',arg⟩ ← named? v ops x
    let ⟨⟨d,c⟩,isFn⟩ ← located ft.destFunction?
    let eq ← sameTy at' d
    return ⟨c,.app ((Ty.eq_function_of_destFunction? isFn) ▸ fn) (eq.down ▸ arg)⟩

private def canonical? (v : Vocabulary) (os : Builtins) (t : CanonicalTerm) : Option (PLift (ClosedForm v os t)) := do
  let ⟨a,d⟩ ← term? v os [] t.term
  let e ← sameTy a t.ty
  return ⟨show Formed v os [] t.term t.ty from e.down ▸ d⟩

private def each {α : Type} {P : α → Prop} (checker : (x : α) → Option (PLift (P x))) :
    (xs : List α) → Option (PLift (∀ x ∈ xs, P x))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let head ← checker x
    let tail ← each checker xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

private def claim? (v : Vocabulary) (os : Builtins) (ms : Array Sequent) (t : Theorem) :
    Option (PLift (ClaimForm v os ms t)) := do
  let c ← canonical? v os t.sequent.concl
  let hs ← each (canonical? v os) (t.sequent.hyp.sort (encodedLe SyntaxEncoding.canonicalCodec))
  let ax ← each (P := fun q => q ∈ ms.toList) (fun q => if h : q ∈ ms.toList then some ⟨h⟩ else none)
    (t.axioms.sort (encodedLe SyntaxEncoding.sequentCodec))
  return ⟨⟨c.down,fun s m => hs.down _ (by simpa using m),fun q m => ax.down _ (by simpa using m)⟩⟩

private def grant? (v : Vocabulary) (os : Builtins) (q : Sequent) : Option (PLift (GrantForm v os q)) := do
  if e : q.hyp = ∅ then
    if b : q.concl.isBoolB = true then return ⟨⟨e,(CanonicalTerm.isBoolB_eq_true_iff ..).mp b,(← canonical? v os q.concl).down⟩⟩
    else none
  else none

private def entry? (v : Vocabulary) (os : Builtins) : (s : SourceSubstitution.TermMaplet) → Option (PLift (EntryForm v os s))
  | (x,.var n t) => do return ⟨⟨(← canonical? v os x.canonical).down,n,t,rfl,(← type? v os t).down⟩⟩
  | _ => none

private def request? (v : Vocabulary) (os : Builtins) (ms : Array Sequent) : (r : RuleRequest) → Option (PLift (RequestForm v os ms r))
  | .axiom q => if m : q ∈ ms.toList then some ⟨.grant m⟩ else none
  | .inference (.refl t) => do return ⟨.refl (← canonical? v os t).down⟩
  | .inference (.assume t) => do return ⟨.assume (← canonical? v os t).down⟩
  | .inference (.abs b _) => do return ⟨.abs (← type? v os b.ty).down⟩
  | .inference (.beta t) => do
    let ⟨a,ok⟩ ← named? v os t.source
    let e ← sameTy a t.ty
    return ⟨.beta (e.down ▸ ok)⟩
  | .inference (.inst es _) => do return ⟨.inst (← each (entry? v os) es).down⟩
  | .inference (.instType es _) => do
    return ⟨.instType (← each (P := TypeEntryForm v os) (fun e => do
      return ⟨⟨(← type? v os e.1).down,(← type? v os e.2).down⟩⟩) es).down⟩
  | .inference (.trans ..) => do return ⟨.trans⟩
  | .inference (.eqMp ..) => do return ⟨.eqMp⟩
  | .inference (.mkComb ..) => do return ⟨.mkComb⟩
  | .inference (.deductAntisym ..) => do return ⟨.deduct⟩

def check? (v : Vocabulary) (ms : Array Sequent) (t : Theorem) (c : ProofSystem.Certificate) :
    Option {ops : Builtins // SourceDomain v ms t c ops} := do
  let ⟨os,roles⟩ ← located v.builtins
  if unique : ms.toList.Nodup then
    let grants ← each (grant? v os) ms.toList
    let goal ← claim? v os ms t
    let rows ← each (P := fun r : ProofExecution.Receipt => RequestForm v os ms r.witness ∧ ClaimForm v os ms r.conclusion)
      (fun r => do return ⟨⟨(← request? v os ms r.witness).down,(← claim? v os ms r.conclusion).down⟩⟩) c.1
    return ⟨os,roles,unique,grants.down,goal.down,rows.down⟩
  else none

/-- Two source checks suffice for strict native replay; the static native
linker is optional. -/
theorem checked_replay {v ms claim cert} {policy : AxiomPolicy} [DecidablePred policy]
    (formed : (check? v ms claim cert).isSome = true) (accepted : (ProofSystem.checker policy).check claim cert = true) :
    ∃ img out p, Compiler.compile v ms claim cert = some img ∧ Compiler.replay img = some out ∧
      view out img.root = some p ∧ Exact v out.graph ms p claim ∧ identityOf out = img.events.map Event.code := by
  obtain ⟨checked,_⟩ := Option.isSome_iff_exists.mp formed
  exact source_replay checked.property accepted

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Domain
