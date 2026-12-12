module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessHistory
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCheckedHealth

/-! # A source-facing static linker for the native HOL instruction stream

This pass reads physical syntax, scope, receiver grants and parent metadata.
No proof instruction executes during linking. Its evidence is erased before
the actual native replay, and is suitable for the constructive history theorem.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

namespace Link

def witness {α : Type} (o : Option α) : Option {x : α // o = some x} :=
  match o with
  | none => none
  | some x => some ⟨x,rfl⟩

mutual
  def type? (v : Vocabulary) (g : Graph) (i : Id) : (t : Ty) → Option (PLift (TypeAt v g i t))
    | .var n => if h : g.types[i]? = some (.var n) then some ⟨.var h⟩ else none
    | .op o args => do
      let ⟨.op tag children,h⟩ ← witness g.types[i]? | none
      if f : v.operators.findIdx? (TypeOp.same · o) = some tag then
        return ⟨.op f h (← types? v g children args).down⟩
      else none
  def types? (v : Vocabulary) (g : Graph) (refs : List Id) : (xs : List Ty) → Option (PLift (TypesAt v g refs xs))
    | [] => match refs with | [] => some ⟨.nil⟩ | _::_ => none
    | t :: ts => match refs with
      | [] => none
      | i :: is => do return ⟨.cons (← type? v g i t).down (← types? v g is ts).down⟩
end

def term? (v : Vocabulary) (g : Graph) (ctx : List Id) (i : Id) : (t : DBTerm) → Option (PLift (Reads v g ctx i t))
  | .const c ty => do
    let ⟨.const k d,row⟩ ← witness (keyAt? g i) | none
    if f : v.constants.findIdx? (Const.same · c) = some k then
      return ⟨.const f row (← type? v g d ty).down⟩
    else none
  | .free x => do
    let ⟨.free n d,row⟩ ← witness (keyAt? g i) | none
    if eq : n = x.name then return ⟨.free (eq ▸ row) (← type? v g d x.ty).down⟩ else none
  | .bound n => do
    let ⟨d,slot⟩ ← witness ctx[n]?
    if rr : keyAt? g i = some (.bound n d) then return ⟨.bound slot rr⟩ else none
  | .app f x => do
    let ⟨.app l r,row⟩ ← witness (keyAt? g i) | none
    return ⟨.app row (← term? v g ctx l f).down (← term? v g ctx r x).down⟩
  | .abs ty body => do
    let ⟨.lam d b,row⟩ ← witness (keyAt? g i) | none
    return ⟨.abs row (← type? v g d ty).down (← term? v g (d::ctx) b body).down⟩

def resident? (v : Vocabulary) (g : Graph) (i : Id) (t : CanonicalTerm) : Option (Resident v g i t) := do
  let ⟨⟨key,d,0⟩,row⟩ ← witness g.terms[i]? | none
  return ⟨d,⟨key,row⟩,(← type? v g d t.ty).down,(← term? v g [] i t.term).down⟩

def nameCell? (v : Vocabulary) (g : Graph) (i : Id) (k : NamedKey) (t : SourceTerm) :
    Option (NameCell v g i k t) := do
  let ⟨⟨key,r⟩,row⟩ ← witness g.named[i]?
  if e : key = k then
    match tchecked : (t.toDB []).inferType [] with
    | none => none
    | some ty =>
      let ct : CanonicalTerm := ⟨t.toDB [],ty,tchecked⟩
      return ⟨r,e ▸ row,ct,rfl,← resident? v g r ct⟩
  else none

def named? (v : Vocabulary) (g : Graph) (i : Id) : (t : SourceTerm) → Option (PLift (NamedLayout v g i t))
  | .var n ty => do
    let ⟨.var name d,_⟩ ← g.named[i]? | none
    guard (name = n)
    return ⟨.var (← type? v g d ty).down (← nameCell? v g i (.var n d) (.var n ty))⟩
  | .const c ty => do
    let ⟨.const k d,_⟩ ← g.named[i]? | none
    if sym : v.constants.findIdx? (Const.same · c) = some k then
      return ⟨.const sym (← type? v g d ty).down (← nameCell? v g i (.const k d) (.const c ty))⟩
    else none
  | .app l r => do
    let ⟨.app f x,_⟩ ← g.named[i]? | none
    return ⟨.app (← named? v g f l).down (← named? v g x r).down (← nameCell? v g i (.app f x) (.app l r))⟩
  | .abs n ty body => do
    let ⟨.abs name d b,_⟩ ← g.named[i]? | none
    guard (name = n)
    return ⟨.abs (← type? v g d ty).down (← named? v g b body).down (← nameCell? v g i (.abs n d b) (.abs n ty body))⟩

def typeMap? (v : Vocabulary) (g : Graph) : (es : Maplets) → (ss : List (Ty × Ty)) → Option (PLift (TypeMaplets v g es ss))
  | [],[] => some ⟨.nil⟩
  | (a,b)::rest,(x,y)::more => do
    return ⟨.cons ⟨(← type? v g a x).down,(← type? v g b y).down⟩ (← typeMap? v g rest more).down⟩
  | _,_ => none

def termMap? (v : Vocabulary) (g : Graph) : (es : Maplets) → (ss : List SourceSubstitution.TermMaplet) →
    Option (PLift (Ordinary.SourceMaplets v g es ss))
  | [],[] => some ⟨.nil⟩
  | (a,b)::rest,(x,.var n ty)::more => do
    return ⟨.cons ⟨← resident? v g a x.canonical⟩ ⟨← resident? v g b (.free ⟨n,ty⟩)⟩ (← termMap? v g rest more).down⟩
  | _,_ => none

def operation? (v : Vocabulary) (g : Graph) (ms : Array Sequent) (gs : Array Id) :
    (op : Primitive) → (r : RuleRequest) → Option (PLift (Prepared v g ms gs op r))
  | .refl i,.inference (.refl t) => do return ⟨.refl (← resident? v g i t)⟩
  | .assume i,.inference (.assume t) => do return ⟨.assume (← resident? v g i t)⟩
  | .abs n d,.inference (.abs b p) => do
    if e : b.name = n then return ⟨e ▸ Prepared.abs (p := p) (← type? v g d b.ty).down⟩ else none
  | .beta i,.inference (.beta t) => do return ⟨.beta (← named? v g i t.source).down⟩
  | .inst es,.inference (.inst xs _) => do return ⟨.inst (← termMap? v g es xs).down⟩
  | .instType es,.inference (.instType xs _) => do return ⟨.instType (← typeMap? v g es xs).down⟩
  | .trans,.inference (.trans ..) => some ⟨.trans⟩
  | .mkComb,.inference (.mkComb ..) => some ⟨.mkComb⟩
  | .eqMp,.inference (.eqMp ..) => some ⟨.eqMp⟩
  | .deductAntisym,.inference (.deductAntisym ..) => some ⟨.deduct⟩
  | .axiom k,.axiom q => do
    let ⟨i,slot⟩ ← witness gs[k]?
    if eq : ms[k]? = some q then return ⟨.grant eq slot (← resident? v g i q.concl)⟩ else none
  | _,_ => none

def rows? (v : Vocabulary) (g : Graph) (ms : Array Sequent) (gs : Array Id) :
    (cs : List Instruction) → (rs : List ProofExecution.Receipt) → Option (PLift (List.Forall₂ (RowLink v g ms gs) cs rs))
  | [],[] => some ⟨.nil⟩
  | c :: cs,r :: rs => do
    if edges : c.parents = r.parents ∧ c.origin = r.origin then
      return ⟨.cons ⟨(← operation? v g ms gs c.rule r.witness).down,edges.1,edges.2⟩ (← rows? v g ms gs cs rs).down⟩
    else none
  | _,_ => none

def roles? (v : Vocabulary) (g : Graph) : Option (PLift (Roles v g)) :=
  if f : v.operators.findIdx? (TypeOp.same · TypeOp.function) = some g.ops.fnOp then
    if b : v.operators.findIdx? (TypeOp.same · TypeOp.bool) = some g.ops.boolOp then
      if e : v.constants.findIdx? (Const.same · Const.equality) = some g.ops.eqConst then
        some ⟨⟨f,b,e⟩⟩ else none
    else none
  else none

/-- Contains the concrete native image and the checked static certificate.
The source proof remains independently checked under its policy. -/
structure Checked (v : Vocabulary) (ms : Array Sequent) (cert : ProofSystem.Certificate) where
  image : Image
  roles : Roles v image.graph
  healthy : Healthy image.graph
  keys : checkTypeKeys image.graph = true
  rows : List.Forall₂ (RowLink v image.graph ms image.grants) (image.events.map Event.code) cert.1
  root : image.root = cert.2

def check? (v : Vocabulary) (ms : Array Sequent) (cert : ProofSystem.Certificate) (img : Image) :
    Option (Checked v ms cert) := do
  let ⟨_,good⟩ ← witness (checkTerms img.graph)
  if rt : img.root = cert.2 then
    let roles ← roles? v img.graph
    let linked ← rows? v img.graph ms img.grants (img.events.map Event.code) cert.1
    have guarded := (Option.bind_eq_some_iff.mp good).choose_spec.1
    have keys := (Bool.and_eq_true_iff.mp (SummaryChecker.guard_true guarded)).1
    return ⟨img,roles.down,(checked_healthy good).1,keys,linked.down,rt⟩
  else none

def compile? (v : Vocabulary) (ms : Array Sequent) (claim : Theorem) (cert : ProofSystem.Certificate) :
    Option (Checked v ms cert) := do check? v ms cert (← Compiler.compile v ms claim cert)

def flatTape (atRow : Id) : List Instruction → List FlatOp
  | [] => []
  | c::cs => ⟨atRow,c.parents,c.origin⟩ :: flatTape (atRow+1) cs

protected theorem indices (keys : Array Primitive) (cs : List Instruction) (n : Id)
    (rows : ∀ i c, cs[i]? = some c → keys[n+i]? = some c.rule) : Linked keys (flatTape n cs) cs := by
  induction cs generalizing n with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨op,parents,origin⟩ := c
    exact .cons (by simpa using rows 0 _ rfl)
      (ih (n+1) (fun i r atR => by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using rows (i+1) r atR))
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Link (indices)

theorem Checked.transport {v ms cert} {policy : AxiomPolicy} [DecidablePred policy] (x : Checked v ms cert)
    {claim : Theorem} (accepted : (ProofSystem.checker policy).check claim cert = true) :
    let cs := x.image.events.map Event.code
    let start : State := ⟨x.image.graph,#[],#[]⟩
    ∃ out p, runDAG x.image.grants start cs = some out ∧
      runFlat x.image.grants ((cs.map Instruction.rule).toArray) start (flatTape 0 cs) = some out ∧
      runFrames x.image.grants start (cs.flatMap frameBlock) = some out ∧
      view out x.image.root = some p ∧ Exact v out.graph ms p claim ∧ identityOf out = cs := by
  dsimp only
  let cs := x.image.events.map Event.code
  have indexed := indices (cs.map Instruction.rule).toArray cs 0 (fun i r seen => by simp [seen])
  rw [x.root]
  exact triangle_complete x.healthy x.keys x.roles x.rows indexed accepted

end Link
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
