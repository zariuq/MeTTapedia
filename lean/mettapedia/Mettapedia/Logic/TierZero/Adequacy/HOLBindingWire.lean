module

public import Mettapedia.Logic.TierZero.Adequacy.HOLBindingGenesis
public import Mettapedia.Logic.TierZero.SharedPayload

/-! Addressed symbol provenance for the binding and theory-genesis graph.
The wire carries recursively defined HOL constants and type operators as
atom/pair graphs. Only scalar constructor labels, names, ordered addresses
and origin labels appear in the typed instruction stream. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLBindingWire
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.OSLF.Binding.WireCodec
open HOLBindingGenesis (Request Input)
open SyntaxEncoding

inductive Tag where
  | tyVar | opSymbol | constSymbol | tyApp | rootScope | binder | free | constant
  | bound (owner : Nat)
  | app | abs | weaken | beta | termMap | typeMap | inst | instType

def fields : HOLSyntaxArena.Head → Tag × Option Data
  | .tyVar n => (.tyVar,some (nameCodec.put n))
  | .opSymbol o => (.opSymbol,some (typeOpCodec.put o))
  | .constSymbol c => (.constSymbol,some (constantCodec.put c))
  | .free n => (.free,some (nameCodec.put n))
  | .bound b => (.bound b,none)
  | .tyApp => (.tyApp,none)
  | .rootScope => (.rootScope,none)
  | .binder => (.binder,none)
  | .constant => (.constant,none)
  | .app => (.app,none)
  | .abs => (.abs,none)
  | .weaken => (.weaken,none)
  | .beta => (.beta,none)
  | .termMap => (.termMap,none)
  | .typeMap => (.typeMap,none)
  | .inst => (.inst,none)
  | .instType => (.instType,none)

def head : Tag → Option Data → Option HOLSyntaxArena.Head
  | .tyVar,some w => return .tyVar (← nameCodec.get w)
  | .opSymbol,some w => return .opSymbol (← typeOpCodec.get w)
  | .constSymbol,some w => return .constSymbol (← constantCodec.get w)
  | .free,some w => return .free (← nameCodec.get w)
  | .bound b,none => some (.bound b)
  | .tyApp,none => some .tyApp
  | .rootScope,none => some .rootScope
  | .binder,none => some .binder
  | .constant,none => some .constant
  | .app,none => some .app
  | .abs,none => some .abs
  | .weaken,none => some .weaken
  | .beta,none => some .beta
  | .termMap,none => some .termMap
  | .typeMap,none => some .typeMap
  | .inst,none => some .inst
  | .instType,none => some .instType
  | _,_ => none

private theorem restore (h : HOLSyntaxArena.Head) : head (fields h).1 (fields h).2 = some h := by
  cases h <;> simp [fields,head,Codec.get_put]

inductive WireRow where
  | syntaxRow (tag : Tag) (literal : Option Nat) (refs : List Nat)
  | table (r : HOLGraphInference.TableRow)
  | event (sourceKey : String) (world : Nat) (request : Request) (alternatives : List Nat)

def WireRow.read (vs : Array Data) : WireRow → Option Input
  | .syntaxRow tag slot refs => do
    let d ← slot.mapM (fun i => vs[i]?)
    return .syntaxRow ⟨← head tag d,refs⟩
  | .table r => some (.table r)
  | .event k w r as => some (.event k w r as)

def put (b : SharedPayload.Builder) : Input → SharedPayload.Builder × WireRow
  | .syntaxRow r =>
    let (tag,data) := fields r.head
    match data with
    | none => (b,.syntaxRow tag none r.refs)
    | some d =>
      let (next,i) := SharedPayload.put b d
      (next,.syntaxRow tag (some i) r.refs)
  | .table r => (b,.table r)
  | .event k w r alts => (b,.event k w r alts)

private theorem read_later {vs ws : Array Data} (h : SharedPayload.Extends vs ws)
    {r : WireRow} {v : Input} (ok : r.read vs = some v) : r.read ws = some v := by
  cases r with
  | table | event => exact ok
  | syntaxRow tag slot refs =>
    cases slot with
    | none => exact ok
    | some i =>
      cases f : vs[i]? with
      | none => simp [WireRow.read,Option.mapM,f] at ok
      | some x =>
        simp only [WireRow.read,Option.mapM,f,h i x f] at *
        exact ok

private theorem put_ok (b : SharedPayload.Builder) (vs : Array Data)
    (a : SharedPayload.Agrees b.rows vs) (v : Input) :
    ∃ ws, SharedPayload.Agrees (put b v).1.rows ws ∧ SharedPayload.Extends vs ws ∧
      (put b v).2.read ws = some v := by
  cases v with
  | table | event => exact ⟨vs,a,SharedPayload.Extends.refl _,rfl⟩
  | syntaxRow r =>
    obtain ⟨h,refs⟩ := r
    have eq := restore h
    cases t : fields h with
    | mk tag d =>
      rw [t] at eq
      cases d with
      | none => exact ⟨vs,by simpa [put,t] using a,SharedPayload.Extends.refl _,by simp [put,t,WireRow.read,Option.mapM,eq]⟩
      | some d =>
        obtain ⟨ws,ok,ext,atD⟩ := SharedPayload.put_ok d b vs a
        exact ⟨ws,by simpa [put,t] using ok,ext,by simp [put,t,WireRow.read,Option.mapM,atD,eq]⟩

def encodeFrom (b : SharedPayload.Builder) : List Input → SharedPayload.Builder × List WireRow
  | [] => (b,[])
  | r :: rs =>
    let (next,row) := put b r
    let (last,rest) := encodeFrom next rs
    (last,row :: rest)

private theorem encode_ok (b : SharedPayload.Builder) (vs : Array Data)
    (a : SharedPayload.Agrees b.rows vs) (g : List Input) :
    ∃ ws, SharedPayload.Agrees (encodeFrom b g).1.rows ws ∧ SharedPayload.Extends vs ws ∧
      (encodeFrom b g).2.mapM (WireRow.read ws) = some g := by
  induction g generalizing b vs with
  | nil => exact ⟨vs,a,SharedPayload.Extends.refl _,rfl⟩
  | cons r rs ih =>
    obtain ⟨mid,hm,ex,first⟩ := put_ok b vs a r
    obtain ⟨ws,hw,grows,rest⟩ := ih _ _ hm
    exact ⟨ws,hw,ex.trans grows,by simp [encodeFrom,List.mapM_cons,read_later grows first,rest]⟩

structure Graph where
  data : List SharedPayload.Row
  rows : List WireRow

def encode (g : List Input) : Graph :=
  let (b,rows) := encodeFrom {} g
  ⟨b.rows.toList,rows⟩

def decode (g : Graph) := do
  let values ← SharedPayload.run #[] g.data
  g.rows.mapM (WireRow.read values)

theorem decode_encode (g : List Input) : decode (encode g) = some g := by
  obtain ⟨ws,h,_,done⟩ := encode_ok {} #[] SharedPayload.empty g
  simp [decode,encode,h.replay,done]

def receive (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List HOLLightMetagraph.Grant) (ctx : DefinitionAdapters.TheoryContext) (g : Graph) :=
  (decode g).bind (HOLBindingGenesis.receive key policy lib ctx)

theorem reception_triangle (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List HOLLightMetagraph.Grant) (ctx : DefinitionAdapters.TheoryContext) (g : List Input) :
    receive key policy lib ctx (encode g) = HOLBindingGenesis.receive key policy lib ctx g := by
  simp [receive,decode_encode]

#print axioms decode_encode
#print axioms reception_triangle
end Mettapedia.Logic.TierZero.Adequacy.HOLBindingWire
