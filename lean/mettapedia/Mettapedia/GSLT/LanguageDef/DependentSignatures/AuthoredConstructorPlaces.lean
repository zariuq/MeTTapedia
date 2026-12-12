module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransform
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.FairNativeProfiles
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorSystemDevelopment
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-!
# A declaration-driven policy for independent constructor fields

Read a constructor's telescope and result from the indexed source module.
The policy offers a single-hole evaluation place only for an argument absent
from every field type and from the result. Holding all siblings fixed, this
suffices for replacement without any index transport. The open constructor
body is additionally typechecked in the extended context. Sibling values
and a field address are input data; a target is never supplied.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.AuthoredConstructorPlaces
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open AlgebraicSchema (variableMultiplicity)
open Mettapedia.OSLF.Binding.WireCodec
open ModuleSource.InductiveSyntax

variable {H : Type} {n : Nat}

structure Header (H : Type) where
  head : Lean.Name
  names : List String
  profile : Profile H

/-- Field names are stored in source order. Parameters precede constructor fields.
Operations and family-sort declarations are outside this constructor policy. -/
def headers (source : ModuleSource.Module) (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) : Option (List (String × Header H)) := do
  let module ← IndexedInductive.OperationSource.selectModule source
  let profiles ← elaborate globals projections module.families [] qualify
  let constructors := module.families.flatMap fun f =>
    f.constructors.map fun c => (c.name,(f.parameters ++ c.fields).map Binder.name)
  constructors.mapM fun (name,names) => do
    let p ← profiles.lookup name
    if p.arity = names.length then some (name,⟨qualify name,names,p⟩) else none

def header (source : ModuleSource.Module) (globals : Scope H 0) (projections : Projections H)
    (qualify : String → Lean.Name) (name : String) : Option (Header H) :=
  (headers source globals projections qualify).bind (·.lookup name)

/-- Test occurrence in the elaborated de Bruijn telescope. Names never
determine dependency after source resolution. -/
def independent (p : Profile H) (i : Fin p.arity) : Bool :=
  decide (variableMultiplicity i p.result = 0) &&
    (List.finRange p.arity).all (fun j => decide (variableMultiplicity i (Ctx.lookup p.arguments j) = 0))

theorem independent_iff (p : Profile H) (i : Fin p.arity) :
    independent p i = true ↔ variableMultiplicity i p.result = 0 ∧
      ∀ j, variableMultiplicity i (Ctx.lookup p.arguments j) = 0 := by simp [independent,List.all_eq_true]

/-- All field sorts and the result are literally invariant on replacing an
independent argument. No conversion decision is needed for this assertion. -/
theorem update_sorts (p : Profile H) (i : Fin p.arity) (yes : independent p i = true)
    (σ : Sub H p.arity n) (x : Tm H n) :
    subst (Function.update σ i x) p.result = subst σ p.result ∧
    ∀ j, subst (Function.update σ i x) (Ctx.lookup p.arguments j) = subst σ (Ctx.lookup p.arguments j) := by
  obtain ⟨atResult,atField⟩ := (independent_iff p i).mp yes
  have same (t : Tm H p.arity) (absent : variableMultiplicity i t = 0) :
      subst (Function.update σ i x) t = subst σ t :=
    ConstructorSystem.subst_congr_occurring t (fun j used => Function.update_of_ne
      (fun eq => by subst j; omega) _ _)
  exact ⟨same _ atResult,fun j => same _ (atField j)⟩

def fieldNames (h : Header H) : List String :=
  ((List.finRange h.profile.arity).filterMap fun i =>
    if independent h.profile i then h.names.reverse[i.val]? else none).reverse

def abstractField {k : Nat} (σ : Sub H k n) (i : Fin k) : Sub H k (n+1) :=
  fun j => if j=i then .var 0 else rename wk (σ j)

def body (h : Header H) (σ : Sub H h.profile.arity n) (i : Fin h.profile.arity) : Tm H (n+1) :=
  h.profile.apply (.const h.head) (abstractField σ i)

/-- Filling the generated hole replaces only its selected field, in source
application order, while all other arguments are weakened past the hole. -/
theorem fill_body (h : Header H) (σ : Sub H h.profile.arity n) (i : Fin h.profile.arity) (x : Tm H n) :
    inst0 x (body h σ i) = h.profile.apply (.const h.head) (Function.update σ i x) := by
  rw [inst0,body,Profile.apply,TelescopeAbstraction.applyClosed_subst]
  have updates : subComp (subst0 x) (abstractField σ i) = Function.update σ i x := by
    funext j
    by_cases selected : j=i
    · subst j; simp [subComp,abstractField,subst0]
    · simp only [subComp,abstractField,if_neg selected,Function.update_of_ne selected]
      exact inst0_rename_wk _ _
  rw [updates]
  rfl

variable {R : Rules H} (D : StructuralConversionCode.RootDecoder R.computation) [DecidableEq H]
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

def build (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (Γ : Ctx H n) (h : Header H) (σ : Sub H h.profile.arity n) (i : Fin h.profile.arity) : Option (TypedPlace R Γ) :=
  let domain := subst σ (Ctx.lookup h.profile.arguments i)
  let family := rename wk (subst σ h.profile.result)
  let openBody := body h σ i
  if independent h.profile i then
    if single : variableMultiplicity 0 openBody = 1 then
      match ok : FormationSensitiveElaboration.elaborate R D choices fuel (.snoc Γ domain) openBody family with
      | none => none
      | some checked => some ⟨n,.empty,domain,openBody,family,single,
          FormationSensitiveElaboration.elaborate_sound R D choices fuel _ _ _ checked ok⟩
    else none
  else none

theorem built {choices : FormationSensitiveElaboration.Choices H D.Code} {fuel : Nat}
    {Γ : Ctx H n} {h : Header H} {σ : Sub H h.profile.arity n} {i : Fin h.profile.arity} {p : TypedPlace R Γ}
    (ok : build D choices fuel Γ h σ i = some p) :
    independent h.profile i = true ∧ ∃ size : p.scope = n, ∀ x : Tm H n,
      p.filled (size.symm ▸ x) = h.profile.apply (.const h.head) (Function.update σ i x) ∧
      p.display (size.symm ▸ x) = subst σ h.profile.result := by
  unfold build at ok
  dsimp only at ok
  split at ok <;> try contradiction
  next ind =>
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain rfl := Option.some.inj ok
    exact ⟨ind,rfl,fun x => ⟨fill_body h σ i x,inst0_rename_wk _ _⟩⟩

theorem built_stable {choices : FormationSensitiveElaboration.Choices H D.Code} {fuel : Nat}
    {Γ : Ctx H n} {h : Header H} {σ : Sub H h.profile.arity n} {i : Fin h.profile.arity} {p : TypedPlace R Γ}
    (ok : build D choices fuel Γ h σ i = some p) (old new : Tm H p.scope) : p.Stable old new := by
  unfold build at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain rfl := Option.some.inj ok
  exact TypedPlace.stable_of_constant _ (B := subst σ h.profile.result) rfl old new

theorem refuses_dependent (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat) (Γ : Ctx H n)
    (h : Header H) (σ : Sub H h.profile.arity n) (i : Fin h.profile.arity) (dependent : independent h.profile i = false) :
    build D choices fuel Γ h σ i = none := by simp [build,dependent]

structure Request (H : Type) (n : Nat) where
  constructor : String
  field : String
  arguments : List (Tm H n)

/-- Resolve a unique constructor field and a source-order argument list.
The consumer receives the corresponding telescope substitution and de Bruijn
field index. It supplies its own policy for that occurrence. -/
def Request.withField {α : Type} (q : Request H n) (declared : String → Option (Header H))
    (use : (h : Header H) → Sub H h.profile.arity n → Fin h.profile.arity → Option α) : Option α := do
  let h ← declared q.constructor
  guard (h.names.count q.field = 1)
  let addr := h.names.reverse.idxOf q.field
  let values := q.arguments.reverse
  if good : addr < h.profile.arity then
    if fits : values.length = h.profile.arity then
      use h (fun i => values[i.val]'(fits.symm ▸ i.isLt)) ⟨addr,good⟩
    else none
  else none

/-- Validate the open one-hole constructor body at an independent field. -/
def resolveFrom (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (declared : String → Option (Header H)) (Γ : Ctx H n) (q : Request H n) : Option (TypedPlace R Γ) :=
  q.withField declared (build D choices fuel Γ)

abbrev resolve (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (source : ModuleSource.Module) (globals : Scope H 0) (projections : Projections H) (qualify : String → Lean.Name) :=
  resolveFrom (n := n) D choices fuel (header source globals projections qualify)

def reqCodec (atoms : ReceiptCodecs.Symbols H D.Code) (n : Nat) : Codec (Request H n) :=
  (Codec.prod Codec.string (Codec.prod Codec.string (Codec.list (atoms.term n)))).mapped
    (fun q => (q.constructor,q.field,q.arguments)) (fun (c,f,args) => some ⟨c,f,args⟩) (fun _ => rfl)

/-- The optional short address supplies candidate requests. Every finite
request also has a fair wire address, and both branches use the same audit. -/
def authority (atoms : ReceiptCodecs.Symbols H D.Code) (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (source : ModuleSource.Module) (globals : Scope H 0) (projections : Projections H) (qualify : String → Lean.Name)
    (quick : (k : Nat) → List (Request H k)) : CheckedPlacedSearch.Authority R :=
  let admitted := headers source globals projections qualify
  fun k Γ code => do
    let q ← if code < (quick k).length then (quick k)[code]?
      else FairReceiptSearch.candidate (reqCodec D atoms k) (code - (quick k).length)
    resolveFrom D choices fuel (fun name => admitted.bind (·.lookup name)) Γ q

theorem permits_iff (atoms : ReceiptCodecs.Symbols H D.Code) (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (source : ModuleSource.Module) (globals : Scope H 0) (projections : Projections H) (qualify : String → Lean.Name)
    (quick : (k : Nat) → List (Request H k)) (Γ : Ctx H n) (p : TypedPlace R Γ) :
    CheckedPlacedSearch.Permits (authority D atoms choices fuel source globals projections qualify quick) n Γ p ↔
      ∃ q, resolve D choices fuel source globals projections qualify Γ q = some p := by
  constructor
  · rintro ⟨i,ok⟩
    by_cases early : i < (quick n).length
    · simp only [authority,early,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨q,_,checked⟩ := ok
      exact ⟨q,checked⟩
    · simp only [authority,early,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨q,_,checked⟩ := ok
      exact ⟨q,checked⟩
  · rintro ⟨q,checked⟩
    let t := FairReceiptSearch.ticket (Binary.encodeWith (reqCodec D atoms n) q)
    refine ⟨t + (quick n).length,?_⟩
    have late : ¬ t + (quick n).length < (quick n).length := by omega
    simp only [authority,if_neg late,Nat.add_sub_cancel,t,FairReceiptSearch.at_own_ticket,Option.bind_eq_bind,Option.bind_some]
    exact checked


namespace NatVec
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open CorpusSteps.Append (inventory)
open CheckedPlacedSearch (Packet RootCode)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions
open FramedTransform (box)
open StructuralPhaseRules (frame)

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

abbrev ctx : Tower.Ctx 0 := .nil
abbrev atoms := FairNativeProfiles.natVec
abbrev heads := FairNativeProfiles.heads
abbrev scalars := PatternCodec.binaryScalars
abbrev wire := StructuralConvertedPrograms.wire (n := 0) heads scalars

def readHeader := header Corpus.NatVec.source Corpus.NatVec.globals (fun _ _ => none) Corpus.NatVec.qualify

set_option maxRecDepth 8192 in
theorem inferred : (readHeader "Cons").map fieldNames = some ["a","xs"] ∧
    (readHeader "Succ").map fieldNames = some ["previous"] ∧ (readHeader "Nil").map fieldNames = some [] ∧
    (readHeader "Append").isNone = true := by decide +kernel

abbrev consHeader := (readHeader "Cons").get (by decide +kernel)
abbrev lengthSlot : Fin consHeader.profile.arity := ⟨2,by decide +kernel⟩
abbrev tailSlot : Fin consHeader.profile.arity := ⟨0,by decide +kernel⟩

/-- All terms except the length agree. The fixed child would have to
inhabit Vec Nat 0 and Vec Nat 1, and the two result indices are 1 and 2. -/
theorem actual_dependencies :
    let p := consHeader.profile
    let args : Sub Tower.Head p.arity 0 := fun j => match j.val with
      | 0 => vnilApp natTm | 1 | 2 => zeroTm | _ => natTm
    let changed := Function.update args lengthSlot (succApp zeroTm)
    subst args (Ctx.lookup p.arguments tailSlot) = vecApp natTm zeroTm ∧
    subst changed (Ctx.lookup p.arguments tailSlot) = vecApp natTm (succApp zeroTm) ∧
    subst args p.result = vecApp natTm (succApp zeroTm) ∧
    subst changed p.result = vecApp natTm (succApp (succApp zeroTm)) ∧
    independent p lengthSlot = false := by decide +kernel

def args {n : Nat} (length head tail : Tower.Tm n) := [natTm,length,head,tail]
abbrev add {n : Nat} : Tower.Tm n := Programs.add zeroTm zeroTm
abbrev empty {n : Nat} : Tower.Tm n := vnilApp natTm
abbrev appendEmpty {n : Nat} : Tower.Tm n := Programs.append natTm zeroTm zeroTm empty empty

/-- These are candidate requests, without any proof or hand-written place.
All other requests remain available through the numeric ticket interface. -/
def requests (n : Nat) : List (Request Tower.Head n) :=
  [⟨"Cons","a",args zeroTm add empty⟩, ⟨"Cons","n",args zeroTm add empty⟩,
   ⟨"Cons","xs",args zeroTm zeroTm appendEmpty⟩, ⟨"Cons","a",args (succApp zeroTm) add empty⟩]

def catalogue := authority (R := Programs.rules) Programs.decoder atoms Programs.choices 96 Corpus.NatVec.source
  Corpus.NatVec.globals (fun _ _ => none) Corpus.NatVec.qualify requests

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem accepts_fields : (catalogue 0 ctx 0).isSome = true ∧ (catalogue 0 ctx 1).isNone = true ∧
    (catalogue 0 ctx 2).isSome = true ∧ (catalogue 0 ctx 3).isNone = true := by decide +kernel

theorem malformed_request :
    (resolveFrom Programs.decoder Programs.choices 96 readHeader ctx
      ⟨"Cons","absent",args zeroTm add empty⟩).isNone = true ∧
    (resolveFrom Programs.decoder Programs.choices 96 readHeader ctx
      ⟨"Cons","a",[natTm,zeroTm,add]⟩).isNone = true := by decide +kernel

/-- A length request is refused uniformly in the siblings, ambient context
and producer budget. This field fails the declaration's dependency test. -/
theorem no_length_request {k : Nat} (Γ : Tower.Ctx k) (fuel : Nat) (siblings : List (Tower.Tm k)) :
    resolve Programs.decoder Programs.choices fuel Corpus.NatVec.source Corpus.NatVec.globals (fun _ _ => none)
      Corpus.NatVec.qualify Γ ⟨"Cons","n",siblings⟩ = none := by
  have hdr : readHeader "Cons" = some consHeader := (Option.some_get _).symm
  change (readHeader "Cons" >>= _) = none
  rw [hdr]
  have unique : consHeader.names.count "n" = 1 := by decide +kernel
  have addr : consHeader.names.reverse.idxOf "n" = lengthSlot.val := by decide +kernel
  simp only [Option.bind_eq_bind,Option.bind_some,unique,guard,if_true,addr,lengthSlot.isLt,dif_pos]
  split
  · rename_i fits
    exact refuses_dependent Programs.decoder Programs.choices fuel Γ consHeader
      (fun i => siblings.reverse[i.val]'(fits.symm ▸ i.isLt)) lengthSlot (by decide +kernel)
  · rfl

/-- Even at the changed constructor result, the existing vector tail has
the wrong length for the validator. -/
theorem malformed_tail :
    (FormationSensitiveElaboration.elaborate Programs.rules Programs.decoder Programs.choices 96 ctx
      (vconsApp natTm (succApp zeroTm) zeroTm empty) (vecApp natTm (succApp (succApp zeroTm)))).isNone = true := by
  decide +kernel

abbrev resultType : Tower.Tm 0 := vecApp natTm (succApp zeroTm)
abbrev elemSource : Tower.Tm 0 := vconsApp natTm zeroTm add empty
abbrev tailSource : Tower.Tm 0 := vconsApp natTm zeroTm zeroTm appendEmpty
abbrev finish : Tower.Tm 0 := vconsApp natTm zeroTm zeroTm empty

def sortProof (a : Tower.Tm 0) := FormationSensitiveElaboration.elaborate Programs.rules Programs.decoder
  Programs.choices 96 ctx a (sortTm elementLevel)

def packetFor (label : Nat) (domain : Tower.Tm 0) (i : Fin inventory.length)
    (σ : Sub Tower.Head inventory[i].arity 0) : Option Packet := do
  let domainProof ← sortProof domain
  let outerProof ← sortProof resultType
  let c ← Hosting.propose Programs.decoder inventory (Γ := ctx) domain Programs.choices 96 i σ
  let root : RootCode Programs.decoder [] inventory ctx := (domainProof.context,(.sort elementLevel,domainProof.term),[],[c])
  let formation := (CheckedPlaceFormation.sortCodec Programs.decoder atoms 0).put (.sort elementLevel,outerProof.term)
  let stable := (ReceiptCodecs.conversion atoms 0).put (.refl resultType)
  return .place label formation stable (.root ((CheckedPlacedSearch.rootCodec Programs.decoder atoms [] inventory ctx).put root))

def elemPacket := packetFor 0 natTm ⟨0,by decide +kernel⟩ (fun _ => zeroTm)
def tailPacket := packetFor 2 (vecApp natTm zeroTm) ⟨2,by decide +kernel⟩
  (fun i => match i.val with | 0 => empty | 1 => zeroTm | _ => natTm)

def results (packet : Option Packet) (s : Tower.Tm 0) := packet.toList.toFinset.biUnion fun c =>
  CheckedPlacedSearch.run Programs.decoder atoms [] inventory catalogue c ctx resultType s

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem both_contracta : results elemPacket elemSource = {finish} ∧ results tailPacket tailSource = {finish} := by decide +kernel

def machine (packet : Option Packet) := (packet.map fun p =>
  PlacedTransform.install heads scalars Programs.decoder atoms [] inventory catalogue p ctx resultType).getD PlacedTransform.emptyMachine

private theorem crosses_of (packet : Option Packet) (s t : Tower.Tm 0) (hit : t ∈ results packet s) :
    FramedTransform.Cross (machine packet) (wire.store (resultType,s)) (wire.store (resultType,t)) := by
  obtain ⟨c,member,ok⟩ := Finset.mem_biUnion.mp hit
  have present := Option.mem_toList.mp (List.mem_toFinset.mp member)
  simp only [machine,present,Option.map_some,Option.getD_some]
  exact (PlacedTransform.installed_iff heads scalars Programs.decoder atoms [] inventory catalogue c ctx resultType s t).mpr ok

theorem installed_positions :
    FramedTransform.Cross (machine elemPacket) (wire.store (resultType,elemSource)) (wire.store (resultType,finish)) ∧
    FramedTransform.Cross (machine tailPacket) (wire.store (resultType,tailSource)) (wire.store (resultType,finish)) := by
  apply And.intro <;> apply crosses_of
  · rw [both_contracta.1]; exact Finset.mem_singleton_self _
  · rw [both_contracta.2]; exact Finset.mem_singleton_self _

/-- A direct probe of the executable installed instruction sequence. -/
def runThree (packet : Option Packet) (s : Tower.Tm 0) :=
  let m := machine packet
  let next := Executable.successors m.hooks m.rows
  let input := frame false (wire.store (resultType,s))
  ((next input).flatMap next).flatMap next

end NatVec

end Mettapedia.GSLT.LanguageDef.DependentSignatures.AuthoredConstructorPlaces
