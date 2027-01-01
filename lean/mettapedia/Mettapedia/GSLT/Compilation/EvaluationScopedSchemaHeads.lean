module

public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
public import Mettapedia.GSLT.LanguageDef.BindingSignatureWire
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PresentationIntrinsicBinding

/-! # A faithful head presentation derived from the guest binding signature

Ordinary heads use the existing typed constructor codec, including its
scope and result sort. A metavariable head uses its declaration ordinal
in a distinct tag. The finite-alphabet word uses one radix-five digit per
symbol, preserving leading and trailing zeros without repeated pairing.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.WireCodec
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open LanguageDef.BindingSyntax (signatureOf)

def wordCode : List Binary.Alphabet → Nat
  | [] => 0
  | a :: xs => 5 * wordCode xs + a.val + 1

def wordAt : (n : Nat) → List Binary.Alphabet
  | 0 => []
  | n+1 => ⟨n % 5,Nat.mod_lt _ (by decide)⟩ :: wordAt (n / 5)
termination_by n => n
decreasing_by omega

private theorem word_roundtrip : ∀ w, wordAt (wordCode w) = w
  | [] => by simp [wordCode,wordAt]
  | a :: xs => by
    rw [wordCode,wordAt]
    congr 1
    · apply Fin.ext
      simp [Nat.add_mod,a.isLt]
    · simpa [Nat.mul_add_div (by decide : 0 < 5),Nat.div_eq_of_lt a.isLt] using word_roundtrip xs

abbrev Decl (l : LanguageDef.Source) := List (MetaArity (signatureOf l))
abbrev H (l : LanguageDef.Source) (M : Decl l) := CommonABT.Head (Family (signatureOf l) M)

def pack {l : LanguageDef.Source} {M : Decl l} : H l M → Presentation.Payloads.Head
  | ⟨s,.inl head⟩ => .symbol (wordCode (Binary.encodeWith (LanguageDef.BindingSyntax.Wire.operatorCodec l) ⟨s,head⟩))
  | ⟨_,.inr (.mk j)⟩ => .hole j.val

def unpack (l : LanguageDef.Source) (M : Decl l) : Presentation.Payloads.Head → Option (H l M)
  | .symbol n => (Binary.decodeWith (LanguageDef.BindingSyntax.Wire.operatorCodec l) (wordAt n)).map
      (fun h => ⟨h.1,.inl h.2⟩)
  | .hole n => if h : n < M.length then some ⟨_,.inr (.mk ⟨n,h⟩)⟩ else none
  | _ => none

abbrev Descriptor :=
  (String × List Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl × List Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule) ×
    List (List Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr × Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr) × List Nat

def descriptorCodec : Codec Descriptor :=
  let ty := LanguageDef.BindingSyntax.Wire.typeCodec
  Codec.prod LanguageDef.BindingSyntax.Wire.Header.codec (Codec.prod (Codec.list (Codec.prod (Codec.list ty) ty)) (Codec.list Codec.nat))

def descriptor (l : LanguageDef.Source) (M : Decl l) (table : List Nat) : Descriptor :=
  (LanguageDef.BindingSyntax.Wire.Header.value l,M,table)

def key (family : String) (data : Descriptor) : Mettapedia.GSLT.Parsing.ExactPresentation.Key :=
  ⟨family,wordCode (Binary.encodeWith descriptorCodec data)⟩

private theorem key_injective (family : String) : Function.Injective (key family) := by
  intro a b eq
  have num := congrArg Mettapedia.GSLT.Parsing.ExactPresentation.Key.version eq
  have words := congrArg wordAt num
  change wordAt (wordCode (Binary.encodeWith descriptorCodec a)) = wordAt (wordCode (Binary.encodeWith descriptorCodec b)) at words
  rw [word_roundtrip,word_roundtrip] at words
  exact Option.some.inj (by simpa only [Binary.decodeWith_encodeWith] using congrArg (Binary.decodeWith descriptorCodec) words)

/-- Repeated heads share an entry in the local symbol table. The sparse
encoding is reserved for heads outside that table. The ordinary payload
represents a symbol index in unary, so compact indices matter here. -/
def short (table : List Nat) : Presentation.Payloads.Head → Presentation.Payloads.Head
  | .symbol n => if n ∈ table then .symbol (table.idxOf n) else .name n
  | other => other

def expand (table : List Nat) : Presentation.Payloads.Head → Option Presentation.Payloads.Head
  | .symbol i => table[i]?.map .symbol
  | .name n => some (.symbol n)
  | .hole i => some (.hole i)
  | .quotedRule _ => none

theorem expand_short (l : LanguageDef.Source) (M : Decl l) (table : List Nat) : ∀ h : H l M,
    (expand table (short table (pack h))).bind (unpack l M) = some h
  | ⟨s,.inl h⟩ => by
    let n := wordCode (Binary.encodeWith (LanguageDef.BindingSyntax.Wire.operatorCodec l) ⟨s,h⟩)
    change ((expand table (if n ∈ table then .symbol (table.idxOf n) else .name n)).bind _) = _
    by_cases used : n ∈ table
    · simp [used,expand,List.getElem?_idxOf,unpack,n,word_roundtrip,Binary.decodeWith_encodeWith]
    · simp [used,expand,unpack,n,word_roundtrip,Binary.decodeWith_encodeWith]
  | ⟨_,.inr (.mk j)⟩ => by simp [short,pack,expand,unpack,j.isLt]

@[inline] def headsWith (l : LanguageDef.Source) (M : Decl l) (table : List Nat) :
    Presentation.Intrinsic.HeadPresentation (Family (signatureOf l) M) where
  key := key "language-binding-operator-table" (descriptor l M table)
  view := fun h => short table (pack h)
  expand := fun h => (expand table h).bind (unpack l M)
  expand_view := expand_short l M table

/-- Two documents use the same head dictionary exactly when their complete
declaration headers, metavariable arities and ordered symbol tables agree.
Changing only the rewrite rows does not change ordinary head decoding. -/
theorem key_exact (l l' : LanguageDef.Source) (M : Decl l) (N : Decl l') (a b : List Nat) :
    (headsWith l M a).key = (headsWith l' N b).key ↔
      LanguageDef.BindingSyntax.Wire.Header.value l = LanguageDef.BindingSyntax.Wire.Header.value l' ∧ M = N ∧ a = b := by
  change key _ (descriptor l M a) = key _ (descriptor l' N b) ↔ _
  rw [(key_injective _).eq_iff]
  simp [descriptor]

/-- Reserve compact codes for constructors with ordinary fields. A premise
result can introduce one of these heads even when the initial store omits it. -/
def simpleSymbols (l : LanguageDef.Source) : List Nat := l.terms.attach.filterMap fun (g : {g : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule // g ∈ l.terms}) => do
  if bare : LanguageDef.WellSorted.usesBareCollection? g.val = false then
    let ordinary : ¬ LanguageDef.WellSorted.UsesBareCollection g.val := fun used => by
      have yes := (LanguageDef.WellSorted.usesBareCollection?_eq_true_iff g.val).mpr used
      simp [bare] at yes
    let scopes ← LanguageDef.BindingSyntax.Wire.scopes? g.val.params (g.val.params.map (fun p => ([],p.typeExpr)))
    let op := LanguageDef.BindingSyntax.Operator.constructor g.val g.property ordinary scopes
    return wordCode (Binary.encodeWith (LanguageDef.BindingSyntax.Wire.operatorCodec l) ⟨_,op⟩)
  else none

mutual
def symbols {l : LanguageDef.Source} {M : Decl l} : {Γ : Ctx (signatureOf l)} → {s : (signatureOf l).Srt} →
    Term (Family (signatureOf l) M) Γ s → List Nat
  | _,_,.var _ => []
  | _,s,.op (.inl h) xs =>
    wordCode (Binary.encodeWith (LanguageDef.BindingSyntax.Wire.operatorCodec l) ⟨s,h⟩) :: argSymbols xs
  | _,_,.op (.inr (.mk _)) xs => argSymbols xs
def argSymbols {l : LanguageDef.Source} {M : Decl l} :
    {as : List (List (signatureOf l).Srt × (signatureOf l).Srt)} → {Γ : Ctx (signatureOf l)} →
    Args (Family (signatureOf l) M) as Γ → List Nat
  | _,_,.nil => []
  | _,_,.cons a as => symbols a ++ argSymbols as
end

theorem compact_symbol {l : LanguageDef.Source} {M : Decl l} (t : List Nat) {s : (signatureOf l).Srt}
    {Γ : Ctx (signatureOf l)} (h : (signatureOf l).Op s) (xs : Args (Family (signatureOf l) M) ((signatureOf l).arity h) Γ)
    (member : ∀ n ∈ symbols (Term.op (.inl h) xs), n ∈ t) :
    ∃ i < t.length, (headsWith l M t).view (sort := ()) ⟨s,.inl h⟩ = .symbol i := by
  let n := wordCode (Binary.encodeWith (LanguageDef.BindingSyntax.Wire.operatorCodec l) ⟨s,h⟩)
  have present : n ∈ t := member n List.mem_cons_self
  exact ⟨_,List.idxOf_lt_length_of_mem present,by change (if n ∈ t then _ else _) = _; simp [present,n]⟩

end Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
