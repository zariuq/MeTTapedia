module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSelfEditControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PinnedRuleUse
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearchDispatcher

/-! # What changes when code itself is observable
A guard can see an ordinary code atom in the data space. Moving code into
that space need not preserve an earlier answer. Choosing a separate code
source does not silently filter anything from either ordinary space. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleObservationControls
open GroundLiveDispatcher Publication RulePositions RuleDomains RuleData RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleSelfEditControls (initial middle editor worker updated policy replaceAt code access grant)

def anchor : Clause Unit := ⟨⟨(),⟨[],[],[],[],[]⟩,[]⟩,[],[],[]⟩
def asksForAbsence : Clause Unit := ⟨⟨(),⟨[],[],[],[.predicate .none ((clause unit).write anchor)],[]⟩,[]⟩,[],[],[]⟩
def module_ := FixedRuleReflection.bank unit [asksForAbsence,anchor]
def emptyData : State T Nat := ⟨(),[],∅,fun _ => .leaf []⟩
def sameSpace : State T Nat := ⟨(),[],module_.live,module_.label⟩

theorem code_is_visible :
    (RuleSearch.enumerate ∅ module_ access [code 0] top none grant emptyData).card = 1 ∧
    (RuleSearch.enumerate ∅ (RuleHistory.self sameSpace) access [code 0] top none grant sameSpace).card = 0 ∧
    (RuleSearch.enumerate ∅ module_ access [] top none grant emptyData).card = 0 := by decide +kernel

def ctx : RuleHistory.Context Unit Nat Nat :=
  ⟨unit,RuleHistory.self,fun _ => [code 0,code 1,code 3],fun _ => access,fun _ => policy,fun _ => none,fun _ => grant⟩

theorem old_body_is_not_a_live_lookup :
    (PinnedRuleUse.commit? ctx middle (code 1,worker) (replaceAt (code 2))).isNone ∧
    (PinnedRuleUse.commit? ctx middle (code 1,updated) (replaceAt (code 2))).isSome ∧
    (PinnedRuleUse.commit? ctx middle (code 3,worker) (replaceAt (code 2))).isSome := by decide +kernel

/-- Prefix-free framing of literal Unicode scalar fields for the portable
examples. Invalid scalar encodings are rejected, not changed to a fallback
character. It is an instance of the host-supplied codec, not a syntax
requirement on MeTTa symbols. -/
def spelling : SymbolCodec where
  literal w := Mettapedia.Algorithms.Compression.Framing.encodePadded
    (w.map (fun c => Mettapedia.UniversalAI.TimeBoundedAIXI.Coding.encodeNatBits c.toNat))
  spell b := (Mettapedia.Algorithms.Compression.Framing.decodePadded b).bind
    (List.mapM fun bs => character.read (.leaf bs))
  roundtrip w := by
    rw [Mettapedia.Algorithms.Compression.Framing.decodePadded_encode]
    dsimp only [Option.bind_some]; induction w with
    | nil => rfl
    | cons c w ih =>
      have head_ : character.read (.leaf (Mettapedia.UniversalAI.TimeBoundedAIXI.Coding.encodeNatBits c.toNat)) = some c := character.read_write c
      simp [head_,ih]

def sym (s : String) : Tree := .leaf (spelling.literal s.toList)
def hostTag := [true,false,true]
def hosts (word : String) (n : Nat) : State T Nat :=
  ⟨(),[],Finset.range n,fun _ => .node hostTag [sym word]⟩

/-- Each matching occurrence and each legal captured span is independent
evidence. The output value is deliberately constant so losing witnesses
cannot be detected by comparing successor values alone. -/
def capturing (word : String) (needle : Char) (port required : Nat) : Clause Unit :=
  let open_ := (RegularExpression.char (.any : Mettapedia.Computability.RegularLanguages.Atom Char)).star
  let value := sym (String.singleton needle)
  ⟨⟨(),⟨[],[sym word],[],[.count (sym word) required],[value]⟩,[sym word]⟩,[.fresh],
    [(.read 0,Mettapedia.Computability.RegularLanguages.literal (hostTag,port))],
    [⟨.read 0,⟨open_,Mettapedia.Computability.RegularLanguages.literal needle,open_⟩,value⟩]⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleObservationControls
