module

public import Mettapedia.Logic.TierZero.QMetagraph.Imports
public import Mettapedia.Languages.MeTTa.Relay.ClauseTransport

/-!
# Relocating Relay clause articles by their imports

An article addresses its requested roots first and appends derived rows
in proof order. The receiver can have unrelated earlier results in its
store. An index hit is licensed only when it denotes a row of that store
in the chosen theory. Earlier references are relocated, while each new
row is addressed by its position in the article. The exact sequence of
new clauses, including repetitions, is preserved.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle

open Mettapedia.Logic.LP ClauseModels Addressed
open Mettapedia.Logic.TierZero.QMetagraph.Imports

variable {K D : Type} {d : Alphabet} {world : K} {index : Index K D (Row (sig d))}
    {req : Request D (Row (sig d))} {store out : Problem (sig d)} {cs : List Instruction}

/-- Only entries actually backed by the receiver's store may be cited.
No agreement on the producer's memory addresses is required. -/
theorem link_article (licensed : Sound world index (· ∈ store))
    (available : Available world index req)
    (accepted : replayRows d (req.map Prod.snd) cs = some out) :
    ∃ f : Nat → Nat,
      (∀ i, i < req.length → store[f i]? = (req.map Prod.snd)[i]?) ∧
      replayRows d store (cs.map (move (relocate req.length store.length f))) = some out := by
  obtain ⟨f,same⟩ := relocation licensed available
  refine ⟨f,same,?_⟩
  have result := replayRows_move (ys := store) f accepted
    (fun _ _ i _ hi => same i (by simpa using hi))
  simpa using result

/-- A contradiction obtained in the linked article refutes the receiver's
actual premises. The body may draw on a proper subset of those premises. -/
theorem linked_refutation (licensed : Sound world index (· ∈ store))
    (available : Available world index req)
    (accepted : replayRows d (req.map Prod.snd) cs = some out)
    (empty : [] ∈ out)
    (D' : Type*) [(FirstOrderBridge.language (sig d)).Structure D'] [Nonempty D'] :
    ¬ Models store D' := by
  intro model
  obtain ⟨_,_,replayed⟩ := link_article licensed available accepted
  have combined := replayRows_sound replayed model
  obtain ⟨x⟩ := ‹Nonempty D'›
  obtain ⟨l,mem,_⟩ := combined [] (List.mem_append_right _ empty) (fun _ => x)
  exact List.not_mem_nil mem

end Mettapedia.Languages.MeTTa.Relay.ClauseArticle
