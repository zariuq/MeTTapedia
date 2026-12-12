module

public import Mettapedia.Logic.WorldModel.Indexed.Doctrine
public import Mettapedia.Logic.WorldModel.Indexed.FixedQueryBridge
public import Mettapedia.Logic.WorldModel.Indexed.DependentProfiles
public import Mettapedia.Logic.WorldModel.Indexed.Survival
public import Mettapedia.Logic.WorldModel.Indexed.SourceExample
public import Mettapedia.Logic.WorldModel.Indexed.LawBridges
public import Mettapedia.Logic.WorldModel.Indexed.BridgesWellbeing
public import Mettapedia.Logic.WorldModel.Indexed.Contracts
public import Mettapedia.Logic.WorldModel.Indexed.ContractBridges
public import Mettapedia.Logic.WorldModel.Indexed.Quantifiers
public import Mettapedia.Logic.WorldModel.Indexed.SourceQuantifiers
public import Mettapedia.Logic.WorldModel.Indexed.InstitutionBridge
public import Mettapedia.Logic.WorldModel.Indexed.HyperdoctrineBridge
public import Mettapedia.Logic.WorldModel.Indexed.Modalities
public import Mettapedia.Logic.WorldModel.Indexed.PotentialistBase
public import Mettapedia.Logic.WorldModel.Indexed.ModalityControls
public import Mettapedia.Logic.WorldModel.Indexed.Gluing
public import Mettapedia.Logic.WorldModel.Indexed.NonAdditive

import all Mettapedia.Logic.WorldModel.Indexed.Doctrine
import all Mettapedia.Logic.WorldModel.Indexed.FixedQueryBridge
import all Mettapedia.Logic.WorldModel.Indexed.DependentProfiles
import all Mettapedia.Logic.WorldModel.Indexed.Survival
import all Mettapedia.Logic.WorldModel.Indexed.SourceExample
import all Mettapedia.Logic.WorldModel.Indexed.LawBridges
import all Mettapedia.Logic.WorldModel.Indexed.BridgesWellbeing
import all Mettapedia.Logic.WorldModel.Indexed.Contracts
import all Mettapedia.Logic.WorldModel.Indexed.ContractBridges
import all Mettapedia.Logic.WorldModel.Indexed.Quantifiers
import all Mettapedia.Logic.WorldModel.Indexed.SourceQuantifiers
import all Mettapedia.Logic.WorldModel.Indexed.InstitutionBridge
import all Mettapedia.Logic.WorldModel.Indexed.HyperdoctrineBridge
import all Mettapedia.Logic.WorldModel.Indexed.Modalities
import all Mettapedia.Logic.WorldModel.Indexed.PotentialistBase
import all Mettapedia.Logic.WorldModel.Indexed.ModalityControls
import all Mettapedia.Logic.WorldModel.Indexed.Gluing
import all Mettapedia.Logic.WorldModel.Indexed.NonAdditive
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# The indexed world-model doctrine

* `Doctrine`: worlds, profiles, fibres, the total category and its fibration.
* `FixedQueryBridge`: the one-world fibre is the fixed-question calculus.
* `DependentProfiles`: answer types that depend on the question.
* `Survival`, `SourceExample`, `LawBridges`, `BridgesWellbeing`: what survives a
  lossy map, an open-ended base, and the local statements of the law.
* `Contracts`, `ContractBridges`: graded arrows.
* `Quantifiers`, `SourceQuantifiers`, `InstitutionBridge`, `HyperdoctrineBridge`: quantifiers,
  Beck–Chevalley, and the existing institution and hyperdoctrine.
* `Modalities`, `PotentialistBase`, `ModalityControls`: extension necessity.
* `Gluing`: states across worlds and gluing.
* `NonAdditive`: negative controls.
-/

end
