module

public import Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings.Core
public import Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings.Controls

/-! The streaming store simulation and its executable checks. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface
open Mettapedia.Languages.MeTTa.ContextualTransform
open PeTTaStoreSelection (atomFrames selectedRows Removal)
open PeTTaQueryInterpretation (scan joinedRequest)
open AddAtomStep (addRequest addRequest_admitted)
open Unifying (resolve queryJoin queryLegs joinedBodies)
open NamedSpaces (Handle)


namespace Controls

/-- What a request takes, reads and makes. -/
def shape (request : OrderedStore.Publication Atom Row) : List Row × List Row × List Row :=
  projectRequest request

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings
