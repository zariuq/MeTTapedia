module

public import Mettapedia.OSLF.NativeTypes.Consumers.DependentChecking
public import Mettapedia.OSLF.NativeTypes.Consumers.DependentCheckingControls
public import Mettapedia.OSLF.NativeTypes.Consumers.MM0Admission
public import Mettapedia.OSLF.NativeTypes.Consumers.MM0AdmissionControls
public import Mettapedia.OSLF.NativeTypes.Consumers.PLNEvidence
public import Mettapedia.OSLF.NativeTypes.Consumers.PLNEvidenceControls
public import Mettapedia.OSLF.NativeTypes.Consumers.WorldObservations
public import Mettapedia.OSLF.NativeTypes.Consumers.MM2Batch
public import Mettapedia.OSLF.NativeTypes.Consumers.MM2BatchControls
public import Mettapedia.OSLF.NativeTypes.Consumers.ExecutorQualification
public import Mettapedia.OSLF.NativeTypes.Consumers.ExecutorQualificationControls
public import Mettapedia.OSLF.NativeTypes.Consumers.MeTTaSpace
public import Mettapedia.OSLF.NativeTypes.Consumers.MeTTaSpaceControls
public import Mettapedia.OSLF.NativeTypes.Consumers.MeTTaSpaceSpatial
public import Mettapedia.OSLF.NativeTypes.Consumers.MeTTaSpaceSpatialControls
public import Mettapedia.OSLF.NativeTypes.Consumers.IndexedAppend
public import Mettapedia.OSLF.NativeTypes.Consumers.MeTTaSpaceFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.IndexedAppendFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.MeTTaSpaceSpatialFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.PLNEvidenceFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.MM0AdmissionFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.ExecutorQualificationFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.MM2BatchFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.MM2BatchFrontDoorControls
public import Mettapedia.OSLF.NativeTypes.Consumers.DependentCheckingFrontDoor
public import Mettapedia.OSLF.NativeTypes.Consumers.DependentCheckingFrontDoorControls

/-! # Executable observations for existing dependent, proof and runtime consumers.

WorldObservations decides agreement on finitely supported ledgers and returns
a distinguishing query on disagreement. The executable WM examples are in
`Product.WorldQuestions`. The `*FrontDoor` modules present the other consumers
through generated native types. Each check or generated native type is
a formula of Φ(L) over the consumer's system, with controls the kernel evaluates where the inputs are pure. -/

@[expose] public section
