module

public import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeExamples
public meta import Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeExamples

/-! Runtime controls for Answers. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.Answers



set_option stderrAsMessages false in
#eval Mettapedia.OSLF.NativeTypes.Generation.AuthoredPipeline.Controls.runAnswersFixtures

end Mettapedia.OSLF.NativeTypes.Generation.AuthoredNativeRuntimeControls.Answers
