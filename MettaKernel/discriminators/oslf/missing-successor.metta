; The single supplied marking has an edge to an unlisted marking.
; A partial table must never present this input as terminal.
!(import! &self ./measure.metta)
!(import! &self ./cases.metta)

!(let $net (fs:read-text "../../../lean/mettapedia/artifacts/oslf-languages/Petri.module")
   (system:write stdout
     (survey:table Marking $net () "Marking" (marking-tests) ((AB "(bag A B)")))))
