; Write the generated table to standard output. The caller publishes
; it only after the finite graph and all typed predicates have succeeded.
!(import! &self ./measure.metta)
!(import! &self ./cases.metta)

!(let* (($rho (fs:read-text "../../../lean/mettapedia/artifacts/oslf-languages/Rho.module"))
        ($net (fs:read-text "../../../lean/mettapedia/artifacts/oslf-languages/Petri.module")))
   (case (collapse (collect-observations $rho $net))
     ((($data) (system:write stdout $data))
      ($_ (survey:stop malformed-survey)))))
