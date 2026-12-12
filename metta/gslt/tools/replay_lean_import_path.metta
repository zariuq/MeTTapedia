!(import! &self (library lib_module))
!(import! &self str)

; Require a unique completed rewrite at each edge and at the terminal view.
(= (lean-import:walk $language $term $remaining $work)
   (case (langdef:rewrite-term-at-data $language "ImportView" "ImportView" 8 $work
            (LangDef:RelationRows) $term)
     (((LangDef:ContextualTermResults LangDef:ContextComplete (LangDef:ContextualTermResult $next $trace))
       (if (== $remaining 0) $next (lean-import:walk $language $next (- $remaining 1) $work)))
      ($other (ImportPathRefused $other)))))

(= (lean-import:replay $directory $path $length $work)
   (let* (($reader (langdef:load-baked-parser "module-core-reader"))
          ($prim (module:read-file $reader "prim" (str:concat $directory "/KernelPrim.module")))
          ($scope (module:read-file $reader "scope" (str:concat $directory "/LeanModuleScope.module")))
          ($phase (module:read-file $reader "phase" (str:concat $directory "/LeanModulePhase.module")))
          ($paths (module:read-file $reader "paths" (str:concat $directory "/LeanImportPath.module")))
          ($closedReader (langdef:close-parser $reader))
          ($catalog (LCons (ModuleCatalogEntryV1 "KernelPrim.module" $prim)
                    (LCons (ModuleCatalogEntryV1 "LeanModuleScope.module" $scope)
                    (LCons (ModuleCatalogEntryV1 "LeanModulePhase.module" $phase) LNil))))
          ($presentation (module:assemble $paths "Paths" LNil $catalog OriginViewV1 "lean-import-path"))
          ($core (module:core $presentation "Paths"))
          ($language (langdef:load-language-value $core))
          ($result (lean-import:walk $language
                     (path.run (scope.visible (bool.t) (bool.t)) (bool.f) $path) $length $work))
          ($closedLanguage (langdef:close-language $language)))
     $result))
