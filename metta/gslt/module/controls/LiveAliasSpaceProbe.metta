; Compare literal, alias and unrelated root queries on one authored module.
; Report what the selected backend actually produced; an empty answer on
; the alias is not a golden result.
!(import! &self (library lib_module))
!(import! &self system)
!(import! &self str)
!(let*
  (($directory (system:entry-directory))
   ($path (str:concat $directory "/LiveAliasSpace.module"))
   ($reader (langdef:load-baked-parser "module-core-reader"))
   ($source (module:read-file $reader "live-alias-probe" $path))
   ($closed-reader (langdef:close-parser $reader))
   ($pres (module:assemble $source "Root" LNil LNil OriginViewV1 "live-alias-probe"))
   ($core (module:core $pres "LiveAliasSpace"))
   ($language (langdef:load-language-value $core))
   ($literal (langdef:rewrite-term-at-data $language "Answer" "Answer" 4 100000
               (LangDef:RelationRows) (Probe (Cold))))
   ($alias (langdef:rewrite-term-at-data $language "Answer" "Answer" 4 100000
             (LangDef:RelationRows) (Probe (Chill))))
   ($unrelated (langdef:rewrite-term-at-data $language "Answer" "Answer" 4 100000
                 (LangDef:RelationRows) (Probe (Solo))))
   ($closed-language (langdef:close-language $language)))
  (ProbeResults (Literal $literal) (Alias $alias) (Unrelated $unrelated)))
