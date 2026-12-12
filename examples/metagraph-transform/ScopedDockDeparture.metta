; The textual elaborator has no subset annotation. Supply the checked
; binding declaration on the language value and leave the entry rule alone.
(= (dock-demo:site $name $side $pattern $index)
   (let (some $path) (gslt:first-occurrence $name $pattern)
     (occurrence $name $side $path (LCons (bvar $index) LNil))))

(= (dock-demo:departure (rewrite "Exit" $ctx $premises $left $right none))
   (let* (($member-in (dock-demo:site "member" left $left 1))
          ($member-out (dock-demo:site "member" right $right 0))
          ($rest-in (dock-demo:site "rest" left $left 0))
          ($rest-out (dock-demo:site "rest" right $right 0))
          ($names (LCons (tbase "Name") LNil))
          ($deps (LCons ("member" $names) (LCons ("rest" $names) LNil)))
          ($sites (LCons $member-in (LCons $member-out (LCons $rest-in (LCons $rest-out LNil))))))
     (gslt:erase-rule (rewrite "Exit" $ctx $premises $left $right (spec $deps $sites)))))

(= (dock-demo:attach LNil) LNil)
(= (dock-demo:attach (LCons (rewrite $name $ctx $ps $l $r $b) $tail))
   (let $rule (rewrite $name $ctx $ps $l $r $b)
     (LCons (if (== $name "Exit") (dock-demo:departure $rule) $rule)
            (dock-demo:attach $tail))))

(= (dock-demo:read $path)
   (let (gslt:language (language $name $types $terms $equations $rules))
        (gslt:read-module-theory $path "")
     (language $name $types $terms $equations (dock-demo:attach $rules))))

(= (dock-demo:write $path $start $depth $targets $out)
   (gslt:reach-language-write LNil exhaustive (dock-demo:read $path)
     LNil "World" $start $depth $targets LNil $out))
