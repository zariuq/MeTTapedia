(: mixed-recipe (-> Atom Expression Expression))
(= (mixed-recipe $left $right) (quote (recipe-pair $left $right)))
!(mixed (collapse (mixed-recipe (println! must-stay-held) (quote (strict value)))))
!(remove-atom &self (: mixed-recipe (-> Atom Expression Expression)))
!(after-demand-edit (collapse (mixed-recipe (println! now-demanded) (quote (strict value)))))

