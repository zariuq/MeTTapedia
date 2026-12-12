(= (outer-recipe) (quote editor))
(= (outer-recipe) (flag a))
!(before-edit (collapse (let $v (outer-recipe)
    (if (== $v editor)
        (let $_ (add-atom &self (= (flag $x) (active $x))) changed)
        $v))))
!(fresh (collapse (outer-recipe)))

