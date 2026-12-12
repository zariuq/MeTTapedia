(= (retry-origin-f $x fixed) (saved $v $v))
(= (retry-origin-f $x fixed) (saved $v $v))
!(let ((saved $p $pp) (saved $q $qq)) (collapse (retry-origin-f wanted $caller))
    (sharing (== $p $pp) (== $q $qq) (== $p $q)))
