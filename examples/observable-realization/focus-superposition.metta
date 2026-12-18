; One matching rule for an inspectable, finite vocabulary of contexts.
; A Focus relates the original literal and selected term to a new
; literal and replacement. The other arguments must stay the same.
; These are candidates, not checked proof steps: "reverse" is deliberately
; generated even though it fails an ordering with f above g.

(Unit eq (bind x $x) (f $x) (g $x))
(Orient forward $l $r $l $r)
(Orient reverse $l $r $r $l)

(Goal simple (neg (q (f a))))
(Goal deep (neg (r a (h (f b)))))
(Goal twins (neg (r (f a) (f a))))
(Goal backwards (neg (q (g c))))
(Goal mismatch (neg (q (j a))))

(Focus (1)   (neg (q $u))        $u (neg (q $v))       $v)
(Focus (1)   (neg (r $u $z))     $u (neg (r $v $z))    $v)
(Focus (2)   (neg (r $z $u))     $u (neg (r $z $v))    $v)
(Focus (2 1) (neg (r $z (h $u))) $u (neg (r $z (h $v))) $v)

(= (sp:offers)
   (match &self
     (, (Unit $e $subst $l $r)
        (Orient $d $l $r $from $to)
        (Goal $id $parent)
        (Focus $path $parent $from $child $to))
     (Candidate $e $id $subst $d $path $child)))

!(sp:offers)
