; readout-ev: an explicit adapter between readout and the positive evidence
; algebra of the evidence module. Its ev: alias is private to this adapter.
;
; The support of an answer: each report that checks is a root (Given ID); several
; reports are alternatives (Either). Whether the answer survives a withdrawal,
; in how many ways, and its minimal supports are then ev: questions.
!(import! &self readout)
!(import-as! &self evidence ev)

(= (readout-ev:roots $q $reports)
   (if (== $reports ()) ()
     (let (Report $id $rq $ev) (car-atom $reports)
       (let $rest (readout-ev:roots $q (cdr-atom $reports))
         (if (== $rq $q)
           (case (readout:verdict $q $ev)
             ((Holds (cons-atom (Given $id) $rest))
              (Entailed (cons-atom (Given $id) $rest))
              (Fails (cons-atom (Given $id) $rest))
              (Independent (cons-atom (Given $id) $rest))
              ($other $rest)))
           $rest)))))

(= (readout-ev:support $q $reports) (readout-ev:either (readout-ev:roots $q $reports)))
(= (readout-ev:either $gs)
   (if (== $gs ()) None
     (if (== (cdr-atom $gs) ()) (car-atom $gs)
       (Either (car-atom $gs) (readout-ev:either (cdr-atom $gs))))))

(= (readout-ev:survives $q $reports $live)
   (let $p (readout-ev:support $q $reports)
     (if (== $p None) (NoSupport $q) (ev:holds $p $live))))
(= (readout-ev:ways $q $reports $live)
   (let $p (readout-ev:support $q $reports)
     (if (== $p None) 0 (ev:count $p $live))))
