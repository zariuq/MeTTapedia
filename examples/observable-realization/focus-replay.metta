; This client is for current CeTTa's default PeTTa. Load the individual
; resolution_replay, kbo and unit_superposition_replay examples first.
; A candidate is only a hint. Read the goal again, and let the existing
; unit replay code check this fixed source equation and ordering.
(= (sp:direction forward) ATP.LeftToRight)
(= (sp:direction reverse) ATP.RightToLeft)

(= (sp:validate (Candidate eq $id (bind x $term) $dir $path (neg $derived)))
   (let* (($parent (match &self (Goal $id (neg $atom)) $atom))
          ($eq (ATP.Pos (ATP.Eq (f (ATP.Var x)) (g (ATP.Var x)))))
          ($side (sp:direction $dir))
          ($ok (atp:superposition:check-unit-step
                 ($eq) ((ATP.Neg $parent)) (ATP.Subst ((ATP.Bind x $term)))
                 $eq $side (ATP.Neg $parent) (ATP.Position $path)
                 (ATP.KBO 1 1 () (f g h q r a b c ATP.Eq))
                 ((ATP.Neg $derived)))))
     (Replay $id $path $ok)))

!(let $job (sp:offers) (sp:validate $job))
