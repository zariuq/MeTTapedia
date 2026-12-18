; A unit-superposition experiment for CeTTa's Prime draft. Load its
; examples/atp/prime/search_modules.metta first. Clauses here are data:
; function symbols have no evaluator rules, targets and facts are ground,
; and input names are unique in their role.
;
; One step rewrites a non-root occurrence in a unit target by a positive
; equation. Then a complementary ground unit may close the branch. This is
; not a saturation decision procedure. The saved jobs are ordinary data.

; Make one fresh evaluator variable per object-variable name on the
; chosen source side. Repeated occurrences share that same variable.
; The ordinary unifier fills the environment used for replay.

(= (sp:holes $term $env)
   (case $term
     (((ATP.Var $v)
        (case (atp:resolution:lookup $env $v)
          (((ATP.Binding $prior) $env)
           (ATP.NoBinding (cons-atom (ATP.Bind $v $fresh) $env)))))
      ($_ (if (== (get-metatype $term) Expression)
              (sp:collect $term $env)
              $env)))))

(= (sp:collect () $env) $env)
(= (sp:collect $terms $env)
   (let ($head $rest) (decons-atom $terms)
     (let $new (eval (sp:holes $head $env))
       (sp:collect $rest $new))))

(= (sp:match $from $to $node)
   (let $env (eval (sp:holes $from ()))
     (let $pattern (eval (atp:resolution:substitute-term $env $from))
       (unify $pattern $node
         (Matched (ATP.Subst $env) (atp:resolution:substitute-term $env $to))
         (empty)))))

; Enumerate all argument positions (one-based), including nested ones.
; The position remains attached even if two subterms have the same value.
(= (sp:below $term $path)
   (if (== (get-metatype $term) Expression)
       (let ($head $args) (decons-atom $term)
          (sp:args $args $path 1))
       (empty)))

(= (sp:args () $path $n) (empty))
(= (sp:args $args $path $n)
   (let ($arg $tail) (decons-atom $args)
     (let $next (eval (atp:resolution:append $path (cons-atom $n ())))
       (superpose ((At (ATP.Position $next) $arg)
                   (sp:below $arg $next)
                   (sp:args $tail $path (+ $n 1)))))))

; Bind the inputs before inspecting the literal; a named binding may
; otherwise be inspected as syntax. "no-vars" is a constant with no
; variables, so dominance by it restricts this search to ground targets.
(= (sp:discover $kbo $eq $lit)
   (let* (($rule $eq) ($target $lit)
          ((ATP.LiteralAtom $atom) (atp:superposition:literal-atom $target))
          (True (atp:kbo:variables-dominated no-vars $atom))
          ((At $pos $selected) (sp:below $atom ()))
          ($side (superpose (ATP.LeftToRight ATP.RightToLeft)))
          ((ATP.Oriented $from $to)
            (atp:superposition:oriented-equality $rule $side))
          (True (atp:kbo:variables-dominated $from $to))
          ((Matched $subst $out) (sp:match $from $to $selected))
          ((ATP.ReplaceOK $child)
            (atp:superposition:replace-in-literal $target $pos $out))
          ($step (Rewrite $subst $pos $side $child)))
     (if (sp:replay $kbo $rule $target $step) $step (empty))))

(= (sp:replay $kbo $eq $lit (Rewrite $subst $pos $side $child))
   (let* (($parent $eq) ($target $lit))
     (atp:superposition:check-unit-step
       ($parent) ($target) $subst $parent $side $target $pos $kbo ($child))))

(= (sp:close $truth (Rewrite $subst $pos $side $child))
   (let $last $truth
     (atp:resolution:check-step ($child) ($last) (ATP.Subst ()) $child $last ())))

; The selector is a program argument. Its result includes the residual
; queue. A scheduled input is a hint: the premises are read again below.
(= (sp:advance $choose $jobs)
   (let* (($pending $jobs)
          ((ATP.Selected
            (ATP.SearchItem $age (ATP.InputClause $id ($literal))) $rest)
           ($choose $pending)))
     (Focus $id $literal $rest)))

(= (sp:proofs $db $order $id $lit)
   (let* ((True (match $db (Goal $when $id $lit) True))
          ((Use $r $eq) (match $db (Rule $rid $e) (Use $rid $e)))
          ($step (sp:discover $order $eq $lit))
          ((Use $name $fact) (match $db (Fact $fid $p) (Use $fid $p))))
     (if (sp:close $fact $step)
         (Proof $r $id $name $step)
         (empty))))

(= (sp:turn $db $kbo $choose $jobs)
   (let (Focus $id $lit $rest) (sp:advance $choose $jobs)
     (Turn $id (collapse (sp:proofs $db $kbo $id $lit)) $rest)))

(= (sp:again $db $kbo $choose (Turn $id $found $rest))
   (if (== $rest ())
       NoMoreTargets
       (sp:turn $db $kbo $choose $rest)))

; Replay reads the current named premises. It does not rerun discovery.
; Report missing evidence separately from failure to check a present proof.
(= (sp:recheck $db $kbo (Proof $r $id $name $step))
   (let* (($eq (match $db (Rule $r $e) $e))
          ($lit (match $db (Goal $when $id $l) $l))
          ($fact (match $db (Fact $name $p) $p)))
     (if (sp:replay $kbo $eq $lit $step)
         (sp:close $fact $step)
         False)))

(= (sp:status $db $kbo (Turn $id ($proof) $rest))
   (case (collapse (sp:recheck $db $kbo $proof))
     ((() MissingParent)
      ((True) Checked)
      ((False) Rejected)
      ($_ Ambiguous))))

(= (sp:describe (Turn $id () $rest))
   (NoProofHere $id (waiting (size-atom $rest))))

(= (sp:describe (Turn $id ((Proof $rule $id $fact
       (Rewrite $subst $path $dir $child))) $rest))
   (RefutedBy $id $rule $fact $subst $path $dir $child (waiting (size-atom $rest))))

!(bind! &order (ATP.KBO 1 1 () (f g h q a b c ATP.Eq)))
!(bind! &s (new-space))
!(add-atom &s (Rule equality (ATP.Pos (ATP.Eq (f (ATP.Var x)) (g (ATP.Var x))))))
!(add-atom &s (Fact long (ATP.Pos (q (h (h (g b)))))))
!(add-atom &s (Fact short (ATP.Pos (q (g a)))))
!(add-atom &s (Goal 0 old (ATP.Neg (q (h (h (f b)))))))
!(add-atom &s (Goal 1 middle (ATP.Neg (q (h (f c))))))
!(add-atom &s (Goal 2 light (ATP.Neg (q (f a)))))
!(bind! &jobs
   (collapse (match &s (Goal $i $name $lit)
     (ATP.SearchItem $i (ATP.InputClause $name ($lit))))))

!(bind! &light (sp:turn &s &order atp:resolution-search:extract-best-by-weight &jobs))
!(bind! &old (sp:again &s &order atp:resolution-search:extract-best-by-age &light))
!(bind! &continued (sp:again &s &order atp:resolution-search:extract-best-by-weight &light))
!(println! (First (sp:describe &light)))
!(println! (KeepWeight (sp:describe &continued)))
!(println! (SwitchToAge (sp:describe &old)))

!(assertEqual
   (let (Turn $name $proofs $rest) &continued (Outcome $name $proofs (size-atom $rest)))
   (Outcome middle () 1))
!(assertEqual
   (let (Turn $name ($proof) $rest) &old (Selected $name (size-atom $rest)))
   (Selected old 1))
!(assertEqual
   (let (Turn $name ($proof) $rest) &light $proof)
   (Proof equality light short
     (Rewrite (ATP.Subst ((ATP.Bind x a))) (ATP.Position (1)) ATP.LeftToRight (ATP.Neg (q (g a))))))
!(assertEqual
   (let (Turn $name ($proof) $rest) &old $proof)
   (Proof equality old long
     (Rewrite (ATP.Subst ((ATP.Bind x b))) (ATP.Position (1 1 1))
       ATP.LeftToRight (ATP.Neg (q (h (h (g b))))))))

!(assertEqual (sp:status &s &order &light) Checked)
!(assertEqual (sp:status &s &order &old) Checked)
!(assertEqual
   (collapse (sp:match (pair (ATP.Var x) (ATP.Var x)) b (pair a b))) ())
!(assertEqual
   (collapse (sp:match (pair (ATP.Var x) (ATP.Var x)) b (pair a a)))
   ((Matched (ATP.Subst ((ATP.Bind x a))) b)))
!(assertEqual
   (collapse (sp:discover &order (ATP.Pos (ATP.Eq (f (ATP.Var x)) (g (ATP.Var x))))
                          (ATP.Neg (q (f (ATP.Var y))))))
   ())

!(assertEqual
   (sp:replay &order (ATP.Pos (ATP.Eq (f (ATP.Var x)) (g (ATP.Var x)))) (ATP.Neg (q (f a)))
     (Rewrite (ATP.Subst ((ATP.Bind x a))) (ATP.Position (2)) ATP.LeftToRight (ATP.Neg (q (g a)))))
   False)

!(assertEqual
   (sp:replay &order (ATP.Pos (ATP.Eq (f (ATP.Var x)) (g (ATP.Var x)))) (ATP.Neg (q (f a)))
     (Rewrite (ATP.Subst ((ATP.Bind x a))) (ATP.Position (1)) ATP.RightToLeft (ATP.Neg (q (g a)))))
   False)

!(add-atom &s (Unrelated news))
!(println! (UnrelatedEdit (sp:status &s &order &light) (sp:status &s &order &old)))
!(remove-atom &s (Fact short (ATP.Pos (q (g a)))))
!(println! (RemoveShort (sp:status &s &order &light) (sp:status &s &order &old)))
!(assertEqual (sp:status &s &order &light) MissingParent)
!(assertEqual (sp:status &s &order &old) Checked)
!(add-atom &s (Fact short (ATP.Pos (q (g b)))))
!(println! (ChangeShort (sp:status &s &order &light) (sp:status &s &order &old)))
!(assertEqual (sp:status &s &order &light) Rejected)
!(assertEqual (sp:status &s &order &old) Checked)
