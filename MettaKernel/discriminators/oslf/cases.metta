; Calibration inputs. All the processes and predicates below are data.
; The two negative changes produce a presentation without the quote
; equation and without the structural laws of parallel composition.
(= (without-once $text $piece)
   (case (str:split $piece $text)
     ((($before $after) (str:concat $before $after))
      ($_ (survey:stop (unmatched-change $piece))))))

(= (literal-reading $source)
   (without-once (without-once $source " ![flatten, unit \"PZero\"]")
     "\"QuoteDrop\" . N:Name |- \"NQuote\"(\"PDrop\"(N)) = N;"))

(= (spatial-tests)
   ((DropHead "(built:PDrop top:Name)")
    (DropQuoteDrop "(built:PDrop (built:NQuote (built:PDrop top:Name)))")
    (RootComm "(dia:Comm top:Proc)")))

(= (spellings)
   ((Drop "(PDrop (NQuote PZero))")
    (Wrapped "(bag (PDrop (NQuote PZero)))")
    (Respelled "(PDrop (NQuote (PDrop (NQuote PZero))))")
    (Letter "(bag (PInput (NQuote PZero) (lam (PDrop (bvar 0)))) (POutput (NQuote PZero) PZero))")
    (Nested "(bag (bag (PInput (NQuote PZero) (lam (PDrop (bvar 0)))) (POutput (NQuote PZero) PZero)) PZero)")
    (Renamed "(bag (POutput (NQuote PZero) PZero) (PInput (NQuote (PDrop (NQuote PZero))) (lam (PDrop (bvar 0)))))")))

(= (delivery-tests)
   ((PresentsInput "(split:PPar (built:PInput top:Name (lam x top:Proc)) top:Proc)")
    (ReachesInput "(dia:Comm (split:PPar (built:PInput top:Name (lam x top:Proc)) top:Proc))")
    (ReachesZero "(dia:Comm built:PZero)")))

(= (deliveries)
   ((Zero "PZero")
    (Singleton "(bag PZero)")
    (Empty "(bag)")
    (WithZeros "(bag PZero (bag PZero))")
    (Idle "(PInput (NQuote (POutput (NQuote PZero) PZero)) (lam PZero))")
    (Waiting "(bag (PInput (NQuote PZero) (lam (bag (PDrop (bvar 0)) (PInput (NQuote (POutput (NQuote PZero) PZero)) (lam PZero))))) (POutput (NQuote PZero) PZero))")
    (WaitingAgain "(bag (bag (POutput (NQuote PZero) PZero)) (PInput (NQuote (PDrop (NQuote PZero))) (lam (bag (PInput (NQuote (POutput (NQuote PZero) PZero)) (lam PZero)) (PDrop (bvar 0))))))")))

(= (marking-tests)
   ((ConsumesAB "(dia:ConsumeAB top:Marking)")
    (ProducesDC "(dia:ConsumeAB (split:MarkingBag (single:MarkingBag built:D) (single:MarkingBag built:C)))")
    (Recycles "(dia:RecycleC top:Marking)")))

(= (markings)
   ((AB "(bag A B)") (BA "(bag B A)") (CD "(bag C D)") (DC "(bag D C)")
    (AD "(bag A D)") (A "(bag A)") (AAB "(bag A A B)") (ACD "(bag A C D)") (AAD "(bag A A D)")))

(= (collect-observations $rho $petri)
   (let* (($raw (literal-reading $rho))
          ($spellings (spellings))
          ($literal (survey:table Literal $raw () "Proc" (spatial-tests)
                     (union-atom $spellings ((AfterNested "(bag (bag (PDrop (NQuote PZero))) PZero)")))))
          ($syntactic (survey:table Syntactic $rho () "Proc" (spatial-tests) $spellings))
          ($reflective (survey:table Delivery $rho ((reflect "Comm")) "Proc" (delivery-tests)
                        (union-atom (deliveries) $spellings)))
          ($names (survey:table Channel $rho () "Name" ((HasQuote "(built:NQuote top:Proc)"))
                   ((ZeroName "(NQuote PZero)") (SpelledName "(NQuote (PDrop (NQuote PZero)))"))))
          ($net (survey:table Marking $petri () "Marking" (marking-tests) (markings))))
     (str:concat (str:join "\n\n"
        ("; Generated with CeTTa from the published Rho and Petri modules.\n; State records the representative, outgoing evidence count and distinct target classes."
         $literal $syntactic $reflective $names $net)) "\n; End of finite observations.\n")))
