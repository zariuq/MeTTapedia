#!/usr/bin/env python3
"""Exercise authored dispatch replies at the live Transform commit boundary."""

import argparse
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "examples/evaluation/EffectfulDispatch.module"

CONTROL = """
(= (contents $space)
   (collapse (match $space (dispatch-world $state) $state)))
(= (capture-current (DispatchWorldCapture $space $caps $saved))
   (tc-control:current $caps))
(= (status $result)
   (let ($head $_fields) (decons-atom $result) $head))
(= (arm $space $mode $name $budget)
   (tcalc:dispatch-world-arm (get-state &program)
     (tcalc:dispatch-world-capture $space) $mode $name $budget))
(= (dispatch-case $mode $seed)
   (let* (($space (new-space))
          ($_write (add-atom $space (dispatch-world (ap $seed nil))))
          ($initial (tcalc:dispatch-world-capture $space))
          ($first (tcalc:dispatch-world-arm (get-state &program) $initial $mode "Draft" 8))
          ($pause (tcalc:resume-work $first 1))
          ($before (contents $space))
          ($step (tcalc:resume-work $first 100000))
          ($after (contents $space))
          ($first-current (capture-current $initial))
          ($next (tcalc:dispatch-world-capture $space))
          ($second (tcalc:dispatch-world-arm (get-state &program) $next $mode "Offer" 8))
          ($answer (tcalc:resume-work $second 100000)))
     (DispatchWorldCase $mode (status $pause) $before $step $after $first-current
       $answer (contents $space) (capture-current $next))))

!(dispatch-case immediate "Clean")
!(dispatch-case immediate "Written")
!(dispatch-case preview "Clean")
!(dispatch-case preview "Written")
!(dispatch-case speculative-commit "Clean")
!(dispatch-case speculative-commit "Written")

!(bind! &guards-cell (new-space))
!(add-atom &guards-cell (dispatch-world (ap "Clean" nil)))
!(let* (($initial (tcalc:dispatch-world-capture &guards-cell))
        ($guarded (get-state &guards))
        ($suspend (tcalc:dispatch-world-arm $guarded $initial immediate "Draft" 8))
        ($suspended (tcalc:resume-work $suspend 100000))
        ($skip (tcalc:dispatch-world-arm $guarded $initial immediate "Offer" 8))
        ($skipped (tcalc:resume-work $skip 100000))
        ($branch (tcalc:dispatch-world-arm (get-state &branching) $initial immediate "Draft" 8))
        ($fork (tcalc:dispatch-world-arm (get-state &forked) $initial preview "Draft" 8)))
  (DispatchWorldGuards $suspended $skipped $branch $fork (capture-current $initial)
                       (contents &guards-cell)))

!(bind! &cell (new-space))
!(bind! &unrelated (new-space))
!(add-atom &cell (dispatch-world (ap "Clean" nil)))
!(let* (($pending (arm &cell immediate "Draft" 0))
        ($saved (contents &cell))
        ($work (arm &cell immediate "Draft" 8))
        ($pause (tcalc:resume-work $work 1))
        ($_edit (add-atom &unrelated separate))
        ($result (tcalc:resume-work $work 100000)))
  (DispatchWorldPending $pending $saved (status $pause) $result (contents &cell)))

!(remove-atom &cell (dispatch-world (ap "Written" nil)))
!(add-atom &cell (dispatch-world (ap "Clean" nil)))
!(let* (($work (arm &cell immediate "Draft" 8))
        ($pause (tcalc:resume-work $work 1))
        ($_remove (remove-atom &cell (dispatch-world (ap "Clean" nil))))
        ($_add (add-atom &cell (dispatch-world (ap "Clean" nil))))
        ($result (tcalc:resume-work $work 100000)))
  (DispatchWorldStale (status $pause) $result (contents &cell)))

!(add-atom &cell (dispatch-world (ap "Clean" nil)))
!(case (tcalc:dispatch-world-capture &cell)
   (((tcalc:dispatch-world-refused world $occurrences)
     (DispatchWorldDuplicate (size-atom $occurrences)))
    ($other $other)))

(= (dispatch-chain $mode)
   (let* (($space (new-space))
          ($_write (add-atom $space (dispatch-world (ap "Clean" nil))))
          ($initial (tcalc:dispatch-world-capture $space))
          ($run (tcalc:dispatch-world-start (get-state &program) $initial $mode ("Draft" "Offer")))
          ($guest-cut (tcalc:dispatch-world-resume $run 0 100000))
          ((TCalc:Paused $guest) $guest-cut)
          ($publish-cut (tcalc:dispatch-world-resume $guest 8 1))
          ((TCalc:Paused $publication) $publish-cut)
          ($before (contents $space))
          ($first (tcalc:dispatch-world-resume $publication 8 100000))
          ((TCalc:Advanced (dispatch-declined "Draft") $after $remaining) $first)
          ($old-current (capture-current $initial))
          ($commit-current (capture-current $after))
          ($middle (contents $space))
          ($_other (add-atom &unrelated unrelated-edit))
          ($last (tcalc:dispatch-world-resume $remaining 8 100000))
          ((TCalc:Committed $answer $final) $last))
     (DispatchWorldChain $mode $before $middle $old-current $commit-current
       $answer (contents $space) (capture-current $final))))

!(dispatch-chain immediate)
!(dispatch-chain preview)
!(dispatch-chain speculative-commit)

(= (finish-small-dispatch $run $left)
   (if (<= $left 0)
     (TCalc:Fault no-guest-progress)
     (let $result (tcalc:dispatch-world-resume $run 1 100000)
       (case $result
         (((TCalc:Paused $more) (finish-small-dispatch $more (- $left 1)))
          ($done $done))))))

!(let* (($space (new-space))
        ($_write (add-atom $space (dispatch-world (ap "Clean" nil))))
        ($capture (tcalc:dispatch-world-capture $space))
        ($run (tcalc:dispatch-world-start (get-state &program) $capture preview ("Offer")))
        ($first (tcalc:dispatch-world-resume $run 1 100000))
        ((TCalc:Paused $remaining) $first)
        ($last (finish-small-dispatch $remaining 8))
        ((TCalc:Committed $answer $after) $last))
  (DispatchWorldSmallBudget (status $first) $answer (capture-current $after) (contents $space)))

!(let* (($space (new-space))
        ($_write (add-atom $space (dispatch-world (ap "Clean" nil))))
        ($initial (tcalc:dispatch-world-capture $space))
        ($run (tcalc:dispatch-world-start (get-state &program) $initial immediate ("Draft" "Offer")))
        ($first (tcalc:dispatch-world-resume $run 8 100000))
        ((TCalc:Advanced (dispatch-declined "Draft") $after $remaining) $first)
        ($_remove (remove-atom $space (dispatch-world (ap "Written" nil))))
        ($_add (add-atom $space (dispatch-world (ap "Written" nil))))
        ($stale (tcalc:dispatch-world-resume $remaining 8 100000)))
  (DispatchWorldChainStale $stale (capture-current $after) (contents $space)))

!(let* (($space (new-space))
        ($_write (add-atom $space (dispatch-world (ap "Clean" nil))))
        ($capture (tcalc:dispatch-world-capture $space))
        ($empty (tcalc:dispatch-world-start (get-state &program) $capture preview ()))
        ($finish (tcalc:dispatch-world-resume $empty 0 0))
        ((TCalc:Exhausted $last) $finish)
        ($bad (tcalc:dispatch-world-start (get-state &program) $capture immediate ("Undeclared")))
        ($fault (tcalc:dispatch-world-resume $bad 8 100000))
        ($epoch (work:source-epoch $space))
        ($outside (work:source-after-commit $space $epoch)))
  (DispatchWorldChainStops (status $finish) (capture-current $last)
    (status $fault) $outside (contents $space)))

!(let* (($space (new-space))
        ($before (work:source-epoch $space))
        ($staged (transaction
          (let* (((Work:CommitEpoch $receipt) (work:source-after-commit $space $before))
                 ($unpublished (work:committed-epoch $receipt))
                 ($_write (add-atom $space token)))
            (ReceiptState $receipt $unpublished))))
        ((ReceiptState $receipt $inside) $staged)
        ($committed (work:source-epoch $space))
        ($_edit (add-atom $space later))
        ($after (work:committed-epoch $receipt))
        ($live (work:source-epoch $space)))
  (DispatchWorldReceipt $inside (== $after $committed) (== $before $after) (== $after $live)))

!(let* (($space (new-space))
        ($before (work:source-epoch $space))
        ($discarded (collapse (transaction
          (let* (((Work:CommitEpoch $receipt) (work:source-after-commit $space $before))
                 ($_write (add-atom $space tentative)))
            (empty)))))
        ($after (work:source-epoch $space)))
  (DispatchWorldReceiptRollback $discarded (== $before $after) (collapse (get-atoms $space))))
"""

EXPECTED = [
    '(DispatchWorldCase immediate TCalc:Paused ((ap "Clean" nil)) '
    '(TCalc:Committed (dispatch-declined "Draft")) ((ap "Written" nil)) false '
    '(TCalc:Committed (dispatched "Offer" (ap "ReadWritten" nil))) ((ap "Written" nil)) false)',
    '(DispatchWorldCase immediate TCalc:Paused ((ap "Written" nil)) '
    '(TCalc:Committed (dispatch-declined "Draft")) ((ap "Written" nil)) false '
    '(TCalc:Committed (dispatched "Offer" (ap "ReadWritten" nil))) ((ap "Written" nil)) false)',
    '(DispatchWorldCase preview TCalc:Paused ((ap "Clean" nil)) '
    '(TCalc:Committed (dispatch-declined "Draft")) ((ap "Clean" nil)) true '
    '(TCalc:Committed (dispatched "Offer" (ap "ReadClean" nil))) ((ap "Clean" nil)) true)',
    '(DispatchWorldCase preview TCalc:Paused ((ap "Written" nil)) '
    '(TCalc:Committed (dispatch-declined "Draft")) ((ap "Written" nil)) true '
    '(TCalc:Committed (dispatched "Offer" (ap "ReadWritten" nil))) ((ap "Written" nil)) true)',
    '(DispatchWorldCase speculative-commit TCalc:Paused ((ap "Clean" nil)) '
    '(TCalc:Committed (dispatch-declined "Draft")) ((ap "Clean" nil)) true '
    '(TCalc:Committed (dispatched "Offer" (ap "ReadClean" nil))) ((ap "Written" nil)) false)',
    '(DispatchWorldCase speculative-commit TCalc:Paused ((ap "Written" nil)) '
    '(TCalc:Committed (dispatch-declined "Draft")) ((ap "Written" nil)) true '
    '(TCalc:Committed (dispatched "Offer" (ap "ReadWritten" nil))) ((ap "Written" nil)) false)',
    '(DispatchWorldGuards (TCalc:Committed (dispatch-suspended "Draft")) '
    '(TCalc:Committed (dispatch-declined "Offer")) '
    '(tcalc:dispatch-world-refused guard-replies '
    '(LCons (ap "Proceed" nil) (LCons (ap "Skip" nil) LNil))) '
    '(tcalc:dispatch-world-refused trial-replies '
    '(LCons (ap "Miss" (cell (ap "Written" nil) nil)) '
    '(LCons (ap "Hit" (cell (ap "ReadWritten" nil) (cell (ap "Clean" nil) nil))) LNil))) '
    'true ((ap "Clean" nil)))',
    '(DispatchWorldPending (tcalc:answers LNil pending) ((ap "Clean" nil)) TCalc:Paused '
    '(TCalc:Committed (dispatch-declined "Draft")) ((ap "Written" nil)))',
    '(DispatchWorldStale TCalc:Paused TCalc:Stale ((ap "Clean" nil)))',
    '(DispatchWorldDuplicate 2)',
    '(DispatchWorldChain immediate ((ap "Clean" nil)) ((ap "Written" nil)) false true '
    '(dispatched "Offer" (ap "ReadWritten" nil)) ((ap "Written" nil)) true)',
    '(DispatchWorldChain preview ((ap "Clean" nil)) ((ap "Clean" nil)) true true '
    '(dispatched "Offer" (ap "ReadClean" nil)) ((ap "Clean" nil)) true)',
    '(DispatchWorldChain speculative-commit ((ap "Clean" nil)) ((ap "Clean" nil)) true true '
    '(dispatched "Offer" (ap "ReadClean" nil)) ((ap "Written" nil)) true)',
    '(DispatchWorldSmallBudget TCalc:Paused (dispatched "Offer" (ap "ReadClean" nil)) '
    'true ((ap "Clean" nil)))',
    '(DispatchWorldChainStale TCalc:Stale false ((ap "Written" nil)))',
    '(DispatchWorldChainStops TCalc:Exhausted true TCalc:Fault '
    '(Work:Fault MissingTransactionSource) ((ap "Clean" nil)))',
    '(DispatchWorldReceipt Work:Pending true false false)',
    '(DispatchWorldReceiptRollback () true ())',
]


def load(name, module, theory, interface=""):
    return (
        f'!(let $p (tcalc:dispatch-world-load {module} "{theory}" LNil{interface}) '
        f"(bind! &{name} (new-state $p)))\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("branch", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    branch, work = args.branch.resolve(), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    script = work / "dispatch-world.metta"
    library = json.dumps(str(branch / "lib/tcalc_gslt_dispatch_world.metta"))
    module = json.dumps(str(SOURCE))
    guard_interface = (
        ' (dispatch-interface (guard "Guard" "ReadGuard" "Proceed" "Skip" "Suspend") '
        '(trial "Trial" "LiveTrial" "PrivateTrial" "Miss" "Hit"))'
    )
    script.write_text(
        f"!(import! &self {library})\n"
        + load("program", module, "Trials")
        + load("guards", module, "GuardReplies", guard_interface)
        + load("branching", module, "Branching")
        + load("forked", module, "ForkTrial")
        + CONTROL
    )
    run = subprocess.run(
        [args.cetta.resolve(), "--lang", "petta", "--profile", "extended", script],
        cwd=branch, text=True, capture_output=True, timeout=60, check=True,
    )
    (work / "native.out").write_text(run.stdout)
    observed = [line for line in run.stdout.splitlines() if line and line != "true"]
    if run.stderr or observed != EXPECTED:
        raise RuntimeError(run.stdout + run.stderr)
    print("Authored dispatch preserved live publication, pending work, and revision invalidation")


if __name__ == "__main__":
    main()
