module

/-!
# The protocol of the MeTTa logical framework, as program lines

A program of the MeTTa logical framework imports its operations and its kernel. The kernel boots
when it is loaded (its last line is `!(t0:boot)`), and a second boot is refused, because the heads
of its boards are sealed; so a program does not boot it again. A client sends admissions with
`t0:send-admission` and claims with `t0:send-claim`; `t0:run` runs the kernel until both mailboxes
and its queue are empty; `t0:accepted` and `t0:rules` read the boards in their order.

`programSrc` is the program of a loader: each message followed by a run, so that every message is
decided against the messages before it, as a client sends them one at a time, and then the boards
read back. Example: `programSrc "k" ["!(t0:send-admission (admit-judgment wff 1))"]` is the lines
`!(import! &self k/operations)`, `!(import! &self k/kernel)`, the admission, `!(t0:run)`, and the
three lines of `boardsSrc`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.LogicalFramework

/-- The boot lines: the operations and the kernel, imported from the directory `kernelDir`. -/
def bootSrc (kernelDir : String) : List String :=
  [s!"!(import! &self {kernelDir}/operations)", s!"!(import! &self {kernelDir}/kernel)"]

/-- An admission sent to the admissions mailbox. -/
def sendAdmissionSrc (message : String) : String := s!"!(t0:send-admission {message})"

/-- A claim sent to the claims mailbox. -/
def sendClaimSrc (message : String) : String := s!"!(t0:send-claim {message})"

/-- The kernel run until its mailboxes and its queue are empty. -/
def runSrc : String := "!(t0:run)"

/-- The boards read back: the number of accepted claims, the number of rules, and the accepted
claims in the order of their board. -/
def boardsSrc : List String :=
  ["!(size-atom (t0:accepted))", "!(size-atom (t0:rules))", "!(t0:accepted)"]

/-- **The program of a loader**: the boot lines, each message followed by a run, and the boards. -/
def programSrc (kernelDir : String) (messages : List String) : String :=
  "\n".intercalate (bootSrc kernelDir ++ messages.flatMap (fun m => [m, runSrc]) ++ boardsSrc) ++ "\n"

end Mettapedia.Logic.TierZero.LogicalFramework
