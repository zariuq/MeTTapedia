module

public import Mettapedia.Languages.Megalodon.HeadEvidence
public import Mettapedia.Logic.TierZero.ConversionChains

/-!
# Positioned conversion proofs

Follow a position shared by two endpoints, apply a firing on one side,
or expand eta and enter its body. A checked list of directed firings
supplies a Tier-0 conversion proof.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.PositionedReceipt

open RuleModuleBindings (Name Tm)
open RuleModuleLazyConv
open KernelExactAdmission (DefAcyclic)
open ConversionEvidence (MegRule MegDir MegPos megalodonComp convLazy_isPropEnv_iff_tier0_proof)
open PlainConversion (defsOfTermTrie)
open Mettapedia.Logic.TierZero (check)
open Mettapedia.Logic.TierZero.ComputedConversion

inductive Binder where
  | absent | term | type
  deriving DecidableEq

inductive Head where
  | beta (depth : Nat)
  | typeBeta (depth : Nat)
  | unfold (depth : Nat) (name : Name) (rank : Nat)
  deriving DecidableEq

inductive Instruction where
  | head (right : Bool) (firing : Head)
  | field (slot : Nat) (binder : Binder)
  | function
  | eta (right : Bool) (binder : Binder)
  | leave (levels : Nat)
  deriving DecidableEq

def Head.step : Head → HeadEvidence.Step
  | .beta depth => ⟨.beta, depth⟩
  | .typeBeta depth => ⟨.tbeta, depth⟩
  | .unfold depth _ _ => ⟨.unfold, depth⟩

def field : Tm → Tm → Nat → Binder → Option MegDir
  | .app _ _, .app _ _, 0, .absent => some .appL
  | .app _ _, .app _ _, 1, .absent => some .appR
  | .imp _ _, .imp _ _, 0, .absent => some .impL
  | .imp _ _, .imp _ _, 1, .absent => some .impR
  | .typeApp _ a, .typeApp _ b, 0, .absent => if a = b then some .typeApp else none
  | .lam a _, .lam b _, 1, .term => if a = b then some .lam else none
  | .all a _, .all b _, 1, .term => if a = b then some .all else none
  | .typeLam _, .typeLam _, 0, .type => some .typeLam
  | .typeAll _, .typeAll _, 0, .type => some .typeAll
  | _, _, _, _ => none

def child : MegDir → Tm → Option ((Tm → Tm) × Tm)
  | .appL, .app f x => some (fun tip => .app tip x, f)
  | .appR, .app f x => some (.app f, x)
  | .impL, .imp p q => some (fun tip => .imp tip q, p)
  | .impR, .imp p q => some (.imp p, q)
  | .typeApp, .typeApp f a => some (fun tip => .typeApp tip a, f)
  | .lam, .lam a b => some (.lam a, b)
  | .all, .all a b => some (.all a, b)
  | .typeLam, .typeLam b => some (.typeLam, b)
  | .typeAll, .typeAll b => some (.typeAll, b)
  | _, _ => none

def splitAt : MegPos → Tm → Option (List (Tm → Tm) × Tm)
  | [], term => some ([], term)
  | direction :: rest, term => do
    let (frame, next) ← child direction term
    let (outer, tip) ← splitAt rest next
    return (frame :: outer, tip)

def contract (tt : TermTrie) : Head → Tm → Option Tm
  | .beta _, .app (.lam _ body) arg => some (tmInst 0 arg body)
  | .typeBeta _, .typeApp (.typeLam body) arg => some (tmTInst 0 arg body)
  | .unfold _ expected rank, .named name => do
    guard (name = expected)
    let .defn actual _ body := ttGetRankedFn tt name | none
    guard (actual.toNat = rank)
    return body
  | _, _ => none

structure Move where
  source : Tm
  target : Tm
  rule : MegRule
  position : MegPos
  backwards : Bool

def Move.reverse (move : Move) : Move :=
  { move with source := move.target, target := move.source, backwards := !move.backwards }

def Move.edge {tt : TermTrie} (move : Move) :
    DirectedFiring (megalodonComp (defsOfTermTrie tt)) :=
  if move.backwards then .backward move.rule move.position (erase move.target)
  else .forward move.rule move.position (erase move.target)

structure Cursor where
  left : Tm
  right : Tm
  position : MegPos := []
  leftMoves : List Move := []
  rightMoves : List Move := []

def Cursor.move (cursor : Cursor) (right : Bool) (target : Tm)
    (rule : MegRule) (position : MegPos) (backwards : Bool) : Cursor :=
  if right then
    { cursor with right := target
                  rightMoves := ⟨cursor.right, target, rule, position, backwards⟩ :: cursor.rightMoves }
  else
    { cursor with left := target
                  leftMoves := ⟨cursor.left, target, rule, position, backwards⟩ :: cursor.leftMoves }

def Cursor.enter (cursor : Cursor) (left right : Tm) (slot : Nat)
    (binder : Binder) : Option Cursor := do
  let direction ← field left right slot binder
  return { cursor with position := cursor.position ++ [direction] }

def eta : Binder → Tm → Tm → Option (MegRule × Nat × Tm)
  | .term, term, .lam domain _ =>
    some (.eta, 1, .lam domain (.app (tmShift 0 1 term) (.db .z)))
  | .type, term, .typeLam _ => do
    guard (tmFv term = 0 ∧ tmProt term = true)
    return (.teta, 0, .typeLam (.typeApp (tmTShift 0 1 term) (.var .z)))
  | _, _, _ => none

def execute (tt : TermTrie) (cursor : Cursor) (instruction : Instruction) :
    Option Cursor := do
  if let .leave levels := instruction then
    guard (0 < levels ∧ levels ≤ cursor.position.length)
    return { cursor with position := cursor.position.take (cursor.position.length - levels) }
  let (leftFrames, left) ← splitAt cursor.position cursor.left
  let (rightFrames, right) ← splitAt cursor.position cursor.right
  match instruction with
  | .field slot binder => cursor.enter left right slot binder
  | .function =>
    match left with
    | .app _ _ | .typeApp _ _ => cursor.enter left right 0 .absent
    | _ => none
  | .head onRight firing =>
    let (frames, focused) := if onRight then (rightFrames, right) else (leftFrames, left)
    let (chosen, _) ← HeadEvidence.next (defsOfTermTrie tt) (erase focused)
    guard (chosen = firing.step)
    let path ← HeadEvidence.spinePath chosen.depth (erase focused)
    let (spine, redex) ← splitAt path focused
    let reduced ← contract tt firing redex
    let target := (frames ++ spine).foldr (· ·) reduced
    guard (tmProt target = true)
    return cursor.move onRight target chosen.rule (cursor.position ++ path) false
  | .eta onRight binder =>
    let (frames, focused, other) := if onRight then (rightFrames, right, left)
      else (leftFrames, left, right)
    let (rule, slot, expanded) ← eta binder focused other
    let target := frames.foldr (· ·) expanded
    guard (tmProt target = true)
    let cursor := cursor.move onRight target rule cursor.position true
    if onRight then cursor.enter left expanded slot binder else cursor.enter expanded right slot binder
  | .leave _ => none

def Cursor.start (source target : Tm) : Option Cursor := do
  guard (tmProt source = true ∧ tmProt target = true)
  return { left := source, right := target }

def Cursor.finish (cursor : Cursor) : Option (List Move) := do
  guard (cursor.position.isEmpty ∧ cursor.left = cursor.right)
  return cursor.leftMoves.reverse ++ cursor.rightMoves.map Move.reverse

/-- Structural readback of the compact native instructions. Each step retains
the whole annotated target, together with the original occurrence path. -/
def moves (tt : TermTrie) (source target : Tm) (instructions : List Instruction) :
    Option (List Move) := do
  let start ← Cursor.start source target
  let cursor ← instructions.foldlM (execute tt) start
  cursor.finish

structure Certified (tt : TermTrie) (source target : Tm) where
  trace : List Move
  checked :
    let C := megalodonComp (defsOfTermTrie tt)
    let article := writeChain (C := C) (erase source) (trace.map (Move.edge (tt := tt)))
    check (P := conversion C) [] article.1 article.2 (erase source, erase target) = true

def Certified.article {tt source target} (receipt : Certified tt source target) :
    ConversionArticle (megalodonComp (defsOfTermTrie tt)) :=
  writeChain (C := megalodonComp (defsOfTermTrie tt)) (erase source)
    (receipt.trace.map (Move.edge (tt := tt)))

def certifyMoves (tt : TermTrie) (source target : Tm) (trace : List Move) :
    Option (Certified tt source target) := do
  match replayed : checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase source)
      (erase target) (trace.map (Move.edge (tt := tt))) with
  | none => none
  | some article =>
    have ⟨same, checked⟩ := (checkedChain_iff (C := megalodonComp (defsOfTermTrie tt))).mp replayed
    return ⟨trace, by simpa only [same] using checked⟩

def certify (tt : TermTrie) (source target : Tm) (instructions : List Instruction) :
    Option (Certified tt source target) :=
  (moves tt source target instructions).bind (certifyMoves tt source target)

/-- Formation belongs to the receiving theory, including its type depth and
local term types. A checked article supplies its typed conversion premise. -/
theorem converts_in_context {env : TermEnv} {depth : RuleModuleBindings.UNat}
    {types : TpList} {source target}
    (wellTyped : WellTypedEnv env) (acyclic : DefAcyclic env.tt)
    (sourceProtected : tmProt source = true) (targetProtected : tmProt target = true)
    (sourceTyped : TmIsPropEnv env depth types source)
    (targetTyped : TmIsPropEnv env depth types target)
    (receipt : Certified env.tt source target) :
    ConvLazy env.tt source target .t :=
  (convLazy_isPropEnv_iff_tier0_proof wellTyped acyclic
    sourceProtected targetProtected sourceTyped targetTyped).2
    ⟨receipt.article.1, receipt.article.2, receipt.checked⟩

end Mettapedia.Languages.Megalodon.PositionedReceipt
