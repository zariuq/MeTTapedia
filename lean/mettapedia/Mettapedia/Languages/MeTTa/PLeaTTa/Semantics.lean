-- SPDX-License-Identifier: Apache-2.0

/-
The FORMAL operational semantics of core PeTTa (PETTA-LP.md §3), as a
small-step relation over machine configurations. `Machine.lean`'s executable
`step` mirrors this relation constructor-for-constructor (the shared
constructions — `pull`, `cutTo`, `unifyB`, clause renaming — are the same
definitions, so each case is checkable by unfolding).

`findall` nests the reflexive-transitive closure: `Step` and `StepStar` are a
mutual inductive family. Its premise requires the sub-run to reach a TERMINAL
configuration — the executable's fuel truncation is therefore *outside* the
relation (a fuel-exhausted machine result is not a `Step`; soundness for the
findall case is stated relative to terminating sub-runs, the same honesty as
LeaTTa's fuel-bounded kernel vs its spec).
-/
module

public import Mettapedia.Languages.MeTTa.PLeaTTa.Machine
meta import Lean

@[expose] public section

namespace Mettapedia.Languages.MeTTa.PLeaTTa

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Subst GroundingTable ReduceResult callGrounded)

/-- A configuration with nothing left to do. -/
def Terminal (c : Conf) : Prop := c.cur = none ∧ c.alts = []

mutual

inductive Step (prog : Prog) (gt : GroundingTable) : Conf → Conf → Prop where
  | pull_next (c : Conf) (h : c.cur = none) (hne : c.alts ≠ []) :
      Step prog gt c (pull c)
  | answer (c : Conf) (b : Subst) (h : c.cur = some ([], b)) :
      Step prog gt c
        (pull { c with cur := none,
                       answers := subst b c.qterm :: c.answers
                       answerKeys :=
                         PersistentSubst.atomExactKey (subst b c.qterm) ::
                           c.answerKeys
                       answerKeys_sound := by
                         simp only [List.map_cons]
                         rw [c.answerKeys_sound] })
  | eq_ok (c : Conf) (x y : Atom) (rest : List Goal) (b b' : Subst)
      (h : c.cur = some (Goal.eq x y :: rest, b))
      (hu : unifyB b x y = some b') :
      Step prog gt c { c with cur := some (rest, trimFor rest c.qterm b') }
  | eq_fail (c : Conf) (x y : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.eq x y :: rest, b))
      (hu : unifyB b x y = none) :
      Step prog gt c (pull { c with cur := none })
  /-- Defensive semantics for raw compiler metadata. Source-facing entry
      points erase `compileAlias`; if one reaches the machine it remains the
      exact equality it denotes rather than becoming an unlicensed step. -/
  | compileAlias_ok (c : Conf) (x y : Atom) (rest : List Goal) (b b' : Subst)
      (h : c.cur = some (Goal.compileAlias x y :: rest, b))
      (hu : unifyB b x y = some b') :
      Step prog gt c { c with cur := some (rest, trimFor rest c.qterm b') }
  | compileAlias_fail (c : Conf) (x y : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.compileAlias x y :: rest, b))
      (hu : unifyB b x y = none) :
      Step prog gt c (pull { c with cur := none })
  | cut_at (c : Conf) (k : Nat) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.cutAt k :: rest, b)) :
      Step prog gt c
        { c with
          cur := some (rest, b)
          alts := (cutToTracked k c.barriers c.alts).1
          barriers := (cutToTracked k c.barriers c.alts).2 }
  -- an UNTAGGED cut is a compile artifact (the resolution freshener tags it
  -- its clause barrier at clause entry); at runtime it kills the branch
  | cut_untagged (c : Conf) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.cut :: rest, b)) :
      Step prog gt c (pull { c with cur := none })
  -- [SPEC translator.pl:62-64] a head with NO clauses reduces to data
  | call_data (c : Conf) (f : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.call f args res :: rest, b))
      (he : c.world.clauseHeadCandidates f = [])
      (g : Goal) (hg : g = Goal.eq res (chainOf (Atom.sym f :: args))) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  -- [SPEC translator.pl:328-339] under-application -> partial(f, args)
  | call_partial (c : Conf) (f : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.call f args res :: rest, b))
      (hne : c.world.clauseHeadCandidates f ≠ [])
      (hna : ¬ ((c.world.resolutionCandidates f args.length).any
        (fun cl => cl.params.length == args.length)))
      (g : Goal) (hg : g = Goal.eq res
        (partialC f (chainOf args))) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  -- cached tabled call [SPEC lib_tabling.metta:7-11]: replay table answers
  | call_table_cached (c : Conf) (f : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (answers : List Atom)
      (h : c.cur = some (Goal.call f args res :: rest, b))
      (hcan : c.world.canTableCall f (args.map (subst b)) = true)
      (hcache : c.world.tableLookup (tableKey f (args.map (subst b)))
        = some answers) :
      Step prog gt c
        (pull { c with cur := none,
                       counter := advanceCounterPastAtoms c.counter answers,
                       alts := answers.map (fun ans =>
                         Alt.br (Goal.eq res ans :: rest) b) ++ c.alts })
  -- right-arity resolution (clauses tried in order, first-arg indexed)
  | call_resolve (c : Conf) (f : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (branches : List Alt) (counter' : Nat)
      (h : c.cur = some (Goal.call f args res :: rest, b))
      (hne : c.world.clauseHeadCandidates f ≠ [])
      (ha : (c.world.resolutionCandidates f args.length).any
        (fun cl => cl.params.length == args.length))
      (hres : resolveAlts (c.world.resolutionCandidates f args.length)
        (args.map (subst b)) args
        res rest b c.qterm (barrierDepth c + 1) c.counter
        = (branches, counter')) :
      Step prog gt c
        (pull { c with
          cur := none
          counter := counter'
          alts := branches ++ (Alt.barrier :: c.alts)
          barriers := pushBarrierCache c.barriers })
  -- under-applied builtin -> partial (same root as call_partial)
  | bin_partial (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (hb : binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (g : Goal) (hg : g = Goal.eq res
        (partialC op (chainOf (args.map (subst b))))) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  -- `translatePredicate` calls owned by the PLeaTTa world remain in the pure
  -- core: named spaces become `smatch`, while locally asserted/compiled
  -- predicates become ordinary `call` goals. Imported predicates are absent
  -- here and remain an explicit host boundary.
  | bin_local_translate (c : Conf) (op : String) (args : List Atom)
      (res : Atom) (rest : List Goal) (b : Subst) (goals : List Goal)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧
        (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = some goals) :
      Step prog gt c
        { c with
          cur := some (goals, b)
          counter := advanceCounterPastGoals c.counter goals }
  -- get-type (machine oracle getTypeP)
  | bin_gettype (c : Conf) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (ts : List Atom) (c' : Nat)
      (h : c.cur = some (Goal.bin "get-type" args res :: rest, b))
      (hnp : ¬ (binArity "get-type" ≠ 0 ∧
        (args.map (subst b)).length < binArity "get-type"))
      (hl : localTranslatePredicateGoals? c.world gt "get-type"
        (args.map (subst b)) res rest = none)
      (ho : getTypeP c.world 100 c.counter
        ((args.map (subst b)).headD (Atom.sym "?")) = (ts, c')) :
      Step prog gt c
        (pull { c with cur := none,
                       counter := advanceCounterPastAtoms (max c.counter c') ts,
                       alts := ts.map (fun t =>
                         Alt.br (Goal.eq res t :: rest) b) ++
                         localGetTypeExtensionAlts c.world
                           ((args.map (subst b)).headD (Atom.sym "?"))
                           res rest b ++ c.alts })
  -- get-metatype (machine computes a fixed tag from the head atom)
  | bin_getmetatype (c : Conf) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (mt : String)
      (h : c.cur = some (Goal.bin "get-metatype" args res :: rest, b))
      (hnp : ¬ (binArity "get-metatype" ≠ 0 ∧
        (args.map (subst b)).length < binArity "get-metatype"))
      (hl : localTranslatePredicateGoals? c.world gt "get-metatype"
        (args.map (subst b)) res rest = none)
      (hmt : mt = (match (args.map (subst b)).headD (Atom.sym "?") with
        | Atom.var _ => "Variable"
        | Atom.gnd _ => "Grounded"
        | Atom.sym s =>
            if (Mettapedia.Languages.MeTTa.PLeaTTa.Source.GroundingTable.lookup gt s).isSome then "Grounded"
            else "Symbol"
        | Atom.expr _ => "Expression"))
      (g : Goal) (hg : g = Goal.eq res (Atom.sym mt)) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  -- nonstrict op (terms as terms), success
  | bin_nonstrict_ok (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (rs : List Atom)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hns : op ≠ "get-type" ∧ op ≠ "get-metatype")
      (hnso : nonstrictOps.contains op)
      (hr : callGrounded gt op (args.map (subst b)) = ReduceResult.ok rs) :
      Step prog gt c
        (pull { c with
          cur := none
          counter := advanceCounterPastAtoms c.counter rs
          alts := rs.map (fun r =>
            Alt.br (Goal.eq res (canonBool r) :: rest) b) ++ c.alts })
  -- nonstrict op, failure (branch dies)
  | bin_nonstrict_fail (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hns : op ≠ "get-type" ∧ op ≠ "get-metatype")
      (hnso : nonstrictOps.contains op)
      (hr : ¬ ∃ rs, callGrounded gt op (args.map (subst b)) = ReduceResult.ok rs) :
      Step prog gt c (pull { c with cur := none })
  | bin_ok (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (rs : List Atom)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hg : (args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround = true)
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hspecial : op ≠ "get-type" ∧ op ≠ "get-metatype" ∧
                  ¬ (nonstrictOps.contains op))
      (hnm : ¬(["+", "-", "*"].contains op ∧
               ¬((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround = true)))
      (hr : callGrounded gt op (args.map (subst b)) = ReduceResult.ok rs) :
      Step prog gt c
        (pull { c with
          cur := none
          counter := advanceCounterPastAtoms c.counter rs
          alts := rs.map (fun r =>
            Alt.br (Goal.eq res (canonBool r) :: rest) b) ++ c.alts })
  -- moded arithmetic [SPEC metta.pl:53-60 CLP(FD)]: +/-/* with a ground
  -- result inverts to the solvable operation
  | bin_mode (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (x y : Atom)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hns : op ≠ "get-type" ∧ op ≠ "get-metatype" ∧ ¬ nonstrictOps.contains op)
      (hop : ["+", "-", "*"].contains op)
      (hav : args.map (subst b) = [x, y])
      (hng : ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround))
      (hrv : Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround (subst b res))
      (g : Goal) (hg : g = (match op with
        | "+" => if Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround x then Goal.bin "-" [subst b res, x] y
                                     else Goal.bin "-" [subst b res, y] x
        | "-" => if Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround x then Goal.bin "-" [x, subst b res] y
                                     else Goal.bin "+" [subst b res, y] x
        | _   => if Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround x then Goal.bin "/" [subst b res, x] y
                                     else Goal.bin "/" [subst b res, y] x)) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  -- moded guard fired but the argument list is not a 2-list: no inversion
  -- exists, the branch fails
  | bin_mode_fail (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hns : op ≠ "get-type" ∧ op ≠ "get-metatype" ∧ ¬ nonstrictOps.contains op)
      (hop : ["+", "-", "*"].contains op)
      (hng : ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround))
      (hrv : Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround (subst b res))
      (hnav : ∀ x y, args.map (subst b) ≠ [x, y]) :
      Step prog gt c (pull { c with cur := none })
  -- ground builtin call that errors -> branch fails
  | bin_fail (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hns : op ≠ "get-type" ∧ op ≠ "get-metatype" ∧ ¬ nonstrictOps.contains op)
      (hnmode : ¬ (["+", "-", "*"].contains op ∧
                   ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround) ∧
                   Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround (subst b res)))
      (hgnd : (args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround = true)
      (hr : ¬ ∃ rs, callGrounded gt op (args.map (subst b)) = ReduceResult.ok rs) :
      Step prog gt c (pull { c with cur := none })
  -- not ground, not moded -> delay to the end (or flounder if last)
  | bin_union_reverse (c : Conf) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (alts : List Alt)
      (h : c.cur = some (Goal.bin "union-atom" args res :: rest, b))
      (hnp : ¬ (binArity "union-atom" ≠ 0 ∧
        (args.map (subst b)).length < binArity "union-atom"))
      (hl : localTranslatePredicateGoals? c.world gt "union-atom"
        (args.map (subst b)) res rest = none)
      (hns : "union-atom" ≠ "get-type" ∧ "union-atom" ≠ "get-metatype" ∧
        ¬ nonstrictOps.contains "union-atom")
      (hnmode : ¬ (["+", "-", "*"].contains "union-atom" ∧
                   ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround) ∧
                   Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround (subst b res)))
      (hgnd : ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround = true))
      (hur : unionReverseAlts args res rest b = some alts) :
      Step prog gt c (pull { c with cur := none, alts := alts ++ c.alts })
  | bin_delay (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hns : op ≠ "get-type" ∧ op ≠ "get-metatype" ∧ ¬ nonstrictOps.contains op)
      (hnmode : ¬ (["+", "-", "*"].contains op ∧
                   ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround) ∧
                   Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround (subst b res)))
      (hgnd : ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround = true))
      (hrest : rest ≠ []) :
      Step prog gt c { c with cur := some (rest ++ [Goal.bin op args res], b) }
  | bin_flounder (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (hnp : ¬ (binArity op ≠ 0 ∧ (args.map (subst b)).length < binArity op))
      (hl : localTranslatePredicateGoals? c.world gt op
        (args.map (subst b)) res rest = none)
      (hns : op ≠ "get-type" ∧ op ≠ "get-metatype" ∧ ¬ nonstrictOps.contains op)
      (hnmode : ¬ (["+", "-", "*"].contains op ∧
                   ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround) ∧
                   Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround (subst b res)))
      (hgnd : ¬ ((args.map (subst b)).all Mettapedia.Languages.MeTTa.PLeaTTa.Source.isGround = true))
      (hrest : rest = []) :
      Step prog gt c (pull { c with cur := none })
  | ite_true (c : Conf) (cond : Atom) (thn els : Atom × List Goal)
      (res : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.ite cond thn els res :: rest, b))
      (hc : subst b cond = Atom.sym "True") :
      Step prog gt c
        { c with cur := some (iteBranchGoals res thn ++ rest, b) }
  | ite_else (c : Conf) (cond : Atom) (thn els : Atom × List Goal)
      (res : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.ite cond thn els res :: rest, b))
      (hc : subst b cond ≠ Atom.sym "True") :
      Step prog gt c
        { c with cur := some (iteBranchGoals res els ++ rest, b) }
  | amb (c : Conf) (branches : List (Atom × List Goal)) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.amb branches res :: rest, b)) :
      Step prog gt c
        (pull { c with cur := none,
                       alts := branches.map (fun (t, gs) =>
                         Alt.br (ambBranchGoals res (t, gs) ++ rest) b)
                         ++ c.alts })
  | smatch (c : Conf) (pat : Atom) (rest : List Goal) (b : Subst)
      (alts : List Alt) (counter' : Nat)
      (h : c.cur = some (Goal.smatch pat :: rest, b))
      (hs : smatchAlts c.world c.counter b pat rest c.qterm =
        (alts, counter')) :
      Step prog gt c
        (pull { c with cur := none,
                       counter := counter',
                       alts := alts ++ c.alts })
  -- enumerate a chain value's members; a non-chain value is its own
  -- singleton (superpose over a computed tuple)
  | spread (c : Conf) (v res : Atom) (rest : List Goal) (b : Subst)
      (elems : List Atom)
      (h : c.cur = some (Goal.spread v res :: rest, b))
      (he : elems = (chainListM (subst b v)).getD [subst b v]) :
      Step prog gt c
        (pull { c with cur := none,
                       alts := elems.map (fun e =>
                         Alt.br (Goal.eq res e :: rest) b) ++ c.alts })
  -- callDyn dispatch mirrors the machine: sym head -> call / bin / data;
  -- non-sym head -> partial-dispatch / data
  | callDyn_call (c : Conf) (hd : Atom) (f : String) (args : List Atom)
      (res : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.callDyn hd args res :: rest, b))
      (hf : subst b hd = Atom.sym f)
      (hdef : c.world.isRegisteredHead f = true) :
      Step prog gt c { c with cur := some (Goal.call f args res :: rest, b) }
  | callDyn_bin (c : Conf) (hd : Atom) (f : String) (args : List Atom)
      (res : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.callDyn hd args res :: rest, b))
      (hf : subst b hd = Atom.sym f)
      (he : c.world.isRegisteredHead f = false)
      (hbin : (Mettapedia.Languages.MeTTa.PLeaTTa.Source.GroundingTable.lookup gt f).isSome) :
      Step prog gt c { c with cur := some (Goal.bin f args res :: rest, b) }
  | callDyn_symdata (c : Conf) (hd : Atom) (f : String) (args : List Atom)
      (res : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.callDyn hd args res :: rest, b))
      (hf : subst b hd = Atom.sym f)
      (he : c.world.isRegisteredHead f = false)
      (hnb : Mettapedia.Languages.MeTTa.PLeaTTa.Source.GroundingTable.lookup gt f = none)
      (g : Goal) (hg : g = Goal.eq res (chainOf (Atom.sym f :: args))) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  | callDyn_partial (c : Conf) (hd : Atom) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (base : String) (boundList : Atom)
      (bound : List Atom)
      (h : c.cur = some (Goal.callDyn hd args res :: rest, b))
      (hns : ∀ f, subst b hd ≠ Atom.sym f)
      (hp : partialView? (subst b hd) = some (base, boundList))
      (hbd : chainListM boundList = some bound)
      (g : Goal) (hg : g = Goal.callDyn (Atom.sym base) (bound ++ args) res) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  | callDyn_partial_malformed (c : Conf) (hd : Atom) (args : List Atom)
      (res : Atom) (rest : List Goal) (b : Subst) (base : String)
      (boundList : Atom)
      (h : c.cur = some (Goal.callDyn hd args res :: rest, b))
      (hns : ∀ f, subst b hd ≠ Atom.sym f)
      (hp : partialView? (subst b hd) = some (base, boundList))
      (hbd : chainListM boundList = none) :
      Step prog gt c (pull { c with cur := none })
  | callDyn_data (c : Conf) (hd : Atom) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.callDyn hd args res :: rest, b))
      (hns : ∀ f, subst b hd ≠ Atom.sym f)
      (hnp : ∀ base boundList,
        partialView? (subst b hd) ≠ some (base, boundList))
      (g : Goal) (hg : g = Goal.eq res (chainOf (subst b hd :: args))) :
      Step prog gt c { c with cur := some (g :: rest, b) }
  -- meta-circular eval [SPEC translator.pl:96-97; metta.pl:251-253]: preserve
  -- exact partial/2 compounds, reject other tagged compounds, and re-compile
  -- accepted runtime code against the live definitions.  Rejection is
  -- ordinary Prolog failure, so it backtracks without effects or allocation.
  | evalg_compound_reject (c : Conf) (v res : Atom) (rest : List Goal)
      (b : Subst)
      (h : c.cur = some (Goal.evalg v res :: rest, b))
      (hi : prepareEvalInput? runtimeEvalUnchainifyFuel (subst b v) = none) :
      Step prog gt c (pull { c with cur := none })
  | evalg_ok (c : Conf) (v res : Atom) (rest : List Goal) (b : Subst)
      (code t : Atom) (gs : List Goal) (m : Nat) (profileWorld : PWorld)
      (profileGoals newgoals : List Goal)
      (h : c.cur = some (Goal.evalg v res :: rest, b))
      (hi : prepareEvalInput? runtimeEvalUnchainifyFuel (subst b v) = some code)
      (ho : compileExprFresh (runtimeEnv c.world gt) (c.counter + 1)
              code = .ok (t, gs, m))
      (hs : specializeGoals (specializationIsBin gt) specializationBuildFuel
              c.world gs = (profileWorld, profileGoals))
      (hng : newgoals = tagCutsGoals (barrierDepth c + 1) profileGoals
               ++ [Goal.eq res t] ++ rest) :
      Step prog gt c
        { c with cur := some (newgoals, b), world := profileWorld,
                 counter := advanceCounterPastGoals (max c.counter m)
                   (profileGoals ++ [Goal.eq res t] ++ rest) }
  | evalg_err (c : Conf) (v res : Atom) (rest : List Goal) (b : Subst)
      (code : Atom) (e : String)
      (h : c.cur = some (Goal.evalg v res :: rest, b))
      (hi : prepareEvalInput? runtimeEvalUnchainifyFuel (subst b v) = some code)
      (ho : compileExprFresh (runtimeEnv c.world gt) (c.counter + 1)
              code = .error e)
      (g : Goal) (hg : g = Goal.eq res (chainify code)) :
      Step prog gt c
        { c with cur := some (g :: rest, b),
                 counter := advanceCounterPastAtoms c.counter
                   [chainify code] }
  -- catchg, direct fast path: caught grounded errors become values; ordinary
  -- successful direct answers are replayed as alternatives.
  | catch_direct_error (c : Conf) (tmpl : Atom) (sub : List Goal) (res : Atom)
      (rest : List Goal) (b : Subst) (err : Atom)
      (h : c.cur = some (Goal.catchg tmpl sub res :: rest, b))
      (hc : catchDirect? gt b tmpl sub = some (.error err)) :
      Step prog gt c
        { c with cur := some (Goal.eq res err :: rest, b),
                 world := c.world,
                 counter := advanceCounterPastAtoms c.counter [err] }
  | catch_direct_answers (c : Conf) (tmpl : Atom) (sub : List Goal)
      (res : Atom) (rest : List Goal) (b : Subst) (answers : List Atom)
      (h : c.cur = some (Goal.catchg tmpl sub res :: rest, b))
      (hc : catchDirect? gt b tmpl sub = some (.answers answers)) :
      Step prog gt c
        (pull { c with
          cur := none
          counter := advanceCounterPastAtoms c.counter answers
          alts := answers.map (fun inst =>
            Alt.br (Goal.eq res inst :: rest) b) ++ c.alts })
  /-- Outside the finite direct-builtin shortcut, catch enters a live typed
      delimiter.  Protected cuts are retagged to that delimiter and the
      caller continuation moves into its non-persistent frame. -/
  | catch_stream_enter (c : Conf) (tmpl : Atom) (sub : List Goal)
      (res : Atom) (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.catchg tmpl sub res :: rest, b))
      (hc : catchDirect? gt b tmpl sub = none) :
      Step prog gt c (enterStreamingCatch c tmpl sub res rest b)
  /-- One protected success unifies the answer-time template with the caller
      result at the typed internal boundary.  Its remaining protected
      alternatives become a dormant, atomically-prunable resumption while
      the caller continuation runs outside the catch. -/
  | catch_stream_exit (c : Conf) (template result : Atom)
      (rest : List Goal) (b b' : Subst)
      (h : c.cur = some (Goal.catchExit template result :: rest, b))
      (hu : unifyB b result template = some b') :
      Step prog gt c (exitStreamingCatch c b')
  /-- A protected solution whose answer-time transfer cannot unify is an
      ordinary failed solution: resume the next protected alternative rather
      than exposing a caller answer. -/
  | catch_stream_exit_fail (c : Conf) (template result : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.catchExit template result :: rest, b))
      (hu : unifyB b result template = none) :
      Step prog gt c (pull { c with cur := none })
  /-- A primitive exception raised while a streaming catch is active unwinds
      exactly to the nearest active delimiter.  Persistent world state and
      the fresh counter remain current; the protected substitution is
      discarded in favour of the entry substitution stored by the frame. -/
  | catch_stream_error (c next : Conf) (op : String) (args : List Atom)
      (res : Atom) (rest : List Goal) (b : Subst) (err : Atom)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (herr : caughtBinErrorResolved? gt op (args.map (subst b)) = some err)
      (hc : catchErrorSuccessor? c err = some next) :
      Step prog gt c next
  /-- Soft cut opens a demand-driven condition region.  It does not require a
      terminal nested run, so a first condition answer is visible before a
      later condition branch diverges. -/
  | softcut_stream_enter (c : Conf) (tmpl : Atom)
      (sub thn els rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.softcut tmpl sub thn els :: rest, b)) :
      Step prog gt c (enterStreamingSoftcut c tmpl sub thn els rest b)
  /-- Each condition success transfers the answer-time template at the typed
      boundary.  Remaining condition alternatives become a dormant,
      caller-prunable resumption; the else branch is thereafter unreachable. -/
  | softcut_stream_exit (c : Conf) (template : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.softcutExit template :: rest, b)) :
      Step prog gt c (exitStreamingSoftcut c (subst b template))
  | transaction_some (c d : Conf) (tmpl : Atom) (sub rest : List Goal)
      (b : Subst)
      (h : c.cur = some (Goal.transactiong tmpl sub :: rest, b))
      (hrun : StepStar prog gt
        { cur := some (transactionSub tmpl sub, b), alts := [],
          world := c.world, counter := c.counter, qterm := tmpl,
          barriers := resetBarrierCache c.barriers } d)
      (hdone : Terminal d) (hne : d.answers ≠ []) :
      Step prog gt c
        (pull { c with cur := none, world := d.world, counter := d.counter,
                       alts := d.answerValues.map (fun inst =>
                         Alt.br (Goal.eq tmpl inst :: rest) b) ++ c.alts })
  | transaction_none (c d : Conf) (tmpl : Atom) (sub rest : List Goal)
      (b : Subst)
      (h : c.cur = some (Goal.transactiong tmpl sub :: rest, b))
      (hrun : StepStar prog gt
        { cur := some (transactionSub tmpl sub, b), alts := [],
          world := c.world, counter := c.counter, qterm := tmpl,
          barriers := resetBarrierCache c.barriers } d)
      (hdone : Terminal d) (he : d.answers = []) :
      Step prog gt c
        (pull { c with cur := none, world := c.world, counter := d.counter })
  -- Locally owned retract is binding-producing: the exact same ordered scan
  -- witness supplies both the cumulative MGU and the removed occurrence.
  | retract_matched (c : Conf) (payload res : Atom) (rest : List Goal)
      (b result : Subst) (functor : String)
      (before : List RetractClauseCandidate)
      (selected : RetractClauseCandidate)
      (after : List RetractClauseCandidate) (k' : Nat)
      (h : c.cur =
        some (Goal.wact "retractPredicate" [payload] res :: rest, b))
      (scan : retractPredicateDispatch c.world gt c.counter b payload =
        some (.matched functor before selected after result k')) :
      Step prog gt c
        { c with
          cur := some (Goal.eq res trueA :: rest, result)
          world := retractPredicateMatchedWorld
            (c.world.invalidateSpecializations functor) before after
          counter := retractPredicateMatchedCounter c.counter k' result }
  | retract_missing (c : Conf) (payload res : Atom) (rest : List Goal)
      (b : Subst) (k' : Nat)
      (h : c.cur =
        some (Goal.wact "retractPredicate" [payload] res :: rest, b))
      (scan : retractPredicateDispatch c.world gt c.counter b payload =
        some (.missing k')) :
      Step prog gt c
        { c with
          cur := some (Goal.eq res (Atom.sym "False") :: rest, b)
          counter := max c.counter k' }
  | retract_malformed (c : Conf) (payload res : Atom) (rest : List Goal)
      (b : Subst)
      (h : c.cur =
        some (Goal.wact "retractPredicate" [payload] res :: rest, b))
      (scan : retractPredicateDispatch c.world gt c.counter b payload = none) :
      Step prog gt c (pull { c with cur := none })
  -- Every remaining binding-free world effect goes through shared
  -- `wactDispatch`; the explicit head exclusion prevents exact retract from
  -- acquiring a second, binding-discarding semantic route.
  | wact_ok (c : Conf) (op : String) (args : List Atom) (res r : Atom)
      (rest : List Goal) (b : Subst) (w' : PWorld) (k' : Nat)
      (h : c.cur = some (Goal.wact op args res :: rest, b))
      (notRetract : retractPredicatePayload? op args = none)
      (hw : wactDispatch c.world gt c.counter op (args.map (subst b))
        = some (r, w', k')) :
      Step prog gt c
        { c with cur := some (Goal.eq res r :: rest, b),
                 world := w', counter := max c.counter k' }
  | wact_fail (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.wact op args res :: rest, b))
      (notRetract : retractPredicatePayload? op args = none)
      (hw : wactDispatch c.world gt c.counter op (args.map (subst b)) = none) :
      Step prog gt c (pull { c with cur := none })
  | onceg (c : Conf) (tmpl : Atom) (sub : List Goal) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.onceg tmpl sub res :: rest, b)) :
      Step prog gt c
        (pull { c with
          cur := none
          alts := Alt.br (sub ++ [Goal.cutAt (barrierDepth c + 1),
              Goal.eq res tmpl] ++ rest) b :: (Alt.barrier :: c.alts)
          barriers := pushBarrierCache c.barriers })
  | findall (c d : Conf) (tmpl : Atom) (sub : List Goal) (res : Atom)
      (rest : List Goal) (b : Subst)
      (h : c.cur = some (Goal.findall tmpl sub res :: rest, b))
      (hrun : StepStar prog gt
        { cur := some (sub, b), alts := [], world := c.world,
          counter := c.counter, qterm := tmpl,
          barriers := resetBarrierCache c.barriers } d)
      (hdone : Terminal d) :
      Step prog gt c (rejoinFindall c d res rest b)
  -- uncached tabled calls compute the ground variant once, cache the answer
  -- bank, then replay the answers. Fuel exhaustion is not a semantic step.
  | call_table_compute (c d : Conf) (f : String) (args : List Atom)
      (res : Atom) (rest : List Goal) (b : Subst) (tres : Atom)
      (h : c.cur = some (Goal.call f args res :: rest, b))
      (hcan : c.world.canTableCall f (args.map (subst b)) = true)
      (hcache : c.world.tableLookup (tableKey f (args.map (subst b))) = none)
      (htres : tres = tableFresh c)
      (hrun : StepStar prog gt
        { cur := some ([Goal.call f (args.map (subst b)) tres], []),
          alts := [],
          world := { c.world with
            tableActive := tableKey f (args.map (subst b)) :: c.world.tableActive },
          counter := advanceCounterPastAtoms (c.counter + 1) [tres],
          qterm := tres,
          barriers := resetBarrierCache c.barriers } d)
      (hdone : Terminal d) :
      Step prog gt c
        (pull { c with cur := none,
                       world := (d.world.deactivateTable
                         (tableKey f (args.map (subst b)))).tableInsert
                           (tableKey f (args.map (subst b))) d.answerValues,
                       counter := d.counter,
                       alts := d.answerValues.map (fun ans =>
                         Alt.br (Goal.eq res ans :: rest) b) ++ c.alts })

inductive StepStar (prog : Prog) (gt : GroundingTable) : Conf → Conf → Prop where
  | refl (c : Conf) : StepStar prog gt c c
  | tail (a b c : Conf) : Step prog gt a b → StepStar prog gt b c →
      StepStar prog gt a c

/-- Exceptional execution of the clean machine. `Raises c d err` means that
    ordinary semantic steps and/or a nested semantic sub-run reach the exact
    configuration `d` at which `err` escapes. Streaming catch consumes a
    primitive exception through `Step.catch_stream_error`; no atomic nested
    catch constructor can hide an open protected prefix. -/
inductive Raises (prog : Prog) (gt : GroundingTable) :
    Conf → Conf → Atom → Prop where
  | bin (c : Conf) (op : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (err : Atom)
      (h : c.cur = some (Goal.bin op args res :: rest, b))
      (herr : catchDirect? gt b res [Goal.bin op args res] =
        some (.error err)) :
      Raises prog gt c c err
  | step (a b d : Conf) (err : Atom)
      (hstep : Step prog gt a b) (hraise : Raises prog gt b d err) :
      Raises prog gt a d err
  | transaction (c d : Conf) (tmpl : Atom) (sub rest : List Goal)
      (b : Subst) (err : Atom)
      (h : c.cur = some (Goal.transactiong tmpl sub :: rest, b))
      (hrun : Raises prog gt
        { cur := some (transactionSub tmpl sub, b), alts := [],
          world := c.world, counter := c.counter, qterm := tmpl,
          barriers := resetBarrierCache c.barriers } d err) :
      Raises prog gt c d err
  | findall (c d : Conf) (tmpl : Atom) (sub : List Goal) (res : Atom)
      (rest : List Goal) (b : Subst) (err : Atom)
      (h : c.cur = some (Goal.findall tmpl sub res :: rest, b))
      (hrun : Raises prog gt
        { cur := some (sub, b), alts := [], world := c.world,
          counter := c.counter, qterm := tmpl,
          barriers := resetBarrierCache c.barriers } d err) :
      Raises prog gt c d err
  | table (c d : Conf) (f : String) (args : List Atom) (res : Atom)
      (rest : List Goal) (b : Subst) (tres : Atom) (err : Atom)
      (h : c.cur = some (Goal.call f args res :: rest, b))
      (hcan : c.world.canTableCall f (args.map (subst b)) = true)
      (hcache : c.world.tableLookup (tableKey f (args.map (subst b))) = none)
      (htres : tres = tableFresh c)
      (hrun : Raises prog gt
        { cur := some ([Goal.call f (args.map (subst b)) tres], []),
          alts := [],
          world := { c.world with
            tableActive := tableKey f (args.map (subst b)) ::
              c.world.tableActive },
          counter := advanceCounterPastAtoms (c.counter + 1) [tres],
          qterm := tres,
          barriers := resetBarrierCache c.barriers } d err) :
      Raises prog gt c d err

end

def findallRunHead (c : Conf) : Prop :=
  ∃ tmpl sub res rest b,
    c.cur = some (Goal.findall tmpl sub res :: rest, b)

def softcutRunHead (c : Conf) : Prop :=
  ∃ tmpl sub thn els rest b,
    c.cur = some (Goal.softcut tmpl sub thn els :: rest, b)

def transactionRunHead (c : Conf) : Prop :=
  ∃ tmpl sub rest b,
    c.cur = some (Goal.transactiong tmpl sub :: rest, b)

def tableRunHead (c : Conf) : Prop :=
  ∃ f args res rest b,
    c.cur = some (Goal.call f args res :: rest, b) ∧
    c.world.needsTableCompute f (args.map (subst b)) = true

/-- The current branch's head goal nests a fuel-bounded sub-run (`findall`,
    transaction, or an uncached tabled call).  Streaming soft cut is no longer
    in this boundary: its condition opens in one ordinary step and remains
    observable at every finite prefix. -/
def nestedRunHead (c : Conf) : Prop :=
  findallRunHead c ∨
    (tableRunHead c ∨ transactionRunHead c)

/-- Correspondence: whenever the executable makes progress on a goal that
    does not nest a sub-run, the relation licenses that exact step. Nested
    heads (`findall`/transaction/table) are excluded per
    `nestedRunHead` —
    for those the relation demands terminal sub-runs, which fuel cannot
    promise. -/
def machineMirrorsSpec : Prop :=
  ∀ (prog : Prog) (gt : GroundingTable) (fuel : Nat) (c : Conf),
    (c.cur.isSome ∨ c.alts ≠ []) →
    Step prog gt c (step prog gt fuel c) ∨ nestedRunHead c

/-- Total correspondence for the clean executable lane. Unlike
    `machineMirrorsSpec`, this speaks about `stepClean`/`runClean`, the machine
    the CLI executes, and has no `nestedRunHead` escape. Successful outcomes
    are licensed by `Step`/`StepStar`; exceptional outcomes are licensed by
    `Raises`, including propagation through nested runs and recovery by catch.
    Fuel-limited or exhausted clean runs are deliberately outside the claim. -/
def machineMirrorsSpecTotal : Prop :=
  (∀ (prog : Prog) (gt : GroundingTable) (fuel : Nat) (c c' : Conf),
    (c.cur.isSome ∨ c.alts ≠ []) →
    stepClean prog gt fuel c = .progressed c' →
    Step prog gt c c') ∧
  (∀ (prog : Prog) (gt : GroundingTable) (fuel : Nat) (c : Conf)
      (limit : Option Nat) (d : Conf),
    runClean prog gt fuel c limit = .done d →
    StepStar prog gt c d ∧ Terminal d) ∧
  (∀ (prog : Prog) (gt : GroundingTable) (fuel : Nat) (c d : Conf)
      (err : Atom),
    stepClean prog gt fuel c = .errored d err →
    Raises prog gt c d err) ∧
  (∀ (prog : Prog) (gt : GroundingTable) (fuel : Nat) (c : Conf)
      (limit : Option Nat) (d : Conf) (err : Atom),
    runClean prog gt fuel c limit = .errored d err →
    Raises prog gt c d err)

/- Restore the public generated matchers whose numbers change under the module system. -/
open Lean Lean.Elab.Command in
run_cmd
  liftCoreM do
    for (prior, current) in [(`Mettapedia.Languages.MeTTa.PLeaTTa.Step.match_1, ``Step.match_2), (`Mettapedia.Languages.MeTTa.PLeaTTa.Step.match_3, ``Step.match_4),
        (`Mettapedia.Languages.MeTTa.PLeaTTa.Step.match_5, ``Step.match_6)] do
      let env ← getEnv
      let some info := Lean.Meta.getMatcherInfoCore? env current |
        throwError "Expected a generated Step matcher: {current}"
      let some (.defnInfo body) := env.find? current |
        throwError "Expected a matcher definition: {current}"
      unless body.safety == .safe && !(env.contains prior) do
        throwError "Cannot restore matcher {prior} from {current}"
      let decl := Declaration.defnDecl {body with name := prior, all := [prior]}
      addDecl decl (forceExpose := true)
      Lean.Meta.Match.addMatcherInfo prior info
      compileDecl decl

end Mettapedia.Languages.MeTTa.PLeaTTa
