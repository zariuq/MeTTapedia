module

public import Mettapedia.GSLT.Readers.Rho.Scope
public import Mettapedia.GSLT.Readers.Rho.RecordUnique
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Decision
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Translation

/-!
# Checked mrho items on the higher-order communication program

A tree for a process is checked against the tokens and rows of the
authored grammar. Resolution starts a new scope at each quotation.
A receive supplies both the received name and the process that a
bound drop activates. Only closed processes enter this program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Readers.Rho.Record

open Mettapedia.GSLT.Readers.TreeCheck
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax
open Mettapedia.Languages.ProcessCalculi
open RhoCalculus.LanguageDefGSLT
open ConstraintMultisetRewriting
open FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

namespace Execution

def variableName (text : String) : Option String :=
  match text.toList with
  | '$' :: name => some (String.ofList name)
  | _ => none

private theorem variableName_print (x : String) :
    variableName ("$" ++ x) = some x := by
  simp [variableName, show "$".toList = ['$'] from rfl]

mutual
  def name : Tree → Option RName
    | .node "name_quote" [p] => (proc p).map .quote
    | .node "name_var" [.leaf "var_tok" text] => (variableName text).map .var
    | _ => none

  def proc : Tree → Option RProc
    | .node "proc_nil" [] => some .nil
    | .node "proc_par" [ps] => (many ps).map .par
    | .node "proc_send" [n,p] => do return .send (← name n) (← proc p)
    | .node "proc_recv" [n,.leaf "var_tok" text,p] =>
      do return .recv (← name n) (← variableName text) (← proc p)
    | .node "proc_drop" [n] => (name n).map .drop
    | _ => none

  def many : Tree → Option RProcs
    | .node "procs_end" [] => some .nil
    | .node "procs_more" [p,ps] => do return .cons (← proc p) (← many ps)
    | _ => none
end

mutual
  theorem name_tree : ∀ n : RName, name n.tree = some n
    | .quote p => by simp [RName.tree, name, proc_tree p]
    | .var x => by simp [RName.tree, name, variableName_print]
  theorem proc_tree : ∀ p : RProc, proc p.tree = some p
    | .nil => by simp [RProc.tree, proc]
    | .par ps => by simp [RProc.tree, proc, many_tree ps]
    | .send n p => by simp [RProc.tree, proc, name_tree n, proc_tree p]
    | .recv n x p => by simp [RProc.tree, proc, name_tree n, variableName_print, proc_tree p]
    | .drop n => by simp [RProc.tree, proc, name_tree n]
  theorem many_tree : ∀ ps : RProcs, many ps.tree = some ps
    | .nil => by simp [RProcs.tree, many]
    | .cons p ps => by simp [RProcs.tree, many, proc_tree p, many_tree ps]
end

mutual
  /-- A successful translation cannot have captured a free name inside
  a quotation. The target depth can exceed the current source depth. -/
  theorem name_bound (m : ℕ) (env : List String) : ∀ a : RName,
      (toTwin m .nm (a.resolve env)).isSome → a.namesIn FreeSortContext.empty env
    | .quote p, h => by
      exact proc_bound m [] p (by simpa [RName.resolve,toTwin] using h)
    | .var x, h => by
      intro unbound
      simp [RName.resolve,unbound,toTwin] at h

  theorem proc_bound (m : ℕ) (env : List String) : ∀ p : RProc,
      (toTwin m .pr (p.resolve env)).isSome → p.namesIn FreeSortContext.empty env
    | .nil, _ => by simp [RProc.namesIn]
    | .par ps, h => by
      exact many_bound m env ps (by simpa [RProc.resolve,toTwin] using h)
    | .send n p, h => by
      rw [RProc.resolve,toTwin] at h
      split at h
      · exact ⟨name_bound m env n (by simp [*]),proc_bound m env p (by simp [*])⟩
      · contradiction
    | .recv n x p, h => by
      rw [RProc.resolve,toTwin] at h
      split at h
      · exact ⟨name_bound m env n (by simp [*]),proc_bound (m+1) (x::env) p (by simp [*])⟩
      · contradiction
    | .drop (.quote p), h => by
      exact proc_bound m [] p (by simpa [RProc.resolve,RName.resolve,toTwin] using h)
    | .drop (.var x), h => by
      intro unbound
      simp [RProc.resolve,RName.resolve,unbound,toTwin] at h

  theorem many_bound (m : ℕ) (env : List String) : ∀ ps : RProcs,
      (toTwinList m (ps.resolve env)).isSome → ps.namesIn FreeSortContext.empty env
    | .nil, _ => by simp [RProcs.namesIn]
    | .cons p ps, h => by
      rw [RProcs.resolve,toTwinList] at h
      split at h
      · exact ⟨proc_bound m env p (by simp [*]),many_bound m env ps (by simp [*])⟩
      · contradiction
end

abbrev Code := FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.G (pairs 0) .pr

/-- Check a candidate item tree against the token stream, then resolve
its names and translate it to the native two-binder syntax. -/
def compile (tokens : List String) (t : Tree) : Option Code :=
  if check Record.G "rho_item" tokens t then
    match t with
    | .node "item_proc" [body] => (proc body).bind fun p => toTwin 0 .pr (p.resolve [])
    | _ => none
  else none

def closedProcess (p : RProc) (h : p.namesIn FreeSortContext.empty []) : RhoProcess :=
  ⟨p.resolve [],resolve_closed p h⟩

/-- For every source process with printable variable names, translation
succeeds exactly on its checked reading in the closed carrier. -/
theorem compile_iff (p : RProc) (plain : p.plain = true) (tree : Tree) (t : Code) :
    compile p.toks tree = some t ↔
      check Record.G "rho_item" p.toks tree = true ∧
      p.namesIn FreeSortContext.empty [] ∧ read t = p.resolve [] := by
  by_cases ok : check Record.G "rho_item" p.toks tree = true
  · have eq : compile p.toks tree = toTwin 0 .pr (p.resolve []) := by
      have shape := p.item_reading_is_tree plain tree ok
      subst tree
      simp [compile, ok, proc_tree]
    rw [eq]
    constructor
    · intro got
      have bound := proc_bound 0 [] p (by rw [got]; rfl)
      obtain ⟨u,actual,reads⟩ := toTwin_closed (closedProcess p bound)
      cases Option.some.inj (got.symm.trans actual)
      exact ⟨ok,bound,reads⟩
    · rintro ⟨_,_,same⟩
      rw [← same]
      exact toTwin_read t 0 rfl
  · constructor
    · intro got
      unfold compile at got
      split at got
      · contradiction
      · cases got
    · exact fun h => (ok h.1).elim

#print axioms compile_iff

abbrev transition := LogicOverTheStep.StepSpan.Succ theStep.toStep

private theorem next {s u : State} {P : RhoProcess} (rep : Represents s P)
    (fire : transition s u) :
    ∃ Q : RhoProcess, Relation.ReflTransGen rhoLanguageDefGSLT.Step P Q ∧ Represents u Q := by
  obtain ⟨value,h⟩ := rep
  rcases (succ_iff s u).mp fire with comm | admin
  · obtain ⟨Q,new,move,represented⟩ := communication_sound h comm
    exact ⟨Q,.single move,new,represented⟩
  · obtain ⟨new,represented,_⟩ := administration_decreases h admin
    exact ⟨P,.refl,new,represented⟩

private theorem represent_equiv {s : State} {P Q : RhoProcess}
    (h : Represents s P) (eq : rhoProcessEquations.r P Q) : Represents s Q := by
  obtain ⟨value,run⟩ := h
  refine ⟨value,{ run with inventory_eq := ?_ }⟩
  rw [run.inventory_eq, (RhoCalculus.CanonicalBag.fromProcess_eq_iff P Q).mpr eq]

/-- Reachability from any related state, including intermediate states
with housekeeping work still pending. -/
theorem reachable {s : State} {P : RhoProcess} (h : Represents s P) (Q : RhoProcess) :
    (∃ u, Relation.ReflTransGen transition s u ∧ Represents u Q) ↔
    ∃ T : RhoProcess, Relation.ReflTransGen rhoLanguageDefGSLT.Step P T ∧ rhoProcessEquations.r T Q := by
  constructor
  · rintro ⟨u,path,finish⟩
    suffices ∃ T : RhoProcess, Relation.ReflTransGen rhoLanguageDefGSLT.Step P T ∧ Represents u T by
      obtain ⟨T,steps,rep⟩ := this
      exact ⟨T,steps,represents_functional rep finish⟩
    clear finish
    induction path with
    | refl => exact ⟨P,.refl,h⟩
    | tail _ fired ih =>
      obtain ⟨T,steps,rep⟩ := ih
      obtain ⟨U,more,after⟩ := next rep fired
      exact ⟨U,steps.trans more,after⟩
  · rintro ⟨T,path,eq⟩
    suffices ∃ u, Relation.ReflTransGen transition s u ∧ Represents u T by
      obtain ⟨u,steps,rep⟩ := this
      exact ⟨u,steps,represent_equiv rep eq⟩
    clear eq
    induction path with
    | refl => exact ⟨s,.refl,h⟩
    | tail _ move ih =>
      obtain ⟨u,steps,value,rep⟩ := ih
      obtain ⟨a,b,new,admin,comm,after⟩ := communication_complete rep move
      have pre : Relation.ReflTransGen transition u a := by
        clear comm
        induction admin with
        | refl => exact .refl
        | tail _ one more => exact more.tail ((succ_iff ..).mpr (.inr one))
      exact ⟨b,(steps.trans pre).tail ((succ_iff ..).mpr (.inl comm)),new,after⟩

#print axioms reachable

/-- The witness tree is untrusted. A successful reading of the written
process reaches exactly its source results up to the process equations.
Administrative firings count as zero communications. -/
theorem runs_iff (p : RProc) (plain : p.plain = true) (tree : Tree) (Q : RhoProcess) :
    (∃ (t : Code) (u : State), compile p.toks tree = some t ∧
      Relation.ReflTransGen transition (initialState t) u ∧ Represents u Q) ↔
      check Record.G "rho_item" p.toks tree = true ∧
      ∃ (bound : p.namesIn FreeSortContext.empty []) (T : RhoProcess),
        Relation.ReflTransGen rhoLanguageDefGSLT.Step (closedProcess p bound) T ∧
        rhoProcessEquations.r T Q := by
  constructor
  · rintro ⟨t,u,got,path,rep⟩
    obtain ⟨checked,bound,same⟩ := (compile_iff p plain tree t).mp got
    have start : Represents (initialState t) (closedProcess p bound) :=
      ⟨_,initial_represents _ same⟩
    exact ⟨checked,bound,(reachable start Q).mp ⟨u,path,rep⟩⟩
  · rintro ⟨checked,bound,T,steps,eq⟩
    obtain ⟨t,_,same⟩ := toTwin_closed (closedProcess p bound)
    have start : Represents (initialState t) (closedProcess p bound) :=
      ⟨_,initial_represents _ same⟩
    obtain ⟨u,path,rep⟩ := (reachable start Q).mpr ⟨T,steps,eq⟩
    exact ⟨t,u,(compile_iff p plain tree t).mpr ⟨checked,bound,same⟩,path,rep⟩

/-- Renaming the receiver and the occurrences it binds, including the
operand of a drop, leaves the entire compiled term unchanged. -/
theorem same_translation (p q : RProc) (hp : p.plain = true) (hq : q.plain = true)
    (bound : p.namesIn FreeSortContext.empty []) (same : p.resolve [] = q.resolve []) :
    ∃ t, compile p.toks (.node "item_proc" [p.tree]) = some t ∧
         compile q.toks (.node "item_proc" [q.tree]) = some t := by
  obtain ⟨t,got,reads⟩ := toTwin_closed (closedProcess p bound)
  change toTwin 0 .pr (p.resolve []) = some t at got
  have other : q.namesIn FreeSortContext.empty [] :=
    proc_bound 0 [] q (by rw [← same,got]; rfl)
  exact ⟨t,(compile_iff p hp _ _).mpr ⟨p.checks_item hp,bound,reads⟩,
    (compile_iff q hq _ _).mpr ⟨q.checks_item hq,other,reads.trans same⟩⟩

/-- This receive has a drop bound by the input. Putting the same drop
inside a quote instead leaves a genuinely free name. -/
theorem quoted_control :
    let a := RProc.recv at0 "x" (.drop (.var "x"))
    let b := RProc.recv at0 "x" (.send (.quote (.drop (.var "x"))) .nil)
    (compile a.toks (.node "item_proc" [a.tree])).isSome ∧
      (compile b.toks (.node "item_proc" [b.tree])).isNone ∧
      (compile a.toks (.node "item_proc" [b.tree])).isNone ∧
      check Record.G "rho_item" b.toks (.node "item_proc" [b.tree]) = true := by
  decide +kernel

theorem core_control :
    compile coreComm.toks (.node "item_proc" [coreComm.tree]) =
      some (bagT (pconsT (outputT (quoteT zeroT) zeroT)
        (pconsT (inputT (quoteT zeroT) (.var (.succ .zero))) pnilT))) := by
  apply (compile_iff coreComm (by decide +kernel) _ _).mpr
  exact ⟨coreComm_checks,by simp [coreComm, RProc.namesIn, RProcs.namesIn, RName.namesIn, lookupIdx],rfl⟩

#print axioms runs_iff
#print axioms same_translation
#print axioms quoted_control
#print axioms core_control

end Execution
end Mettapedia.GSLT.Readers.Rho.Record
