module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordEquations
public import Mettapedia.GSLT.Control.SestoftBigStep

/-! # Agreement with Sestoft on every lambda input

Each successful finite computation of the generated refocusing machine
corresponds to a finite big-step evaluation in the independent equations,
with the same value and ordered list of guest beta witnesses. The converse
holds even for open input and reduction beneath a binder.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.Sestoft
open Control.LocalStrategy (Path Evaluates)
open Control.LocalStrategy.Depth (body run)
variable {p : Program} {s : Bool}

private theorem root_only (law : Laws p s) (native : Equation.Native) {m} (allowed : available p m = true)
    (t : Pattern) (quiet : Beta.contractum (names s) t = []) :
    body p.interface native m.key t [.root] = inject t := by
  rw [body,law.scan,quiet]
  change body p.interface native m.key t [] = inject t
  simp [body,law.accepts allowed,inject]

private theorem lam_equation (law : Laws p s) {native : Equation.Native} {paper : Equation.Paper}
    (calls : Equation.Agrees p s native paper) (m : Reading) (allowed : available p m = true)
    (d : Option String) {b} (term : Term s b) :
    body p.interface native m.key (lam d b) (lambdaWord m) = equation s (witness s) paper m (lam d b) := by
  rw [show equation s (witness s) paper m (lam d b) =
    (if m.underBinder then (paper m b).map (fun (w,v) => (w,lam d v)) else inject (lam d b)) from rfl]
  cases strong : m.underBinder with
  | false => simpa [lambdaWord,strong] using root_only law native allowed _ (root_lam s d b)
  | true =>
    simp only [lambdaWord,strong,ite_true,body,Control.LocalStrategy.Depth.descend,law.bodyPlace]
    change Control.LocalStrategy.Depth.bindTrace (native m.key b)
      (fun v => if p.interface.accepts m.key (lam d v) then some ([],lam d v) else none) = _
    rw [calls m b allowed term]
    simp only [law.accepts allowed,ite_true]
    cases paper m b with
    | none => rfl
    | some res => cases res; simp [Control.LocalStrategy.Depth.bindTrace]

theorem equation (law : Laws p s) {native : Equation.Native} {paper : Equation.Paper} (calls : Equation.Agrees p s native paper)
    (ok : Admissible s paper) (m : Reading) (allowed : available p m = true) {t} (term : Term s t) :
    body p.interface native m.key t (p.interface.word m.key t) = Control.Sestoft.equation s (witness s) paper m t := by
  cases term with
  | free x => exact root_only law native allowed _ rfl
  | bound i => exact root_only law native allowed _ rfl
  | ok => rw [law.okWord allowed]; exact root_only law native allowed _ rfl
  | abs d bt => rw [law.absWord allowed]; exact lam_equation law calls m allowed d bt
  | apply ft at_ =>
    rw [law.appWord allowed]
    have appEq := Equation.app_equation law calls ok m allowed ft at_
    cases s <;> exact appEq

theorem depth_agrees (law : Laws p s) (n : Nat) :
    Equation.Agrees p s (run p.interface n) (evaluate s (witness s) n) := by
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    exact fun m _ allowed term => equation law ih (evaluate_admissible s (witness s) n) m allowed term

theorem machine_exact (law : Laws p s) (m : Reading) (allowed : available p m = true)
    {t : Pattern} (well : Term s t) (v : Pattern) (w : List Witness) :
    Path p.interface (.search (.eval (kind := m.key) t .nil)) w (.search (.ret v .nil)) ↔
      Returns s (witness s) m t w v := by
  have one u : (p.interface.roots u).length ≤ 1 := by
    rw [law.scan,Beta.contractum]
    split <;> simp
  rw [Control.LocalStrategy.machine_iff,←Control.LocalStrategy.Depth.run_iff _ one]
  exact exists_congr fun n => by rw [depth_agrees law n m t allowed well]

/-- Admission also checks that the requested mode belongs to the selected
catalogue. A successful result carries the source correspondence. -/
structure Verified (key : Reading) (s : Bool) where
  program : Program
  laws : Laws program s
  availableKey : available program key = true

def qualify (key : Reading) (s : Bool) (p : Program) : Except String (Verified key s) :=
  if verified : check p s then
    if mode : available p key then .ok ⟨p,(check_iff ..).mp verified,mode⟩
    else .error s!"missing strategy {key.key}"
  else .error s!"{key.key}: the source rules, field layout or strategy declarations differ"

theorem qualify_iff (key : Reading) (s : Bool) (p : Program) :
    (∃ result, qualify key s p = .ok result) ↔ Laws p s ∧ available p key = true := by
  by_cases shape : check p s = true
  · have law := (check_iff ..).mp shape
    cases a : available p key <;> simp [qualify,shape,law,a]
  · have no := mt (check_iff ..).mpr shape
    simp [qualify,shape,no]

def qualifyLocal (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (theoryName : String)
    (key : Reading) (s : Bool) : Except String (Verified key s) := do
  qualify key s (← compileLocal lib d key.key (some theoryName))

theorem qualifyLocal_iff {lib : ModuleProgram.Library} {d : LanguageDef.ModuleSource.Document}
    {theoryName : String} {m s} (p : Program) :
    (∃ result, qualifyLocal lib d theoryName m s = .ok result ∧ result.program = p) ↔
      compileLocal lib d m.key (some theoryName) = .ok p ∧ Laws p s ∧ available p m = true := by
  cases h : compileLocal lib d m.key (some theoryName) with
  | error why => simp [qualifyLocal,h,bind,Except.bind]
  | ok compiled =>
    by_cases identical : compiled = p
    · subst p
      by_cases valid : check compiled s = true
      · cases openKey : available compiled m <;>
          simp [qualifyLocal,h,qualify,valid,openKey,bind,Except.bind,←check_iff]
      · simp [qualifyLocal,h,qualify,valid,bind,Except.bind,←check_iff]
    by_cases valid : check compiled s = true
    · cases openKey : available compiled m <;>
        simp [qualifyLocal,h,qualify,valid,openKey,bind,Except.bind,identical]
    · simp [qualifyLocal,h,qualify,valid,bind,Except.bind,identical]

theorem Verified.exact {m s} (checked : Verified m s) {t} (well : Term s t) (v w) :
    Path checked.program.interface (.search (.eval (kind := m.key) t .nil)) w (.search (.ret v .nil)) ↔
      Returns s (witness s) m t w v := machine_exact checked.laws m checked.availableKey well v w

/-- Two-way agreement with the independent inference rules. This preserves
the complete ordered sequence of beta witnesses for finite computations. -/
theorem Verified.bigStep {m s} (checked : Verified m s) {t} (well : Term s t) (v w) :
    Path checked.program.interface (.search (.eval (kind := m.key) t .nil)) w (.search (.ret v .nil)) ↔
      Derives s (witness s) m t w v :=
  (checked.exact well v w).trans (derives_iff well).symm

theorem Verified.return_unique {m s} (checked : Verified m s) {t} (well : Term s t) {w z u v}
    (one : Path checked.program.interface (.search (.eval (kind := m.key) t .nil)) w (.search (.ret u .nil)))
    (two : Path checked.program.interface (.search (.eval (kind := m.key) t .nil)) z (.search (.ret v .nil))) :
    w = z ∧ u = v :=
  ((checked.bigStep well ..).mp one).unique ((checked.bigStep well ..).mp two)

/-- The mathematical redex retains the binder's optional display name. Guest
witnesses carry the two captures in the order chosen by the presentation. -/
structure Contraction where
  display : Option String
  body : Pattern
  argument : Pattern
  deriving DecidableEq, Repr

def Contraction.toWitness (s : Bool) (c : Contraction) : Witness :=
  witness s c.display c.body c.argument

theorem Verified.contractions {m s} (checked : Verified m s) {t} (well : Term s t) (v w) :
    Path checked.program.interface (.search (.eval (kind := m.key) t .nil)) w (.search (.ret v .nil)) ↔
      ∃ cs, Derives s Contraction.mk m t cs v ∧ cs.map (Contraction.toWitness s) = w :=
  (checked.bigStep well ..).trans (projected_iff Contraction.mk (Contraction.toWitness s))

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
