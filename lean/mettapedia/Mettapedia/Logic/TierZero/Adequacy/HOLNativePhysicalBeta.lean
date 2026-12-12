module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalCore
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine

/-! Ordinary Transform firing for HOL Light's spelling-sensitive primitive
BETA. Four persistent named-syntax reads expose the application, binder,
argument and body. The result equality uses the existing graph-port schema. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalBeta
open Mettapedia.Languages.OpenTheory (Name)
open HOLNativeTermGraph
open HOLNativeInference (Origin Parts)
open HOLNativePhysical (EqualityMatch)
open HOLNativePhysicalTrans (stagePorts Staged staged_mkEq)
open HOLNativePhysicalCore
open Scoped.Physical (Store)

structure Match where
  fn : Id
  arg : Id
  body : Id
  name : Name
  ty : Id
  fnTerm : Id
  argTerm : Id
  redexTerm : Id
  bodyRow : NamedNode

def syntaxRows (root : Id) (m : Match) : List CoreData := [
  .inr (.namedRow root ⟨.app m.fn m.arg,m.redexTerm⟩),
  .inr (.namedRow m.fn ⟨.abs m.name m.ty m.body,m.fnTerm⟩),
  .inr (.namedRow m.arg ⟨.var m.name m.ty,m.argTerm⟩),
  .inr (.namedRow m.body m.bodyRow)]

theorem syntax_iff (g : Graph) (grants : Array Id) (issued : Id → Option Parts) (root t u : Id) :
    betaNamed? g root = some (t,u) ↔ ∃ m, m.redexTerm = t ∧ m.bodyRow.term = u ∧
      ∀ row ∈ syntaxRows root m, presentCore g grants issued row := by
  constructor
  · intro ran
    unfold betaNamed? at ran
    obtain ⟨⟨rk,rt⟩,atRoot,rest⟩ := Option.bind_eq_some_iff.mp ran
    cases rk <;> try contradiction
    rename_i f a
    obtain ⟨⟨fk,ft⟩,atFn,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases fk <;> try contradiction
    rename_i name ty b
    obtain ⟨⟨ak,arg⟩,atArg,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases ak <;> try contradiction
    rename_i an atp
    obtain ⟨_,cmp,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := (show name = an ∧ ty = atp from by simpa [guard] using cmp)
    cases atBody : g.named[b]? with
    | none => simp [atRoot,atFn,atArg,atBody] at ran
    | some br =>
      obtain ⟨rfl,rfl⟩ := (show rt = t ∧ br.term = u from by simpa [atRoot,atFn,atArg,atBody] using ran)
      exact ⟨⟨f,a,b,name,ty,ft,arg,rt,br⟩,rfl,rfl,by simp [syntaxRows,presentCore,atRoot,atFn,atArg,atBody]⟩
  · rintro ⟨m,rfl,rfl,all⟩
    obtain ⟨rootRow,fnRow,argRow,bodyRow⟩ := (by simpa [syntaxRows,presentCore] using all)
    simp [betaNamed?,rootRow,fnRow,argRow,bodyRow]

def rule (ops : Builtins) (pc root target : Id) (origin : Origin) (m : Match) (domain : TyKey) (w : EqualityMatch) :=
  clause (.beta root target origin) pc
    (syntaxRows root m ++ (stagePorts ops target m.redexTerm m.bodyRow.term domain w).map Sum.inl)
    ⟨[],target,[]⟩ (.beta root) [] origin

theorem fires_iff_beta (state : Snapshot g gs issued s (.beta root target origin) pc) :
    (∃ m d w, Fires s (rule g.ops pc root target origin m d w)) ↔
      ∃ t u, betaNamed? g root = some (t,u) ∧ Staged g target t u := by
  have firing (m d w) := fires_iff state
    (syntaxRows root m ++ (stagePorts g.ops target m.redexTerm m.bodyRow.term d w).map Sum.inl)
    ⟨[],target,[]⟩ (.beta root) [] origin (by
      intro f mem
      rcases List.mem_append.mp mem with named | spine
      · simp only [syntaxRows,List.mem_cons,List.mem_nil_iff,or_false] at named
        rcases named with rfl|rfl|rfl|rfl <;> rfl
      · exact data_stagePorts g.ops target m.redexTerm m.bodyRow.term d w f spine)
  constructor
  · rintro ⟨m,d,w,fire⟩
    have read := (firing m d w).mp fire
    exact ⟨_,_,(syntax_iff g gs issued root ..).mpr ⟨m,rfl,rfl,fun _ h => read _ (List.mem_append_left _ h)⟩,
      d,w,presentCore_stagePorts_iff.mp (fun _ h => read _ (List.mem_append_right _ h))⟩
  · rintro ⟨t,u,beta,d,w,spine⟩
    obtain ⟨m,rfl,rfl,reads⟩ := (syntax_iff g gs issued root t u).mp beta
    refine ⟨m,d,w,(firing m d w).mpr (fun f mem => ?_)⟩
    rcases List.mem_append.mp mem with named | arc
    · exact reads _ named
    · exact (presentCore_stagePorts_iff.mpr spine) _ arc

theorem issues (n : HOLNativeInference.State) (gs : Array Id)
    (canon : HOLNativePhysicalTrans.Canonical n.graph)
    (state : Snapshot n.graph gs (HOLNativeInference.view n) s (.beta root target origin) n.proofs.size)
    (fire : ∃ m d w, Fires s (rule n.graph.ops n.proofs.size root target origin m d w)) :
    HOLNativeInference.step gs n ⟨.beta root,[],origin⟩ =
      some (HOLNativeInference.publish n n.graph ⟨[],target,[]⟩ ⟨.beta root,[],origin⟩) := by
  obtain ⟨t,u,beta,spine⟩ := (fires_iff_beta state).mp fire
  simp [HOLNativeInference.step,HOLNativeInference.stepWith,HOLNativeInference.fireWith,
    HOLNativeInference.graphBinding,beta,staged_mkEq canon spine]

namespace Controls

def x := Name.global "x"
def y := Name.global "y"
def g : Graph := {
  types := #[.op 1 [],.op 0 [0,0],.op 0 [0,1]]
  terms := #[⟨.free x 0,0,0⟩,⟨.bound 0 0,0,1⟩,⟨.lam 0 1,1,0⟩,
    ⟨.app 2 0,0,0⟩,⟨.const 0 2,2,0⟩,⟨.app 4 3,1,0⟩,⟨.app 5 0,0,0⟩,
    ⟨.free y 0,0,0⟩,⟨.app 2 7,0,0⟩]
  named := #[⟨.var x 0,0⟩,⟨.abs x 0 0,2⟩,⟨.app 1 0,3⟩,⟨.var y 0,7⟩,⟨.app 1 3,8⟩] }

def origin : Origin := ("beta",0)
private theorem staged : Staged g 6 3 0 := by
  refine ⟨.op 1 [],⟨5,4,2,0,1,0,0,0,0,.app 2 0,.free x 0⟩,?_⟩
  simp [stagePorts,HOLNativePhysical.ports,HOLNativePhysical.present,g]

/-- (λx.x) x has a literal occurrence-consuming firing and an issued equality. -/
theorem matching_name_fires :
    ∃ (s : Store Fact), ∃ m d w, Fires s (rule g.ops 0 2 6 origin m d w) := by
  obtain ⟨s,hs⟩ := snapshot_exists g #[] #[] (.beta 2 6 origin) 0
  exact ⟨s,(fires_iff_beta hs).mpr ⟨3,0,by decide +kernel,staged⟩⟩

/-- Same type, different variable. Even supplying a resident candidate cannot
manufacture a firing of the primitive BETA rule. -/
theorem wrong_name_refused (candidate : Id) :
    ∃ (s : Store Fact), Snapshot g #[] (fun i => (#[] : Array Parts)[i]?) s (.beta 4 candidate origin) 0 ∧
      ¬ ∃ m d w, Fires s (rule g.ops 0 4 candidate origin m d w) := by
  obtain ⟨s,hs⟩ := snapshot_exists g #[] #[] (.beta 4 candidate origin) 0
  refine ⟨s,hs,fun alleged => ?_⟩
  obtain ⟨t,u,redex,_⟩ := (fires_iff_beta hs).mp alleged
  have wrong : betaNamed? g 4 = none := by decide +kernel
  simp [wrong] at redex
end Controls

#print axioms fires_iff_beta
#print axioms issues
end Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalBeta
