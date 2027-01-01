module

public import Mettapedia.GSLT.Compilation.Correctness.NominalHeadRules
public import Mettapedia.GSLT.Compilation.Correctness.OperatorActions
public import Mettapedia.GSLT.Core.OperationalPathColimits

/-!
# Checked maps that copy operands

Each source argument must appear at least once in its image. A selected
contraction can then be replayed at every copy, even beneath a binder
or after retaining a set occurrence. This gives a nonempty finite path
in the receiver. The endpoints and their conversions are arbitrary
open terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EquationClosure (Theory generate)
open ContextSubstitution (Assignment)
open Control (FrameSet FrameAction FramedAt)
open Control.OperatorTemplates (Action term build slots Vacant)
open Control.OperatorTemplates.Repetition (Admitted Places Cuts reindex)
open Structural.Table (unrestricted)
open IndexedOperational (PathTranslation)
open Relation (TransGen ReflTransGen)

namespace Copies

private theorem each {env : Engine.RelationEnv} {l : Syntax.LanguageDef.Source} {T : Theory}
    {σ τ : Assignment} (op : String)
    (same : ∀ i, (generate .schematic env l T).r (σ i) (τ i)) (js : List Nat)
    (pre : List Pattern) :
    (generate .schematic env l T).r (.apply op (pre ++ js.map σ))
      (.apply op (pre ++ js.map τ)) := by
  induction js generalizing pre with
  | nil => exact .refl _
  | cons i js ih =>
    have first := Expansion.under env l T (.apply op pre .hole (js.map σ)) (same i)
    refine .trans _ _ _ first ?_
    simpa only [List.append_assoc,List.singleton_append] using! ih (pre ++ [τ i])

theorem congruent {f : Action} (wiring : Admitted f) : Congruent f := by
  intro env l T x y c left right h
  let xs := left ++ x :: right
  have atX : xs[left.length]? = some x := by simp [xs]
  obtain ⟨op,js,_,form⟩ := reindex wiring c xs.length
  have eq : left ++ y :: right = xs.set left.length y := by
    unfold xs
    rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero]
  rw [form xs rfl,eq,form _ (by simp)]
  refine each op (σ := slots xs) (τ := slots (xs.set left.length y)) ?_ js []
  intro j
  by_cases same : left.length = j
  · subst j
    simp only [slots,atX,List.getElem?_set_self (Control.lt_of_getElem? atX),Option.getD_some]
    exact h
  · rw [slots,slots,List.getElem?_set_ne same]

end Copies

structure Copies (A B : Stage) (f : Specification) : Prop where
  wiring : Admitted f.images
  places : Places B.places
  names : B.places.Equivariant
  groups : Cuts f.images A.places B.places
  rules : reads f.images f.positions A.definition B.definition
  equations : laws f.images f.equations A.definition B.definition
  algebras : Carriers f.images A.definition B.definition

namespace Specification

variable (f : Specification)

def verifyCopies (l k : Syntax.LanguageDef.Source) :=
  f.images.all Control.OperatorTemplates.Repetition.complete && f.groups l k &&
  reads f.images f.positions l k && laws f.images f.equations l k && NoAlgebras l

def inspectCopies (A B : Stage) :
    Option {p : Specification // Copies (unrestricted A) (unrestricted B) p} :=
  if ok : f.verifyCopies A.definition B.definition then
    some ⟨f,by
      simp only [verifyCopies,Bool.and_eq_true] at ok
      exact ⟨ok.1.1.1.1,⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,
        f.cuts _ _ ok.1.1.1.2,ok.1.1.2,ok.1.2,noCarriers ok.2⟩⟩
  else none

end Specification

namespace Copies

variable {A B : Stage} {f : Specification} {x y : Pattern} (h : Copies A B f)

private theorem step {n : Nat}
    (p : Control.OperatorTemplates.Repetition.Move B.places (enabled B.definition) n x y) :
    B.source.Step x y := by
  obtain ⟨_,_,a,hit⟩ := p
  have carried := (FrameAction.ident B.places).addressed
    (A := enabled B.definition) (B := B.root) (fun _ _ ok => by
      simpa only [LanguageDef.mapPattern_id] using! toRoot B ok) hit
  rw [LanguageDef.mapPattern_id,LanguageDef.mapPattern_id] at carried
  exact (B.source_step x y).mpr ⟨x,y,B.source.equations.iseqv.refl _,⟨a,carried⟩,
    B.source.equations.iseqv.refl _⟩

private theorem attach {a b : Pattern} (first : B.source.Equiv x a)
    (run : TransGen B.source.Step a b) (last : B.source.Equiv b y) :
    TransGen B.source.Step x y := by
  obtain ⟨u,⟨event,t,r,before,atPlace,after⟩,rest⟩ := TransGen.head'_iff.mp run
  have head : B.source.Step x u :=
    ⟨event,t,r,B.source.equations.iseqv.trans first before,atPlace,after⟩
  obtain ⟨v,start,⟨site,s,q,pre,actual,post⟩⟩ := TransGen.tail'_iff.mp (TransGen.head' head rest)
  exact TransGen.tail' start ⟨site,s,q,pre,actual,B.source.equations.iseqv.trans post last⟩

include h

theorem equiv (eq : A.source.Equiv x y) : B.source.Equiv (f.image x) (f.image y) :=
  conversion (congruent h.wiring) h.equations h.algebras eq

theorem path (p : A.source.Step x y) :
    TransGen B.source.Step (f.image x) (f.image y) := by
  obtain ⟨a,b,pre,⟨_,hit⟩,post⟩ := (A.source_step _ _).mp p
  have trace := Control.OperatorTemplates.Repetition.copy h.wiring h.places h.groups
    (.inr ⟨h.names,supported B.definition⟩) (fun _ _ yes => moved h.rules yes) hit
    (Vacant.zero a) (Vacant.zero b)
  exact attach (h.equiv pre) (TransGen.mono (fun _ _ => step) _ _ trace) (h.equiv post)

theorem issued (p : A.execution.Step x y) :
    TransGen B.execution.Step (f.image x) (f.image y) :=
  TransGen.mono (fun _ _ => (B.fires_iff _ _).mpr) _ _ (h.path ((A.fires_iff _ _).mp p))

omit h in
theorem toClosure {S : GSLT} {a b : S.Term} (p : TransGen S.Step a b) :
    S.closure.Step a b := by
  refine ⟨b,?_,S.equations.iseqv.refl _⟩
  have path := p.to_reflTransGen
  clear p
  induction path using ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | head edge _ ih => exact .step edge ih

def source : PathTranslation A.source B.source :=
  ⟨f.image,h.equiv,fun p => toClosure (h.path p)⟩

def emitted : PathTranslation A.execution B.execution :=
  ⟨f.image,fun p => (B.converts _ _).mpr (h.equiv ((A.converts _ _).mp p)),
    fun p => toClosure (h.issued p)⟩

#print axioms path
#print axioms emitted

end Copies
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
