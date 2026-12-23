module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Step

/-!
# Recovering the exact step

The source of the translation is a bag of rules of the existing calculus
over arbitrary substitution frames. Each site becomes one two-premise
body. Opening and selecting bind a firing. The next premise checks its
information and computes the products. The final resource check is shared
with all other bodies.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Exact

open Interface (Frames)
section General
universe uObj uExt uSite
variable {Obj : Type uObj} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O Q : Type} [DecidableEq O] [One Q] (X : Frames Tm Hom)
  {E : Extensions.{uObj,0,uExt} Hom} {P : Program.{uObj,0,uSite} Tm}

/-- A record of every equation contributed by this occurrence. -/
def delta (s : State Tm O) (f : Firing O E P s.frame) : Change Tm Hom O Q s.frame :=
  let r := f.opened X
  let facts := f.matching X s r.take f.selection.taken ++
    f.matching X s r.read f.selection.read ++ r.tell
  ⟨E.target f.ext,E.weaken f.ext,f.selection,facts.map fun e => (e,1),r.produce,[]⟩

theorem publish_delta (s : Snapshot Tm O Q) (f : Firing O E P s.frame) :
    (publish X s (delta X s.erase f)).erase = f.result X s.erase := by
  have info := erase_facts X s (delta X s.erase f)
  have keq : (publish X s (delta X s.erase f)).erase.knowledge = f.information X s.erase := by
    rw [info]
    simp [delta,Firing.information,List.map_map,Function.comp_def]
    rfl
  exact congrArg (fun k => State.mk (E.target f.ext) k (f.result X s.erase).present
    (f.result X s.erase).label) keq

end General

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O Q : Type} [DecidableEq O] [One Q] (X : Frames Tm Hom)
  {E : Extensions.{0,0,0} Hom} {P : Program.{0,0,0} Tm}

inductive Op (O Q : Type) (E : Extensions.{0,0,0} Hom)
    (P : Program.{0,0,0} Tm) (a : Obj) : Type → Type → Type 1
  | select (i : P.Site) : Op O Q E P a PUnit (Firing O E P a)
  | check : Op O Q E P a (Firing O E P a) (Change Tm Hom O Q a)

def code (a : Obj) (i : P.Site) :
    Body (Op O Q E P a) (PUnit × PUnit) (Change Tm Hom O Q a) :=
  .bind (.select i) .unit <| .bind .check (.snd .here) <| .ret (.snd .here)

def interpret (s : Snapshot Tm O Q) : Meaning (Op O Q E P s.frame) := fun op =>
  match op with
  | .select i => fun _ f => f.site = i
  | .check => fun f c => c = delta X s.erase f ∧ f.Shapes X s.erase ∧
        X.Solvable (f.information X s.erase) ∧
        X.Entails (f.information X s.erase) (fun _ σ => f.Holds X s.erase σ)

def compile (O Q : Type) [One Q] (E : Extensions.{0,0,0} Hom)
    (P : Program.{0,0,0} Tm) : Language (Op O Q E P) Tm Hom O Q PUnit where
  Site _ := ULift.{1} P.Site
  lookup s i := ⟨PUnit,PUnit.unit,code s.frame i.down,1⟩
  meaning s := interpret X s

variable (s : Snapshot Tm O Q)

omit [DecidableEq O] in
theorem checked (i : P.Site) (p : Change Tm Hom O Q s.frame) :
    (code (O := O) (Q := Q) (E := E) (P := P) s.frame i).Yields
        (interpret X s) (PUnit.unit,PUnit.unit) p ↔
      ∃ f : Firing O E P s.frame, f.site = i ∧ p = delta X s.erase f ∧
        f.Shapes X s.erase ∧ X.Solvable (f.information X s.erase) ∧
        X.Entails (f.information X s.erase) (fun _ σ => f.Holds X s.erase σ) := by
  simp [code,Body.Yields,Expr.get,interpret]


theorem correspondence (E : Extensions.{0,0,0} Hom) (P : Program.{0,0,0} Tm) (t : State Tm O) :
    (∃ u, ((compile X O Q E P).execution X).Moves s u ∧ u.erase = t) ↔
      ∃ f : Firing O E P s.frame, f.Admits X s.erase ∧ f.result X s.erase = t := by
  constructor
  · rintro ⟨u,move,rfl⟩
    obtain ⟨⟨i⟩,⟨⟩,p,y,ok,rfl⟩ := (moves ..).mp move
    obtain ⟨f,_,rfl,sh,sol,guards⟩ := (checked X s i _).mp y
    exact ⟨f,⟨sh,Change.resources s ok,sol,guards⟩,(publish_delta X s f).symm⟩
  · rintro ⟨f,⟨sh,en,sol,guards⟩,rfl⟩
    refine ⟨_,(moves ..).mpr ?_,publish_delta X s f⟩
    exact ⟨⟨f.site⟩,PUnit.unit,_,(checked X s f.site _).mpr ⟨f,rfl,rfl,sh,sol,guards⟩,
      ⟨sh.2.1,sh.2.2.1,by simpa [delta,Firing.opened,RuleInstance.map] using sh.2.2.2.2.2.1.symm,
        en.taken_subset,en.kept_subset,en.apart,en.fresh,by intro q h; exact (List.not_mem_nil h).elim⟩,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Exact
