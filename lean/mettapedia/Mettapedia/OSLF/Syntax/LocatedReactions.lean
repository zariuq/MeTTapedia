module

public import Mettapedia.GSLT.Logic.GroundFunctorIPO
public import Mettapedia.OSLF.Syntax.LocatedPaths
public import Mettapedia.OSLF.Syntax.EquationTransport

/-!
# From a located firing to a least enabling context

At any ambient scope, interface arrows are classes of linear contexts
and values are classes of open terms. The agent label and the context
of the firing have different jobs. The former completes an agent. The
latter retains the surroundings of the redex when its result is inserted.

The identity-labelled transitions agree with the unlabelled reduction
whenever the source interface admits no proper retraction. This condition
is proved for all binding signatures with no equations. General bounds
are factored under the local relative pushout hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.GroundFunctor
open Mettapedia.GSLT.RelativePushout Mettapedia.GSLT.RedexRelativeCongruence

variable {S : Signature} {M : List (MetaArity S)} {E : List (EqAxiom S M)}
  {Γ : Ctx S} {a b c : S.Srt}

namespace LinearClass

abbrev interface (E : List (EqAxiom S M)) (Γ : Ctx S) (a : S.Srt) : Obj E Γ := ⟨a⟩

abbrev emptyFrame (E : List (EqAxiom S M)) (Γ : Ctx S) (a : S.Srt) : LinearClass E Γ a a :=
  ofContext E .hole

theorem plug_empty (x : TermQ E Γ a) : plug E (emptyFrame E Γ a) x = x := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk _) (inst_hole x)

def NoProperRetraction (E : List (EqAxiom S M)) (Γ : Ctx S) (a : S.Srt) : Prop :=
  ∀ {Y : Obj E Γ} (s : interface E Γ a ⟶ Y) (q : Y ⟶ interface E Γ a),
    s ≫ q = 𝟙 _ → q ≫ s = 𝟙 _

private theorem retract_raw (K : LinCtx S a Γ b) (L : LinCtx S b Γ a)
    (h : LinCtx.comp L K = .hole) : LinCtx.comp K L = .hole := by
  cases L with
  | hole =>
    rw [LinCtx.hole_comp] at h
    rw [LinCtx.comp_hole]
    exact h
  | op _ _ => cases h

theorem no_retraction_free (M : List (MetaArity S)) (Γ : Ctx S) (a : S.Srt) :
    NoProperRetraction ([] : List (EqAxiom S M)) Γ a := by
  let E : List (EqAxiom S M) := []
  intro Y s q h
  obtain ⟨K, rfl⟩ := representative E s
  obtain ⟨L, rfl⟩ := representative E q
  change comp E (ofContext E L) (ofContext E K) = ofContext E .hole at h
  rw [comp_ofContext, ofContext_eq_iff] at h
  have raw := LinCtx.toTerm_injective _ _ (eqClosure_empty_eq h)
  change comp E (ofContext E K) (ofContext E L) = ofContext E .hole
  rw [comp_ofContext, retract_raw K L raw]

abbrev agent (x : TermQ E Γ a) :=
  value (F := states E Γ) (x := interface E Γ a) x

abbrev frame (K : LinearClass E Γ a b) :=
  context (states E Γ) (x := interface E Γ a) (y := interface E Γ b) K

/-- Leastness is for this redex and this commuting square. -/
def Minimal (x : TermQ E Γ a) (redex : TermQ E Γ b)
    (K : LinearClass E Γ a c) (D : LinearClass E Γ b c)
    (w : plug E K x = plug E D redex) : Prop :=
  IsIdemPushout (agent x) (agent redex) (frame K) (frame D)
    (congrArg (fun z : TermQ E Γ c => agent z) w)

theorem minimal_empty (x : TermQ E Γ a) (redex : TermQ E Γ b)
    (D : LinearClass E Γ b a) (w : plug E (emptyFrame E Γ a) x = plug E D redex)
    (rigid : NoProperRetraction E Γ a) : Minimal x redex (emptyFrame E Γ a) D w :=
  identity_label_of_retractions (reflect_retraction rigid)
    (congrArg (fun z : TermQ E Γ a => agent z) w)

end LinearClass

namespace Presentation

open LinearClass

variable {P : Presentation S}

abbrev RootAt (P : Presentation S) (Γ : Ctx S) :=
  (i : Fin P.rules.length) × ContextualRootEvents.Instance (P.rules.get i).unpositioned Γ

def reactions (P : Presentation S) (Γ : Ctx S) (p : P.RootAt Γ) : Reaction (states P.eqs Γ) where
  interface := ⟨(P.rules.get p.1).sort⟩
  input := Quotient.mk _ p.2.source
  output := Quotient.mk _ p.2.target

def labelled (P : Presentation S) (x : TermQ P.eqs Γ a) (K : LinearClass P.eqs Γ a b)
    (y : TermQ P.eqs Γ b) : Prop :=
  ActIPO (Mettapedia.CategoryTheory.GroundFunctor.rules (P.reactions Γ)) (frame K) (agent x) (agent y)

theorem labelled_iff (P : Presentation S) (x : TermQ P.eqs Γ a)
    (K : LinearClass P.eqs Γ a b) (y : TermQ P.eqs Γ b) :
    P.labelled x K y ↔
      ∃ (p : P.RootAt Γ) (D : LinearClass P.eqs Γ (P.rules.get p.1).sort b)
        (w : LinearClass.plug P.eqs K x = LinearClass.plug P.eqs D (Quotient.mk _ p.2.source)),
        Minimal x (Quotient.mk _ p.2.source) K D w ∧
        LinearClass.plug P.eqs D (Quotient.mk _ p.2.target) = y := by
  refine (firing_iff (P.reactions Γ) (X := interface P.eqs Γ a)
    (Y := interface P.eqs Γ b) x K y).symm.trans ?_
  constructor
  · rintro ⟨e⟩
    exact ⟨e.index, e.frame, e.before, e.minimal, e.after⟩
  · rintro ⟨p, D, w, least, after⟩
    exact ⟨⟨p,D,w,least,after⟩⟩

/-- A closed contextual transition is a located step at the completed
source together with a proof of leastness for its actual root. -/
theorem labelled_iff_located (P : Presentation S) (x : P.State a)
    (K : LinearClass P.eqs [] a b) (y : P.State b) :
    P.labelled x K y ↔
      ∃ (i : Fin P.rules.length) (e : P.LocatedStep i (LinearClass.plug P.eqs K x) y),
        Minimal x (P.state e.root.source) K e.location e.before.symm := by
  rw [labelled_iff]
  constructor
  · rintro ⟨⟨i,p⟩, D, before, least, after⟩
    exact ⟨i, ⟨p,D,before.symm,after⟩, least⟩
  · rintro ⟨i,e,least⟩
    exact ⟨⟨i,e.root⟩, e.location, e.before.symm, least, e.after⟩

theorem identity_iff_steps (P : Presentation S) (x y : P.State a)
    (rigid : NoProperRetraction P.eqs [] a) :
    P.labelled x (emptyFrame P.eqs [] a) y ↔
      ∃ i : Fin P.rules.length, StepQ P.eqs (P.rules.get i) x y := by
  constructor
  · intro step
    obtain ⟨i,e,_⟩ := (P.labelled_iff_located _ _ _).mp step
    exact ⟨i, (locatedStep_iff i x y).mp (by rw [← plug_empty x]; exact ⟨e⟩)⟩
  · rintro ⟨i,step⟩
    obtain ⟨e⟩ := (locatedStep_iff i x y).mpr step
    apply (P.labelled_iff _ _ _).mpr
    have h := (plug_empty x).trans e.before.symm
    exact ⟨⟨i,e.root⟩, e.location, h, minimal_empty _ _ _ h rigid, e.after⟩

/-- A completed step can use an unnecessarily large environment. A
relative pushout for this bound removes precisely an outer context
which can be put back around both the enabling label and the result. -/
theorem factor_at_root (P : Presentation S) (x : TermQ P.eqs Γ a)
    (K : LinearClass P.eqs Γ a b) (p : P.RootAt Γ)
    (D : LinearClass P.eqs Γ (P.rules.get p.1).sort b)
    (w : LinearClass.plug P.eqs K x = LinearClass.plug P.eqs D (Quotient.mk _ p.2.source))
    (available : HasRelativePushouts (agent x) (agent (Quotient.mk _ p.2.source))) :
    ∃ (s : S.Srt) (L : LinearClass P.eqs Γ a s)
      (d : LinearClass P.eqs Γ (P.rules.get p.1).sort s)
      (outer : LinearClass P.eqs Γ s b),
      comp P.eqs outer L = K ∧ comp P.eqs outer d = D ∧
      (∃ h : LinearClass.plug P.eqs L x = LinearClass.plug P.eqs d (Quotient.mk _ p.2.source),
        Minimal x (Quotient.mk _ p.2.source) L d h) ∧
      P.labelled x L (LinearClass.plug P.eqs d (Quotient.mk _ p.2.target)) ∧
      LinearClass.plug P.eqs outer (LinearClass.plug P.eqs d (Quotient.mk _ p.2.target)) =
        LinearClass.plug P.eqs D (Quotient.mk _ p.2.target) := by
  have sq : agent x ≫ frame K = agent (Quotient.mk _ p.2.source) ≫ frame D :=
    congrArg (fun z : TermQ P.eqs Γ b => agent z) w
  obtain ⟨Z, l, d, g, left, right, least, ⟨e, _⟩, result⟩ :=
    factor (P.reactions Γ) p (X := interface P.eqs Γ a) (Y := interface P.eqs Γ b)
      x K D (available _ _ _ sq)
  exact ⟨Z.sort, l, d, g, left, right, least, (firing_iff _ _ _ _).mp ⟨e⟩, result⟩

end Presentation

end Mettapedia.OSLF.Binding
