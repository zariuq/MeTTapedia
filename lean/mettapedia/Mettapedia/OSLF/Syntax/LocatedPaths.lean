module

public import Mettapedia.OSLF.Syntax.QuotientContextCategory

/-!
# Labelled experiments as paths of located firings

Each edge retains an authored rule index, a full root assignment and a
class of linear contexts. A finite experiment is accepted exactly when
one such path reaches the postcondition. The observation policy may be
any family of atoms invariant under the equations.

Enclosing a whole experiment in a further linear context transports
every residual and leaves the sequence of root assignments unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Presentation

open Mettapedia.GSLT

variable {S : Signature} {a b c : S.Srt} {P : Presentation S}

abbrev Root (P : Presentation S) (i : Fin P.rules.length) :=
  ContextualRootEvents.Instance (P.rules.get i).unpositioned []

abbrev State (P : Presentation S) (s : S.Srt) := TermQ P.eqs [] s

def state (P : Presentation S) (t : Term S [] a) : State P a :=
  Quotient.mk _ t

/-- Only the linearity witness for the class is existential. The
assignment and the selected class are data of this occurrence. -/
structure LocatedStep (P : Presentation S) {a : S.Srt} (i : Fin P.rules.length)
    (x y : P.State a) where
  root : P.Root i
  location : LinearClass P.eqs [] (P.rules.get i).sort a
  before : LinearClass.plug P.eqs location (P.state root.source) = x
  after : LinearClass.plug P.eqs location (P.state root.target) = y

theorem locatedStep_iff (i : Fin P.rules.length) (x y : P.State a) :
    Nonempty (LocatedStep P i x y) ↔ StepQ P.eqs (P.rules.get i) x y := by
  induction x using Quotient.inductionOn with
  | _ t =>
    induction y using Quotient.inductionOn with
    | _ u =>
      rw [stepQ_mk, ContextualLocatedEvents.stepModE_iff_common_cut P.eqs]
      constructor
      · rintro ⟨e⟩
        exact ⟨e.root, e.location.val,
          (DeepPositions.listed_iff_represented _ _ _).mpr ⟨e.location.property, e.before⟩,
          (DeepPositions.listed_iff_represented _ _ _).mpr ⟨e.location.property, e.after⟩⟩
      · rintro ⟨p, K, left, right⟩
        obtain ⟨lin, hs⟩ := (DeepPositions.listed_iff_represented _ _ _).mp left
        obtain ⟨_, ht⟩ := (DeepPositions.listed_iff_represented _ _ _).mp right
        exact ⟨⟨p, ⟨K, lin⟩, hs, ht⟩⟩

theorem act_iff_located (i : Fin P.rules.length) (t u : Term S [] a) :
    P.actOf a i t u ↔ Nonempty (P.LocatedStep i (P.state t) (P.state u)) :=
  (locatedStep_iff i (P.state t) (P.state u)).symm

def LocatedStep.place {i : Fin P.rules.length} {x y : P.State a}
    (e : P.LocatedStep i x y) (K : LinearClass P.eqs [] a b) :
    P.LocatedStep i (LinearClass.plug P.eqs K x) (LinearClass.plug P.eqs K y) where
  root := e.root
  location := LinearClass.comp P.eqs K e.location
  before := by rw [LinearClass.plug_comp, e.before]
  after := by rw [LinearClass.plug_comp, e.after]

/-- Every residual is the source of the following occurrence, up to
the equations. The rule indices form an ordered word. -/
inductive LocatedPath (P : Presentation S) {a : S.Srt} :
    List (Fin P.rules.length) → P.State a → P.State a → Type where
  | nil (x : P.State a) : LocatedPath P [] x x
  | cons {i : Fin P.rules.length} {w : List (Fin P.rules.length)}
      {x y z : P.State a} (edge : P.LocatedStep i x y)
      (rest : LocatedPath P w y z) : LocatedPath P (i :: w) x z

namespace LocatedPath

variable {u v w : List (Fin P.rules.length)} {x y z : P.State a}

def append : {v : List (Fin P.rules.length)} → {x y : P.State a} →
    P.LocatedPath v x y → P.LocatedPath w y z → P.LocatedPath (v ++ w) x z
  | _, _, _, .nil _, p => p
  | _, _, _, .cons e rest, p => .cons e (append rest p)

def place (K : LinearClass P.eqs [] a b) :
    {w : List (Fin P.rules.length)} → {x y : P.State a} → P.LocatedPath w x y →
    P.LocatedPath w (LinearClass.plug P.eqs K x) (LinearClass.plug P.eqs K y)
  | _, _, _, .nil _ => .nil _
  | _, _, _, .cons e rest => .cons (e.place K) (place K rest)

def roots : {w : List (Fin P.rules.length)} → {x y : P.State a} →
    P.LocatedPath w x y → List ((i : Fin P.rules.length) × P.Root i)
  | _, _, _, .nil _ => []
  | _, _, _, .cons e rest => ⟨_,e.root⟩ :: roots rest

theorem roots_labels (p : P.LocatedPath w x y) : p.roots.map Sigma.fst = w := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [roots, List.map_cons, ih]

theorem roots_place (p : P.LocatedPath w x y) (K : LinearClass P.eqs [] a b) :
    (p.place K).roots = p.roots := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [place, roots, LocatedStep.place, ih]

theorem roots_append (p : P.LocatedPath v x y) (q : P.LocatedPath w y z) :
    (p.append q).roots = p.roots ++ q.roots := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [append, roots, List.cons_append, ih]

theorem place_append (p : P.LocatedPath v x y) (q : P.LocatedPath w y z)
    (K : LinearClass P.eqs [] a b) :
    (p.append q).place K = (p.place K).append (q.place K) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [append, place, ih]

theorem nil_eq (p : P.LocatedPath [] x y) : x = y := by cases p; rfl

theorem cons_iff {i : Fin P.rules.length} :
    Nonempty (P.LocatedPath (i :: w) x z) ↔
      ∃ y, Nonempty (P.LocatedStep i x y) ∧ Nonempty (P.LocatedPath w y z) := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | cons e rest => exact ⟨_, ⟨e⟩, ⟨rest⟩⟩
  · rintro ⟨_, ⟨e⟩, ⟨rest⟩⟩
    exact ⟨.cons e rest⟩

end LocatedPath

universe u

variable {Atom : Type u} (observes : Atom → Term S [] a → Prop)
  (resp : ∀ i {t v}, EqClosure P.eqs t v → (observes i t ↔ observes i v))

/-- The semantics of a finite label word is the endpoint image of the
located paths at that word. No determinism or branching bound is needed. -/
theorem sat_after_iff_located (w : List (Fin P.rules.length))
    (φ : HennessyMilner.Formula Atom (Fin P.rules.length)) (t : Term S [] a) :
    (P.toHMSystem a Atom observes resp).sat (.after w φ) t ↔
      ∃ v, Nonempty (P.LocatedPath w (P.state t) (P.state v)) ∧
        (P.toHMSystem a Atom observes resp).sat φ v := by
  let H := P.toHMSystem a Atom observes resp
  induction w generalizing t with
  | nil =>
    constructor
    · exact fun h => ⟨t, ⟨.nil _⟩, h⟩
    · rintro ⟨v, ⟨p⟩, hv⟩
      exact (H.sat_resp φ (Quotient.exact p.nil_eq)).mpr hv
  | cons i w ih =>
    change (∃ u, P.actOf a i t u ∧ H.sat (.after w φ) u) ↔ _
    constructor
    · rintro ⟨u, step, post⟩
      obtain ⟨v, ⟨p⟩, final⟩ := (ih u).mp post
      obtain ⟨edge⟩ := (act_iff_located i t u).mp step
      exact ⟨v, ⟨.cons edge p⟩, final⟩
    · rintro ⟨v, path, final⟩
      obtain ⟨y, edge, rest⟩ := LocatedPath.cons_iff.mp path
      obtain ⟨u, rfl⟩ := Quotient.exists_rep y
      exact ⟨u, (act_iff_located i t u).mpr edge, (ih u).mpr ⟨v, rest, final⟩⟩

/-- A diamond can always be read as a generated possibility at a
linear cut, with the postcondition pulled through that very cut. -/
theorem sat_dia_iff_at_cut (i : Fin P.rules.length)
    (φ : HennessyMilner.Formula Atom (Fin P.rules.length)) (t : Term S [] a) :
    (P.toHMSystem a Atom observes resp).sat (.dia i φ) t ↔
      ∃ (K : LinCtx S (P.rules.get i).sort [] a) (x : Term S [] (P.rules.get i).sort),
        EqClosure P.eqs t (inst K.toTerm x) ∧
        Poss (P.rules.get i)
          (fun y => (P.toHMSystem a Atom observes resp).sat φ (inst K.toTerm y)) x := by
  let H := P.toHMSystem a Atom observes resp
  constructor
  · rintro ⟨u, ⟨t',u',l,⟨K,x,y,one,root,hl,hr⟩,r⟩, post⟩
    obtain ⟨L, rfl⟩ := LinCtx.exists_linCtx_of_holeCount K one
    subst t' u'
    exact ⟨L, x, l, y, root, (H.sat_resp φ r).mpr post⟩
  · rintro ⟨K,x,l,y,root,post⟩
    exact ⟨_, ⟨_, _, l, ⟨K.toTerm, x, y, K.holeCount_toTerm, root, rfl, rfl⟩, .refl _⟩, post⟩

/-- For the class-separating policy the enclosing cut can be dropped
for every formula precisely when each observed successor class has a
root witness at the original representative. -/
theorem root_adequacy_iff (P : Presentation S) (i : Fin P.rules.length) :
    (∀ (φ : HennessyMilner.Formula (Term S [] (P.rules.get i).sort) (Fin P.rules.length))
       (t : Term S [] (P.rules.get i).sort),
      (P.classSeparatingHMSystem _).sat (.dia i φ) t →
        Poss (P.rules.get i) (fun u => (P.classSeparatingHMSystem _).sat φ u) t) ↔
    (∀ (t u : Term S [] (P.rules.get i).sort), P.actOf _ i t u →
      ∃ v, RootStep (P.rules.get i) t v ∧ EqClosure P.eqs v u) := by
  constructor
  · intro adequate t u step
    exact adequate (.atom u) t ⟨u, step, EqClosure.refl _⟩
  · rintro complete φ t ⟨u, step, post⟩
    obtain ⟨v, root, eq⟩ := complete t u step
    exact ⟨v, root, ((P.classSeparatingHMSystem _).sat_resp φ eq).mpr post⟩

end Mettapedia.OSLF.Binding.Presentation
