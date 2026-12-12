module

public import Mettapedia.Logic.Relation.FibredConversion
public import Mettapedia.OSLF.Syntax.BindingSignature

/-!
# Simple sorts are the constant fibration

A GSLT signature with simple sorts is a second-order algebraic theory: each operator declares,
per argument, the sorts that argument binds and the sort it has (`OSLF.Binding.Signature`).
Its formation-indexed carrier is the term presheaf. An index is a context and a sort, and the
fibre over it holds the terms of that sort in that context (`Fibre`). No sort reads a term, so
the fibration is constant along terms: every congruence is a typed frame, and none is a law.

A typed frame is one operator layer with one argument left open (`Layer`). Binders stay native:
the hole of an argument that binds `bs` lies in the context `bs ++ Γ`, so a frame below a binder
plugs a term of the extended context, with no index arithmetic.

With the instances of the equations as its laws, the fibred conversion at each sort is exactly
the equational theory the equations generate (`conversion_iff_eqClosure`). With no equations it
is equality (`conversion_nil_iff`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.SimpleSorts

open Mettapedia.OSLF.Binding
open Mettapedia.Logic.Relation.Fibred

variable {S : Signature}

/-- An index of the term presheaf: a context and a sort. -/
abbrev Index (S : Signature) : Type := Ctx S × S.Srt

/-- The fibre over an index: the terms of that sort in that context. -/
abbrev Fibre (S : Signature) (i : Index S) : Type := Term S i.1 i.2

/-- **The arguments of an operator with one left open.** The hole has the sort of its argument,
in the context that the argument's binders extend. -/
inductive ArgsHole (S : Signature) : List (List S.Srt × S.Srt) → Ctx S → Index S → Type
  | here {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} :
      Args S as Γ → ArgsHole S ((bs, s) :: as) Γ (bs ++ Γ, s)
  | there {b : List S.Srt × S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {i : Index S} : Term S (b.1 ++ Γ) b.2 → ArgsHole S as Γ i → ArgsHole S (b :: as) Γ i

/-- Fill the open argument. -/
def ArgsHole.plug : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → {i : Index S} →
    ArgsHole S as Γ i → Term S i.1 i.2 → Args S as Γ
  | _, _, _, .here rest, t => .cons t rest
  | _, _, _, .there head tail, t => .cons head (tail.plug t)

/-- **A one-layer frame**: an operator of the result sort, with every argument given but one. -/
structure Layer (S : Signature) (i j : Index S) where
  op : S.Op j.2
  hole : ArgsHole S (S.arity op) j.1 i

/-- The typed frames of a binding signature: its one-layer frames. -/
def layers (S : Signature) : TypedFrames.{0, 0, 0} (Fibre S) where
  Frame := Layer S
  plug f t := .op f.op (f.hole.plug t)

variable {M : List (MetaArity S)}

/-- The instances of the equations, at each sort. They read no conversion. -/
def axiomLaws (E : List (EqAxiom S M)) : SortedRel (Fibre S) :=
  fun i t u => AxInstance E (Γ := i.1) (s := i.2) t u

/-- **The fibred declaration of a presentation with simple sorts**: its one-layer frames, and
the instances of its equations. -/
def declaration (E : List (EqAxiom S M)) : Declaration.{0, 0, 0} (Fibre S) where
  frames := layers S
  laws := OrderHom.const _ (axiomLaws E)

/-- Pointwise relation of two argument lists, each argument at its own context and sort. -/
inductive ArgsRel (R : SortedRel (Fibre S)) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → Args S as Γ → Prop
  | nil {Γ : Ctx S} : ArgsRel R (Args.nil (S := S) (Γ := Γ)) Args.nil
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {h h' : Term S (bs ++ Γ) s} {t t' : Args S as Γ} :
      R (bs ++ Γ, s) h h' → ArgsRel R t t' → ArgsRel R (.cons h t) (.cons h' t')

variable (E : List (EqAxiom S M))

/-- **Congruence through the open arguments, one at a time.** If every one-layer change below
`wrap` preserves the conversion, pointwise converted arguments give converted results. -/
theorem args_chain {j : Index S} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {x y : Args S as Γ},
      ArgsRel (Conversion (declaration E)) x y →
      ∀ (wrap : Args S as Γ → Term S j.1 j.2),
        (∀ {i : Index S} (h : ArgsHole S as Γ i) {a b : Term S i.1 i.2},
          Conversion (declaration E) i a b →
            Conversion (declaration E) j (wrap (h.plug a)) (wrap (h.plug b))) →
        Conversion (declaration E) j (wrap x) (wrap y)
  | _, _, _, _, .nil, _, _ => refl _
  | _, _, _, _, .cons (t := t) (h' := h') head tail, wrap, step =>
      trans (step (.here t) head)
        (args_chain tail (fun rest => wrap (.cons h' rest))
          (fun hole _ _ related => step (.there h' hole) related))

mutual
/-- The equational theory lies inside the fibred conversion. -/
theorem of_eqClosure : ∀ {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s},
    EqClosure E t u → Conversion (declaration E) (Γ, s) t u
  | _, _, _, _, .ax i body ambient ordinary =>
      contains (D := declaration E) (show axiomLaws E _ _ _ from
        ⟨i, rfl, _, body, ambient, ordinary, rfl, rfl⟩)
  | Γ, s, _, _, .refl t => refl (D := declaration E) (i := (Γ, s)) t
  | _, _, _, _, .symm h => symm (of_eqClosure h)
  | _, _, _, _, .trans h h' => trans (of_eqClosure h) (of_eqClosure h')
  | Γ, s, _, _, .cong o h =>
      args_chain E (j := (Γ, s)) (of_eqArgs h) (fun args => Term.op o args)
        (fun hole _ _ related => frame (D := declaration E) (j := (Γ, s)) ⟨o, hole⟩ related)

/-- The pointwise form, for argument lists. -/
theorem of_eqArgs : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {x y : Args S as Γ},
    EqArgs E x y → ArgsRel (Conversion (declaration E)) x y
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons head tail => .cons (of_eqClosure head) (of_eqArgs tail)
end

/-- Plugging equated terms into one open argument gives equated argument lists. -/
theorem eqArgs_plug {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {i : Index S}
    (h : ArgsHole S as Γ i) {a b : Term S i.1 i.2} (equated : EqClosure E a b) :
    EqArgs E (h.plug a) (h.plug b) := by
  induction h with
  | here rest => exact .cons equated (eqArgs_refl rest)
  | there head _ ih => exact .cons (.refl head) (ih equated)

/-- **Simple sorts are the constant fibration**: the fibred conversion of a presentation with
simple sorts, at each context and sort, is the equational theory of its equations. -/
theorem conversion_iff_eqClosure {Γ : Ctx S} {s : S.Srt} (t u : Term S Γ s) :
    Conversion (declaration E) (Γ, s) t u ↔ EqClosure E t u := by
  constructor
  · intro related
    exact least (D := declaration E) (R := fun _ a b => EqClosure E a b)
      (fun a => .refl a) (fun r => .symm r) (fun r r' => .trans r r')
      (fun holds => eqvGen_axInstance_le_eqClosure E (.rel _ _ holds))
      (fun f _ _ r => .cong f.op (eqArgs_plug E f.hole r)) related
  · exact of_eqClosure E

/-- **With no equations the fibred conversion is equality.** -/
theorem conversion_nil_iff {Γ : Ctx S} {s : S.Srt} (t u : Term S Γ s) :
    Conversion (declaration ([] : List (EqAxiom S M))) (Γ, s) t u ↔ t = u := by
  constructor
  · intro related
    exact least (D := declaration ([] : List (EqAxiom S M))) (R := fun _ a b => a = b)
      (fun _ => rfl) (fun r => r.symm) (fun r r' => r.trans r')
      (fun holds => holds.elim fun i _ => i.elim0)
      (fun f _ _ r => by rw [r]) related
  · rintro rfl
    exact refl (D := declaration ([] : List (EqAxiom S M))) (i := (Γ, s)) t

/-! ## Examples: congruence below a binder -/

namespace Example

/-- One sort. -/
inductive Srt
  | term
  deriving DecidableEq

/-- Two constants and an abstraction, whose one argument binds one variable. -/
inductive Op : Srt → Type
  | c : Op .term
  | d : Op .term
  | lam : Op .term

/-- The signature. -/
abbrev sig : Signature where
  Srt := Srt
  Op := Op
  arity := fun {_} o => match o with
    | .c => []
    | .d => []
    | .lam => [([Srt.term], Srt.term)]

/-- The constant `c`, in any context. -/
def cT {Γ : Ctx sig} : Term sig Γ Srt.term := .op (S := sig) Op.c .nil

/-- The constant `d`, in any context. -/
def dT {Γ : Ctx sig} : Term sig Γ Srt.term := .op (S := sig) Op.d .nil

/-- An abstraction over a body in the extended context. -/
def lamT {Γ : Ctx sig} (body : Term sig (Srt.term :: Γ) Srt.term) : Term sig Γ Srt.term :=
  .op (S := sig) Op.lam (.cons body .nil : Args sig [([Srt.term], Srt.term)] Γ)

/-- The one equation `c = d`, in the empty context. -/
def cd : EqAxiom sig [] where
  ctx := []
  sort := Srt.term
  lhs := .op (S := withMetas sig []) (.inl Op.c) .nil
  rhs := .op (S := withMetas sig []) (.inl Op.d) .nil

/-- The frame below the binder: its hole is a term of the context the binder extends. -/
def underLam (Γ : Ctx sig) : Layer sig (Srt.term :: Γ, Srt.term) (Γ, Srt.term) :=
  ⟨Op.lam, (.here .nil : ArgsHole sig [([Srt.term], Srt.term)] Γ (Srt.term :: Γ, Srt.term))⟩

/-- Positive: the equation holds below the binder, through the typed frame there. -/
theorem lam_c_lam_d :
    Conversion (declaration [cd]) ([], Srt.term) (lamT cT) (lamT dT) := by
  have atBody : Conversion (declaration [cd]) ([Srt.term], Srt.term) cT dT :=
    contains (D := declaration [cd]) (show axiomLaws [cd] _ _ _ from
      ⟨⟨0, by decide⟩, rfl, [], fun i => i.elim0, fun _ v => (nomatch v),
        fun _ v => (nomatch v), rfl, rfl⟩)
  exact frame (D := declaration [cd]) (underLam []) atBody

/-- Negative: without the equation, the two abstractions are not converted. -/
theorem not_lam_c_lam_d :
    ¬ Conversion (declaration ([] : List (EqAxiom sig []))) ([], Srt.term) (lamT cT) (lamT dT) := by
  intro related
  have same := (conversion_nil_iff (lamT cT) (lamT dT)).mp related
  injection same with _ _ _ sameArgs
  injection sameArgs with _ _ _ _ sameBody
  injection sameBody with _ _ sameOp
  cases sameOp

end Example

/-! ## Axiom audit -/

#print axioms conversion_iff_eqClosure
#print axioms conversion_nil_iff
#print axioms Example.lam_c_lam_d
#print axioms Example.not_lam_c_lam_d

end Mettapedia.GSLT.LanguageDef.FormationFibred.SimpleSorts
