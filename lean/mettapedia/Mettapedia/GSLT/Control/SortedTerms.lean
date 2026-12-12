module

public import Mettapedia.GSLT.Control.EvaluationDeclarations

/-!
# Sorted terms

A sorted signature over a term structure lists each sort's constructors and each constructor's argument sorts. A
conforming term of a sort is a constructor of the sort applied to conforming arguments, or, at a sort without
constructors, a leaf. Evaluation declarations and dispatch groups read terms through this one notion.

`Conforms` is the first-order shape of well-sortedness. At the term structure of MeTTaIL patterns
(`TermView.ofPattern`), where applications are constructors and binders, collections and variables are leaves, it is
the first-order projection of the well-sortedness of closed terms of a language: a leaf conforms only at an opaque sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

/-- **A sorted signature** over a term structure: each sort's constructors, listed once each, and each constructor's
argument sorts. A sort without constructors is opaque. -/
structure SortedSignature (V : TermView) where
  Sorts : Type
  constructors : Sorts → List V.Con
  arguments : V.Con → List Sorts
  nodup : ∀ s, (constructors s).Nodup

variable {V : TermView} (sig : SortedSignature V)

mutual
/-- **Conforming terms** of a sort: a constructor of the sort applied to conforming arguments, as many as it takes. A
sort without constructors is opaque: its terms are leaves of the term structure, which dispatch only binds and asks
about. -/
inductive Conforms : sig.Sorts → V.Term → Prop
  | mk {s : sig.Sorts} {t : V.Term} {c : V.Con} {ts : List V.Term} : V.view t = some (c, ts) →
      c ∈ sig.constructors s → ConformsArgs (sig.arguments c) ts → Conforms s t
  | unshaped {s : sig.Sorts} {t : V.Term} : sig.constructors s = [] → V.view t = none → Conforms s t

/-- Conforming terms of a list of sorts, position by position. -/
inductive ConformsArgs : List sig.Sorts → List V.Term → Prop
  | nil : ConformsArgs [] []
  | cons {s : sig.Sorts} {ss : List sig.Sorts} {t : V.Term} {ts : List V.Term} : Conforms s t → ConformsArgs ss ts →
      ConformsArgs (s :: ss) (t :: ts)
end

variable {sig}

theorem ConformsArgs.length : ∀ {ss : List sig.Sorts} {ts : List V.Term}, ConformsArgs sig ss ts →
    ss.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, conforms => by cases conforms
  | _ :: _, [], conforms => by cases conforms
  | _ :: _, _ :: _, conforms => by
      cases conforms with
      | cons _ rest => simp [ConformsArgs.length rest]

/-- **The value view of a signature**: each sort keeps the constructors an evaluation declaration declares values. A
judgment sort holds questions and answers; its answers are its values, so this is also the answer view of a judgment
sort. Dispatch complements answers in it, and refocusing returns its terms. -/
abbrev SortedSignature.values [DecidableEq V.Con] (sig : SortedSignature V) (d : Declaration V) : SortedSignature V where
  Sorts := sig.Sorts
  constructors s := (sig.constructors s).filter fun c => decide (c ∈ d.values)
  arguments := sig.arguments
  nodup s := (sig.nodup s).filter _

/-- **Inhabited sorts**: every sort has a conforming term. -/
def SortedSignature.Inhabited (sig : SortedSignature V) : Prop := ∀ s : sig.Sorts, ∃ t, Conforms sig s t

end Mettapedia.GSLT.Control
