module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsBound

/-!
# Finite receipts for hidden substitution domains

A receipt contains one type per explicit substitution, in preorder.
The checker reads the body before the supplied value. Other sorts
come from the expected type, a variable lookup or a grammar row.
Neither a new term representation nor a bound on type codes is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments.Domains

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted


mutual
def width : Pattern → Nat
  | .bvar _ | .fvar _ => 0
  | .apply _ xs | .collection _ xs _ => widths xs
  | .lambda _ body | .multiLambda _ _ body => width body
  | .subst body value => (width body + width value) + 1
termination_by structural x => x

def widths : List Pattern → Nat
  | [] => 0
  | x :: xs => width x + widths xs
termination_by structural xs => xs
end

variable (l : LanguageDef.Source) (F : FreeTypeContext)

mutual
def read (Γ : List TypeExpr) (x : Pattern) (t : TypeExpr) (ds : List TypeExpr) : Bool :=
  match x with
  | .bvar i => Γ[i]? == some t
  | .fvar v => F v == some t
  | .apply name xs =>
    l.terms.any fun r => r.label == name && t == .base r.category &&
      !(usesBareCollection? r) && arguments Γ xs r.params ds
  | .lambda _ body =>
    match t with
    | .arrow a b => read (a :: Γ) body b ds
    | _ => false
  | .multiLambda k _ body =>
    match t with
    | .arrow (.multiBinder a) b => read (List.replicate k a ++ Γ) body b ds
    | _ => false
  | .subst body value =>
    match ds with
    | [] => false
    | d :: rest =>
      read (d :: Γ) body t (rest.take (width body)) &&
      read Γ value d (rest.drop (width body))
  | .collection k xs _ =>
    let direct := match t with
      | .collection j a => j == k && elements Γ xs a ds
      | _ => false
    direct || l.terms.any fun r =>
      (bareCollectionElementType? r k t).any fun a => elements Γ xs a ds
termination_by structural x

def arguments (Γ : List TypeExpr) (xs : List Pattern) (ps : List TermParam)
    (ds : List TypeExpr) : Bool :=
  match xs,ps with
  | [],[] => true
  | x::xs,p::ps =>
    (parameterType? p).any fun t =>
      matchesParameterRepresentation? p x &&
      read Γ x t (ds.take (width x)) && arguments Γ xs ps (ds.drop (width x))
  | _,_ => false
termination_by structural xs

def elements (Γ : List TypeExpr) (xs : List Pattern) (t : TypeExpr)
    (ds : List TypeExpr) : Bool :=
  match xs with
  | [] => true
  | x :: xs =>
    read Γ x t (ds.take (width x)) && elements Γ xs t (ds.drop (width x))
termination_by structural xs
end

def accepts (Γ : List TypeExpr) (x : Pattern) (t : TypeExpr) (ds : List TypeExpr) :=
  ds.length == width x && read l F Γ x t ds

variable {l F}

mutual
theorem sound {Γ : List TypeExpr} {x : Pattern} {t : TypeExpr} {ds : List TypeExpr}
    (h : read l F Γ x t ds) : HasType l F Γ x t := by
  cases x with
  | bvar i => rw [read] at h;exact .bvar (beq_iff_eq.mp h)
  | fvar v => rw [read] at h;exact .fvar (beq_iff_eq.mp h)
  | apply op xs =>
    simp only [read,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨r,m,⟨⟨rfl,rfl⟩,ok⟩,children⟩ := h
    exact .constructor m (fun bare => by rw [(usesBareCollection?_eq_true_iff _).mpr bare] at ok;contradiction)
      (arguments_sound children)
  | lambda binder body =>
    cases t <;> simp only [read] at h <;> try contradiction
    exact .lambda (sound h)
  | multiLambda arity binders body =>
    cases t with
    | arrow a b =>
      cases a <;> simp only [read] at h <;> try contradiction
      exact .multiLambda (sound h)
    | _ => simp [read] at h
  | subst body value =>
    cases ds with
    | nil => simp [read] at h
    | cons d rest =>
      simp only [read,Bool.and_eq_true] at h
      exact .subst (sound h.1) (sound h.2)
  | collection k xs rest =>
    simp only [read,Bool.or_eq_true,List.any_eq_true,Option.any_eq_true] at h
    rcases h with direct | ⟨r,mem,a,key,checked⟩
    · split at direct
      · obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp direct
        obtain rfl := beq_iff_eq.mp eq
        exact .collection (elements_sound ok)
      · contradiction
    · obtain ⟨rfl,_,shape⟩ := (bareCollectionElementType?_eq_some_iff _ _ _ _).mp key
      exact .collectionConstructor mem shape (elements_sound checked)
termination_by structural x

theorem arguments_sound {Γ : List TypeExpr} {xs : List Pattern} {ps : List TermParam}
    {ds : List TypeExpr} (h : arguments l F Γ xs ps ds) : ArgumentsHaveTypes l F Γ xs ps := by
  cases xs <;> cases ps <;> simp only [arguments,Option.any_eq_true,Bool.and_eq_true,
    matchesParameterRepresentation?_eq_true_iff] at h <;> try contradiction
  · exact .nil
  · obtain ⟨t,slot,⟨repr,head⟩,tail⟩ := h
    exact .cons repr slot (sound head) (arguments_sound tail)
termination_by structural xs

theorem elements_sound {Γ : List TypeExpr} {xs : List Pattern} {t : TypeExpr}
    {ds : List TypeExpr} (h : elements l F Γ xs t ds) : ElementsHaveType l F Γ xs t := by
  cases xs with
  | nil => exact .nil _ _
  | cons x xs =>
    simp only [elements,Bool.and_eq_true] at h
    exact .cons (sound h.1) (elements_sound h.2)
termination_by structural xs
end

#print axioms sound

end Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments.Domains
