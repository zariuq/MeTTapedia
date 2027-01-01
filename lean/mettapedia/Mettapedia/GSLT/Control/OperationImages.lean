module

public import Mettapedia.GSLT.Control.OperationAlphabet
public import Mettapedia.GSLT.Control.OperatorComposition

/-!
# Restricting an interpretation to a finite signature

Read the image of each constructor applied to distinct formal
arguments. Commutation with substitution guarantees that these images
are scoped at their declared arities. Their templates recover the action
at every open term of the signature. No bound on names or arities
outside that signature is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.SyntaxAction

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (substitute substitute_congr_of_isWellScopedAt substitute_id)
open OperatorTemplates (Rule Action term args build lookup slots compose OnConstructors)
open LanguageDef.WellSorted (HasType)

variable {f g : Pattern → Pattern} (a : SyntaxAction f) (b : SyntaxAction g)

theorem legal (c : String) (n : Nat) :
    (genericApplication c n).isWellScopedAt n := by
  rw [genericApplication,Pattern.isWellScopedAt,ScopedPattern.isWellScopedListAt_eq_true_iff]
  intro y m
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  exact decide_eq_true (List.mem_range.mp h)

def image (key : String × Nat) : Rule :=
  ⟨key.1,key.2,f (genericApplication key.1 key.2),a.scopedAt (legal _ _)⟩

def changes (f : Pattern → Pattern) (p : String × Nat) :=
  f (genericApplication p.1 p.2) != genericApplication p.1 p.2

def images (sig : Alphabet) : Action :=
  (sig.filter (changes f)).map a.image

theorem size (sig : Alphabet) : (a.images sig).length ≤ sig.length := by
  rw [images,List.length_map]
  exact List.length_filter_le _ _

theorem constructors (sig : Alphabet)
    (object : ∀ c n, (c,n) ∈ sig → f (genericApplication c n) ≠ genericApplication c n →
      ∃ name, c = Pattern.literalHead name) :
    OnConstructors (a.images sig) := by
  intro r mem
  obtain ⟨⟨c,n⟩,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨seen,changed⟩ := List.mem_filter.mp h
  exact object _ _ seen (bne_iff_ne.mp changed)

theorem probe {sig : Alphabet} {c : String} {n : Nat} (here : (c,n) ∈ sig) :
    term (a.images sig) (genericApplication c n) = f (genericApplication c n) := by
  let xs := (List.range n).map Pattern.bvar
  have bound : xs.length = n := by simp [xs]
  have argsAt : OperatorTemplates.arguments (a.images sig) xs = xs := by
    simp only [args,xs,List.map_map,Function.comp_def,term]
  change term (a.images sig) (.apply c xs) = _
  rw [term,argsAt,build,bound]
  cases h : lookup (a.images sig) c n with
  | none =>
    have fixed : f (genericApplication c n) = genericApplication c n := by
      by_contra changed
      have m : a.image (c,n) ∈ a.images sig :=
        List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨here,bne_iff_ne.mpr changed⟩,rfl⟩
      exact List.find?_eq_none.mp h _ m (by simp [image])
    exact fixed.symm
  | some r =>
    unfold lookup at h
    have yes := List.find?_some h
    have ok := Bool.and_eq_true_iff.mp yes
    obtain ⟨⟨key,k⟩,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    obtain ⟨keyEq,sizeEq⟩ := show key = c ∧ k = n from
      ⟨beq_iff_eq.mp ok.1,beq_iff_eq.mp ok.2⟩
    subst key k
    refine (substitute_congr_of_isWellScopedAt (first := slots xs) (second := Pattern.bvar)
      ?_ (a.scopedAt (legal c n))).trans (substitute_id _)
    intro i hi
    rw [slots,List.getElem?_eq_getElem (show i < xs.length by omega),Option.getD_some]
    simp [xs]

theorem realize {sig : Alphabet} {p : Pattern} (ok : Alphabet.admits sig p) :
    term (a.images sig) p = f p := by
  refine (Alphabet.equal_iff (templates _) a).mp ?_ _ ok
  exact List.all_eq_true.mpr (fun _ m => beq_iff_eq.mpr (a.probe m))

theorem at_type {l : Syntax.LanguageDef.Source} {F Γ p t} (ok : HasType l F Γ p t) :
    term (a.images (Alphabet.declared l)) p = f p :=
  a.realize (Alphabet.typed ok)

theorem extension {sig larger : Alphabet} (included : sig ⊆ larger)
    {p : Pattern} (ok : Alphabet.admits sig p) :
    term (a.images larger) p = term (a.images sig) p := by
  refine (Alphabet.equal_iff (templates _) (templates _)).mp ?_ _ ok
  exact List.all_eq_true.mpr fun _ m =>
    beq_iff_eq.mpr ((a.probe (included m)).trans (a.probe m).symm)

theorem composition {sig dst : Alphabet} (lands : Alphabet.accepts sig dst f)
    {p : Pattern} (ok : Alphabet.admits sig p) :
    term (compose (a.images sig) (b.images dst)) p = term ((a.comp b).images sig) p := by
  rw [OperatorTemplates.applied,a.realize ok,b.realize ((Alphabet.accepts_iff a).mp lands _ ok),
    (a.comp b).realize ok]
  rfl

#print axioms size
#print axioms constructors
#print axioms realize
#print axioms at_type
#print axioms extension
#print axioms composition

end Mettapedia.GSLT.Control.SyntaxAction
