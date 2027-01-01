module

public import Mettapedia.GSLT.Control.OperationSupport

/-!
# Expressions over a varying signature

Undeclared raw symbols can appear in the middle of a sequence of
maps. Consequently equality on all raw terms is stronger than
equality of arrows on their source syntax. Here the source fixes its
own constructor and arity pairs. The open variables, abstraction
operators, explicit substitutions and collections remain primitive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment lift substitute substituteList_eq_map)
open Substitution (liftBVars liftBVarsList_eq_map)
open OperatorTemplates (slots)
open LanguageDef.WellSorted

abbrev Alphabet := List (String × Nat)

namespace Alphabet

def declared (l : Syntax.LanguageDef.Source) : Alphabet := l.terms.map fun g => (g.label,g.params.length)

variable (sig : Alphabet)

mutual
def admits : Pattern → Bool
  | .fvar _ | .bvar _ => true
  | .apply op xs => sig.contains (op,xs.length) && fields xs
  | .lambda _ t | .multiLambda _ _ t => admits t
  | .subst x y => admits x && admits y
  | .collection _ xs _ => fields xs
termination_by structural x => x

def fields : List Pattern → Bool
  | [] => true
  | x :: xs => admits x && fields xs
termination_by structural xs => xs
end

abbrev Expression (alphabet : Alphabet) := {x : Pattern // admits alphabet x}

theorem fields_iff (xs : List Pattern) : fields sig xs ↔ ∀ x ∈ xs, admits sig x := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih => simp only [fields,Bool.and_eq_true,ih,List.forall_mem_cons]

theorem fields_map (xs : List Pattern) (p : Pattern → Pattern) :
    fields sig (xs.map p) ↔ ∀ x ∈ xs, admits sig (p x) := by
  rw [fields_iff]
  simp

theorem formal {c : String} {n : Nat} (present : (c,n) ∈ sig) :
    admits sig (genericApplication c n) := by
  rw [genericApplication,admits,Bool.and_eq_true,List.length_map,List.length_range,
    List.contains_iff_mem,fields_iff]
  refine ⟨present,?_⟩
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

variable {sig} {dst : Alphabet}

theorem shifted {x : Pattern} (yes : admits sig x) (c n : Nat) :
    admits sig (liftBVars c n x) := by
  induction x using Pattern.inductionOn generalizing c with
  | hfvar => rfl
  | hbvar => rw [liftBVars];split <;> rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih yes _
  | hsubst _ _ left right =>
    exact Bool.and_eq_true_iff.mpr ⟨left (Bool.and_eq_true_iff.mp yes).1 _,right (Bool.and_eq_true_iff.mp yes).2 _⟩
  | happly op xs ih =>
    rw [admits,Bool.and_eq_true] at yes
    rw [liftBVars,admits,liftBVarsList_eq_map,List.length_map,Bool.and_eq_true,fields_map]
    exact ⟨yes.1,fun p m => ih p m ((fields_iff ..).mp yes.2 p m) _⟩
  | hcollection k xs tail ih =>
    rw [liftBVars,admits,liftBVarsList_eq_map,fields_map]
    exact fun p m => ih p m ((fields_iff ..).mp yes p m) _

theorem moved {σ : Assignment} (uses : ∀ i, admits sig (σ i)) (n i : Nat) : admits sig (lift n σ i) := by
  rw [lift]
  split
  · rfl
  · exact shifted (uses _) 0 _

theorem closed {x : Pattern} (yes : admits sig x) {σ : Assignment} (uses : ∀ i, admits sig (σ i)) :
    admits sig (substitute σ x) := by
  induction x using Pattern.inductionOn generalizing σ with
  | hfvar => rfl
  | hbvar => exact uses _
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih yes (moved uses _)
  | hsubst _ _ left right =>
    exact Bool.and_eq_true_iff.mpr ⟨left (Bool.and_eq_true_iff.mp yes).1 (moved uses _),right (Bool.and_eq_true_iff.mp yes).2 uses⟩
  | happly op xs ih =>
    rw [admits,Bool.and_eq_true] at yes
    rw [substitute,admits,substituteList_eq_map,List.length_map,Bool.and_eq_true,fields_map]
    exact ⟨yes.1,fun p m => ih p m ((fields_iff ..).mp yes.2 p m) uses⟩
  | hcollection k xs tail ih =>
    rw [substitute,admits,substituteList_eq_map,fields_map]
    exact fun p m => ih p m ((fields_iff ..).mp yes p m) uses

def accepts (sig dst : Alphabet) (f : Pattern → Pattern) :=
  sig.all fun p => admits dst (f (genericApplication p.1 p.2))

def equal (sig : Alphabet) (f g : Pattern → Pattern) :=
  sig.all fun p => f (genericApplication p.1 p.2) == g (genericApplication p.1 p.2)

variable {f g : Pattern → Pattern}

theorem accepts_iff (a : SyntaxAction f) :
    accepts sig dst f ↔ ∀ x, admits sig x → admits dst (f x) := by
  constructor
  · intro test x yes
    induction x using Pattern.inductionOn with
    | hfvar => rw [a.variableAt];rfl
    | hbvar => rw [a.indexAt];rfl
    | hlambda _ _ ih => rw [a.lambdaAt]; exact ih yes
    | hmultiLambda _ _ _ ih => rw [a.groupAt]; exact ih yes
    | hsubst _ _ left right =>
      rw [a.explicitAt]
      exact Bool.and_eq_true_iff.mpr ⟨left (Bool.and_eq_true_iff.mp yes).1,
        right (Bool.and_eq_true_iff.mp yes).2⟩
    | happly op xs ih =>
      rw [admits,Bool.and_eq_true,List.contains_iff_mem,fields_iff] at yes
      rw [← SyntaxAction.instantiate op xs,a.substituteAt]
      apply closed (List.all_eq_true.mp test _ yes.1)
      intro i
      rw [Function.comp_apply,slots]
      cases atI : xs[i]? with
      | none => rw [Option.getD_none,a.indexAt];rfl
      | some x =>
        have m := List.mem_of_getElem? atI
        exact ih x m (yes.2 _ m)
    | hcollection k xs tail ih =>
      rw [a.collectionAt,admits,fields_map]
      exact fun p m => ih p m ((fields_iff ..).mp yes p m)
  · intro all
    exact List.all_eq_true.mpr (fun p m => all _ (formal _ m))

theorem equal_iff (a : SyntaxAction f) (b : SyntaxAction g) :
    equal sig f g ↔ ∀ x, admits sig x → f x = g x := by
  constructor
  · intro test x yes
    induction x using Pattern.inductionOn with
    | hfvar => rw [a.variableAt,b.variableAt]
    | hbvar => rw [a.indexAt,b.indexAt]
    | hlambda _ _ ih => rw [a.lambdaAt,b.lambdaAt,ih yes]
    | hmultiLambda _ _ _ ih => rw [a.groupAt,b.groupAt,ih yes]
    | hsubst _ _ left right =>
      rw [a.explicitAt,b.explicitAt,left (Bool.and_eq_true_iff.mp yes).1,
        right (Bool.and_eq_true_iff.mp yes).2]
    | hcollection k xs tail ih =>
      rw [a.collectionAt,b.collectionAt,List.map_congr_left (fun p m => ih p m ((fields_iff ..).mp yes p m))]
    | happly op xs ih =>
      rw [admits,Bool.and_eq_true,List.contains_iff_mem,fields_iff] at yes
      have actual : f ∘ slots xs = g ∘ slots xs := by
        funext i
        simp only [Function.comp_apply,slots]
        cases atI : xs[i]? with
        | none => exact (a.indexAt _).trans (b.indexAt _).symm
        | some x =>
          have m := List.mem_of_getElem? atI
          exact ih x m (yes.2 _ m)
      have same := beq_iff_eq.mp (List.all_eq_true.mp test _ yes.1)
      rw [← SyntaxAction.instantiate op xs,a.substituteAt,b.substituteAt,actual,same]
  · intro all
    exact List.all_eq_true.mpr (fun _ m => beq_iff_eq.mpr (all _ (formal _ m)))

variable {l : Syntax.LanguageDef.Source} {F : FreeTypeContext}

mutual
theorem typed {Γ x t} (ok : HasType l F Γ x t) : admits (declared l) x := by
  cases ok with
  | bvar | fvar => rfl
  | @constructor _ g xs present _ children =>
    rw [admits,Bool.and_eq_true,List.contains_iff_mem]
    exact ⟨List.mem_map.mpr ⟨g,present,by rw [children.length_eq]⟩,typedArgs children⟩
  | lambda body | multiLambda body => rw [admits];exact typed body
  | subst body value => exact Bool.and_eq_true_iff.mpr ⟨typed body,typed value⟩
  | collection items | collectionConstructor _ _ items => exact typedMembers items

theorem typedArgs {Γ xs ps} (ok : ArgumentsHaveTypes l F Γ xs ps) : fields (declared l) xs := by
  cases ok with
  | nil => rfl
  | cons _ _ item items => exact Bool.and_eq_true_iff.mpr ⟨typed item,typedArgs items⟩

theorem typedMembers {Γ xs t} (ok : ElementsHaveType l F Γ xs t) : fields (declared l) xs := by
  cases ok with
  | nil => rfl
  | cons item items => exact Bool.and_eq_true_iff.mpr ⟨typed item,typedMembers items⟩
end

#print axioms typed

#print axioms closed
#print axioms accepts_iff
#print axioms equal_iff

end Alphabet
end Mettapedia.GSLT.Control
