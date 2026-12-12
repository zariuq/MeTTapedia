module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage

/-! # Original PeTTa bindings characterize instances of a value pattern
The two directions use the source's binding-threaded judgement. In the
reverse direction a unification solution may contain unconstrained holes;
only the actually matched parts must have a proper value reading. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst MatchAtomRel)
open SpaceSemantics

def Quotes (d : Env) (side : Bool) (b : Subst) :=
  ∀ n a, b.lookup n=some a → d (side,n)=value a
def Reads (d : Env) (side : Bool) (b : Subst) :=
  ∀ n a, b.lookup n=some a → read (d (side,n))=some a

private theorem atomic_image {b e : Subst} {p v : Atom} (non : ∀ xs, p≠.expression xs)
    (m : MatchAtomRel b p v e) (side : Bool) (d : Env) (fit : Quotes d side e) :
    d.applyTerm (pattern side p)=value v := by
  cases m with
  | var_fresh => exact fit _ _ (by simp [Subst.lookup])
  | var_bound known => exact fit _ _ known
  | symbol | grounded => rfl
  | expr_nil | expr_cons => exact (non _ rfl).elim

mutual
theorem matched_image {b e : Subst} {p v : Atom} (m : ValueMatch b p v e)
    (side : Bool) (d : Env) (fit : Quotes d side e) :
    d.applyTerm (pattern side p)=value v := by
  cases m with
  | cons first rest =>
    rw [pattern,apply_cell,matched_image first side d (fun n a h => fit n a (rest.lookupExtends n a h)),
      matched_image rest side d fit]
    rfl
  | expression non fields => rw [ordinary _ _ non]; exact matched_images fields side d fit
  | atomic non m => exact atomic_image non m side d fit
  termination_by sizeOf p
theorem matched_images {b e : Subst} {ps vs : List Atom} (m : ValueMatches b ps vs e)
    (side : Bool) (d : Env) (fit : Quotes d side e) :
    d.applyTerm (patterns side ps)=values vs := by
  cases m with
  | nil => rfl
  | cons first rest =>
    rw [patterns,apply_cell,matched_image first side d (fun n a h => fit n a (rest.lookupExtends n a h)),
      matched_images rest side d fit]; rfl
  termination_by sizeOf ps
end

private theorem freshReads {d : Env} {side n a} {b : Subst}
    (fit : Reads d side b) (at_ : read (d (side,n))=some a) :
    Reads d side ((n,a)::b) := by
  intro x y h
  by_cases same : n=x
  · subst x; have eq : a=y := by simpa [Subst.lookup] using h
    exact eq ▸ at_
  · apply fit; simpa [Subst.lookup,same] using h

private theorem matched_var (b : Subst) (n : String) (side : Bool) (d : Env) (v : Atom) (fit : Reads d side b)
    (at_ : read (d (side,n))=some v) : ∃ e, ValueMatch b (.var n) v e ∧ Reads d side e := by
  cases old : b.lookup n with
  | none => exact ⟨_,.atomic (by simp) (.var_fresh old),freshReads fit at_⟩
  | some a =>
    obtain rfl := Option.some.inj ((fit n a old).symm.trans at_)
    exact ⟨_,.atomic (by simp) (.var_bound old),fit⟩

private theorem read_parts {a b : T} {v} (h : read (cell a b)=some v) :
    ∃ x xs, read a=some x ∧ read b=some (.expression xs) ∧ v=.expression (x::xs) := by
  rw [read_cell] at h
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,tail⟩ := Option.bind_eq_some_iff.mp rest
  cases t with
  | expression xs => exact ⟨x,xs,hx,ht,(Option.some.inj tail).symm⟩
  | var _ | symbol _ | grounded _ => cases tail

mutual
theorem image_matched (b : Subst) (p v : Atom) (side : Bool) (d : Env) (fit : Reads d side b)
    (at_ : read (d.applyTerm (pattern side p))=some v) :
    ∃ e, ValueMatch b p v e ∧ Reads d side e := by
  cases p with
  | var n => exact matched_var b n side d v fit at_
  | symbol s => cases at_; exact ⟨b,.atomic (by simp) .symbol,fit⟩
  | grounded g => cases at_; exact ⟨b,.atomic (by simp) .grounded,fit⟩
  | expression ps =>
    by_cases special : ∃ a t, ps=[.symbol "cons",a,t]
    · obtain ⟨a,t,rfl⟩ := special
      rw [pattern,apply_cell] at at_
      obtain ⟨x,xs,ha,ht,rfl⟩ := read_parts at_
      obtain ⟨mid,left,valid⟩ := image_matched b a x side d fit ha
      obtain ⟨e,right,final⟩ := image_matched mid t (.expression xs) side d valid ht
      exact ⟨e,.cons left right,final⟩
    · have ordinary_ := not_exists.mp special
      have nc : ∀ a t, ps≠[.symbol "cons",a,t] := fun a => not_exists.mp (ordinary_ a)
      rw [ordinary _ _ nc] at at_
      obtain ⟨vs,e,rfl,parts,final⟩ := images_matched b ps v side d fit at_
      exact ⟨e,.expression nc parts,final⟩
  termination_by sizeOf p
theorem images_matched (b : Subst) (ps : List Atom) (v : Atom) (side : Bool) (d : Env) (fit : Reads d side b)
    (at_ : read (d.applyTerm (patterns side ps))=some v) :
    ∃ vs e, v=.expression vs ∧ ValueMatches b ps vs e ∧ Reads d side e := by
  cases ps with
  | nil => cases at_; exact ⟨[],b,rfl,.nil _,fit⟩
  | cons p tail =>
    rw [patterns,apply_cell] at at_
    obtain ⟨x,xs,hx,ht,rfl⟩ := read_parts at_
    obtain ⟨mid,left,valid⟩ := image_matched b p x side d fit hx
    obtain ⟨rest,e,eq,right,final⟩ := images_matched mid tail (.expression xs) side d valid ht
    cases eq; exact ⟨_,e,rfl,.cons left right,final⟩
  termination_by sizeOf ps
end

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage

