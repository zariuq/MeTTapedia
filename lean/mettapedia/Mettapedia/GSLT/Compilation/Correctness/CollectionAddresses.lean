module

public import Mettapedia.GSLT.Compilation.Correctness.CarrierChoices
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceTransport
import Mathlib.Data.List.Zip
import all Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceTransport

/-!
# Occurrence addresses across collection notation

Inserting a constructor creates an extra child edge on the way to
each element and the remainder. The order of occurrences, their
enclosing binders and their roles as remainders stay unchanged. Thus
each address has a unique counterpart, even at repeated occurrences
of one metavariable. Arguments move with that occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CarrierChoices

open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding
open Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses

variable {d : Labels} {site : RulePatternSite} {p q : Pattern}

def corresponding (a b : SpineOccurrence) : Prop :=
  a.occurrence.name = b.occurrence.name ∧ a.depth = b.depth ∧ a.restKind = b.restKind

private theorem remainder (s : RulePatternSite) (k : CollType) (r : Option String)
    (a b : List Nat) (n : Nat) :
    List.Forall₂ corresponding
      (r.toList.map (fun x => ⟨⟨x,s,a,captureSpine 0 n⟩,n,some k⟩))
      (r.toList.map (fun x => ⟨⟨x,s,b,captureSpine 0 n⟩,n,some k⟩)) := by
  cases r
  · exact .nil
  · exact .cons ⟨rfl,rfl,rfl⟩ .nil

mutual
theorem positions (s : RulePatternSite) : ∀ {p q}, fits d p q →
    ∀ a b n, List.Forall₂ corresponding (stream s a n p) (stream s b n q) := by
  intro p q ok a b n
  cases p <;> cases q <;> try contradiction
  case bvar.bvar => exact .nil
  case fvar.fvar =>
    simp only [fits,beq_iff_eq] at ok
    exact .cons ⟨ok,rfl,rfl⟩ .nil
  case apply.apply =>
    simp only [fits,Bool.and_eq_true] at ok
    exact positionsList s ok.2 a b n 0
  case lambda.lambda =>
    simp only [fits,Bool.and_eq_true] at ok
    exact positions s ok.2 _ _ _
  case multiLambda.multiLambda =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1.1]
    exact positions s ok.2 _ _ _
  case subst.subst =>
    simp only [fits,Bool.and_eq_true] at ok
    exact List.rel_append (positions s ok.1 _ _ _) (positions s ok.2 _ _ _)
  case collection.collection k xs r h ys t =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1.1,ok.1.2]
    exact List.rel_append (positionsList s ok.2 a b n 0) (remainder s h t _ _ n)
  case collection.apply k xs r f ys =>
    obtain ⟨_,zs,rfl,agree⟩ := (named d k xs r f ys).mp ok
    simp only [stream,spineOccurrences,spineOccurrencesList,List.append_nil]
    exact List.rel_append (positionsList s agree a (b ++ [0]) n 0) (remainder s k r _ _ n)
termination_by structural p _ _ _ _ _ => p

theorem positionsList (s : RulePatternSite) : ∀ {xs ys}, aligned d xs ys →
    ∀ a b n i, List.Forall₂ corresponding (streams s a n i xs) (streams s b n i ys) := by
  intro xs ys ok a b n i
  cases xs <;> cases ys <;> try contradiction
  · exact .nil
  · simp only [aligned,Bool.and_eq_true] at ok
    exact List.rel_append (positions s ok.1 (a ++ [i]) (b ++ [i]) n)
      (positionsList s ok.2 a b n (i+1))
termination_by structural xs _ _ _ _ _ _ => xs
end

abbrev pairs (s : RulePatternSite) (p q : Pattern) := (entries s p).zip (entries s q)

/-- Reuse the same ordinal transport as for eta expansion. A constructor
introduces no binder, so no weakening of the arguments is required. -/
def relocate (p q : Pattern) (o : MetavariableOccurrence) :=
  moveFrom? (pairs o.site p q) o

private theorem relocated {a b : SpineOccurrence} (h : corresponding a b)
    (mem : (a,b) ∈ pairs site p q) (size : (entries site p).length ≤ (entries site q).length)
    (o : MetavariableOccurrence) (atSite : o.site = site) (addr : a.occurrence.path = o.path)
    (name : a.occurrence.name = o.name) :
    relocate p q o = some {o with path := b.occurrence.path} := by
  have found : (pairs site p q).find? (fun v => v.1.occurrence.path == a.occurrence.path) =
      some (a,b) := by
    apply find_key (fun v : SpineOccurrence × SpineOccurrence => v.1.occurrence.path) _ mem
    change ((pairs site p q).map ((fun e : SpineOccurrence => e.occurrence.path) ∘ Prod.fst)).Nodup
    rw [← List.map_map,List.map_fst_zip size]
    exact spineOccurrences_nodup _ _ [] 0 _
  rw [addr] at found
  have shift : Substitution.liftBVars 0 0 = id := funext fun p => Substitution.liftBVars_zero p 0
  simp [relocate,moveFrom?,atSite,found,name,h.2.1,shift]

theorem reversible (h : fits d p q) (o : MetavariableOccurrence)
    (source : occurrenceAt? p o.path = some o.name) :
    ∃ path, relocate p q o = some {o with path} ∧
      relocate q p {o with path} = some o ∧ occurrenceAt? q path = some o.name ∧
      occurrenceDepthAt? q path 0 = occurrenceDepthAt? p o.path 0 := by
  obtain ⟨a,m,addr,name,depth⟩ := entry_of_address (s := o.site) source
  have all_ : List.Forall₂ corresponding (entries o.site p) (entries o.site q) :=
    positions o.site h [] [] 0
  rw [← List.map_fst_zip all_.length_eq.le] at m
  obtain ⟨⟨a,b⟩,inside,rfl⟩ := List.mem_map.mp m
  have ok := List.forall₂_zip all_ inside
  obtain ⟨_,dest,level⟩ := address_of_entry (List.of_mem_zip inside).2
  have other : (b,a) ∈ pairs o.site q p := by
    rw [pairs,← List.zip_swap]
    exact List.mem_map.mpr ⟨_,inside,rfl⟩
  have otherName := ok.1.symm.trans name
  refine ⟨b.occurrence.path,relocated ok inside all_.length_eq.le o rfl addr name,?_,
    dest.trans (congrArg some otherName),level.trans (by rw [←ok.2.1,depth])⟩
  have back := relocated (a := b) (b := a) ⟨ok.1.symm,ok.2.1.symm,ok.2.2.symm⟩
    other all_.length_eq.ge {o with path := b.occurrence.path} rfl rfl otherName
  change a.occurrence.path = o.path at addr
  rw [addr] at back
  exact back

#print axioms reversible

end Mettapedia.GSLT.Compilation.Correctness.CarrierChoices
