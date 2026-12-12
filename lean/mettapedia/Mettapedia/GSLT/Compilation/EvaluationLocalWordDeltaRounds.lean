module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordFiniteRounds

/-! # Semi-naive evaluation of the ground set-store fragment

A delta join chooses the first read supplied by a newly added row, then
allows all remaining reads from the snapshot. A match with entirely old
inputs already contributed its output during the preceding sweep. These
facts give exact agreement at every physical round.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom isGroundAtom)
open Publication (Cmd)

def deltaSolutions (old all : List Atom) (σ : Subst) : List Atom → List Subst
  | [] => []
  | p :: ps => all.flatMap fun x => (matchAtom σ p x).toList.flatMap fun after =>
      if x ∈ old then deltaSolutions old all after ps else GroundJoin.solutions all after ps

theorem delta_iff {old all σ ps result} : result ∈ deltaSolutions old all σ ps ↔
    ∃ xs : List Atom, (∀ a ∈ xs, a ∈ all) ∧ (∃ a ∈ xs, a ∉ old) ∧ matchAtom.matchAtomList σ ps xs = some result := by
  induction ps generalizing σ with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨xs,_,⟨a,where_,_⟩,matched⟩
      cases xs with | nil => cases where_ | cons => contradiction
  | cons p ps ih =>
    constructor
    · intro h
      obtain ⟨x,inside,rest⟩ := List.mem_flatMap.mp h
      obtain ⟨middle,captured,more⟩ := List.mem_flatMap.mp rest
      have first := Option.mem_toList.mp captured
      split at more
      · obtain ⟨xs,within,⟨n,fresh,outside⟩,matched⟩ := ih.mp more
        exact ⟨x :: xs,by simpa using And.intro inside within,⟨n,List.mem_cons_of_mem _ fresh,outside⟩,
          by simp [matchAtom.matchAtomList,first,matched]⟩
      · rename_i unseen
        obtain ⟨xs,within,matched⟩ := GroundJoin.solutions_iff.mp more
        exact ⟨x :: xs,by simpa using And.intro inside within,⟨x,List.mem_cons_self,unseen⟩,
          by simp [matchAtom.matchAtomList,first,matched]⟩
    · rintro ⟨xs,within,⟨n,occurs,new_⟩,matched⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        cases cap : matchAtom σ p x with
        | none => simp [matchAtom.matchAtomList,cap] at matched
        | some after =>
          have tail := (by simpa [matchAtom.matchAtomList,cap] using matched : matchAtom.matchAtomList after ps xs = some result)
          have live : ∀ a ∈ xs, a ∈ all := fun a h => within a (List.mem_cons_of_mem _ h)
          refine List.mem_flatMap.mpr ⟨x,within _ List.mem_cons_self,List.mem_flatMap.mpr ⟨after,Option.mem_toList.mpr cap,?_⟩⟩
          split
          · rename_i used
            have later := (List.mem_cons.mp occurs).resolve_left (fun eq => new_ (eq ▸ used))
            exact ih.mpr ⟨xs,live,⟨n,later,new_⟩,tail⟩
          · exact GroundJoin.solutions_iff.mpr ⟨xs,live,tail⟩

def deltaMakes (old rows : List Atom) (c : Cmd) :=
  (deltaSolutions old rows [] c.reads).filterMap (outputAt c)

def deltaSweep (code old rows : List Atom) : List Atom :=
  (rows ++ code.flatMap (fun r => (Publication.parse r).toList.flatMap (deltaMakes old rows))).eraseDups

private theorem produced {code rows a} : a ∈ sweep code rows ↔ a ∈ rows ∨
    ∃ r ∈ code, ∃ c, Publication.parse r = some c ∧ ∃ σ ∈ GroundJoin.solutions rows [] c.reads, outputAt c σ = some a := by
  simp [sweep,makes,List.mem_flatMap,List.mem_filterMap]

private theorem delta_produced {code old rows a} : a ∈ deltaSweep code old rows ↔ a ∈ rows ∨
    ∃ r ∈ code, ∃ c, Publication.parse r = some c ∧ ∃ σ ∈ deltaSolutions old rows [] c.reads, outputAt c σ = some a := by
  simp [deltaSweep,deltaMakes,List.mem_flatMap,List.mem_filterMap]

theorem delta_agrees {code old rows} (prior : ∀ a ∈ sweep code old, a ∈ rows) (a : Atom) :
    a ∈ deltaSweep code old rows ↔ a ∈ sweep code rows := by
  rw [delta_produced,produced]
  constructor
  · rintro (already | ⟨r,rule,c,read,σ,selected,out⟩)
    · exact .inl already
    obtain ⟨xs,within,_,matched⟩ := delta_iff.mp selected
    exact .inr ⟨r,rule,c,read,σ,GroundJoin.solutions_iff.mpr ⟨xs,within,matched⟩,out⟩
  · rintro (already | ⟨r,rule,c,read,σ,selected,out⟩)
    · exact .inl already
    obtain ⟨xs,within,matched⟩ := GroundJoin.solutions_iff.mp selected
    by_cases earlier : ∀ x ∈ xs, x ∈ old
    · exact .inl (prior a (produced.mpr (.inr ⟨r,rule,c,read,σ,GroundJoin.solutions_iff.mpr ⟨xs,earlier,matched⟩,out⟩)))
    · push Not at earlier
      exact .inr ⟨r,rule,c,read,σ,delta_iff.mpr ⟨xs,within,earlier,matched⟩,out⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
