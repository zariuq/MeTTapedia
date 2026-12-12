module

public import Mettapedia.Languages.MeTTa.HE.EquationPostingCoverage
public import Mettapedia.Util.StableCandidateWork
/-! # A bounded HE equation probe with the full scan as its reference

Only flat symbolic call patterns receive a keyed posting. Other equations
stay in the wildcard bucket and go to the original matcher. The original
occurrence numbers, unvisited bodies, and fresh-name supply are preserved.
Small matcher depths use the entire equation block, not a budget-blind
negative shortcut. No numeric, custom, or open comparison is approximated. -/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.HE.IndexedEquationFrontier
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Steps (EquationWork EquationFrontierRel)
open CheckedEquationFrontier
open EquationPostingCoverage
open Mettapedia.Util.StableCandidatePostings
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.RuntimeRefinement (renameTypeVars)

def literal (xs : List String) : Atom := .expression (xs.map .symbol)

def symbols : List Atom → Option (List String)
  | [] => some []
  | .symbol s :: xs => (symbols xs).map (s :: ·)
  | _ :: _ => none

def flat : Atom → Option (List String)
  | .expression xs => symbols xs
  | _ => none

private theorem symbols_sound {as : List Atom} {xs : List String} (ok : symbols as = some xs) :
    as = xs.map Atom.symbol := by
  induction as generalizing xs with
  | nil => cases ok; rfl
  | cons a as ih =>
    cases a <;> try cases ok
    obtain ⟨tail,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [ih hit]

private theorem flat_sound {a : Atom} {xs : List String} (ok : flat a = some xs) : a = literal xs := by
  cases a <;> try cases ok
  exact congrArg Atom.expression (symbols_sound ok)

private theorem flat_closed (xs : List String) : TypeSubst.typeVars (literal xs) = [] := by
  change TypeSubst.typeVarsList (xs.map .symbol) = []
  induction xs <;> simp_all [TypeSubst.typeVarsList,TypeSubst.typeVars]

private theorem rename_flat (f : String → String) (xs : List String) :
    renameTypeVars f (literal xs) = literal xs := by simp [literal,renameTypeVars,List.map_map,Function.comp_def]

/-- Sharp enough for the probe, independently of the size of the symbol names.
The general structural specification is used at a larger depth in the
proof, not run by the candidate search. -/
theorem flat_negative (xs ys : List String) (different : xs ≠ ys) (d : Nat)
    (enough : xs.length+2 ≤ d) (env : Bindings) (i : Nat) (l r body : Atom) :
    candidate (literal xs) env d i l r (literal ys) body = some [] := by
  let sum := sizeOf (literal xs) + sizeOf (literal ys) + 2
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le enough
  let base := xs.length+2
  have stable := matchCovered_stable base sum (.atoms (literal xs) (literal ys)) (flat_covered xs ys)
  change matchAtoms (literal xs) (literal ys) (base+sum) = matchAtoms (literal xs) (literal ys) base at stable
  have raw := (FirstSuccessSourceApplicability.closed_match_exact (base+sum)).1
    (literal xs) (literal ys) (flat_closed xs) (flat_closed ys) (by dsimp [sum]; omega)
  have ne : literal xs ≠ literal ys := fun h =>
    different ((List.map_inj_right (fun _ _ => Atom.symbol.inj)).mp (Atom.expression.inj h))
  simp only [ne,ite_false] at raw
  exact reusable_negative _ _ base extra (flat_covered xs ys) (stable.symm.trans raw) env i l r body

abbrev Entry := Atom × Nat
abbrev Shape := String × Nat × String
def shape : List String → Option Shape
  | h :: a :: tail => some (h,tail.length+1,a)
  | _ => none

def posting {n : Nat} (hash : Shape → Fin n) (e : Entry) : Option (Fin n) := do
  let (l,_) ← asEquation e.1
  let xs ← flat l
  (shape xs).map hash

def equations (s : Space) := s.atoms.zipIdx.filter (fun e => (asEquation e.1).isSome)

structure Prepared (n : Nat) where
  snapshot : Space
  hash : Shape → Fin n
  table : Table Entry

def compile {n : Nat} (hash : Shape → Fin n) (s : Space) : Prepared n :=
  ⟨s,hash,prepare (posting hash) (equations s)⟩

def queryKey {n : Nat} (hash : Shape → Fin n) (q : Atom) (d : Nat) : Option (Fin n) := do
  let xs ← flat q
  if xs.length+2 ≤ d then (shape xs).map hash else none

def scanWith {n : Nat} (t : Prepared n) (rename : Nat → String → String)
    (q : Atom) (env : Bindings) (d : Nat) :=
  ((probe Prod.snd t.table (queryKey t.hash q d)).mapM
    (scanRow (fun i => renameTypeVars (rename i)) q env d)).map List.flatten

/-- A candidate excluded by this prepared key is a completed empty matcher
block at the specified budget, not an unexplored comparison. -/
theorem omission_sound {n : Nat} (hash : Shape → Fin n) (rename : Nat → String → String)
    (q : Atom) (env : Bindings) (d : Nat) (e : Entry)
    (off : keep (posting hash e) (queryKey hash q d) = false) :
    scanRow (fun i => renameTypeVars (rename i)) q env d e = some [] := by
  cases eqn : asEquation e.1 with
  | none => simp [scanRow,eqn]
  | some lr =>
    rcases lr with ⟨l,r⟩
    cases qp : flat q <;> cases lp : flat l <;>
      simp [posting,queryKey,eqn,qp,lp,keep] at off
    rename_i xs ys
    by_cases enough : xs.length+2 ≤ d
    · have diff : xs ≠ ys := by
        rintro rfl
        cases k : shape xs <;> simp [enough,k] at off
      obtain rfl := flat_sound qp
      obtain rfl := flat_sound lp
      simp only [scanRow,eqn,rename_flat]
      exact flat_negative xs ys diff d enough env _ _ _ _
    · simp [enough] at off

theorem scan_exact {n : Nat} (hash : Shape → Fin n) (s : Space) (rename : Nat → String → String)
    (q : Atom) (env : Bindings) (d : Nat) :
    scanWith (compile hash s) rename q env d = scan (fun i => renameTypeVars (rename i)) s q env d := by
  have order := (ordinal_order s.atoms).filter (fun (e : Entry) => (asEquation e.1).isSome)
  change (equations s).Pairwise (fun a b => a.2 < b.2) at order
  rw [scanWith,compile,probe_exact _ _ _ order,traverse_exact]
  · apply traverse_exact
    intro e _ missing
    have eq : asEquation e.1 = none := by simpa using missing
    simp [scanRow,eq]
  · exact fun e _ h => omission_sound hash rename q env d e h

/-- Compare with the actual prior block (for example an existing head
index). Only matcher work before the first decline can pay for a probe. -/
theorem break_even_on {n : Nat} (hash : Shape → Fin n) (xs : List Entry)
    (order : xs.Pairwise (fun a b => a.2 < b.2)) (rename : Nat → String → String)
    (q : Atom) (env : Bindings) (d : Nat) (price : Entry → Nat) (oldCost newCost : Nat) :
    let wanted := queryKey hash q d
    let one := scanRow (fun i => renameTypeVars (rename i)) q env d
    let entries := probe Prod.snd (prepare (posting hash) xs) wanted
    let full := (Mettapedia.Util.StableCandidateWork.walk one xs).1
    let indexed := (Mettapedia.Util.StableCandidateWork.walk one entries).1
    let cost := Mettapedia.Util.StableCandidateWork.charge price
    cost indexed + newCost ≤ cost full + oldCost ↔
      newCost ≤ cost (full.filter (fun e => !keep (posting hash e) wanted)) + oldCost :=
  Mettapedia.Util.StableCandidateWork.break_even _ _ _ order _ _ (fun e _ h => omission_sound hash rename q env d e h) ..

/-- Pin the table to this space, then leave ordinary batch freshness to the
source allocator. In particular a pruned slot never renumbers a later one. -/
theorem allocated_exact {n : Nat} (hash : Shape → Fin n) (s : Space) (retained : List String)
    (live : List Atom) (q : Atom) (env : Bindings) (seed d : Nat) :
    let a := EquationBatchAllocation.allocate s (EquationBatchAllocation.protectedNames retained live q env) seed
    scanWith (compile hash s) (fun _ => a.name) q env d = CheckedEquationFrontier.query s retained live q env seed d :=
  scan_exact ..

end Mettapedia.Languages.MeTTa.HE.IndexedEquationFrontier

