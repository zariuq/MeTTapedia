module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes
public import Mettapedia.GSLT.LanguageDef.MatchDecisionPrefixObservationCompilation

/-! # Shared descriptor prefixes, checked for the candidate being indexed
A trie's *paths* can be shared by the whole catalogue. A cached pattern
observation belongs to one source occurrence and its current authority.
Below a blocked node the empty key is absorbing. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes.Prefixes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef
open MatchDecisionPrefixObservationCompilation (PrefixEntry)
open MatchDecisionPrefixObservationCompilation renaming observe → followNumbers

def number : Axis → Nat | .first => 0 | .rest => 1 | .port n => n+2
def axis : Nat → Axis | 0 => .first | 1 => .rest | n+2 => .port n
@[simp] theorem axis_number (a : Axis) : axis (number a)=a := by cases a <;> rfl
@[simp] theorem number_axis (n : Nat) : number (axis n)=n := by cases n with | zero => rfl | succ n => cases n <;> rfl

abbrev Cursor := Option (Path × Atom)
def step (allow : Path → Atom → Bool) : Cursor → Nat → Cursor
  | none,_ => none
  | some (rev,p),n =>
    if allow rev p then (child p (axis n)).map (fun q => (axis n::rev,q)) else none

def finish (allow : Path → Atom → Bool) : Cursor → Option Key
  | none => none
  | some (rev,p) => if allow rev p then key p else none

theorem blocked (allow : Path → Atom → Bool) (remaining : List Nat) :
    followNumbers (step allow) none remaining=none :=
  PrefixEntry.observe_eq_of_absorbing _ _ (fun _ => rfl)

theorem direct (allow : Path → Atom → Bool) (rev : Path) (p : Atom) (xs : Path) :
    finish allow (followNumbers (step allow) (some (rev,p)) (xs.map number))=compile allow rev p xs := by
  induction xs generalizing rev p with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,followNumbers,List.foldl_cons,compile]
    cases grant : allow rev p with
    | false =>
      change finish allow (followNumbers (step allow) (step allow (some (rev,p)) (number a)) _) = _
      simp [step,grant,blocked,finish]
    | true =>
      cases part : child p a with
      | none =>
        change finish allow (followNumbers (step allow) (step allow (some (rev,p)) (number a)) _) = _
        simp [step,grant,part,blocked,finish]
      | some q =>
        change finish allow (followNumbers (step allow) (step allow (some (rev,p)) (number a)) _) = _
        simpa [step,grant,part] using ih (a::rev) q

theorem entry (allow : Path → Atom → Bool) (p : Atom)
    (e : PrefixEntry Cursor (some ([],p)) (step allow)) :
    finish allow e.value=compile allow [] p (e.path.map axis) := by
  rw [← direct,PrefixEntry.value_eq_observe]
  simp [List.map_map,Function.comp_def]

/-- Classifying just the shared descriptor's endpoint cannot be both
precise for ordinary expressions and safe under the binary list view. -/
theorem endpoint_insufficient (classify : Atom → Option Key)
    (precise : classify (.symbol "cons")=some (.symbol "cons")) :
    let pat := Atom.expression [.symbol "cons",.symbol "a",.var "xs"]
    let input := Atom.expression [.symbol "a",.symbol "b",.symbol "c"]
    (SpaceSemantics.matchValue [] pat input).isSome=true ∧
      (do let part ← descend pat (.port 0); classify part) = some (.symbol "cons") ∧
      keep (classify (.symbol "cons")) (observe input [.port 0])=false ∧
      compile (fun _ _ => true) [] pat [.port 0]=none ∧
      compile (fun _ _ => true) [] pat [.first]=some (.symbol "a") ∧
      compile (fun _ _ => true) [] (.expression [.symbol "cons",.symbol "a"]) [.port 0]=some (.symbol "cons") := by
  dsimp only
  constructor
  · decide +kernel
  · rw [precise]; exact ⟨precise,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes.Prefixes

