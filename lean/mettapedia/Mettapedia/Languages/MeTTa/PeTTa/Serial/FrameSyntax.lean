module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FirstArgument

/-!
# Checking the permitted effects of recursive code

Every reachable body is checked once, regardless of recursion depth.
When the first parameter of a dispatcher is a variable we record the
fact that its binding differs from the reserved action. When that
parameter is the reserved action the equation cannot be selected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (Control Frame)

namespace FrameRule

open SpaceSemantics (Equation matchValue ValueMatches)

def inspect (p : Program) (perm : Permission) (visit : List String → Atom → Bool)
    (keys : List String) : Atom → Bool
  | .var _ | .symbol _ | .grounded _ => true
  | .expression [.symbol "let", pat, arg, body] =>
      visit keys arg && visit (bindKeys p perm keys pat arg) body
  | .expression [.symbol "let*", .expression pairs, body] =>
      (Eval.nestedLets pairs body).any (visit keys)
  | .expression [.symbol "case", e, .expression rows] =>
      visit keys e && (Eval.readCases rows).any fun cases =>
        cases.all fun pair => visit keys pair.2
  | .expression [.symbol "if", e, yes, no] =>
      visit keys e && visit keys yes && visit keys no
  | .expression [.symbol "collapse", e] => visit keys e
  | .expression [.symbol "superpose", .expression es] => es.all (visit keys)
  | .expression [.symbol "empty"] => true
  | .expression [.symbol "quote", _] => true
  | .expression [.symbol "match", space, _, body] => visit keys space && visit keys body
  | .expression (.symbol head :: args) =>
    allowedArgs p perm keys (demand perm head) args && args.all (visit keys)
  | .expression es => es.all (visit keys)

def checks (p : Program) (perm : Permission) : Nat → List String → Atom → Bool
  | 0 => fun _ _ => false
  | n+1 => inspect p perm (checks p perm n)

def assumptions (perm : Permission) (d : Demand) (args : List Atom) : Option (List String) :=
  match d with
  | .denied => none
  | .dispatch =>
    match args with
    | .var n :: _ => some [n]
    | .symbol n :: _ => if n = perm.reserved then none else some []
    | _ => some []
  | _ => some []

def checksBody (p : Program) (perm : Permission) (n : Nat) (eq : Equation) : Bool :=
  match assumptions perm (demand perm eq.head) eq.arguments with
  | none => true
  | some keys => checks p perm n keys eq.body

structure Certified (p : Program) (perm : Permission) : Prop where
  bodies : ∀ eq ∈ p.equations, ∃ n, checksBody p perm n eq = true

def Covered (p : Program) (perm : Permission) (b : Subst) (e : Atom) :=
  ∃ (n : Nat) (keys : List String), Protected perm keys b ∧ checks p perm n keys e = true

inductive Within (p : Program) (perm : Permission) : Control → Prop where
  | expr {b e} : Covered p perm b e → Within p perm (.evaluate b e)
  | data (a) : Within p perm (.returned a)
  | args {b target rest values i} :
      Authorized p perm b target rest values →
      (∀ e ∈ rest, Covered p perm b e) →
      Within p perm (.arguments b target rest values i)

variable {p : Program} {perm : Permission} {s : State} {b bound : Subst} {head : String}
  {params values : List Atom} {eq : Equation} {d : Demand} {n i : Nat} {e : Atom}

theorem Certified.of_check
    (valid : p.equations.all (checksBody p perm n) = true) : Certified p perm :=
  ⟨fun eq mem => ⟨n,List.all_eq_true.mp valid eq mem⟩⟩

theorem Covered.extend (ok : Covered p perm b e) (ext : bound.lookupExtends b) :
    Covered p perm bound e := by
  obtain ⟨k, names, h, passed⟩ := ok
  exact ⟨k, names, h.extend ext, passed⟩

private theorem extended (matched : ValueMatches b params values bound) : bound.lookupExtends b := by
  induction params generalizing b values with
  | nil => cases matched; exact Subst.lookupExtends_refl _
  | cons _ _ ih =>
    cases matched with
    | cons first rest =>
      exact Subst.lookupExtends_trans
        (SpaceSemantics.matchValue_lookup_extends (SpaceSemantics.matchValue_complete first)) (ih rest)

private theorem empty_keys (perm : Permission) (b : Subst) : Protected perm [] b := by
  intro _ mem
  cases mem

theorem protected_params (ok : allows perm d values = true)
    (matched : ValueMatches [] params values b) :
    ∃ keys, assumptions perm d params = some keys ∧ Protected perm keys b := by
  cases d with
  | denied => contradiction
  | free | writeSpace | eraseSpace | writeCell => exact ⟨_,rfl,empty_keys _ _⟩
  | dispatch =>
    cases matched with
    | nil => contradiction
    | @cons _ _ _ a v _ _ first rest =>
      have diff : v ≠ .symbol perm.reserved := bne_iff_ne.mp ok
      cases a with
      | var name =>
        refine ⟨[name],rfl,?_⟩
        intro k mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨v,extended rest _ _ (matched_variable (SpaceSemantics.matchValue_complete first)),diff⟩
      | symbol name =>
        have same := (match_symbol (SpaceSemantics.matchValue_complete first)).1
        have different : name ≠ perm.reserved := fun eq => diff (same.trans (congrArg Atom.symbol eq))
        exact ⟨[],by simp [assumptions, different],empty_keys _ _⟩
      | _ => exact ⟨_,rfl,empty_keys _ _⟩

theorem Certified.reached (cert : Certified p perm) (mem : eq ∈ p.equations)
    (ok : allows perm (demand perm eq.head) values = true)
    (selected : matchValue.matchValues [] eq.arguments values = some b) :
    Covered p perm b eq.body := by
  obtain ⟨n, check⟩ := cert.bodies _ mem
  obtain ⟨keys, eq, safe⟩ :=
    protected_params ok (SpaceSemantics.matchValues_sound selected)
  exact ⟨n,keys,safe,by simpa only [checksBody,eq] using check⟩

theorem Certified.equations (cert : Certified p perm)
    (ok : allows perm (demand perm head) values = true) :
    ∀ c ∈ Serial.equations p head values, Within p perm c := by
  intro c occurs
  obtain ⟨branch, member, rfl⟩ := List.mem_map.mp occurs
  obtain ⟨item, belongs, mapped⟩ := List.mem_filterMap.mp member
  obtain ⟨eq, source, selected⟩ := List.mem_filterMap.mp belongs
  split at selected
  · rename_i named
    obtain ⟨env, matchAt, rfl⟩ := Option.map_eq_some_iff.mp selected
    cases mapped
    have name : eq.head = head := by simpa using named
    exact .expr (cert.reached source (by rw [name]; exact ok) matchAt)
  · contradiction

theorem Certified.application (cert : Certified p perm)
    (ok : allows perm (demand perm head) values = true) :
    Rule p (Preserved perm) (Within p perm) (Serial.application p s b head values i) := by
  unfold Serial.application
  split
  · split
    · split
      · trivial
      · exact primitive_effect ok (by assumption)
    · split
      · exact cert.equations ok
      · trivial
  · trivial

end FrameRule

end Mettapedia.Languages.MeTTa.PeTTa.Serial
