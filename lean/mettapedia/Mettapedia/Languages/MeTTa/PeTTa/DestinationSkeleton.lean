module

public import Mettapedia.Languages.MeTTa.PeTTa.DestinationScheduling
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingConstraintPresentation
public import Mettapedia.Logic.LP.UnificationIdempotence

/-!
# A constructive admission test for output skeletons

The test threads the support of the caller and every previously visited
field through the product. A variable can receive a new value only if it
is fresh there and outside the support of this value. The resulting
assignment preserves all old equations jointly. In particular a pair of
new variables is safe, but a repeated variable in that pair cannot be
certified just by inspecting the two fields independently.

This is a test of the structural equations of Destination. A word with
a different pattern role (for example a list destructor) first needs its
own pattern interpretation. Failure of the test means to keep the source
order. It says nothing about whether the original call has an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.EagerDFS.Destination.Scheduling

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open UnifyingConstraintPresentation (read_expression)
open Mettapedia.Logic.LP (Subst)

def support (a : Atom) : Finset String := (encode a).freeVars

def remember (used : Finset String) (p v : Atom) : Finset String :=
  used ∪ support p ∪ support v

def covered : Equations → Finset String
  | [] => ∅
  | (p,v)::cs => remember (covered cs) p v

def Agrees (used : Finset String) (τ σ : Environment) : Prop :=
  ∀ x ∈ used, τ x = σ x

theorem read_eq {a : Atom} {τ σ : Environment} (same : Agrees (support a) τ σ) :
    read τ a = read σ a :=
  congrArg decode (Subst.applyTerm_congr (t := encode a) same)

theorem remembers {τ σ : Environment} {used : Finset String} {p v : Atom}
    (same : Agrees (remember used p v) τ σ) :
    Agrees used τ σ ∧ read τ p = read σ p ∧ read τ v = read σ v := by
  refine ⟨fun x h => same x ?_, read_eq (fun x h => same x ?_), read_eq (fun x h => same x ?_)⟩
  all_goals simp [remember,h]

theorem keep_solutions {τ σ : Environment} {c : Equations}
    (same : Agrees (covered c) τ σ) (prior : Solves σ c) : Solves τ c := by
  induction c with
  | nil => simp [Solves]
  | cons pair cs ih =>
    obtain ⟨p,v⟩ := pair
    obtain ⟨tail,l,r⟩ := remembers (used := covered cs) (p := p) (v := v) same
    intro row member
    rcases List.mem_cons.mp member with rfl | m
    · exact l.trans ((prior (p,v) (.head _)).trans r.symm)
    · exact ih tail (fun q h => prior q (.tail _ h)) row m

def Fits (used : Finset String) (p v : Atom) :=
  ∀ σ, ∃ τ, Agrees used τ σ ∧ read τ p = read τ v

theorem receiver {used : Finset String} {x : String} {v : Atom}
    (fresh : x ∉ used) (outside : x ∉ support v) : Fits used (.var x) v := by
  intro σ
  let τ : Environment := Function.update σ x (σ.applyTerm (encode v))
  have keep (n : String) (ne : n ≠ x) : τ n = σ n := Function.update_of_ne ne ..
  refine ⟨τ,fun n h => keep n (fun eq => fresh (eq ▸ h)),?_⟩
  have same : read τ v = read σ v := read_eq fun n h => keep n (fun eq => outside (eq ▸ h))
  rw [same]
  have self : τ x = σ.applyTerm (encode v) := Function.update_self ..
  exact (show read τ (.var x) = decode (τ x) by simp [read,encode]).trans
    (congrArg decode self)

abbrev Test := Finset String → Atom → Atom → Bool

def fields (test : Test) (used : Finset String) : List Atom → List Atom → Bool
  | [], [] => true
  | p::ps,v::vs => test used p v && fields test (remember used p v) ps vs
  | _,_ => false

def check : Nat → Test
  | 0 => fun _ _ _ => false
  | depth+1 => fun used p v => match p,v with
    | .var x,v => decide (x ∉ used ∧ x ∉ support v)
    | .expression ps,.expression vs => fields (check depth) used ps vs
    | p,v => decide (p = v)

theorem fields_sound {test : Test} (sound : ∀ b p v, test b p v = true → Fits b p v)
    {used : Finset String} {ps vs : List Atom} (hit : fields test used ps vs = true) :
    ∀ σ, ∃ τ, Agrees used τ σ ∧ ps.map (read τ) = vs.map (read τ) := by
  induction ps generalizing used vs with
  | nil =>
    cases vs with
    | nil => exact fun σ => ⟨σ,fun _ _ => rfl,rfl⟩
    | cons => cases hit
  | cons p ps ih =>
    cases vs with
    | nil => cases hit
    | cons v vs =>
      rw [fields,Bool.and_eq_true] at hit
      intro σ
      obtain ⟨μ,old,e⟩ := sound used p v hit.1 σ
      obtain ⟨τ,protectedNames,tail⟩ := ih hit.2 μ
      obtain ⟨before,l,r⟩ := remembers protectedNames
      exact ⟨τ,fun x h => (before x h).trans (old x h),
        congrArg₂ List.cons (l.trans (e.trans r.symm)) tail⟩

theorem sound (depth : Nat) (used : Finset String) (p v : Atom)
    (yes : check depth used p v = true) : Fits used p v := by
  induction depth generalizing used p v with
  | zero => cases yes
  | succ depth ih =>
    cases p with
    | var x =>
      have h := of_decide_eq_true (show decide (x ∉ used ∧ x ∉ support v) = true from yes)
      exact receiver h.1 h.2
    | symbol | grounded =>
      have eq := of_decide_eq_true (show decide _ = true from yes)
      subst v
      exact fun σ => ⟨σ,fun _ _ => rfl,rfl⟩
    | expression ps =>
      cases v with
      | expression vs =>
        intro σ
        obtain ⟨τ,agree,eq⟩ := fields_sound (test := check depth) ih
          (used := used) (ps := ps) (vs := vs) yes σ
        exact ⟨τ,agree,by rw [read_expression,read_expression,eq]⟩
      | symbol | var | grounded => cases yes

theorem Fits.meets {used : Finset String} {p v : Atom} {c : Equations} {σ : Environment}
    (fit : Fits used p v) (includeOld : covered c ⊆ used) (prior : resolve c = some σ) :
    Meets c p v := by
  obtain ⟨τ,same,eq⟩ := fit σ
  exact ⟨τ,keep_solutions (fun x h => same x (includeOld h)) (resolve_sound prior),eq⟩

theorem schedule {A F E : Type} {c : Equations} {p v : Atom} {σ : Environment}
    (prior : resolve c = some σ) (args : List Atom)
    (operands : ∀ a ∈ args, (encode (read σ a)).isGround) (work : Work A F E)
    {depth : Nat} (yes : check depth (covered c) p v = true) :
    before c p v args work = after σ c p v args work :=
  from_operands prior args operands work (Or.inl ((sound _ _ _ _ yes).meets (fun _ h => h) prior))

end Mettapedia.Languages.MeTTa.PeTTa.EagerDFS.Destination.Scheduling
