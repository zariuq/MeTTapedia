module

public import Mettapedia.OSLF.Syntax.SealedCodePresentation
public import Mettapedia.TypeTheory.Calculi.SealedCode.Confluence
public import Mettapedia.TypeTheory.Calculi.SealedCode.Freshness

/-!
# Reduction on admitted sealed terms

Enumerate the successors of a sorted binding tree using generic opening
and field access. Compare with the reduction relation of the source
calculus. A quotation can contain redexes; a lift cannot seal a redex.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.SealedCodePresentation

open FieldScopes
open Mettapedia.TypeTheory.Calculi
open SealedCode (Normal)

variable {n m : Nat}

theorem reads (t : SealedCode.Term n) (p : Access (ctx n)) :
    check policy p (encode t) = true ↔
      ∀ i, t.Mentions i → p K.tm (position i) = true := by
  induction t with
  | var i =>
    change p _ (position i) = true ↔ ∀ j, i = j → _
    simp
  | sym => simp [encode, check, checkArgs, SealedCode.Term.Mentions]
  | @quote n t =>
    have ok : check policy p (encode (.quote t)) = true := by
      change (check policy shut (weakenClosed n (encode t)) && true) = true
      rw [Bool.and_true]
      exact map_ok (ρ := emptyRen sig _) (fun _ x _ => nomatch x) _ (accepted t)
    simp [ok, SealedCode.Term.Mentions]
  | @lam n t ih =>
    change (check policy (under p [K.tm]) (encode t) && true) = true ↔
      ∀ j : Fin n, t.Mentions j.succ → _
    rw [Bool.and_true]
    constructor
    · exact fun h i a => (ih _).mp h i.succ a
    · intro h
      apply (ih _).mpr
      intro i
      cases i using Fin.cases with
      | zero => intro; rfl
      | succ j => exact h j
  | app f a l r =>
    change (check policy p (encode f) && (check policy p (encode a) && true)) = true ↔
      ∀ j, f.Mentions j ∨ a.Mentions j → _
    simp only [Bool.and_true, Bool.and_eq_true, l, r, or_imp, forall_and]
  | lift t h | drop t h =>
    change (check policy p (encode t) && true) = true ↔ ∀ j, t.Mentions j → _
    rw [Bool.and_true]
    exact h p

theorem safe_iff (t : SealedCode.Term n) :
    check policy shut (encode t) = true ↔ ¬t.Open := by
  simp [reads, shut, SealedCode.Term.Open]

theorem extract {t : SealedCode.Term n} (safe : ¬t.Open) :
    ∃ b : SealedCode.Term 0, t = SealedCode.Term.ofClosed b := by
  have ok := (safe_iff t).mpr safe
  obtain ⟨z, ⟨eq, good⟩, _⟩ := (sealed_iff policy [] (encode t)).mp ok
  obtain ⟨b, rfl⟩ := covers (n := 0) z good
  exact ⟨b, encode_injective (eq.symm.trans (closed n b))⟩

def abs (b : Raw (n+1)) : Raw n := .op Op.lam (.cons b .nil)
def call (f a : Raw n) : Raw n := .op Op.app (.cons f (.cons a .nil))
def build (t : Raw n) : Raw n := .op Op.lift (.cons t .nil)
def run (t : Raw n) : Raw n := .op Op.drop (.cons t .nil)
def literal (t : Raw n) : Raw n := .op Op.quote (.cons t .nil)

def beta : Raw n → Raw n → List (Raw n)
  | .op Op.lam (.cons b .nil), a => [inst b a]
  | _, _ => []

def enter : Raw n → List (Raw n)
  | .op Op.lift (.cons t .nil) | .op Op.quote (.cons t .nil) => [t]
  | _ => []

/-- A lift can both run under a drop and take an inner step.
Enumerate occurrences, including two with equal targets. -/
def moves : {n : Nat} → Raw n → List (Raw n)
  | _, .var _ | _, .op (Op.sym _) .nil | _, .op Op.quote _ => []
  | n, .op Op.lam (.cons b .nil) => (moves (n := n+1) b).map abs
  | _, .op Op.app (.cons f (.cons a .nil)) =>
    beta f a ++ (moves f).map (fun g => call g a) ++ (moves a).map (call f)
  | _, .op Op.lift (.cons t .nil) =>
    let more := moves t
    if more.isEmpty && check policy shut t then [literal t] else more.map build
  | _, .op Op.drop (.cons t .nil) => enter t ++ (moves t).map run
termination_by _ t => termSize t
decreasing_by
  all_goals simp only [termSize, argsSize, Nat.add_zero]
  all_goals first | exact Nat.lt_succ_self _ | omega

theorem at_abs (b : SealedCode.Term (n+1)) :
    moves (encode (.lam b)) = (moves (encode b)).map abs := by
  rw [encode, moves.eq_def]
  rfl

theorem no_moves {t : SealedCode.Term n} (normal : Normal t) : moves (encode t) = [] := by
  induction normal with
  | var | sym | quote => rw [encode, moves]
  | lam _ ih =>
    rw [at_abs]
    exact congrArg (List.map abs) ih
  | @app _ f a _ _ ne l r =>
    have root : beta (encode f) (encode a) = [] := by
      cases f with
      | lam b => exact (ne b rfl).elim
      | _ => rfl
    rw [encode, moves, root, l, r]; rfl
  | @lift _ t _ h ih =>
    have openCode : check policy shut (encode t) = false :=
      Bool.eq_false_iff.mpr (fun safe => (safe_iff t).mp safe h)
    rw [encode, moves, ih, openCode]; rfl
  | @drop _ t _ nq nl ih =>
    have root : enter (encode t) = [] := by
      cases t with
      | quote b => exact (nq b rfl).elim
      | lift b => exact (nl b rfl).elim
      | _ => rfl
    rw [encode, moves, root, ih]; rfl

theorem reflect_normal (t : SealedCode.Term n) (ρ : Fin n → Fin m)
    (h : Normal (t.rename ρ)) : Normal t := by
  induction t generalizing m with
  | var => exact .var _
  | sym => exact .sym _
  | quote => exact .quote _
  | lam _ ih => cases h with | lam u => exact .lam (ih _ u)
  | app _ _ l r =>
    cases h with
    | app f a ne =>
      exact .app (l _ f) (r _ a) (by rintro b rfl; exact ne _ rfl)
  | lift t ih =>
    cases h with
    | lift u uses => exact .lift (ih _ u) ((SealedCode.Term.open_rename ρ t).mp uses)
  | drop t ih =>
    cases h with
    | drop u nq nl =>
      exact .drop (ih _ u) (by rintro b rfl; exact nq _ rfl)
        (by rintro b rfl; exact nl _ rfl)

theorem stopped (t : SealedCode.Term n) (h : moves (encode t) = []) : Normal t := by
  induction t with
  | var => exact .var _
  | sym => exact .sym _
  | quote => exact .quote _
  | lam _ ih =>
    rw [at_abs, List.map_eq_nil_iff] at h
    exact .lam (ih h)
  | app f a l r =>
    rw [encode, moves] at h
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    apply Normal.app (l h.1.2) (r h.2)
    rintro b rfl
    have impossible := h.1.1
    cases impossible
  | lift t ih =>
    rw [encode, moves] at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i blocked
      rw [List.map_eq_nil_iff] at h
      rw [h, List.isEmpty_nil, Bool.true_and, safe_iff] at blocked
      exact .lift (ih h) (not_not.mp blocked)
  | drop t ih =>
    rw [encode, moves] at h
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    apply Normal.drop (ih h.2)
    · rintro b rfl
      have impossible := h.1
      cases impossible
    · rintro b rfl
      have impossible := h.1
      cases impossible

theorem lists_step {t u : SealedCode.Term n} (h : SealedCode.Step t u) :
    encode u ∈ moves (encode t) := by
  induction h with
  | beta b a =>
    rw [encode, moves]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr
      (instantiate b a).symm))
  | runQuote t =>
    rw [encode, moves]
    exact List.mem_append_left _ (List.mem_singleton.mpr (closed _ t).symm)
  | runLift => rw [encode, moves]; exact List.mem_append_left _ (List.mem_singleton_self _)
  | @name n t normal =>
    rw [encode, encode, moves, no_moves normal.ofClosed, ← closed]
    have h : check policy shut (weakenClosed n (encode t)) = true :=
      map_ok (ρ := emptyRen sig _) (fun _ x _ => nomatch x) _ (accepted t)
    simp [h, literal]
  | lam _ ih =>
    rw [at_abs]
    exact List.mem_map.mpr ⟨_, ih, rfl⟩
  | appL _ ih =>
    rw [encode, moves]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩))
  | appR _ ih | drop _ ih =>
    rw [encode, moves]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
  | lift _ ih =>
    rw [encode, moves]
    dsimp only
    split
    · rename_i cond
      simp only [Bool.and_eq_true, List.isEmpty_iff] at cond
      have nil := cond.1
      rw [nil] at ih
      cases ih
    · exact List.mem_map.mpr ⟨_, ih, rfl⟩

theorem explains (t : SealedCode.Term n) (v : Raw n) (hit : v ∈ moves (encode t)) :
    ∃ u, SealedCode.Step t u ∧ v = encode u := by
  induction t with
  | var | sym | quote => rw [encode, moves] at hit; cases hit
  | lam b ih =>
    rw [at_abs] at hit
    obtain ⟨z, inside, rfl⟩ := List.mem_map.mp hit
    obtain ⟨u, h, rfl⟩ := ih z inside
    exact ⟨_, .lam h, rfl⟩
  | app f a l r =>
    rw [encode, moves] at hit
    simp only [List.mem_append, List.mem_map] at hit
    rcases hit with ((root | ⟨u, left, rfl⟩) | ⟨u, right, rfl⟩)
    · cases f with
      | lam b =>
        have eq : v = inst (encode b) (encode a) := List.mem_singleton.mp root
        exact ⟨_, .beta b a, eq.trans (instantiate b a)⟩
      | _ => cases root
    · obtain ⟨g, h, rfl⟩ := l _ left
      exact ⟨_, .appL h, rfl⟩
    · obtain ⟨b, h, rfl⟩ := r _ right
      exact ⟨_, .appR h, rfl⟩
  | @lift n t ih =>
    rw [encode, moves] at hit
    dsimp only at hit
    split at hit
    · rename_i cond
      simp only [Bool.and_eq_true, List.isEmpty_iff] at cond
      obtain ⟨b, rfl⟩ := extract ((safe_iff t).mp cond.2)
      have nb := reflect_normal b Fin.elim0 (stopped _ cond.1)
      have eq := List.mem_singleton.mp hit
      rw [← closed] at eq
      exact ⟨_, .name b nb, eq⟩
    · obtain ⟨z, inside, rfl⟩ := List.mem_map.mp hit
      obtain ⟨u, h, rfl⟩ := ih z inside
      exact ⟨_, .lift h, rfl⟩
  | @drop n t ih =>
    rw [encode, moves] at hit
    rcases List.mem_append.mp hit with root | inner
    · cases t with
      | quote b =>
        have eq : v = weakenClosed n (encode b) := List.mem_singleton.mp root
        exact ⟨_, .runQuote b, eq.trans (closed n b)⟩
      | lift b => exact ⟨_, .runLift b, List.mem_singleton.mp root⟩
      | _ => cases root
    · obtain ⟨z, inside, rfl⟩ := List.mem_map.mp inner
      obtain ⟨u, h, rfl⟩ := ih z inside
      exact ⟨_, .drop h, rfl⟩

theorem step_iff (t u : SealedCode.Term n) :
    encode u ∈ moves (encode t) ↔ SealedCode.Step t u := by
  constructor
  · intro h
    obtain ⟨v, step, eq⟩ := explains t _ h
    exact encode_injective eq ▸ step
  · exact lists_step

abbrev Reaches (t u : Raw n) :=
  Relation.ReflTransGen (fun x y : Raw n => y ∈ moves x) t u

theorem follows {t u : SealedCode.Term n} (h : SealedCode.Steps t u) :
    Reaches (encode t) (encode u) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (lists_step step)

theorem origin {t : SealedCode.Term n} {u : Raw n} (h : Reaches (encode t) u) :
    ∃ b, SealedCode.Steps t b ∧ u = encode b := by
  induction h with
  | refl => exact ⟨_, .refl, rfl⟩
  | tail _ step ih =>
    obtain ⟨a, route, rfl⟩ := ih
    obtain ⟨b, last, eq⟩ := explains a _ step
    exact ⟨b, route.tail last, eq⟩

/-- Only the starting tree has to be checked. Each legal continuation
and every join produced below still obey the field policy. -/
theorem preserves {t u : Raw n} (ok : check policy full t = true)
    (h : Reaches t u) : check policy full u = true := by
  obtain ⟨a, rfl⟩ := covers t ok
  obtain ⟨b, _, rfl⟩ := origin h
  exact accepted b

theorem confluent {t u v : Raw n} (ok : check policy full t = true)
    (left : Reaches t u) (right : Reaches t v) :
    ∃ w, Reaches u w ∧ Reaches v w ∧ check policy full w = true := by
  obtain ⟨a, rfl⟩ := covers t ok
  obtain ⟨b, h, rfl⟩ := origin left
  obtain ⟨c, g, rfl⟩ := origin right
  obtain ⟨d, l, r⟩ := SealedCode.church_rosser h g
  exact ⟨encode d, follows l, follows r, accepted d⟩

theorem unique_normal {t u v : Raw n} (ok : check policy full t = true)
    (left : Reaches t u) (right : Reaches t v)
    (stoppedU : moves u = []) (stoppedV : moves v = []) : u = v := by
  obtain ⟨a, rfl⟩ := covers t ok
  obtain ⟨b, h, rfl⟩ := origin left
  obtain ⟨c, g, rfl⟩ := origin right
  exact congrArg encode (SealedCode.normal_form_unique h g
    (stopped b stoppedU).no_step (stopped c stoppedV).no_step)

/-- The sealed representation is not a general operation to return
the syntax of the currently running closed program. -/
theorem no_self_name (t : Raw 0) (ok : check policy full t = true) :
    ¬ Reaches t (literal t) := by
  obtain ⟨a, rfl⟩ := covers t ok
  intro path
  obtain ⟨b, h, eq⟩ := origin path
  have same : weakenClosed 0 (encode a) = encode a :=
    (closed 0 a).trans (congrArg encode (SealedCode.Term.ofClosed_zero a))
  have target : encode (SealedCode.Term.quote a : SealedCode.Term 0) = encode b := by
    change literal (weakenClosed 0 (encode a)) = _
    rwa [same]
  exact SealedCode.no_self_code h (encode_injective target ▸ SealedCode.NamedIn.here)

end Mettapedia.OSLF.Binding.SealedCodePresentation
