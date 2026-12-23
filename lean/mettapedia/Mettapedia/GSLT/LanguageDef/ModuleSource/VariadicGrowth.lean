module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicSelection

/-!
# Reindexing finite families of simultaneous binders

Adding a client may change the checking positions of old clients.
A position is local to a reading. Its invariant is the family name
together with the shapes of all its fields. This file derives the
change of positions directly from successful source readings.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open JudgmentTelescopes (Library)
open LbnfDecode (Decode)

variable {α β : Type}

private theorem option_image {xs : List α} {f : α → Option β} {ys : List β}
    (pass : xs.mapM f = some ys) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases pass; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at pass
    cases first : f x with
    | none => rw [first] at pass; cases pass
    | some z =>
      rw [first] at pass
      cases rest : xs.mapM f with
      | none => rw [rest] at pass; cases pass
      | some zs =>
        rw [rest] at pass
        change some (z::zs) = some ys at pass
        cases pass
        simp only [List.mem_cons,ih rest]
        constructor
        · rintro (rfl | ⟨v,h,s⟩)
          · exact ⟨x,Or.inl rfl,first⟩
          · exact ⟨v,Or.inr h,s⟩
        · rintro ⟨v,(rfl|h),s⟩
          · exact Or.inl (Option.some.inj (s.symm.trans first))
          · exact Or.inr ⟨v,h,s⟩

private theorem decode_image {xs : List α} {f : α → Decode β} {ys : List β}
    (pass : xs.mapM f = .ok ys) :
    (∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = .ok y) ∧ (∀ x ∈ xs, ∃ y, f x = .ok y) := by
  induction xs generalizing ys with
  | nil => cases pass; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at pass
    cases first : f x with
    | error err => rw [first] at pass; cases pass
    | ok z =>
      rw [first] at pass
      cases rest : xs.mapM f with
      | error err => rw [rest] at pass; cases pass
      | ok zs =>
        rw [rest] at pass
        change Except.ok (z::zs) = (Except.ok ys : Decode _) at pass
        cases pass
        obtain ⟨hit,total⟩ := ih rest
        constructor
        · intro y
          simp only [List.mem_cons,hit]
          constructor
          · rintro (rfl | ⟨v,h,s⟩)
            · exact ⟨x,Or.inl rfl,first⟩
            · exact ⟨v,Or.inr h,s⟩
          · rintro ⟨v,(rfl|h),s⟩
            · exact Or.inl (Except.ok.inj (s.symm.trans first))
            · exact Or.inr ⟨v,h,s⟩
        · intro v m
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨z,first⟩
          exact total v m

def Family.needed (d : Family) (uses : List Judgments.Call) (k : Key) : Prop :=
  match d with
  | .fixed h => k = (h.name,[])
  | .indexed _ => ∃ c ∈ uses, c.head = d.name ∧ d.atUse c.args = some k

theorem Family.needed_iff {d : Family} {uses : List Judgments.Call}
    {ks : List Key} (read : d.keys uses = .ok ks) (k : Key) :
    k ∈ ks ↔ d.needed uses k := by
  cases d with
  | fixed h => cases read; exact List.mem_singleton
  | indexed j =>
    simp only [keys] at read
    split at read
    · rename_i ks' h
      split at read
      · contradiction
      · change Except.ok ks'.eraseDups = (Except.ok ks : Decode _) at read
        cases read
        rw [List.mem_eraseDups,option_image h]
        simp only [List.mem_filter,beq_iff_eq,needed,and_assoc]
    · contradiction

theorem support_exact {fs : List Family} {uses : List Judgments.Call} {s : Support}
    (read : support fs uses = .ok s) :
    s.families = fs ∧ ∀ k, k ∈ s.keys ↔ ∃ d ∈ fs, d.needed uses k := by
  unfold support at read
  split at read
  · cases formed : fs.mapM (·.keys uses) with
    | error e => rw [formed] at read; cases read
    | ok lists =>
      rw [formed] at read
      dsimp only [bind,Except.bind] at read
      split at read
      · cases read
        refine ⟨rfl,fun k => ?_⟩
        rw [List.mem_flatten]
        constructor
        · rintro ⟨l,m,h⟩
          obtain ⟨d,f,ok⟩ := ((decode_image formed).1 l).mp m
          exact ⟨d,f,(Family.needed_iff ok k).mp h⟩
        · rintro ⟨d,f,h⟩
          obtain ⟨ks,ok⟩ := (decode_image formed).2 d f
          exact ⟨ks,((decode_image formed).1 ks).mpr ⟨d,f,ok⟩,(Family.needed_iff ok k).mpr h⟩
      · contradiction
  · contradiction

end Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic
