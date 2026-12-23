module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Columns

/-!
# Frame reasoning for a serial computation

A state relation closed under composition is preserved throughout a
call if every elementary result respects it and each continuation stays
inside the certified fragment. This includes effects of failed searches
inside a collapse, even when later branches succeed.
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

structure Law (R : State → State → Prop) : Prop where
  refl (s : State) : R s s
  trans {s u t : State} : R s u → R u t → R s t

variable {p : Program} {s t : State} {c : Control} {R : State → State → Prop}
  {domain : Control → Prop} {n : Nat} {m : Use} {xs : List Atom}

def Rule (p : Program) (R : State → State → Prop) (domain : Control → Prop)
    {s : State} {c : Control} : Plan p s c → Prop
  | .stop _ => True
  | .result t _ _ => R s t
  | .jump d _ => domain d
  | .choose cs _ => ∀ x ∈ cs, domain x
  | .collect b e _ => domain (.evaluate b e)
  | .push d f _ => domain d ∧ ∀ u a cs, Finishes p s d u [a] →
      resumeOne u a f = some cs → ∀ x ∈ cs, domain x

def Safe (p : Program) (R : State → State → Prop) (domain : Control → Prop) :=
  ∀ c, domain c → ∀ s, Rule p R domain (plan p s c)

private theorem list (law : Law R)
    (ih : ∀ {m s c t xs}, domain c → eval p n m s c = .ok (t, xs) → R s t) :
    ∀ {m s cs t ys}, (∀ x ∈ cs, domain x) → sequence (eval p n) m s cs = .ok (t, ys) → R s t
  | _, _, [], _, _, _, run => by cases run; exact law.refl _
  | _, _, [_], _, _, all, run => ih (all _ List.mem_cons_self) run
  | .argument, _, _ :: _ :: _, _, _, _, impossible => by contradiction
  | .collect, _, c :: d :: rest, _, _, all, run => by
    rw [sequence] at run
    split at run
    · contradiction
    · rename_i u us first
      split at run
      · contradiction
      · rename_i v vs next
        cases run
        exact law.trans (ih (all _ List.mem_cons_self) first)
          (list law ih (fun x mem => all x (List.mem_cons_of_mem _ mem)) next)

private theorem executed (law : Law R)
    (ih : ∀ {m s c t xs}, domain c → eval p n m s c = .ok (t, xs) → R s t)
    (op : Plan p s c) (ok : Rule p R domain op)
    (run : execute (eval p n) m op = .ok (t,xs)) : R s t := by
  cases op with
  | stop => contradiction
  | result => cases run; exact ok
  | jump => exact ih ok run
  | choose => exact list law ih ok run
  | collect =>
    rw [execute] at run
    split at run
    · contradiction
    · rename_i u vs sub
      cases run
      exact ih ok sub
  | push d f enter =>
    rw [execute] at run
    split at run
    · contradiction
    · rename_i u vs sub
      obtain ⟨first, after⟩ := ok
      have early := ih first sub
      cases vs with
      | nil =>
        simp only [dispatch, resume, sequence, Except.ok.injEq, Prod.mk.injEq] at run
        obtain ⟨rfl, rfl⟩ := run
        exact early
      | cons a rest =>
        cases rest with
        | cons => contradiction
        | nil =>
          rw [dispatch, resume] at run
          split at run
          · rename_i cs hand
            exact law.trans early (list law ih (after u a cs ⟨n,.argument,sub⟩ hand) run)
          · contradiction

theorem preserves (law : Law R) (safe : Safe p R domain)
    (inside : domain c) (run : eval p n m s c = .ok (t,xs)) : R s t := by
  induction n generalizing m s c t xs with
  | zero => contradiction
  | succ n ih =>
    rw [eval] at run
    exact executed law (fun h eq => ih h eq) _ (safe c inside s) run

theorem through (law : Law R) (safe : Safe p R domain)
    (inside : domain c) (run : Finishes p s c t xs) : R s t := by
  obtain ⟨_,_,result⟩ := run
  exact preserves law safe inside result

end FrameRule

end Mettapedia.Languages.MeTTa.PeTTa.Serial
