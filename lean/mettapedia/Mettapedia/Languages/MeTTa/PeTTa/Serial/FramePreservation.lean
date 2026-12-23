module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameSyntax

/-!
# Preservation of protected spaces and cells

A successful source invocation cannot affect any space or cell
outside its permissions. A dispatcher called by the same client is
subject to the same restriction through all further calls.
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

variable {p : Program} {perm : Permission} {s t : State} {b : Subst} {head : String}
  {es vs : List Atom} {keys : List String} {n i : Nat} {e : Atom}

private theorem headed_rule (saved : Protected perm keys b)
    (checked : allowedArgs p perm keys (demand perm head) es &&
      es.all (checks p perm n keys)) :
    Rule p (Preserved perm) (Within p perm) (headed p s b head es) := by
  obtain ⟨ok, arg⟩ := Bool.and_eq_true_iff.mp checked
  have rest : ∀ a ∈ es, Covered p perm b a :=
    fun a mem => ⟨n,keys,saved,List.all_eq_true.mp arg a mem⟩
  unfold headed
  split
  · split
    · exact Within.args (authorize saved ok) rest
    · exact Within.args trivial
        (List.forall_mem_cons.mpr ⟨⟨1,keys,saved,rfl⟩,rest⟩)
  · trivial

private theorem data_rule (saved : Protected perm keys b)
    (shape : ∀ head rest, es ≠ .symbol head :: rest)
    (ok : es.all (checks p perm n keys) = true) :
    Rule p (Preserved perm) (Within p perm) (data p s b es shape) :=
  Within.args trivial (fun a mem => ⟨n,keys,saved,List.all_eq_true.mp ok a mem⟩)

private theorem child {c : Control} (ok : Within p perm c) :
    ∀ x ∈ [c], Within p perm x := by simpa

theorem expression_rule (saved : Protected perm keys b)
    (ok : inspect p perm (checks p perm n) keys e = true) :
    Rule p (Preserved perm) (Within p perm) (expressionPlan p s b e) := by
  unfold expressionPlan
  split
  · exact (law perm).refl _
  · exact (law perm).refl _
  · exact (law perm).refl _
  · rename_i pat arg body
    simp only [inspect,Bool.and_eq_true] at ok
    refine ⟨.expr ⟨n, keys, saved, ok.1⟩, ?_⟩
    intro u a cs evaluated moved
    cases moved
    cases matched : SpaceSemantics.matchBinding b pat a with
    | none => simp
    | some bound => exact child (.expr ⟨n,_,saved.bind matched evaluated,ok.2⟩)
  · split
    · rename_i fail
      simp [inspect,fail] at ok
    · rename_i nested parsed
      simp only [inspect,parsed,Option.any_some] at ok
      exact Within.expr ⟨n,keys,saved,ok⟩
  · split
    · rename_i fail
      simp [inspect,fail] at ok
    · rename_i cases parsed
      simp only [inspect,parsed,Option.any_some,Bool.and_eq_true,List.all_eq_true] at ok
      refine ⟨.expr ⟨n,keys,saved,ok.1⟩,?_⟩
      intro u a cs _ moved
      cases moved
      cases selected : SpaceSemantics.selectCase b a cases with
      | none => simp
      | some pair =>
        obtain ⟨bound, body⟩ := pair
        obtain ⟨pat, m, matched⟩ := selected_row selected
        exact child (.expr ⟨n,keys,saved.extend (SpaceSemantics.matchValue_lookup_extends matched),
          ok.2 _ m⟩)
  · simp only [inspect,Bool.and_eq_true] at ok
    refine ⟨.expr ⟨n,keys,saved,ok.1.1⟩,?_⟩
    intro u a cs _ moved
    cases moved
    refine child (.expr ⟨n,keys,saved,?_⟩)
    split
    · exact ok.1.2
    · exact ok.2
  · simp only [inspect] at ok
    exact Within.expr ⟨n,keys,saved,ok⟩
  · simp only [inspect,List.all_eq_true] at ok
    intro c occurs
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp occurs
    exact .expr ⟨n,keys,saved,ok x mem⟩
  · exact (law perm).refl _
  · exact (law perm).refl _
  · simp only [inspect,Bool.and_eq_true] at ok
    refine ⟨.expr ⟨n,keys,saved,ok.1⟩,?_⟩
    intro u a cs _ moved
    simp only [resumeOne,Option.map_eq_some_iff] at moved
    obtain ⟨rows, _, rfl⟩ := moved
    intro c occurs
    obtain ⟨row, _, rowMatch⟩ := List.mem_filterMap.mp occurs
    obtain ⟨bound, matched, rfl⟩ := Option.map_eq_some_iff.mp rowMatch
    exact .expr ⟨n,keys,saved.extend (SpaceSemantics.matchValue_lookup_extends matched),ok.2⟩
  · apply headed_rule (n := n) saved
    rw [inspect] at ok <;> assumption
  · exact data_rule (n := n) saved _ ok
  · exact data_rule (n := n) saved _ ok
  · exact data_rule (n := n) saved _ ok
  · exact data_rule (n := n) saved _ ok

private theorem args_rule {target : Eval.Target}
    (ok : Authorized p perm b target (e::es) vs)
    (covered : ∀ a ∈ e::es, Covered p perm b a) :
    Rule p (Preserved perm) (Within p perm) (nextArgument p s b target e es vs i) := by
  have rest : ∀ a ∈ es, Covered p perm b a :=
    fun a mem => covered _ (List.mem_cons_of_mem _ mem)
  unfold nextArgument
  split
  · refine ⟨.data _, ?_⟩
    intro u a cs seen moved
    have result : Agrees p .argument s (.returned (applySubst b e)) s [applySubst b e] :=
      ⟨.refl _, fun _ _ => .refl _⟩
    obtain ⟨_, eq⟩ := seen.identify result
    cases eq
    cases moved
    exact child (.args (ok.next .raw) rest)
  · refine ⟨.expr (covered e List.mem_cons_self), ?_⟩
    intro u a cs seen moved
    cases moved
    exact child (.args (ok.next (.eval seen)) rest)

theorem Certified.safe (cert : Certified p perm) : Safe p (Preserved perm) (Within p perm) := by
  intro c ok s
  cases ok with
  | data => exact (law perm).refl _
  | expr covered =>
    obtain ⟨n, keys, saved, checked⟩ := covered
    cases n with
    | zero => contradiction
    | succ n => exact expression_rule (n := n) saved checked
  | @args b target rest values i allowed covered =>
    cases rest with
    | cons => exact args_rule allowed covered
    | nil =>
      cases target with
      | data => exact (law perm).refl _
      | function => exact cert.application allowed.full

theorem Certified.invoke (cert : Certified p perm)
    (admissible : allows perm (demand perm head) vs = true)
    (run : Invokes p s head vs t es) : Preserved perm s t := by
  obtain ⟨env,i,call⟩ := run
  have ok : Authorized p perm env (.function head) [] vs := by
    cases vs <;> simpa [Authorized] using admissible
  exact through (law perm) cert.safe (.args ok (by simp)) call

theorem Certified.compute (cert : Certified p perm) (ok : Covered p perm b e)
    (run : Computes p s b e t es) : Preserved perm s t :=
  through (law perm) cert.safe (.expr ok) run

end FrameRule

end Mettapedia.Languages.MeTTa.PeTTa.Serial
