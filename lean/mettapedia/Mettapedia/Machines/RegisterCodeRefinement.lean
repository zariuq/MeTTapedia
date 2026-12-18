module

public import Mettapedia.Machines.RegisterCode

/-!
# Checked register regions with a source fallback

Lowering an entire region is often conditional: exact arithmetic can
leave a word, or a head can lose the single applicable definition that
was visible at preparation. A restriction may decline either operation
or entry, but a successful answer must still be a source answer.
The recursion parameter below is call depth, not a physical step count.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.Refinement

variable {V L O P H : Type}

/-- Success must be preserved; refusal says nothing about the source. -/
def Extends {α : Type} (small large : Option α) : Prop :=
  ∀ x, small = some x → large = some x

theorem Extends.refl {α : Type} (a : Option α) : Extends a a :=
  fun _ h => h

theorem Extends.map {α β : Type} {s t : Option α}
    (h : Extends s t) (f : α → β) : Extends (s.map f) (t.map f) := by
  intro b he
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
  rw [h _ ha]
  rfl

theorem Extends.bind {α β : Type} {s t : Option α} {f g : α → Option β}
    (h : Extends s t) (point : ∀ a, Extends (f a) (g a)) :
    Extends (s.bind f) (t.bind g) := by
  intro b he
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp he
  rw [h _ ha]
  exact point a b hb

structure Fragment (S : Sem V L O P H) where
  operation : O → List V → Option V
  select : H → List V → Option (Entered V L O P H)
  exact_op : ∀ o vs, Extends (operation o vs) (S.op o vs)
  exact_entry : ∀ h vs, Extends (select h vs) (S.enter h vs)

variable {S : Sem V L O P H} (F : Fragment S)

def engine : Sem V L O P H := { S with op := F.operation, enter := F.select }

theorem entered (good : EntersScoped S) : EntersScoped (engine F) :=
  fun h vs e he => good h vs e (F.exact_entry h vs e he)

section Body
variable (f g : H → List V → Option V)

mutual
theorem node (calls : ∀ h vs, Extends (f h vs) (g h vs)) : ∀ e : Node L O P H, ∀ r : Regs V,
    Extends (eval (engine F) f r e) (eval S g r e)
  | .lit _, _ => .refl _
  | .slot _, _ => .refl _
  | .op o es, r => by
    rw [eval, eval]
    exact (args calls es r).bind fun a => (F.exact_op o a.1).map _
  | .ite c t e, r => by
    rw [eval, eval]
    apply (node calls c r).bind
    intro a
    apply (Extends.refl _).bind
    intro b
    cases b
    · exact node calls e _
    · exact node calls t _
  | .bind c _ b, r => by
    rw [eval, eval]
    exact (node calls c r).bind fun _ => (Extends.refl _).bind fun st => node calls b st
  | .call h es, r => by
    rw [eval, eval]
    exact (args calls es r).bind fun a => (calls h a.1).map _

theorem args (calls : ∀ h vs, Extends (f h vs) (g h vs)) : ∀ es : List (Node L O P H), ∀ r : Regs V,
    Extends (evalList (engine F) f r es) (evalList S g r es)
  | [], _ => .refl _
  | e :: es, r => by
    rw [evalList, evalList]
    exact (node calls e r).bind fun a => (args calls es a.2).map _
end

end Body

theorem calls_refine (n : ℕ) (h : H) (vs : List V) :
    Extends (nodeAnswer (engine F) n h vs) (nodeAnswer S n h vs) := by
  induction n generalizing h vs with
  | zero => exact .refl _
  | succ n ih =>
    rw [nodeAnswer, nodeAnswer]
    apply (F.exact_entry h vs).bind
    intro e
    exact (node F _ _ ih e.body e.regs).map _

variable (fuses : O → Nat → Bool) (junk : Nat → H → List V → Regs V)

theorem code_refines (good : EntersScoped S) (n : ℕ) (h : H) (vs : List V) :
    Extends (codeAnswer (engine F) fuses junk n h vs) (nodeAnswer S n h vs) := by
  rw [codeAnswer_eq_nodeAnswer (engine F) fuses (entered F good) junk n]
  exact calls_refine F n h vs

/-- Try the generated code with the original call inputs. On decline
the source restarts at the region boundary, not at program entry. -/
def dispatch (n : ℕ) (h : H) (vs : List V) :=
  match codeAnswer (engine F) fuses junk n h vs with
  | some v => some v
  | none => nodeAnswer S n h vs

theorem dispatch_exact (good : EntersScoped S) (n : ℕ) (h : H) (vs : List V) :
    dispatch F fuses junk n h vs = nodeAnswer S n h vs := by
  unfold dispatch
  split
  · rename_i v result
    exact (code_refines F fuses junk good n h vs v result).symm
  · rfl

/-- Revise equation selection independently of the scalar operations. -/
def revise (S : Sem V L O P H) (lookup : H → List V → Option (Entered V L O P H)) :=
  {S with enter := lookup}

variable (lookup : H → List V → Option (Entered V L O P H))
    (reads : H → Prop)

/-- What can be retained across an edit: all enters in the accelerated
region are accounted for by the read set, and lookup there is unchanged. -/
def revalidate (cover : ∀ h vs e, F.select h vs = some e → reads h)
    (same : ∀ h, reads h → S.enter h = lookup h) : Fragment (revise S lookup) where
  operation := F.operation
  select := F.select
  exact_op := F.exact_op
  exact_entry h vs e selected := by
    change lookup h vs = some e
    rw [← same h (cover h vs e selected)]
    exact F.exact_entry h vs e selected

theorem reuse (good : EntersScoped (revise S lookup))
    (cover : ∀ h vs e, F.select h vs = some e → reads h)
    (same : ∀ h, reads h → S.enter h = lookup h)
    (n : ℕ) (h : H) (vs : List V) :
    (match codeAnswer (engine F) fuses junk n h vs with
     | some v => some v
     | none => nodeAnswer (revise S lookup) n h vs) = nodeAnswer (revise S lookup) n h vs := by
  have fresh := code_refines (revalidate F lookup reads cover same) fuses junk good n h vs
  change Extends (codeAnswer (engine F) fuses junk n h vs) _ at fresh
  split
  · rename_i v result
    exact (fresh v result).symm
  · rfl

end Mettapedia.Machines.RegisterCode.Refinement
