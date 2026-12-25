module

public import Mettapedia.Machines.AssignableArguments.LayersOfLog

/-!
# Registers that a machine may forget

What only those registers lead to that the rest of the program never mentions is garbage.
`ForgottenRegisters` says so of the model. Here it is said of the machine with layers, and so for
every program, whatever it stores for good.

* `Layered.Forgotten.outs_eq`: a machine that has forgotten such registers gives the same outputs.
  The computation forgets some, and each open alternative its own.
* `Carried.forget`: when of two machines that find the same the one forgets registers, the other may
  forget them as well, and they still find the same. So it does not matter whether a machine forgets
  before or after a collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F C : Type u}

/-! ## An operation goes by the values of the registers that it mentions -/

section Values

variable {c c' : State F} {op : Op F}

theorem written_of_values (value : ∀ x ∈ op.mentions, c'.value x = c.value x) :
    written c' op = written c op := by
  cases op with
  | bind x y => simp only [written, value x (.head _), value y (.tail _ (.head _))]
  | assign undone x i y => simp only [written, value x (.head _)]
  | _ => rfl

theorem Rule.raises_of_values (rule : Rule F) (out : (step c' op).2 = (step c op).2)
    (value : ∀ x ∈ op.mentions, c'.value x = c.value x) : rule.raises c' op = rule.raises c op := by
  have stored : op.stored c' = op.stored c := by
    unfold Op.stored
    rw [out]
    cases stores : op.stores with
    | none => rfl
    | some x => simp only [Option.bind_some, value x (Op.mentions_of_stores stores)]
  unfold Rule.raises refersBack
  rw [stored, written_of_values value]

/-- What goes along with the alternatives changes only when one is saved, retried or cut. -/
theorem Op.along_free {α : Type*} (op : Op F) (free : ¬ op.Controls) (table : α × List α) :
    op.along table = table := by
  cases op with
  | save | retry | cut => exact (free trivial).elim
  | _ => rfl

theorem along_free {α : Type*} {ops : List (Op F)} (free : ∀ op ∈ ops, ¬ op.Controls)
    (table : α × List α) : along ops table = table := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 free
    exact (congrArg (along rest) (op.along_free now table)).trans (ih later)

/-- And until then the same registers are gone. -/
theorem spares_free {gone : Gone} {ops : List (Op F)} (free : ∀ op ∈ ops, ¬ op.Controls) :
    Spares gone ops ↔ ∀ x ∈ ops.flatMap Op.mentions, ¬ gone.1 x := by
  induction ops with
  | nil => exact ⟨fun _ => nofun, fun _ => trivial⟩
  | cons op rest ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 free
    rw [Spares, op.along_free now, ih later, List.flatMap_cons, List.forall_mem_append]

end Values

/-! ## Machines with forgotten registers -/

/-- The layers when each alternative has forgotten what is gone for it. -/
inductive LayersForgot : List (ℕ → Prop) → List (Layer F C) → List (Layer F C) → Prop
  | nil : LayersForgot [] [] []
  | cons {gone : ℕ → Prop} {later : List (ℕ → Prop)} {e : Layer F C} {regs' : List (Ref F)}
      {ls ls' : List (Layer F C)} : Forgot gone e.regs regs' → LayersForgot later ls ls' →
      LayersForgot (gone :: later) (e :: ls) ({e with regs := regs'} :: ls')

/-- The machine `l` when the computation and each alternative have forgotten what is gone. -/
inductive Layered.Forgotten (gone : Gone) (l : Layered F) : Layered F → Prop
  | intro {regs' : List (Ref F)} {layers' : List (Layer F)} : Forgot gone.1 l.regs regs' →
      LayersForgot gone.2 l.layers layers' →
      Forgotten gone l {l with regs := regs', layers := layers'}

section Forgotten

variable {gone : Gone} {later : List (ℕ → Prop)} {l l' : Layered F} {ls ls' : List (Layer F C)}

theorem LayersForgot.recorded (forgot : LayersForgot later ls ls') (bar w : ℕ)
    (content : Option C) :
    LayersForgot later (record bar w content ls) (record bar w content ls') := by
  cases forgot with
  | nil => exact .nil
  | cons regs rest => exact .cons regs rest

theorem LayersForgot.cut (forgot : LayersForgot later ls ls') (tidy : Bool) (bar : ℕ) :
    LayersForgot (later.drop 1) (cutNewest tidy bar ls) (cutNewest tidy bar ls') := by
  cases forgot with
  | nil => exact .nil
  | cons _ rest => cases rest with
    | nil => exact .nil
    | cons regs rest => exact .cons regs rest

theorem LayersForgot.cuts (forgot : LayersForgot later ls ls') (tidy : Bool) (bar n : ℕ) :
    LayersForgot (later.drop n) ((cutNewest tidy bar)^[n] ls) ((cutNewest tidy bar)^[n] ls') := by
  induction n generalizing later ls ls' with
  | zero => exact forgot
  | succ n ih =>
    have next := ih (forgot.cut tidy bar)
    rw [List.drop_drop, Nat.add_comm] at next
    exact next

/-- What the program may mention has the same value in both, and so the operation writes the same. -/
theorem Layered.Forgotten.written_eq (same : l.Forgotten gone l') {op : Op F}
    (used : ∀ x ∈ op.mentions, ¬ gone.1 x) : written l'.state op = written l.state op := by
  cases same with | @intro regs' _ regs _ =>
  have views : AssignableArguments.Forgotten (gone.1, []) l.state
    (View.state {l.toView with regs := regs'}) := .intro regs .nil
  exact written_of_values fun x mem => views.value (used x mem)

/-- An operation that mentions nothing that is gone does the same in both. -/
theorem Layered.Forgotten.of_step (same : l.Forgotten gone l') (op : Op F)
    (used : ∀ x ∈ op.mentions, ¬ gone.1 x) :
    l'.out op = l.out op ∧ (l.step op).Forgotten (op.along gone) (l'.step op) := by
  obtain ⟨now, later⟩ := gone
  obtain ⟨c, ls, bar, rule, tidy⟩ := l
  cases same with | @intro regs' layers' regs layers =>
  by_cases controls : op.Controls
  · cases op with
    | save => exact ⟨rfl, .intro regs (.cons regs layers)⟩
    | retry =>
      cases layers with
      | nil => exact ⟨rfl, .intro regs .nil⟩
      | cons first rest => exact ⟨rfl, .intro first rest⟩
    | cut n => exact ⟨rfl, .intro regs (layers.cuts tidy bar n)⟩
    | _ => exact controls.elim
  · let l : Layered F := ⟨c, ls, bar, rule, tidy⟩
    let l' : Layered F := {l with regs := regs', layers := layers'}
    have stays : ∀ later, op.along (now, later) = (now, later) := fun _ => op.along_free controls _
    have views : AssignableArguments.Forgotten (now, []) l.state l'.state := .intro regs .nil
    have value : ∀ x ∈ op.mentions, l'.state.value x = l.state.value x :=
      fun x mem => views.value (used x mem)
    obtain ⟨next, out⟩ := views.of_step op used
    obtain ⟨out₀, eq⟩ := l.step_of_free controls
    obtain ⟨out₀', eq'⟩ := l'.step_of_free controls
    have recorded : ∀ wrote, LayersForgot later (l.recorded wrote) (l'.recorded wrote) := by
      rintro (_ | ⟨w, _ | _⟩)
      · exact layers
      · exact layers
      · exact layers.recorded ..
    refine ⟨out₀'.trans (out.trans out₀.symm), ?_⟩
    show Layered.Forgotten _ (l.step op) (l'.step op)
    rw [eq, eq', written_of_values value, Rule.raises_of_values _ out value, stays]
    rw [stays] at next
    generalize (AssignableArguments.step l.state op).1 = d at next
    generalize (AssignableArguments.step l'.state op).1 = d' at next
    cases next with | intro regs _ => exact .intro regs (recorded _)

/-- **A program that never mentions what is gone runs alike in both**, and it gives the same outputs. -/
theorem Layered.Forgotten.after (same : l.Forgotten gone l') {ops : List (Op F)}
    (spares : Spares gone ops) : l'.outs ops = l.outs ops ∧
      (l.after ops).Forgotten (along ops gone) (l'.after ops) := by
  induction ops generalizing gone l l' with
  | nil => exact ⟨rfl, same⟩
  | cons op rest ih =>
    obtain ⟨out, next⟩ := same.of_step op spares.1
    exact (ih next spares.2).imp_left (congrArg₂ List.cons out)

theorem Layered.Forgotten.outs_eq (same : l.Forgotten gone l') {ops : List (Op F)}
    (spares : Spares gone ops) : l'.outs ops = l.outs ops := (same.after spares).1

/-- What is left when a program ends: no registers and no alternatives. -/
def Layered.ended (l : Layered F) : Layered F := {l with regs := [], layers := []}

/-- At the end the two are one. -/
theorem Layered.Forgotten.ended (same : l.Forgotten gone l') : l'.ended = l.ended := by
  cases same
  rfl

/-- Who forgets twice has forgotten both. -/
theorem LayersForgot.trans {later' : List (ℕ → Prop)} {ls'' : List (Layer F C)}
    (first : LayersForgot later ls ls') (second : LayersForgot later' ls' ls'') :
    LayersForgot (List.zipWith (fun p q x => p x ∨ q x) later later') ls ls'' ∧
      later.length = later'.length := by
  induction first generalizing later' ls'' with
  | nil => cases second; exact ⟨.nil, rfl⟩
  | cons regs _ ih =>
    cases second with | cons regs' rest =>
    exact (ih rest).imp (.cons (regs.trans regs')) (congrArg Nat.succ)

theorem Layered.Forgotten.trans {gone' : Gone} {l'' : Layered F} (first : l.Forgotten gone l')
    (second : l'.Forgotten gone' l'') :
    l.Forgotten (gone.or gone') l'' ∧ gone.2.length = gone'.2.length := by
  cases first with | intro regs layers =>
  cases second with | intro regs' layers' =>
  exact (layers.trans layers').imp_left (.intro (regs.trans regs'))

/-- A machine that has forgotten nothing. -/
theorem Layered.forgotten_nothing (l : Layered F) :
    ∃ gone, (∀ ops : List (Op F), Spares gone ops) ∧ l.Forgotten gone l := by
  have layers : ∀ ls : List (Layer F), LayersForgot (ls.map fun _ _ => False) ls ls := fun ls => by
    induction ls with
    | nil => exact .nil
    | cons e _ ih => exact .cons ⟨rfl, fun _ => .inl rfl⟩ ih
  exact ⟨(fun _ => False, l.layers.map fun _ _ => False), spares_nothing _ (by simp),
    .intro ⟨rfl, fun _ => .inl rfl⟩ (layers _)⟩

/-- And following variables ends as before, since less is read. -/
theorem Layered.Forgotten.follows (same : l.Forgotten gone l') {ops : List (Op F)}
    (spares : Spares gone ops) (ends : l.Follows ops) : l'.Follows ops := by
  induction ops generalizing gone l l' with
  | nil => trivial
  | cons op rest ih =>
    refine ⟨fun r read => ?_, ih (same.of_step op spares.1).2 spares.2 ends.2⟩
    cases same with | intro regs _ =>
    cases r with
    | var v => exact ends.1 _ (regs.reads (c := l.state) read)
    | shared => exact ⟨_, _, .shared⟩
    | located => exact ⟨_, _, .located⟩

/-- The machine with a log, when its state has forgotten registers. -/
theorem ForgotLater.layers {live live' : List (Choice F)} (forgot : ForgotLater later live live')
    (takes : ℕ → ℕ → ℕ → ℕ → Bool) (log : List ((_ : ℕ) × Option C)) (top : ℕ) {owns : List ℕ}
    (length : owns.length = live.length) :
    LayersForgot later (layersOf takes log top live owns) (layersOf takes log top live' owns) := by
  induction forgot generalizing top owns with
  | nil => cases owns with
    | nil => exact .nil
    | cons => cases length
  | cons regs _ ih => cases owns with
    | nil => cases length
    | cons => exact .cons regs (ih _ (Nat.succ.inj length))

end Forgotten

/-! ## Both forget -/

section Both

variable {m : Moves F} {bare : F → ℕ → Prop} {now found : ℕ → Prop} {later : List (ℕ → Prop)}
  {regs₀ regs regs' : List (Ref F)} {c₀ c : View F} {ls₀ ls ls' : List (Layer F)} {bar₀ bar : ℕ}

/-- A term in which no variable and no location stands corresponds to itself, after all moves. -/
theorem Moves.Sends.fixed (m : Moves F) (bare : F → ℕ → Prop) :
    ∀ r : Ref F, r.fixed = true → m.Sends bare r r
  | .var _, fixed => nomatch fixed
  | .located f cells, fixed => by
    cases cells with
    | nil => exact .located rfl nofun
    | cons => cases fixed
  | .shared f args, fixed => .shared rfl fun i r r' at_i at_i' =>
    Option.some.inj (at_i.symm.trans at_i') ▸
      Moves.Sends.fixed m bare r (Ref.fixed_of_mem fixed (List.mem_of_getElem? at_i))
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? at_i)
  simp only [Ref.shared.sizeOf_spec]
  omega

theorem Forgot.sends (rel : List.Forall₂ (m.Sends bare) regs₀ regs) (forgot : Forgot now regs regs') :
    ∃ regs₀', Forgot now regs₀ regs₀' ∧ List.Forall₂ (m.Sends bare) regs₀' regs' := by
  induction rel generalizing now regs' with
  | nil => cases regs' with
    | nil => exact ⟨[], ⟨rfl, fun _ => .inl rfl⟩, .nil⟩
    | cons => cases forgot.1
  | @cons r₀ r _ _ sends _ ih => cases regs' with
    | nil => cases forgot.1
    | cons r' _ =>
      obtain ⟨rest, others, rel⟩ := ih (now := fun x => now (x + 1))
        ⟨Nat.succ.inj forgot.1, fun x => forgot.2 (x + 1)⟩
      obtain ⟨first, sends, which⟩ : ∃ first, m.Sends bare first r' ∧
          (first = r₀ ∨ now 0 ∧ first.fixed = true) := by
        rcases forgot.2 0 with same | ⟨gone, fixed⟩
        · exact ⟨r₀, Option.some.inj same ▸ sends, .inl rfl⟩
        · exact ⟨r', .fixed _ _ r' (fixed r' rfl), .inr ⟨gone, fixed r' rfl⟩⟩
      exact ⟨first :: rest, ⟨congrArg Nat.succ others.1, fun
        | 0 => which.imp (congrArg some) fun ⟨gone, fixed⟩ =>
          ⟨gone, fun _ eq => Option.some.inj eq ▸ fixed⟩
        | x + 1 => others.2 x⟩, .cons sends rel⟩

/-- **What one of two machines forgets, the other may forget too**, and they still find the same. -/
theorem Carried.forget (carried : Carried bare bar₀ bar m found c₀ c ls₀ ls)
    (regs : Forgot now c.regs regs') (layers : LayersForgot later ls ls') :
    ∃ regs₀' ls₀', Forgot now c₀.regs regs₀' ∧ LayersForgot later ls₀ ls₀' ∧
      Carried bare bar₀ bar m found {c₀ with regs := regs₀'} {c with regs := regs'} ls₀' ls' := by
  induction carried generalizing now later regs' ls' with
  | last fits alike le le' =>
    cases layers
    obtain ⟨regs₀', forgot, rel⟩ := regs.sends alike.regs
    exact ⟨regs₀', [], forgot, .nil, .last fits {alike with regs := rel} le le'⟩
  | more fits alike wider returns _ ih =>
    cases layers with | cons first rest =>
    obtain ⟨regs₀', forgot, rel⟩ := regs.sends alike.regs
    obtain ⟨_, _, first', rest', next⟩ := ih first rest
    exact ⟨regs₀', _, forgot, .cons first' rest', .more fits {alike with regs := rel} wider
      ⟨returns.bound, returns.bound', returns.level, returns.undo, returns.known, returns.known',
        returns.replaced, returns.inserted⟩ next⟩

end Both

end Mettapedia.Machines.AssignableArguments
