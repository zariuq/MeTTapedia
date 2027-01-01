module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Effects

/-!
# The cost of the selected path decides construction

The capacity test below is exact, including in the presence of
nested binders, early handoffs and a branch with a much higher cost.
The static upper bound is sufficient to omit intermediate capacity
tests. The other direction uses the cost of the branch actually taken.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

variable {X : Type} {h : Heap} {env : X → Payload} {regs : X → Word} {limit : Nat}

theorem Build.executes (b : Build X) (valid : Bindings h env regs)
    (well : Layout h) (extent : h.used ≤ limit) (fits : limit < 2^61) :
    Effect h limit (b.read env) (b.run limit regs h) := by
  induction b generalizing h with
  | answer x => exact returned well extent (.answer (valid x))
  | back => exact returned well extent .back
  | atom a next ih => exact ih (valid.add (.atom a)) well extent
  | whole w next ih =>
    rw [read,run]
    have agrees := packed_word h w
    generalize pack w = p at agrees ⊢
    generalize inject w = v at agrees ⊢
    cases agrees with
    | absent => exact returned well extent .back
    | value ok => exact ih (valid.add ok) well extent
  | new args next ih =>
    rw [read,run]
    by_cases room : h.used + 2 + args.length ≤ limit
    · obtain ⟨after,pushed,layout,kept,consumed,more⟩ := make_env valid well args fits room
      rw [pushed]
      exact Effect.add kept (by rw [consumed,Nat.add_assoc])
        (ih more layout (consumed ▸ room))
    · rw [(make_none limit fits).mpr (show limit < h.used + 2 + args.length by omega)]
      apply no_space well extent
      simp only [Reading.charge]
      omega
  | same x lit _ _ yes no =>
    rw [read,run]
    by_cases eq : regs x = lit.word
    · rw [ite_eq_left eq,ite_eq_left ((equal_test (valid x) lit).mpr eq)]
      exact yes valid well extent
    · rw [ite_eq_right eq,ite_eq_right (mt (equal_test (valid x) lit).mp eq)]
      exact no valid well extent
  | openPart x bounded i _ _ yes no =>
    rw [read,run]
    have eq := projected (valid x) bounded i
    generalize projectWord h (regs x) i = code at eq ⊢
    generalize project (env x) i = item at eq ⊢
    cases eq with
    | absent => exact no valid well extent
    | value slot => exact yes (valid.add slot) well extent

theorem Build.fits_iff (b : Build X) (valid : Bindings h env regs)
    (well : Layout h) (extent : h.used ≤ limit) (fits : limit < 2^61) :
    (b.run limit regs h).status ≠ .full ↔ h.used + (b.read env).words ≤ limit := by
  rw [ne_eq,(b.executes valid well extent fits).full,Nat.not_lt]

theorem Build.reserved (b : Build X) (valid : Bindings h env regs)
    (well : Layout h) (room : h.used + b.room ≤ limit) (fits : limit < 2^61) :
    let out := b.run limit regs h
    out.privateHeap.used = h.used + (b.read env).words ∧
      Reflects out.privateHeap out.status (b.read env).result := by
  have within := b.within env
  exact (b.executes valid well (limit := limit) (by omega) fits).exactResult (by omega)

theorem Build.answers (b : Build X) (valid : Bindings h env regs)
    (well : Layout h) (extent : h.used ≤ limit) (fits : limit < 2^61)
    (x : Payload) :
    let out := b.run limit regs h
    (∃ w, out.status = .answer w ∧ Holds out.privateHeap w x) ↔
      (b.read env).result = some x ∧ h.used + (b.read env).words ≤ limit := by
  have law := b.executes valid well extent fits
  dsimp only
  constructor
  · rintro ⟨w,ans,root⟩
    have room := (b.fits_iff valid well extent fits).mp (by rw [ans];simp)
    have value := (law.exactResult room).2
    rw [ans] at value
    generalize (b.read env).result = r at value ⊢
    cases value with
    | answer encoded => exact ⟨congrArg some (encoded.unique root),room⟩
  · rintro ⟨ans,room⟩
    have value := (law.exactResult room).2
    rw [ans] at value
    generalize (b.run limit regs h).status = r at value ⊢
    cases value with
    | answer encoded => exact ⟨_,rfl,encoded⟩

end Mettapedia.Machines.TIsa.EquationCompiler.Records
