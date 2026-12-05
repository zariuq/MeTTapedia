example (p : Nat → Prop) : (∃ n, p n) → p n := fun h => h.elim (fun n hn => hn)
