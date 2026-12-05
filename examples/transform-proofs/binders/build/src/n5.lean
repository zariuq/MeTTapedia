example {D : Type} (h : D → D → D) : (fun x => h x x) = h x := rfl
