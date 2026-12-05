example {D : Type} (f : D → D → D) (g : D → D) (a : D) : (fun x => f x x) (g a) = f (g a) a := rfl
