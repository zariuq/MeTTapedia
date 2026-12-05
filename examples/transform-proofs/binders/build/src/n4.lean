example {D : Type} (f g : D → D) : (fun x => (fun y => g y) (f x)) = (fun x => g x) := rfl
