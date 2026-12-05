example {D : Type} (f : D → D → D) : (fun y => (fun x => fun y' => f x y') y) = (fun y => fun y' => f y' y') := rfl
