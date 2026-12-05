example {D : Type} (f g : D → D → D) (a b : D) (hyp : a = b) : (fun x => f a (g x a)) = (fun x => f a (g x b)) := Eq.rec (motive := fun z _ => (fun x => f a (g x a)) = (fun x => f z (g x a))) rfl hyp
