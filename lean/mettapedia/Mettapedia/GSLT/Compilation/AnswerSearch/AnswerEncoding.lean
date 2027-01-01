module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking

/-!
# Changing the representation of answers

Each value is sent once. A continuation must recover the sent value
before proceeding. A collection decoder must recover every occurrence,
regardless of order. Unreadable arguments have no branch. The image
theorem rules them out on every recursive path, also on unfinished ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w
variable {Q : Type u} {V : Type v} {W : Type w}

structure Encoding (V : Type v) (W : Type w) where
  send : V → W
  read : W → Option V
  recover : ∀ x, read (send x) = some x

namespace Encoding

variable (E : Encoding V W)

theorem faithful : Function.Injective E.send := by
  intro x y h
  exact Option.some.inj (by rw [← E.recover x,← E.recover y,h])

def bag (m : Multiset W) : Option (Multiset V) :=
  let vs := m.filterMap E.read
  if vs.card = m.card then some vs else none

theorem read_bag (m : Multiset V) : E.bag (m.map E.send) = some m := by
  have inv : (m.map E.send).filterMap E.read = m := by
    induction m using Multiset.induction_on with
    | empty => rfl
    | cons x s ih => simp [E.recover,ih]
  simp [bag,inv]

def report : Report V → Report W
  | .more xs => .more (xs.map E.send)
  | .done xs => .done (xs.map E.send)

def image (p : Search V) : Search W := fun s => ∃ r, p r ∧ E.report r = s

theorem image_done (p : Search V) (ys : List W) :
    E.image p (.done ys) ↔ ∃ xs, p (.done xs) ∧ xs.map E.send = ys := by
  constructor
  · rintro ⟨r|xs,h,e⟩
    · cases e
    · exact ⟨xs,h,Report.done.inj e⟩
  · rintro ⟨xs,h,rfl⟩
    exact ⟨_,h,rfl⟩

theorem image_more (p : Search V) (ys : List W) :
    E.image p (.more ys) ↔ ∃ xs, p (.more xs) ∧ xs.map E.send = ys := by
  constructor
  · rintro ⟨xs|r,h,e⟩
    · exact ⟨xs,h,Report.more.inj e⟩
    · cases e
  · rintro ⟨xs,h,rfl⟩
    exact ⟨_,h,rfl⟩

theorem image_ends (p : Search V) (b : Multiset V) :
    Search.ends (E.image p) (b.map E.send) ↔ Search.ends p b := by
  constructor
  · rintro ⟨xs,h,e⟩
    obtain ⟨ys,found,rfl⟩ := (E.image_done ..).mp h
    change (↑ys : Multiset V).map E.send = b.map E.send at e
    have same := congrArg E.bag e
    rw [read_bag,read_bag] at same
    exact ⟨ys,found,Option.some.inj same⟩
  · rintro ⟨ys,h,rfl⟩
    exact ⟨_,⟨_,h,rfl⟩,rfl⟩

open Search

theorem start_image (p : Search V) : start (E.image p) = E.image (start p) := by
  funext s
  apply propext
  constructor
  · rintro (rfl|⟨r,h,rfl⟩)
    · exact ⟨_,Or.inl rfl,rfl⟩
    · exact ⟨r,Or.inr h,rfl⟩
  · rintro ⟨_,rfl|h,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_,h,rfl⟩

theorem recorded (xs : List V) :
    exactList (xs.map E.send) = E.image (exactList xs) := by
  funext r
  apply propext
  change r = .done _ ↔ ∃ s, s = .done xs ∧ E.report s = r
  exact ⟨by rintro rfl;exact ⟨_,rfl,rfl⟩,by rintro ⟨_,rfl,rfl⟩;rfl⟩

theorem append_image (p q : Search V) :
    Search.append (E.image p) (E.image q) = E.image (Search.append p q) := by
  funext r
  apply propext
  cases r with
  | done xs =>
    rw [image_done]
    constructor
    · rintro ⟨ys,zs,l,s,rfl⟩
      obtain ⟨a,u,rfl⟩ := (E.image_done ..).mp l
      obtain ⟨b,v,rfl⟩ := (E.image_done ..).mp s
      exact ⟨a ++ b,⟨a,b,u,v,rfl⟩,List.map_append⟩
    · rintro ⟨_,⟨a,b,u,v,rfl⟩,rfl⟩
      exact ⟨_,_,⟨_,u,rfl⟩,⟨_,v,rfl⟩,List.map_append⟩
  | more xs =>
    rw [image_more]
    constructor
    · rintro (stop | ⟨ys,zs,l,s,rfl⟩)
      · obtain ⟨a,u,rfl⟩ := (E.image_more ..).mp stop
        exact ⟨a,Or.inl u,rfl⟩
      · obtain ⟨a,u,rfl⟩ := (E.image_done ..).mp l
        obtain ⟨b,v,rfl⟩ := (E.image_more ..).mp s
        exact ⟨a ++ b,Or.inr ⟨a,b,u,v,rfl⟩,List.map_append⟩
    · rintro ⟨_,stop|⟨a,b,u,v,rfl⟩,rfl⟩
      · exact Or.inl ⟨_,stop,rfl⟩
      · exact Or.inr ⟨_,_,⟨_,u,rfl⟩,⟨_,v,rfl⟩,List.map_append⟩

theorem choice_image (p q : Search V) (o : Order) :
    choice o (E.image p) (E.image q) = E.image (choice o p q) := by
  unfold choice
  rw [append_image,append_image]
  funext r
  apply propext
  constructor
  · rintro (⟨a,h,rfl⟩|⟨e,a,h,rfl⟩)
    · exact ⟨a,Or.inl h,rfl⟩
    · exact ⟨a,Or.inr ⟨e,h⟩,rfl⟩
  · rintro ⟨a,h|⟨e,h⟩,rfl⟩
    · exact Or.inl ⟨a,h,rfl⟩
    · exact Or.inr ⟨e,a,h,rfl⟩

theorem once_image (p : Search V) : once (E.image p) = E.image (once p) := by
  have before (r : Report V) : E.report (first r) = first (E.report r) := by
    cases r with
    | more xs | done xs => cases xs <;> rfl
  funext s
  apply propext
  constructor
  · rintro ⟨_,⟨r,h,rfl⟩,rfl⟩
    exact ⟨_,⟨r,h,rfl⟩,before r⟩
  · rintro ⟨_,⟨r,h,rfl⟩,rfl⟩
    exact ⟨_,⟨r,h,rfl⟩,before r⟩

theorem series_image {k : V → Search V} {k' : W → Search W}
    (tail : Search V) (xs : List V) (localStep : ∀ x, k' (E.send x) = E.image (k x)) :
    series k' (E.image tail) (xs.map E.send) = E.image (series k tail xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,series,series,localStep,ih,append_image]

theorem feed_image {k : V → Search V} {k' : W → Search W}
    (r : Report V) (localStep : ∀ x, k' (E.send x) = E.image (k x)) :
    feed k' (E.report r) = E.image (feed k r) := by
  cases r with
  | done xs =>
    rw [report,feed,feed]
    have nilEnd : exactList ([] : List W) = E.image (exactList []) := E.recorded []
    rw [nilEnd,series_image E _ _ localStep]
  | more xs =>
    have halted : (fun r : Report W => r = .more []) = E.image (fun r => r = .more []) := by
      funext s
      apply propext
      exact ⟨by rintro rfl;exact ⟨_,rfl,rfl⟩,by rintro ⟨_,rfl,rfl⟩;rfl⟩
    rw [report,feed,feed,halted,series_image E _ _ localStep]

theorem bind_image (p : Search V) {k : V → Search V} {k' : W → Search W}
    (localStep : ∀ x, k' (E.send x) = E.image (k x)) :
    bind (E.image p) k' = E.image (bind p k) := by
  funext r
  apply propext
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,out⟩
    rw [feed_image E a localStep] at out
    obtain ⟨s,u,rfl⟩ := out
    exact ⟨s,⟨a,h,u⟩,rfl⟩
  · rintro ⟨_,⟨a,h,out⟩,rfl⟩
    refine ⟨_,⟨a,h,rfl⟩,?_⟩
    rw [feed_image E a localStep]
    exact ⟨_,out,rfl⟩

theorem gather_image (p : Search V) {k : Multiset V → Search V} {k' : Multiset W → Search W}
    (localStep : ∀ b, k' (b.map E.send) = E.image (k b)) :
    gather (E.image p) k' = E.image (gather p k) := by
  funext r
  apply propext
  constructor
  · rintro (⟨xs,h,out⟩|⟨⟨xs,h⟩,rfl⟩)
    · obtain ⟨ys,found,rfl⟩ := (E.image_done ..).mp h
      change k' ((↑ys : Multiset V).map E.send) r at out
      rw [localStep] at out
      obtain ⟨s,u,rfl⟩ := out
      exact ⟨s,Or.inl ⟨ys,found,u⟩,rfl⟩
    · obtain ⟨ys,found,_⟩ := (E.image_more ..).mp h
      exact ⟨_,Or.inr ⟨⟨ys,found⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨xs,h,out⟩|⟨⟨xs,h⟩,rfl⟩,rfl⟩
    · refine Or.inl ⟨xs.map E.send,⟨_,h,rfl⟩,?_⟩
      change k' ((↑xs : Multiset V).map E.send) _
      rw [localStep]
      exact ⟨_,out,rfl⟩
    · exact Or.inr ⟨⟨_,⟨_,h,rfl⟩⟩,rfl⟩

def code : Code Q V → Code Q W
  | .empty => .empty
  | .quote x => .quote (E.send x)
  | .call q => .call q
  | .superpose l r => .superpose (code l) (code r)
  | .letE x k => .letE (code x) fun y =>
      match E.read y with
      | none => .empty
      | some v => code (k v)
  | .once x => .once (code x)
  | .collapse x k => .collapse (code x) fun ys =>
      match E.bag ys with
      | none => .empty
      | some vs => code (k vs)

theorem eval_code (o : Order) (ρ : Replies Q V) (e : Code Q V) :
    (E.code e).eval o (fun q => E.image (ρ q)) = E.image (e.eval o ρ) := by
  induction e with
  | empty => exact (congrArg start (E.recorded [])).trans (E.start_image _)
  | quote x => exact (congrArg start (E.recorded [x])).trans (E.start_image _)
  | call q => exact E.start_image _
  | superpose _ _ left right => rw [code,Code.eval,Code.eval,left,right,choice_image]
  | letE _ _ ih each =>
    rw [code,Code.eval,Code.eval,ih]
    apply E.bind_image
    intro x
    simp only [recover,each]
  | once _ ih => rw [code,Code.eval,Code.eval,ih,once_image]
  | collapse _ _ ih each =>
    rw [code,Code.eval,Code.eval,ih]
    apply E.gather_image
    intro b
    simp only [read_bag,each]

def program (P : Equations Q V) : Equations Q W := fun q => E.code (P q)

theorem runs (P : Equations Q V) (o : Order) (q : Q) :
    (E.program P).runs o q = E.image (P.runs o q) := by
  let small := P.runs o
  let large := (E.program P).runs o
  have within : large ≤ fun i => E.image (small i) := by
    refine Equations.least _ _ (fun i => ⟨_,.stop i,rfl⟩) ?_
    intro i
    change (E.code (P i)).eval o (fun j => E.image (small j)) ≤ _
    rw [eval_code]
    change E.image (Equations.step P o (P.runs o) i) ≤ E.image (P.runs o i)
    rw [Equations.fixed]
  have lift : small ≤ fun i r => large i (E.report r) := by
    refine Equations.least P o (fun i => .stop i) ?_
    intro i r h
    let smaller : Replies Q V := fun j s => large j (E.report s)
    have localRun : (E.code (P i)).eval o (fun j => E.image (smaller j)) (E.report r) := by
      rw [eval_code]
      exact ⟨r,h,rfl⟩
    have le : (fun j => E.image (smaller j)) ≤ large := by
      rintro j _ ⟨_,ok,rfl⟩
      exact ok
    exact Reported.step (ρ := large) (fun _ _ result => result)
      (Code.eval_mono o (E.code (P i)) le _ localRun)
  exact le_antisymm (within q) (by rintro _ ⟨r,h,rfl⟩;exact lift q _ h)

theorem returns (P : Equations Q V) (o : Order) (q : Q) (b : Multiset V) :
    (E.program P).Returns o q (b.map E.send) ↔ P.Returns o q b := by
  rw [Equations.Returns,Equations.Returns,runs,image_ends]

end Encoding
end Mettapedia.GSLT.Compilation.AnswerSearch
