module

public import Mettapedia.GSLT.Control.FairOccurrenceEnumeration

/-! # Finite paths with successively deeper step providers

An answer has a finite witness. A sound finite step provider need only retain
each witnessed edge above some bound. Increasing the path length and the
provider bound together then discovers every answer permanently. The same
budget can be shared by dependent searches.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.FairOccurrenceEnumeration
variable {X A B : Type*}

structure Enumerates (values : Nat → List A) (spec : A → Prop) : Prop where
  sound : ∀ b a, a ∈ values b → spec a
  complete : ∀ a, spec a → ∃ n, ∀ b ≥ n, a ∈ values b

theorem Enumerates.eventually {values : Nat → List A} {spec : A → Prop}
    (e : Enumerates values spec) (a : A) : spec a ↔ ∃ n, ∀ b ≥ n, a ∈ values b :=
  ⟨e.complete a,fun ⟨n,h⟩ => e.sound n a (h n le_rfl)⟩

theorem Enumerates.single (a : A) : Enumerates (fun _ => [a]) (fun x => x = a) :=
  ⟨fun _ _ h => List.mem_singleton.mp h,fun _ h => ⟨0,fun _ _ => List.mem_singleton.mpr h⟩⟩

theorem Enumerates.bind {values : Nat → List A} {spec : A → Prop}
    {k : A → Nat → List B} {post : A → B → Prop} (e : Enumerates values spec)
    (each : ∀ a, spec a → Enumerates (k a) (post a)) :
    Enumerates (fun b => (values b).flatMap (fun x => k x b)) (fun y => ∃ a, spec a ∧ post a y) := by
  constructor
  · intro b y member
    obtain ⟨a,found,hit⟩ := List.mem_flatMap.mp member
    have legal := e.sound b a found
    exact ⟨a,legal,(each a legal).sound b y hit⟩
  · rintro y ⟨a,legal,reply⟩
    obtain ⟨n,found⟩ := e.complete a legal
    obtain ⟨m,hit⟩ := (each a legal).complete y reply
    exact ⟨max n m,fun b hb => List.mem_flatMap.mpr ⟨a,found b (by omega),hit b (by omega)⟩⟩

theorem Enumerates.filterMap {values : Nat → List A} {spec : A → Prop} (e : Enumerates values spec)
    (read : A → Option B) : Enumerates (fun b => (values b).filterMap read) (fun v => ∃ a, spec a ∧ read a = some v) := by
  constructor
  · intro b v h
    obtain ⟨a,found,readEq⟩ := List.mem_filterMap.mp h
    exact ⟨a,e.sound b a found,readEq⟩
  · rintro v ⟨a,found,readEq⟩
    obtain ⟨n,tail⟩ := e.complete a found
    exact ⟨n,fun b hb => List.mem_filterMap.mpr ⟨a,tail b hb,readEq⟩⟩

def boundedEndpoints (next : Nat → X → List X) (budget : Nat) (start : X) : List X :=
  (List.range (budget+1)).flatMap fun depth => layer (next budget) depth [start]

theorem layer_reachable {step : X → X → Prop} {next : Nat → X → List X}
    (sound : ∀ x, Enumerates (fun b => next b x) (step x)) (b : Nat) (start : X) (depth : Nat) :
    ∀ x ∈ layer (next b) depth [start], Relation.ReflTransGen step start x := by
  induction depth with
  | zero => intro x h; obtain rfl := List.mem_singleton.mp h; exact .refl
  | succ depth ih =>
    intro x h
    obtain ⟨prev,mem,edge⟩ := List.mem_flatMap.mp h
    exact (ih prev mem).tail ((sound prev).sound b x edge)

theorem endpoints_enumerate {step : X → X → Prop} {next : Nat → X → List X}
    (steps : ∀ x, Enumerates (fun b => next b x) (step x)) (start : X) :
    Enumerates (fun b => boundedEndpoints next b start) (Relation.ReflTransGen step start) := by
  constructor
  · intro b x h
    obtain ⟨depth,_,path⟩ := List.mem_flatMap.mp h
    exact layer_reachable steps b start depth x path
  · intro x path
    suffices ∃ d n, ∀ b ≥ n, x ∈ layer (next b) d [start] by
      obtain ⟨d,n,h⟩ := this
      exact ⟨max d n,fun b hb => List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),h b (by omega)⟩⟩
    induction path with
    | refl => exact ⟨0,0,fun _ _ => List.mem_singleton_self _⟩
    | tail _ one ih =>
      obtain ⟨d,n,old⟩ := ih
      obtain ⟨k,hit⟩ := (steps _).complete _ one
      exact ⟨d+1,max n k,fun b hb => List.mem_flatMap.mpr ⟨_,old b (by omega),hit b (by omega)⟩⟩
end Mettapedia.GSLT.Control.FairOccurrenceEnumeration
