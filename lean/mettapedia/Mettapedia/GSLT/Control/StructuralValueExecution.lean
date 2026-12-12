module

public import Mettapedia.GSLT.Control.StructuralValueMachine

/-! # Executing the recursive-value machine over an ordered guest rule scan -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues
variable {V : TermView} {E : Type}

abbrev Scanner (V : TermView) (E : Type) := V.Term → List (E × V.Term)

def next (s : Strategy V E) (scan : Scanner V E) : State V → List (List E × State V)
  | .ret _ [] => []
  | .ret v (f :: k) => [([], .run (f.resume v) k)]
  | .run (.eval t) k =>
    match V.view t with
    | none => []
    | some (c,args) => [([], .run (.fields c args (s.demand c)) k)]
  | .run (.fields c args []) k =>
    match s.values c with
    | some _ => [([], .ret (V.build c args) k)]
    | none => (scan (V.build c args)).map (fun (e,t) => ([e], .run (.eval t) k))
  | .run (.fields c args (i :: rest)) k =>
    match args[i]? with
    | none => []
    | some t => [([], .run (.eval t) (⟨c,args,i,rest⟩ :: k))]

def Accurate (s : Strategy V E) (scan : Scanner V E) := ∀ t e u, (e,u) ∈ scan t ↔ s.contract t e u

theorem next_iff {s : Strategy V E} {scan : Scanner V E} (accurate : Accurate s scan)
    (q : State V) (w : List E) (r : State V) : (w,r) ∈ next s scan q ↔ Step s q w r := by
  constructor
  · intro h
    cases q with
    | ret v k =>
      cases k <;> simp only [next,List.not_mem_nil,List.mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h; exact .pop
    | run job k =>
      cases job with
      | eval t =>
        cases viewed : V.view t with
        | none => simp [next,viewed] at h
        | some pair =>
          obtain ⟨c,args⟩ := pair
          obtain ⟨rfl,rfl⟩ := (by simpa [next,viewed] using h : w = [] ∧ r = _)
          rw [← V.build_view viewed]; exact .enter
      | fields c args rest =>
        cases rest with
        | nil =>
          cases declared : s.values c with
          | some fs =>
            obtain ⟨rfl,rfl⟩ := (by simpa [next,declared] using h : w = [] ∧ r = _)
            exact .data declared
          | none =>
            obtain ⟨⟨e,t⟩,atRoot,same⟩ := List.mem_map.mp (by simpa only [next,declared] using h)
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
            exact .rewrite declared ((accurate ..).mp atRoot)
        | cons i rest =>
          cases atSlot : args[i]? with
          | none => simp [next,atSlot] at h
          | some t =>
            obtain ⟨rfl,rfl⟩ := (by simpa [next,atSlot] using h : w = [] ∧ r = _)
            exact .push atSlot
  · intro step
    cases step with
    | enter => simp [next,V.view_build]
    | data decl => simp [next,decl]
    | rewrite active fires =>
      simp only [next,active]
      exact List.mem_map.mpr ⟨_,(accurate ..).mpr fires,rfl⟩
    | push atSlot => simp [next,atSlot]
    | pop => simp [next]

/-- Every publication at exactly the given number of machine steps, in
scan order. A shorter search can be inconclusive. -/
def publications (s : Strategy V E) (scan : Scanner V E) : Nat → State V → List (List E × V.Term)
  | 0, .ret v [] => [([],v)]
  | 0, _ => []
  | n+1,q => (next s scan q).flatMap fun (prefix_,r) =>
      (publications s scan n r).map fun (suffix_,v) => (prefix_ ++ suffix_,v)

private theorem zero_iff {s : Strategy V E} {scan : Scanner V E} (q : State V) (w : List E) (v : V.Term) :
    (w,v) ∈ publications s scan 0 q ↔ w = [] ∧ q = .ret v [] := by
  cases q with
  | run => simp [publications]
  | ret a k => cases k <;> simp [publications,eq_comm]

theorem finite_publication_iff {s : Strategy V E} {scan : Scanner V E} (accurate : Accurate s scan)
    (q : State V) (w : List E) (v : V.Term) :
    (∃ n, (w,v) ∈ publications s scan n q) ↔ Runs s q w (.ret v []) := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing q w with
    | zero =>
      obtain ⟨rfl,rfl⟩ := (zero_iff ..).mp h
      exact .nil
    | succ n ih =>
      obtain ⟨⟨prefix_,r⟩,edge,more⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨suffix_,u⟩,path,same⟩ := List.mem_map.mp more
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact .cons ((next_iff accurate ..).mp edge) (ih _ _ path)
  · intro path
    generalize terminal : State.ret v [] = last at path
    induction path with
    | nil =>
      exact ⟨0,(zero_iff ..).mpr ⟨rfl,terminal.symm⟩⟩
    | cons first _ ih =>
      obtain ⟨n,here⟩ := ih terminal
      exact ⟨n+1,List.mem_flatMap.mpr ⟨_,(next_iff accurate ..).mpr first,List.mem_map.mpr ⟨_,here,rfl⟩⟩⟩

theorem execution_iff {s : Strategy V E} {scan : Scanner V E} (accurate : Accurate s scan) (t v : V.Term) (w : List E) :
    (∃ n, (w,v) ∈ publications s scan n (.run (.eval t) [])) ↔ Evaluates s (.eval t) w v :=
  (finite_publication_iff accurate ..).trans runs_iff

end Mettapedia.GSLT.Control.StructuralValues
