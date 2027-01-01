module

public import Mettapedia.GSLT.Compilation.Correctness.TypedFirings

/-!
# Free-variable support of a typed firing

A finite trace uses only finitely many entries of its free context.
The names in the two endpoints alone need not suffice. A caller can
inspect a value supplied by an earlier premise or typed only inside
a child. Read the trace, collect these names, and move the trace to
any context giving the same types there. The rule selections and
their order remain fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open TypedFirings (visits childVisits memberVisits portVisits)

structure Support (F : FreeTypeContext) (P : FreeTypeContext → Type) where
  names : List String
  read : ∀ G, (∀ x ∈ names, ∀ a, F x = some a → G x = some a) → P G

namespace Support

variable {F G : FreeTypeContext} {xs ys : List String}

def Retains (F G : FreeTypeContext) (names : List String) : Prop :=
  ∀ x ∈ names, ∀ a, F x = some a → G x = some a

theorem Retains.left (h : Retains F G (xs ++ ys)) : Retains F G xs :=
  fun x member => h x (List.mem_append_left _ member)

theorem Retains.right (h : Retains F G (xs ++ ys)) : Retains F G ys :=
  fun x member => h x (List.mem_append_right _ member)

variable {l : LanguageDef.Source} {Γ : List TypeExpr}

theorem typed {e : Pattern} {a : TypeExpr} (h : HasType l F Γ e a)
    (same : Retains F G e.freeFvarNames) : HasType l G Γ e a :=
  h.recontextualizeFree fun member lookup => same _ member _ lookup

def bindings (bs : Bindings) := bs.flatMap fun p => p.2.freeFvarNames

theorem assigned {locals : Context} {bs : Bindings} (h : Assigned l F Γ locals bs)
    (same : Retains F G (bindings bs)) : Assigned l G Γ locals bs := by
  intro x Δ a declared t atX
  refine typed (h x Δ a declared t atX) ?_
  unfold Bindings.lookup at atX
  obtain ⟨pair,found,rfl⟩ := Option.map_eq_some_iff.mp atX
  exact fun n mem => same n (List.mem_flatMap.mpr ⟨_,List.mem_of_find?_eq_some found,mem⟩)

theorem tuple {values types} (h : List.Forall₂ (HasType l F Γ) values types)
    (same : Retains F G (values.flatMap Pattern.freeFvarNames)) :
    List.Forall₂ (HasType l G Γ) values types := by
  induction h with
  | nil => exact .nil
  | cons head _ tail =>
    rw [List.flatMap_cons] at same
    exact .cons (typed head same.left) (tail same.right)

/-- Include the support of the values that complete a trace.
A free name can be needed solely by an unused parameter. -/
def fillers {xs bs} (w : Fillers (HasType l F) Γ bs xs) :
    Support F (fun G => Fillers (HasType l G) Γ bs xs) :=
  match w with
  | .nil => ⟨[],fun _ _ => .nil⟩
  | .supplied found tail =>
    let sub := fillers tail
    { names := sub.names, read := fun G same => .supplied found (sub.read G same) }
  | .missing absent value h tail =>
    let sub := fillers tail
    { names := value.freeFvarNames ++ sub.names
      read := fun G (same : Retains F G _) =>
        .missing absent value (typed h same.left) (sub.read G same.right) }
termination_by structural w

variable {env : RelationEnv} {sites : Sites l}

mutual
def trace {Γ a b s w t} (r : Trace env l sites F Γ a b s w t) :
    Support F (fun G => {u : Trace env l sites G Γ a b s w t // visits u = visits r}) :=
  match r with
  | .rule (initial := initial) i source matched entered children made target =>
    let sub := ports children
    { names := s.freeFvarNames ++ t.freeFvarNames ++ bindings initial ++ sub.names
      read := fun G (same : Retains F G _) =>
        let chosen := sub.read G same.right
        Subtype.mk (.rule i (typed source same.left.left.left) matched
          (assigned entered same.left.right) chosen.val made (typed target same.left.left.right))
          (congrArg (List.cons i) chosen.property) }
termination_by structural r

def port {Γ Ω atSite bs p d w final}
    (r : Port env l sites F Γ Ω atSite bs p d w final) :
    Support F (fun G => {u : Port env l sites G Γ Ω atSite bs p d w final //
      childVisits u = childVisits r}) :=
  match r with
  | .fresh holds =>
    ⟨[],fun _ _ => ⟨.fresh holds,rfl⟩⟩
  | .relation (args := args) holds certified =>
    { names := ((atSite.offer final 0 args).getD []).flatMap Pattern.freeFvarNames
      read := fun _ same => ⟨.relation holds (by
        obtain ⟨values,eq,evidence⟩ := certified
        rw [eq] at same
        exact ⟨values,eq,tuple evidence same⟩),rfl⟩ }
  | .call endpoints annotated depth sent child received merged =>
    let sub := trace child
    Support.mk sub.names (fun G same =>
      let chosen := sub.read G same
      Subtype.mk (.call endpoints annotated depth sent chosen.val received merged) chosen.property)
  | .each found shared children =>
    let sub := members children
    Support.mk sub.names (fun G same =>
      let chosen := sub.read G same
      Subtype.mk (.each found shared chosen.val) chosen.property)
termination_by structural r

def members {Γ Ω Λ atSite bs x a body d elements ws}
    (r : Members env l sites F Γ Ω Λ atSite bs x a body d elements ws) :
    Support F (fun G => {u : Members env l sites G Γ Ω Λ atSite bs x a body d elements ws //
      memberVisits u = memberVisits r}) :=
  match r with
  | .nil => ⟨[],fun _ _ => ⟨.nil,rfl⟩⟩
  | .cons (element := el) result formed head more =>
    let first := port head
    let tail := members more
    { names := el.freeFvarNames ++ first.names ++ tail.names
      read := fun G (same : Retains F G _) =>
        let left := first.read G same.left.right
        let right := tail.read G same.right
        Subtype.mk (.cons result (typed formed same.left.left) left.val right.val)
          (congrArg₂ List.append left.property right.property) }
termination_by structural r

def ports {Γ atSite locals bs ps ds ws final}
    (r : Ports env l sites F Γ atSite locals bs ps ds ws final) :
    Support F (fun G => {u : Ports env l sites G Γ atSite locals bs ps ds ws final //
      portVisits u = portVisits r}) :=
  match r with
  | .nil values =>
    let s := fillers values
    { names := s.names, read := fun G same => ⟨.nil (s.read G same),rfl⟩ }
  | .cons mid head ready more =>
    let first := port head
    let tail := ports more
    { names := bindings mid ++ first.names ++ tail.names
      read := fun G (same : Retains F G _) =>
        let left := first.read G same.left.right
        let right := tail.read G same.right
        Subtype.mk (.cons mid left.val (assigned ready same.left.left) right.val)
          (congrArg₂ List.append left.property right.property) }
termination_by structural r
end

theorem fires {a b s w t ids}
    (run : TypedFirings.Fires (TypedFirings.compile env sites) (TypedFirings.typing l F)
      Γ a b s w t ids) :
    ∃ names : List String, ∀ G, Retains F G names →
      TypedFirings.Fires (TypedFirings.compile env sites) (TypedFirings.typing l G)
        Γ a b s w t ids := by
  obtain ⟨r,rfl⟩ := TypedFirings.exact_trace.mp run
  let support := trace r
  exact ⟨support.names,fun G same =>
    TypedFirings.exact_trace.mpr ⟨_,(support.read G same).property⟩⟩

#print axioms trace
#print axioms fires

end Support
end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences
