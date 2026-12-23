module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveTransport

/-!
# Relocating one complete proof key

For any observation of a proof record, the list of positions of a
particular key is preserved exactly when every reported match in the
batch is already that key. The same test applies to erasing primitive
choices and to changing the presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Paths (Mode)

abbrev Ticket (m : Mode) := Key m × Nat

def forget {m : Mode} (k : Key m) : Inference.Key :=
  (k.1,k.2.receipt)

namespace Catalog

variable (a : Catalog) (ps : List (Record a.mode)) (k : Key a.mode)

def positions : List Nat :=
  (a.rows ps).filterMap fun x => if x.1 = k then some x.2 else none

def fetch (t : Ticket a.mode) := (a.positions ps t.1)[t.2]?

theorem at_position (j : Nat) :
    j ∈ a.positions ps k ↔ ps[j]? = some k.2 ∧ a.issue k.2 = some k.1 := by
  rw [← a.rows_iff (ps := ps) (k,j)]
  constructor
  · intro h
    obtain ⟨⟨l,i⟩,mem,seen⟩ := List.mem_filterMap.mp h
    split at seen
    · rename_i eq
      change l = k at eq
      obtain rfl := Option.some.inj seen
      exact eq ▸ mem
    · contradiction
  · intro h
    exact List.mem_filterMap.mpr ⟨(k,j),h,by simp⟩

variable {α : Type} (observe : Key a.mode → α)

def Reflects : Prop := ∀ x ∈ a.rows ps, observe x.1 = observe k → x.1 = k

def marked [DecidableEq α] : List Nat :=
  (a.rows ps).filterMap fun x => if observe x.1 = observe k then some x.2 else none

theorem marked_iff [DecidableEq α] :
    a.marked ps k observe = a.positions ps k ↔ a.Reflects ps k observe := by
  constructor
  · intro same x mem eq
    have spot : x.2 ∈ a.marked ps k observe :=
      List.mem_filterMap.mpr ⟨x,mem,by rw [ite_eq_left eq]⟩
    rw [same] at spot
    obtain ⟨here,issued⟩ := (a.at_position ps k _).mp spot
    obtain ⟨seen,old⟩ := (a.rows_iff _).mp mem
    have hit := Option.some.inj (seen.symm.trans here)
    rw [hit] at old
    exact Prod.ext (Option.some.inj (old.symm.trans issued)) hit
  · intro reflects
    apply List.filterMap_congr
    intro x mem
    exact if_congr ⟨reflects x mem,fun e => congrArg observe e⟩ rfl rfl

theorem erased_iff (ok : a.Active ps) :
    a.family.positions (ps.map Record.receipt) (forget k) = a.positions ps k ↔
      a.Reflects ps k forget := by
  rw [← a.marked_iff,Family.positions_key,← a.erasure ok,List.filterMap_map]
  rfl

end Catalog

namespace Image

variable {m n o : Mode} (f : Image m n) (g : Image n o)

def key (k : Key m) : Key n := (f.change.answer k.1,f.send k.2)
def ticket (t : Ticket m) : Ticket n := (f.key t.1,t.2)
def row (x : Row m) : Row n := (f.key x.1,x.2)

theorem ticket_id (t : Ticket m) : identity.ticket t = t := by
  simp only [ticket,key,send_id,show (identity (m := m)).change = Change.identity from rfl,
    Change.answer_id]

theorem ticket_comp (t : Ticket m) :
    (f.comp g).ticket t = g.ticket (f.ticket t) := by
  simp only [ticket,key,send_comp,show (f.comp g).change = f.change.comp g.change from rfl,
    Change.answer_comp]

theorem forget_key (k : Key m) : forget (f.key k) = f.change.key (forget k) := rfl

end Image

variable {A B : Catalog} {f : Image A.mode B.mode} {ps : List (Record A.mode)}

theorem Carries.rows (ok : Carries A B f ps) :
    B.rows (ps.map f.send) = (A.rows ps).map f.row := by
  rw [Catalog.rows,Catalog.rows,List.zipIdx_map,List.filterMap_map,List.map_filterMap]
  apply List.filterMap_congr
  rintro ⟨p,i⟩ hp
  obtain ⟨x,h,g⟩ := (ok p (List.fst_mem_of_mem_zipIdx hp)).output
  simp only [h,g,Prod.map,Function.comp_apply,Option.map_some]
  rfl

theorem Carries.positions_iff (ok : Carries A B f ps) (k : Key A.mode) :
    B.positions (ps.map f.send) (f.key k) = A.positions ps k ↔ A.Reflects ps k f.key := by
  rw [← A.marked_iff,Catalog.positions,ok.rows,List.filterMap_map]
  rfl

theorem Carries.natural (ok : Carries A B f ps) (t : Ticket A.mode)
    (reflect : A.Reflects ps t.1 f.key) :
    B.fetch (ps.map f.send) (f.ticket t) = A.fetch ps t := by
  simp only [Catalog.fetch,Image.ticket,(ok.positions_iff _).mpr reflect]

theorem Carries.survives (ok : Carries A B f ps) (k : Key A.mode) :
    (A.positions ps k).Sublist (B.positions (ps.map f.send) (f.key k)) := by
  rw [Catalog.positions,Catalog.positions,ok.rows,List.filterMap_map]
  generalize A.rows ps = xs
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [List.filterMap_cons,Function.comp_apply,Image.row]
    by_cases same : x.1 = k
    · simp only [same,↓reduceIte]
      exact ih.cons_cons _
    · by_cases collapse : f.key x.1 = f.key k
      · simp only [same,collapse,↓reduceIte]
        exact ih.cons _
      · simp only [same,collapse,↓reduceIte]
        exact ih

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
