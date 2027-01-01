module

public import Mettapedia.Languages.Lean.Spec.ModuleProofQueries
public import Mettapedia.Languages.Lean.ModuleManifest.PrivateImports

/-!
# Numbered providers and the rights of the current caller

The proof of a private theorem belongs to one module. A caller in a
module can read it along a path of private imports. The input file has
a direct observation of whether its imported record carries that proof.
Only reader permissions vary here. A caller must separately have found
the matching record and established its provider.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Rights

open _root_.Lean (Name)
open Mettapedia.Languages.Lean.ModuleManifest.ExportSupport (Headers)
open Mettapedia.Languages.Lean.ModuleManifest.PrivateImports (imports Allowed)
open Mettapedia.Machines.DependencyWalk (visited)
open Mettapedia.Machines.ReadOnlyQuery (Program run)

inductive Origin where
  | shared
  | restricted (issuer : Name) (inFile : Bool)

inductive Viewer where
  | unrestricted
  | file
  | exported
  | inside (caller : Name)

def Allows (h : Headers) : Viewer → Origin → Prop
  | _, .shared | .unrestricted, _ => True
  | .file, .restricted _ visible => visible = true
  | .exported, .restricted .. => False
  | .inside m, .restricted n _ => Allowed h m n

/-- Slot zero is reserved for records without a private issuer.
New modules are appended in order of discovery. -/
def slot (names : List Name) (issuer : Name) : Nat := names.idxOf issuer + 1

theorem stable {ns : List Name} {x : Name} (seen : x ∈ ns) (more : List Name) :
    slot (ns ++ more) x = slot ns x := by
  simp [slot, List.idxOf_append, seen]

theorem fresh {ns : List Name} {x : Name} (new : x ∉ ns) :
    slot (ns ++ [x]) x = ns.length + 1 := by
  simp [slot, List.idxOf_append, new]

theorem same_issuer {ns : List Name} {x y : Name} (left : x ∈ ns) (right : y ∈ ns)
    (same : slot ns x = slot ns y) : x = y := by
  have eq := Nat.succ.inj same
  have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr left)
  have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr right)
  have get (i j : Nat) (hi : i < ns.length) (hj : j < ns.length) (same : i = j) :
      ns[i] = ns[j] := by cases same; rfl
  exact a.symm.trans ((get _ _ (List.idxOf_lt_length_iff.mpr left)
    (List.idxOf_lt_length_iff.mpr right) eq).trans b)

def packed (names : List Name) : Origin → Nat × Bool
  | .shared => (0, false)
  | .restricted m present => (slot names m, present)

inductive Selector where
  | unrestricted
  | file
  | exported
  | withinModules (owners : List Nat)

def select (h : Headers) (names : List Name) : Viewer → Selector
  | .unrestricted => .unrestricted
  | .file => .file
  | .exported => .exported
  | .inside m => .withinModules ((visited (imports h) names.toFinset [m]).map (slot names))

def permits (q : Selector) (entry : Nat × Bool) : Bool :=
  if entry.1 == 0 then true else
  match q with
  | .unrestricted => true
  | .file => entry.2
  | .exported => false
  | .withinModules owners => owners.contains entry.1

def Present (names : List Name) : Origin → Prop
  | .shared => True
  | .restricted m _ => m ∈ names

def Loaded (h : Headers) (names : List Name) : Viewer → Prop
  | .inside m => ∀ n, Allowed h m n → n ∈ names
  | _ => True

variable {h : Headers} {ns : List Name} {v : Viewer} {x : Origin}

theorem exact (available : Loaded h ns v) (found : Present ns x) :
    permits (select h ns v) (packed ns x) = true ↔ Allows h v x := by
  cases x with
  | shared => cases v <;> simp [permits, packed, Allows]
  | restricted n f =>
    change n ∈ ns at found
    cases v with
    | inside m =>
      have covered : ∀ a, Allowed h m a → a ∈ ns.toFinset :=
        fun a path => List.mem_toFinset.mpr (available a path)
      have rule (a : Name) :=
        ModuleManifest.PrivateImports.exact (n := a) covered
      have positive : (slot ns n == 0) = false := by simp [slot]
      simp only [permits, packed, select, positive, Bool.false_eq_true, ite_false,
        List.contains_iff_mem, List.mem_map, rule, Allows]
      constructor
      · rintro ⟨a, route, id⟩
        rwa [← same_issuer (available a route) found id]
      · exact fun path => ⟨n, path, rfl⟩
    | _ => simp [permits, select, packed, slot, Allows]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Rights
