import Mettapedia.GSLT.Compilation.EvaluationLocalWordWireTypes

/-! # Conditional types for shared substitution rows

A reply has a well-typed output whenever its own input is well-typed.
An intermediate stage has well-typed saved registers whenever the original
input registers in that stage have their declared types. This permits even
unrelated ill-typed requests in the shared store.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Frames (substitute substitute_form)
open Publication (form)
open Guest.Wire (Schema Call FieldType)
open Uniform.DemandTransformation (boundAt)
open Guest.Readback (portKind PortKind relationId)

structure Contract (α : Type) where
  given : List α
  yields : List α
  deriving Repr

def Contract.valid {α} (rule : Contract α) (P : α → Prop) :=
  (∀ a ∈ rule.given, P a) → ∀ a ∈ rule.yields, P a

def Contract.map {α β} (f : α → β) (c : Contract α) : Contract β := ⟨c.given.map f,c.yields.map f⟩

abbrev Port := Ty × Atom
abbrev Column := Nat × Ty
def onPort (a : Port) := Fits a.1 a.2
def assignPort (σ : String → Atom) (a : Port) : Port := (a.1,substitute σ a.2)

private def height : Atom → Nat
  | .expression xs => 1 + (xs.attach.map fun x => height x.val).foldl max 0
  | _ => 1
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

private def needs (p : Port) := requirements (height p.2) p.1 p.2

private def allNeeds (xs : List Port) := (xs.mapM needs).map List.flatten

private theorem allNeeds_iff {xs rs} (found : allNeeds xs = some rs) (σ : String → Atom) :
    (∀ a ∈ xs, onPort (assignPort σ a)) ↔ Holds σ rs := by
  induction xs generalizing rs with
  | nil => cases found; simp [Holds]
  | cons a xs ih =>
    cases h : needs a with
    | none => simp [allNeeds,List.mapM_cons,h] at found
    | some first =>
      cases rest : xs.mapM needs with
      | none => simp [allNeeds,List.mapM_cons,h,rest] at found
      | some zs =>
        obtain rfl : first ++ zs.flatten = rs := by simpa [allNeeds,List.mapM_cons,h,rest] using found
        rw [holds_append,←ih (rs := zs.flatten) (by simp [allNeeds,rest]),←requirements_iff h σ]
        simp [onPort,assignPort]

def constraints (c : Contract Port) : Option (Contract Requirement) := do
  return ⟨← allNeeds c.given,← allNeeds c.yields⟩

theorem constraints_iff {c r} (parsed : constraints c = some r) (σ : String → Atom) :
    (c.map (assignPort σ)).valid onPort ↔ r.valid (fun v => Fits v.2 (σ v.1)) := by
  cases a : allNeeds c.given with
  | none => simp [constraints,a] at parsed
  | some before =>
    cases b : allNeeds c.yields with
    | none => simp [constraints,a,b] at parsed
    | some after_ =>
      obtain rfl : Contract.mk before after_ = r := by simpa [constraints,a,b] using parsed
      simpa only [Contract.valid,Contract.map,List.forall_mem_map,Holds] using
        imp_congr (allNeeds_iff a σ) (allNeeds_iff b σ)

/-- Propagate the facts established by earlier reads. A subsequent read
is usable when all of its input requirements have become available. -/
private def has (xs : List Requirement) (v : Requirement) := xs.any (fun x => decide (x = v))

private theorem has_iff {xs v} : has xs v = true ↔ v ∈ xs := by simp [has]

def extend (known : List Requirement) (r : Contract Requirement) : List Requirement :=
  if r.given.all (has known) then r.yields ++ known else known

def sufficient (rs : List (Contract Requirement)) (out : Contract Requirement) : Bool :=
  out.yields.all (has (rs.foldl extend out.given))

theorem sufficient_sound {rs out} (check : sufficient rs out = true) (σ : String → Atom)
    (reads : ∀ r ∈ rs, r.valid (fun v => Fits v.2 (σ v.1))) :
    out.valid (fun v => Fits v.2 (σ v.1)) := by
  have reach (cs : List (Contract Requirement)) (known : List Requirement)
      (hs : ∀ r ∈ cs, r.valid (fun v => Fits v.2 (σ v.1))) (start : Holds σ known) :
      Holds σ (cs.foldl extend known) := by
    induction cs generalizing known with
    | nil => exact start
    | cons c cs ih =>
      apply ih _ (fun r mem => hs r (List.mem_cons_of_mem _ mem))
      unfold extend; split
      · rename_i all
        apply holds_append.mpr
        exact ⟨hs c List.mem_cons_self (fun v mem => start v (has_iff.mp (List.all_eq_true.mp all v mem))),start⟩
      · exact start
  intro start v mem
  exact reach rs out.given reads start v (has_iff.mp (List.all_eq_true.mp check v mem))

private def callSig (c : Call) := relationId c.relation >>= Guest.Wire.signature

private def inputVars (c : Call) := do needs ((← callSig c).input,c.input)
private def outputVars (c : Call) := do needs ((← callSig c).output,c.output)

private def columns (keys : List String) (rs : List Requirement) : List Column :=
  rs.filterMap fun (k,ty) => if k ∈ keys then some (keys.idxOf k,ty) else none

/-- The order on the actual stage is the emitter's order of distinct
bound registers. Premise answers can introduce new registers. -/
def stage (n : Beta.Names) (i j : Nat) : Option (Contract Column) := do
  let c ← (Guest.program n)[i]?
  let schema ← Guest.Wire.describe n c
  let keys := ((boundAt c j).eraseDups).map toString
  let initial ← inputVars schema.head
  let outputs ← (schema.goals.take j).mapM outputVars
  return ⟨columns keys initial,columns keys (initial ++ outputs.flatten)⟩

private def pick (xs : List Atom) (slot : Column) : Option Port := do return (slot.2,← xs[slot.1]?)

private def atColumns (c : Contract Column) (xs : List Atom) : Option (Contract Port) := do
  return ⟨← c.given.mapM (pick xs),← c.yields.mapM (pick xs)⟩

def rowAt (n : Beta.Names) (k : PortKind) (xs : List Atom) : Option (Contract Port) :=
  match k with
  | .request => some ⟨[],[]⟩
  | .stage i j => do atColumns (← stage n i j) xs
  | .reply => match xs with
    | [.symbol rel,x,y] => do
      let s ← relationId rel >>= Guest.Wire.signature
      return ⟨[(s.input,x)],[(s.output,y)]⟩
    | _ => none

def row (n : Beta.Names) : Atom → Option (Contract Port)
  | .expression (.symbol h :: xs) => do rowAt n (← portKind (Guest.program n) h) xs
  | _ => none

private theorem pick_map (σ : String → Atom) (xs : List Atom) (cs : List Column) :
    cs.mapM (pick (xs.map (substitute σ))) = (cs.mapM (pick xs)).map (List.map (assignPort σ)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mapM_cons,pick,List.getElem?_map,ih]
    cases xs[c.1]? <;> cases cs.mapM (pick xs) <;> rfl

private theorem columns_map (σ : String → Atom) (xs : List Atom) (c : Contract Column) :
    atColumns c (xs.map (substitute σ)) = (atColumns c xs).map (Contract.map (assignPort σ)) := by
  simp only [atColumns,pick_map]
  cases c.given.mapM (pick xs) <;> cases c.yields.mapM (pick xs) <;> rfl

theorem row_ground {n a c} (found : row n a = some c) (σ : String → Atom) :
    row n (substitute σ a) = some (c.map (assignPort σ)) := by
  unfold row at found; split at found <;> try contradiction
  rename_i h xs
  obtain ⟨k,parsed,ok⟩ := Option.bind_eq_some_iff.mp found
  change row n (substitute σ (form h xs)) = _
  rw [substitute_form]
  simp only [form,row,parsed,bind,Option.bind_some]
  cases k with
  | request => cases ok; rfl
  | stage i j =>
    simp only [rowAt,bind] at ok ⊢
    cases st : stage n i j with
    | none => simp [st] at ok
    | some s =>
      simp only [st,Option.bind_some] at ok ⊢
      rw [columns_map,ok]; rfl
  | reply =>
    simp only [rowAt] at ok; split at ok <;> try contradiction
    rename_i rel x y
    cases sg : relationId rel >>= Guest.Wire.signature with
    | none => simp [sg] at ok
    | some s =>
      obtain rfl : Contract.mk [(s.input,x)] [(s.output,y)] = c := by simpa [sg] using ok
      simp [rowAt,sg,Contract.map,assignPort]

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
