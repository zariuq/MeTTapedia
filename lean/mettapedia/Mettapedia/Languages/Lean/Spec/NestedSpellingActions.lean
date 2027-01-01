module

public import Mettapedia.Languages.Lean.Spec.NestedSpelling
public import Mettapedia.Languages.Lean.Spec.NestedDiscovery

/-!
# Transporting nested parameters through binders

Opening the parameters of an installed constructor can expose a new
nested application. Its spelling must be computed with the very same
substitution as its type. In contrast, crossing local binders affects
only variable indices. The round trip below preserves every label.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term

open Lean4Lean (VLevel)

/-- Rewrite levels and the variables at a given binder depth, retaining
all the annotations. A substituted argument carries its own spelling. -/
def map (levels : VLevel → VLevel) (variableAt : Nat → Nat → Term) : Nat → Term → Term
  | k,.bvar i => variableAt k i
  | _,.sort u => .sort (levels u)
  | _,.const n ls => .const n (ls.map levels)
  | _,.lit v => .lit v
  | k,.app f a => .app (map levels variableAt k f) (map levels variableAt k a)
  | k,.lam b A t => .lam b (map levels variableAt k A) (map levels variableAt (k+1) t)
  | k,.forallE b A t => .forallE b (map levels variableAt k A) (map levels variableAt (k+1) t)
  | k,.letE b flag A v t => .letE b flag (map levels variableAt k A)
      (map levels variableAt k v) (map levels variableAt (k+1) t)
  | k,.mdata data t => .mdata data (map levels variableAt k t)
  | k,.proj n i t => .proj n i (map levels variableAt k t)

def liftN (t : Term) (n : Nat) (k : Nat := 0) : Term :=
  map id (fun depth i => .bvar (if i < depth then i else i + n)) k t

def inst (t a : Term) (k : Nat := 0) : Term :=
  map id (fun depth i => if i < depth then .bvar i
    else if i = depth then a.liftN depth else .bvar (i-1)) k t

def instLK (t : Term) (ls : List VLevel) : Term :=
  map (KernelLevel.inst ls) (fun _ i => .bvar i) 0 t

theorem erase_lift (t : Term) (n k : Nat) :
    (t.liftN n k).erase = t.erase.liftN n k := by
  unfold liftN
  induction t generalizing k <;> simp [map,erase,Expr.liftN,Lean4Lean.liftVar, *]
  split <;> simp [*,Nat.add_comm]

theorem erase_inst (t a : Term) (k : Nat) :
    (t.inst a k).erase = t.erase.inst a.erase k := by
  unfold inst
  induction t generalizing k <;> simp [map,erase,Expr.inst, *]
  simp only [Expr.instVar]
  split
  · rfl
  · split
    · exact erase_lift ..
    · rfl

theorem erase_levels (t : Term) (ls : List VLevel) :
    (t.instLK ls).erase = t.erase.instLK ls := by
  suffices more : ∀ k, (map (KernelLevel.inst ls) (fun _ i => .bvar i) k t).erase =
      t.erase.instLK ls from more 0
  intro k
  induction t generalizing k <;> simp [map,erase,Expr.instLK, *]

def substArgs (b : Term) : List Term → Term
  | [] => b
  | a :: xs => substArgs (b.inst a xs.length) xs

theorem erase_subst (t : Term) (xs : List Term) :
    (t.substArgs xs).erase = t.erase.substArgs (xs.map erase) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => rw [substArgs,ih,erase_inst,List.map_cons,Expr.substArgs,List.length_map]

def openBody : Nat → Term → Option Term
  | 0,t => some t
  | n+1,.forallE _ _ b => openBody n b
  | _+1,_ => none

theorem opened {n : Nat} {t b : Term} (h : openBody n t = some b) :
    ∃ ps, Expr.peelForall n t.erase = some (ps,b.erase) := by
  induction n generalizing t with
  | zero => cases h; exact ⟨[],rfl⟩
  | succ n ih =>
    cases t <;> try cases h
    case forallE a A t =>
      obtain ⟨ps,body⟩ := ih h
      exact ⟨A.erase :: ps,by rw [erase,Expr.peelForall,body]; rfl⟩

def specialize (ls : List VLevel) (xs : List Term) (t : Term) : Option Term :=
  (openBody xs.length (t.instLK ls)).map fun b => b.substArgs xs

theorem specialize_sound {ls : List VLevel} {xs : List Term} {t b : Term}
    (h : specialize ls xs t = some b) (name : _root_.Lean.Name) :
    Nested.specialize ⟨name,ls,xs.map erase⟩ t.erase = some b.erase := by
  obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ps,peel⟩ := opened ok
  rw [erase_levels] at peel
  simp [Nested.specialize,peel,erase_subst]

/-- Only indices can change when lowering a parameter. Replacing a
local variable with a sort here does not certify the result. The
subsequent lift must recover the original, exactly. -/
def lowerBy : Nat → Term → Term
  | 0,t => t
  | k+1,t => lowerBy k (t.inst (.sort .zero))

theorem erase_lower (k : Nat) (t : Term) :
    (lowerBy k t).erase = Check.lowerBy k t.erase := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [lowerBy,ih,erase_inst,erase,Check.lowerBy]

/-- Binder annotations and metadata in their original positions.
The erased syntax supplies the leaf labels and projection names. -/
inductive Marks where
  | atom
  | app (f a : Marks)
  | lam (binder : Option (_root_.Lean.Name × _root_.Lean.BinderInfo)) (A t : Marks)
  | forallE (binder : Option (_root_.Lean.Name × _root_.Lean.BinderInfo)) (A t : Marks)
  | letE (binder : Option _root_.Lean.Name) (nondep : Bool) (A v t : Marks)
  | mdata (data : List (_root_.Lean.Name × Datum)) (e : Marks)
  | proj (e : Marks)

def marks : Term → Marks
  | .app f a => .app f.marks a.marks
  | .lam b A t => .lam b A.marks t.marks
  | .forallE b A t => .forallE b A.marks t.marks
  | .letE b dep A v t => .letE b dep A.marks v.marks t.marks
  | .mdata data t => .mdata data t.marks
  | .proj _ _ t => .proj t.marks
  | _ => .atom

theorem ext {s t : Term} (plain : s.erase = t.erase) (written : s.marks = t.marks) : s = t := by
  induction s generalizing t <;> cases t <;> simp [erase,marks] at plain written ⊢ <;> grind

private theorem marks_map (ls : VLevel → VLevel) (f : Nat → Nat → Term)
    (atom : ∀ k i, (f k i).marks = .atom) (k : Nat) (t : Term) :
    (map ls f k t).marks = t.marks := by
  induction t generalizing k <;> simp [map,marks, *]

theorem marks_lift (t : Term) (n k : Nat) : (t.liftN n k).marks = t.marks :=
  marks_map _ _ (by intros; rfl) _ _

theorem marks_lower (k : Nat) (t : Term) : (lowerBy k t).marks = t.marks := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [lowerBy,ih,inst]
    apply marks_map
    intro k i
    split
    · rfl
    · split
      · rw [marks_lift]; rfl
      · rfl

theorem restore {k : Nat} {xs : List Term} {ys : List Expr}
    (ok : lowerArgs k (xs.map erase) = some ys) :
    (xs.map (lowerBy k)).map erase = ys ∧
    (xs.map (lowerBy k)).map (·.liftN k) = xs := by
  simp only [lowerArgs] at ok
  split at ok
  · rename_i eq
    cases ok
    constructor
    · simp [Function.comp_def,erase_lower]
    · induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.map_cons,List.cons.injEq] at eq
        rw [List.map_cons,List.map_cons,ih eq.2]
        congr 1
        exact ext (by rw [erase_lift,erase_lower]; exact eq.1)
          (by rw [marks_lift,marks_lower])
  · contradiction

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term
