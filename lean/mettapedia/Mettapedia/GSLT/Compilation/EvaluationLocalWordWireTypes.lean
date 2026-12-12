module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReplySoundness

/-! # Physical types of substitution registers

A physical type distinguishes the numeral zero, the empty list and an absent
binder display. A checked pattern has exactly the type requirements of its
variable occurrences, under every assignment. This works in both directions:
a read supplies those requirements and they license a write.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Guest.Wire (FieldType)
open Frames (substitute substitute_form)
open Publication (form)
open PortRules (str cells)
abbrev Ty := FieldType
abbrev Requirement := String × Ty

def fields : Ty → String → Option (List Ty)
  | .num,"s" => some [.num]
  | .obj,"bv" => some [.num]
  | .obj,"fv" => some [.label]
  | .obj,"ap" => some [.label,.objs]
  | .obj,"lam" => some [.binder,.obj]
  | .obj,"mlam" => some [.num,.labels,.obj]
  | .obj,"sub" => some [.obj,.obj]
  | .obj,"coll" => some [.collKind,.objs,.binder]
  | .objs,"cell" => some [.obj,.objs]
  | .labels,"cell" => some [.label,.labels]
  | .binder,"some" => some [.label]
  | .pair a b,"," => some [a,b]
  | .triple a b c,"," => some [a,b,c]
  | _,_ => none

def literal : Ty → Atom → Bool
  | .num,.symbol "z" | .objs,.symbol "nil" | .labels,.symbol "nil"
  | .unit,.symbol "unit" | .binder,.symbol "none" | .collKind,.symbol "vec"
  | .collKind,.symbol "bag" | .collKind,.symbol "set" | .label,.grounded (.string _) => true
  | _,_ => false

mutual
  inductive Fits : Ty → Atom → Prop where
    | atom {ty a} (ok : literal ty a = true) : Fits ty a
    | node {ty h ts xs} (layout : fields ty h = some ts) (args : FitArgs ts xs) : Fits ty (form h xs)
  inductive FitArgs : List Ty → List Atom → Prop where
    | nil : FitArgs [] []
    | cons {t a ts xs} (head : Fits t a) (tail : FitArgs ts xs) : FitArgs (t :: ts) (a :: xs)
end

theorem node_iff {ty h ts xs} (layout : fields ty h = some ts) :
    Fits ty (form h xs) ↔ FitArgs ts xs := by
  constructor
  · intro well
    cases well with
    | atom ok => cases ty <;> simp [form,literal] at ok
    | node other args => obtain rfl := Option.some.inj (other.symm.trans layout); exact args
  · exact .node layout

def collect (f : Ty → Atom → Option (List Requirement)) : List Ty → List Atom → Option (List Requirement)
  | [],[] => some []
  | t :: ts,x :: xs => return (← f t x) ++ (← collect f ts xs)
  | _,_ => none

def requirements : Nat → Ty → Atom → Option (List Requirement)
  | 0 => fun _ _ => none
  | n+1 => fun ty a => match a with
    | .var x => some [(x,ty)]
    | .expression (.symbol h :: xs) => do collect (requirements n) (← fields ty h) xs
    | _ => if literal ty a then some [] else none

def Holds (σ : String → Atom) (rs : List Requirement) := ∀ r ∈ rs, Fits r.2 (σ r.1)

theorem holds_append {σ xs ys} : Holds σ (xs ++ ys) ↔ Holds σ xs ∧ Holds σ ys := by
  simp [Holds,or_imp,forall_and]

private theorem collect_ok (f : Ty → Atom → Option (List Requirement)) (σ : String → Atom)
    (ih : ∀ t a rs, f t a = some rs → (Fits t (substitute σ a) ↔ Holds σ rs))
    {ts xs rs} (read : collect f ts xs = some rs) : FitArgs ts (xs.map (substitute σ)) ↔ Holds σ rs := by
  induction ts generalizing xs rs with
  | nil => cases xs <;> cases read; exact ⟨(fun _ r h => nomatch h),fun _ => .nil⟩
  | cons t ts tail =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases hx : f t x with
      | none => simp [collect,hx] at read
      | some a =>
        cases hs : collect f ts xs with
        | none => simp [collect,hx,hs] at read
        | some b =>
          obtain rfl : a ++ b = rs := by simpa [collect,hx,hs] using read
          rw [holds_append,←ih _ _ _ hx,←tail hs]
          exact ⟨fun h => by cases h with | cons a b => exact ⟨a,b⟩,fun ⟨a,b⟩ => .cons a b⟩

private theorem fixed {ty a} (ok : literal ty a = true) (σ : String → Atom) :
    Fits ty (substitute σ a) := by
  have eq : substitute σ a = a := by
    unfold literal at ok; split at ok
    all_goals first | contradiction | simp [substitute]
  rw [eq]; exact .atom ok

theorem requirements_iff {n ty a rs} (read : requirements n ty a = some rs) (σ : String → Atom) :
    Fits ty (substitute σ a) ↔ Holds σ rs := by
  induction n generalizing ty a rs with
  | zero => contradiction
  | succ n ih =>
    unfold requirements at read
    split at read
    · obtain rfl := Option.some.inj read
      simp [Holds]
    · rename_i h xs
      cases layout : fields ty h with
      | none => simp [layout] at read
      | some ts =>
        rw [show Atom.expression (.symbol h :: xs) = form h xs from rfl,substitute_form,node_iff layout]
        exact collect_ok _ σ (fun _ _ _ r => ih r) (by simpa [layout] using read)
    · split at read
      · rename_i yes; obtain rfl := Option.some.inj read
        exact ⟨(fun _ r h => nomatch h),fun _ => fixed yes σ⟩
      · contradiction

def Value : Ty → Type
  | .num => Nat | .obj => Pattern | .objs => List Pattern | .label => String
  | .binder => Option String | .labels => List String | .collKind => CollType | .unit => Unit
  | .pair a b => Value a × Value b
  | .triple a b c => Value a × Value b × Value c

def put : (ty : Ty) → Value ty → Atom
  | .num => Payload.nat | .obj => Payload.raw | .objs => Payload.args | .label => str
  | .binder => Payload.opt | .labels => fun ds => cells (ds.map str)
  | .collKind => Payload.collection | .unit => fun _ => .symbol "unit"
  | .pair a b => fun v => form "," [put a v.1,put b v.2]
  | .triple a b c => fun v => form "," [put a v.1,put b v.2.1,put c v.2.2]

def Tuple : List Ty → Type
  | [] => Unit
  | t :: ts => Value t × Tuple ts

def pack : (ts : List Ty) → Tuple ts → List Atom
  | [],_ => []
  | t :: ts,v => put t v.1 :: pack ts v.2

private theorem terminal {ty a} (ok : literal ty a = true) : ∃ v, put ty v = a := by
  unfold literal at ok; split at ok
  all_goals first | contradiction | exact ⟨Nat.zero,rfl⟩ | exact ⟨[],rfl⟩ | exact ⟨(),rfl⟩ |
    exact ⟨none,rfl⟩ | exact ⟨.vec,rfl⟩ | exact ⟨.hashBag,rfl⟩ | exact ⟨.hashSet,rfl⟩ | exact ⟨_,rfl⟩

private theorem assemble {ty h ts} (layout : fields ty h = some ts) : ∀ xs : Tuple ts,
    ∃ v, put ty v = form h (pack ts xs) := by
  unfold fields at layout; split at layout
  all_goals first | contradiction | cases layout
  all_goals intro xs
  · exact ⟨Nat.succ xs.1,rfl⟩
  · exact ⟨.bvar xs.1,rfl⟩
  · exact ⟨.fvar xs.1,rfl⟩
  · exact ⟨.apply xs.1 xs.2.1,rfl⟩
  · exact ⟨.lambda xs.1 xs.2.1,rfl⟩
  · exact ⟨.multiLambda xs.1 xs.2.1 xs.2.2.1,rfl⟩
  · exact ⟨.subst xs.1 xs.2.1,rfl⟩
  · exact ⟨.collection xs.1 xs.2.1 xs.2.2.1,rfl⟩
  · exact ⟨xs.1 :: xs.2.1,rfl⟩
  · exact ⟨xs.1 :: xs.2.1,rfl⟩
  · exact ⟨some xs.1,rfl⟩
  · exact ⟨(xs.1,xs.2.1),rfl⟩
  · exact ⟨(xs.1,xs.2.1,xs.2.2.1),rfl⟩

mutual
  theorem represented {ty a} (ok : Fits ty a) : ∃ v, put ty v = a := by
    cases ok with
    | atom ok => exact terminal ok
    | node layout args =>
      obtain ⟨xs,eq⟩ := representedArgs args
      exact eq ▸ assemble layout xs
  private theorem representedArgs {ts xs} (ok : FitArgs ts xs) : ∃ vs, pack ts vs = xs := by
    cases ok with
    | nil => exact ⟨(),rfl⟩
    | cons h t =>
      obtain ⟨v,rfl⟩ := represented h
      obtain ⟨vs,rfl⟩ := representedArgs t
      exact ⟨(v,vs),rfl⟩
end

private theorem num (i : Nat) : Fits .num (Payload.nat i) := by
  induction i with
  | zero => exact .atom rfl
  | succ i ih => exact .node (h := "s") rfl (.cons ih .nil)

private theorem label (s : String) : Fits .label (str s) := .atom rfl
private theorem display (d : Option String) : Fits .binder (Payload.opt d) := by
  cases d with | none => exact .atom rfl | some a => exact .node (h := "some") rfl (.cons (label a) .nil)
private theorem displays (ds : List String) : Fits .labels (cells (ds.map str)) := by
  induction ds with
  | nil => exact .atom rfl
  | cons d ds ih => exact .node (h := "cell") rfl (.cons (label d) (.cons ih .nil))
private theorem kind (k : CollType) : Fits .collKind (Payload.collection k) := by cases k <;> exact .atom rfl

mutual
  theorem object : ∀ t : Pattern, Fits .obj (Payload.raw t)
    | .bvar i => .node (h := "bv") rfl (.cons (num i) .nil)
    | .fvar x => .node (h := "fv") rfl (.cons (label x) .nil)
    | .apply h xs => .node (h := "ap") rfl (.cons (label h) (.cons (objects xs) .nil))
    | .lambda d b => .node (h := "lam") rfl (.cons (display d) (.cons (object b) .nil))
    | .multiLambda k ds b => .node (h := "mlam") rfl (.cons (num k) (.cons (displays ds) (.cons (object b) .nil)))
    | .subst b x => .node (h := "sub") rfl (.cons (object b) (.cons (object x) .nil))
    | .collection k xs d => .node (h := "coll") rfl (.cons (kind k) (.cons (objects xs) (.cons (display d) .nil)))
  theorem objects : ∀ ts : List Pattern, Fits .objs (Payload.args ts)
    | [] => .atom rfl
    | t :: ts => .node (h := "cell") rfl (.cons (object t) (.cons (objects ts) .nil))
end

theorem object_iff (a : Atom) : Fits .obj a ↔ (RawHelper.readObject a).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · intro h; obtain ⟨v,rfl⟩ := represented h; exact ⟨v,(RawHelper.readObject_iff ..).mpr rfl⟩
  · rintro ⟨v,read⟩; rw [(RawHelper.readObject_iff ..).mp read]; exact object v

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
