module

public import Mettapedia.Algorithms.Compression.FramedTree
public import Mettapedia.UniversalAI.TimeBoundedAIXI.CodingBits

/-! # Exact structural fields for rules stored as atoms
The representation uses ordinary framed terms. A successful parse consumes
all fields; malformed data are not an empty program. Literal metagraph
terms are fields in their own right, not flattened tables or bit encodings.
These codecs are a reference representation, not a required native layout. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleData
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.UniversalAI.TimeBoundedAIXI.Coding (encodeNatBits decodeNatBits decodeNatBits_encodeNatBits)

structure Codec (A : Type*) where
  write : A → Tree
  read : Tree → Option A
  read_write : ∀ a, read (write a) = some a
  write_read : ∀ {t a}, read t = some a → write a = t

theorem Codec.exact (c : Codec A) (t : Tree) (a : A) : c.read t = some a ↔ t = c.write a :=
  ⟨fun h => (c.write_read h).symm,fun h => h ▸ c.read_write a⟩

def Codec.via (c : Codec B) (e : A ≃ B) : Codec A where
  write a := c.write (e a)
  read t := (c.read t).map e.symm
  read_write a := by simp [c.read_write]
  write_read h := by obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h; simpa using c.write_read hv

def raw : Codec Tree := ⟨id,some,fun _ => rfl,fun h => (Option.some.inj h).symm⟩

def bits : Codec (List Bool) where
  write := .leaf
  read | .leaf b => some b | _ => none
  read_write _ := rfl
  write_read := by intro t b h; cases t <;> cases h; rfl

/-- Scalar codes reject noncanonical bitstrings; they never turn an invalid
character into a default character or an oversized slot into zero. -/
def scalar (enc : A → List Bool) (dec : List Bool → A) (inv : ∀ a, dec (enc a) = a) : Codec A where
  write a := .leaf (enc a)
  read | .leaf bs => if enc (dec bs) = bs then some (dec bs) else none | _ => none
  read_write a := by simp [inv]
  write_read := by
    intro t a h; cases t with
    | node => cases h
    | leaf bs =>
      change (if enc (dec bs) = bs then some (dec bs) else none) = some a at h
      split at h
      · cases h; exact congrArg Tree.leaf ‹_›
      · contradiction

def natural : Codec Nat := scalar encodeNatBits decodeNatBits decodeNatBits_encodeNatBits
def character : Codec Char := scalar (fun c => encodeNatBits c.toNat) (fun b => Char.ofNat (decodeNatBits b))
  (by intro c; simp)

def unit : Codec Unit where
  write _ := .node [] []
  read | .node [] [] => some () | _ => none
  read_write _ := rfl
  write_read := by intro t a h; split at h <;> cases h; rfl

structure Fields (A : Type*) where
  write : A → List Tree
  read : List Tree → Option A
  read_write : ∀ a, read (write a) = some a
  write_read : ∀ {ts a}, read ts = some a → write a = ts

def done_ : Fields Unit where
  write _ := []
  read | [] => some () | _ => none
  read_write _ := rfl
  write_read := by intro ts a h; cases ts <;> cases h; rfl

def field (c : Codec A) (more : Fields B) : Fields (A × B) where
  write x := c.write x.1 :: more.write x.2
  read | [] => none | t::ts => match c.read t, more.read ts with
    | some a,some b => some (a,b)
    | _,_ => none
  read_write := by
    rintro ⟨x,y⟩
    dsimp only
    rw [c.read_write,more.read_write]
  write_read := by
    intro ts x h; cases ts with
    | nil => cases h
    | cons t ts =>
      cases ha : c.read t <;> cases hb : more.read ts <;> simp only [ha,hb,reduceCtorEq,Option.some.injEq] at h
      subst x; exact congrArg₂ List.cons (c.write_read ha) (more.write_read hb)

def record (tag : List Bool) (fields : Fields A) : Codec A where
  write a := .node tag (fields.write a)
  read | .leaf _ => none | .node t ts => if t = tag then fields.read ts else none
  read_write a := by change (if tag = tag then fields.read (fields.write a) else none) = _; simp [fields.read_write]
  write_read := by
    intro t a h; cases t with
    | leaf => cases h
    | node b ts =>
      change (if b = tag then fields.read ts else none) = some a at h
      split at h
      · subst b; rw [fields.write_read h]
      · contradiction

def many (c : Codec A) : Fields (List A) where
  write := List.map c.write
  read := List.mapM c.read
  read_write xs := by induction xs with
                      | nil => rfl
                      | cons _ xs ih => simp [c.read_write,ih]
  write_read := by
    intro ts; induction ts with
    | nil => intro xs h; cases h; rfl
    | cons t ts ih =>
      intro xs h
      rw [List.mapM_cons] at h
      obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as,hs,g⟩ := Option.bind_eq_some_iff.mp rest
      cases g; exact congrArg₂ List.cons (c.write_read ha) (ih hs)

def vector (c : Codec A) : Codec (List A) := record [] (many c)
def pair (a : Codec A) (b : Codec B) : Codec (A × B) :=
  (record [] (field a (field b done_))).via
    ⟨fun (x,y) => (x,y,()),fun (x,y,_) => (x,y),by rintro ⟨_,_⟩; rfl,by rintro ⟨_,_,⟨⟩⟩; rfl⟩

def either (l : Codec A) (r : Codec B) : Codec (Sum A B) where
  write | .inl a => .node [false] [l.write a] | .inr b => .node [true] [r.write b]
  read | .node [false] [x] => (l.read x).map Sum.inl
       | .node [true] [x] => (r.read x).map Sum.inr
       | _ => none
  read_write := by rintro (a|b) <;> simp [l.read_write,r.read_write]
  write_read := by
    intro t a h; split at h
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg (fun t => (.node [false] [t] : Tree)) (l.write_read hx)
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg (fun t => (.node [true] [t] : Tree)) (r.write_read hx)
    · contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleData
