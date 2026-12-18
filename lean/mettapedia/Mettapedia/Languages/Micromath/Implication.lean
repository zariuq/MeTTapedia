module

public import Mettapedia.Languages.Micromath.Checking

/-!
# Applying proved implication schemata in Micromath

These are constructors for the existing proof trees. A law occupies a
symbol and is proved once in two formal arguments. Specializing it requires
equations for the instantiated subterms, along with truth preservation
and elimination of a true antecedent. Each premise is then consumed by
two kernel substitutions. There is no new logical primitive.

All claims are relative to the supplied list of starting facts. Fresh
definitions must be justified at the boundary that supplies these facts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.Implication

open Checking

/-- An existing checked proof with an independently specified conclusion. -/
abbrev Evidence (facts : List Claim) (c : Claim) :=
  {p : Certificate // accepted facts p = true ∧ p.concl = c}

variable {facts : List Claim} {a b c d t : Claim}

theorem Evidence.holds {D : Type*} (p : Evidence facts c) (φ : Assignment D)
    (proj : Projects φ) (valid : ∀ h ∈ facts, Holds φ h) : Holds φ c := by
  rw [← p.property.2]
  exact accepted_holds φ proj facts valid p.val p.property.1

def source (member : c ∈ facts) : Evidence facts c :=
  ⟨.node c .assumption 0 Fin.elim0,by
    simp [accepted,Logic.Derivation.valid,interface,validate,member,Logic.Derivation.concl]⟩

def first (facts : List Claim) (x y : Symbol) : Evidence facts (projectionFirst x y) :=
  ⟨.node (projectionFirst x y) .projectionFirst 0 Fin.elim0,by
    simp [accepted,Logic.Derivation.valid,interface,validate,projectionFirst,Logic.Derivation.concl]⟩

def second (facts : List Claim) (x y : Symbol) : Evidence facts (projectionSecond x y) :=
  ⟨.node (projectionSecond x y) .projectionSecond 0 Fin.elim0,by
    simp [accepted,Logic.Derivation.valid,interface,validate,projectionSecond,Logic.Derivation.concl]⟩

def refl (facts : List Claim) (x : Symbol) : Evidence facts (reflexivity x) :=
  ⟨.node (reflexivity x) .reflexivity 0 Fin.elim0,by
    simp [accepted,Logic.Derivation.valid,interface,validate,reflexivity,Logic.Derivation.concl]⟩

theorem join_four (p : Evidence facts a) (q : Evidence facts b)
    (r : Evidence facts c) (s : Evidence facts d) (tag : RuleTag)
    (ok : validate facts tag [a,b,c,d] t = true) :
    accepted facts (.node t tag 4 (fun i => [p.val,q.val,r.val,s.val][i.val]'i.isLt)) = true := by
  have p' := p.property.1
  have q' := q.property.1
  have r' := r.property.1
  have s' := s.property.1
  unfold accepted at *
  erw [Logic.Derivation.valid]
  simp [List.ofFn_succ,p',q',r',s']
  erw [p.property.2,q.property.2,r.property.2,s.property.2]
  exact ok

def sub1 (p : Evidence facts a) (q : Evidence facts b)
    (r : Evidence facts c) (s : Evidence facts d) (guard : Substitute1Guard a b c d) :
    Evidence facts ⟨d.out,a.f,b.out,c.out⟩ :=
  ⟨.node ⟨d.out,a.f,b.out,c.out⟩ .substitute1 4 (fun i => [p.val,q.val,r.val,s.val][i.val]'i.isLt),
    join_four p q r s .substitute1 (by simp [validate,substitute1?,guard]),rfl⟩

def sub2 (p : Evidence facts a) (q : Evidence facts b)
    (r : Evidence facts c) (s : Evidence facts d) (guard : Substitute2Guard a b c d) :
    Evidence facts ⟨d.out,a.out,b.x,b.y⟩ :=
  ⟨.node ⟨d.out,a.out,b.x,b.y⟩ .substitute2 4 (fun i => [p.val,q.val,r.val,s.val][i.val]'i.isLt),
    join_four p q r s .substitute2 (by simp [validate,substitute2?,guard]),rfl⟩

variable {truth imp p q x y u v : Symbol}

/-- Transport a pointwise equality by ordinary substitution. -/
def trans (firstEq : Evidence facts (symbolEquality x y))
    (secondEq : Evidence facts (symbolEquality y v)) : Evidence facts (symbolEquality x v) :=
  sub1 secondEq (first facts 0 1) (second facts 0 1) firstEq ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Reverse a proved equality using the two projections. -/
def symm (e : Evidence facts (symbolEquality x y)) : Evidence facts (symbolEquality y x) :=
  sub2 e (first facts 0 1) (second facts 0 1) (refl facts y)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Exact two-substitution detachment. The final law says that
`imp truth q` is q and is also required to be proved. -/
def detach (arrow : Evidence facts ⟨truth,imp,p,q⟩)
    (input : Evidence facts (symbolEquality truth p))
    (unitLaw : Evidence facts ⟨q,imp,truth,q⟩) :
    Evidence facts (symbolEquality truth q) :=
  let step := sub1 arrow input (refl facts q) (refl facts truth)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  sub2 unitLaw (refl facts truth) (refl facts q) step ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Apply a pointwise theorem at the chosen pair of arguments. -/
def specialize (law : Evidence facts (symbolEquality truth q))
    (fixed : Evidence facts ⟨truth,truth,x,y⟩) : Evidence facts ⟨truth,q,x,y⟩ :=
  sub1 law (first facts x y) (second facts x y) fixed ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A special case of substitution. An application of the template has
been proved, and z is the name of the result at those arguments. -/
def named {z : Symbol} (proof : Evidence facts ⟨truth,q,x,y⟩)
    (value : Evidence facts ⟨z,q,x,y⟩) : Evidence facts (symbolEquality truth z) :=
  sub2 value (refl facts x) (refl facts y) proof ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Syntactic evidence for the instantiation of one curried law. Its
arguments are packed into x and y. A link exhibits the template's outer
implication, the two argument expansions, and the true-antecedent law.
No link supplies the truth of a premise or of the requested conclusion. -/
inductive Instance (facts : List Claim) (truth imp x y : Symbol) :
    Symbol → List Symbol → Symbol → Type where
  | leaf {formal z : Symbol} (value : Evidence facts ⟨z,formal,x,y⟩) :
      Instance facts truth imp x y formal [] z
  | arrow {root a b head rest z : Symbol} {ps : List Symbol}
      (body : Evidence facts ⟨root,imp,a,b⟩)
      (left : Evidence facts ⟨head,a,x,y⟩)
      (right : Evidence facts ⟨rest,b,x,y⟩)
      (unitLaw : Evidence facts ⟨rest,imp,truth,rest⟩)
      (more : Instance facts truth imp x y b ps z) :
      Instance facts truth imp x y root (head :: ps) z

/-- Ordered proofs, one for each occurrence of a premise. -/
abbrev Inputs (facts : List Claim) (truth : Symbol) (ps : List Symbol) :=
  ∀ i : Fin ps.length, Evidence facts (symbolEquality truth (ps.get i))

def Instance.run {ps : List Symbol} {root z : Symbol}
    (inst : Instance facts truth imp x y root ps z)
    (law : Evidence facts ⟨truth,root,x,y⟩)
    (inputs : Inputs facts truth ps) : Evidence facts (symbolEquality truth z) :=
  match inst with
  | .leaf value => named law value
  | .arrow body left right unitLaw more =>
    let arrow := sub1 body left right law ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    let tail := detach arrow (inputs ⟨0,by simp⟩) unitLaw
    let rest := sub1 right (refl facts x) (refl facts y) tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    more.run rest (fun i => inputs i.succ)

/-- The chosen interpretation supplies term equations for the particular
substitution. The law at the root is independently fixed by the library. -/
structure Reading (facts : List Claim) (truth imp root : Symbol) (ps : List Symbol) (z : Symbol) where
  x : Symbol
  y : Symbol
  constant : Evidence facts ⟨truth,truth,x,y⟩
  tree : Instance facts truth imp x y root ps z

def Reading.apply {ps : List Symbol} {root z : Symbol}
    (r : Reading facts truth imp root ps z)
    (law : Evidence facts (symbolEquality truth root))
    (inputs : Inputs facts truth ps) : Evidence facts (symbolEquality truth z) :=
  r.tree.run (specialize law r.constant) inputs

end Mettapedia.Languages.Micromath.Implication
