module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls
public import Mettapedia.TypeTheory.IndexedPolynomialInduction
public import Mettapedia.TypeTheory.IndexedPolynomialSubstitution

/-!
# Dependent induction on returned judgments

An indexed polynomial supplies the constructors of an inductive family.
Its declaration gives the order in which to visit recursive fields.
The formation program returns a tree of rule applications. The induction
program asks for a result on every recursive child, then applies the
corresponding constructor method to those results in their own fibres.

Only the positions of an individual constructor must be finite. Two
positions can ask the same question. The set of indices, parameters,
constructor arguments and possible answers may all be infinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.InductionCalls

open Mettapedia.TypeTheory (IndexedPolynomial)
open Mettapedia.TypeTheory.JudgmentDerivation (Signature Derivation)
open Hosting.Premises.CallReturn
open CallFirings (Entry)

section Calls

variable {Q : Type} (V : Q → Type) [DecidableEq Q]

abbrev Block := Body Q (Σ q, V q) Empty
def Runs (A : Answers Q (Σ q, V q)) (code : Block V) (out : Σ q, V q) :=
  (withoutFresh code).holdsIn Empty.elim A out

/-- Each return is checked at its own key. The continuation receives
a dependent tuple of answers, indexed by the original positions. -/
def ask : {n : ℕ} → (q : Fin n → Q) → ((∀ i, V (q i)) → Block V) → Block V
  | 0, _, k => k (fun i => i.elim0)
  | n+1, q, k => .invoke (q 0) fun reply =>
    if h : reply.1 = q 0 then
      ask (n := n) (fun i => q i.succ)
        (fun tail => k (Fin.cons (α := fun i => V (q i)) (h ▸ reply.2) tail))
    else .refuse

theorem ask_iff (A : Answers Q (Σ q, V q)) {n : ℕ} (q : Fin n → Q)
    (k : (∀ i, V (q i)) → Block V) (out : Σ q, V q) :
    Runs V A (ask V q k) out ↔
      ∃ reply : ∀ i, V (q i), (∀ i, A (q i) ⟨q i, reply i⟩) ∧ Runs V A (k reply) out := by
  induction n with
  | zero =>
    rw [ask]
    constructor
    · exact fun h => ⟨_, fun i => i.elim0, h⟩
    · rintro ⟨reply, _, h⟩
      have empty : reply = (fun i => i.elim0) := funext fun i => i.elim0
      exact empty ▸ h
  | succ n ih =>
    rw [ask]
    change (∃ r, A (q 0) r ∧ Runs V A (if h : r.1 = q 0 then
      ask V (n := n) (fun i => q i.succ)
        (fun tail => k (Fin.cons (α := fun i => V (q i)) (h ▸ r.2) tail))
      else .refuse) out) ↔ _
    constructor
    · rintro ⟨⟨a,v⟩, seen, cont⟩
      dsimp only at cont
      split at cont
      next h =>
        subst a
        obtain ⟨vs, ready, result⟩ := (ih _ _).mp cont
        refine ⟨Fin.cons (α := fun i => V (q i)) v vs, ?_, result⟩
        intro i
        cases i using Fin.cases with
        | zero => exact seen
        | succ i => exact ready i
      next => exact False.elim cont
    · rintro ⟨vs, ready, result⟩
      refine ⟨_,ready 0,?_⟩
      simp only [dite_true]
      exact (ih _ _).mpr ⟨fun i => vs i.succ, fun i => ready i.succ, by
        have same : Fin.cons (α := fun i => V (q i)) (vs 0) (fun i => vs i.succ) = vs := by
          funext i
          cases i using Fin.cases <;> rfl
        exact same.symm ▸ result⟩

end Calls

section Formation

variable {B : Type} {I : B → Type} (P : IndexedPolynomial.{0,0,0,0} B I)

/-- A family with parameters is one signature of indexed judgments. -/
abbrev signature : Signature where
  Judgment := Σ b, I b
  Rule p := P.Shape p.1 p.2
  Premise r := P.Position r
  hypothesis {p} r i := ⟨p.1, P.next r i⟩

def derive {b : B} {i : I b} : P.Fix b i → Derivation (signature P) ⟨b,i⟩
  | .roll s children => .node s (fun p => derive (children p))

def recover {j : (signature P).Judgment} : Derivation (signature P) j → P.Fix j.1 j.2
  | .node s ds => .roll s (fun p => recover (ds p))

theorem recover_derive {b : B} {i : I b} (d : P.Fix b i) : recover P (derive P d) = d := by
  induction d with
  | roll s children ih =>
    rw [derive, recover]
    exact congrArg (IndexedPolynomial.Fix.roll s) (funext ih)

theorem derive_recover {j : (signature P).Judgment} (d : Derivation (signature P) j) :
    derive P (recover P d) = d := by
  induction d with
  | node s ds ih =>
    rw [recover, derive]
    exact congrArg (Derivation.node s) (funext ih)

variable {P} (L : JudgmentCalls.Layout (signature P))

theorem formation {b : B} (i : I b) (t : JudgmentCalls.Tree (signature P)) :
    JudgmentCalls.returns L ⟨b,i⟩ t ↔
      ∃! d : P.Fix b i, JudgmentCalls.emit L (derive P d) = t := by
  rw [JudgmentCalls.returns_iff]
  constructor
  · rintro ⟨d,rfl,_⟩
    refine ⟨recover P d, congrArg (JudgmentCalls.emit L) (derive_recover P d), fun other same => ?_⟩
    exact (recover_derive P other).symm.trans (congrArg (recover P) (JudgmentCalls.emit_injective L same))
  · rintro ⟨d,rfl,_⟩
    exact ⟨_,rfl,fun _ e => JudgmentCalls.emit_injective L e⟩

end Formation

section Induction

open Mettapedia.TypeTheory.IndexedPolynomial.Algebra (Displayed initial)

variable {B : Type} {I : B → Type} {P : IndexedPolynomial.{0,0,0,0} B I}

abbrev Query (P : IndexedPolynomial.{0,0,0,0} B I) := Σ b i, P.Fix b i

abbrev Motive (P : IndexedPolynomial.{0,0,0,0} B I) := ∀ b i, P.Fix b i → Type

abbrev family (M : Motive P) (q : Query P) := M q.1 q.2.1 q.2.2
abbrev Reply (M : Motive P) := Σ q, family M q

variable (L : JudgmentCalls.Layout (signature P))
  {M : Motive P} (d : Displayed (initial P) M)
  [DecidableEq (Query P)]

def site : Query P → L.Site
  | ⟨b,i,.roll s _⟩ => L.site (j := ⟨b,i⟩) s

/-- Only the immediate constructor and its recursive positions are
inspected. Every child result is returned by a separate call. -/
def body : Query P → Block (family M)
  | ⟨b,i,.roll s children⟩ =>
    let port := L.port (j := ⟨b,i⟩) s
    let fibres := fun p => M b (P.next s p) (children p)
    ask (family M) (fun k => ⟨b,P.next s (port k),children (port k)⟩) fun answers =>
      .yield ⟨⟨b,i,.roll s children⟩,
        d.act b i s children (Equiv.piCongrLeft fibres port answers)⟩

def entries (k : L.Site) : Entry (Query P) (Reply M) (Query P) where
  Param := { x // site L x = k }
  request x := x.val
  name x := x.val
  body x := body L d x.val

def compile := CallFirings.program (Entry.machine (entries L d))
def returns := CallFirings.Returns (compile L d)

theorem body_iff (A : Answers (Query P) (Reply M)) {b : B} {i : I b}
    (s : P.Shape b i) (children : ∀ p, P.Fix b (P.next s p)) (out : Reply M) :
    Runs (family M) A (body L d ⟨b,i,.roll s children⟩) out ↔
      ∃ vs : ∀ p, M b (P.next s p) (children p),
        (∀ p, A ⟨b,P.next s p,children p⟩ ⟨⟨b,P.next s p,children p⟩,vs p⟩) ∧
        (⟨⟨b,i,.roll s children⟩,d.act b i s children vs⟩ : Reply M) = out := by
  let port := L.port (j := ⟨b,i⟩) s
  let fibres := fun p => M b (P.next s p) (children p)
  let reindex := Equiv.piCongrLeft fibres port
  rw [body,ask_iff]
  constructor
  · rintro ⟨vs,ready,result⟩
    refine ⟨reindex vs, ?_, result⟩
    intro p
    obtain ⟨k,rfl⟩ := port.surjective p
    rw [show reindex vs (port k) = vs k from Equiv.piCongrLeft_apply_apply _ _ _ _]
    exact ready k
  · rintro ⟨vs,ready,rfl⟩
    refine ⟨reindex.symm vs,fun k => ?_,?_⟩
    · exact ready (port k)
    · change (⟨⟨b,i,.roll s children⟩,d.act b i s children (reindex (reindex.symm vs))⟩ :
        Reply M) = _
      rw [Equiv.apply_symm_apply]

/-- Independently, the unique section of the displayed algebra computes
the mathematical result at each input tree. -/
noncomputable def result (q : Query P) : Reply M :=
  ⟨q,d.initialSection.toFun q.1 q.2.1 q.2.2⟩

theorem closed :
    (Entry.calls (entries L d)).consequence (fun q out => result d q = out) ≤
      (fun q out => result d q = out) := by
  rintro _ out ⟨_,_,⟨k,⟨⟨b,i,t⟩,_⟩,rfl,rfl,rfl⟩,run⟩
  cases t with
  | roll s children =>
    obtain ⟨vs,ready,rfl⟩ := (body_iff L d (fun q out => result d q = out) s children out).mp run
    have same : (fun p => d.initialSection.toFun b (P.next s p) (children p)) = vs :=
      funext fun p => eq_of_heq (Sigma.mk.inj (ready p)).2
    subst vs
    rfl

theorem complete {b : B} {i : I b} (t : P.Fix b i) :
    (Entry.calls (entries L d)).leastModel ⟨b,i,t⟩ (result d ⟨b,i,t⟩) := by
  induction t with
  | @roll i s children ih =>
    rw [← Program.consequence_leastModel]
    refine ⟨_,_,⟨site L ⟨b,i,.roll s children⟩,⟨⟨b,i,.roll s children⟩,rfl⟩,rfl,rfl,rfl⟩,?_⟩
    exact (body_iff L d _ s children _).mpr ⟨_,ih,rfl⟩

/-- Every input has exactly the result computed by dependent induction,
including its own index and parameter. -/
theorem returns_iff (q : Query P) (out : Reply M) :
    returns L d q out ↔ result d q = out := by
  rw [returns,compile,Entry.returns_iff,← Program.leastModel_iff_derivable]
  refine ⟨Program.leastModel_le _ (closed L d) q out, ?_⟩
  rintro rfl
  exact complete L d q.2.2

theorem output_iff (b : B) (i : I b) (t : P.Fix b i) (y : M b i t) :
    returns L d ⟨b,i,t⟩ ⟨⟨b,i,t⟩,y⟩ ↔ d.initialSection.toFun b i t = y := by
  rw [returns_iff]
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2,
    fun h => congrArg (Sigma.mk (β := family M) ⟨b,i,t⟩) h⟩

/-- Reordering independent recursive calls changes their traces but
preserves the answer because the method receives its own positions. -/
theorem reorder (other : JudgmentCalls.Layout (signature P)) (q : Query P) (r : Reply M) :
    returns L d q r ↔ returns other d q r :=
  (returns_iff L d q r).trans (returns_iff other d q r).symm

/-- A fibre map commuting with the constructor methods transports the
answer of a computation. -/
theorem transport {N : Motive P} (d' : Displayed (initial P) N)
    (mapping : ∀ b i t, M b i t → N b i t)
    (law : ∀ b i (s : P.Shape b i) (children : ∀ p, P.Fix b (P.next s p))
      (hs : ∀ p, M b (P.next s p) (children p)),
      mapping b i (.roll s children) (d.act b i s children hs) =
        d'.act b i s children (fun p => mapping b (P.next s p) (children p) (hs p)))
    {b : B} {i : I b} {t : P.Fix b i} {y : M b i t}
    (answered : returns L d ⟨b,i,t⟩ ⟨⟨b,i,t⟩,y⟩) :
    returns L d' ⟨b,i,t⟩ ⟨⟨b,i,t⟩,mapping b i t y⟩ := by
  rw [output_iff] at answered ⊢
  rw [← answered]
  exact (d.initialSection_naturality d' mapping law b i t).symm

/-- A raw formation receipt determines both the input of induction and
the unique typed result returned by its calls. -/
theorem on_formation {b : B} {i : I b} {t : JudgmentCalls.Tree (signature P)}
    (formed : JudgmentCalls.returns L ⟨b,i⟩ t) :
    ∃! pair : Σ x : P.Fix b i, M b i x,
      JudgmentCalls.emit L (derive P pair.1) = t ∧
        returns L d ⟨b,i,pair.1⟩ ⟨⟨b,i,pair.1⟩,pair.2⟩ := by
  obtain ⟨x,emitted,unique⟩ := (formation L i t).mp formed
  refine ⟨⟨x,d.initialSection.toFun b i x⟩,⟨emitted,(output_iff _ _ _ _ _ _).mpr rfl⟩,?_⟩
  rintro ⟨z,out⟩ ⟨hz,ho⟩
  obtain rfl := unique z hz
  have same := (output_iff _ _ _ _ _ _).mp ho
  exact congrArg (Sigma.mk (β := M b i) z) same.symm

end Induction

section BaseChange

open Mettapedia.TypeTheory.IndexedPolynomial (Fix)
open Mettapedia.TypeTheory.IndexedPolynomial.Algebra (Displayed initial)

variable {B C D : Type} {I : B → Type} {P : IndexedPolynomial.{0,0,0,0} B I}
  (L : JudgmentCalls.Layout (signature P))

/-- The declarations and their order pull back against the direction
of the map of parameters. No representative of a fibre is chosen. -/
def reindex (f : C → B) : JudgmentCalls.Layout (signature (P.reindex f)) where
  Site := L.Site
  site {j} r := L.site (j := ⟨f j.1,j.2⟩) r
  count {j} r := L.count (j := ⟨f j.1,j.2⟩) r
  port {j} r := L.port (j := ⟨f j.1,j.2⟩) r

theorem reindex_site (f : C → B) (c : C) (i : I (f c)) (t : (P.reindex f).Fix c i) :
    site (reindex L f) ⟨c,i,t⟩ = site L ⟨f c,i,Fix.reindexTo P f t⟩ := by
  rw [← Fix.rollExtension_out (P.reindex f) t]
  generalize Fix.out (P.reindex f) t = layer
  obtain ⟨s,cs⟩ := layer
  rfl

variable {M : Motive P} (d : Displayed (initial P) M)

theorem reindex_iff (f : C → B) [DecidableEq (Query P)] [DecidableEq (Query (P.reindex f))]
    (c : C) (i : I (f c)) (t : (P.reindex f).Fix c i) (v : M (f c) i (Fix.reindexTo P f t)) :
    returns (reindex L f) (d.reindex f) ⟨c,i,t⟩ ⟨⟨c,i,t⟩,v⟩ ↔
      returns L d ⟨f c,i,Fix.reindexTo P f t⟩ ⟨⟨f c,i,Fix.reindexTo P f t⟩,v⟩ := by
  rw [output_iff, output_iff, d.reindex_initialSection]

private theorem transport_eq {A : Type} {F : A → Type} {x y : A}
    (h : x = y) (a b : F x) : a = b ↔ (h ▸ a : F y) = (h ▸ b : F y) := by
  cases h
  rfl

/-- Two consecutive changes of base give the same answer as their
composite, including the transport in a genuinely dependent motive. -/
theorem reindex_comp (f : C → B) (g : D → C)
    [DecidableEq (Query ((P.reindex f).reindex g))] [DecidableEq (Query (P.reindex (f ∘ g)))]
    (z : D) (i : I (f (g z))) (t : ((P.reindex f).reindex g).Fix z i)
    (v : M (f (g z)) i (Fix.reindexTo P f (Fix.reindexTo (P.reindex f) g t))) :
    returns (reindex (reindex L f) g) ((d.reindex f).reindex g) ⟨z,i,t⟩ ⟨⟨z,i,t⟩,v⟩ ↔
      returns (reindex L (f ∘ g)) (d.reindex (f ∘ g)) ⟨z,i,t⟩
        ⟨⟨z,i,t⟩,((Fix.reindexTo_comp P f g t) ▸ v : M (f (g z)) i (Fix.reindexTo P (f ∘ g) t))⟩ := by
  erw [output_iff, output_iff, ← d.initialSection_reindex_comp]
  exact transport_eq (F := M (f (g z)) i) (Fix.reindexTo_comp P f g t) _ _

end BaseChange

end Mettapedia.GSLT.Compilation.Correctness.InductionCalls
