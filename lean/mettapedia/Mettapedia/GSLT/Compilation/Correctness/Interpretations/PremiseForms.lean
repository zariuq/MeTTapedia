module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms

/-!
# The premises of a rule as finite data

An installed rule opens its premises by a function of the substitution,
the context and the local assumptions. The declaration it comes from is
finite. Here the declaration is read once, in the formal telescope, for
every form of premise: judgments, equations, steps, paths and tests, also
below fresh names, under local assumptions and at each member of a
collection. Opening the result gives back the premises of the rule.

Two readings can be compared. The premises of one may then be a
rearrangement of some of the premises of the other.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr CollType)
open ParametricDecode (Hypothesis)

variable {ds : Signature} {l m n : Nat}

inductive PremiseForm (ds : Signature) : Nat → Type where
  | empty {m : Nat} : PremiseForm ds m
  | both {m : Nat} (p q : PremiseForm ds m) : PremiseForm ds m
  | goal {m : Nat} (g : Goal ds m) : PremiseForm ds m
  | fresh {m : Nat} (a : Term m) (p : PremiseForm ds (m+1)) : PremiseForm ds m
  | assuming {m : Nat} (h : Call ds m) (p : PremiseForm ds m) : PremiseForm ds m
  | each {m : Nat} (k : CollType) (a xs : Term m) (p : PremiseForm ds (m+1)) : PremiseForm ds m
  /-- The value of a parameter at the current member of the innermost test. -/
  | entry {m : Nat} (a ys : Term m) (p : PremiseForm ds (m+1)) : PremiseForm ds m
  deriving DecidableEq

namespace PremiseForm

/-- The premises at a substitution, a context and local assumptions, for the
member at place `j` of the innermost test. The operands of a test are
computed after the substitution. -/
def branchAt : {m : Nat} → PremiseForm ds m → Nat → Branch ds m
  | _,.empty,_ => together []
  | _,.both p q,j => together [p.branchAt j,q.branchAt j]
  | _,.goal g,_ => Guard.ask g
  | _,.fresh a p,j => Motion.fresh a (p.branchAt j)
  | _,.assuming h p,j => Motion.assuming h (p.branchAt j)
  | _,.each k a xs p,_ => eachApplied k a xs p.branchAt
  | _,.entry a ys p,j => Motion.entry a ys j (p.branchAt j)

/-- The premises of a rule stand in no test. -/
def branch (p : PremiseForm ds m) : Branch ds m := p.branchAt 0

/-- A condition on the goals at every depth. -/
def every (P : {k : Nat} → Goal ds k → Bool) : {m : Nat} → PremiseForm ds m → Bool
  | _,.empty => true
  | _,.both p q => p.every P && q.every P
  | _,.goal g => P g
  | _,.fresh _ p => p.every P
  | _,.assuming _ p => p.every P
  | _,.each _ _ _ p => p.every P
  | _,.entry _ _ p => p.every P

/-- No comparison and no freshness test occurs at any depth. -/
def untested (p : PremiseForm ds m) : Bool :=
  p.every fun | .absent .. | .apart .. => false | _ => true

/-! ### Reading a declaration -/

theorem judgment_branch (q : Call ds m) (j : Nat) :
    @one ds m (.judgment q) = @branchAt ds m (.goal (.judgment q)) j := by
  funext n σ Γ hs
  simp [one,branchAt,Guard.ask,Guard.instanceAt]

section Reader

variable (e : Entry) (sig : Signature) (guess : Suggestions)

def ofScoped (k : Judgments.Claim) (ends : Option (TypeExpr × TypeExpr)) (x y : Pattern) :
    List TypeExpr → {n : Nat} → Scope n → Option (PremiseForm sig n)
  | [],_,s => do
    let a ← comparison sig guess s k ends (← expression e s.names x) (← expression e s.names y)
    return .goal a
  | a :: rest,_,s => do
    let domain ← s.sort a
    return .fresh domain (← ofScoped k ends x y rest (s.bind none domain))

def ofMember : List String → {n : Nat} → Scope n →
    ({k : Nat} → Scope k → Option (PremiseForm sig k)) → Option (PremiseForm sig n)
  | [],_,s,read => read s
  | y :: ys,_,s,read => do
    let some (.var i) := s.names y | none
    let (.vec,a) ← collElement? (s.context.lookup i) | none
    return .entry a (.var i) (← ofMember ys (s.value y a) read)

mutual
def ofPremise {n : Nat} (s : Scope n) : Hypothesis TypeExpr → Option (PremiseForm sig n)
  | .call fact => return .goal (.judgment (← readCall e sig s.names fact))
  | .assuming h body => do
    let fact ← readCall e sig s.names h
    return .assuming fact (← ofPremises s body)
  | .fresh x a body => do
    let domain ← s.sort a
    return .fresh domain (← ofPremises (s.bind (some x) domain) body)
  | .proving k bs ends x y => ofScoped e sig guess k ends x y bs.reverse s
  | .absent x term => do
    let v ← s.names x
    let t ← expression e s.names term
    return .goal (.absent ⟨← guess s.context v,v⟩ ⟨← guess s.context t,t⟩)
  | .each c x p => do
    let (xs,k,a) ← s.collection c
    let ys := (LocalReplies.inside c x p).filter (0 < s.tests ·)
    return .each k a xs (← ofMember sig ys (s.bind (some x) a) fun s => ofPremise s p)
termination_by structural p => p

def ofPremises {n : Nat} (s : Scope n) : List (Hypothesis TypeExpr) → Option (PremiseForm sig n)
  | [] => some .empty
  | p :: ps => return .both (← ofPremise s p) (← ofPremises s ps)
termination_by structural ps => ps
end

variable {e sig guess}

theorem ofScoped_branch (k : Judgments.Claim) (ends : Option (TypeExpr × TypeExpr))
    (x y : Pattern) (bs : List TypeExpr) {n : Nat} (s : Scope n) (j : Nat) :
    below e sig guess k ends x y bs s =
      (ofScoped e sig guess k ends x y bs s).map fun q => @branchAt sig n q j := by
  induction bs generalizing n with
  | nil =>
    rw [below,ofScoped]
    cases expression e s.names x with
    | none => rfl
    | some l =>
      cases expression e s.names y with
      | none => rfl
      | some r =>
        simp only [bind,Option.bind]
        cases comparison sig guess s k ends l r <;> rfl
  | cons a rest ih =>
    rw [below,ofScoped]
    cases s.sort a with
    | none => rfl
    | some domain =>
      have next := ih (s.bind none domain)
      simp only [bind,Option.bind,next]
      cases ofScoped e sig guess k ends x y rest (s.bind none domain) <;> rfl

theorem ofMember_branch {read : {k : Nat} → Scope k → Option (Branch sig k)}
    {form : {k : Nat} → Scope k → Option (PremiseForm sig k)}
    (same : ∀ {k} (s : Scope k) j, read s = (form s).map fun q => @branchAt sig k q j)
    (ys : List String) {n : Nat} (s : Scope n) :
    perMember sig ys s read = (ofMember sig ys s form).map fun q j => @branchAt sig n q j := by
  induction ys generalizing n with
  | nil =>
    rw [perMember,ofMember]
    have any := same s
    cases seen : form s with
    | none => simp only [any 0,seen]; rfl
    | some q =>
      rw [any 0]
      simp only [seen] at any ⊢
      exact congrArg some (funext fun j => Option.some.inj ((any 0).symm.trans (any j)))
  | cons y ys ih =>
    rw [perMember,ofMember]
    cases s.names y with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      rename_i i
      cases found : collElement? (s.context.lookup i) with
      | none => simp only [bind,Option.bind,found]; rfl
      | some row =>
        obtain ⟨k,a⟩ := row
        cases k <;> simp only [bind,Option.bind,found] <;> try rfl
        rw [ih]
        cases ofMember sig ys (s.value y a) form <;> rfl

mutual
theorem ofPremise_branch {n : Nat} (s : Scope n) (j : Nat) : (p : Hypothesis TypeExpr) →
    premise e sig guess s p = (ofPremise e sig guess s p).map fun q => @branchAt sig n q j
  | .call fact => by
    rw [premise,ofPremise]
    cases readCall e sig s.names fact with
    | none => rfl
    | some q => exact congrArg some (judgment_branch q j)
  | .assuming h body => by
    rw [premise,ofPremise,ofPremises_branch s j body]
    cases readCall e sig s.names h with
    | none => rfl
    | some q => cases ofPremises e sig guess s body <;> rfl
  | .fresh x a body => by
    rw [premise,ofPremise]
    cases s.sort a with
    | none => rfl
    | some domain =>
      have next := ofPremises_branch (s.bind (some x) domain) j body
      simp only [bind,Option.bind,next]
      cases ofPremises e sig guess (s.bind (some x) domain) body <;> rfl
  | .proving k bs ends x y => by
    rw [premise,ofPremise]
    exact ofScoped_branch k ends x y bs.reverse s j
  | .absent x term => by
    rw [premise,ofPremise]
    cases s.names x with
    | none => rfl
    | some v =>
      cases expression e s.names term with
      | none => rfl
      | some t =>
        simp only [bind,Option.bind]
        cases guess s.context v with
        | none => rfl
        | some a => cases guess s.context t <;> rfl
  | .each c x p => by
    rw [premise,ofPremise]
    cases s.collection c with
    | none => rfl
    | some found =>
      obtain ⟨xs,k,a⟩ := found
      have next := ofMember_branch (fun s j => ofPremise_branch s j p)
        ((LocalReplies.inside c x p).filter (0 < s.tests ·)) (s.bind (some x) a)
      simp only [bind,Option.bind,next]
      cases ofMember sig ((LocalReplies.inside c x p).filter (0 < s.tests ·))
        (s.bind (some x) a) fun s => ofPremise e sig guess s p <;> rfl
termination_by structural p => p

/-- The reader succeeds exactly where the premises are installed, and it
returns the same premises. -/
theorem ofPremises_branch {n : Nat} (s : Scope n) (j : Nat) : (ps : List (Hypothesis TypeExpr)) →
    premises e sig guess s ps = (ofPremises e sig guess s ps).map fun q => @branchAt sig n q j
  | [] => by rw [premises,ofPremises]; rfl
  | p :: ps => by
    rw [premises,ofPremises,ofPremise_branch s j p,ofPremises_branch s j ps]
    cases ofPremise e sig guess s p <;> cases ofPremises e sig guess s ps <;> rfl
termination_by structural ps => ps
end

end Reader

/-! ### Rearrangement -/

/-- The premises written side by side. -/
def parts : PremiseForm ds m → List (PremiseForm ds m)
  | .empty => []
  | .both p q => p.parts ++ q.parts
  | p => [p]

/-- Each premise of the second form occurs in the first, below the same
names and under the same assumptions. -/
def supplies : {m : Nat} → (p q : PremiseForm ds m) → Bool
  | _,_,.empty => true
  | _,p,.both q r => p.supplies q && p.supplies r
  | _,p,.goal g => p.parts.any fun | .goal h => decide (h = g) | _ => false
  | _,p,.fresh a q => p.parts.any fun
    | .fresh b r => decide (b = a) && r.supplies q
    | _ => false
  | _,p,.assuming h q => p.parts.any fun
    | .assuming g r => decide (g = h) && r.supplies q
    | _ => false
  | _,p,.each k a xs q => p.parts.any fun
    | .each l b ys r => decide (l = k ∧ b = a ∧ ys = xs) && r.supplies q
    | _ => false
  | _,p,.entry a ys q => p.parts.any fun
    | .entry b zs r => decide (b = a ∧ zs = ys) && r.supplies q
    | _ => false
termination_by structural _ _ q => q

variable {e : Entry} {D : Sequent ds → Prop}

theorem fresh_holds (a : Term m) (body : Branch ds (m+1)) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) :
    Tasks.Holds e D (Motion.fresh a body σ Γ hs) ↔
      Valid e [.scope (Γ.snoc (subst σ a))] ∧
        Tasks.Holds e D (body (liftSub σ) (Γ.snoc (subst σ a)) (hs.map Call.weaken)) := by
  simp only [Motion.fresh,Tasks.Holds,Valid,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]
  tauto

theorem assuming_holds (h : Call ds m) (body : Branch ds m) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) :
    Tasks.Holds e D (Motion.assuming h body σ Γ hs) ↔
      Valid e ((h.atSub σ).requirements Γ) ∧
        Tasks.Holds e D (body σ Γ (h.atSub σ :: hs)) := by
  simp only [Motion.assuming,Tasks.Holds,Valid,List.forall_mem_append]
  tauto

theorem both_holds (p q : PremiseForm ds m) (j : Nat) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) :
    Tasks.Holds e D ((both p q).branchAt j σ Γ hs) ↔
      Tasks.Holds e D (p.branchAt j σ Γ hs) ∧ Tasks.Holds e D (q.branchAt j σ Γ hs) := by
  simp only [branchAt,together,Tasks.holds_all,List.map_cons,List.map_nil,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true]

theorem empty_holds (j : Nat) (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    Tasks.Holds e D ((empty : PremiseForm ds m).branchAt j σ Γ hs) := by
  simp [branchAt,together,Tasks.holds_all]

theorem parts_hold (p : PremiseForm ds m) (j : Nat) (σ : Assignment m n) (Γ : Context n)
    (hs : List (Call ds n)) :
    Tasks.Holds e D (p.branchAt j σ Γ hs) ↔
      ∀ q ∈ p.parts, Tasks.Holds e D (q.branchAt j σ Γ hs) := by
  induction p with
  | empty => simpa [parts] using empty_holds j σ Γ hs
  | both p q left right =>
    rw [both_holds,left,right,parts,List.forall_mem_append]
  | _ => simp [parts]

/-- The conditions of `q` hold at every opening where those of `p` do. -/
theorem supplied {p q : PremiseForm ds m} (ok : p.supplies q) (j : Nat) (σ : Assignment m n)
    (Γ : Context n) (hs : List (Call ds n)) (given : Tasks.Holds e D (p.branchAt j σ Γ hs)) :
    Tasks.Holds e D (q.branchAt j σ Γ hs) := by
  induction q generalizing n j with
  | empty => exact empty_holds j σ Γ hs
  | both q r left right =>
    rw [supplies,Bool.and_eq_true] at ok
    exact (both_holds ..).mpr ⟨left ok.1 j σ Γ hs given,right ok.2 j σ Γ hs given⟩
  | goal g =>
    rw [supplies,List.any_eq_true] at ok
    obtain ⟨r,mem,same⟩ := ok
    cases r <;> try contradiction
    obtain rfl := of_decide_eq_true same
    exact (parts_hold ..).mp given _ mem
  | fresh a q ih =>
    rw [supplies,List.any_eq_true] at ok
    obtain ⟨r,mem,same⟩ := ok
    cases r <;> try contradiction
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp same
    obtain rfl := of_decide_eq_true eq
    obtain ⟨scope,body⟩ := (fresh_holds ..).mp ((parts_hold ..).mp given _ mem)
    exact (fresh_holds ..).mpr ⟨scope,ih rest _ _ _ _ body⟩
  | assuming h q ih =>
    rw [supplies,List.any_eq_true] at ok
    obtain ⟨r,mem,same⟩ := ok
    cases r <;> try contradiction
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp same
    obtain rfl := of_decide_eq_true eq
    obtain ⟨formed,body⟩ := (assuming_holds ..).mp ((parts_hold ..).mp given _ mem)
    exact (assuming_holds ..).mpr ⟨formed,ih rest _ _ _ _ body⟩
  | each k a xs q ih =>
    rw [supplies,List.any_eq_true] at ok
    obtain ⟨r,mem,same⟩ := ok
    cases r <;> try contradiction
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp same
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true eq
    obtain ⟨formed,b,ys,shown,typed,body⟩ :=
      (eachApplied_iff ..).mp ((parts_hold ..).mp given _ mem)
    exact (eachApplied_iff ..).mpr ⟨formed,b,ys,shown,typed,
      fun seen => ih rest _ _ _ _ (body seen)⟩
  | entry a ys q ih =>
    rw [supplies,List.any_eq_true] at ok
    obtain ⟨r,mem,same⟩ := ok
    cases r <;> try contradiction
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp same
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true eq
    obtain ⟨b,vs,v,shown,place,typed,body⟩ := (entry_iff ..).mp ((parts_hold ..).mp given _ mem)
    exact (entry_iff ..).mpr ⟨b,vs,v,shown,place,typed,ih rest _ _ _ _ body⟩

/-! ### Formal substitution -/

def atSub : {m n : Nat} → Assignment m n → PremiseForm ds m → PremiseForm ds n
  | _,_,_,.empty => .empty
  | _,_,τ,.both p q => .both (p.atSub τ) (q.atSub τ)
  | _,_,τ,.goal g => .goal (g.atSub τ)
  | _,_,τ,.fresh a p => .fresh (subst τ a) (p.atSub (liftSub τ))
  | _,_,τ,.assuming h p => .assuming (h.atSub τ) (p.atSub τ)
  | _,_,τ,.each k a xs p => .each k (subst τ a) (subst τ xs) (p.atSub (liftSub τ))
  | _,_,τ,.entry a ys p => .entry (subst τ a) (subst τ ys) (p.atSub (liftSub τ))
termination_by structural _ _ _ p => p

theorem operand_rename (ρ : Ren m n) (σ : Assignment n l) (t : Term m) :
    Guard.operand σ (rename ρ t) = Guard.operand (fun i => σ (ρ i)) t := by
  induction t generalizing n l with
  | app f x left right =>
    rw [rename,Guard.operand,Guard.operand,left,right]
  | lam b ih =>
    rw [rename,Guard.operand,Guard.operand,ih]
    exact congrArg (fun τ => Tm.lam (Guard.operand τ b)) (funext (liftSub_liftRen_apply σ ρ))
  | var i => rfl
  | const c => rfl
  | head h => rfl
  | pi a b => exact subst_rename σ ρ (.pi a b)
  | sigma a b => exact subst_rename σ ρ (.sigma a b)
  | id a x y => exact subst_rename σ ρ (.id a x y)
  | pair a b => exact subst_rename σ ρ (.pair a b)
  | fst p => exact subst_rename σ ρ (.fst p)
  | snd p => exact subst_rename σ ρ (.snd p)
  | refl p => exact subst_rename σ ρ (.refl p)

/-- The arguments contain no application that a later substitution could
compute. Variables and constructor terms are of this kind. -/
def Inert (τ : Assignment m n) : Prop :=
  ∀ {l} (σ : Assignment n l) i, Guard.operand σ (τ i) = subst σ (τ i)

theorem Inert.lift {τ : Assignment m n} (inert : Inert τ) : Inert (liftSub τ) := by
  intro l σ i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [liftSub_succ,operand_rename,inert,subst_rename]

theorem operand_twice {τ : Assignment m n} (inert : Inert τ) (σ : Assignment n l) (t : Term m) :
    Guard.operand σ (subst τ t) = Guard.operand (fun i => subst σ (τ i)) t := by
  induction t generalizing n l with
  | var i => exact inert σ i
  | app f x left right => rw [subst,Guard.operand,Guard.operand,left inert,right inert]
  | lam b ih =>
    rw [subst,Guard.operand,Guard.operand,ih inert.lift]
    exact congrArg (fun ρ => Tm.lam (Guard.operand ρ b)) (funext (liftSub_comp_apply σ τ))
  | const c => rfl
  | head h => rfl
  | pi a b => exact subst_comp σ τ (.pi a b)
  | sigma a b => exact subst_comp σ τ (.sigma a b)
  | id a x y => exact subst_comp σ τ (.id a x y)
  | pair a b => exact subst_comp σ τ (.pair a b)
  | fst p => exact subst_comp σ τ (.fst p)
  | snd p => exact subst_comp σ τ (.snd p)
  | refl p => exact subst_comp σ τ (.refl p)

theorem instance_twice {τ : Assignment m n} (g : Goal ds m)
    (ok : Inert τ ∨ (goal g).untested) (σ : Assignment n l) :
    Guard.instanceAt σ (g.atSub τ) = Guard.instanceAt (fun i => subst σ (τ i)) g := by
  rcases ok with inert | plain
  · cases g <;> simp only [Guard.instanceAt,Goal.atSub,Endpoint.atSub,Call.atSub,subst_comp,
      operand_twice inert]
  · cases g <;> first
      | exact absurd plain Bool.false_ne_true
      | simp only [Guard.instanceAt,Goal.atSub,Endpoint.atSub,Call.atSub,subst_comp]

/-- Opening after a formal substitution is opening at the composite. -/
theorem branch_atSub {τ : Assignment m n} (p : PremiseForm ds m)
    (ok : Inert τ ∨ p.untested) (j : Nat) (σ : Assignment n l) (Γ : Context l)
    (hs : List (Call ds l)) :
    (p.atSub τ).branchAt j σ Γ hs = p.branchAt j (fun i => subst σ (τ i)) Γ hs := by
  have member {m n l : Nat} (τ : Assignment m n) (σ : Assignment n l) (x : Term l) :
      (fun i => subst (Fin.cases x σ : Assignment (n+1) l) (liftSub τ i)) =
        (Fin.cases x fun i => subst σ (τ i) : Assignment _ l) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact subst_rename (Fin.cases x σ : Assignment (n+1) l) wk (τ i)
  induction p generalizing n l j with
  | empty => rfl
  | both p q left right =>
    have one := left (l := l) (ok.imp_right fun h => (Bool.and_eq_true_iff.mp h).1) j
    have two := right (l := l) (ok.imp_right fun h => (Bool.and_eq_true_iff.mp h).2) j
    simp only [atSub,branchAt,together,List.map_cons,List.map_nil,one,two]
  | goal g =>
    have again : (g.atSub τ).atSub σ = g.atSub (fun i => subst σ (τ i)) := by
      cases g <;> simp only [Goal.atSub,Endpoint.atSub,Call.atSub,subst_comp]
    simp only [atSub,branchAt,Guard.ask,instance_twice g ok,again]
    cases g <;> rfl
  | fresh a p ih =>
    have shift : (fun i => subst (liftSub σ) (liftSub τ i)) =
        liftSub (fun i => subst σ (τ i)) := funext (liftSub_comp_apply σ τ)
    have next := ih (l := l+1) (τ := liftSub τ) (ok.imp Inert.lift id)
    simp only [atSub,branchAt,Motion.fresh,next,shift,subst_comp]
  | assuming h p ih =>
    have again : (h.atSub τ).atSub σ = h.atSub (fun i => subst σ (τ i)) := by
      simp only [Call.atSub,subst_comp]
    have next := ih (l := l) (τ := τ) ok
    simp only [atSub,branchAt,Motion.assuming,next,again]
  | each k a xs p ih =>
    have next := ih (l := l) (τ := liftSub τ) (ok.imp Inert.lift id)
    have opened := ih (l := l+1) (τ := liftSub τ) (ok.imp Inert.lift id)
    have shift : (fun i => subst (liftSub σ) (liftSub τ i)) =
        liftSub (fun i => subst σ (τ i)) := funext (liftSub_comp_apply σ τ)
    simp only [atSub,branchAt,eachApplied,visit,members,Motion.fresh,next,opened,member,shift,
      subst_comp]
  | entry a ys p ih =>
    have next := ih (l := l) (τ := liftSub τ) (ok.imp Inert.lift id)
    have opened := ih (l := l+1) (τ := liftSub τ) (ok.imp Inert.lift id)
    have shift : (fun i => subst (liftSub σ) (liftSub τ i)) =
        liftSub (fun i => subst σ (τ i)) := funext (liftSub_comp_apply σ τ)
    simp only [atSub,branchAt,Motion.entry,Motion.fresh,next,opened,member,shift,subst_comp]

end PremiseForm

/-! ### The premises of an installed rule -/

/-- The declaration is read at its own position in the module. -/
def rootForm (T : Theory) (i : T.Index) :
    Option (PremiseForm T.judgments (T.atIndex i).size) := do
  let site := T.original i
  let current ← T.entry.atPosition (some site.afterObjects)
  let c ← clause site.statement
  let p ← parameters current c.arguments
  let q ← PremiseForm.ofPremises current T.judgments (T.advice T.entry site) (c.scope p) c.premises
  if eq : p.size = (T.atIndex i).size then return eq ▸ q else none

theorem rootForm_branch {T : Theory} {i : T.Index}
    {p : PremiseForm T.judgments (T.atIndex i).size} (seen : rootForm T i = some p) :
    @Scheme.premises _ (T.atIndex i) = @PremiseForm.branch _ _ p := by
  obtain ⟨e,atSite,c,q,source,scope,branch,g,read,_,computed⟩ := written _ _ _ (T.occurred i)
  unfold rootForm at seen
  simp only [atSite,source,scope,bind,Option.bind] at seen
  rw [PremiseForm.ofPremises_branch (j := 0)] at read
  revert p
  generalize (T.atIndex i) = actual at computed ⊢
  cases computed
  intro p seen
  obtain ⟨form,found,eq⟩ := Option.map_eq_some_iff.mp read
  rw [found] at seen
  simp only [dite_true,pure,Option.some.injEq] at seen
  cases seen
  exact eq.symm

/-- Every installed rule can be read in this form. -/
theorem rootForm_isSome (T : Theory) (i : T.Index) : (rootForm T i).isSome := by
  obtain ⟨e,atSite,c,q,source,scope,branch,g,read,_,computed⟩ := written _ _ _ (T.occurred i)
  rw [PremiseForm.ofPremises_branch (j := 0)] at read
  obtain ⟨form,found,_⟩ := Option.map_eq_some_iff.mp read
  have size : q.size = (T.atIndex i).size := by rw [← computed]
  unfold rootForm
  simp only [atSite,source,scope,bind,Option.bind,found,dite_eq_left size]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
