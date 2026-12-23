module

public import Mettapedia.Data.Except.BindOk
public import Mettapedia.Validation.MeTTa.Relay.GroundReplay
public import Mettapedia.Languages.MeTTa.Relay.ConstructorLayer

/-!
# Reading suspended calls from the constructor expression

Generate requests from the receiver's own field plan, not from
the proposed residual. The expression is held fixed across the
member check and this reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.LayerReplay

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource Ground
open Mettapedia.Languages.MeTTa.Relay
open ConstructorLayer (call jobs pass)
open MaterialWitness (Stop Report Explains inspect height)

variable {n count : ℕ} {axes : List (Axis 0)} {b : Base.{0} 0}
    {roles : Roles 0} {d : Rows roles axes count} {Γ : Context 0 n}
    {r : Row axes Γ} {e : Values b Γ} {i : Indices b axes}
    {label : Fin count → DeclName}

theorem recovered (inj : Function.Injective label) (w : Witness b d i) {fuel : ℕ}
    {r : Report (Explains d label (w.term label))}
    (ran : inspect d label (height (w.term label)) (w.term label) fuel = .ok r) :
    r.result = vector b i := by
  obtain ⟨cost,ok,early⟩ := MaterialWitness.word inj w
  by_cases small : fuel < cost
  · have eq := early _ le_rfl _ small
    dsimp only at eq
    rw [ran] at eq
    contradiction
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  obtain ⟨v,h,keys,_⟩ := ok _ le_rfl extra
  dsimp only at h
  rw [ran] at h
  cases h
  exact keys

def collect (d : Rows roles axes count) (label : Fin count → DeclName) (op : Raw) :
    List Shape → List Raw → ℕ → Except Stop (List Raw × ℕ)
  | [],[],fuel => .ok ([],fuel)
  | .data::ps,_::xs,fuel => collect d label op ps xs fuel
  | .child::ps,t::xs,fuel => do
    let r ← inspect d label (height t) t fuel
    let (tail,left) ← collect d label op ps xs r.remaining
    return (call op r.result t :: tail,left)
  | _,_,_ => .error .outside

theorem collect_exact (inj : Function.Injective label) (op : Raw)
    (s : Supply b d r e i) {fuel : ℕ} {answer : List Raw × ℕ}
    (ran : collect d label op r.shapes (s.terms label) fuel = .ok answer) :
    answer.1 = jobs label op s := by
  induction r generalizing fuel answer with
  | endAt =>
    cases s
    rw [Row.shapes,Supply.terms,collect] at ran
    cases ran; rw [jobs]
  | bind a r ih =>
    cases s with
    | number x rest =>
      erw [Row.shapes,Argument.shape,Supply.terms,collect] at ran
      erw [jobs]
      exact ih rest ran
    | child w rest =>
      rw [Row.shapes,Argument.shape,Supply.terms,collect] at ran
      obtain ⟨r,h,more⟩ := Except.bind_eq_ok ran
      obtain ⟨⟨tail,f⟩,done,e⟩ := Except.bind_eq_ok more
      cases e
      rw [jobs]
      exact congrArg₂ List.cons (congrArg (fun ks => call op ks _) (recovered inj w h)) (ih rest done)

open InductionArticle (Article Entry)
open ConstructorLayer (tags operation one_layer supply more pass_beta)
open InductionPrinciple (arrange)
open InductionEquations (law)
open MaterialWitness (locate)

def openTerm (d : Rows roles axes count) (label : Fin count → DeclName)
    (op : Raw) (arms : List Raw) (t : Raw) (fuel : ℕ) : Except Stop Raw := do
  let some hit := locate label t | throw .outside
  let some arm := arms[hit.val.1.val]? | throw .outside
  let extra ← collect d label op (d hit.val.1).shapes hit.val.2 fuel
  let some v := pass arm (hit.val.2 ++ extra.1) | throw .outside
  return v

theorem submitted (inj : Function.Injective label) {tag : Fin count}
    (xs : Supply b d (d tag) (available roles b) i) (op : Raw)
    {arms : List Raw} {arm result : Raw} {fuel : ℕ} (armAt : arms[tag.val]? = some arm)
    (read : openTerm d label op arms ((Witness.cite tag xs).term label) fuel = .ok result) :
    pass arm (xs.terms label ++ jobs label op xs) = some result := by
  rw [Witness.term,openTerm,MaterialWitness.locate_constructor inj] at read
  dsimp only at read
  rw [armAt] at read
  obtain ⟨r,h,more⟩ := Except.bind_eq_ok read
  rw [collect_exact inj op xs h] at more
  split at more
  · cases more; assumption
  · contradiction

open ProductRecursion (Reduces)
open InductionClient (Request)

variable {name : DeclName} {K : Raw} {cs : List Entry}

def Realizes (q : Request) (motive : Raw) (arms : List Raw)
    (indices : List ℕ) (t residual : Raw) :=
  ∃ (tag : Fin q.family.constructors.length) (fields : List Raw),
    ∃ eq actual,
      t = applyArgs (.const q.family.constructors[tag].label) fields ∧
      law q tag.val = some eq ∧
      supply eq ((motive :: arms) ++ fields) = some actual ∧
      Reduces actual.type (call motive indices t) ∧
      Reduces actual.left (call (operation q motive arms) indices t) ∧
      Reduces actual.right residual

def calculate (c : MaterialFormation.Compiled ⟨name,0,K,cs⟩) (level : Nat) (motive : Raw)
    (arms : List Raw) (t : Raw) (fuel : ℕ) :=
  openTerm c.rows (tags cs) (operation ⟨⟨name,0,K,cs⟩,level⟩ motive arms) arms t fuel

theorem at_witness (c : MaterialFormation.Compiled ⟨name,0,K,cs⟩)
    {j : Indices b c.inputs.axes} (w : Witness b c.rows j) (level : Nat) (motive : Raw)
    {methods : List (DeclName × Raw)} {arms : List Raw} {fuel : ℕ} {result : Raw}
    (ordered : arrange (cs.map Entry.label) methods = some arms)
    (read : calculate c level motive arms (w.term (tags cs)) fuel = .ok result) :
    Realizes ⟨⟨name,0,K,cs⟩,level⟩ motive arms (vector b j) (w.term (tags cs)) result := by
  obtain ⟨tag,xs,arm,eq,actual,head,_,select,built,seen,A,l,r⟩ :=
    one_layer c w level motive ordered
  have inj : Function.Injective (tags cs) := MaterialWitness.names c
  rw [head] at read
  have applied := submitted inj xs _ select read
  refine ⟨tag,xs.terms (tags cs),eq,actual,?_,built,seen,A,l,r.trans ?_⟩
  · rw [head,Witness.term]; rfl
  · rw [← more]
    exact pass_beta applied

def execute (level : Nat) (motive : Raw) (methods : List (DeclName × Raw)) (t : Raw)
    (fuel : ℕ) : (a : Article) → MaterialFormation.Compiled a → Except Stop Raw
  | ⟨_,0,_,ctors⟩,c => do
    let some arms := arrange (ctors.map Entry.label) methods | throw .outside
    calculate c level motive arms t fuel
  | ⟨_,_+1,_,_⟩,_ => .error .outside

def Computes (q : Request) (motive : Raw) (methods : List (DeclName × Raw))
    (t T result : Raw) :=
  ∃ (arms : List Raw) (indices : List ℕ), arrange (q.family.constructors.map Entry.label) methods = some arms ∧
    T = applyArgs (.const q.family.name) (indices.map ProductRecursion.numeral) ∧
    Realizes q motive arms indices t result

/-- Acceptance of the independently reconstructed expression gives
an instance of the generated equation at the very same root. -/
theorem execute_sound {a : Article} {c : MaterialFormation.Compiled a}
    {level : Nat} {motive : Raw} {methods : List (DeclName × Raw)}
    {t T result : Raw} {fuel : ℕ} (word : MaterialWitness.Meaning a c t T)
    (done : execute level motive methods t fuel a c = .ok result) :
    Computes ⟨a,level⟩ motive methods t T result := by
  cases a with | mk nm p kind ctors =>
    cases p with
    | succ => exact False.elim word
    | zero =>
      let base : Base.{0} 0 := .plain Fin.elim0 Catalogue.finite
      obtain ⟨i,w,eq,showing,_,_⟩ := word base
      subst t
      rw [execute] at done
      split at done
      · rename_i arms present
        exact ⟨arms,vector base i,present,eq.symm,at_witness c w level motive present done⟩
      · contradiction

theorem collect_finite (inj : Function.Injective label) (op : Raw)
    (s : Supply b d r e i) :
    ∃ cost, ∀ extra, collect d label op r.shapes (s.terms label) (cost + extra) =
      .ok (jobs label op s,extra) := by
  induction r with
  | endAt =>
    cases s
    exact ⟨0,fun t => by simp [Supply.terms,Row.shapes,jobs,collect]⟩
  | bind a r ih =>
    cases s with
    | number x rest =>
      erw [Row.shapes,Argument.shape,Supply.terms,jobs]
      obtain ⟨cost,ok⟩ := ih rest
      exact ⟨cost,fun t => ok t⟩
    | child w rest =>
      obtain ⟨head,seen,_⟩ := MaterialWitness.word inj w
      obtain ⟨cost,ok⟩ := ih rest
      refine ⟨head+cost,fun t => ?_⟩
      obtain ⟨u,h,ans,left⟩ := seen _ le_rfl (cost+t)
      dsimp only at h
      rw [Row.shapes,Argument.shape,Supply.terms,jobs,Nat.add_assoc,collect,h]
      simp only [Except.bind,bind,ans,left,ok]
      rfl

/-- Every checked word can be opened if every method has enough
explicit arguments. The threshold does not promise to normalize
the resulting computation. -/
theorem finite_at_witness (c : MaterialFormation.Compiled ⟨name,0,K,cs⟩)
    {j : Indices b c.inputs.axes} (w : Witness b c.rows j) (level : Nat) (motive : Raw)
    {methods : List (DeclName × Raw)} {arms : List Raw}
    (ordered : arrange (cs.map Entry.label) methods = some arms)
    (wide : ∀ (k : Fin cs.length) arm, (cs[k].label,arm) ∈ methods →
      ConstructorLayer.arity cs[k].printed ≤ ConstructorLayer.width arm) :
    ∃ cost result, ∀ fuel ≥ cost, execute level motive methods
      (w.term (tags cs)) fuel _ c = .ok result := by
  let op := operation ⟨⟨name,0,K,cs⟩,level⟩ motive arms
  obtain ⟨tag,s,arm,_,_,head,named,armAt,_,_,_,_,_⟩ :=
    one_layer c w level motive ordered
  have inj : Function.Injective (tags cs) := MaterialWitness.names c
  obtain ⟨cost,ok⟩ := collect_finite inj op s
  have enough := wide tag arm named
  rw [← (ConstructorLayer.row_written c tag).2,← ConstructorLayer.arguments (tags cs) s op] at enough
  obtain ⟨value,run⟩ := ConstructorLayer.enough_binders enough
  refine ⟨cost,value,fun fuel h => ?_⟩
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [execute,ordered,head,Witness.term]
  change openTerm c.rows (tags cs) op arms _ _ = _
  rw [openTerm,MaterialWitness.locate_constructor inj]
  simp only [armAt,ok,bind,Except.bind,run]
  rfl

end Mettapedia.Validation.MeTTa.Relay.LayerReplay
