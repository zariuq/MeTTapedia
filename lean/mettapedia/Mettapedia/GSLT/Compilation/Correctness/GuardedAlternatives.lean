module

public import Mettapedia.GSLT.Compilation.Correctness.TelescopeCalls

/-!
# Alternatives on closed inputs

An inference may require several independent judgments about the same
input. Only the premises can be supplied as facts. All conclusions have
the same form. In particular there is no assumption of the conclusion,
or possibility of combining premises about different inputs.

The entries below specify a fragment of the ordinary judgment language.
Its meaning is given by the existing telescope signature and call layout.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.GuardedAlternatives

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Inputs are closed records. Their own binding structure is internal. -/
def records (D : Type) : Model where
  Val := D
  ren _ x := x
  ren_id _ := rfl
  ren_comp _ _ _ := rfl
  read _ _ a
    | .fvar n => (a n).bind fun p => if p.1 = 0 then some p.2 else none
    | _ => none
  read_ren := by
    intro A scope a p f
    cases p <;> try rfl
    rename_i n
    simp [Assign.ren,Option.map_bind]
  holds r _ _ x y := r = .equation ∧ x = y
  holds_ren _ _ _ _ _ _ h := h

structure Interface where
  sort : String
  result : String
  inputs : List String

structure Alternative where
  label : String
  needs : List String
  deriving DecidableEq, Repr

/-- Extract a candidate list. Reconstruction of all the original rows
must be proved before using this view, so a change of argument,
additional condition or lost binder cannot silently pass. -/
def project (bs : Blocks) : List Alternative :=
  bs.inferences.map fun r => ⟨r.name,(slots r).map fun l => l.call.head⟩

def use (k : String) : Call := ⟨k,[.fvar "d"]⟩
def test (k : String) : Leaf := ⟨[],[],use k⟩

namespace Interface
variable (I : Interface)

def forms : List Declaration :=
  (I.result :: I.inputs).map fun k => ⟨k,[.base I.sort],[],.ordinary⟩

def row (c : Alternative) : Inference :=
  ⟨c.label,[("d",.base I.sort)],c.needs.map (fun k => .call (use k)),use I.result⟩

def page (cs : List Alternative) : Blocks := ⟨I.forms,[],cs.map I.row⟩

abbrev Key := Fin I.forms.length

def zero : I.Key := ⟨0,by simp [forms]⟩

def key (k : String) : I.Key := (declIndex I.forms k).getD I.zero

/-- An unknown premise or a recursive reference to the conclusion fails this check. -/
def declared (k : String) : Bool :=
  decide (declIndex I.forms k = some (I.key k) ∧ (I.forms[I.key k]).name = k ∧ k ≠ I.result)

def valid (cs : List Alternative) : Bool := cs.all fun c => c.needs.all I.declared

theorem keys {cs : List Alternative} (ok : I.valid cs) {c : Alternative} (hc : c ∈ cs)
    {k : String} (hk : k ∈ c.needs) : I.declared k :=
  List.all_eq_true.mp (List.all_eq_true.mp ok c hc) k hk

theorem first : declIndex I.forms I.result = some I.zero := by
  have hit (ds : List Declaration) :
      declIndex (⟨I.result,[.base I.sort],[],.ordinary⟩ :: ds) I.result =
        some ⟨0,by simp⟩ := by rw [declIndex, ite_eq_left rfl]
  exact hit (I.inputs.map fun k => ⟨k,[.base I.sort],[],.ordinary⟩)

theorem places_eq (k : I.Key) : places (I.forms[k]) = [.base I.sort] := by
  have h : I.forms[k] ∈ I.forms := List.getElem_mem k.isLt
  obtain ⟨_,_,e⟩ := List.mem_map.mp h
  rw [← e]
  rfl

theorem ports (c : Alternative) : slots (I.row c) = c.needs.map test ∧
    conditionsList [] (I.row c).premises = [] := by
  unfold slots row
  induction c.needs with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    simp only [List.map_cons,leavesList,leaves,conditionsList,conditions,List.cons_append,
      List.nil_append,ih.1,ih.2,test,and_self]

variable {D : Type}
abbrev Fact (D : Type) := Judgment (records D) I.forms

def fact (k : I.Key) (d : D) : I.Fact D := (k,[d])

def argument (a : Assign D) : Option D :=
  (a "d").bind fun p => if p.1 = 0 then some p.2 else none

theorem read (a : Assign D) (n : String) (i : I.Key) (index : declIndex I.forms n = some i) :
    readCall (records D) I.forms [] a (use n) = (argument a).map (I.fact i) := by
  simp only [readCall,use,index,Option.bind_some,I.places_eq,readArgs]
  change ((argument a).bind fun x => some [x]).map (fun xs => (i,xs)) = _
  cases argument a <;> rfl

abbrev system (D : Type) (rs : List Inference) :=
  (signature (records D) I.forms rs).signature weakening.wk

abbrev Proof (rs : List Inference) (hs : List (I.Fact D)) (j : I.Fact D) :=
  Derivation (I.system D rs) ⟨(0 : Nat),hs,j⟩

/-- Only observations justified for their own input may be used. -/
def Allowed (knows : String → D → Prop) (hs : List (I.Fact D)) : Prop :=
  ∀ j ∈ hs, (I.forms[j.1]).name ≠ I.result ∧ ∃ x, j.2 = [x] ∧ knows (I.forms[j.1]).name x

def answers (bs : Blocks) (knows : String → D → Prop) (d : D) : Prop :=
  bs.declarations = I.forms ∧ bs.formation = [] ∧
  ∃ hs, I.Allowed knows hs ∧ ∃ t, JudgmentCalls.returns
    (TelescopeCalls.layout weakening (TelescopeCalls.Authored.order (records D) I.forms bs.inferences))
    ⟨(0 : Nat),hs,I.fact I.zero d⟩ t

private theorem var_mem {α : Type} {xs : List α} {x : α} (v : Var xs x) : x ∈ xs := by
  induction v with
  | here => exact List.mem_cons_self
  | there _ ih => exact List.mem_cons_of_mem _ ih

private theorem mem_var {α : Type} {xs : List α} {x : α} (m : x ∈ xs) : Nonempty (Var xs x) := by
  induction m with
  | head => exact ⟨.here⟩
  | tail _ _ ih => exact ih.map Var.there

private def subgoal (hs : List (I.Fact D)) {j : I.Fact D} {r : Inference}
    (i : Instance (records D) I.forms r j) (l : Leaf) (m : l ∈ slots r) :
    Sequent (judgments (records D) I.forms) :=
  ⟨contexts.extAll (0 : Nat) (l.scope.map Prod.snd).reverse,
    List.append ((readFacts (records D) I.forms l.scope.length i.assign l.facts).get (i.facts _ m))
      (weakenHyps (Jd := judgments (records D) I.forms) (Γ := (0 : Nat)) weakening.wk (l.scope.map Prod.snd).reverse hs),
    (readCall (records D) I.forms (names l.scope) i.assign l.call).get (i.premises _ m)⟩

private theorem splitProof (rs : List Inference) (hs : List (I.Fact D)) (j : I.Fact D) :
    Nonempty (I.Proof rs hs j) ↔ j ∈ hs ∨ ∃ r ∈ rs, ∃ i : Instance (records D) I.forms r j,
      ∀ l, ∀ m : l ∈ slots r, Nonempty (Derivation (I.system D rs) (I.subgoal hs i l m)) := by
  constructor
  · rintro ⟨⟨(v | ⟨o,i⟩),children⟩⟩
    · exact .inl (var_mem v)
    · change Fin rs.length at o
      refine .inr ⟨rs[o],List.getElem_mem _,i,?_⟩
      intro l m
      obtain ⟨k,e⟩ := List.mem_iff_get.mp m
      subst l
      exact ⟨children k⟩
  · rintro (h | ⟨r,m,i,all⟩)
    · obtain ⟨v⟩ := mem_var h
      exact ⟨.node (.inl v) (fun e => nomatch e)⟩
    · obtain ⟨k,e⟩ := List.mem_iff_get.mp m
      subst r
      exact ⟨.node (.inr ⟨k,i⟩) (fun s => Classical.choice (all _ (List.getElem_mem s.isLt)))⟩

private theorem at_test (hs : List (I.Fact D)) {j : I.Fact D} {r : Inference}
    (i : Instance (records D) I.forms r j) {k : String} (hk : I.declared k)
    (m : test k ∈ slots r) {d : D} (a : argument (D := D) i.assign = some d) :
    I.subgoal hs i (test k) m = ⟨(0 : Nat),hs,I.fact (I.key k) d⟩ := by
  have eq := I.read (D := D) i.assign k _ (of_decide_eq_true hk).1
  rw [a,Option.map_some] at eq
  have val := Option.get_of_eq_some (i.premises _ m) eq
  exact congrArg (fun x => (⟨(0 : Nat),hs,x⟩ : Sequent (judgments (records D) I.forms))) val

variable {cs : List Alternative} {hs : List (I.Fact D)} {d : D} {knows : String → D → Prop}

private theorem from_input (auth : I.Allowed knows hs) {k : String} (hk : I.declared k)
    (proof : Nonempty (I.Proof (cs.map I.row) hs (I.fact (I.key k) d))) : knows k d := by
  obtain ⟨_,name,diff⟩ := of_decide_eq_true hk
  rcases (I.splitProof ..).mp proof with given | ⟨r,m,i,_⟩
  · obtain ⟨x,e,value⟩ := (auth _ given).2
    change [d] = [x] at e
    change knows (I.forms[I.key k]).name x at value
    rw [name,← List.singleton_inj.mp e] at value
    exact value
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
    have e := i.concl
    rw [show (I.row c).conclusion = use I.result from rfl, I.read (D := D) i.assign _ _ I.first] at e
    obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp e
    have same : I.zero = I.key k := congrArg Prod.fst eq
    exact False.elim <| diff (name.symm.trans (congrArg (fun z => (I.forms.get z).name) same.symm))

private theorem demands (ok : I.valid cs) (auth : I.Allowed knows hs)
    (proof : Nonempty (I.Proof (cs.map I.row) hs (I.fact I.zero d))) :
    ∃ c ∈ cs, ∀ k ∈ c.needs, knows k d := by
  rcases (I.splitProof ..).mp proof with given | ⟨r,m,i,branches⟩
  · exact absurd rfl (auth _ given).1
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  have e := i.concl
  rw [show (I.row c).conclusion = use I.result from rfl, I.read (D := D) i.assign _ _ I.first] at e
  obtain ⟨x,a,eq⟩ := Option.map_eq_some_iff.mp e
  have same : x = d := List.singleton_inj.mp (congrArg Prod.snd eq)
  subst x
  refine ⟨c,hc,fun k hk => ?_⟩
  have seen := I.keys ok hc hk
  have child := branches (test k) (by rw [(I.ports c).1]; exact List.mem_map_of_mem hk)
  rw [I.at_test hs i seen _ a] at child
  exact I.from_input auth seen child

private theorem provide (ok : I.valid cs) {c : Alternative} (hc : c ∈ cs)
    (enough : ∀ k ∈ c.needs, knows k d) :
    ∃ hs, I.Allowed knows hs ∧ Nonempty (I.Proof (cs.map I.row) hs (I.fact I.zero d)) := by
  let facts := c.needs.map fun k => I.fact (I.key k) d
  let a : Assign D := fun _ => some (0,d)
  have read_input (k : String) (m : k ∈ c.needs) :
      readCall (records D) I.forms [] a (use k) = some (I.fact (I.key k) d) :=
    I.read a k _ (of_decide_eq_true (I.keys ok hc m)).1
  let i : Instance (records D) I.forms (I.row c) (I.fact I.zero d) := {
    assign := a
    concl := I.read a _ _ I.first
    premises := by
      intro l ml
      rw [(I.ports c).1] at ml
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ml
      exact Option.isSome_of_eq_some (read_input k hk)
    facts := by
      intro l ml
      rw [(I.ports c).1] at ml
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ml
      rfl
    conditions := by rw [(I.ports c).2]; simp }
  refine ⟨facts,?_, (I.splitProof ..).mpr (.inr ⟨_,List.mem_map_of_mem hc,i,?_⟩)⟩
  · intro j h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,name,diff⟩ := of_decide_eq_true (I.keys ok hc hk)
    change I.forms[I.key k].name ≠ _ ∧ _
    refine ⟨by rwa [name], d,rfl,?_⟩
    change knows (I.forms[I.key k]).name d
    rw [name]
    exact enough k hk
  · intro l ml
    have occ := ml
    rw [(I.ports c).1] at occ
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp occ
    rw [I.at_test facts i (I.keys ok hc hk) ml (d := d) rfl]
    exact (I.splitProof ..).mpr (.inl (List.mem_map_of_mem hk))

/-- The order of the premises and the alternatives is retained by the
call layout. The set of possible conclusions only sees membership. -/
theorem answers_iff (ok : I.valid cs) :
    I.answers (I.page cs) knows d ↔ ∃ c ∈ cs, ∀ k ∈ c.needs, knows k d := by
  constructor
  · rintro ⟨_,_,hs,auth,answer⟩
    exact I.demands ok auth ((JudgmentCalls.answers_iff _ _).mp answer)
  · rintro ⟨c,hc,h⟩
    obtain ⟨hs,auth,pr⟩ := I.provide ok hc h
    exact ⟨rfl,rfl,hs,auth,(JudgmentCalls.answers_iff _ _).mpr pr⟩

end Interface
end Mettapedia.GSLT.Compilation.Correctness.GuardedAlternatives
