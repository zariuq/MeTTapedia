module

public import Mettapedia.Languages.Lean.KernelModule.ComparisonReplay
public import Mettapedia.Languages.Lean.Spec.AdmissionTransport

/-!
# Replaying declarations after a change of environment

A declaration and both pieces of its comparison evidence must agree on
the interpretation of names. A supporting host answer is a separate
observation. The finite set of such answers used in the derivation
includes negative lookups, in particular freshness at the declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace Host

private theorem depends {α β : Type} {f : Host → α} {g : Host → β}
    (uses : FiniteRead f) (through : ∀ h j, f h = f j → g h = g j) : FiniteRead g := by
  obtain ⟨N, S, agree⟩ := uses
  exact ⟨N, S, fun h j hn hs => through h j (agree h j hn hs)⟩

private theorem lists {α : Type} {rd : Host → KVal → Option α}
    (each : ∀ x, FiniteRead (fun h => rd h x)) (nil cons : String) (v : KVal) :
    FiniteRead (fun h => Read.list nil cons (rd h) v) := by
  induction v using Read.list.induct nil cons with
  | case1 | case2 => exact ⟨∅, ∅, by simp [Read.list]⟩
  | case3 x xs tail =>
    apply depends ((each x).combine tail)
    intro h j same
    obtain ⟨head, rest⟩ := Prod.mk.inj same
    simp only [Read.list, ite_true, head, rest]
  | case4 _ _ _ h => exact ⟨∅, ∅, by simp [Read.list, h]⟩
  | case5 t a b =>
    exact ⟨∅, ∅, fun h j _ _ =>
      (Read.list.eq_3 _ _ (rd h) t a b).trans (Read.list.eq_3 _ _ (rd j) t a b).symm⟩

private theorem exprs_read (v : KVal) : FiniteRead (fun h => Read.exprs h v) :=
  lists expr_read _ _ v

private theorem kind_read (v : KVal) : FiniteRead (fun h => Read.fieldKind h v) := by
  unfold Read.fieldKind
  split
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩
  · rename_i xs _ ix
    apply depends ((exprs_read xs).combine (exprs_read ix))
    intro h j same
    obtain ⟨args, indices⟩ := Prod.mk.inj same
    rw [args, indices]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

private theorem field_read (v : KVal) : FiniteRead (fun h => Read.field h v) := by
  unfold Read.field
  split
  · rename_i d t _ k
    apply depends ((expr_read d).combine ((expr_read t).combine (kind_read k)))
    intro h j same
    simp only [Prod.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

private theorem ctor_read (v : KVal) : FiniteRead (fun h => Read.ctor h v) := by
  unfold Read.ctor
  split
  · rename_i n ps fs r
    have fields : FiniteRead (fun h => Read.fields h fs) := lists field_read _ _ fs
    apply depends ((name_read n).combine ((exprs_read ps).combine (fields.combine (exprs_read r))))
    intro h j same
    simp only [Prod.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2.1, same.2.2.2]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

private theorem container_read (v : KVal) : FiniteRead (fun h => Read.container h v) := by
  unfold Read.container
  split
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩
  · rename_i n _ xs
    apply depends ((name_read n).combine (exprs_read xs))
    intro h j same
    obtain ⟨name, args⟩ := Prod.mk.inj same
    rw [name, args]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

private theorem itype_read (v : KVal) : FiniteRead (fun h => Read.itype h v) := by
  unfold Read.itype
  split
  · rename_i n t ix _ cs c
    have ctors : FiniteRead (fun h => Read.ctors h cs) := lists ctor_read _ _ cs
    apply depends ((name_read n).combine ((expr_read t).combine
      ((exprs_read ix).combine (ctors.combine (container_read c)))))
    intro h j same
    simp only [Prod.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

private theorem induct_read (v : KVal) : FiniteRead (fun h => Read.inductDecl h v) := by
  unfold Read.inductDecl
  split
  · rename_i ps ts
    have types : FiniteRead (fun h => Read.itypes h ts) := lists itype_read _ _ ts
    apply depends ((exprs_read ps).combine types)
    intro h j same
    obtain ⟨params, family⟩ := Prod.mk.inj same
    rw [params, family]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

private theorem defn_read (v : KVal) : FiniteRead (fun h => Read.defn h v) := by
  unfold Read.defn
  split
  · rename_i n t x
    apply depends ((name_read n).combine ((expr_read t).combine (expr_read x)))
    intro h j same
    simp only [Prod.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

/-- All declaration forms, including mutually recursive families with
indexed fields, use only a finite part of the name and text dictionaries. -/
theorem declaration_read (v : KVal) : FiniteRead (fun h => Read.decl h v) := by
  unfold Read.decl
  split
  · rename_i n _ t _
    apply depends ((name_read n).combine (expr_read t))
    intro h j same
    obtain ⟨name, type⟩ := Prod.mk.inj same
    rw [name, type]
  · rename_i n _ t x _
    apply depends ((name_read n).combine ((expr_read t).combine (expr_read x)))
    intro h j same
    simp only [Prod.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2]
  · rename_i n _ t x
    apply depends ((name_read n).combine ((expr_read t).combine (expr_read x)))
    intro h j same
    simp only [Prod.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2]
  · rename_i n _ t x _
    apply depends ((name_read n).combine ((expr_read t).combine (expr_read x)))
    intro h j same
    simp only [Prod.mk.injEq] at same
    rw [same.1, same.2.1, same.2.2]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩
  · rename_i d
    apply depends (induct_read d)
    intro h j same
    rw [same]
  · rename_i ds
    have defs : FiniteRead (fun h => Read.defs h ds) := lists defn_read _ _ ds
    apply depends defs
    intro h j same
    rw [same]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

private theorem names_read (v : KVal) : FiniteRead (fun h => Read.names h v) := by
  cases eq : Read.codes v with
  | none => exact ⟨∅, ∅, by simp [Read.names, eq]⟩
  | some indices =>
    refine ⟨indices.toFinset, ∅, ?_⟩
    intro h j same _
    simp only [Read.names, eq, Option.map_some, Option.some.injEq, List.map_inj_left]
    exact fun i hi => same i (List.mem_toFinset.mpr hi)

private theorem allowances_read (v : KVal) :
    FiniteRead (fun h => Read.opt (Read.names h) v) := by
  unfold Read.opt
  split
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩
  · rename_i ns
    exact (names_read ns).map (Option.map some)
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

/-- A finite allowlist moves together with the declaration it governs. -/
theorem policy_read (v : KVal) : FiniteRead (fun h => Read.policy h v) := by
  unfold Read.policy
  split
  · rename_i a
    apply depends (allowances_read a)
    intro h j same
    rw [same]
  · exact ⟨∅, ∅, fun _ _ _ _ => rfl⟩

#print axioms declaration_read
#print axioms policy_read

end Host

namespace CheckedCalls

variable {facts : SourceFacts} {h : Host} {ext pg ops d : KVal} {x : Bool}
  {g : ProjGuardPolicy} {ar : List NatLitArith.NatOp} {D : Decl}

/-- A single change of dictionary works for the entire reading, and a
single finite set of host answers suffices for the entire derivation. -/
theorem Observed.supported {head : String} {args : List KVal} {result : KVal}
    (answer : Observed facts head args result) (h : Host)
    {α : Type} {read : Host → α} (small : Host.FiniteRead read) :
    ∃ support : SourceFacts, support.Finite ∧ support ⊆ facts ∧ Observed support head args result ∧
      ∃ (N : Finset (List Bool)) (S : Finset String), ∀ j : Host,
        (∀ i ∈ N, ∃ d, j.name d = h.name i) →
        (∀ i ∈ S, h.text i = j.text i) →
        ∃ (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []), read h = read (j.relabel σ fixed) := by
  obtain ⟨ts, w, derivation, input, output⟩ := answer
  obtain ⟨support, finite, included, derivation⟩ := HostSupport.finite_support derivation
  obtain ⟨N, S, align⟩ := small.align
  exact ⟨support, finite, included, ⟨ts, w, derivation, input, output⟩, N, S, align h⟩

/-- A typed admission replays with the same declaration, including the
proof operands of its type and value. The receiver can have unrelated
declarations and equations, provided it validates each supporting answer
and the arithmetic used there. -/
theorem admission_replay {l p q : KVal} {u : Lean4Lean.VLevel}
    (answer : Observed facts "judge.safe"
      [ext, pg, .atom "env.host", .atom "eqns.host", ops, l, p, q, d] (.atom "yes"))
    (hx : Read.bool ext = some x) (hg : Read.pg pg = some g)
    (ha : Read.ops ops = some ar) (hl : Read.level l = some u)
    (left : Formed h p) (right : Formed h q) (decl : Read.decl h d = some D) :
    ∃ support : SourceFacts, support.Finite ∧ support ⊆ facts ∧
      Observed support "judge.safe"
        [ext, pg, .atom "env.host", .atom "eqns.host", ops, l, p, q, d] (.atom "yes") ∧
      ∃ (N : Finset (List Bool)) (S : Finset String), ∀ j : Host,
        (∀ i ∈ N, ∃ n, j.name n = h.name i) →
        (∀ i ∈ S, h.text i = j.text i) →
        ∃ (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []),
          let r := j.relabel σ fixed
          Read.decl r d = some D ∧ Formed r p ∧ Formed r q ∧
          ∀ (policy : AxiomPolicy) (eqs : Equation → Prop),
            (∀ df ∈ j.eqns, eqs df) →
            (∀ U s, ∀ op ∈ ar, op.Family x g j.env eqs U s) →
            HostOK (hostRelations r) support →
            TypedDeclStep x g policy (j.env, eqs) (D.env j.env, D.eqs eqs) := by
  have operands := (Host.declaration_read d).combine
    ((formation_finite p).combine (formation_finite q))
  obtain ⟨support, finite, included, proof, N, S, align⟩ := answer.supported h operands
  refine ⟨support, finite, included, proof, N, S, ?_⟩
  intro j names texts
  obtain ⟨σ, fixed, same⟩ := align j names texts
  simp only [Prod.mk.injEq] at same
  obtain ⟨rd, rp, rq⟩ := same
  have target := rd.symm.trans decl
  refine ⟨σ, fixed, target, rp.mp left, rq.mp right, ?_⟩
  intro policy eqs rules licensed host
  exact (admission_sound host proof hx hg rfl rfl ha hl
    (rp.mp left) (rq.mp right) target policy rules licensed).2

/-- A bounded successful check transports its entire axiom policy. This
also covers declaration forms without a pair of comparison operands. -/
theorem bounded_replay {pol f : KVal} {policy : AxiomPolicy} {fuel : ℕ}
    (answer : Observed facts "decl.check"
      [ext, pg, pol, .atom "env.host", .atom "eqns.host", ops, f, d] (.atom "bool.t"))
    (hx : Read.bool ext = some x) (hg : Read.pg pg = some g)
    (hp : Read.policy h pol = some policy) (ha : Read.ops ops = some ar)
    (hf : Read.num f = some fuel) (decl : Read.decl h d = some D) :
    ∃ support : SourceFacts, support.Finite ∧ support ⊆ facts ∧
      Observed support "decl.check"
        [ext, pg, pol, .atom "env.host", .atom "eqns.host", ops, f, d] (.atom "bool.t") ∧
      ∃ (N : Finset (List Bool)) (S : Finset String), ∀ j : Host,
        (∀ i ∈ N, ∃ n, j.name n = h.name i) →
        (∀ i ∈ S, h.text i = j.text i) →
        ∃ (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []),
          let r := j.relabel σ fixed
          Read.decl r d = some D ∧ Read.policy r pol = some policy ∧
          ∀ eqs : Equation → Prop,
            (∀ df ∈ j.eqns, eqs df) →
            (∀ U s, ∀ op ∈ ar, op.Family x g j.env eqs U s) →
            HostOK (hostRelations r) support →
            TypedDeclStep x g policy (j.env, eqs) (D.env j.env, D.eqs eqs) := by
  have operands := (Host.declaration_read d).combine (Host.policy_read pol)
  obtain ⟨support, finite, included, proof, N, S, align⟩ := answer.supported h operands
  refine ⟨support, finite, included, proof, N, S, ?_⟩
  intro j names texts
  obtain ⟨σ, fixed, same⟩ := align j names texts
  obtain ⟨rd, rp⟩ := Prod.mk.inj same
  have target := rd.symm.trans decl
  have permission := rp.symm.trans hp
  refine ⟨σ, fixed, target, permission, ?_⟩
  intro eqs rules licensed host
  let r := j.relabel σ fixed
  have result := proof.sound host
  change specs r "decl.check" _ _ at result
  rw [Declarations.Heads.declCheck (S := specs r) (h := r) (F := formers r)] at result
  have checked := result x g policy j.env j.eqns ar fuel D hx hg permission rfl rfl ha hf target
  exact checkDecl_sound rules licensed (Option.some.inj checked).symm

/-- For either replay theorem, a declaration whose name became occupied
has a concrete failed read among its original supporting host answers. -/
theorem occupied_failed_read {h : Host} {policy : AxiomPolicy} {ci : ConstInfo}
    {eqs later : Equation → Prop}
    (replay : HostOK (hostRelations h) facts →
      TypedDeclStep x g policy (h.env, eqs) (h.env.extend ci, later))
    (occupied : h.env.lookup ci.name ≠ none) :
    ∃ a ∈ facts, ¬ HostOK (hostRelations h) {a} := by
  by_contra! same
  have checked : HostOK (hostRelations h) facts := fun a ha => same a ha a (Set.mem_singleton _)
  exact occupied (replay checked).fresh

#print axioms admission_replay
#print axioms bounded_replay
#print axioms occupied_failed_read

end CheckedCalls

end Mettapedia.Languages.Lean.KernelModule
