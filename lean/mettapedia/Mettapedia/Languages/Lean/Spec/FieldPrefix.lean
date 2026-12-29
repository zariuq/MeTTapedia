module

public import Mettapedia.Languages.Lean.Spec.RecursiveApplication

/-!
# Hypotheses and calls at a constructor prefix

The full formulas of an inductive declaration place recursive calls
after every field. Equivalently one can form each one at the instant
its field is bound, carrying earlier results through subsequent
binders. In both calculations the last field may itself be higher order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldPrefix

open Expr InductDecl RecursiveApplication

theorem across (form : Form) (ws is : List Expr) (x q : Expr) (n k : Nat) :
    (build form ws is x q).liftN n k =
      build form (liftTel n k ws) (is.map fun z => z.liftN n (k + ws.length))
        (x.liftN n k) (q.liftN n k) := by
  induction ws generalizing x q k with
  | nil => simp only [build,liftN,liftN_appN,liftTel,List.length_nil,Nat.add_zero]
  | cons w ws ih =>
    have step (e : Expr) := liftN_liftN_comm e 1 n 0 k (Nat.zero_le _)
    have fresh :
        (RecursorProducts.fresh x).liftN n (k+1) = RecursorProducts.fresh (x.liftN n k) := by
      rw [RecursorProducts.fresh,liftN,step,liftN_bvar_lt (Nat.succ_pos k)]
      rfl
    cases form <;>
      rw [build,Form.bind,liftN,ih,fresh,step,liftTel,build,Form.bind,List.length_cons,
        show k + 1 + ws.length = k + (ws.length + 1) by omega]

theorem merge (ws : List Expr) (m n k : Nat) :
    liftTel n k (liftTel m k ws) = liftTel (m+n) k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    simp only [liftTel,liftN_liftN_merge w m n k k (by omega) (by omega),ih]

theorem more_domains (d : InductDecl) (block nf pos : Nat) (ws : List Expr) (before : pos ≤ nf) :
    liftTel 1 0 (domains d block nf pos ws) = domains d block (nf+1) pos ws := by
  unfold domains
  rw [merge,show nf - pos + 1 = nf + 1 - pos by omega]

theorem more_indices (d : InductDecl) (block nf pos arity : Nat) (is : List Expr) (before : pos ≤ nf) :
    (arguments d block nf pos arity is).map (fun i => i.liftN 1 arity) =
      arguments d block (nf+1) pos arity is := by
  simp only [arguments,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  rw [liftN_liftN_merge _ _ _ _ _ (by omega) (by omega),show nf - pos + 1 = nf + 1 - pos by omega]

/-- The extra field goes after parameters, motives and methods. -/
theorem move_recursor (d : InductDecl) (nf j : Nat) :
    (d.recHead nf 0 j).liftN 1 = d.recHead (nf+1) 0 j := by
  rw [recursor]
  simp only [recHead,Nat.zero_add,Nat.add_comm 1 nf]

abbrev Occurrence := Nat × List Expr × Nat × List Expr

theorem move_hypothesis (d : InductDecl) (nf : Nat) (r : Occurrence) (before : r.1 < nf) :
    (d.ihType nf r).liftN 1 = d.ihType (nf+1) r := by
  obtain ⟨pos,ws,j,is⟩ := r
  change pos < nf at before
  rw [← hypothesis,← hypothesis,across,more_domains _ _ _ _ _ (by omega),arity,Nat.zero_add,
    more_indices _ _ _ _ _ _ (by omega),liftN_bvar,liftN_bvar,
    ite_eq_right (Nat.not_lt_zero _),ite_eq_right (Nat.not_lt_zero _),
    show nf - 1 - pos + 1 = nf + 1 - 1 - pos by omega,
    show nf + (d.ntypes - 1 - j) + 1 = nf + 1 + (d.ntypes - 1 - j) by omega]

theorem move_call (d : InductDecl) (nf : Nat) (r : Occurrence) (before : r.1 < nf) :
    (d.ihValue nf r).liftN 1 = d.ihValue (nf+1) r := by
  obtain ⟨pos,ws,j,is⟩ := r
  change pos < nf at before
  rw [← call,← call,across,more_domains _ _ _ _ _ (by omega),arity,Nat.zero_add,
    more_indices _ _ _ _ _ _ (by omega),move_recursor,liftN_bvar,
    ite_eq_right (Nat.not_lt_zero _),show nf - 1 - pos + 1 = nf + 1 - 1 - pos by omega]

def entry (p : Nat) (f : Field) : List Occurrence :=
  match f.kind with
  | .nonrecursive => []
  | .recursive ws j is => [(p,ws,j,is)]

theorem occurrences (fs : List Field) (f : Field) :
    recFields (fs ++ [f]) = recFields fs ++ entry fs.length f := by
  unfold recFields entry
  cases h : f.kind <;> simp [List.zipIdx_append,h]

def hypotheses (d : InductDecl) (fs : List Field) :=
  (recFields fs).map (d.ihType fs.length)

def calls (d : InductDecl) (fs : List Field) :=
  (recFields fs).map (d.ihValue fs.length)

theorem advance (op : Nat → Occurrence → Expr)
    (stable : ∀ nf r, r.1 < nf → (op nf r).liftN 1 = op (nf+1) r)
    (fs : List Field) (f : Field) :
    (recFields (fs ++ [f])).map (op (fs ++ [f]).length) =
    ((recFields fs).map (op fs.length)).map (fun h => h.liftN 1) ++
      (entry fs.length f).map (op (fs.length+1)) := by
  rw [occurrences,List.map_append,List.length_append,List.length_singleton,List.map_map]
  apply congrArg (· ++ _)
  apply List.map_congr_left
  intro r inside
  exact (stable _ r (mem_recFields inside).choose).symm

theorem hypotheses_snoc (d : InductDecl) (fs : List Field) (f : Field) :
    hypotheses d (fs ++ [f]) = (hypotheses d fs).map (fun h => h.liftN 1) ++
      (entry fs.length f).map (d.ihType (fs.length+1)) :=
  advance d.ihType (move_hypothesis d) fs f

theorem calls_snoc (d : InductDecl) (fs : List Field) (f : Field) :
    calls d (fs ++ [f]) = (calls d fs).map (fun h => h.liftN 1) ++
      (entry fs.length f).map (d.ihValue (fs.length+1)) :=
  advance d.ihValue (move_call d) fs f


theorem entered {fs : List Field} {f : Field} {ws is : List Expr} {j : Nat}
    (recursive : f.kind = .recursive ws j is) :
    (fs.length,ws,j,is) ∈ recFields (fs ++ [f]) := by
  simp [occurrences,entry,recursive]

theorem fields_snoc {d : InductDecl} {k : Nat} {fs : List Field} {f : Field} :
    FieldsScoped d k (fs ++ [f]) ↔
      FieldsScoped d k fs ∧ FieldScoped d (k + fs.length) f := by
  induction fs generalizing k with
  | nil => simp [FieldsScoped]
  | cons a fs ih =>
    rw [List.cons_append,FieldsScoped,FieldsScoped,ih,List.length_cons,and_assoc,
      show k + 1 + fs.length = k + (fs.length + 1) by omega]

/-- Add the hypotheses in the order the fields were seen. None
of their domains mention earlier hypotheses. -/
def close : List Expr → Expr → Expr
  | [], g => g
  | a :: xs, g => .forallE a ((close xs g).liftN 1)

theorem close_snoc (xs : List Expr) (x g : Expr) :
    close (xs ++ [x]) g = close xs (.forallE x (g.liftN 1)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.cons_append,close,close,ih]

theorem close_tel (xs : List Expr) (g : Expr) (n : Nat) :
    (close xs g).liftN n = forallTel (indepTel n xs) (g.liftN (n + xs.length)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    rw [close,liftN,liftN_liftN_merge _ _ _ _ _ (by decide) (by decide),Nat.add_comm 1 n,
      ih,indepTel,forallTel,List.length_cons,show n + 1 + xs.length = n + (xs.length + 1) by omega]

theorem close_as_telescope (xs : List Expr) (g : Expr) :
    close xs g = forallTel (indepTel 0 xs) (g.liftN xs.length) := by
  simpa only [liftN_zero,Nat.zero_add] using close_tel xs g 0

/-- An operation on every constructor, including an auxiliary of a
nested family. The ambient binders above the parameters are counted
separately from the fields. -/
def constructor (d : InductDecl) (j : Nat) (c : Constructor) (block n : Nat) : Expr :=
  d.toRec (d.ctorApp j c (n + block) (bvarsFrom 0 n))

theorem lifted_constructor (d : InductDecl) (j : Nat) (c : Constructor) (block n k : Nat) :
    (constructor d j c block n).liftN k =
      d.toRec (d.ctorApp j c (k + n + block) (bvarsFrom k n)) := by
  unfold constructor toRec
  rw [← instL_liftN]
  unfold ctorApp
  cases d.containerOf j with
  | none =>
    simp only [liftN_appN,List.map_append,RecursiveApplication.across,Nat.add_assoc]
    rfl
  | some container =>
    have later (e : Expr) := liftN_liftN_merge e (n + block) k 0 0 (by decide) (by omega)
    simp only [liftN_appN,List.map_append,RecursiveApplication.across,List.map_map,
      Function.comp_def,later]
    rw [show n + block + k = k + n + block by omega]
    rfl

theorem newest_last (n : Nat) : bvarsFrom 0 (n+1) = bvarsFrom 1 n ++ [.bvar 0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bvarsFrom_succ,ih,bvarsFrom_succ,List.cons_append,Nat.zero_add,Nat.add_comm 1 n]

theorem next_constructor (d : InductDecl) (j : Nat) (c : Constructor) (block n : Nat) :
    RecursorProducts.fresh (constructor d j c block n) = constructor d j c block (n+1) := by
  rw [RecursorProducts.fresh,lifted_constructor,constructor,Nat.add_comm 1 n]
  unfold ctorApp toRec
  rw [newest_last]
  cases d.containerOf j <;> simp only [← List.append_assoc,appN_append,appN] <;> rfl

def returns (d : InductDecl) (c : Constructor) (block : Nat) : List Expr :=
  c.ret.map fun i => (d.toRec i).liftN block c.fields.length

def target (d : InductDecl) (j : Nat) (c : Constructor) : Expr :=
  .app (appN (.bvar (c.fields.length + (d.ntypes - 1 - j))) (returns d c d.ntypes))
    (constructor d j c d.ntypes c.fields.length)

theorem minor (d : InductDecl) (j : Nat) (c : Constructor) :
    forallTel (liftTel d.ntypes 0 (c.fields.map fun f => d.toRec f.type))
      (close (hypotheses d c.fields) (target d j c)) = d.minorType j c := by
  rw [close_as_telescope,target,liftN,lifted_constructor,liftN_appN,liftN_bvar,ite_eq_right (Nat.not_lt_zero _)]
  simp only [hypotheses,minorType,returns,List.length_map,List.map_map,Function.comp_def]
  rw [Nat.add_comm (c.fields.length + _),← Nat.add_assoc]

/-- The same order of the fields determines the method's spine. -/
theorem method_call (d : InductDecl) (j m : Nat) (c : Constructor) :
    lamTel (d.ruleBinders c)
      (appN (RecursorProducts.applied c.fields.length (.bvar (d.nminors - 1 - m))) (calls d c.fields)) =
      (d.iotaRule m j c).rhs := by
  rw [RecursorProducts.applied,← appN_append,liftN_bvar,
      ite_eq_right (Nat.not_lt_zero _),Nat.add_comm (d.nminors - 1 - m)]
  rfl

end Mettapedia.Languages.Lean.Spec.FieldPrefix
