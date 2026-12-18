module

public import Mettapedia.Languages.Lean.KernelModule.CheckedCallRules

/-!
# Transport along a partial renumbering of names

An exported identifier denotes a Lean name through its presentation. Two
exports may assign different identifiers to the same constant. A transport
specifies where an identifier goes, preserving its denotation. It can be
partial, so a client only needs translations for names actually in use.

Bound variables and universe parameters keep their indices. The result
concerns the decoded expressions and their typed equalities. A derivation
that compared the digits of a particular identifier has its own premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec

/-- A partial change of name codes. Literal text already used in the
source is still interpreted as the same string in the target. -/
structure NameTransport (source target : Host) where
  code : List Bool → Option (List Bool)
  denotes : ∀ {i j}, code i = some j → target.name j = source.name i
  text : ∀ {key value}, source.text key = some value → target.text key = some value

namespace NameTransport

variable {h j k : Host}

/-- Identity on the entire source table. -/
def identity (h : Host) : NameTransport h h where
  code := some
  denotes p := by cases p; rfl
  text p := p

/-- The composite is defined exactly where both changes apply. -/
def comp (r : NameTransport h j) (s : NameTransport j k) : NameTransport h k where
  code i := (r.code i).bind s.code
  denotes p := by
    obtain ⟨middle, first, second⟩ := Option.bind_eq_some_iff.mp p
    exact (s.denotes second).trans (r.denotes first)
  text p := s.text (r.text p)

@[ext] theorem ext {r s : NameTransport h j} (same : ∀ i, r.code i = s.code i) : r = s := by
  cases r with
  | mk a _ _ =>
    cases s with
    | mk b _ _ =>
      have : a = b := funext same
      subst b
      rfl

@[simp] theorem identity_comp (r : NameTransport h j) : (identity h).comp r = r := by
  exact ext fun _ => rfl

@[simp] theorem comp_identity (r : NameTransport h j) : r.comp (identity j) = r := by
  apply ext
  intro i
  simp [comp, identity]

theorem comp_assoc {l : Host} (r : NameTransport h j) (s : NameTransport j k)
    (t : NameTransport k l) : (r.comp s).comp t = r.comp (s.comp t) := by
  apply ext
  intro i
  simp [comp, Option.bind_assoc]

theorem injective (r : NameTransport h j) {a b image : List Bool}
    (left : r.code a = some image) (right : r.code b = some image) : a = b :=
  h.name_inj ((r.denotes left).symm.trans (r.denotes right))

theorem anonymous (r : NameTransport h j) {a b : List Bool}
    (sent : r.code a = some b) : b = [] ↔ a = [] := by
  constructor
  · intro e
    apply h.name_inj
    rw [← r.denotes sent, e, j.name_nil, h.name_nil]
  · intro e
    apply j.name_inj
    rw [r.denotes sent, e, h.name_nil, j.name_nil]

/-- Express one name through the two constructors used by the reader. -/
def digits : List Bool → KVal
  | [] => .atom "nm.nil"
  | false :: tail => .app (.atom "nm.o") (digits tail)
  | true :: tail => .app (.atom "nm.i") (digits tail)

@[simp] theorem read_digits (bits : List Bool) : Read.code (digits bits) = some bits := by
  induction bits with
  | nil => rfl
  | cons bit tail ih => cases bit <;> simp [digits, Read.code, ih]

def name (r : NameTransport h j) (v : KVal) : Option KVal := do
  let code ← Read.code v
  let target ← r.code code
  return digits target

theorem read_name (r : NameTransport h j) {a b : KVal} (moved : r.name a = some b) :
    Read.name j b = Read.name h a := by
  simp only [name, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at moved
  obtain ⟨i, hi, l, sent, rfl⟩ := moved
  simp [Read.name, hi, r.denotes sent]

theorem name_comp (r : NameTransport h j) (s : NameTransport j k) (v : KVal) :
    (r.comp s).name v = (r.name v).bind s.name := by
  simp [name, comp, Option.bind_assoc]

/-- Transport names of constants and projections, descending under binders. -/
def expr (r : NameTransport h j) : KVal → Option KVal
  | .app (.atom "e.bvar") i => some (.app (.atom "e.bvar") i)
  | .app (.atom "e.sort") l => some (.app (.atom "e.sort") l)
  | .app (.app (.atom "e.const") c) ls => do
    return .app (.app (.atom "e.const") (← r.name c)) ls
  | .app (.app (.atom "e.app") f) a => do
    return .app (.app (.atom "e.app") (← expr r f)) (← expr r a)
  | .app (.app (.atom "e.lam") A) b => do
    return .app (.app (.atom "e.lam") (← expr r A)) (← expr r b)
  | .app (.app (.atom "e.pi") A) b => do
    return .app (.app (.atom "e.pi") (← expr r A)) (← expr r b)
  | .app (.app (.app (.atom "e.let") A) x) b => do
    return .app (.app (.app (.atom "e.let") (← expr r A)) (← expr r x)) (← expr r b)
  | .app (.atom "e.nat") n => some (.app (.atom "e.nat") n)
  | .app (.atom "e.str") s => some (.app (.atom "e.str") s)
  | .app (.app (.app (.atom "e.proj") n) i) a => do
    return .app (.app (.app (.atom "e.proj") (← r.name n)) i) (← expr r a)
  | _ => none

private theorem read_text (r : NameTransport h j) {v : KVal} {s : String}
    (src : Read.text h v = some s) : Read.text j v = some s := by
  cases v with
  | atom _ => exact r.text src
  | app _ _ => cases src

/-- A successful reading is unchanged by a defined transport. -/
theorem read_expr (r : NameTransport h j) {v w : KVal} {x : Expr}
    (moved : r.expr v = some w) (source : Read.expr h v = some x) :
    Read.expr j w = some x := by
  induction v using expr.induct generalizing w x <;>
    simp only [expr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Option.pure_def, reduceCtorEq] at moved
  case case1 | case2 | case8 => subst w; exact source
  case case3 =>
    obtain ⟨c, hc, rfl⟩ := moved
    simpa only [Read.expr, r.read_name hc] using source
  case case4 f a ihf iha | case5 f a ihf iha | case6 f a ihf iha =>
    obtain ⟨_, hf, _, ha, rfl⟩ := moved
    simp only [Read.expr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at source ⊢
    obtain ⟨_, first, _, second, rfl⟩ := source
    exact ⟨_, ihf hf first, _, iha ha second, rfl⟩
  case case7 _ _ _ it iv ib =>
    obtain ⟨_, ht, _, hv, _, hb, rfl⟩ := moved
    simp only [Read.expr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at source ⊢
    obtain ⟨_, first, _, second, _, third, rfl⟩ := source
    exact ⟨_, it ht first, _, iv hv second, _, ib hb third, rfl⟩
  case case9 =>
    subst w
    simp only [Read.expr, Option.map_eq_some_iff] at source ⊢
    obtain ⟨s, hs, rfl⟩ := source
    exact ⟨s, r.read_text hs, rfl⟩
  case case10 _ _ _ ih =>
    obtain ⟨_, hn, _, ha, rfl⟩ := moved
    simp only [Read.expr, r.read_name hn, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at source ⊢
    obtain ⟨_, name, _, index, _, body, rfl⟩ := source
    exact ⟨_, name, _, index, _, ih ha body, rfl⟩

/-- Re-encoding a successfully read code has no effect on its spelling. -/
theorem digits_code {v : KVal} {bits : List Bool} (read : Read.code v = some bits) :
    digits bits = v := by
  induction v using Read.code.induct generalizing bits <;>
    simp only [Read.code, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at read
  case case1 => subst bits; rfl
  case case2 v ih | case3 v ih =>
    obtain ⟨_,hv,rfl⟩ := read
    rw [digits, ih hv]

theorem name_identity {n : Lean.Name} {v : KVal} (read : Read.name h v = some n) :
    (identity h).name v = some v := by
  obtain ⟨_, bits, _⟩ := Option.map_eq_some_iff.mp read
  simp [name, identity, bits, digits_code bits]

theorem expr_identity {v : KVal} {x : Expr} (read : Read.expr h v = some x) :
    (identity h).expr v = some v := by
  induction v using Read.expr.induct generalizing x <;>
    simp only [Read.expr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      reduceCtorEq] at read
  case case1 | case2 | case8 | case9 => rfl
  case case3 =>
    obtain ⟨_,hn,_⟩ := read
    simp [expr, name_identity hn]
  case case4 _ _ left right | case5 _ _ left right | case6 _ _ left right =>
    obtain ⟨_,first,_,second,_⟩ := read
    simp [expr, left first, right second]
  case case7 _ _ _ a b c =>
    obtain ⟨_,first,_,second,_,third,_⟩ := read
    simp [expr, a first, b second, c third]
  case case10 _ _ _ body =>
    obtain ⟨_,hn,_,_,_,ha,_⟩ := read
    simp [expr, name_identity hn, body ha]

/-- Passing through a third table gives the same expression as using the
composite map, including the case that a required name is unavailable. -/
theorem expr_comp (r : NameTransport h j) (s : NameTransport j k) (v : KVal) :
    (r.comp s).expr v = (r.expr v).bind s.expr := by
  induction v using expr.induct
  case case1 | case2 | case8 | case9 => rfl
  case case3 c ls =>
    rw [expr, expr, name_comp]
    cases r.name c <;> simp [expr]
  case case4 a b ia ib | case5 a b ia ib | case6 a b ia ib =>
    rw [expr, expr, ia, ib]
    cases r.expr a <;> cases r.expr b <;> simp [expr]
  case case7 a b c ia ib ic =>
    rw [expr, expr, ia, ib, ic]
    cases r.expr a <;> cases r.expr b <;> cases r.expr c <;> simp [expr]
  case case10 c i a ia =>
    rw [expr, expr, name_comp, ia]
    cases r.name c <;> cases r.expr a <;> simp [expr]
  case case11 => simp [expr, *]

/-- A local assumption carries a type. A local definition also carries a value. -/
def localDecl (r : NameTransport h j) : KVal → Option KVal
  | .app (.atom "ld.c") t => do
    return .app (.atom "ld.c") (← r.expr t)
  | .app (.app (.atom "ld.l") t) v => do
    return .app (.app (.atom "ld.l") (← r.expr t)) (← r.expr v)
  | _ => none

theorem read_local (r : NameTransport h j) {v w : KVal} {d : LocalDecl}
    (moved : r.localDecl v = some w) (source : Read.ld h v = some d) : Read.ld j w = some d := by
  unfold localDecl at moved
  split at moved
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      at moved
    obtain ⟨_, ht, rfl⟩ := moved
    simp only [Read.ld, Option.map_eq_some_iff] at source ⊢
    obtain ⟨_, read, rfl⟩ := source
    exact ⟨_, r.read_expr ht read, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      at moved
    obtain ⟨_, ht, _, hv, rfl⟩ := moved
    simp only [Read.ld, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at source ⊢
    obtain ⟨_, first, _, second, rfl⟩ := source
    exact ⟨_, r.read_expr ht first, _, r.read_expr hv second, rfl⟩
  · contradiction

/-- All entries are kept in their original order, innermost first. -/
def context (r : NameTransport h j) : KVal → Option KVal
  | .atom "lds.nil" => some (.atom "lds.nil")
  | .app (.app (.atom "lds.cons") d) tail => do
    return .app (.app (.atom "lds.cons") (← r.localDecl d)) (← context r tail)
  | _ => none

theorem read_context (r : NameTransport h j) {v w : KVal} {Γ : List LocalDecl}
    (moved : r.context v = some w) (source : Read.ctx h v = some Γ) : Read.ctx j w = some Γ := by
  induction v using context.induct generalizing w Γ <;>
    simp only [context, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq] at moved
  case case1 => subst w; exact source
  case case2 d tail ih =>
    obtain ⟨_, head, _, rest, rfl⟩ := moved
    simp only [Read.ctx, Read.list, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at source ⊢
    obtain ⟨_, hd, _, htail, rfl⟩ := source
    exact ⟨_, r.read_local head hd, _, ih rest htail, rfl⟩

theorem local_identity {v : KVal} {d : LocalDecl} (read : Read.ld h v = some d) :
    (identity h).localDecl v = some v := by
  unfold Read.ld at read
  split at read
  · obtain ⟨_, ht, _⟩ := Option.map_eq_some_iff.mp read
    simp [localDecl, expr_identity ht]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at read
    obtain ⟨_, ht, _, hv, _⟩ := read
    simp [localDecl, expr_identity ht, expr_identity hv]
  · contradiction

theorem context_identity {v : KVal} {Γ : List LocalDecl} (read : Read.ctx h v = some Γ) :
    (identity h).context v = some v := by
  induction v using Read.list.induct "lds.nil" "lds.cons" generalizing Γ
  case case1 => rfl
  case case2 _ ne | case4 _ _ _ ne => simp [Read.ctx, Read.list, ne] at read
  case case3 d tail ih =>
    simp only [Read.ctx, Read.list, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at read
    obtain ⟨_, hd, _, rest, _⟩ := read
    simp [context, local_identity hd, ih rest]
  case case5 => simp [Read.ctx, Read.list, *] at read

theorem local_comp (r : NameTransport h j) (s : NameTransport j k) (v : KVal) :
    (r.comp s).localDecl v = (r.localDecl v).bind s.localDecl := by
  unfold localDecl
  split
  · next t => rw [expr_comp]; cases r.expr t <;> simp
  · next t w => rw [expr_comp, expr_comp]; cases r.expr t <;> cases r.expr w <;> simp
  · rfl

theorem context_comp (r : NameTransport h j) (s : NameTransport j k) (v : KVal) :
    (r.comp s).context v = (r.context v).bind s.context := by
  induction v using context.induct
  case case1 => rfl
  case case2 d tail ih =>
    rw [context, context, local_comp, ih]
    cases r.localDecl d <;> cases r.context tail <;> simp [context]
  case case3 => simp [context, *]

/-- At the target, reusing an old number after it moved would denote a
different name. This is a consequence of injectivity at the destination. -/
theorem stale (r : NameTransport h j) {a b : List Bool}
    (moved : r.code a = some b) (different : a ≠ b) :
    Read.name j (digits a) ≠ Read.name h (digits a) := by
  intro same
  simp only [Read.name, read_digits, Option.map_some, Option.some.injEq] at same
  exact different (j.name_inj (same.trans (r.denotes moved).symm))

/-- The constant in the domain moves. Its bound argument keeps its owner. -/
theorem under_binder (r : NameTransport h j) {a b : List Bool} (moved : r.code a = some b) :
    let term := fun code => KVal.spine "e.lam"
      [KVal.spine "e.const" [digits code, .atom "lvs.nil"], KVal.spine "e.bvar" [.atom "nat.z"]]
    r.expr (term a) = some (term b) ∧
      Read.expr j (term b) = some (.lam (.const (h.name a) []) (.bvar 0)) := by
  simp [KVal.spine, expr, name, moved, Read.expr, Read.name, Read.levels, Read.list, Read.nat,
    r.denotes moved]

/-- Transport the actual source comparison into a larger interpreted
theory. The certificate is read in its original host. The target receives
the same expressions in the same context at fresh codes. -/
theorem comparison (r : NameTransport h j) {facts : CheckedCalls.SourceFacts}
    {s c a b t p c' a' b' t' : KVal} {K : Setting} {Γ : List LocalDecl} {x y A : Expr}
    {old later : Equation → Prop}
    (host : HostOK (hostRelations h) facts)
    (source : CheckedCalls.Observed facts "compare" [s,c,a,b,t,p] (.atom "yes"))
    (setting : Read.kx h s = some K) (scope : Read.ctx h c = some Γ)
    (left : Read.expr h a = some x) (right : Read.expr h b = some y)
    (type : Read.expr h t = some A) (proof : CheckedCalls.Formed h p)
    (rules : ∀ df ∈ K.eqL, old df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E old K.U K.safety)
    (preserve : ∀ {n ci}, K.E.lookup n = some ci → j.env.lookup n = some ci)
    (grow : ∀ df, old df → later df)
    (moveScope : r.context c = some c') (moveLeft : r.expr a = some a')
    (moveRight : r.expr b = some b') (moveType : r.expr t = some t') :
    Read.ctx j c' = some Γ ∧ Read.expr j a' = some x ∧ Read.expr j b' = some y ∧
      Read.expr j t' = some A ∧ TypedDefEq K.ext K.pg j.env later K.U K.safety Γ x y A := by
  have checked := (CheckedCalls.comparison_sound host source setting scope left right type proof
    rules ops).2
  exact ⟨r.read_context moveScope scope, r.read_expr moveLeft left, r.read_expr moveRight right,
    r.read_expr moveType type, checked.envMono preserve grow⟩

/-- Any two distinct, nonempty codes can exchange places while the
environment and equations remain the same. In the new table a translated
reference still resolves, whereas the old spelling denotes another name. -/
theorem can_move (h : Host) {a b : List Bool} (ha : a ≠ []) (hb : b ≠ []) (apart : a ≠ b) :
    ∃ (j : Host) (r : NameTransport h j),
      j.env = h.env ∧ j.eqns = h.eqns ∧ r.code a = some b ∧
      Read.name j (digits b) = Read.name h (digits a) ∧
      Read.name j (digits a) ≠ Read.name h (digits a) := by
  let swap := Equiv.swap a b
  have fixed : swap [] = [] := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)
  let target : Host :=
    { h with
      name := h.name ∘ swap
      name_inj := h.name_inj.comp swap.injective
      name_nil := by simp [fixed, h.name_nil] }
  let transport : NameTransport h target :=
    { code := fun c => some (swap.symm c)
      denotes := by
        intro c d sent
        obtain rfl := Option.some.inj sent
        exact congrArg h.name (swap.apply_symm_apply c)
      text := fun p => p }
  have sent : transport.code a = some b := by simp [transport, swap]
  refine ⟨target, transport, rfl, rfl, sent, ?_, transport.stale sent apart⟩
  simp [Read.name, transport.denotes sent]

#print axioms can_move
#print axioms comp_assoc
#print axioms expr_identity
#print axioms expr_comp
#print axioms read_expr
#print axioms read_context
#print axioms context_identity
#print axioms context_comp
#print axioms under_binder
#print axioms stale
#print axioms comparison

end NameTransport

end Mettapedia.Languages.Lean.KernelModule
