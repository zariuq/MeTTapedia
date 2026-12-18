module

public import Mettapedia.Languages.MM0.GSLTCompleteness
public import Mettapedia.OSLF.Syntax.SignatureMorphismReadback

/-!
# From a binding signature to MM0 declarations

Each argument has its own local telescope in a binding signature. In an
MM0 declaration the bound positions form one telescope and each regular
argument declares exactly the positions it may use. Reading that table
through the existing MM0 presentation recovers the ordered local contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.GSLTCompilation

open Mettapedia.OSLF.Binding
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation

open Mettapedia.Languages.MM0.GSLTCompleteness (binderSortsNonFree)

variable {A : Type}

/-- Local scopes are installed consecutively, in the order of the arguments.
The same sort may occur any number of times in a scope. -/
def boundPart (number : A → Nat) (bs : List A) : Context :=
  bs.map fun s => .bound (number s)

def fields (number : A → Nat) (start : Nat) : List (List A × A) → Context
  | [] => []
  | (bs, s) :: rest =>
    .regular (number s) (List.range' start bs.length).toFinset ::
      fields number (start + bs.length) rest

def arguments (number : A → Nat) (ar : List (List A × A)) : Context :=
  boundPart number (ar.flatMap Prod.fst) ++ fields number 0 ar

def constructor (number : A → Nat) (ar : List (List A × A)) (s : A) : TermDecl :=
  ⟨arguments number ar, number s, ∅⟩

private theorem positions (c : Context) {k n : Nat}
    (inside : ∀ i, k ≤ i → i < k+n → c.isBound i = true) :
    boundDeps c (List.range' k n).toFinset = List.range' k n := by
  have large : k+n ≤ c.length ∨ n = 0 := by
    by_cases hn : n = 0
    · exact .inr hn
    obtain ⟨_, h⟩ := (Context.isBound_iff _ _).mp (inside (k+n-1) (by omega) (by omega))
    obtain ⟨le,_⟩ := List.getElem?_eq_some_iff.mp h
    omega
  unfold boundDeps boundPositions
  rcases large with h | rfl
  · have cut : List.range c.length =
        List.range' 0 k ++ List.range' k n ++ List.range' (k+n) (c.length-(k+n)) := by
      rw [List.range_eq_range']
      rw [show List.range' 0 k ++ List.range' k n = List.range' 0 (k+n) by
           simpa using (List.range'_append_1 (s := 0) (m := k) (n := n))]
      simpa [Nat.add_sub_of_le h] using
        (List.range'_append_1 (s := 0) (m := k+n) (n := c.length-(k+n))).symm
    rw [cut, List.filter_filter, List.filter_append, List.filter_append]
    simp only [List.mem_toFinset, List.mem_range', one_mul]
    have left : (List.range' 0 k).filter (fun i =>
        decide (∃ j < n, i = k + j) && c.isBound i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      simp only [List.mem_range', one_mul] at hi
      simp [show ¬ ∃ j < n, i = k + j by omega]
    have right : (List.range' (k+n) (c.length-(k+n))).filter (fun i =>
        decide (∃ j < n, i = k + j) && c.isBound i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      simp only [List.mem_range', one_mul] at hi
      simp [show ¬ ∃ j < n, i = k + j by omega]
    rw [left, right, List.nil_append, List.append_nil]
    apply List.filter_eq_self.mpr
    intro i hi
    simp only [List.mem_range', one_mul] at hi
    simp [inside i (by omega) (by omega), hi]
  · simp

private theorem blocks {T : Theory} (f : A → MM0Sort T) (c : Context)
    (before bs after : List A) (tail : Context)
    (hc : c = boundPart (fun s => (f s).val) (before ++ bs ++ after) ++ tail) :
    positionsSorts? T c (boundDeps c (List.range' before.length bs.length).toFinset) =
      some (bs.map f) := by
  have hit (i : Nat) (hi : i < bs.length) :
      c[before.length+i]? = some (.bound (f bs[i]).val) := by
    rw [hc]
    simp only [boundPart, List.map_append]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp [hi]
  rw [positions c (by
    intro i lo bound
    rw [Context.isBound_iff]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨_, hit j (by omega)⟩)]
  unfold positionsSorts?
  suffices ∀ (k : Nat) (xs : List A),
      (∀ i (hi : i < xs.length), c[k+i]? = some (.bound (f xs[i]).val)) →
      (List.range' k xs.length).mapM (fun i => (c[i]?).bind fun b => mkSort? T b.sort) =
        some (xs.map f) from this before.length bs hit
  intro k xs
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    intro h
    have first : c[k]? = some (.bound (f a).val) := by
      have hh := h 0 (by simp)
      rw [Nat.add_zero] at hh
      exact hh
    have rest := ih (k+1) (by
      intro i hi
      rw [show k + 1 + i = k + (i + 1) by omega]
      exact h (i+1) (by simpa using hi))
    rw [List.length_cons, List.range'_succ, List.mapM_cons, rest]
    simp only [first, Option.bind_some, Binder.sort]
    rw [mkSort?_of_isSome (f a).property]
    rfl

/-- The order on dependencies is the order in the bound prefix.
Reading through MM0 recovers the original scopes, not just their lengths. -/
theorem constructor_arity {T : Theory} (f : A → MM0Sort T) (ar : List (List A × A)) (s : A) :
    termArity? T (constructor (fun x => (f x).val) ar s) = some (mapArities f ar) := by
  let code := fun x => (f x).val
  let c := arguments code ar
  let read := fun (b : Binder) (acc : Option (List (List (MM0Sort T) × MM0Sort T))) =>
    match b with
    | .bound _ => acc
    | .regular u deps => do
      let bs ← positionsSorts? T c (boundDeps c deps)
      let ms ← mkSort? T u
      let rest ← acc
      pure ((bs, ms) :: rest)
  have skip (xs : List A) (acc : Option (List (List (MM0Sort T) × MM0Sort T))) :
      (boundPart code xs).foldr read acc = acc := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih
  have parse (before : List A) (xs : List (List A × A))
      (whole : before ++ xs.flatMap Prod.fst = ar.flatMap Prod.fst) :
      (fields code before.length xs).foldr read (some []) = some (mapArities f xs) := by
    induction xs generalizing before with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨bs,a⟩
      have split : before ++ bs ++ xs.flatMap Prod.fst = ar.flatMap Prod.fst := by
        simpa [List.append_assoc] using whole
      have one := blocks f c before bs (xs.flatMap Prod.fst) (fields code 0 ar) (by
        rw [split]; rfl)
      have rest := ih (before ++ bs) split
      rw [List.length_append] at rest
      rw [fields, List.foldr_cons, rest]
      dsimp only [read]
      rw [one, mkSort?_of_isSome (f a).property]
      rfl
  change (boundPart code (ar.flatMap Prod.fst) ++ fields code 0 ar).foldr read (some []) = _
  rw [List.foldr_append, skip]
  exact parse [] ar rfl


private theorem bound_admitted (sorts : SortSignature) (code : A → Nat)
    (ok : ∀ s, ∃ info, sorts (code s) = some info ∧ info.strict = false)
    (xs : List A) (atCtx : Context) :
    Context.Extension sorts atCtx (boundPart code xs) := by
  induction xs generalizing atCtx with
  | nil => exact .nil _
  | cons a xs ih =>
    obtain ⟨_, found, good⟩ := ok a
    exact .cons (.bound found good) (ih _)

private theorem fields_admitted (sorts : SortSignature) (code : A → Nat)
    (ok : ∀ s, ∃ info, sorts (code s) = some info)
    (ar : List (List A × A)) (k : Nat) (c : Context)
    (inPrefix : ∀ i, k ≤ i → i < k + (ar.flatMap Prod.fst).length → c.isBound i = true) :
    Context.Extension sorts c (fields code k ar) := by
  induction ar generalizing k c with
  | nil => exact .nil _
  | cons arg ar ih =>
    rcases arg with ⟨bs, a⟩
    obtain ⟨_, found⟩ := ok a
    simp only [List.flatMap_cons, List.length_append] at inPrefix
    rw [fields]
    refine .cons (.regular found ?_) (ih _ _ ?_)
    · intro i hi
      simp only [List.mem_toFinset, List.mem_range', one_mul] at hi
      exact (Context.isBound_iff _ _).mp (inPrefix i (by omega) (by omega))
    · intro i lo bound
      obtain ⟨s, hit⟩ := (Context.isBound_iff _ _).mp (inPrefix i (by omega) (by omega))
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
      exact (Context.isBound_iff _ _).mpr ⟨s, (List.getElem?_append_left lt).trans hit⟩

theorem constructor_checked (sorts : SortSignature) (code : A → Nat)
    (ok : ∀ s, ∃ info, sorts (code s) = some info ∧ info.strict = false ∧ info.pure = false)
    (ar : List (List A × A)) (s : A) :
    TermDecl.check sorts (constructor code ar s) = true := by
  apply (TermDecl.check_iff _ _).mpr
  obtain ⟨info, found, _, creates⟩ := ok s
  refine ⟨?_, ⟨info, found, creates⟩, by simp [constructor]⟩
  apply (Context.extension_append_iff _ _ (boundPart code (ar.flatMap Prod.fst)) _).mpr
  refine ⟨bound_admitted _ _ (fun x => (ok x).imp fun _ h => ⟨h.1,h.2.1⟩) _ _,
    fields_admitted _ _ (fun x => (ok x).imp fun _ h => h.1) _ _ _ ?_⟩
  intro i _ hi
  simp only [Nat.zero_add] at hi
  exact (Context.isBound_iff _ _).mpr ⟨code (ar.flatMap Prod.fst)[i], by
    simp [boundPart, List.getElem?_eq_getElem hi]⟩


/-- Explicit enumerations choose the external identifiers. They are data,
so generation does not rely on an arbitrary choice of a finite ordering. -/
structure Numbering (S : Signature) where
  sorts : Nat
  symbols : Nat
  sort : S.Srt ≃ Fin sorts
  op : (Σ s, S.Op s) ≃ Fin symbols

def enumerate {n : Nat} (entries : Fin n → A) : List (Nat × A) :=
  List.ofFn fun i => (i.val,entries i)

theorem keys {n : Nat} (entries : Fin n → A) :
    ((enumerate entries).map Prod.fst).Nodup := by
  rw [enumerate, List.map_ofFn, List.nodup_ofFn]
  exact fun _ _ h => Fin.ext h

theorem lookup {n : Nat} (entries : Fin n → A) (i : Fin n) :
    (enumerate entries).lookup i.val = some (entries i) :=
  lookup_of_mem_nodup (keys entries) (List.mem_ofFn.mpr ⟨i,rfl⟩)

namespace Numbering

variable {S : Signature} (N : Numbering S) (provable : S.Srt → Bool)

def entry (p : Σ s, S.Op s) : TermDecl :=
  constructor (fun x => (N.sort x).val) (S.arity p.2) p.1

def info (s : S.Srt) : SortInfo := { provable := provable s }

/-- The syntax is independent of the inference basis. -/
def table (rules : List (Nat × TheoremDecl)) : Theory where
  sorts := enumerate fun i => info provable (N.sort.symm i)
  terms := enumerate fun i => N.entry (N.op.symm i)
  theorems := rules

variable (rules : List (Nat × TheoremDecl))

theorem sort_found (x : S.Srt) :
    (N.table provable rules).sortSignature (N.sort x).val = some (info provable x) := by
  unfold Theory.sortSignature table
  simp only [lookup, Equiv.symm_apply_apply]

theorem term_found {s : S.Srt} (o : S.Op s) :
    (N.table provable rules).termSignature (N.op ⟨s,o⟩).val = some (N.entry ⟨s,o⟩) := by
  unfold Theory.termSignature table
  simp only [lookup, Equiv.symm_apply_apply]

theorem wellFormed_iff :
    let T := N.table provable rules
    tableWF T = true ↔
      (rules.map Prod.fst).Nodup ∧
      ∀ p ∈ rules, TheoremDecl.check T.sortSignature T.termSignature p.2 = true := by
  let T := N.table provable rules
  have ops : T.terms.all (fun p =>
      TermDecl.check T.sortSignature p.2 && decide (p.2.dependencies = ∅)) = true := by
    refine List.all_eq_true.mpr ?_
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨constructor_checked T.sortSignature (fun s => (N.sort s).val)
      (fun x => ⟨info provable x, N.sort_found provable rules x, rfl, rfl⟩) _ _, rfl⟩
  have ss : (T.sorts.map Prod.fst).Nodup := keys _
  have os : (T.terms.map Prod.fst).Nodup := keys _
  have ds : T.definitions.isEmpty = true := rfl
  change tableWF T = true ↔ (T.theorems.map Prod.fst).Nodup ∧ _
  simp only [tableWF, ops, ds, Bool.and_eq_true, decide_eq_true_eq, ss, os, true_and,
    and_true, List.all_eq_true]
  rfl

theorem syntax_wellFormed : tableWF (N.table provable []) = true := by
  apply (N.wellFormed_iff provable []).mpr
  simp

theorem nonFree : binderSortsNonFree (N.table provable rules) = true := by
  refine List.all_eq_true.mpr ?_
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  let check := fun b : Binder => match b with
    | .bound s => Definition.dummySortAllowed (N.table provable rules).sortSignature s
    | .regular _ _ => true
  let code := fun s => (N.sort s).val
  have pre (xs : List S.Srt) : (boundPart code xs).all check = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [boundPart, List.map_cons, List.all_cons, Bool.and_eq_true]
      refine ⟨?_,ih⟩
      exact (Definition.dummySortAllowed_iff _ _).mpr
        ⟨info provable x, N.sort_found provable rules x, rfl, rfl⟩
  have post (ar : List (MetaArity S)) (k : Nat) : (fields code k ar).all check = true := by
    induction ar generalizing k with
    | nil => rfl
    | cons a ar ih =>
      rw [fields, List.all_cons, Bool.and_eq_true]
      exact ⟨rfl,ih _⟩
  change (arguments code (S.arity (N.op.symm i).2)).all check = true
  rw [arguments, List.all_append, pre, post]
  rfl

def sortMap (x : S.Srt) : MM0Sort (N.table provable rules) :=
  ⟨(N.sort x).val, by rw [N.sort_found]; rfl⟩

theorem sortMap_injective : Function.Injective (N.sortMap provable rules) :=
  fun _ _ h => N.sort.injective (Fin.ext (congrArg Subtype.val h))

def opMap {s : S.Srt} (o : S.Op s) : MM0Op (N.table provable rules) (N.sortMap provable rules s) :=
  ⟨(N.op ⟨s,o⟩).val, N.entry ⟨s,o⟩, N.term_found provable rules o, rfl,
    mapArities (N.sortMap provable rules) (S.arity o),
    constructor_arity (N.sortMap provable rules) (S.arity o) s⟩

/-- The strict morphism into the binding signature read back from the
generated MM0 syntax. The term action and its substitution laws are those
of the existing signature morphism. -/
def morphism : SigMor S (mm0Sig (N.table provable rules)) where
  sortMap := N.sortMap provable rules
  opMap := N.opMap provable rules
  carriesArity _ := rfl


theorem sortMap_surjective : Function.Surjective (N.sortMap provable rules) := by
  rintro ⟨i,hi⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hi
  have mem := list_lookup_mem hv
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp mem
  exact ⟨N.sort.symm j, Subtype.ext (by
    simp only [sortMap, Equiv.apply_symm_apply]
    exact congrArg Prod.fst eq)⟩

/-- Each constructor in the reconstructed signature has the identifier
of a source operator. The target rule table can contain auxiliary axioms,
but it cannot introduce a new constructor. -/
theorem exists_operator {s : S.Srt}
    (o : MM0Op (N.table provable rules) (N.sortMap provable rules s)) :
    ∃ a : S.Op s, N.opMap provable rules a = o := by
  obtain ⟨i,hit⟩ := List.mem_ofFn.mp (list_lookup_mem o.found)
  have hid : i.val = o.id := congrArg Prod.fst hit
  have found : N.entry (N.op.symm i) = o.decl := congrArg Prod.snd hit
  have sorted : (N.op.symm i).1 = s := by
    apply N.sort.injective
    apply Fin.ext
    exact (congrArg TermDecl.resultSort found).trans o.retSort
  generalize he : N.op.symm i = p at sorted
  rcases p with ⟨r,a⟩
  change r = s at sorted
  subst r
  refine ⟨a, MM0Op.ext ?_⟩
  change (N.op ⟨s,a⟩).val = _
  rw [← he, Equiv.apply_symm_apply, hid]

variable [DecidableEq S.Srt]

def decodeOp (s : S.Srt) (i : Nat) : Option (S.Op s) :=
  if hi : i < N.symbols then
    match N.op.symm ⟨i,hi⟩ with
    | ⟨r,a⟩ => if h : r = s then some (h ▸ a) else none
  else none

theorem decodeOp_encode {s : S.Srt} (a : S.Op s) :
    N.decodeOp s (N.op ⟨s,a⟩).val = some a := by
  unfold decodeOp
  rw [dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]
  simp

def reader : (N.morphism provable rules).OperatorReader where
  read := fun {s} o => N.decodeOp s o.id
  projects := by
    intro s o a h
    obtain ⟨x, rfl⟩ := N.exists_operator provable rules o
    change N.decodeOp s (N.op ⟨s,x⟩).val = some a at h
    rw [N.decodeOp_encode] at h
    cases h
    rfl

theorem read_op {s : S.Srt} (a : S.Op s) :
    (N.reader provable rules).read ((N.morphism provable rules).opMap a) = some a :=
  N.decodeOp_encode a

/-- This includes arbitrary nested binders and open object contexts. -/
theorem read_term {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    SigMor.OperatorReader.readTerm (N.morphism provable rules) (N.reader provable rules)
      ((N.morphism provable rules).onTerm t) = some t :=
  SigMor.OperatorReader.readTerm_roundtrip _ _ (N.read_op provable rules) t

theorem faithful {Γ : Ctx S} {s : S.Srt} :
    Function.Injective ((N.morphism provable rules).onTerm (Γ := Γ) (s := s)) :=
  SigMor.OperatorReader.onTerm_injective _ _ (N.read_op provable rules)

/-- The same executable inverse works in the presence of higher-order
metavariables. Their own parameter scopes are transported as well. -/
theorem read_schema (metas : List (MetaArity S)) {Γ : Ctx S} {s : S.Srt}
    (t : Term (withMetas S metas) Γ s) :
    let F := N.morphism provable rules
    SigMor.OperatorReader.readTerm (F.withMetas metas)
      (SigMor.OperatorReader.withMetas F (N.reader provable rules) metas)
      ((F.withMetas metas).onTerm t) = some t :=
  SigMor.OperatorReader.readWithMetas_roundtrip _ _ (N.read_op provable rules) metas t

end Numbering

end Mettapedia.Languages.MM0.GSLTCompilation
