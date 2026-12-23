module

public import Mettapedia.Languages.MeTTa.Relay.ExpansionCost
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstantExpansion

/-!
# Opening a definition prefix in a constructor telescope

Expand at the source, preserving every binder, or first enter
the prefix in the dependent context and then substitute the checked
bodies. Compare the resulting terms. A sealed binding remains a name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.IndexExpansion

open SignatureFormation TransparentComparison
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion TypedEquality TypedEquality.Normalization

variable {n m k : Nat} {left : Names n} {right : Names m} {θ : Bodies Nat}
    {σ : Sub Tower.Head n m}

/-- Compare the two readings of each name actually resolved. -/
def Linked (left : Names n) (right : Names m) (θ : Bodies Nat)
    (σ : Sub Tower.Head n m) :=
  ∀ x t, resolve left x = some t → read right (θ x) = some (subst σ t)

theorem local_rename (ι : Ren k n) (ρ : Ren n m) (t : Tm Nat k) :
    bindNames right ρ (rename ι t) = bindNames right (fun i => ρ (ι i)) t := by
  have lift {a b c} (i : Ren a b) (j : Ren b c) :
      (fun x => liftRen j (liftRen i x)) = liftRen (fun x => j (i x)) := by
    funext x; cases x using Fin.cases <;> rfl
  induction t generalizing n m with
  | var | const | head => rfl
  | pi _ _ l r | sigma _ _ l r =>
    rw [rename,bindNames,bindNames,l,r,lift]
  | lam _ h => rw [rename,bindNames,bindNames,h,lift]
  | app _ _ l r | pair _ _ l r => rw [rename,bindNames,bindNames,l,r]
  | id _ _ _ l r s => rw [rename,bindNames,bindNames,l,r,s]
  | fst _ h | snd _ h | refl _ h => rw [rename,bindNames,bindNames,h]

theorem closed (ι : Ren k n) (t : Tm Nat 0) :
    bindNames left ι (liftClosed t) = read left t := by
  unfold SignatureFormation.read
  rw [liftClosed,local_rename]
  have e : (fun i : Fin 0 => ι (Fin.elim0 i)) = Fin.elim0 := by funext i; exact i.elim0
  rw [e]

theorem up_name (v : Names n) (x : DeclName) :
    resolve (up v) x = (resolve v x).map (rename wk) := by
  cases e : builtin x <;> cases f : v x <;> simp [up,resolve,e,f,rename,wk]

theorem Linked.under (h : Linked left right θ σ) :
    Linked (up left) (up right) θ (liftSub σ) := by
  intro x t readAt
  rw [up_name] at readAt
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp readAt
  have k : Keeps right (up right) wk := by
    intro y a ha
    rw [up_name,ha]
    rfl
  rw [subst_liftSub_wk]
  exact read_rename k _ (h x v hv)

theorem linked_locals {ι : Ren k n} {ρ : Ren k m} (h : ∀ i, σ (ι i) = .var (ρ i)) :
    ∀ i, liftSub σ (liftRen ι i) = Tm.var (liftRen ρ i) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change liftSub σ (ι i).succ = .var (ρ i).succ
    rw [liftSub_succ,h]; rfl

theorem Linked.term (h : Linked left right θ σ) (ι : Ren k n) (ρ : Ren k m)
    (locals : ∀ i, σ (ι i) = .var (ρ i)) {t : Tm Nat k} {a : Tm Tower.Head n}
    (found : bindNames left ι t = some a) :
    bindNames right ρ (expand θ t) = some (subst σ a) := by
  induction t generalizing n m with
  | var i =>
    cases found
    rw [expand,bindNames,subst,locals]
  | head => cases found; rfl
  | const x => rw [expand,closed]; exact h x a found
  | pi _ _ l r | sigma _ _ l r =>
    simp [bindNames,Option.bind_eq_some_iff] at found
    obtain ⟨_,hl,_,hr,rfl⟩ := found
    rw [expand,bindNames,subst,l h ι ρ locals hl,r h.under _ _ (linked_locals locals) hr]
    rfl
  | app _ _ l r | pair _ _ l r =>
    simp [bindNames,Option.bind_eq_some_iff] at found
    obtain ⟨_,hl,_,hr,rfl⟩ := found
    simp [expand,bindNames,subst,l h ι ρ locals hl,r h ι ρ locals hr]
  | id _ _ _ l r s =>
    simp [bindNames,Option.bind_eq_some_iff] at found
    obtain ⟨_,hl,_,hr,_,hs,rfl⟩ := found
    simp [expand,bindNames,subst,l h ι ρ locals hl,r h ι ρ locals hr,s h ι ρ locals hs]
  | lam _ ih =>
    simp [bindNames,Option.bind_eq_some_iff] at found
    obtain ⟨_,hx,rfl⟩ := found
    rw [expand,bindNames,subst,ih h.under _ _ (linked_locals locals) hx]
    rfl
  | fst _ ih | snd _ ih | refl _ ih =>
    simp [bindNames,Option.bind_eq_some_iff] at found
    obtain ⟨_,hx,rfl⟩ := found
    simp [expand,bindNames,subst,ih h ι ρ locals hx]

theorem Linked.instantiate (h : Linked left right θ σ)
    {t : Tm Nat 0} {a : Tm Tower.Head n} (found : read left t = some a) :
    read right (expand θ t) = some (subst σ a) :=
  h.term _ _ (fun i => Fin.elim0 i) found

structure Aligned (left : Names n) (right : Names m) (θ : Bodies Nat)
    (σ : Sub Tower.Head n m) : Prop where
  linked : Linked left right θ σ
  fresh : ∀ x, resolve left x = none → resolve right x = none ∧ θ x = .const x

theorem Aligned.start (names : Names n) : Aligned names names Tm.const ids where
  linked := by
    intro x t h
    rw [subst_ids]
    exact h
  fresh _ h := ⟨h,rfl⟩

theorem free_builtin {x : DeclName} (e : resolve left x = none) : builtin x = none := by
  unfold resolve at e
  split at e <;> first | assumption | contradiction

theorem Aligned.pushBoth (ok : Aligned left right θ σ) {x : DeclName}
    (free : resolve left x = none) :
    Aligned (push left x) (push right x) θ (liftSub σ) where
  linked := by
    intro y t
    by_cases same : y = x
    · subst y
      rw [newest _ _ (free_builtin free)]
      rintro ⟨⟩
      rw [(ok.fresh _ free).2]
      exact newest _ _ (free_builtin free)
    · rw [older left same,Option.map_eq_some_iff]
      rintro ⟨a,lookup,rfl⟩
      rw [subst_liftSub_wk]
      exact read_rename (Keeps.extend (ok.fresh _ free).1) _ (ok.linked y a lookup)
  fresh := by
    intro y
    by_cases same : y = x
    · subst y; rw [newest _ _ (free_builtin free)]; simp
    rw [older left same,older right same]
    cases e : resolve left y with
    | none => simp [(ok.fresh _ e).1,(ok.fresh _ e).2]
    | some => simp

/-- Only definitions earlier in the document contribute to the new
body. An opaque name does not promise a usable value. -/
def addBody (θ : Bodies Nat) (b : Binding) : Bodies Nat :=
  if b.opaqueBody then θ else
    let body := expand θ b.value.erase
    fun y => if y = b.name then body else θ y

def compile (θ : Bodies Nat) (bs : List Binding) : Bodies Nat :=
  bs.foldl addBody θ

variable {s v : Frame} {r : Reading s} {b : Binding} {A w : Tm Tower.Head s.size}

def Matching (r : Reading s) (θ : Bodies Nat) :=
  ∃ names : Names r.size, Aligned s.names names θ r.assign

theorem Matching.add (ok : Matching r θ) (free : resolve s.names b.name = none)
    (value : read s.names b.value.erase = some w) :
    Matching (r.add b A w) (addBody θ b) := by
  obtain ⟨env,h⟩ := ok
  unfold Reading.add addBody
  split
  · exact ⟨_,h.pushBoth free⟩
  refine ⟨env,?_⟩
  dsimp only
  constructor
  · change Linked (push s.names b.name) _ _ (consSub (subst r.assign w) r.assign)
    intro x t
    by_cases same : x = b.name
    · subst x
      rw [newest _ _ (free_builtin free)]
      rintro ⟨⟩
      simp only [ite_true,subst,consSub_zero]
      exact h.linked.instantiate value
    · rw [older _ same,Option.map_eq_some_iff]
      rintro ⟨a,lookup,rfl⟩
      simp only [subst_consSub_rename_wk,ite_eq_right same]
      exact h.linked _ _ lookup
  · intro x
    by_cases same : x = b.name
    · subst x
      change resolve (push s.names b.name) b.name = none → _
      rw [newest _ _ (free_builtin free)]
      simp
    · change resolve (push s.names b.name) x = none → _
      rw [older _ same,ite_eq_right same]
      cases e : resolve s.names x with
      | none => exact fun _ => h.fresh _ e
      | some => simp

variable {bs : List Binding} {out : Reading v} {Q : Rules Tower.Head}

theorem realizes (run : Expand Q s r bs v out) (start : Matching r θ) :
    Matching out (compile θ bs) := by
  induction run generalizing θ with
  | nil => exact start
  | cons fresh _ got _ _ _ _ ih =>
    exact ih (start.add fresh (erase_resolution _ _ _ got))

theorem assigned (run : Expand Q s (Reading.initial s) bs v out) :
    Matching out (compile Tm.const bs) :=
  realizes run ⟨_,Aligned.start _⟩

/-- Even the syntax of every visible expansion is independent of
the bodies of sealed terms. -/
theorem hidden {cs : List Binding} (same : List.Forall₂ SameInterface bs cs) (θ : Bodies Nat) :
    compile θ bs = compile θ cs := by
  induction same generalizing θ with
  | nil => rfl
  | @cons a b bs cs h _ ih =>
    have e : addBody θ a = addBody θ b := by
      obtain ⟨name,_,sealed,body⟩ := h
      by_cases k : a.opaqueBody = true
      · simp [addBody,← sealed,k]
      · simp [addBody,← sealed,k,body (Bool.eq_false_iff.mpr k),name]
    exact (ih (addBody θ a)).trans (congrArg (fun r => compile r cs) e)

open ExpansionCost ConstructorSystem

theorem measure (price : DeclName → Nat) (ok : ∀ x, nodeCount (θ x) = price x)
    (t : Tm Nat n) : nodeCount (expand θ t) = weight price t := by
  induction t <;> simp_all only [expand,nodeCount,weight,liftClosed,nodeCount_rename]

def priceAfter (cost : DeclName → Nat) (b : Binding) : DeclName → Nat :=
  if b.opaqueBody then cost else
    let size := weight cost b.value.erase
    fun y => if y = b.name then size else cost y

theorem measured (price : DeclName → Nat) (ok : ∀ x, nodeCount (θ x) = price x)
    (v : Binding) (x : DeclName) : nodeCount (addBody θ v x) = priceAfter price v x := by
  unfold addBody priceAfter
  split
  · exact ok _
  dsimp only
  split
  · exact measure _ ok _
  · exact ok _

open InductionArticle (Article Entry)

def entry (θ : Bodies Nat) (r : Entry) : Entry := {r with body := expand θ r.body}

def present (θ : Bodies Nat) (d : Article) : Article :=
  {d with kind := expand θ d.kind, constructors := d.constructors.map (entry θ)}

def charge (p : DeclName → Nat) (d : Article) :=
  weight p d.kind + (d.constructors.map (fun r => weight p r.body)).sum

def extent (d : Article) :=
  nodeCount d.kind + (d.constructors.map (fun r => nodeCount r.body)).sum

theorem measure_article (p : DeclName → Nat) (h : ∀ x, nodeCount (θ x) = p x)
    (d : Article) : extent (present θ d) = charge p d := by
  simp only [extent,present,charge,List.map_map,Function.comp_def,entry,measure p h]

/-- Count every transparent body once after instantiation of its
references, and the complete article after expanding its indices.
An opaque body stays in the checked signature but is not copied. -/
def cost (d : Article) : (DeclName → Nat) → List Binding → Nat
  | p,[] => charge p d
  | p,v::vs =>
    if v.opaqueBody then cost d p vs
    else
      let size := weight p v.value.erase
      size + cost d (fun x => if x = v.name then size else p x) vs

def written (θ : Bodies Nat) : List Binding → Nat
  | [] => 0
  | v::vs => (if v.opaqueBody then 0 else nodeCount (expand θ v.value.erase)) +
      written (addBody θ v) vs

theorem cost_exact (p : DeclName → Nat) (h : ∀ x, nodeCount (θ x) = p x)
    (d : Article) (vs : List Binding) :
    cost d p vs = written θ vs + extent (present (compile θ vs) d) := by
  induction vs generalizing p θ with
  | nil => simp [cost,written,compile,measure_article p h]
  | cons v vs ih =>
    have tail := ih (priceAfter p v) (measured p h v)
    rw [written,show compile θ (v::vs) = compile (addBody θ v) vs from rfl, Nat.add_assoc,← tail]
    cases e : v.opaqueBody <;> simp [cost,e,priceAfter,measure p h]

def openArticle (d : Article) (vs : List Binding) := present (compile Tm.const vs) d

theorem estimate (d : Article) (vs : List Binding) :
    cost d (fun _ => 1) vs = written Tm.const vs + extent (openArticle d vs) :=
  cost_exact (θ := Tm.const) (fun _ => 1) (fun _ => rfl) d vs

open ConstructorFormation

/-- Each opened constructor type is the typed instance of its
original type. The self-reference is the newest variable in both
contexts. The result still has the same number of parameters,
field positions and result universe. -/
theorem row_sized {t : Frame} {d : Article} {e : Entry}
    (start : CtxFormed Q s.context) (run : Expand Q s (Reading.initial s) bs v out)
    (formed : Family Q v d t) (inside : e ∈ d.constructors) :
    ∃ (names : Names out.size) (K : Tm Tower.Head v.size) (U : Tm Tower.Head (v.size+1)) (level : Nat),
       read v.names d.kind = some K ∧
       read (push v.names d.name) e.body = some U ∧
       ceiling d.kind = some level ∧
       read names (openArticle d bs).kind = some (subst out.assign K) ∧
       read (push names d.name) (entry (compile Tm.const bs) e).body =
         some (subst (liftSub out.assign) U) ∧
       Sized Q (sortAt level) d.params e.printed.length
         (.snoc out.target (subst out.assign K)) (subst (liftSub out.assign) U) := by
  obtain ⟨env,ok⟩ := assigned run
  have valid := run.valid (Reading.initial_valid start)
  cases formed with
  | intro _ free top kind _ _ rows =>
    obtain ⟨_,U,readU,size⟩ := rows.entry inside
    exact ⟨env,_,U,_,kind,readU,top,ok.linked.instantiate kind,
       (ok.pushBoth free).linked.instantiate readU,size.substitute (valid.2.lift _)⟩

end Mettapedia.Languages.MeTTa.Relay.IndexExpansion
