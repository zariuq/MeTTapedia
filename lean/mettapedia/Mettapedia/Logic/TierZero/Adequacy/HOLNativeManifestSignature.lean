module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessHosted
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessCertificate
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchInstance

@[expose] public section

/-! # Source meaning of the fixed receiver manifest

External signatures may contain more symbols than a particular receiver.
Manifest rows identify their exact source symbols including provenance;
constant schemes are ordinary source HOL types.
-/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeCompleteness HOLNativeInference HOLNativeTermGraph Compiler SignatureFormation

structure Agreement (sig : Signature) (m : Manifest) : Prop where
  operator : ∀ (i : Nat) op n, m.operators[i]? = some (op,n) → sig.typeOperators op = some n
  constant : ∀ (i : Nat) c t, m.constants[i]? = some (c,t) → sig.constants c = some t
  function : sig.typeOperators TypeOp.function = some 2
  bool : sig.typeOperators TypeOp.bool = some 0
  equality : ∃ n, sig.constants Const.equality = some (Ty.equality (.var n))

theorem operator_lookup {v : Vocabulary} (r : v.operators.findIdx? (TypeOp.same · o) = some k) :
    v.operators[k]? = some o := by
  obtain ⟨bound,hit,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp r
  exact (Array.getElem?_eq_getElem bound).trans (congrArg some ((TypeOp.same_eq_true_iff ..).mp hit))

theorem constant_lookup {v : Vocabulary} (r : v.constants.findIdx? (Const.same · c) = some k) : v.constants[k]? = some c := by
  obtain ⟨bound,hit,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp r
  exact (Array.getElem?_eq_getElem bound).trans (congrArg some ((Const.same_eq_true_iff ..).mp hit))

theorem arity {m : Manifest} (sync : Agreement sig m) (find : m.vocabulary.operators.findIdx? (TypeOp.same · o) = some k)
    (source : sig.typeOperators o = some n) : (m.operators.map Prod.snd)[k]? = some n := by
  have observed := operator_lookup find
  change (m.operators.map Prod.fst)[k]? = some o at observed
  rw [Array.getElem?_map] at observed ⊢
  obtain ⟨⟨sym,a⟩,atOp,rfl⟩ := Option.map_eq_some_iff.mp observed
  have eq := Option.some.inj ((sync.operator k sym a atOp).symm.trans source)
  simp [atOp,eq]

def OpArity (m : Manifest) : TyKey → Prop
  | .var _ => True
  | .op k xs => (m.operators.map Prod.snd)[k]? = some xs.length

/-- A stored constant is accounted for by its authored occurrence, complete
source type annotation and independent source-signature instantiation. -/
def Use (sig : Signature) (v : Vocabulary) (g : Graph) : TermKey → Prop
  | .const k d => ∃ c t, v.constants.findIdx? (Const.same · c) = some k ∧ TypeAt v g d t ∧
      ConstantInstance sig c t
  | _ => True

theorem Use.later (u : Use sig v g k) (e : Extends g h) : Use sig v h k := by
  cases k <;> try trivial
  obtain ⟨c,t,find,ty,ins⟩ := u
  exact ⟨c,t,find,ty.later e,ins⟩

structure Origins (sig : Signature) (m : Manifest) (g : Graph) : Prop where
  function : (m.operators.map Prod.snd)[g.ops.fnOp]? = some 2
  operators : ∀ (i : Nat) k, g.types[i]? = some k → OpArity m k
  constants : ∀ i k d, keyAt? g i = some (.const k d) → Use sig m.vocabulary g (.const k d)

theorem Origins.empty (sig : Signature) (m : Manifest) (b : Builtins)
    (fn : (m.operators.map Prod.snd)[b.fnOp]? = some 2) : Origins sig m {ops := b} :=
  ⟨fn,by simp,by simp [keyAt?]⟩

private def nameDepth : TypeOp → Nat | .mk n _ => n.namespaceComponents.length

private def fresh (v : Vocabulary) (i : Id) : TypeOp :=
  .mk ⟨List.replicate ((v.operators.toList.map nameDepth).sum + i + 1) "",""⟩ .undefined

private def interpretOp (v : Vocabulary) (i : Id) : TypeOp := (v.operators[i]?).getD (fresh v i)

private theorem fresh_outside {v : Vocabulary} {k : Nat} (r : v.operators[k]? = some x) : fresh v i ≠ x := by
  intro eq
  have size := congrArg nameDepth eq
  have freshSize : nameDepth (fresh v i) = (v.operators.toList.map nameDepth).sum + i + 1 := by simp [fresh,nameDepth]
  rw [freshSize] at size
  have mem : nameDepth x ∈ v.operators.toList.map nameDepth :=
    List.mem_map.mpr ⟨x,by simpa using Array.mem_of_getElem? r,rfl⟩
  have le : nameDepth x ≤ (v.operators.toList.map nameDepth).sum := List.le_sum_of_mem mem
  omega

private theorem injected {v : Vocabulary} (names : v.operators.toList.Pairwise (fun a b => a.same b = false)) :
    Function.Injective (interpretOp v) := by
  intro i j eq
  cases a : v.operators[i]? with
  | none =>
    cases b : v.operators[j]? with
    | none =>
      have x : fresh v i = fresh v j := by simpa [interpretOp,a,b] using eq
      have sz := congrArg nameDepth x; simp [fresh,nameDepth] at sz; omega
    | some y => exact False.elim (fresh_outside b (by simpa [interpretOp,a,b] using eq))
  | some x =>
    cases b : v.operators[j]? with
    | none => exact False.elim (fresh_outside a (by simpa [interpretOp,a,b] using eq.symm))
    | some y =>
      have same : x=y := by simpa [interpretOp,a,b] using eq
      subst y
      obtain ⟨li,ai⟩ := Array.getElem?_eq_some_iff.mp a
      obtain ⟨lj,bj⟩ := Array.getElem?_eq_some_iff.mp b
      rcases Nat.lt_trichotomy i j with less | same | more
      · have different := names.rel_getElem_of_lt (by simpa using li) (by simpa using lj) less
        simp [ai,bj,(TypeOp.same_eq_true_iff x x).mpr rfl] at different
      · exact same
      · have different := names.rel_getElem_of_lt (by simpa using lj) (by simpa using li) more
        simp [ai,bj,(TypeOp.same_eq_true_iff x x).mpr rfl] at different

mutual
  private theorem reads_type (model : TypeModel g (interpretOp v) τ) (read : TypeAt v g i t) : τ i = t := by
    cases read with
    | var atR => exact model _ _ atR
    | op f atR cs =>
      rw [model _ _ atR]
      simp [interpretOp,operator_lookup f,reads_types model cs]
  private theorem reads_types (model : TypeModel g (interpretOp v) τ) (read : TypesAt v g is ts) :
      is.map τ = ts := by
    cases read with
    | nil => rfl
    | cons h t => simp [reads_type model h,reads_types model t]
end

private theorem schemaAt {i : Nat} (input : TypesAt v g ids ts) (spot : ts[i]? = some ty) :
    ∃ k, ids[i]? = some k ∧ TypeAt v g k ty := by
  induction i generalizing ids ts with
  | zero =>
    cases input with
    | nil => simp at spot
    | cons h t => simp at spot; subst ty; exact ⟨_,rfl,h⟩
  | succ i ih =>
    cases input with
    | nil => simp at spot
    | cons h t =>
      obtain ⟨k,read,v⟩ := ih t (by simpa using spot)
      exact ⟨k,by simpa using read,v⟩

private theorem schemaRow (m : Manifest) (align : TypesAt m.vocabulary g ids (m.constants.toList.map Prod.snd))
    (name : m.vocabulary.constants.findIdx? (Const.same · c) = some k) :
    ∃ t d, m.constants[k]? = some (c,t) ∧ ids.toArray[k]? = some d ∧ TypeAt m.vocabulary g d t := by
  have find := constant_lookup name
  change (m.constants.map Prod.fst)[k]? = some c at find
  rw [Array.getElem?_map] at find
  obtain ⟨⟨symbol,ty⟩,r,rfl⟩ := Option.map_eq_some_iff.mp find
  have found : (m.constants.toList.map Prod.snd)[k]? = some ty := by simp [List.getElem?_map,r]
  obtain ⟨d,seen,typed⟩ := schemaAt align found
  exact ⟨ty,d,r,by simpa using seen,typed⟩

private theorem schema_shape (roles : Roles v g) (can : Canonical g)
    (licensed : (reg : HOLNativeSignature.Registry).schemes[g.ops.eqConst]? = some t)
    (src : TypeAt v g t (Ty.equality (.var name))) : HOLNativeHosted.equalitySchema g reg = true := by
  obtain ⟨a,b,outer,var1,rest⟩ := src.arrow roles.fn
  obtain ⟨a',bool,inner,var2,boo⟩ := rest.arrow roles.fn
  have same := var2.unique can var1
  subst a'
  cases var1 with
  | var var =>
    cases boo with
    | op tag entry children =>
      cases children
      cases Option.some.inj (roles.boolean.symm.trans tag)
      simp [HOLNativeHosted.equalitySchema,licensed,outer,inner,var,entry]

/-- Every checked physical scheme is allocated and aligned with the actual
source declaration. Source substitutions supply the native matching evidence. -/
theorem licensed {m : Manifest} (sync : Agreement sig m) (names : m.vocabulary.operators.toList.Pairwise (fun a b => a.same b = false))
    (author : Author m.vocabulary g) (origin : Origins sig m g)
    (align : TypesAt m.vocabulary g ids (m.constants.toList.map Prod.snd)) :
    HOLNativeHosted.licensedGraph ⟨m.operators.map Prod.snd,ids.toArray⟩ g = true := by
  let reg : HOLNativeSignature.Registry := ⟨m.operators.map Prod.snd,ids.toArray⟩
  have atFn := arity sync author.roles.fn sync.function
  have atBool := arity sync author.roles.boolean sync.bool
  have extent : reg.schemes.all (· < g.types.size) = true := Array.all_eq_true.mpr (fun i hi => by
    have lookup : reg.schemes[i] ∈ ids := by simp [reg]
    exact decide_eq_true (align.live _ lookup))
  obtain ⟨schema,eqid,decl,read,atType⟩ := schemaRow _ align author.roles.equality
  obtain ⟨n,scheme⟩ := sync.equality
  cases Option.some.inj ((sync.constant _ _ _ decl).symm.trans scheme)
  have roleEq := schema_shape author.roles author.healthy.canonical (reg := reg) read atType
  have ord := checkTypeKeys_order author.keys
  let τ := interpretType g ord (interpretOp m.vocabulary)
  have model : TypeModel g (interpretOp m.vocabulary) τ := interpretType_model g ord (interpretOp m.vocabulary)
  have types : ∀ i, i<g.types.size → (g.types[i]?).any (HOLNativeSignature.typeLicensed reg) = true := by
    intro i hi
    have atR := Array.getElem?_eq_getElem (xs := g.types) hi
    obtain ⟨key,r⟩ := (show ∃ k, g.types[i]?=some k from ⟨_,atR⟩)
    have given := origin.operators _ _ r
    rw [r]; cases key with
    | var => rfl
    | op k xs => exact beq_iff_eq.mpr given
  have terms : ∀ i, i<g.terms.size → (g.terms[i]?).any (HOLNativeSignature.termLicensed reg g) = true := by
    intro i hi
    obtain ⟨⟨k,rty,depth⟩,seen⟩ := (show ∃ n,g.terms[i]?=some n from ⟨_,Array.getElem?_eq_getElem hi⟩)
    rw [seen]
    cases k <;> try rfl
    rename_i c actual
    obtain ⟨sym,annotation,find,ty,witness⟩ := origin.constants i c actual (by simp [keyAt?,seen])
    obtain ⟨schema,d,registered,r,readTy⟩ := schemaRow _ align find
    obtain ⟨s,subst,external,equal⟩ := witness
    cases Option.some.inj (external.symm.trans (sync.constant _ _ _ registered))
    have ⟨p,checked⟩ := HOLNativeMatchInstance.matchType_complete model ord author.healthy.canonical
      (injected names) subst readTy.live ty.live (by simpa [reads_type model readTy,reads_type model ty] using equal)
    simp [HOLNativeSignature.termLicensed,reg,r,checked]
  change HOLNativeHosted.licensedGraph reg g = true
  simp only [HOLNativeHosted.licensedGraph,Bool.and_eq_true]
  exact ⟨⟨⟨⟨beq_iff_eq.mpr atFn,beq_iff_eq.mpr atBool⟩,extent⟩,roleEq⟩,
    Bool.and_eq_true_iff.mpr ⟨(HOLNativeHosted.segment_iff ..).2 ⟨Nat.zero_le _,fun i _ => types i⟩,
      (HOLNativeHosted.segment_iff ..).2 ⟨Nat.zero_le _,fun i _ => terms i⟩⟩⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature

end
