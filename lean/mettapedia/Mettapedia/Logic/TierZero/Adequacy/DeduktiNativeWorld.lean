module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeTerms

/-! A Dedukti signature keeps numeric addresses for declaration types, bodies
and licensed rule patterns. The associated source theory is a proof-only
interpretation; the native operations inspect the stored addresses. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping
open Mettapedia.GSLT.Dedukti (Theory RewriteRule HasType Conv)
abbrev profile := LFProfile.standardLF

inductive Role where | opaque | definable | body (term : Nat) deriving Repr, DecidableEq

structure Entry where
  name : String
  type : Nat
  role : Role
  deriving Repr, DecidableEq

structure Law where
  arity : Nat
  lhs : Nat
  rhs : Nat
  deriving Repr, DecidableEq

structure World where
  declarations : List Entry := []
  laws : Array Law := #[]

def World.find (w : World) (name : String) := w.declarations.find? (fun d => decide (d.name = name))
def Entry.body? (e : Entry) := match e.role with | .body j => some j | _ => none
def Law.read (r : Law) (g : Arena) : RewriteRule := ⟨den g r.lhs,den g r.rhs⟩
def World.source (w : World) (g : Arena) : Theory :=
  ⟨fun n => (w.find n).map (fun d => den g d.type),
    fun n => ((w.find n).bind Entry.body?).map (den g), fun r => ∃ k ∈ w.laws, k.read g = r⟩

structure World.Live (w : World) (g : Arena) : Prop where
  decl : ∀ d ∈ w.declarations, d.type < g.rows.size ∧ ∀ j, d.body? = some j → j < g.rows.size
  rule : ∀ r ∈ w.laws, r.lhs < g.rows.size ∧ r.rhs < g.rows.size

theorem World.Live.later {w : World} (ok : w.Live g) (e : Extends g h) : w.Live h where
  decl d mem := ⟨e.live (ok.decl d mem).1,fun j f => e.live ((ok.decl d mem).2 j f)⟩
  rule r mem := ⟨e.live (ok.rule r mem).1,e.live (ok.rule r mem).2⟩

theorem find_mem (w : World) (n : String) (hit : w.find n = some d) : d ∈ w.declarations :=
  List.mem_of_find?_eq_some hit

theorem World.Live.meaning {w : World} (valid : w.Live g) (growth : Extends g h) : w.source g = w.source h := by
  unfold World.source
  congr 1
  · funext n
    cases hit : w.find n with
    | none => rfl
    | some d => simp [growth.den_eq (valid.decl d (find_mem w n hit)).1]
  · funext n
    cases hit : w.find n with
    | none => rfl
    | some d =>
      simp only [Option.bind_some]; cases body : d.body? with
      | none => rfl
      | some b => simp [growth.den_eq ((valid.decl d (find_mem w n hit)).2 b body)]
  · funext r
    apply propext
    have same (k) (mem : k ∈ w.laws) : k.read h = k.read g := by
      simp only [Law.read,growth.den_eq (valid.rule k mem).1,growth.den_eq (valid.rule k mem).2]
    exact ⟨fun ⟨k,mem,eq⟩ => ⟨k,mem,(same k mem).trans eq⟩,
      fun ⟨k,mem,eq⟩ => ⟨k,mem,(same k mem).symm.trans eq⟩⟩

theorem World.add_decl (w : World) (g : Arena) (e : Entry) (fresh : w.find e.name = none) :
    (w.source g).Extends (({w with declarations := e :: w.declarations} : World).source g) := by
  constructor
  · intro name type found
    by_cases same : e.name = name
    · subst name; simp [World.source,fresh] at found
    · simpa [World.source,World.find,List.find?_cons,same] using found
  · intro name t found
    by_cases same : e.name = name
    · subst name; simp [World.source,fresh] at found
    · simpa [World.source,World.find,List.find?_cons,same] using found
  · exact fun _ h => h

theorem World.add_law (w : World) (g : Arena) (r : Law) :
    (w.source g).Extends (({w with laws := w.laws.push r} : World).source g) :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ ⟨k,mem,rd⟩ => ⟨k,by simp [mem],rd⟩⟩

def World.signature (w : World) (g : Arena) : Sig :=
  w.declarations.map fun d => match d.body? with
    | none => Decl.const d.name (den g d.type)
    | some b => Decl.defn d.name (den g d.type) (den g b)

def World.Unique (w : World) := (w.declarations.map Entry.name).Nodup

theorem World.finite_presentation (w : World) (g : Arena) (unique : w.Unique) :
    w.source g = Theory.ofSig (w.signature g) (w.laws.toList.map (Law.read · g)) := by
  obtain ⟨entries,rs⟩ := w
  unfold World.Unique at unique
  dsimp only at unique
  have lookups : ∀ ds : List Entry, (ds.map Entry.name).Nodup → ∀ name,
      sigT ((⟨ds,rs⟩ : World).signature g) name = ((⟨ds,rs⟩ : World).find name).map (fun d => den g d.type) ∧
      lookupBody ((⟨ds,rs⟩ : World).signature g) name = (((⟨ds,rs⟩ : World).find name).bind Entry.body?).map (den g) := by
    intro ds; induction ds with
    | nil => intro _ _; exact ⟨rfl,rfl⟩
    | cons d ds ih =>
      intro uniq name
      have tail := (List.nodup_cons.mp uniq).2
      have found := ih tail name
      by_cases equalName : d.name = name
      · subst name
        have no : (⟨ds,rs⟩ : World).find d.name = none := by
          apply List.find?_eq_none.mpr
          intro other mem
          have distinct := (List.nodup_cons.mp uniq).1
          have ne : other.name ≠ d.name := fun eq => distinct (List.mem_map.mpr ⟨other,mem,eq⟩)
          simpa using ne
        have noBody := found.2
        rw [no] at noBody
        cases body : d.body? <;> simp [World.signature,World.find,body,sigT,lookupType,lookupBody] at noBody ⊢
        exact noBody
      · have rev := Ne.symm equalName
        unfold sigT at found
        cases body : d.body? <;> simpa [World.signature,World.find,body,sigT,lookupType,lookupBody,equalName,rev] using found
  unfold World.source Theory.ofSig
  congr 1
  · exact funext fun n => (lookups entries unique n).1.symm
  · exact funext fun n => (lookups entries unique n).2.symm
  · funext r; apply propext; simp [List.mem_map]

inductive Judgment where
  | typing (ctx : List Nat) (term type : Nat)
  | equal (lhs rhs : Nat)
  deriving DecidableEq, Repr

def Judgment.Live (g : Arena) : Judgment → Prop
  | .typing ctx t a => Alive g ctx ∧ t < g.rows.size ∧ a < g.rows.size
  | .equal t a => t < g.rows.size ∧ a < g.rows.size

def Judgment.Holds (θ : Theory) (g : Arena) : Judgment → Prop
  | .typing ctx t a => HasType profile θ (ctx.map (den g)) (den g t) (den g a)
  | .equal l r => Conv θ (den g l) (den g r)

structure Valid (θ : Theory) (g : Arena) (j : Judgment) : Prop where
  live : j.Live g
  holds : j.Holds θ g

theorem Valid.later {j : Judgment} (v : Valid θ g j) (e : Extends g h) (extend : Theory.Extends θ θ') : Valid θ' h j := by
  cases j with
  | typing ctx t a =>
    obtain ⟨cx,lt,la⟩ := v.live
    refine ⟨⟨cx.later e,e.live lt,e.live la⟩,?_⟩
    simpa only [Judgment.Holds,cx.den_eq e,e.den_eq lt,e.den_eq la] using
      (show HasType profile θ' (ctx.map (den g)) (den g t) (den g a) from v.holds.mono (LFProfile.Subsumed.refl _) extend)
  | equal l r =>
    obtain ⟨a,b⟩ := v.live
    exact ⟨⟨e.live a,e.live b⟩,by simpa only [Judgment.Holds,e.den_eq a,e.den_eq b] using v.holds.mono extend⟩

def sortAt (g : Arena) (i : Nat) : Option Srt := do
  let .sort s ← g.rows[i]? | none
  return s

theorem sortAt_iff (g : Arena) (i : Nat) (s : Srt) : sortAt g i = some s ↔ Reads g i (.srt s) := by
  constructor
  · intro got
    obtain ⟨row,r,tail⟩ := Option.bind_eq_some_iff.mp got
    cases row <;> try contradiction
    cases Option.some.inj tail
    exact .sort r
  · suffices all : ∀ t, Reads g i t → t = .srt s → sortAt g i = some s by exact fun x => all _ x rfl
    intro t read eq
    cases read with
    | sort r => cases eq; simp [sortAt,r]
    | con _ | var _ => contradiction
    | @bin _ _ _ _ _ h _ _ _ => cases h <;> contradiction

theorem binRead (g : Arena) (found : g.rows[i]? = some (.bin h l r)) :
    Reads g i (h.join (den g l) (den g r)) := by
  have live := (Array.getElem?_eq_some_iff.mp found).1
  exact .bin found (den_reads _ _ (lt_trans (g.earlier _ _ found l (by simp [Node.children])) live))
    (den_reads _ _ (lt_trans (g.earlier _ _ found r (by simp [Node.children])) live))

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
