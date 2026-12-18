module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ReadOnlyRules
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorLiveMode

/-!
# One source program reading both its policy and its operand

The mode read binds an actual name in the store. Each call of the
operand matches the current rows of another space. The proof passes
the binding through the selector and both uses, including the second
reflection from a larger store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LivePolicyOperand

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Elaboration Toolkit PositionSystems FrameLaws ExampleLiveRevision StoreSupport ExampleComposition
open Atlas.SelectorLiveMode
open ReadOnlyDerivations (Later Derives)

abbrev ProgramHere := Pat readOperand
abbrev Store := List (Constraint mkeys [] ())
abbrev B := Branch mkeys [] () MTy
abbrev F := List (Frame mkeys [] () MTy)
abbrev y (c : ℕ) := foD [c] [15] 0

def rows (w : ReadOnlyDerivations.W) (vs : List MClosed) :=
  w.spaces seenAddr = ((vs.map rowOfClosed : List _) : Multiset _)

variable {w : ReadOnlyDerivations.W} {vs : List MClosed} {K H : Store} {x : MData}

theorem rows.later {v} (h : rows w vs) (le : Later w v) : rows v vs :=
  (congrFun le.2 seenAddr).trans h

abbrev ReadStore (K : Store) (c : ℕ) (g : MClosed) :=
  K ++ [(color,color)] ++ [(y c,incl g)]

abbrev Derive := Derives D ProgramHere supply

/-- Turn the suspended operand back into a call, read the current
rows, and pass a distinct, scoped store to the continuation for
each occurrence. Includes the call's three dead alternatives. -/
theorem read {t : MData} {fs : F} {r : ℕ} (held : rows w vs)
    (principal : ∃ θ, Principal K θ)
    (code : ∀ θ, Principal K θ → instantiate θ t = color)
    (bag : MClosed → ReadOnlyDerivations.Bag)
    (cont : ∀ c, w.scope ≤ c → ∀ v, Later w v → c < v.scope →
      ∀ g ∈ vs, Derive r v ⟨ReadStore K c g,.value (y c),fs,[]⟩ (bag g)) :
    Derive (r+4) w ⟨K,.eval (.run t),fs,[]⟩ (vs.map bag).sum := by
  obtain ⟨θ,sol⟩ := principal
  have live : Solvable K := ⟨_,_,θ,sol.1⟩
  have kept : Solvable (K ++ [(color,color)]) :=
    ⟨_,_,θ,(principal_append_trivial sol color).1⟩
  apply ReadOnlyDerivations.reflect (c := .apply color) ⟨θ,sol⟩
  · intro ρ p
    rw [code ρ p]
    rfl
  apply ReadOnlyDerivations.call live
  intro u le
  refine ⟨⟨colorAt readOperand,by simp [ProgramHere,Pat],kept⟩,_,_,
    bagAt_color readOperand u.scope K fs [],?_,deadColorF_dead _ _ _⟩
  change Derive (r+2) u.fresh
    ⟨K ++ [(color,color)],.eval (.query spSeen (y u.scope) (.ret (y u.scope))),fs,[]⟩ _
  apply ReadOnlyDerivations.query seenAddr vs rowOfClosed bag (determines_incl kept _)
    (held.later (le.trans (.fresh _)))
  intro s le' g mem
  rw [rowUse_closedAt]
  apply ReadOnlyDerivations.ret
  exact cont u.scope le.1 s.fresh ((le.trans (.fresh _)).trans (le'.trans (.fresh _)))
    (Nat.lt_trans (Nat.lt_of_succ_le le'.1) (Nat.lt_succ_self _)) g mem

theorem finish {a b : MData} {g h : MClosed} (first : Determines K a g)
    (second : Determines K b h) :
    Derive 1 w ⟨K,.eval (.ret (tuple [sym "Pair",a,b])),[],[]⟩ {pairOf g h} := by
  apply ReadOnlyDerivations.ret
  rw [Derives]
  refine ⟨first.1,⟨rfl,_,rfl⟩,?_⟩
  rw [answer_of_determines rfl (determines_pair first second)]
  rfl

theorem member {a b : MData} {g : MClosed}
    (live : Solvable K) (m : (a,b) ∈ K) (d : Determines K b g) : Determines K a g :=
  ⟨live,fun target σ solved => (solved _ m).trans (d.2 target σ solved)⟩

theorem headSites {mode : String} {site : List ℕ}
    (arg : ModeArg mode H x) (k : ℕ) {z : Name mkeys} (mem : z ∈ storeSupport
      (H ++ [(tuple [sym "use",sym mode,foD [k] site 0],useOf x)] ++ [(color,color)])) :
    z.key.site = [7] ∨ z.key.site = site := by
  cases arg <;>
    simp only [storeSupport_append,storeSupport_singleton] at mem <;>
    simp [storeSupport,useOf,color,mAt,support_tuple,support_sym,support_foD] at mem
  · subst z; exact .inr rfl
  · rcases mem with rfl|rfl|rfl <;> first | exact .inr rfl | exact .inl rfl

/-- The extra mode binding has site 7. A closed row binds the copied
operand's site 15, fresh even when the scope numbers happen to agree. -/
theorem firstSolution {mode : String} {site : List ℕ}
    (arg : ModeArg mode H x) (apart : site ≠ [7]) (distinct : site ≠ [15])
    (k c : ℕ) (g : MClosed) :
    ∃ θ, Principal (ReadStore
      (H ++ [(tuple [sym "use",sym mode,foD [k] site 0],useOf x)]) c g) θ := by
  obtain ⟨θ,sol⟩ := principal_callIn apart arg k
  refine ⟨_,principal_bind_fresh (principal_append_trivial sol color) ?_ ?_⟩
  · intro h
    rcases headSites arg k h with eq|eq
    · exact (by decide : [15] ≠ ([7] : List ℕ)) eq
    exact distinct eq.symm
  rw [support_inclM]
  exact Set.notMem_empty _

private theorem extended {mode : String} {site : List ℕ}
    (arg : ModeArg mode H x) (k c : ℕ) (g : MClosed)
    {z : Name mkeys} (mem : z ∈ storeSupport (ReadStore
      (H ++ [(tuple [sym "use",sym mode,foD [k] site 0],useOf x)]) c g)) :
    z.key.site = [7] ∨ z.key.site = site ∨ z = fo [c] [15] 0 := by
  rw [ReadStore,storeSupport_append,storeSupport_singleton,y,support_foD,support_inclM,
    Set.union_empty] at mem
  rcases mem with old|here
  · exact (headSites arg k old).imp_right Or.inl
  exact Or.inr (Or.inr here)

abbrev S0 (H : Store) (x : MData) (k c : ℕ) (g : MClosed) :=
  ReadStore (callSIn H x k) c g

abbrev S1 (H : Store) (x : MData) (k c : ℕ) (g : MClosed) (d : ℕ) :=
  S0 H x k c g ++ [(cellAt k d, y c)]

abbrev S2 (H : Store) (x : MData) (k c : ℕ) (g : MClosed) (d n : ℕ) :=
  S1 H x k c g d ++ [(aSIn k n, y c)]

abbrev S3 (H : Store) (x : MData) (k c : ℕ) (g : MClosed) (d n m : ℕ) :=
  S2 H x k c g d n ++ [(bSIn k m,cellAt k d)]

theorem shareLive (arg : ModeArg "Share" H x) (k c : ℕ) (g : MClosed) (d n m : ℕ) :
    Solvable (S3 H x k c g d n m) := by
  obtain ⟨θ,sol⟩ := firstSolution (site := [101]) arg (by decide) (by decide) k c g
  have allowed {z : Name mkeys} (mem : z ∈ storeSupport (S0 H x k c g)) :
      z.key.site = [7] ∨ z.key.site = [101] ∨ z.key.site = [15] := by
    rcases extended (site := [101]) arg k c g mem with a|a|rfl
    · exact .inl a
    · exact .inr (.inl a)
    exact .inr (.inr rfl)
  have s0 : Solvable (S0 H x k c g) := ⟨_,_,θ,sol.1⟩
  have s1 : Solvable (S1 H x k c g d) := by
    refine solvable_bind_fresh ?_ ?_ s0
    · intro h
      have := allowed h
      simp at this
    simp [y,support_foD,fo]
  have s2 : Solvable (S2 H x k c g d n) := by
    refine solvable_bind_fresh ?_ ?_ s1
    · rw [S1,storeSupport_append,storeSupport_singleton,cellAt,y,support_foD,support_foD]
      rintro (h|h)
      · have := allowed h
        simp at this
      simp [fo] at h
    simp [y,support_foD,fo]
  refine solvable_bind_fresh ?_ ?_ s2
  · rw [S2,S1,storeSupport_append,storeSupport_append,storeSupport_singleton,
      storeSupport_singleton,cellAt,aSIn,y,support_foD,support_foD,support_foD]
    rintro ((h|h)|h)
    · have := allowed h
      simp at this
    · simp [fo] at h
    simp [fo] at h
  simp [cellAt,support_foD,fo]

theorem sharedReturn (w : ReadOnlyDerivations.W)
    (arg : ModeArg "Share" H x) (k d c : ℕ) (g : MClosed) :
    Derive 6 w ⟨S0 H x k c g,.value (y c),memoAt k d,[]⟩ {pairOf g g} := by
  have live2 (n) : Solvable (S2 H x k c g d n) :=
    solvable_of_append (shareLive arg k c g d n 0)
  have live1 : Solvable (S1 H x k c g d) := solvable_of_append (live2 0)
  apply ReadOnlyDerivations.remember (solvable_of_append live1)
  apply ReadOnlyDerivations.bindValue live1
  intro u _
  change Derive 4 u.fresh ⟨S2 H x k c g d u.scope,.eval
    (.let_ [1,101,2] (bS0At k) (.force (cellAt k d))
      (.ret (tuple [sym "Pair",aSIn k u.scope,bS0At k]))),[],[]⟩ _
  apply ReadOnlyDerivations.start
  apply ReadOnlyDerivations.cached
  apply ReadOnlyDerivations.bindValue (live2 u.scope)
  intro v _
  have live := shareLive arg k c g d u.scope v.scope
  have determined : Determines (S3 H x k c g d u.scope v.scope) (y c) g :=
    member live (by simp [S3,S2,S1,S0,ReadStore]) (determines_incl live g)
  change Derive 1 v.fresh ⟨S3 H x k c g d u.scope v.scope,
    .eval (.ret (tuple [sym "Pair",aSIn k u.scope,bSIn k v.scope])),[],[]⟩ _
  apply finish
  · exact member live (by simp [S3,S2]) determined
  · exact member (b := cellAt k d) live (by simp [S3]) (member live (by simp [S3,S2,S1]) determined)

theorem shared (arg : ModeArg "Share" H x) (held : rows w vs) :
    Derive 14 w ⟨H,.eval (.apply (useOf x)),[],[]⟩ (diagOf vs) := by
  apply ReadOnlyDerivations.call (solvable_of_append (live_callSIn arg 0))
  intro u le
  refine ⟨⟨shareE,by simp [ProgramHere,Pat],live_callSIn arg u.scope⟩,_,_,
    bagAt_shareOf readOperand u.scope H (useOf x) [] [],?_,deadShareCallIn arg u.scope⟩
  apply ReadOnlyDerivations.suspend (live_callSIn arg u.scope)
  intro v le'
  change Derive 12 v.fresh ⟨callSIn H x u.scope,.eval (restAt u.scope v.scope),[],
    pendAt u.scope v.scope⟩ _
  apply ReadOnlyDerivations.start
  apply ReadOnlyDerivations.demand
  have seen := held.later ((le.trans (.fresh _)).trans (le'.trans (.fresh _)))
  refine read (r := 6) seen (principal_callIn (site := [101]) (by decide) arg u.scope)
    ?_ (fun g => {pairOf g g}) ?_
  · intro θ principal
    exact code_of_call (mode := "Share") (sc := [u.scope]) (site := [101])
      (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
  exact fun c _ v' _ _ g _ => sharedReturn v' arg u.scope v.scope c g

abbrev F0 (H : Store) (x : MData) (k c : ℕ) (g : MClosed) :=
  ReadStore (callFIn H x k) c g

abbrev F1 (H : Store) (x : MData) (k c : ℕ) (g : MClosed) (n : ℕ) :=
  F0 H x k c g ++ [(aFIn k n,y c)]

abbrev F2 (H : Store) (x : MData) (k c : ℕ) (g : MClosed) (n d : ℕ) (h : MClosed) :=
  ReadStore (F1 H x k c g n) d h

/-- After binding the first reply the program still has a principal
solution, not just some closed reading. -/
theorem firstBound (arg : ModeArg "Fresh" H x) (k c : ℕ) (g : MClosed) (n : ℕ) :
    ∃ θ, Principal (F1 H x k c g n) θ := by
  obtain ⟨θ,sol⟩ := firstSolution (site := [102]) arg (by decide) (by decide) k c g
  refine ⟨_,principal_bind_fresh sol ?_ ?_⟩
  · intro mem
    rcases extended (site := [102]) arg k c g mem with a|a|a
    · simp at a
    · simp at a
    simp [fo] at a
  simp [y,support_foD,fo]

private theorem firstSites (arg : ModeArg "Fresh" H x) (k c : ℕ) (g : MClosed) (n : ℕ)
    {z : Name mkeys} (mem : z ∈ storeSupport (F1 H x k c g n)) :
    z.key.site = [7] ∨ z.key.site = [102] ∨ z.key.site = [1,102,1] ∨ z = fo [c] [15] 0 := by
  rw [F1,storeSupport_append,storeSupport_singleton,aFIn,y,support_foD,support_foD] at mem
  rcases mem with old|here|here
  · exact (extended arg k c g old).imp_right (Or.imp_right Or.inr)
  · rw [Set.mem_singleton_iff] at here
    subst z
    exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr here))

/-- The second read uses the same syntactic site as the first one.
The strictly later scope, not the site, makes it independent. -/
theorem freshLive (arg : ModeArg "Fresh" H x) (k c : ℕ) (g : MClosed) (n d : ℕ)
    (h : MClosed) (advance : c < d) (m : ℕ) :
    Solvable (F2 H x k c g n d h ++ [(bFIn k m,y d)]) := by
  obtain ⟨θ,sol⟩ := firstBound arg k c g n
  have kept : Solvable (F1 H x k c g n ++ [(color,color)]) :=
    ⟨_,_,θ,(principal_append_trivial sol color).1⟩
  have stage : Solvable (F2 H x k c g n d h) := by
    refine solvable_bind_fresh ?_ (by simp [support_inclM]) kept
    rw [storeSupport_append,storeSupport_color,Set.union_empty]
    intro mem
    rcases firstSites arg k c g n mem with a|a|a|a <;> simp at a
    omega
  refine solvable_bind_fresh ?_ (by simp [y,support_foD,fo]) stage
  rw [F2,ReadStore,storeSupport_append,storeSupport_append,storeSupport_color,Set.union_empty,
    storeSupport_singleton,y,support_foD,support_inclM,Set.union_empty]
  rintro (mem|mem)
  · rcases firstSites arg k c g n mem with a|a|a|a <;> simp at a
  simp [fo] at mem

theorem freshReturn (w : ReadOnlyDerivations.W)
    (arg : ModeArg "Fresh" H x) (k c : ℕ) (g : MClosed) (n d : ℕ)
    (h : MClosed) (advance : c < d) :
    Derive 2 w ⟨F2 H x k c g n d h,.value (y d),[frameBFAt k n],[]⟩ {pairOf g h} := by
  apply ReadOnlyDerivations.bindValue (solvable_of_append (freshLive arg k c g n d h advance 0))
  intro v _
  have live := freshLive arg k c g n d h advance v.scope
  change Derive 1 v.fresh ⟨F2 H x k c g n d h ++ [(bFIn k v.scope,y d)],
    .eval (.ret (tuple [sym "Pair",aFIn k n,bFIn k v.scope])),[],[]⟩ _
  apply finish
  · exact member (b := y c) live (by simp [F2,ReadStore,F1])
      (member live (by simp [F2,ReadStore,F1,F0]) (determines_incl live g))
  · exact member (b := y d) live (by simp)
      (member live (by simp [F2,ReadStore]) (determines_incl live h))

/-- The suffix depends only on the already bound first value and the
*new* rows. It may be installed under a different space assignment. -/
theorem firstReturn (arg : ModeArg "Fresh" H x) (held : rows w vs)
    (k c : ℕ) (g : MClosed) (beyond : c < w.scope) :
    Derive 8 w ⟨F0 H x k c g,.value (y c),[frameAFAt k],[]⟩ (rowOf vs g) := by
  obtain ⟨θ,sol⟩ := firstSolution (site := [102]) arg (by decide) (by decide) k c g
  apply ReadOnlyDerivations.bindValue (show Solvable (F0 H x k c g) from ⟨_,_,θ,sol.1⟩)
  intro v le
  apply ReadOnlyDerivations.start
  change Derive 6 v.fresh ⟨F1 H x k c g v.scope,.eval (.run (codeFAt k)),
    [frameBFAt k v.scope],[]⟩ _
  refine read (r := 2) (held.later (le.trans (.fresh _)))
    (firstBound arg k c g v.scope) ?_ (fun h => {pairOf g h}) ?_
  · intro ρ p
    exact code_of_call (mode := "Fresh") (sc := [k]) (site := [102]) (y := x)
      (by simp [F1,F0,ReadStore,callFIn,codeFAt]) p.1
  intro d above next _ _ h _
  exact freshReturn next arg k c g v.scope d h
    (lt_of_lt_of_le beyond ((le.trans (.fresh _)).1.trans above))

theorem fresh (arg : ModeArg "Fresh" H x) (held : rows w vs) :
    Derive 14 w ⟨H,.eval (.apply (useOf x)),[],[]⟩ (prodOf vs) := by
  apply ReadOnlyDerivations.call (solvable_of_append (live_callFIn arg 0))
  intro u le
  refine ⟨⟨freshE,by simp [ProgramHere,Pat],live_callFIn arg u.scope⟩,_,_,
    bagAt_freshOf readOperand u.scope H (useOf x) [] [],?_,deadFreshCallIn arg u.scope⟩
  apply ReadOnlyDerivations.start
  change Derive 12 u.fresh ⟨callFIn H x u.scope,.eval (.run (codeFAt u.scope)),
    [frameAFAt u.scope],[]⟩ _
  refine read (r := 8) (held.later (le.trans (.fresh _)))
    (principal_callIn (site := [102]) (by decide) arg u.scope) ?_ (rowOf vs) ?_
  · intro θ p
    exact code_of_call (mode := "Fresh") (sc := [u.scope]) (site := [102])
      (List.mem_append_right _ (List.mem_singleton_self _)) p.1
  intro c _ v le' later g _
  exact firstReturn arg (held.later ((le.trans (.fresh _)).trans le')) u.scope c g later

/-- Either kind of row gives a full derivation with its mode bound
in the pending branch. The binding is not dropped. -/
theorem selected (held : rows w vs) (s : ℕ) (p : Policy) :
    Derive 14 w (control s p) (p.bag vs) := by
  cases p with
  | share =>
    rw [Policy.bag,diagBag_eq]
    exact shared (.bound 0) held
  | fresh =>
    rw [Policy.bag,← prodOf_eq]
    exact fresh (.bound 0) held

theorem after_selection (held : rows w vs) (s : ℕ) (ps : List Policy) :
    SharedWorld.Outcomes D ProgramHere supply ⟨w,↑(ps.map (control s))⟩ =
      {(ps.map (Policy.bag vs)).sum} :=
  ReadOnlyDerivations.menu (D := D) (Q := ProgramHere) ps (Atlas.SelectorLiveMode.control s) (Policy.bag vs)
    fun p _ => ⟨14,selected held s p⟩

theorem execute (held : rows w vs) (ps : List Policy)
    (modes : w.spaces modesAddr = ((ps.map Policy.row : List _) : Multiset _)) :
    Derive 15 w ⟨[],.eval modeRead,[],[]⟩ (ps.map (Policy.bag vs)).sum := by
  apply ReadOnlyDerivations.query modesAddr ps Policy.row (Policy.bag vs) modes_addressed modes
  intro u le p _
  exact selected (held.later (le.trans (.fresh _))) u.scope p

/-- No operand assumption at the cut. In particular no data
read happens in this prefix, and all mode occurrences survive. -/
theorem reaches (ps : List Policy) (w : ReadOnlyDerivations.W)
    (modes : w.spaces modesAddr = ((ps.map Policy.row : List _) : Multiset _)) :
    Runs D ProgramHere supply ⟨w,{⟨[],.eval modeRead,[],[]⟩}⟩
      ⟨w.fresh,↑(ps.map (Atlas.SelectorLiveMode.control w.scope))⟩ := by
  have move := Move.query (D := D) (P := ProgramHere) (supply := supply) w [] spModes (mAt 0)
    (.apply (useOf (mAt 0))) [] [] modesAddr modes_addressed
  rw [modes,Multiset.map_coe,List.map_map] at move
  exact .single (Step.of_eq rfl (add_zero _).symm live_nil move)

theorem outcomes (held : rows w vs) (ps : List Policy)
    (modes : w.spaces modesAddr = ((ps.map Policy.row : List _) : Multiset _)) :
    SharedWorld.Outcomes D ProgramHere supply ⟨w,{⟨[],.eval modeRead,[],[]⟩}⟩ =
      {(ps.map (Policy.bag vs)).sum} :=
  (execute held ps modes).outcomes

/-- A world witnessing that the two read hypotheses can be supplied
independently, even for empty tables and repeated occurrences. -/
noncomputable def instanceAt (n : ℕ) (ps : List Policy) (xs : List MClosed) :
    ReadOnlyDerivations.W :=
  ⟨n,0,setSpace (setSpace (fun _ => 0) seenAddr ↑(xs.map rowOfClosed))
    modesAddr ↑(ps.map Policy.row)⟩

theorem at_rows (n : ℕ) (ps : List Policy) (xs : List MClosed) :
    rows (instanceAt n ps xs) xs := by
  have diff : seenAddr ≠ modesAddr := by
    suffices ∀ i j, i ≠ j → csym i ≠ csym j from this "seen" "modes" (by decide)
    intro i j ne e
    unfold csym at e
    cases e
    exact ne rfl
  simp only [rows,instanceAt,setSpace_other _ _ diff,setSpace_same]

theorem at_modes (n : ℕ) (ps : List Policy) (xs : List MClosed) :
    (instanceAt n ps xs).spaces modesAddr = ↑(ps.map Policy.row) :=
  setSpace_same ..

noncomputable def resume (s : ℕ) (ps : List Policy) (w : ReadOnlyDerivations.W) :=
  SharedWorld.Outcomes D ProgramHere supply ⟨w,↑(ps.map (Atlas.SelectorLiveMode.control s))⟩

noncomputable def restart (w : ReadOnlyDerivations.W) :=
  SharedWorld.Outcomes D ProgramHere supply ⟨w,{⟨[],.eval modeRead,[],[]⟩}⟩

/-- At the same new world, restarting can turn a diagonal into a
square. Keeping the old mode does not freeze the old data. -/
theorem edit (a b : MClosed) :
    let old := instanceAt 0 [.share] [a]
    let now := instanceAt 1 [.fresh] [a,b]
    resume 0 [.share] now ≠ restart now ∧ resume 0 [.share] now ≠ restart old := by
  dsimp only [resume,restart]
  rw [after_selection (at_rows 1 [.fresh] [a,b]),
    outcomes (at_rows 1 [.fresh] [a,b]) _ (at_modes ..),
    outcomes (at_rows 0 [.share] [a]) _ (at_modes ..)]
  constructor <;> intro eq <;>
    have h := congrArg Multiset.card (Set.singleton_eq_singleton_iff.mp eq) <;>
    simp [Policy.bag,diagBag,prodBag,rowBag] at h

end Mettapedia.Languages.MeTTa.PrimeComparisons.LivePolicyOperand
