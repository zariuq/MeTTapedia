import Mettapedia.Languages.Megalodon.KernelExactAdmission

/-! Terminating evaluations of the indexed Megalodon definition-reachability guard.
The judgment below gives the named, binary, seen and entry helpers their own
configurations. For the set-union helper we compose its dispatch row with
each possible return from `ns.union.ne`. -/

namespace Mettapedia.Languages.Megalodon.IndexedReachabilityGuard

open RuleModuleBindings RuleModuleLazyConv RuleModuleHoleSoundness KernelExactAdmission

inductive Has : NameSet → Name → MBool → Prop
  | nil : Has .nil n .f
  | here : Has (.node b l r) .nil b
  | left : Has l n v → Has (.node b l r) (.o n) v
  | right : Has r n v → Has (.node b l r) (.i n) v

inductive Single : Name → NameSet → Prop
  | nil : Single .nil (.node .t .nil .nil)
  | left : Single n s → Single (.o n) (.node .f s .nil)
  | right : Single n s → Single (.i n) (.node .f .nil s)

inductive Union : NameSet → NameSet → NameSet → Prop
  | same : NsEq a b .t → Union a b a
  | leftNil : NsEq .nil b .f → Union .nil b b
  | rightNil : NsEq (.node v l r) .nil .f → Union (.node v l r) .nil (.node v l r)
  | node : NsEq (.node v l r) (.node w l' r') .f →
      BoolOr v w u → Union l l' a → Union r r' b →
      Union (.node v l r) (.node w l' r') (.node u a b)

private def flag (b : Bool) : MBool := if b then .t else .f

private theorem has_value (h : Has s n v) : v = flag (nsHasFn s n) := by
  induction h with
  | nil => rfl
  | @here b => cases b <;> rfl
  | left _ ih | right _ ih => simpa only [nsHasFn] using ih

private theorem single_value (h : Single n s) : s = nsSingleFn n := by
  induction h with
  | nil => rfl
  | left _ ih | right _ ih => simp [nsSingleFn, ih]

private theorem union_self (s : NameSet) : nsUnionFn s s = s := by
  induction s with
  | nil => rfl
  | node v l r hl hr => cases v <;> simp [nsUnionFn, hl, hr]

private theorem union_value (h : Union a b s) : s = nsUnionFn a b := by
  induction h with
  | @same a b eq =>
    by_cases h : a = b
    · subst b; exact (union_self a).symm
    · simpa [h] using nsEq_iff.mp eq
  | leftNil _ => rfl
  | rightNil _ => rfl
  | @node v l r w _ _ u _ _ eq bits _ _ hl hr =>
    cases v <;> cases w <;> cases bits <;> simp [nsUnionFn, hl, hr]

inductive Result
  | hit
  | miss (seen : NameSet)

inductive Query
  | go (seen : NameSet) (term : Tm)
  | bin (left : Result) (right : Tm)
  | named (seen : NameSet) (name : Name) (equal : MBool)
  | seen (prior : NameSet) (name : Name) (visited : MBool)
  | entry (seen : NameSet) (value : TermEntry)

inductive Eval (tt : TermTrie) (target : Name) : Query → Result → Prop
  | db : Eval tt target (.go s (.db i)) (.miss s)
  | prim : Eval tt target (.go s (.prim i)) (.miss s)
  | named : NameEq target m eq → Eval tt target (.named s m eq) r →
      Eval tt target (.go s (.named m)) r
  | app : Eval tt target (.go s f) r₁ → Eval tt target (.bin r₁ x) r →
      Eval tt target (.go s (.app f x)) r
  | lam : Eval tt target (.go s b) r → Eval tt target (.go s (.lam a b)) r
  | imp : Eval tt target (.go s p) r₁ → Eval tt target (.bin r₁ q) r →
      Eval tt target (.go s (.imp p q)) r
  | all : Eval tt target (.go s b) r → Eval tt target (.go s (.all a b)) r
  | typeApp : Eval tt target (.go s f) r → Eval tt target (.go s (.typeApp f a)) r
  | typeLam : Eval tt target (.go s b) r → Eval tt target (.go s (.typeLam b)) r
  | typeAll : Eval tt target (.go s b) r → Eval tt target (.go s (.typeAll b)) r
  | binHit : Eval tt target (.bin .hit x) .hit
  | binMiss : Eval tt target (.go s x) r → Eval tt target (.bin (.miss s) x) r
  | equal : Eval tt target (.named s m .t) .hit
  | unequal : Has s m vis → Eval tt target (.seen s m vis) r →
      Eval tt target (.named s m .f) r
  | visited : Eval tt target (.seen s m .t) (.miss s)
  | enter : Single m ms → Union s ms s₁ → TtGet tt m e → Eval tt target (.entry s₁ e) r →
      Eval tt target (.seen s m .f) r
  | absent : Eval tt target (.entry s .absent) (.miss s)
  | param : Eval tt target (.entry s (.param a)) (.miss s)
  | defn : Eval tt target (.go s b) r → Eval tt target (.entry s (.defn a b)) r

inductive ReachBool : Result → MBool → Prop
  | hit : ReachBool .hit .t
  | miss : ReachBool (.miss s) .f

/-- The wrapper starts the walk with `ns.nil` and applies `reach.bool`. -/
inductive Checks (tt : TermTrie) (target : Name) (body : Tm) : MBool → Prop
  | root : Eval tt target (.go .nil body) r → ReachBool r v → Checks tt target body v

private def Member (s : NameSet) (n : Name) := nsHasFn s n = true
private def Covers (s : NameSet) (body : Tm) := ∀ n, tmMentions n body = true → Member s n

private structure Delta (tt : TermTrie) (target : Name) (before after : NameSet) : Prop where
  grows : ∀ n, Member before n → Member after n
  fresh : ∀ n, Member after n → ¬ Member before n →
    n ≠ target ∧ ∀ k, DefDepends tt k n → Member after k

private theorem Delta.refl (tt : TermTrie) (t : Name) (s : NameSet) : Delta tt t s s :=
  ⟨fun _ h => h, fun _ h no => (no h).elim⟩

private theorem Delta.trans (p : Delta tt t a b) (q : Delta tt t b c) : Delta tt t a c := by
  refine ⟨fun n h => q.grows n (p.grows n h), ?_⟩
  intro n hc ha
  by_cases hb : Member b n
  · obtain ⟨hne, deps⟩ := p.fresh n hb ha
    exact ⟨hne, fun k dep => q.grows k (deps k dep)⟩
  · exact q.fresh n hc hb

private abbrev GoPost (tt : TermTrie) (t : Name) (s f : NameSet) (m : Tm) :=
  Delta tt t s f ∧ Covers f m

private def Post (tt : TermTrie) (t : Name) (q : Query) (f : NameSet) : Prop :=
  match q with
  | .go s m => GoPost tt t s f m
  | .bin .hit _ => False
  | .bin (.miss s) m => GoPost tt t s f m
  | .named s n eq => eq = (if t = n then .t else .f) → Delta tt t s f ∧ Member f n
  | .seen s n vis => n ≠ t → vis = flag (nsHasFn s n) → Delta tt t s f ∧ Member f n
  | .entry s e => Delta tt t s f ∧ ∀ a b, e = .defn a b → Covers f b

private theorem members_insert (s : NameSet) (m n : Name) :
    Member (nsUnionFn s (nsSingleFn m)) n ↔ Member s n ∨ n = m := by
  simp [Member, nsHasFn_union, nsHasFn_single]

private theorem after_entry {tt : TermTrie} {t m : Name} {s f : NameSet}
    (hne : m ≠ t) (walk : Delta tt t (nsUnionFn s (nsSingleFn m)) f)
    (bodies : ∀ a b, ttGetFn tt m = .defn a b → Covers f b) :
    Delta tt t s f ∧ Member f m := by
  have inserted : Member f m := walk.grows _ ((members_insert s m m).2 (Or.inr rfl))
  refine ⟨⟨fun n h => walk.grows n ((members_insert s m n).2 (.inl h)), ?_⟩, inserted⟩
  intro n hn old
  by_cases hm : n = m
  · subst n
    exact ⟨hne, fun k ⟨a,b,lookup,mentioned⟩ => bodies a b lookup k mentioned⟩
  · exact walk.fresh n hn (fun h => ((members_insert s m n).1 h).elim old hm)

private theorem pair_post {tt : TermTrie} {t : Name} {s f : NameSet} {a b m : Tm}
    (shape : ∀ k, tmMentions k m = (tmMentions k a || tmMentions k b))
    {r : Result} (left : ∀ mid, r = .miss mid → GoPost tt t s mid a)
    (right : Post tt t (.bin r b) f) : GoPost tt t s f m := by
  cases r with
  | hit => exact False.elim right
  | miss mid =>
    obtain ⟨dl, cl⟩ := left mid rfl
    obtain ⟨dr, cr⟩ := right
    refine ⟨dl.trans dr, fun k h => ?_⟩
    rw [shape k, Bool.or_eq_true] at h
    exact h.elim (fun h => dr.grows k (cl k h)) (cr k)

private theorem eval_post (h : Eval tt t q r) : ∀ f, r = .miss f → Post tt t q f := by
  induction h with
  | db | prim => rintro f ⟨⟩; exact ⟨.refl .., by simp [Covers, tmMentions]⟩
  | @named m eq s r he _ ih =>
    intro f miss
    obtain ⟨d,mem⟩ := ih f miss (nameEq_iff.mp he)
    refine ⟨d, fun k h => ?_⟩
    have same : m = k := by simpa [tmMentions] using h
    exact same ▸ mem
  | app _ _ left right | imp _ _ left right =>
    intro f miss
    exact pair_post (fun _ => rfl) left (right f miss)
  | lam _ ih | all _ ih | typeApp _ ih | typeLam _ ih | typeAll _ ih =>
    intro f miss
    exact ih f miss
  | binHit | equal => intro f h; cases h
  | binMiss _ ih => exact ih
  | @unequal s m vis r mem _ ih =>
    intro f miss eq
    have ne : m ≠ t := by rintro rfl; simp at eq
    exact ih f miss ne (has_value mem)
  | @visited s m =>
    rintro f ⟨⟩ ne vis
    refine ⟨.refl .., ?_⟩
    by_cases h : nsHasFn s m = true
    · exact h
    · simp [flag, h] at vis
  | enter single union get _ ih =>
    intro f miss ne vis
    obtain ⟨d, bs⟩ := ih f miss
    rw [single_value single] at union
    rw [union_value union] at d
    exact after_entry ne d (fun a b look => bs a b ((ttGet_iff.mp get).trans look))
  | absent | param => rintro f ⟨⟩; exact ⟨.refl .., by simp⟩
  | defn _ ih =>
    intro f miss
    obtain ⟨d,cover⟩ := ih f miss
    exact ⟨d, by rintro _ _ ⟨⟩; exact cover⟩

/-- A terminating negative return excludes every finite path of definition
unfoldings from a name mentioned by the submitted term to the target. -/
theorem negative_excludes_reach (check : Checks tt target body .f) :
    ¬ DefReachesTm tt target body := by
  obtain ⟨walk, value⟩ := check
  cases value with
  | @miss final =>
    obtain ⟨d,covered⟩ := eval_post walk final rfl
    intro ⟨name, mentioned, path⟩
    have excludes (n : Name) (h : Relation.ReflTransGen (DefDepends tt) target n) :
        ¬ Member final n := by
      induction h with
      | refl =>
        intro mem
        exact (d.fresh _ mem (by simp [Member,nsHasFn])).1 rfl
      | tail _ edge ih =>
        intro mem
        exact ih ((d.fresh _ mem (by simp [Member,nsHasFn])).2 _ edge)
    exact excludes name path (covered name mentioned)


/-- Applying a negatively checked guard preserves the acyclicity of a previously
acyclic environment when the parameter is realized. -/
theorem checked_realization_acyclic {tt : TermTrie} {n : Name} {b : Tm}
    (acyclic : DefAcyclic tt) (check : Checks tt n b .f) (a : Tp) (rk : UNat) :
    DefAcyclic (ttPutFn tt n (.defn a b) rk) :=
  defAcyclic_realize acyclic (negative_excludes_reach check)

/-- A positive return carries an actual finite path of name dependencies.
Unlike the miss proof, this direction does not require an invariant about the final set. -/
private def HitPost (tt : TermTrie) (t : Name) : Query → Prop
  | .go _ m | .bin (.miss _) m => DefReachesTm tt t m
  | .bin .hit _ => True
  | .named _ n eq => eq = (if t = n then .t else .f) → Relation.ReflTransGen (DefDepends tt) t n
  | .seen _ n _ => Relation.ReflTransGen (DefDepends tt) t n
  | .entry _ e => ∃ a b, e = .defn a b ∧ DefReachesTm tt t b

private theorem pair_hit {tt : TermTrie} {t : Name} {a b m : Tm}
    (shape : ∀ k, tmMentions k m = (tmMentions k a || tmMentions k b)) {r : Result}
    (left : r = .hit → DefReachesTm tt t a) (right : HitPost tt t (.bin r b)) :
    DefReachesTm tt t m := by
  cases r with
  | hit =>
    obtain ⟨k,occ,path⟩ := left rfl
    exact ⟨k, by simp [shape k, occ], path⟩
  | miss _ =>
    obtain ⟨k,occ,path⟩ := right
    exact ⟨k, by simp [shape k, occ], path⟩

private theorem eval_hit (e : Eval tt t q r) : r = .hit → HitPost tt t q := by
  induction e with
  | db | prim | visited | absent | param => intro h; cases h
  | @named m _ _ _ eq _ ih =>
    intro h
    exact ⟨m, by simp [tmMentions], ih h (nameEq_iff.mp eq)⟩
  | app _ _ left right | imp _ _ left right =>
    intro h
    exact pair_hit (fun _ => rfl) left (right h)
  | lam _ ih | all _ ih | typeApp _ ih | typeLam _ ih | typeAll _ ih | binMiss _ ih =>
    exact ih
  | binHit => exact fun _ => trivial
  | @equal _ m =>
    intro _ eq
    by_cases same : t = m
    · subst m; exact .refl
    · simp [same] at eq
  | unequal _ _ ih => exact fun h _ => ih h
  | enter _ _ lookup _ ih =>
    intro h
    obtain ⟨a,b,he,k,occ,path⟩ := ih h
    exact path.tail ⟨a, b, (ttGet_iff.mp lookup).symm.trans he, occ⟩
  | defn _ ih => exact fun h => ⟨_,_,rfl,ih h⟩

theorem positive_has_path (check : Checks tt target body .t) : DefReachesTm tt target body := by
  obtain ⟨walk, value⟩ := check
  cases value
  exact eval_hit walk rfl

theorem terminating_verdict (check : Checks tt target body result) :
    result = .t ↔ DefReachesTm tt target body := by
  cases result with
  | t => exact ⟨fun _ => positive_has_path check, fun _ => rfl⟩
  | f => exact ⟨nofun, fun path => (negative_excludes_reach check path).elim⟩

/-! Concrete derivations through shared definitions and binders. -/

private theorem has_eval (s : NameSet) (m : Name) : Has s m (flag (nsHasFn s m)) := by
  induction s generalizing m with
  | nil => exact .nil
  | node v l r hl hr =>
    cases m with
    | nil => cases v <;> exact .here
    | o n => simpa only [nsHasFn] using (Has.left (b := v) (r := r) (hl n))
    | i n => simpa only [nsHasFn] using (Has.right (b := v) (l := l) (hr n))

private theorem single_eval (m : Name) : Single m (nsSingleFn m) := by
  induction m with
  | nil => exact .nil
  | o n h => exact .left h
  | i n h => exact .right h

private theorem union_eval (a b : NameSet) : Union a b (nsUnionFn a b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .same .nn
    | node _ _ _ => exact .leftNil .nc
  | node v l r hl hr =>
    cases b with
    | nil => exact .rightNil .cn
    | node w l' r' =>
      by_cases eq : NameSet.node v l r = .node w l' r'
      · rw [← eq, union_self]
        exact .same (nsEq_iff.mpr (by simp))
      · apply Union.node (nsEq_iff.mpr (by simp [eq])) _ (hl l') (hr r')
        cases v <;> cases w <;> first | exact .t | exact .f

private theorem first_visit {tt : TermTrie} {target m : Name} {s : NameSet} {r : Result}
    (different : target ≠ m) (unseen : nsHasFn s m = false)
    (entry : Eval tt target (.entry (nsUnionFn s (nsSingleFn m)) (ttGetFn tt m)) r) :
    Eval tt target (.go s (.named m)) r :=
  .named (nameEq_iff.mpr (by simp [different]))
    (.unequal (by simpa [unseen, flag] using has_eval s m)
      (.enter (single_eval m) (union_eval s _) (ttGet_iff.mpr rfl) entry))

theorem target_before_seen (tt : TermTrie) (t : Name) (s : NameSet) :
    Eval tt t (.go s (.named t)) .hit :=
  .named (nameEq_iff.mpr (by simp)) .equal

private abbrev leaf : Name := .i .nil
private abbrev unrelated : Name := .o .nil
private abbrev aliases : TermTrie := .node (.defn .prop (.named leaf)) .z .nil .nil
private abbrev sharedBody : Tm := .imp (.named .nil) (.lam .prop (.named .nil))
private abbrev seenRoot := nsUnionFn .nil (nsSingleFn .nil)
private abbrev seenBoth := nsUnionFn seenRoot (nsSingleFn leaf)

/-- Two branches refer to the same definition. The first visits it and its
absent leaf, and the second reuses the accumulated set under a binder. -/
theorem shared_miss_walk : Eval aliases unrelated (.go .nil sharedBody) (.miss seenBoth) := by
  apply Eval.imp (r₁ := .miss seenBoth)
  · apply first_visit (by decide) rfl
    apply Eval.defn
    exact first_visit (by decide) rfl Eval.absent
  · apply Eval.binMiss
    apply Eval.lam
    apply Eval.named (nameEq_iff.mpr (by decide : MBool.f = _))
    apply Eval.unequal (by exact has_eval seenBoth .nil)
    exact Eval.visited

theorem shared_miss_control : Checks aliases unrelated sharedBody .f :=
  .root shared_miss_walk .miss

/-- The same acyclic trie hits its named leaf during the left branch; the
continuation short-circuits the sibling. -/
theorem transitive_hit_control : Checks aliases leaf sharedBody .t := by
  apply Checks.root (r := .hit) _ .hit
  apply Eval.imp (r₁ := .hit) _ Eval.binHit
  apply first_visit (by decide) rfl
  exact Eval.defn (target_before_seen _ _ _)

end Mettapedia.Languages.Megalodon.IndexedReachabilityGuard
