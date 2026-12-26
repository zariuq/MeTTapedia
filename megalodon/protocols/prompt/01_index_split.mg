(** ============================================================================
   Prompt index split - Module 1
   An agent sends a long prompt on every turn to a provider whose cache reuses
   only an unchanged prefix of the messages: whatever follows the first
   changed message is processed again at full price. The prompt carries a
   transcript of the steps since the window start, in chunks of c steps (a
   chunk appears once complete and never changes afterwards), and an index of
   the task's requests, in chunks of c requests: index chunk i holds the
   requests at the positions q with i c <= q < (i+1) c, positions following
   the order of arrival.

   The rule: p is the position of the request named by the first input step
   of the window that names a listed request, or the number N of requests
   when no step does, and k = floor(p/c). The k index chunks whose requests
   all arrived before the window began precede the transcript; the others
   follow it:
     handoff, index chunks 0..k-1, transcript chunks 0..m-1,
     index chunks k..n-1, current data.
   While the window start stays, steps are appended (a transcript chunk
   completes), a request arrives at the end of the index together with its
   input step, or an entry of the index changes in place (a request's status
   or note). Then
     - p and k stay as they are;
     - the messages at positions 0..k+m keep their contents when the changed
       request lies at or after position k c, as an arriving one always does;
     - a completed transcript chunk sends 1 + (n - k) + (current data)
       messages again.
   The earlier layout put the whole index after the transcript. A completed
   transcript chunk then took the place of index chunk 0, and all n index
   chunks were sent again: 1 + n + (current data) messages, k more.
   Every window has its p, every position its chunk, and every layout a
   message sequence that meets it, so none of this holds vacuously.
   Out of scope: an index that drops a request (one closed) or inserts one
   (a closed request taking the focus) moves every later position, in either
   layout; the guarantees above assume neither happens below position k c.

   Target: an agent context renderer's placement of the request index
   (task:window-first-request, task:settled-index-count,
   task:history-with-index, task:place-window); the rule is transcribed from
   that code.
   Checked natively by CeTTa's Megalodon kernel against the standard Egal
   preamble. Zero document axioms. Zero admitted. Zero aby.
   ============================================================================ *)

Section PromptIndexSplit.

Prefix - 358 := minus_SNo.
Infix + 360 right := add_SNo.
Infix * 355 right := mul_SNo.

(** ---- Natural numbers ----------------------------------------------------- *)

Theorem nat_ordinal : forall n :e omega, ordinal n.
let n. assume Hn.
exact nat_p_ordinal n (omega_nat_p n Hn).
Qed.

Theorem nat_In_omega : forall n :e omega, forall m :e n, m :e omega.
let n. assume Hn. let m. assume Hm.
exact nat_p_omega m (nat_p_trans n (omega_nat_p n Hn) m Hm).
Qed.

Theorem nat_0_Le : forall n :e omega, 0 <= n.
let n. assume Hn.
exact ordinal_Subq_SNoLe 0 n ordinal_Empty (nat_ordinal n Hn) (Subq_Empty n).
Qed.

Theorem ordsucc_eq_add_1 : forall n :e omega, ordsucc n = n + 1.
let n. assume Hn.
rewrite add_SNo_com n 1 (omega_SNo n Hn) SNo_1.
exact ordinal_ordsucc_SNo_eq n (nat_ordinal n Hn).
Qed.

Theorem nat_In_Lt : forall n :e omega, forall m :e n, m < n.
let n. assume Hn. let m. assume Hm.
exact ordinal_In_SNoLt n (nat_ordinal n Hn) m Hm.
Qed.

Theorem nat_Lt_In : forall m n :e omega, m < n -> m :e n.
let m. assume Hm. let n. assume Hn. assume Hlt.
exact ordinal_SNoLt_In m n (nat_ordinal m Hm) (nat_ordinal n Hn) Hlt.
Qed.

Theorem nat_succ_Le : forall j :e omega, forall i :e j, i + 1 <= j.
let j. assume Hj. let i. assume Hi.
claim Hio : i :e omega. { exact nat_In_omega j Hj i Hi. }
rewrite <- ordsucc_eq_add_1 i Hio.
apply ordinal_Subq_SNoLe (ordsucc i) j (ordinal_ordsucc i (nat_ordinal i Hio)) (nat_ordinal j Hj).
exact ordinal_ordsucc_In_Subq j (nat_ordinal j Hj) i Hi.
Qed.

Theorem nat_Le_add : forall x y :e omega, x <= x + y.
let x. assume Hx. let y. assume Hy.
rewrite <- add_SNo_0R x (omega_SNo x Hx) at 1.
exact add_SNo_Le2 x 0 y (omega_SNo x Hx) SNo_0 (omega_SNo y Hy) (nat_0_Le y Hy).
Qed.

Theorem mul_right_Le : forall c :e omega, forall x y, SNo x -> SNo y -> x <= y -> x * c <= y * c.
let c. assume Hc. let x y. assume Hx Hy Hxy.
claim HcS : SNo c. { exact omega_SNo c Hc. }
rewrite mul_SNo_com x c Hx HcS.
rewrite mul_SNo_com y c Hy HcS.
exact nonneg_mul_SNo_Le c x y HcS (nat_0_Le c Hc) Hx Hy Hxy.
Qed.

(** A position below a + b lies below a, or is a + j for some j below b. *)
Theorem omega_add_split : forall a b :e omega, forall t :e a + b, t :e a \/ exists j :e b, t = a + j.
let a. assume Ha. let b. assume Hb.
claim Haord : ordinal a. { exact nat_ordinal a Ha. }
apply nat_ind (fun b => forall t :e a + b, t :e a \/ exists j :e b, t = a + j).
- let t. assume Ht.
  apply orIL.
  rewrite <- add_SNo_0R a (omega_SNo a Ha).
  exact Ht.
- let b0. assume Hb0 IH. let t. assume Ht.
  claim Hsucc : a + ordsucc b0 = ordsucc (a + b0).
  { exact add_SNo_ordinal_SR a Haord b0 (nat_p_ordinal b0 Hb0). }
  claim Ht2 : t :e ordsucc (a + b0). { rewrite <- Hsucc. exact Ht. }
  apply ordsuccE (a + b0) t Ht2.
  + assume H1 : t :e a + b0.
    apply IH t H1.
    * assume H2 : t :e a. apply orIL. exact H2.
    * assume H2 : exists j :e b0, t = a + j.
      apply H2. let j. assume Hj. apply Hj. assume Hjb Hjt.
      apply orIR. witness j. apply andI.
      { exact ordsuccI1 b0 j Hjb. }
      { exact Hjt. }
  + assume H1 : t = a + b0.
    apply orIR. witness b0. apply andI.
    * exact ordsuccI2 b0.
    * exact H1.
- exact omega_nat_p b Hb.
Qed.

(** ---- Chunks of c ---------------------------------------------------------- *)

(** Chunk i holds the positions q with i c <= q < (i+1) c. The split k is
    the chunk of p, that is k = floor(p/c). *)
Definition InChunk : set -> set -> set -> prop :=
  fun c q i => i * c <= q /\ q < (i + 1) * c.

(** No chunk below k holds a position at or after k c. *)
Theorem chunk_below_split_excludes : forall c q k :e omega, k * c <= q -> forall i :e k, ~ InChunk c q i.
let c. assume Hc. let q. assume Hq. let k. assume Hk. assume Hkq. let i. assume Hi.
assume HIn : InChunk c q i.
apply HIn. assume Hlo Hhi.
claim Hio : i :e omega. { exact nat_In_omega k Hk i Hi. }
claim HcS : SNo c. { exact omega_SNo c Hc. }
claim HqS : SNo q. { exact omega_SNo q Hq. }
claim HkS : SNo k. { exact omega_SNo k Hk. }
claim Hi1S : SNo (i + 1). { exact SNo_add_SNo i 1 (omega_SNo i Hio) SNo_1. }
claim Hle : (i + 1) * c <= k * c.
{ exact mul_right_Le c Hc (i + 1) k Hi1S HkS (nat_succ_Le k Hk i Hi). }
claim Hlt : q < k * c.
{ exact SNoLtLe_tra q ((i + 1) * c) (k * c) HqS (SNo_mul_SNo (i + 1) c Hi1S HcS) (SNo_mul_SNo k c HkS HcS) Hhi Hle. }
exact SNoLt_irref q (SNoLtLe_tra q (k * c) q HqS (SNo_mul_SNo k c HkS HcS) HqS Hlt Hkq).
Qed.

Theorem chunk_unique : forall c q i j :e omega, InChunk c q i -> InChunk c q j -> i = j.
let c. assume Hc. let q. assume Hq. let i. assume Hi. let j. assume Hj. assume HIi HIj.
apply ordinal_trichotomy_or_impred i j (nat_ordinal i Hi) (nat_ordinal j Hj).
- assume Hij : i :e j. apply FalseE.
  apply HIj. assume Hjlo Hjhi.
  exact chunk_below_split_excludes c Hc q Hq j Hj Hjlo i Hij HIi.
- assume Heq : i = j. exact Heq.
- assume Hji : j :e i. apply FalseE.
  apply HIi. assume Hilo Hihi.
  exact chunk_below_split_excludes c Hc q Hq i Hi Hilo j Hji HIj.
Qed.

(** With c >= 1, every position lies in a chunk: floor(p/c) exists. *)
Theorem chunk_exists : forall c :e omega, 0 :e c -> forall q :e omega, exists i :e omega, InChunk c q i.
let c. assume Hc Hc0. let q. assume Hq.
claim HcS : SNo c. { exact omega_SNo c Hc. }
claim Hcpos : 0 < c. { exact nat_In_Lt c Hc 0 Hc0. }
claim H1o : 1 :e omega. { exact nat_p_omega 1 nat_1. }
apply nat_ind (fun q => exists i :e omega, InChunk c q i).
- prove exists i :e omega, InChunk c 0 i.
  witness 0. apply andI.
  + exact nat_p_omega 0 nat_0.
  + prove 0 * c <= 0 /\ 0 < (0 + 1) * c.
    apply andI.
    * rewrite mul_SNo_zeroL c HcS. exact SNoLe_ref 0.
    * rewrite add_SNo_0L 1 SNo_1. rewrite mul_SNo_oneL c HcS. exact Hcpos.
- let q0. assume Hq0. assume IH : exists i :e omega, InChunk c q0 i.
  prove exists i :e omega, InChunk c (ordsucc q0) i.
  claim Hq0o : q0 :e omega. { exact nat_p_omega q0 Hq0. }
  claim Hq0S : SNo q0. { exact omega_SNo q0 Hq0o. }
  claim Hq1S : SNo (q0 + 1). { exact SNo_add_SNo q0 1 Hq0S SNo_1. }
  apply IH. let i. assume Hi. apply Hi. assume Hio HIn. apply HIn. assume Hlo Hhi.
  claim HiS : SNo i. { exact omega_SNo i Hio. }
  claim Hi1o : i + 1 :e omega. { exact add_SNo_In_omega i Hio 1 H1o. }
  claim Hi1S : SNo (i + 1). { exact omega_SNo (i + 1) Hi1o. }
  claim Hhio : (i + 1) * c :e omega. { exact mul_SNo_In_omega (i + 1) Hi1o c Hc. }
  claim HhiS : SNo ((i + 1) * c). { exact omega_SNo ((i + 1) * c) Hhio. }
  claim Hstep : q0 + 1 <= (i + 1) * c.
  { exact nat_succ_Le ((i + 1) * c) Hhio q0 (nat_Lt_In q0 Hq0o ((i + 1) * c) Hhio Hhi). }
  rewrite ordsucc_eq_add_1 q0 Hq0o.
  apply SNoLeE (q0 + 1) ((i + 1) * c) Hq1S HhiS Hstep.
  + assume Hlt : q0 + 1 < (i + 1) * c.
    witness i. apply andI.
    * exact Hio.
    * prove i * c <= q0 + 1 /\ q0 + 1 < (i + 1) * c.
      apply andI.
      { exact SNoLe_tra (i * c) q0 (q0 + 1) (SNo_mul_SNo i c HiS HcS) Hq0S Hq1S Hlo (nat_Le_add q0 Hq0o 1 H1o). }
      { exact Hlt. }
  + assume Heq : q0 + 1 = (i + 1) * c.
    witness (i + 1). apply andI.
    * exact Hi1o.
    * prove (i + 1) * c <= q0 + 1 /\ q0 + 1 < ((i + 1) + 1) * c.
      apply andI.
      { rewrite Heq. exact SNoLe_ref ((i + 1) * c). }
      { rewrite mul_SNo_distrR (i + 1) 1 c Hi1S SNo_1 HcS.
        rewrite mul_SNo_oneL c HcS.
        rewrite Heq.
        rewrite <- add_SNo_0R ((i + 1) * c) HhiS at 1.
        exact add_SNo_Lt2 ((i + 1) * c) 0 c HhiS SNo_0 HcS Hcpos. }
- exact omega_nat_p q Hq.
Qed.

(** The split stays within the index: when the n index chunks hold the N
    requests (N <= n c) and p <= N, the k settled chunks are among them. *)
Theorem split_within_index : forall c p N n k :e omega, 0 :e c ->
  InChunk c p k -> p <= N -> N <= n * c -> k c= n.
let c. assume Hc. let p. assume Hp. let N. assume HN. let n. assume Hn. let k. assume Hk.
assume Hc0 Hch HpN HNn.
apply Hch. assume Hlo Hhi.
claim HcS : SNo c. { exact omega_SNo c Hc. }
claim HkS : SNo k. { exact omega_SNo k Hk. }
claim HnS : SNo n. { exact omega_SNo n Hn. }
claim HpS : SNo p. { exact omega_SNo p Hp. }
claim HNS : SNo N. { exact omega_SNo N HN. }
claim HkcS : SNo (k * c). { exact SNo_mul_SNo k c HkS HcS. }
claim HncS : SNo (n * c). { exact SNo_mul_SNo n c HnS HcS. }
claim Hn1S : SNo (n + 1). { exact SNo_add_SNo n 1 HnS SNo_1. }
claim Hn1cS : SNo ((n + 1) * c). { exact SNo_mul_SNo (n + 1) c Hn1S HcS. }
claim Hkn : k * c <= n * c.
{ exact SNoLe_tra (k * c) p (n * c) HkcS HpS HncS Hlo (SNoLe_tra p N (n * c) HpS HNS HncS HpN HNn). }
apply ordinal_In_Or_Subq n k (nat_ordinal n Hn) (nat_ordinal k Hk).
- assume Hnk : n :e k. apply FalseE.
  claim H1 : (n + 1) * c <= k * c. { exact mul_right_Le c Hc (n + 1) k Hn1S HkS (nat_succ_Le k Hk n Hnk). }
  claim H2 : n * c < (n + 1) * c.
  { rewrite mul_SNo_distrR n 1 c HnS SNo_1 HcS. rewrite mul_SNo_oneL c HcS.
    rewrite <- add_SNo_0R (n * c) HncS at 1.
    exact add_SNo_Lt2 (n * c) 0 c HncS SNo_0 HcS (nat_In_Lt c Hc 0 Hc0). }
  exact SNoLt_irref (n * c) (SNoLtLe_tra (n * c) ((n + 1) * c) (n * c) HncS Hn1cS HncS H2
        (SNoLe_tra ((n + 1) * c) (k * c) (n * c) Hn1cS HkcS HncS H1 Hkn)).
- assume H : k c= n. exact H.
Qed.

(** ---- The split position --------------------------------------------------- *)

(** Requests at positions a :e N carry the ids R a. Step s of the window is an
    input step when Inp s, and then names the request id Nm s. *)
Definition Listed : set -> (set -> set) -> set -> prop :=
  fun N R x => exists a :e N, R a = x.

(** The position of id x: the first position that carries it. *)
Definition PositionOf : set -> (set -> set) -> set -> set -> prop :=
  fun N R x a => a :e N /\ R a = x /\ (forall b :e a, R b <> x).

Definition NamesListed : set -> (set -> set) -> (set -> prop) -> (set -> set) -> set -> prop :=
  fun N R Inp Nm s => Inp s /\ Listed N R (Nm s).

(** p for a window of w steps: the position named by its first input step
    that names a listed request (others are passed over), or N when no step
    does. *)
Definition WindowFirst : set -> (set -> set) -> set -> (set -> prop) -> (set -> set) -> set -> prop :=
  fun N R w Inp Nm p =>
    (exists s :e w, NamesListed N R Inp Nm s /\ (forall t :e s, ~ NamesListed N R Inp Nm t)
                    /\ PositionOf N R (Nm s) p)
    \/ ((forall s :e w, ~ NamesListed N R Inp Nm s) /\ p = N).

Theorem position_unique : forall N :e omega, forall R : set -> set, forall x a b,
  PositionOf N R x a -> PositionOf N R x b -> a = b.
let N. assume HN. let R x a b. assume Ha Hb.
apply Ha. assume Ha12 Ha3. apply Ha12. assume HaN HRa.
apply Hb. assume Hb12 Hb3. apply Hb12. assume HbN HRb.
apply ordinal_trichotomy_or_impred a b (nat_ordinal a (nat_In_omega N HN a HaN)) (nat_ordinal b (nat_In_omega N HN b HbN)).
- assume Hab : a :e b. apply FalseE. exact Hb3 a Hab HRa.
- assume Heq : a = b. exact Heq.
- assume Hba : b :e a. apply FalseE. exact Ha3 b Hba HRb.
Qed.

Theorem window_first_unique : forall N w :e omega, forall R : set -> set, forall Inp : set -> prop,
  forall Nm : set -> set, forall p1 p2,
  WindowFirst N R w Inp Nm p1 -> WindowFirst N R w Inp Nm p2 -> p1 = p2.
let N. assume HN. let w. assume Hw. let R Inp Nm p1 p2. assume H1 H2.
apply H1.
- assume H1L. apply H1L. let s1. assume Hs1. apply Hs1. assume Hs1w Hs1r.
  apply Hs1r. assume Hs1ab Hpos1. apply Hs1ab. assume Hnl1 Hmin1.
  apply H2.
  + assume H2L. apply H2L. let s2. assume Hs2. apply Hs2. assume Hs2w Hs2r.
    apply Hs2r. assume Hs2ab Hpos2. apply Hs2ab. assume Hnl2 Hmin2.
    claim Hs : s1 = s2.
    { apply ordinal_trichotomy_or_impred s1 s2 (nat_ordinal s1 (nat_In_omega w Hw s1 Hs1w)) (nat_ordinal s2 (nat_In_omega w Hw s2 Hs2w)).
      - assume H12 : s1 :e s2. apply FalseE. exact Hmin2 s1 H12 Hnl1.
      - assume H12 : s1 = s2. exact H12.
      - assume H21 : s2 :e s1. apply FalseE. exact Hmin1 s2 H21 Hnl2. }
    claim Hpos2b : PositionOf N R (Nm s1) p2. { rewrite Hs. exact Hpos2. }
    exact position_unique N HN R (Nm s1) p1 p2 Hpos1 Hpos2b.
  + assume H2R. apply H2R. assume Hnone2 Hp2.
    apply FalseE. exact Hnone2 s1 Hs1w Hnl1.
- assume H1R. apply H1R. assume Hnone1 Hp1.
  apply H2.
  + assume H2L. apply H2L. let s2. assume Hs2. apply Hs2. assume Hs2w Hs2r.
    apply Hs2r. assume Hs2ab Hpos2. apply Hs2ab. assume Hnl2 Hmin2.
    apply FalseE. exact Hnone1 s2 Hs2w Hnl2.
  + assume H2R. apply H2R. assume Hnone2 Hp2.
    rewrite Hp1. rewrite Hp2. reflexivity.
Qed.

Theorem window_first_bound : forall N w :e omega, forall R : set -> set, forall Inp : set -> prop,
  forall Nm : set -> set, forall p, WindowFirst N R w Inp Nm p -> p :e omega /\ p <= N.
let N. assume HN. let w. assume Hw. let R Inp Nm p. assume H.
apply H.
- assume HL. apply HL. let s. assume Hs. apply Hs. assume Hsw Hsr.
  apply Hsr. assume Hsab Hpos. apply Hpos. assume Hp12 Hp3. apply Hp12. assume HpN HRp.
  apply andI.
  + exact nat_In_omega N HN p HpN.
  + exact SNoLtLe p N (nat_In_Lt N HN p HpN).
- assume HR. apply HR. assume Hnone Hp. rewrite Hp. apply andI.
  + exact HN.
  + exact SNoLe_ref N.
Qed.

(** Least elements: a property that holds of some natural holds of a least one. *)
Theorem nat_least : forall P : set -> prop, forall n :e omega, P n ->
  exists m :e omega, P m /\ (forall j :e m, ~ P j).
let P n. assume Hn HPn.
claim Hall : forall n, nat_p n -> P n -> exists m :e omega, P m /\ (forall j :e m, ~ P j).
{ apply nat_complete_ind (fun n => P n -> exists m :e omega, P m /\ (forall j :e m, ~ P j)).
  let n0. assume Hn0.
  assume IH : forall j :e n0, P j -> exists m :e omega, P m /\ (forall i :e m, ~ P i).
  prove P n0 -> exists m :e omega, P m /\ (forall j :e m, ~ P j).
  assume HP0.
  apply xm (exists j :e n0, P j).
  - assume Hex. apply Hex. let j. assume Hj. apply Hj. assume Hjn HPj.
    exact IH j Hjn HPj.
  - assume Hnex.
    witness n0. apply andI.
    + exact nat_p_omega n0 Hn0.
    + apply andI.
      * exact HP0.
      * let j. assume Hj HPj. apply Hnex. witness j. apply andI.
        { exact Hj. }
        { exact HPj. } }
exact Hall n (omega_nat_p n Hn) HPn.
Qed.

(** Every window has its p. *)
Theorem window_first_exists : forall N w :e omega, forall R : set -> set, forall Inp : set -> prop,
  forall Nm : set -> set, exists p, WindowFirst N R w Inp Nm p.
let N. assume HN. let w. assume Hw. let R Inp Nm.
apply xm (exists s :e w, NamesListed N R Inp Nm s).
- assume Hex. apply Hex. let s. assume Hs. apply Hs. assume Hsw Hnl.
  apply nat_least (fun s => s :e w /\ NamesListed N R Inp Nm s) s (nat_In_omega w Hw s Hsw)
        (andI (s :e w) (NamesListed N R Inp Nm s) Hsw Hnl).
  let s0. assume Hs0 : s0 :e omega /\ ((s0 :e w /\ NamesListed N R Inp Nm s0)
                                       /\ (forall j :e s0, ~ (j :e w /\ NamesListed N R Inp Nm j))).
  apply Hs0. assume Hs0o Hs0r. apply Hs0r. assume Hs0P Hs0min. apply Hs0P. assume Hs0w Hnl0.
  apply Hnl0. assume Hinp0 Hlis0. apply Hlis0. let a. assume Ha. apply Ha. assume HaN HRa.
  apply nat_least (fun a => a :e N /\ R a = Nm s0) a (nat_In_omega N HN a HaN)
        (andI (a :e N) (R a = Nm s0) HaN HRa).
  let a0. assume Ha0 : a0 :e omega /\ ((a0 :e N /\ R a0 = Nm s0)
                                       /\ (forall j :e a0, ~ (j :e N /\ R j = Nm s0))).
  apply Ha0. assume Ha0o Ha0r. apply Ha0r. assume Ha0P Ha0min. apply Ha0P. assume Ha0N HRa0.
  witness a0.
  prove (exists s :e w, NamesListed N R Inp Nm s /\ (forall t :e s, ~ NamesListed N R Inp Nm t)
                        /\ PositionOf N R (Nm s) a0)
        \/ ((forall s :e w, ~ NamesListed N R Inp Nm s) /\ a0 = N).
  apply orIL. witness s0. apply andI.
  + exact Hs0w.
  + apply andI.
    * apply andI.
      { exact Hnl0. }
      { let t. assume Ht Hnlt. apply Hs0min t Ht.
        prove t :e w /\ NamesListed N R Inp Nm t.
        apply andI.
        - exact nat_trans w (omega_nat_p w Hw) s0 Hs0w t Ht.
        - exact Hnlt. }
    * prove a0 :e N /\ R a0 = Nm s0 /\ (forall b :e a0, R b <> Nm s0).
      apply andI.
      { apply andI.
        - exact Ha0N.
        - exact HRa0. }
      { let b. assume Hb HRb. apply Ha0min b Hb.
        prove b :e N /\ R b = Nm s0.
        apply andI.
        - exact nat_trans N (omega_nat_p N HN) a0 Ha0N b Hb.
        - exact HRb. }
- assume Hnex. witness N.
  prove (exists s :e w, NamesListed N R Inp Nm s /\ (forall t :e s, ~ NamesListed N R Inp Nm t)
                        /\ PositionOf N R (Nm s) N)
        \/ ((forall s :e w, ~ NamesListed N R Inp Nm s) /\ N = N).
  apply orIR. apply andI.
  + let s. assume Hs Hnl. apply Hnex. witness s. apply andI.
    * exact Hs.
    * exact Hnl.
  + reflexivity.
Qed.

(** Steps are appended (the window grows from w to w2 steps) and requests
    arrive (N grows to N2). Suppose that
      - no step of the earlier window names a request that arrived later;
      - no appended input step names a request that had arrived before;
      - when requests arrived, the first of them has an id of its own, and its
        input step comes before any other appended step that names a listed
        request.
    Then p and k stay. This covers a completed transcript chunk, whose steps
    may record arrivals, and a single arrival with its input step. *)
Theorem split_is_stable :
  forall c N N2 w w2 :e omega, forall R : set -> set, forall Inp : set -> prop,
  forall Nm : set -> set, forall p p2 k k2,
  N c= N2 -> w c= w2 ->
  (forall s :e w, Inp s -> forall a :e N2, R a = Nm s -> a :e N) ->
  (forall s :e w2, s /:e w -> Inp s -> forall a :e N, R a <> Nm s) ->
  (N :e N2 -> (forall b :e N, R b <> R N)
              /\ (exists s :e w2, s /:e w /\ Inp s /\ R N = Nm s
                                  /\ (forall t :e s, t /:e w -> ~ NamesListed N2 R Inp Nm t))) ->
  WindowFirst N R w Inp Nm p -> WindowFirst N2 R w2 Inp Nm p2 ->
  k :e omega -> k2 :e omega -> InChunk c p k -> InChunk c p2 k2 ->
  p2 = p /\ k2 = k.
let c. assume Hc. let N. assume HN. let N2. assume HN2. let w. assume Hw. let w2. assume Hw2.
let R Inp Nm p p2 k k2.
assume HNN2 Hww2 Hold Hnew Hrec Hfirst Hfirst2 Hk Hk2 Hch Hch2.
claim Hpo : p :e omega.
{ apply window_first_bound N HN w Hw R Inp Nm p Hfirst. assume H1 H2. exact H1. }
claim Hlift : forall s :e w, NamesListed N2 R Inp Nm s -> NamesListed N R Inp Nm s.
{ let s. assume Hs Hnl. apply Hnl. assume Hinp Hlis.
  apply Hlis. let a. assume Ha. apply Ha. assume HaN2 HRa.
  prove Inp s /\ Listed N R (Nm s).
  apply andI.
  - exact Hinp.
  - prove exists a :e N, R a = Nm s.
    witness a. apply andI.
    + exact Hold s Hs Hinp a HaN2 HRa.
    + exact HRa. }
claim Hp : WindowFirst N2 R w2 Inp Nm p.
{ prove (exists s :e w2, NamesListed N2 R Inp Nm s /\ (forall t :e s, ~ NamesListed N2 R Inp Nm t)
                          /\ PositionOf N2 R (Nm s) p)
        \/ ((forall s :e w2, ~ NamesListed N2 R Inp Nm s) /\ p = N2).
  apply Hfirst.
  - assume HA. apply HA. let s0. assume Hs0. apply Hs0. assume Hs0w Hs0r.
    apply Hs0r. assume Hs0ab Hpos0. apply Hs0ab. assume Hnl0 Hmin0.
    apply orIL. witness s0. apply andI.
    + exact Hww2 s0 Hs0w.
    + apply andI.
      * apply andI.
        { apply Hnl0. assume Hinp0 Hlis0.
          prove Inp s0 /\ Listed N2 R (Nm s0).
          apply andI.
          - exact Hinp0.
          - apply Hlis0. let a. assume Ha. apply Ha. assume HaN HRa.
            prove exists a :e N2, R a = Nm s0.
            witness a. apply andI.
            + exact HNN2 a HaN.
            + exact HRa. }
        { let t. assume Ht Hnlt.
          claim Htw : t :e w. { exact nat_trans w (omega_nat_p w Hw) s0 Hs0w t Ht. }
          exact Hmin0 t Ht (Hlift t Htw Hnlt). }
      * apply Hpos0. assume Hp12 Hp3. apply Hp12. assume HpN HRp.
        prove p :e N2 /\ R p = Nm s0 /\ (forall b :e p, R b <> Nm s0).
        apply andI.
        { apply andI.
          - exact HNN2 p HpN.
          - exact HRp. }
        { exact Hp3. }
  - assume HB. apply HB. assume Hnone Hpn.
    claim Hnone2 : forall s :e w, ~ NamesListed N2 R Inp Nm s.
    { let s. assume Hs Hnl. exact Hnone s Hs (Hlift s Hs Hnl). }
    rewrite Hpn.
    apply xm (N :e N2).
    + assume HNin. apply Hrec HNin. assume Hfresh Hex.
      apply Hex. let s. assume Hs. apply Hs. assume Hsw2 Hsr.
      apply Hsr. assume Hsabc Hmin. apply Hsabc. assume Hsab HRN. apply Hsab. assume Hsnw Hinp.
      apply orIL. witness s. apply andI.
      * exact Hsw2.
      * apply andI.
        { apply andI.
          - prove Inp s /\ Listed N2 R (Nm s).
            apply andI.
            + exact Hinp.
            + prove exists a :e N2, R a = Nm s.
              witness N. apply andI.
              * exact HNin.
              * exact HRN.
          - let t. assume Ht.
            apply xm (t :e w).
            + assume Htw. exact Hnone2 t Htw.
            + assume Htnw. exact Hmin t Ht Htnw. }
        { prove N :e N2 /\ R N = Nm s /\ (forall b :e N, R b <> Nm s).
          apply andI.
          - apply andI.
            + exact HNin.
            + exact HRN.
          - let b. assume Hb. rewrite <- HRN. exact Hfresh b Hb. }
    + assume HNnin.
      claim HNeq : N = N2.
      { apply ordinal_trichotomy_or_impred N N2 (nat_ordinal N HN) (nat_ordinal N2 HN2).
        - assume H1 : N :e N2. apply FalseE. exact HNnin H1.
        - assume H1 : N = N2. exact H1.
        - assume H1 : N2 :e N. apply FalseE. exact In_irref N2 (HNN2 N2 H1). }
      apply orIR. apply andI.
      * let s. assume Hs2 Hnl.
        apply xm (s :e w).
        { assume Hsw. exact Hnone2 s Hsw Hnl. }
        { assume Hsnw. apply Hnl. assume Hinp Hlis.
          apply Hlis. let a. assume Ha. apply Ha. assume HaN2 HRa.
          claim HaN : a :e N. { rewrite HNeq. exact HaN2. }
          exact Hnew s Hs2 Hsnw Hinp a HaN HRa. }
      * exact HNeq. }
claim Heq : p2 = p. { exact window_first_unique N2 HN2 w2 Hw2 R Inp Nm p2 p Hfirst2 Hp. }
apply andI.
- exact Heq.
- claim Hch2b : InChunk c p k2. { rewrite <- Heq. exact Hch2. }
  exact chunk_unique c Hc p Hpo k2 Hk2 k Hk Hch2b Hch.
Qed.

(** A request arrives at position N with an id of its own, which no step of
    the window named before, and its input step is appended. *)
Theorem arrival_keeps_split :
  forall c N w :e omega, forall R : set -> set, forall Inp : set -> prop,
  forall Nm : set -> set, forall p p2 k k2,
  (forall b :e N, R b <> R N) -> (forall s :e w, Inp s -> R N <> Nm s) ->
  Inp w -> R N = Nm w ->
  WindowFirst N R w Inp Nm p -> WindowFirst (N + 1) R (w + 1) Inp Nm p2 ->
  k :e omega -> k2 :e omega -> InChunk c p k -> InChunk c p2 k2 ->
  p2 = p /\ k2 = k.
let c. assume Hc. let N. assume HN. let w. assume Hw. let R Inp Nm p p2 k k2.
assume Hfresh Hunnamed Hinpw HRNw Hfirst Hfirst2 Hk Hk2 Hch Hch2.
claim Hfirst2b : WindowFirst (ordsucc N) R (ordsucc w) Inp Nm p2.
{ rewrite ordsucc_eq_add_1 N HN. rewrite ordsucc_eq_add_1 w Hw. exact Hfirst2. }
claim Hold : forall s :e w, Inp s -> forall a :e ordsucc N, R a = Nm s -> a :e N.
{ let s. assume Hs Hinp. let a. assume Ha HRa.
  apply ordsuccE N a Ha.
  - assume H : a :e N. exact H.
  - assume HaN : a = N. apply FalseE. apply Hunnamed s Hs Hinp. rewrite <- HaN. exact HRa. }
claim Hnew : forall s :e ordsucc w, s /:e w -> Inp s -> forall a :e N, R a <> Nm s.
{ let s. assume Hs Hsnw Hinp. let a. assume Ha HRa.
  claim Hsw : s = w.
  { apply ordsuccE w s Hs.
    - assume H : s :e w. apply FalseE. exact Hsnw H.
    - assume H : s = w. exact H. }
  apply Hfresh a Ha. rewrite HRNw. rewrite <- Hsw. exact HRa. }
claim Hrec : N :e ordsucc N -> (forall b :e N, R b <> R N)
              /\ (exists s :e ordsucc w, s /:e w /\ Inp s /\ R N = Nm s
                                  /\ (forall t :e s, t /:e w -> ~ NamesListed (ordsucc N) R Inp Nm t)).
{ assume HNin. apply andI.
  - exact Hfresh.
  - witness w. apply andI.
    + exact ordsuccI2 w.
    + claim Hw1 : w /:e w /\ Inp w. { apply andI. - exact In_irref w. - exact Hinpw. }
      claim Hw2 : (w /:e w /\ Inp w) /\ R N = Nm w. { apply andI. - exact Hw1. - exact HRNw. }
      apply andI.
      * exact Hw2.
      * let t. assume Ht Htnw. apply FalseE. exact Htnw Ht. }
exact split_is_stable c Hc N HN (ordsucc N) (omega_ordsucc N HN) w Hw (ordsucc w) (omega_ordsucc w Hw)
      R Inp Nm p p2 k k2 (ordsuccI1 N) (ordsuccI1 w) Hold Hnew Hrec Hfirst Hfirst2b Hk Hk2 Hch Hch2.
Qed.

(** ---- The prompt layout ------------------------------------------------------ *)

(** A message is the label of its region with its text, Msg l b: 0 the
    handoff, 1 an index chunk, 2 a transcript chunk, 3 current data. The
    renderer heads index and transcript chunks with labels of their own; the
    label of current data supposes that no current data message repeats a
    transcript chunk's text. *)
Definition Msg : set -> set -> set := setsum.

(** A message sequence is a function from positions to messages. A layout
    with k settled index chunks, m transcript chunks, n index chunks and cur
    current data messages places
      the handoff h               at position 0,
      index chunk i, i < k,       at position 1 + i,
      transcript chunk j, j < m,  at position 1 + k + j,
      index chunk i, k <= i < n,  at position 1 + m + i,
      current data message r,     at position 1 + m + n + r, r < cur.
    The earlier layout is the one with k = 0. *)
Definition Layout : set -> set -> set -> set -> set -> (set -> set) -> (set -> set) -> (set -> set) -> (set -> set) -> prop :=
  fun k m n cur h Ix Tr Cur L =>
    L 0 = Msg 0 h
    /\ (forall i :e k, L (1 + i) = Msg 1 (Ix i))
    /\ (forall j :e m, L (1 + k + j) = Msg 2 (Tr j))
    /\ (forall i :e n, i /:e k -> L (1 + m + i) = Msg 1 (Ix i))
    /\ (forall r :e cur, L (1 + m + n + r) = Msg 3 (Cur r)).

Theorem layout_handoff : forall k m n cur h, forall Ix Tr Cur L : set -> set,
  Layout k m n cur h Ix Tr Cur L -> L 0 = Msg 0 h.
let k m n cur h Ix Tr Cur L. assume HL.
apply HL. assume H4 H5. apply H4. assume H3 H44. apply H3. assume H2 H33. apply H2. assume H1 H22.
exact H1.
Qed.

Theorem layout_settled : forall k m n cur h, forall Ix Tr Cur L : set -> set,
  Layout k m n cur h Ix Tr Cur L -> forall i :e k, L (1 + i) = Msg 1 (Ix i).
let k m n cur h Ix Tr Cur L. assume HL.
apply HL. assume H4 H5. apply H4. assume H3 H44. apply H3. assume H2 H33. apply H2. assume H1 H22.
exact H22.
Qed.

Theorem layout_transcript : forall k m n cur h, forall Ix Tr Cur L : set -> set,
  Layout k m n cur h Ix Tr Cur L -> forall j :e m, L (1 + k + j) = Msg 2 (Tr j).
let k m n cur h Ix Tr Cur L. assume HL.
apply HL. assume H4 H5. apply H4. assume H3 H44. apply H3. assume H2 H33.
exact H33.
Qed.

Theorem layout_later : forall k m n cur h, forall Ix Tr Cur L : set -> set,
  Layout k m n cur h Ix Tr Cur L -> forall i :e n, i /:e k -> L (1 + m + i) = Msg 1 (Ix i).
let k m n cur h Ix Tr Cur L. assume HL.
apply HL. assume H4 H5. apply H4. assume H3 H44.
exact H44.
Qed.

Theorem layout_current : forall k m n cur h, forall Ix Tr Cur L : set -> set,
  Layout k m n cur h Ix Tr Cur L -> forall r :e cur, L (1 + m + n + r) = Msg 3 (Cur r).
let k m n cur h Ix Tr Cur L. assume HL.
apply HL. assume H4 H5.
exact H5.
Qed.

(** ---- Every layout is met ---------------------------------------------------- *)

Theorem not_Lt_of_Le : forall x y, SNo x -> SNo y -> y <= x -> ~ (x < y).
let x y. assume Hx Hy Hle Hlt.
exact SNoLt_irref x (SNoLtLe_tra x y x Hx Hy Hx Hlt Hle).
Qed.

Theorem nonneg_add : forall x y, SNo x -> SNo y -> 0 <= x -> 0 <= y -> 0 <= x + y.
let x y. assume Hx Hy H0x H0y.
rewrite <- add_SNo_0L 0 SNo_0.
exact add_SNo_Le3 0 0 x y SNo_0 SNo_0 Hx Hy H0x H0y.
Qed.

Theorem add_minus_cancel : forall a x, SNo a -> SNo x -> (a + x) + - a = x.
let a x. assume Ha Hx.
rewrite add_SNo_com a x Ha Hx.
exact add_SNo_minus_R2 x a Hx Ha.
Qed.

Theorem add_minus_restore : forall a x, SNo a -> SNo x -> a + (x + - a) = x.
let a x. assume Ha Hx.
rewrite add_SNo_com x (- a) Hx (SNo_minus_SNo a Ha).
exact add_SNo_minus_L2' a x Ha Hx.
Qed.

Theorem minus_nonneg : forall a x, SNo a -> SNo x -> a <= x -> 0 <= x + - a.
let a x. assume Ha Hx Hax.
claim H : a + - a <= x + - a.
{ exact add_SNo_Le1 a (- a) x Ha (SNo_minus_SNo a Ha) Hx Hax. }
rewrite <- add_SNo_minus_SNo_rinv a Ha.
exact H.
Qed.

(** F below a, then G shifted by a. *)
Definition After : set -> (set -> set) -> (set -> set) -> set -> set :=
  fun a F G t => if t < a then F t else G (t + - a).

Theorem after_below : forall a, forall F G : set -> set, forall t, t < a -> After a F G t = F t.
let a F G t. assume H.
exact If_i_1 (t < a) (F t) (G (t + - a)) H.
Qed.

Theorem after_shift : forall a x, forall F G : set -> set, SNo a -> SNo x -> 0 <= x ->
  After a F G (a + x) = G x.
let a x F G. assume Ha Hx H0x.
claim Hnlt : ~ (a + x < a).
{ apply not_Lt_of_Le (a + x) a (SNo_add_SNo a x Ha Hx) Ha.
  rewrite <- add_SNo_0R a Ha at 1.
  exact add_SNo_Le2 a 0 x Ha SNo_0 Hx H0x. }
prove (if a + x < a then F (a + x) else G ((a + x) + - a)) = G x.
rewrite If_i_0 (a + x < a) (F (a + x)) (G ((a + x) + - a)) Hnlt.
rewrite add_minus_cancel a x Ha Hx.
reflexivity.
Qed.

Definition PlaceLater : set -> set -> (set -> set) -> (set -> set) -> set -> set :=
  fun k n Ix Cur => After (n + - k) (fun i => Msg 1 (Ix (k + i))) (fun r => Msg 3 (Cur r)).

Definition PlaceTr : set -> set -> set -> (set -> set) -> (set -> set) -> (set -> set) -> set -> set :=
  fun k m n Ix Tr Cur => After m (fun j => Msg 2 (Tr j)) (PlaceLater k n Ix Cur).

Definition PlaceIx : set -> set -> set -> (set -> set) -> (set -> set) -> (set -> set) -> set -> set :=
  fun k m n Ix Tr Cur => After k (fun i => Msg 1 (Ix i)) (PlaceTr k m n Ix Tr Cur).

Definition Place : set -> set -> set -> set -> (set -> set) -> (set -> set) -> (set -> set) -> set -> set :=
  fun k m n h Ix Tr Cur => After 1 (fun t => Msg 0 h) (PlaceIx k m n Ix Tr Cur).

(** With k <= n, some message sequence has every layout's placement. *)
Theorem layout_exists : forall k m n cur :e omega, forall h, forall Ix Tr Cur : set -> set,
  k c= n -> exists L : set -> set, Layout k m n cur h Ix Tr Cur L.
let k. assume Hk. let m. assume Hm. let n. assume Hn. let cur. assume Hcur. let h Ix Tr Cur.
assume Hkn.
claim HkS : SNo k. { exact omega_SNo k Hk. }
claim HmS : SNo m. { exact omega_SNo m Hm. }
claim HnS : SNo n. { exact omega_SNo n Hn. }
claim HmkS : SNo (- k). { exact SNo_minus_SNo k HkS. }
claim HgS : SNo (n + - k). { exact SNo_add_SNo n (- k) HnS HmkS. }
claim Hkn2 : k <= n. { exact ordinal_Subq_SNoLe k n (nat_ordinal k Hk) (nat_ordinal n Hn) Hkn. }
claim Hg0 : 0 <= n + - k. { exact minus_nonneg k n HkS HnS Hkn2. }
claim Hkg : k + (n + - k) = n. { exact add_minus_restore k n HkS HnS. }
claim E1 : Place k m n h Ix Tr Cur 0 = Msg 0 h.
{ exact after_below 1 (fun t => Msg 0 h) (PlaceIx k m n Ix Tr Cur) 0 SNoLt_0_1. }
claim E2 : forall i :e k, Place k m n h Ix Tr Cur (1 + i) = Msg 1 (Ix i).
{ let i. assume Hi.
  claim Hio : i :e omega. { exact nat_In_omega k Hk i Hi. }
  apply eq_i_tra (Place k m n h Ix Tr Cur (1 + i)) (PlaceIx k m n Ix Tr Cur i) (Msg 1 (Ix i)).
  - exact after_shift 1 i (fun t => Msg 0 h) (PlaceIx k m n Ix Tr Cur) SNo_1 (omega_SNo i Hio) (nat_0_Le i Hio).
  - exact after_below k (fun i => Msg 1 (Ix i)) (PlaceTr k m n Ix Tr Cur) i (nat_In_Lt k Hk i Hi). }
claim E3 : forall j :e m, Place k m n h Ix Tr Cur (1 + k + j) = Msg 2 (Tr j).
{ let j. assume Hj.
  claim Hjo : j :e omega. { exact nat_In_omega m Hm j Hj. }
  claim Hkjo : k + j :e omega. { exact add_SNo_In_omega k Hk j Hjo. }
  apply eq_i_tra (Place k m n h Ix Tr Cur (1 + k + j)) (PlaceIx k m n Ix Tr Cur (k + j)) (Msg 2 (Tr j)).
  - exact after_shift 1 (k + j) (fun t => Msg 0 h) (PlaceIx k m n Ix Tr Cur) SNo_1 (omega_SNo (k + j) Hkjo) (nat_0_Le (k + j) Hkjo).
  - apply eq_i_tra (PlaceIx k m n Ix Tr Cur (k + j)) (PlaceTr k m n Ix Tr Cur j) (Msg 2 (Tr j)).
    + exact after_shift k j (fun i => Msg 1 (Ix i)) (PlaceTr k m n Ix Tr Cur) HkS (omega_SNo j Hjo) (nat_0_Le j Hjo).
    + exact after_below m (fun j => Msg 2 (Tr j)) (PlaceLater k n Ix Cur) j (nat_In_Lt m Hm j Hj). }
claim E4 : forall i :e n, i /:e k -> Place k m n h Ix Tr Cur (1 + m + i) = Msg 1 (Ix i).
{ let i. assume Hi Hnk.
  claim Hio : i :e omega. { exact nat_In_omega n Hn i Hi. }
  claim HiS : SNo i. { exact omega_SNo i Hio. }
  claim Hmio : m + i :e omega. { exact add_SNo_In_omega m Hm i Hio. }
  claim Hki : k <= i.
  { apply ordinal_In_Or_Subq i k (nat_ordinal i Hio) (nat_ordinal k Hk).
    - assume H : i :e k. apply FalseE. exact Hnk H.
    - assume H : k c= i. exact ordinal_Subq_SNoLe k i (nat_ordinal k Hk) (nat_ordinal i Hio) H. }
  claim HeS : SNo (i + - k). { exact SNo_add_SNo i (- k) HiS HmkS. }
  claim He0 : 0 <= i + - k. { exact minus_nonneg k i HkS HiS Hki. }
  claim HdS : SNo (m + (i + - k)). { exact SNo_add_SNo m (i + - k) HmS HeS. }
  claim Hd0 : 0 <= m + (i + - k). { exact nonneg_add m (i + - k) HmS HeS (nat_0_Le m Hm) He0. }
  claim Hke : k + (i + - k) = i. { exact add_minus_restore k i HkS HiS. }
  claim Hpos : m + i = k + (m + (i + - k)).
  { rewrite add_SNo_com_3_0_1 k m (i + - k) HkS HmS HeS. rewrite Hke. reflexivity. }
  claim Hlt : i + - k < n + - k.
  { exact add_SNo_Lt1 i (- k) n HiS HmkS HnS (nat_In_Lt n Hn i Hi). }
  apply eq_i_tra (Place k m n h Ix Tr Cur (1 + m + i)) (PlaceIx k m n Ix Tr Cur (m + i)) (Msg 1 (Ix i)).
  - exact after_shift 1 (m + i) (fun t => Msg 0 h) (PlaceIx k m n Ix Tr Cur) SNo_1 (omega_SNo (m + i) Hmio) (nat_0_Le (m + i) Hmio).
  - rewrite Hpos.
    apply eq_i_tra (PlaceIx k m n Ix Tr Cur (k + (m + (i + - k)))) (PlaceTr k m n Ix Tr Cur (m + (i + - k))) (Msg 1 (Ix i)).
    + exact after_shift k (m + (i + - k)) (fun i => Msg 1 (Ix i)) (PlaceTr k m n Ix Tr Cur) HkS HdS Hd0.
    + apply eq_i_tra (PlaceTr k m n Ix Tr Cur (m + (i + - k))) (PlaceLater k n Ix Cur (i + - k)) (Msg 1 (Ix i)).
      * exact after_shift m (i + - k) (fun j => Msg 2 (Tr j)) (PlaceLater k n Ix Cur) HmS HeS He0.
      * apply eq_i_tra (PlaceLater k n Ix Cur (i + - k)) (Msg 1 (Ix (k + (i + - k)))) (Msg 1 (Ix i)).
        { exact after_below (n + - k) (fun i => Msg 1 (Ix (k + i))) (fun r => Msg 3 (Cur r)) (i + - k) Hlt. }
        { rewrite Hke. reflexivity. } }
claim E5 : forall r :e cur, Place k m n h Ix Tr Cur (1 + m + n + r) = Msg 3 (Cur r).
{ let r. assume Hr.
  claim Hro : r :e omega. { exact nat_In_omega cur Hcur r Hr. }
  claim HrS : SNo r. { exact omega_SNo r Hro. }
  claim Hr0 : 0 <= r. { exact nat_0_Le r Hro. }
  claim Hnro : n + r :e omega. { exact add_SNo_In_omega n Hn r Hro. }
  claim Hmnro : m + (n + r) :e omega. { exact add_SNo_In_omega m Hm (n + r) Hnro. }
  claim HeS : SNo ((n + - k) + r). { exact SNo_add_SNo (n + - k) r HgS HrS. }
  claim He0 : 0 <= (n + - k) + r. { exact nonneg_add (n + - k) r HgS HrS Hg0 Hr0. }
  claim HdS : SNo (m + ((n + - k) + r)). { exact SNo_add_SNo m ((n + - k) + r) HmS HeS. }
  claim Hd0 : 0 <= m + ((n + - k) + r). { exact nonneg_add m ((n + - k) + r) HmS HeS (nat_0_Le m Hm) He0. }
  claim Hpos : m + (n + r) = k + (m + ((n + - k) + r)).
  { rewrite add_SNo_com_3_0_1 k m ((n + - k) + r) HkS HmS HeS.
    rewrite add_SNo_assoc k (n + - k) r HkS HgS HrS.
    rewrite Hkg. reflexivity. }
  apply eq_i_tra (Place k m n h Ix Tr Cur (1 + m + n + r)) (PlaceIx k m n Ix Tr Cur (m + (n + r))) (Msg 3 (Cur r)).
  - exact after_shift 1 (m + (n + r)) (fun t => Msg 0 h) (PlaceIx k m n Ix Tr Cur) SNo_1 (omega_SNo (m + (n + r)) Hmnro) (nat_0_Le (m + (n + r)) Hmnro).
  - rewrite Hpos.
    apply eq_i_tra (PlaceIx k m n Ix Tr Cur (k + (m + ((n + - k) + r)))) (PlaceTr k m n Ix Tr Cur (m + ((n + - k) + r))) (Msg 3 (Cur r)).
    + exact after_shift k (m + ((n + - k) + r)) (fun i => Msg 1 (Ix i)) (PlaceTr k m n Ix Tr Cur) HkS HdS Hd0.
    + apply eq_i_tra (PlaceTr k m n Ix Tr Cur (m + ((n + - k) + r))) (PlaceLater k n Ix Cur ((n + - k) + r)) (Msg 3 (Cur r)).
      * exact after_shift m ((n + - k) + r) (fun j => Msg 2 (Tr j)) (PlaceLater k n Ix Cur) HmS HeS He0.
      * exact after_shift (n + - k) r (fun i => Msg 1 (Ix (k + i))) (fun r => Msg 3 (Cur r)) HgS HrS Hr0. }
witness (Place k m n h Ix Tr Cur).
prove Place k m n h Ix Tr Cur 0 = Msg 0 h
      /\ (forall i :e k, Place k m n h Ix Tr Cur (1 + i) = Msg 1 (Ix i))
      /\ (forall j :e m, Place k m n h Ix Tr Cur (1 + k + j) = Msg 2 (Tr j))
      /\ (forall i :e n, i /:e k -> Place k m n h Ix Tr Cur (1 + m + i) = Msg 1 (Ix i))
      /\ (forall r :e cur, Place k m n h Ix Tr Cur (1 + m + n + r) = Msg 3 (Cur r)).
apply andI.
- apply andI.
  + apply andI.
    * apply andI.
      { exact E1. }
      { exact E2. }
    * exact E3.
  + exact E4.
- exact E5.
Qed.

(** ---- Prefix preservation ---------------------------------------------------- *)

(** With the same split k, the same handoff, the transcript grown from m
    chunks with its first m unchanged, and the settled index chunks
    unchanged, the messages at positions 0..k+m are unchanged. *)
Theorem new_layout_keeps_prefix :
  forall k m :e omega, forall n cur m2 n2 cur2 h, forall Ix Tr Cur Ix2 Tr2 Cur2 L L2 : set -> set,
  Layout k m n cur h Ix Tr Cur L -> Layout k m2 n2 cur2 h Ix2 Tr2 Cur2 L2 ->
  m c= m2 -> (forall j :e m, Tr2 j = Tr j) -> (forall i :e k, Ix2 i = Ix i) ->
  forall t :e 1 + k + m, L2 t = L t.
let k. assume Hk. let m. assume Hm.
let n cur m2 n2 cur2 h Ix Tr Cur Ix2 Tr2 Cur2 L L2.
assume HL HL2 Hmm2 HTr HIx.
let t. assume Ht.
apply omega_add_split 1 (nat_p_omega 1 nat_1) (k + m) (add_SNo_In_omega k Hk m Hm) t Ht.
- assume Ht1 : t :e 1.
  claim Ht0 : t = 0.
  { apply ordsuccE 0 t Ht1.
    - assume H : t :e 0. apply FalseE. exact EmptyE t H.
    - assume H : t = 0. exact H. }
  rewrite Ht0.
  rewrite layout_handoff k m2 n2 cur2 h Ix2 Tr2 Cur2 L2 HL2.
  rewrite layout_handoff k m n cur h Ix Tr Cur L HL.
  reflexivity.
- assume Hex. apply Hex. let j. assume Hj. apply Hj. assume Hjkm Htj.
  rewrite Htj.
  apply omega_add_split k Hk m Hm j Hjkm.
  + assume Hjk : j :e k.
    rewrite layout_settled k m2 n2 cur2 h Ix2 Tr2 Cur2 L2 HL2 j Hjk.
    rewrite layout_settled k m n cur h Ix Tr Cur L HL j Hjk.
    rewrite HIx j Hjk.
    reflexivity.
  + assume Hex2. apply Hex2. let j2. assume Hj2. apply Hj2. assume Hj2m Hjj2.
    rewrite Hjj2.
    rewrite layout_transcript k m2 n2 cur2 h Ix2 Tr2 Cur2 L2 HL2 j2 (Hmm2 j2 Hj2m).
    rewrite layout_transcript k m n cur h Ix Tr Cur L HL j2 Hj2m.
    rewrite HTr j2 Hj2m.
    reflexivity.
Qed.

(** When every index chunk that changed holds a request at or after position
    k c, no settled chunk changed. *)
Theorem index_change_keeps_settled :
  forall c k :e omega, forall Ix Ix2 : set -> set,
  (forall i :e omega, Ix2 i <> Ix i -> exists q :e omega, k * c <= q /\ InChunk c q i) ->
  forall i :e k, Ix2 i = Ix i.
let c. assume Hc. let k. assume Hk. let Ix Ix2. assume Hch. let i. assume Hi.
apply xm (Ix2 i = Ix i).
- assume H : Ix2 i = Ix i. exact H.
- assume Hne : Ix2 i <> Ix i. apply FalseE.
  apply Hch i (nat_In_omega k Hk i Hi) Hne. let q. assume Hq. apply Hq. assume Hqo Hqr.
  apply Hqr. assume Hkq HIn.
  exact chunk_below_split_excludes c Hc q Hqo k Hk Hkq i Hi HIn.
Qed.

(** A request that arrives at, or changes its status in place at, a single
    position q changes only the index chunk that holds q. *)
Theorem single_change_holds_its_position :
  forall c k q :e omega, forall Ix Ix2 : set -> set,
  k * c <= q -> (forall i :e omega, ~ InChunk c q i -> Ix2 i = Ix i) ->
  forall i :e omega, Ix2 i <> Ix i -> exists q2 :e omega, k * c <= q2 /\ InChunk c q2 i.
let c. assume Hc. let k. assume Hk. let q. assume Hq. let Ix Ix2. assume Hkq Honly.
let i. assume Hi Hne.
witness q. apply andI.
- exact Hq.
- apply andI.
  + exact Hkq.
  + apply xm (InChunk c q i).
    * assume H : InChunk c q i. exact H.
    * assume Hn : ~ InChunk c q i. apply FalseE. exact Hne (Honly i Hi Hn).
Qed.

(** An arriving request takes position N, which is at or after k c. *)
Theorem arrival_is_after_split :
  forall c N w k :e omega, forall R : set -> set, forall Inp : set -> prop,
  forall Nm : set -> set, forall p,
  WindowFirst N R w Inp Nm p -> InChunk c p k -> k * c <= N.
let c. assume Hc. let N. assume HN. let w. assume Hw. let k. assume Hk. let R Inp Nm p.
assume Hfirst Hch.
apply window_first_bound N HN w Hw R Inp Nm p Hfirst. assume Hpo HpN.
apply Hch. assume Hlo Hhi.
exact SNoLe_tra (k * c) p N (SNo_mul_SNo k c (omega_SNo k Hk) (omega_SNo c Hc)) (omega_SNo p Hpo) (omega_SNo N HN) Hlo HpN.
Qed.

(** Completed transcript chunks, arrivals and status changes in place, when
    every index chunk that changed holds a request at or after position k c,
    keep the messages at positions 0..k+m. *)
Theorem split_layout_keeps_prefix :
  forall c k m :e omega, forall n cur m2 n2 cur2 h, forall Ix Tr Cur Ix2 Tr2 Cur2 L L2 : set -> set,
  Layout k m n cur h Ix Tr Cur L -> Layout k m2 n2 cur2 h Ix2 Tr2 Cur2 L2 ->
  m c= m2 -> (forall j :e m, Tr2 j = Tr j) ->
  (forall i :e omega, Ix2 i <> Ix i -> exists q :e omega, k * c <= q /\ InChunk c q i) ->
  forall t :e 1 + k + m, L2 t = L t.
let c. assume Hc. let k. assume Hk. let m. assume Hm.
let n cur m2 n2 cur2 h Ix Tr Cur Ix2 Tr2 Cur2 L L2.
assume HL HL2 Hmm2 HTr Hch.
exact new_layout_keeps_prefix k Hk m Hm n cur m2 n2 cur2 h Ix Tr Cur Ix2 Tr2 Cur2 L L2 HL HL2 Hmm2 HTr
      (index_change_keeps_settled c Hc k Hk Ix Ix2 Hch).
Qed.

(** An arrival end to end: the split stays, and the messages at positions
    0..k+m keep their contents, whether or not the input step completes a
    transcript chunk. *)
Theorem arrival_keeps_prompt_prefix :
  forall c N w m :e omega, forall R : set -> set, forall Inp : set -> prop, forall Nm : set -> set,
  forall p p2 k k2 n cur m2 n2 cur2 h, forall Ix Tr Cur Ix2 Tr2 Cur2 L L2 : set -> set,
  (forall b :e N, R b <> R N) -> (forall s :e w, Inp s -> R N <> Nm s) ->
  Inp w -> R N = Nm w ->
  WindowFirst N R w Inp Nm p -> WindowFirst (N + 1) R (w + 1) Inp Nm p2 ->
  k :e omega -> k2 :e omega -> InChunk c p k -> InChunk c p2 k2 ->
  (forall i :e omega, ~ InChunk c N i -> Ix2 i = Ix i) ->
  Layout k m n cur h Ix Tr Cur L -> Layout k2 m2 n2 cur2 h Ix2 Tr2 Cur2 L2 ->
  m c= m2 -> (forall j :e m, Tr2 j = Tr j) ->
  forall t :e 1 + k + m, L2 t = L t.
let c. assume Hc. let N. assume HN. let w. assume Hw. let m. assume Hm.
let R Inp Nm p p2 k k2 n cur m2 n2 cur2 h Ix Tr Cur Ix2 Tr2 Cur2 L L2.
assume Hfresh Hunnamed Hinpw HRNw Hfirst Hfirst2 Hk Hk2 Hch Hch2 Honly HL HL2 Hmm2 HTr.
apply arrival_keeps_split c Hc N HN w Hw R Inp Nm p p2 k k2 Hfresh Hunnamed Hinpw HRNw Hfirst Hfirst2 Hk Hk2 Hch Hch2.
assume Hpp Hkk.
claim HL2b : Layout k m2 n2 cur2 h Ix2 Tr2 Cur2 L2. { rewrite <- Hkk. exact HL2. }
exact split_layout_keeps_prefix c Hc k Hk m Hm n cur m2 n2 cur2 h Ix Tr Cur Ix2 Tr2 Cur2 L L2
      HL HL2b Hmm2 HTr
      (single_change_holds_its_position c Hc k Hk N HN Ix Ix2
         (arrival_is_after_split c Hc N HN w Hw k Hk R Inp Nm p Hfirst Hch) Honly).
Qed.

(** ---- The earlier layout ------------------------------------------------------ *)

(** A completed transcript chunk: the earlier layout (k = 0) puts transcript
    chunk m where index chunk 0 was, at position 1 + m. *)
Theorem old_layout_moves_first_index_chunk :
  forall m :e omega, forall n cur cur2 h, forall Ix Tr Cur Tr2 Cur2 L L2 : set -> set,
  0 :e n -> Layout 0 m n cur h Ix Tr Cur L -> Layout 0 (m + 1) n cur2 h Ix Tr2 Cur2 L2 ->
  L (1 + m) = Msg 1 (Ix 0) /\ L2 (1 + m) = Msg 2 (Tr2 m) /\ L2 (1 + m) <> L (1 + m).
let m. assume Hm. let n cur cur2 h Ix Tr Cur Tr2 Cur2 L L2. assume Hn0 HL HL2.
claim HmS : SNo m. { exact omega_SNo m Hm. }
claim Hbefore : L (1 + m) = Msg 1 (Ix 0).
{ claim H0 : L (1 + m + 0) = Msg 1 (Ix 0).
  { exact layout_later 0 m n cur h Ix Tr Cur L HL 0 Hn0 (EmptyE 0). }
  rewrite <- add_SNo_0R m HmS. exact H0. }
claim Hmm1 : m :e m + 1. { rewrite <- ordsucc_eq_add_1 m Hm. exact ordsuccI2 m. }
claim Hafter : L2 (1 + m) = Msg 2 (Tr2 m).
{ claim H1 : L2 (1 + 0 + m) = Msg 2 (Tr2 m).
  { exact layout_transcript 0 (m + 1) n cur2 h Ix Tr2 Cur2 L2 HL2 m Hmm1. }
  rewrite <- add_SNo_0L m HmS at 1. exact H1. }
claim Hne : Msg 2 (Tr2 m) <> Msg 1 (Ix 0).
{ assume Heq. apply pair_inj 2 (Tr2 m) 1 (Ix 0) Heq. assume H21 Hrest. exact neq_2_1 H21. }
apply andI.
- apply andI.
  + exact Hbefore.
  + exact Hafter.
- rewrite Hbefore. rewrite Hafter. exact Hne.
Qed.

(** ---- What a completed transcript chunk sends again ------------------------- *)

(** From L to L2, a cache that reuses only an unchanged prefix processes S of
    the T messages of L2 again: those from the first position P on where L2
    differs from L. *)
Definition Resent : (set -> set) -> (set -> set) -> set -> set -> prop :=
  fun L L2 T S => exists P :e omega, (forall t :e P, L2 t = L t) /\ L2 P <> L P /\ P + S = T.

Theorem resent_unique : forall L L2 : set -> set, forall T S1 S2,
  S1 :e omega -> S2 :e omega -> Resent L L2 T S1 -> Resent L L2 T S2 -> S1 = S2.
let L L2 T S1 S2. assume HS1 HS2 H1 H2.
apply H1. let P1. assume HP1. apply HP1. assume HP1o HP1r.
apply HP1r. assume HP1ab HP1T. apply HP1ab. assume Hpre1 Hch1.
apply H2. let P2. assume HP2. apply HP2. assume HP2o HP2r.
apply HP2r. assume HP2ab HP2T. apply HP2ab. assume Hpre2 Hch2.
claim HP : P1 = P2.
{ apply ordinal_trichotomy_or_impred P1 P2 (nat_ordinal P1 HP1o) (nat_ordinal P2 HP2o).
  - assume H12 : P1 :e P2. apply FalseE. exact Hch1 (Hpre2 P1 H12).
  - assume H12 : P1 = P2. exact H12.
  - assume H21 : P2 :e P1. apply FalseE. exact Hch2 (Hpre1 P2 H21). }
apply add_SNo_cancel_L P1 S1 S2 (omega_SNo P1 HP1o) (omega_SNo S1 HS1) (omega_SNo S2 HS2).
rewrite HP1T. rewrite HP. rewrite HP2T. reflexivity.
Qed.

Theorem add_shift_old : forall m X, SNo m -> SNo X -> (1 + m) + (1 + X) = 1 + (m + 1) + X.
let m X. assume Hm HX.
rewrite add_SNo_assoc (1 + m) 1 X (SNo_add_SNo 1 m SNo_1 Hm) SNo_1 HX.
rewrite <- add_SNo_assoc 1 m 1 SNo_1 Hm SNo_1.
rewrite <- add_SNo_assoc 1 (m + 1) X SNo_1 (SNo_add_SNo m 1 Hm SNo_1) HX.
reflexivity.
Qed.

Theorem add_shift_new : forall k m r Z, SNo k -> SNo m -> SNo r -> SNo Z ->
  (1 + k + m) + (1 + r + Z) = 1 + (m + 1) + (k + r) + Z.
let k m r Z. assume Hk Hm Hr HZ.
claim HY : SNo (r + Z). { exact SNo_add_SNo r Z Hr HZ. }
claim H1Y : SNo (1 + r + Z). { exact SNo_add_SNo 1 (r + Z) SNo_1 HY. }
rewrite <- add_SNo_assoc 1 (k + m) (1 + r + Z) SNo_1 (SNo_add_SNo k m Hk Hm) H1Y.
rewrite <- add_SNo_assoc k m (1 + r + Z) Hk Hm H1Y.
rewrite add_SNo_assoc m 1 (r + Z) Hm SNo_1 HY.
rewrite <- add_SNo_assoc k r Z Hk Hr HZ.
rewrite add_SNo_com_3_0_1 (m + 1) k (r + Z) (SNo_add_SNo m 1 Hm SNo_1) Hk HY.
reflexivity.
Qed.

(** The earlier layout sends 1 + n + cur2 messages again after a completed
    transcript chunk: the new chunk, all n index chunks and the current data. *)
Theorem old_layout_resends_every_index_chunk :
  forall m n cur2 :e omega, forall cur h, forall Ix Tr Cur Tr2 Cur2 L L2 : set -> set,
  0 :e n -> Layout 0 m n cur h Ix Tr Cur L -> Layout 0 (m + 1) n cur2 h Ix Tr2 Cur2 L2 ->
  (forall j :e m, Tr2 j = Tr j) ->
  Resent L L2 (1 + (m + 1) + n + cur2) (1 + n + cur2).
let m. assume Hm. let n. assume Hn. let cur2. assume Hcur2. let cur h Ix Tr Cur Tr2 Cur2 L L2.
assume Hn0 HL HL2 HTr.
claim HmS : SNo m. { exact omega_SNo m Hm. }
claim H0o : 0 :e omega. { exact nat_p_omega 0 nat_0. }
claim H1o : 1 :e omega. { exact nat_p_omega 1 nat_1. }
claim Hmsub : m c= m + 1. { rewrite <- ordsucc_eq_add_1 m Hm. exact ordsuccI1 m. }
claim HIx0 : forall i :e 0, Ix i = Ix i. { let i. assume Hi. reflexivity. }
claim Hpre : forall t :e 1 + 0 + m, L2 t = L t.
{ exact new_layout_keeps_prefix 0 H0o m Hm n cur (m + 1) n cur2 h Ix Tr Cur Ix Tr2 Cur2 L L2
        HL HL2 Hmsub HTr HIx0. }
prove exists P :e omega, (forall t :e P, L2 t = L t) /\ L2 P <> L P
                         /\ P + (1 + n + cur2) = 1 + (m + 1) + n + cur2.
witness (1 + m). apply andI.
- exact add_SNo_In_omega 1 H1o m Hm.
- apply andI.
  + apply andI.
    * let t. assume Ht. apply Hpre t. rewrite add_SNo_0L m HmS. exact Ht.
    * apply old_layout_moves_first_index_chunk m Hm n cur cur2 h Ix Tr Cur Tr2 Cur2 L L2 Hn0 HL HL2.
      assume Hab Hne. exact Hne.
  + exact add_shift_old m (n + cur2) HmS (SNo_add_SNo n cur2 (omega_SNo n Hn) (omega_SNo cur2 Hcur2)).
Qed.

(** The new layout, with n = k + r index chunks, sends 1 + r + cur2 messages
    again: the new transcript chunk, the r index chunks after it and the
    current data. *)
Theorem new_layout_resends_later_index_chunks :
  forall k r m cur cur2 :e omega, forall h, forall Ix Tr Cur Tr2 Cur2 L L2 : set -> set,
  0 :e cur ->
  Layout k m (k + r) cur h Ix Tr Cur L -> Layout k (m + 1) (k + r) cur2 h Ix Tr2 Cur2 L2 ->
  (forall j :e m, Tr2 j = Tr j) ->
  Resent L L2 (1 + (m + 1) + (k + r) + cur2) (1 + r + cur2).
let k. assume Hk. let r. assume Hr. let m. assume Hm. let cur. assume Hcur. let cur2. assume Hcur2.
let h Ix Tr Cur Tr2 Cur2 L L2.
assume Hcur0 HL HL2 HTr.
claim HkS : SNo k. { exact omega_SNo k Hk. }
claim HrS : SNo r. { exact omega_SNo r Hr. }
claim HmS : SNo m. { exact omega_SNo m Hm. }
claim H1o : 1 :e omega. { exact nat_p_omega 1 nat_1. }
claim Hmsub : m c= m + 1. { rewrite <- ordsucc_eq_add_1 m Hm. exact ordsuccI1 m. }
claim Hmm1 : m :e m + 1. { rewrite <- ordsucc_eq_add_1 m Hm. exact ordsuccI2 m. }
claim HIxk : forall i :e k, Ix i = Ix i. { let i. assume Hi. reflexivity. }
claim Hafter : L2 (1 + k + m) = Msg 2 (Tr2 m).
{ exact layout_transcript k (m + 1) (k + r) cur2 h Ix Tr2 Cur2 L2 HL2 m Hmm1. }
claim Hne : L2 (1 + k + m) <> L (1 + k + m).
{ rewrite Hafter.
  apply xm (0 :e r).
  - assume Hr0 : 0 :e r.
    claim Hkn : k :e k + r.
    { claim H : k + 0 :e k + r.
      { exact add_SNo_ordinal_InR k (nat_ordinal k Hk) r (nat_ordinal r Hr) 0 Hr0. }
      rewrite <- add_SNo_0R k HkS at 1. exact H. }
    claim Hbefore : L (1 + k + m) = Msg 1 (Ix k).
    { claim H : L (1 + m + k) = Msg 1 (Ix k).
      { exact layout_later k m (k + r) cur h Ix Tr Cur L HL k Hkn (In_irref k). }
      rewrite add_SNo_com k m HkS HmS. exact H. }
    rewrite Hbefore.
    assume Heq. apply pair_inj 2 (Tr2 m) 1 (Ix k) Heq. assume H21 Hrest. exact neq_2_1 H21.
  - assume Hr0 : 0 /:e r.
    claim Hr00 : r = 0.
    { apply nat_inv r (omega_nat_p r Hr).
      - assume H : r = 0. exact H.
      - assume H : exists x, nat_p x /\ r = ordsucc x. apply FalseE.
        apply H. let x. assume Hx. apply Hx. assume Hxn Hrx.
        apply Hr0. rewrite Hrx. exact nat_0_in_ordsucc x Hxn. }
    claim Hbefore : L (1 + k + m) = Msg 3 (Cur 0).
    { claim H : L (1 + m + (k + r) + 0) = Msg 3 (Cur 0).
      { exact layout_current k m (k + r) cur h Ix Tr Cur L HL 0 Hcur0. }
      claim Hpos : 1 + m + (k + r) + 0 = 1 + k + m.
      { rewrite Hr00. rewrite add_SNo_0R k HkS. rewrite add_SNo_0R k HkS.
        rewrite add_SNo_com m k HmS HkS. reflexivity. }
      rewrite <- Hpos. exact H. }
    rewrite Hbefore.
    assume Heq. apply pair_inj 2 (Tr2 m) 3 (Cur 0) Heq. assume H23 Hrest.
    exact neq_i_sym 3 2 neq_3_2 H23. }
prove exists P :e omega, (forall t :e P, L2 t = L t) /\ L2 P <> L P
                         /\ P + (1 + r + cur2) = 1 + (m + 1) + (k + r) + cur2.
witness (1 + k + m). apply andI.
- exact add_SNo_In_omega 1 H1o (k + m) (add_SNo_In_omega k Hk m Hm).
- apply andI.
  + apply andI.
    * exact new_layout_keeps_prefix k Hk m Hm (k + r) cur (m + 1) (k + r) cur2 h Ix Tr Cur Ix Tr2 Cur2 L L2
            HL HL2 Hmsub HTr HIxk.
    * exact Hne.
  + exact add_shift_new k m r cur2 HkS HmS HrS (omega_SNo cur2 Hcur2).
Qed.

(** For one completed transcript chunk, the earlier layout sends exactly k
    more messages again than the new one. *)
Theorem new_layout_saves_settled_chunks :
  forall k r m cur cur2 :e omega, forall h, forall Ix Tr Cur Tr2 Cur2 Lo Lo2 Ln Ln2 : set -> set,
  forall So Sn, So :e omega -> Sn :e omega -> 0 :e k + r -> 0 :e cur ->
  Layout 0 m (k + r) cur h Ix Tr Cur Lo -> Layout 0 (m + 1) (k + r) cur2 h Ix Tr2 Cur2 Lo2 ->
  Layout k m (k + r) cur h Ix Tr Cur Ln -> Layout k (m + 1) (k + r) cur2 h Ix Tr2 Cur2 Ln2 ->
  (forall j :e m, Tr2 j = Tr j) ->
  Resent Lo Lo2 (1 + (m + 1) + (k + r) + cur2) So ->
  Resent Ln Ln2 (1 + (m + 1) + (k + r) + cur2) Sn ->
  So = k + Sn.
let k. assume Hk. let r. assume Hr. let m. assume Hm. let cur. assume Hcur. let cur2. assume Hcur2.
let h Ix Tr Cur Tr2 Cur2 Lo Lo2 Ln Ln2 So Sn.
assume HSo HSn Hn0 Hcur0 HLo HLo2 HLn HLn2 HTr HRo HRn.
claim HkS : SNo k. { exact omega_SNo k Hk. }
claim HrS : SNo r. { exact omega_SNo r Hr. }
claim Hc2S : SNo cur2. { exact omega_SNo cur2 Hcur2. }
claim H1o : 1 :e omega. { exact nat_p_omega 1 nat_1. }
claim Hkr : k + r :e omega. { exact add_SNo_In_omega k Hk r Hr. }
claim Hold : So = 1 + (k + r) + cur2.
{ exact resent_unique Lo Lo2 (1 + (m + 1) + (k + r) + cur2) So (1 + (k + r) + cur2) HSo
        (add_SNo_In_omega 1 H1o ((k + r) + cur2) (add_SNo_In_omega (k + r) Hkr cur2 Hcur2))
        HRo (old_layout_resends_every_index_chunk m Hm (k + r) Hkr cur2 Hcur2 cur h Ix Tr Cur Tr2 Cur2 Lo Lo2
               Hn0 HLo HLo2 HTr). }
claim Hnew : Sn = 1 + r + cur2.
{ exact resent_unique Ln Ln2 (1 + (m + 1) + (k + r) + cur2) Sn (1 + r + cur2) HSn
        (add_SNo_In_omega 1 H1o (r + cur2) (add_SNo_In_omega r Hr cur2 Hcur2))
        HRn (new_layout_resends_later_index_chunks k Hk r Hr m Hm cur Hcur cur2 Hcur2 h Ix Tr Cur Tr2 Cur2 Ln Ln2
               Hcur0 HLn HLn2 HTr). }
rewrite Hold. rewrite Hnew.
rewrite <- add_SNo_assoc k r cur2 HkS HrS Hc2S.
exact add_SNo_com_3_0_1 1 k (r + cur2) SNo_1 HkS (SNo_add_SNo r cur2 HrS Hc2S).
Qed.

End PromptIndexSplit.
