/-
  Lemma 3.2 (Elementary mod-2 / mod-3 conjugation-injection bound for V_J^*(m)).

  Pure Lean 4 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Conjugate
import PartitionParity.Transfer
import PartitionParity.Lemma1

namespace PartitionParity

def isVBool (J : Nat) (nu : List Nat) : Bool :=
  (List.range (J - 1)).all (fun d => decide (mult nu (d + 2) ≤ 1)) &&
  decide (mult nu 1 ≤ nu.headD 0 / 2 + 1)

def VSet (J m : Nat) : List (List Nat) :=
  (allPartitions m).filter (isVBool J)

def cardV (J m : Nat) : Nat := (VSet J m).length

theorem mem_VSet_props {J m : Nat} {nu : List Nat} (h : nu ∈ VSet J m) :
    IsPartition m nu ∧
    (∀ i, 2 ≤ i → i ≤ J → mult nu i ≤ 1) ∧
    mult nu 1 ≤ nu.headD 0 / 2 + 1 := by
  rw [VSet, List.mem_filter] at h
  rcases h with ⟨hmem, hvb⟩
  have hP := (mem_allPartitions_iff m nu).mp hmem
  simp only [isVBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvb
  refine ⟨hP, ?_, hvb.2⟩
  intro i hi2 hiJ
  have := hvb.1 (i - 2) (by rw [List.mem_range]; omega)
  rwa [show i - 2 + 2 = i by omega] at this

def v1Weights (J : Nat) : List Nat :=
  4 :: 9 :: (List.range (J - 3)).map (fun d => 2 * (d + 4))

def solsFrom : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | w :: ws, t =>
    (solsFrom ws t).map (0 :: ·) ++
    if 0 < w ∧ w ≤ t then
      (solsFrom (w :: ws) (t - w)).map (fun qs => (qs.headD 0 + 1) :: qs.tail)
    else []
termination_by ws t => ws.length + t

def c1_V (J t : Nat) : Nat := (solsFrom (v1Weights J) t).length

def v1_V (J T : Nat) : Nat :=
  min (min (c1_V J T) (c1_V J (T + 1))) (min (c1_V J (T + 2)) (c1_V J (T + 3)))

def wdot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, q :: qs => w * q + wdot ws qs

theorem solsFrom_spec (ws : List Nat) (t : Nat) (hpos : ∀ w ∈ ws, 0 < w) :
    (∀ qs ∈ solsFrom ws t, qs.length = ws.length ∧ wdot ws qs = t) ∧
    (solsFrom ws t).Nodup ∧
    (∀ qs, qs.length = ws.length → wdot ws qs = t → qs ∈ solsFrom ws t) := by
  induction ws generalizing t with
  | nil =>
    cases t with
    | zero => simp [solsFrom, wdot]
    | succ _ =>
      refine ⟨by simp [solsFrom], by simp [solsFrom], ?_⟩
      intro qs hl hw; cases qs <;> simp [wdot] at hw hl
  | cons w ws ihw =>
    have hw_pos : 0 < w := hpos w (by simp)
    have hws_pos : ∀ x ∈ ws, 0 < x := fun x hx => hpos x (by simp [hx])
    induction t using Nat.strongRecOn with
    | ind t iht =>
      have ⟨ih_s, ih_nd, ih_c⟩ := ihw t hws_pos
      refine ⟨?_, ?_, ?_⟩
      · intro qs hq
        unfold solsFrom at hq; rw [List.mem_append] at hq
        cases hq with
        | inl h1 =>
          rw [List.mem_map] at h1; rcases h1 with ⟨r, hr, rfl⟩
          have ⟨hl, hd⟩ := ih_s r hr; exact ⟨by simp [hl], by simp [wdot, hd]⟩
        | inr h2 =>
          split at h2
          · rename_i hw
            rw [List.mem_map] at h2; rcases h2 with ⟨r, hr, rfl⟩
            have ⟨hl, hd⟩ := (iht (t - w) (by omega)).1 r hr
            cases r with
            | nil => simp at hl
            | cons q qt =>
              simp only [List.length_cons] at hl
              simp only [List.headD_cons, List.tail_cons, List.length_cons, wdot] at hd ⊢
              exact ⟨by omega, by rw [Nat.mul_succ]; omega⟩
          · simp at h2
      · unfold solsFrom; split
        · rename_i hw
          rw [nodup_append_iff]
          refine ⟨nodup_map_of_inj ih_nd (fun _ _ h => (List.cons.inj h).2), ?_, ?_⟩
          · have ⟨ih_st, ih_ndt, _⟩ := iht (t - w) (by omega)
            have aux_inj : ∀ xs : List (List Nat), xs.Nodup → (∀ l ∈ xs, 0 < l.length) →
                (xs.map (fun qs => (qs.headD 0 + 1) :: qs.tail)).Nodup := by
              intro xs hnd hlp; induction xs with
              | nil => simp
              | cons a r ihr =>
                have ⟨han, hrn⟩ := List.nodup_cons.mp hnd
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hmem => by
                  rw [List.mem_map] at hmem; rcases hmem with ⟨b, hb, heq⟩
                  have ha0 := hlp a (by simp); have hb0 := hlp b (by simp [hb])
                  cases a with | nil => simp at ha0 | cons qa qta =>
                  cases b with | nil => simp at hb0 | cons qb qtb =>
                    simp only [List.headD_cons, List.tail_cons, List.cons.injEq] at heq
                    have : qb = qa := by omega
                    subst this; rw [heq.2] at hb; exact han hb,
                  ihr hrn (fun l hl => hlp l (by simp [hl]))⟩
            exact aux_inj _ ih_ndt (fun l hl => by have := (ih_st l hl).1; simp at this ⊢; omega)
          · intro x hx1 hx2
            rw [List.mem_map] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, he⟩
            have := (List.cons.inj he).1; omega
        · simpa using nodup_map_of_inj ih_nd (fun _ _ h => (List.cons.inj h).2)
      · intro qs hl hw
        cases qs with
        | nil => simp at hl
        | cons q qt =>
          simp only [List.length_cons] at hl
          simp only [wdot] at hw
          unfold solsFrom; rw [List.mem_append]
          cases q with
          | zero => left; rw [List.mem_map]; exact ⟨qt, ih_c qt (by omega) (by simpa using hw), rfl⟩
          | succ q' =>
            right
            have hmul : w * q'.succ = w * q' + w := Nat.mul_succ w q'
            have hwt : w ≤ t := by
              have : w * (q' + 1) = w * q' + w := Nat.mul_succ w q'
              omega
            have hcond : 0 < w ∧ w ≤ t := ⟨hw_pos, hwt⟩
            simp only [hcond, and_self, ↓reduceIte, List.mem_map]
            refine ⟨q' :: qt, ?_, by simp⟩
            refine (iht (t - w) (by omega)).2.2 (q' :: qt) (by simp; omega) ?_
            have hmul' : w * (q' + 1) = w * q' + w := Nat.mul_succ w q'
            change w * q' + wdot ws qt = t - w
            omega

theorem c1_V_step4 (J t : Nat) (ht : 4 ≤ t) : c1_V J (t - 4) ≤ c1_V J t := by
  unfold c1_V v1Weights
  have hunf : solsFrom (4 :: 9 :: (List.range (J - 3)).map (fun d => 2 * (d + 4))) t =
      (solsFrom (9 :: (List.range (J - 3)).map (fun d => 2 * (d + 4))) t).map (0 :: ·) ++
      if 0 < 4 ∧ 4 ≤ t then
        (solsFrom (4 :: 9 :: (List.range (J - 3)).map (fun d => 2 * (d + 4))) (t - 4)).map
          (fun qs => (qs.headD 0 + 1) :: qs.tail)
      else [] := by
    rw [solsFrom]
  rw [hunf, List.length_append]
  have hcond : 0 < 4 ∧ 4 ≤ t := ⟨by omega, ht⟩
  simp only [hcond, and_self, ↓reduceIte, List.length_map]; omega

theorem v1_V_le_c1_V (J T t : Nat) (ht : T ≤ t) : v1_V J T ≤ c1_V J t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h4 : t < T + 4
    · unfold v1_V
      have : t = T ∨ t = T + 1 ∨ t = T + 2 ∨ t = T + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    · exact Nat.le_trans (ih (t - 4) (by omega) (by omega)) (c1_V_step4 J t (by omega))

def partsIn2 (hi u : Nat) : List (List Nat) :=
  (partsLe hi u).filter (fun rho => rho.all (· ≥ 2))

def p2_le (hi u : Nat) : Nat := (partsIn2 hi u).length

def C2_V (J M : Nat) : Nat :=
  ((List.range ((M - 1) / 2 + 1)).map (fun u => p2_le (J - 1) u)).sum

def allParts2UpTo (J M : Nat) : List (List Nat) :=
  (List.range ((M - 1) / 2 + 1)).flatMap (fun u => partsIn2 (J - 1) u)

theorem allParts2UpTo_length (J M : Nat) : (allParts2UpTo J M).length = C2_V J M := by
  unfold allParts2UpTo C2_V p2_le
  have aux : ∀ us : List Nat,
      (us.flatMap (fun u => partsIn2 (J - 1) u)).length =
      (us.map (fun u => (partsIn2 (J - 1) u).length)).sum := by
    intro us; induction us with | nil => simp | cons _ _ ih => simp [ih]
  exact aux _

theorem allParts2UpTo_nodup (J M : Nat) : (allParts2UpTo J M).Nodup := by
  have aux : ∀ us : List Nat, us.Nodup → (us.flatMap (fun u => partsIn2 (J - 1) u)).Nodup := by
    intro us hnd; induction us with
    | nil => simp
    | cons u us ih =>
      have ⟨hunot, husnd⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]; rw [nodup_append_iff]
      refine ⟨(partsLe_nodup _ _).filter _, ih husnd, fun r hr1 hr2 => by
        rw [List.mem_flatMap] at hr2; rcases hr2 with ⟨u', hu', hr2'⟩
        have h1 := ((mem_partsLe_iff _ u r).mp (List.mem_filter.mp hr1).1).1.1
        have h2 := ((mem_partsLe_iff _ u' r).mp (List.mem_filter.mp hr2').1).1.1
        exact hunot (by rw [← h1, h2]; exact hu')⟩
  exact aux _ (nodup_range' _)

def expandV1 (J : Nat) (qs : List Nat) : List Nat :=
  List.replicate (2 * qs.getD 0 0) 2 ++
  List.replicate (3 * qs.getD 1 0) 3 ++
  (List.range (J - 3)).flatMap (fun d => List.replicate (2 * qs.getD (d + 2) 0) (d + 4))

def lemma2Case1Map (J : Nat) (nu qs : List Nat) : List Nat :=
  sortDesc (nu.tail ++ expandV1 J qs)

theorem expandV1_sum (J : Nat) (qs : List Nat) (hlen : qs.length = (v1Weights J).length) :
    (expandV1 J qs).sum = wdot (v1Weights J) qs := by
  unfold expandV1
  unfold v1Weights at hlen ⊢
  cases qs with
  | nil => simp at hlen
  | cons q2 rest => cases rest with
    | nil => simp at hlen
    | cons q3 qs4 =>
      have hlen4 : qs4.length = J - 3 := by simp at hlen; omega
      have htail_sum :
          ((List.range (J - 3)).flatMap (fun d => List.replicate (2 * qs4.getD d 0) (d + 4))).sum =
          wdot ((List.range (J - 3)).map (fun d => 2 * (d + 4))) qs4 := by
        have aux : ∀ (base : Nat) (xs : List Nat),
            ((List.range xs.length).flatMap (fun d => List.replicate (2 * xs.getD d 0) (d + base))).sum =
            wdot ((List.range xs.length).map (fun d => 2 * (d + base))) xs := by
          intro base xs; induction xs generalizing base with
          | nil => simp [wdot]
          | cons q xs ih =>
            rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, sum_append,
                List.map_cons, wdot, sum_replicate]
            have h1 : (2 * q) * (0 + base) = 2 * (0 + base) * q := by
              rw [Nat.zero_add, Nat.mul_assoc 2 q base, Nat.mul_comm q base, ← Nat.mul_assoc 2 base q]
            simp only [List.getD_cons_zero, List.flatMap_map, List.map_map]
            have hc1 : (fun d => List.replicate (2 * (q :: xs).getD (d + 1) 0) (d + 1 + base)) =
                       (fun d => List.replicate (2 * xs.getD d 0) (d + (base + 1))) := by
              funext d; simp; congr 1; omega
            have hc2 : ((fun d => 2 * (d + base)) ∘ Nat.succ) =
                       (fun d => 2 * (d + (base + 1))) := by
              funext d; simp; omega
            rw [hc1, hc2, ih (base + 1)]
            simp only [Nat.zero_add] at h1 ⊢
            omega
        have := aux 4 qs4; rwa [hlen4] at this
      simp only [sum_append, sum_replicate, List.getD_cons_zero,
        List.getD_cons_succ, wdot]
      rw [show 2 * q2 * 2 = 4 * q2 by omega, show 3 * q3 * 3 = 9 * q3 by omega, htail_sum]; omega

theorem expandV1_count (J : Nat) (qs : List Nat) (i : Nat) (hi2 : 2 ≤ i) (hiJ : i ≤ J) :
    (expandV1 J qs).count i =
      if i = 2 then 2 * qs.getD 0 0
      else if i = 3 then 3 * qs.getD 1 0
      else 2 * qs.getD (i - 2) 0 := by
  unfold expandV1
  rw [List.count_append, List.count_append, List.count_replicate, List.count_replicate]
  have hflat : ((List.range (J - 3)).flatMap
      (fun d => List.replicate (2 * qs.getD (d + 2) 0) (d + 4))).count i =
      if 4 ≤ i then 2 * qs.getD (i - 2) 0 else 0 := by
    have aux : ∀ (ds : List Nat), ds.Nodup →
        (ds.flatMap (fun d => List.replicate (2 * qs.getD (d + 2) 0) (d + 4))).count i =
        if (i - 4) ∈ ds ∧ 4 ≤ i then 2 * qs.getD (i - 2) 0 else 0 := by
      intro ds hnd; induction ds with
      | nil => simp
      | cons d ds ih =>
        have ⟨hnot, hdnd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hdnd]
        by_cases heq : d + 4 = i
        · have hi4 : 4 ≤ i := by omega
          have hdi : d = i - 4 := by omega
          subst hdi
          have hnot' : ¬((i - 4) ∈ ds ∧ 4 ≤ i) := fun h => hnot h.1
          simp [heq, hi4, hnot', show i - 4 + 2 = i - 2 by omega]
          exact fun hm => False.elim (hnot hm)
        · have hne : (d + 4 == i) = false := by simpa using heq
          have hiff : ((i - 4) ∈ d :: ds ∧ 4 ≤ i) ↔ ((i - 4) ∈ ds ∧ 4 ≤ i) := by
            simp only [List.mem_cons]; constructor
            · rintro ⟨h1 | h2, h4⟩
              · exfalso; omega
              · exact ⟨h2, h4⟩
            · rintro ⟨h2, h4⟩; exact ⟨Or.inr h2, h4⟩
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          by_cases hc : (i - 4) ∈ ds ∧ 4 ≤ i
          · simp only [hc, ↓reduceIte, hiff.mpr hc]
          · simp only [hc, ↓reduceIte, show ¬((i - 4) ∈ d :: ds ∧ 4 ≤ i) from fun h => hc (hiff.mp h)]
    rw [aux (List.range (J - 3)) (nodup_range' _)]
    have hcond : (i - 4 ∈ List.range (J - 3) ∧ 4 ≤ i) ↔ 4 ≤ i := by simp [List.mem_range]; omega
    by_cases hc : 4 ≤ i
    · simp [hc, hcond.mpr hc]
    · simp [hc, show ¬(i - 4 ∈ List.range (J - 3) ∧ 4 ≤ i) from fun h => hc (hcond.mp h)]
  rw [hflat]
  by_cases h2 : i = 2
  · subst h2; simp
  · by_cases h3 : i = 3
    · subst h3; simp
    · simp [h2, h3, show 4 ≤ i by omega, show 2 ≠ i by omega, show 3 ≠ i by omega]

def lemma2Case2Map (J : Nat) (nu rho : List Nat) : List Nat :=
  let mu := conj nu
  let cr := conj rho
  let lifted := (List.range (J - 1)).map (fun i => mu.getD i 0 + 2 * cr.getD i 0)
  sortDesc (lifted ++ [mu.getD (J - 1) 0, mu.getD J 0 - 2 * rho.sum] ++ mu.drop (J + 1))

def lemma2Case2Inv (J : Nat) (tau : List Nat) (b : Bool) : List Nat × List Nat :=
  let rho := (List.range (J - 2)).reverse.flatMap
    (fun d => List.replicate ((tau.getD (d + 1) 0 - tau.getD (d + 2) 0) / 2) (d + 2))
  let cr := conj rho
  let muPref := (List.range (J - 1)).map (fun i => tau.getD i 0 - 2 * cr.getD i 0)
  let muJm1 := tau.getD (J - 1) 0
  let muJ := if b then muJm1 - 1 else muJm1
  let tail := (tau.drop J).erase (muJ - 2 * rho.sum)
  (conj (muPref ++ [muJm1, muJ] ++ tail), rho)

theorem lemma2_case2_map_and_inv {J T m : Nat} {nu rho : List Nat}
    (hJ : 4 ≤ J) (hT : J + 1 ≤ T) (_hm : 1 ≤ m)
    (hnu : nu ∈ VSet J m) (hle : nu.headD 0 < T)
    (hM : 1 ≤ ceilDiv m (T - 1) - (T + 1) / 2 - (J - 1))
    (hrho : rho ∈ allParts2UpTo J (ceilDiv m (T - 1) - (T + 1) / 2 - (J - 1))) :
    IsPartition m (lemma2Case2Map J nu rho) ∧
    lemma2Case2Inv J (lemma2Case2Map J nu rho) (decide (mult nu J = 1)) = (nu, rho) := by
  let L := ceilDiv m (T - 1)
  let M := L - (T + 1) / 2 - (J - 1)
  have ⟨hPnu, hmult, hm1⟩ := mem_VSet_props hnu
  simp only [allParts2UpTo, List.mem_flatMap, List.mem_range] at hrho
  rcases hrho with ⟨u, huM, hrho_in⟩
  rw [partsIn2, List.mem_filter] at hrho_in
  have ⟨hPrho, hrho_le⟩ := (mem_partsLe_iff (J - 1) u rho).mp hrho_in.1
  have hrho_ge2 : ∀ x ∈ rho, 2 ≤ x := fun x hx => by simpa using (List.all_eq_true.mp hrho_in.2) x hx
  have h2u_lt_M : 2 * rho.sum < M := by rw [hPrho.1]; omega
  let mu := conj nu
  have hPmu : IsPartition m mu := conj_isPartition hPnu
  have hmu0_ge : L ≤ mu.getD 0 0 := ceilDiv_le_conj_zero (by omega : 2 ≤ T) hPnu (fun x hx => by
    cases nu with | nil => simp at hx | cons a _ =>
      simp only [List.headD_cons] at hle
      cases List.mem_cons.mp hx with
      | inl h => subst h; omega
      | inr h => have := (List.pairwise_cons.mp hPnu.2.2).1 x h; omega)
  have hgap0 : mu.getD 0 0 ≤ (T + 1) / 2 + mu.getD 1 0 := by
    have hs : mu.getD 0 0 = mult nu 1 + mu.getD 1 0 := conj_getD_sub hPnu.2.2 0
    have : nu.headD 0 / 2 + 1 ≤ (T + 1) / 2 := by omega
    omega
  have hgap_chain : ∀ k : Nat, 1 ≤ k → k ≤ J → mu.getD 1 0 ≤ (k - 1) + mu.getD k 0 := by
    intro k hk1 hkJ; induction k with
    | zero => omega
    | succ k' ih =>
      by_cases h1 : k' = 0
      · subst h1; simp
      · have ih' := ih (by omega) (by omega)
        have hs : mu.getD k' 0 = mult nu (k' + 1) + mu.getD (k' + 1) 0 := conj_getD_sub hPnu.2.2 k'
        have hm' := hmult (k' + 1) (by omega) (by omega)
        omega
  have hmuJ_ge : M ≤ mu.getD J 0 := by have := hgap_chain J (by omega) (Nat.le_refl J); omega
  have hmu_len_ge : J + 1 ≤ mu.length := by
    cases Nat.lt_or_ge mu.length (J + 1) with
    | inr hle' => exact hle'
    | inl hlt =>
      have hz : mu.getD J 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      omega
  have h2u_lt_muJ : 2 * rho.sum < mu.getD J 0 := by omega
  let cr := conj rho
  have hcr_sum : ((List.range (J - 1)).map (fun i => cr.getD i 0)).sum = rho.sum := by
    have hmap : (List.range (J - 1)).map (fun i => (conj rho).getD i 0) =
        (List.range (J - 1)).map (fun i => rho.countP (fun x => decide (i < x))) := by
      apply List.map_congr_left; intro i _; exact conj_getD hPrho.2.2 i
    rw [hmap, sum_range_countP_gt (J - 1) rho hrho_le]
  let lifted := (List.range (J - 1)).map (fun i => mu.getD i 0 + 2 * cr.getD i 0)
  let tail_raw := (mu.getD J 0 - 2 * rho.sum) :: mu.drop (J + 1)
  let sorted_tail := sortDesc tail_raw
  have hmu_split : (List.range (J - 1)).map (fun i => mu.getD i 0) ++
      [mu.getD (J - 1) 0, mu.getD J 0] ++ mu.drop (J + 1) = mu := by
    apply list_eq_of_length_getD; · simp; omega
    · intro i hi
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
        List.length_nil, List.length_drop] at hi
      by_cases h1 : i < J - 1
      · have hi_pref : i < ((List.range (J - 1)).map (fun i => mu.getD i 0)).length := by simp [h1]
        have hi_mid : i < ((List.range (J - 1)).map (fun i => mu.getD i 0) ++ [mu.getD (J - 1) 0, mu.getD J 0]).length := by
          simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_mid,
            List.getElem?_append_left hi_pref, List.getElem?_map, List.getElem?_range h1]
        simp [List.getD_eq_getElem?_getD]
      · by_cases h2 : i = J - 1
        · have hi_mid : i < ((List.range (J - 1)).map (fun i => mu.getD i 0) ++ [mu.getD (J - 1) 0, mu.getD J 0]).length := by
            simp; omega
          rw [h2, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              List.getElem?_append_right (by simp)]
          simp [List.getD_eq_getElem?_getD]
        · by_cases h3 : i = J
          · have hi_mid : i < ((List.range (J - 1)).map (fun i => mu.getD i 0) ++ [mu.getD (J - 1) 0, mu.getD J 0]).length := by
              simp; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_mid,
                List.getElem?_append_right (by simp; omega)]
            have hidx : i - ((List.range (J - 1)).map (fun i => mu.getD i 0)).length = 1 := by simp; omega
            rw [hidx, h3]
            rfl
          · have hge : ((List.range (J - 1)).map (fun i => mu.getD i 0) ++ [mu.getD (J - 1) 0, mu.getD J 0]).length ≤ i := by
              simp; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.getElem?_drop]
            have hidx : J + 1 + (i - ((List.range (J - 1)).map (fun i => mu.getD i 0) ++ [mu.getD (J - 1) 0, mu.getD J 0]).length) = i := by
              simp; omega
            rw [hidx, List.getD_eq_getElem?_getD]
  have hget_mono : ∀ i j : Nat, i ≤ j → mu.getD j 0 ≤ mu.getD i 0 := fun i j hij => by
    rw [conj_getD hPnu.2.2 i, conj_getD hPnu.2.2 j]; exact countP_gt_mono hij
  have hcr_mono : ∀ i j : Nat, i ≤ j → cr.getD j 0 ≤ cr.getD i 0 := fun i j hij => by
    rw [conj_getD hPrho.2.2 i, conj_getD hPrho.2.2 j]; exact countP_gt_mono hij
  have hlifted_pw : (lifted ++ [mu.getD (J - 1) 0]).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, fun x hx y hy => by
      simp at hy; subst hy; simp only [lifted, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have h := hget_mono i (J - 1) (by omega)
      rw [← List.getD_eq_getElem?_getD]
      omega⟩
    simp only [lifted]; rw [List.pairwise_map]
    refine (pairwise_lt_range _).imp fun {i j} hij => by
      have := hget_mono i j (Nat.le_of_lt hij); have := hcr_mono i j (Nat.le_of_lt hij); omega
  have htail_le : ∀ x ∈ sorted_tail, x ≤ mu.getD (J - 1) 0 := fun x hx => by
    cases List.mem_cons.mp ((sortDesc_perm tail_raw).subset hx) with
    | inl he => subst he; have := hget_mono (J - 1) J (by omega); omega
    | inr hm' =>
      rw [List.mem_iff_getElem] at hm'; rcases hm' with ⟨k, hk, rfl⟩
      have hlt : J + 1 + k < mu.length := by simp [List.length_drop] at hk; omega
      have heq : (mu.drop (J + 1))[k] = mu.getD (J + 1 + k) 0 := by
        rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rfl
      rw [heq]; exact hget_mono (J - 1) (J + 1 + k) (by omega)
  have htau_eq : lemma2Case2Map J nu rho = (lifted ++ [mu.getD (J - 1) 0]) ++ sorted_tail := by
    unfold lemma2Case2Map
    have hperm : (lifted ++ [mu.getD (J - 1) 0, mu.getD J 0 - 2 * rho.sum] ++ mu.drop (J + 1)).Perm
        ((lifted ++ [mu.getD (J - 1) 0]) ++ sorted_tail) := by
      rw [show lifted ++ [mu.getD (J - 1) 0, mu.getD J 0 - 2 * rho.sum] ++ mu.drop (J + 1) =
          (lifted ++ [mu.getD (J - 1) 0]) ++ tail_raw by simp [tail_raw, List.append_assoc]]
      exact (sortDesc_perm tail_raw).symm.append_left (lifted ++ [mu.getD (J - 1) 0])
    have hpw_rhs : ((lifted ++ [mu.getD (J - 1) 0]) ++ sorted_tail).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨hlifted_pw, sortDesc_pairwise tail_raw, fun x hx y hy => ?_⟩
      have hxge : mu.getD (J - 1) 0 ≤ x := by
        cases List.mem_append.mp hx with
        | inl h1 => simp only [lifted, List.mem_map, List.mem_range] at h1
                    rcases h1 with ⟨i, hi, rfl⟩; have := hget_mono i (J - 1) (by omega); omega
        | inr h2 => rw [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
      exact Nat.le_trans (htail_le y hy) hxge
    exact sortDesc_eq_of_perm_pairwise ((sortDesc_perm _).trans hperm) (sortDesc_pairwise _) hpw_rhs
  have hsum_tau : (lemma2Case2Map J nu rho).sum = m := by
    rw [htau_eq, sum_append, sum_append, perm_sum_eq (sortDesc_perm tail_raw)]
    have hl_sum : lifted.sum = ((List.range (J - 1)).map (fun i => mu.getD i 0)).sum + 2 * rho.sum := by
      have hadd : ∀ rs : List Nat,
          (rs.map (fun i => mu.getD i 0 + 2 * cr.getD i 0)).sum =
          (rs.map (fun i => mu.getD i 0)).sum + 2 * (rs.map (fun i => cr.getD i 0)).sum := by
        intro rs; induction rs with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      simp only [lifted, hadd, hcr_sum]
    have hmu_sum : ((List.range (J - 1)).map (fun i => mu.getD i 0)).sum +
        mu.getD (J - 1) 0 + mu.getD J 0 + (mu.drop (J + 1)).sum = m := by
      have := congrArg List.sum hmu_split
      simp only [sum_append, List.sum_cons, List.sum_nil] at this
      rw [hPmu.1] at this; omega
    simp only [sum_singleton, tail_raw, List.sum_cons, List.sum_nil, hl_sum]; omega
  have hpos_tau : ∀ x ∈ lemma2Case2Map J nu rho, 0 < x := by
    rw [htau_eq]; intro x hx
    cases List.mem_append.mp hx with
    | inl h1 => cases List.mem_append.mp h1 with
      | inl hl => simp only [lifted, List.mem_map, List.mem_range] at hl
                  rcases hl with ⟨i, hi, rfl⟩; have := hget_mono i J (by omega); omega
      | inr hh => rw [List.mem_singleton] at hh; subst hh; have := hget_mono (J - 1) J (by omega); omega
    | inr ht =>
      cases List.mem_cons.mp ((sortDesc_perm tail_raw).subset ht) with
      | inl he => subst he; omega
      | inr hm' => exact hPmu.2.1 x (List.mem_of_mem_drop hm')
  refine ⟨⟨hsum_tau, hpos_tau, by unfold lemma2Case2Map; exact sortDesc_pairwise _⟩, ?_⟩
  let tau := (lifted ++ [mu.getD (J - 1) 0]) ++ sorted_tail
  have hl_len : lifted.length = J - 1 := by simp [lifted]
  have hpref_len : (lifted ++ [mu.getD (J - 1) 0]).length = J := by simp [lifted]; omega
  have hget_tau_l : ∀ i, i < J - 1 → tau.getD i 0 = mu.getD i 0 + 2 * cr.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : i < (lifted ++ [mu.getD (J - 1) 0]).length),
        List.getElem?_append_left (by omega : i < lifted.length)]
    simp only [lifted, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rfl
  have hget_tau_Jm1 : tau.getD (J - 1) 0 = mu.getD (J - 1) 0 := by
    rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : J - 1 < (lifted ++ [mu.getD (J - 1) 0]).length),
        List.getElem?_append_right (by omega : lifted.length ≤ J - 1), hl_len, Nat.sub_self]
    rfl
  have hdrop_tau : tau.drop J = sorted_tail := by
    have h := List.drop_left (lifted ++ [mu.getD (J - 1) 0]) sorted_tail
    rwa [hpref_len] at h
  have hmult_rec : ∀ d, d < J - 2 →
      (tau.getD (d + 1) 0 - tau.getD (d + 2) 0) / 2 = mult rho (d + 2) := fun d hd => by
    have h1 := hget_tau_l (d + 1) (by omega)
    have h2 : tau.getD (d + 2) 0 = mu.getD (d + 2) 0 + 2 * cr.getD (d + 2) 0 := by
      by_cases hlt : d + 2 < J - 1
      · exact hget_tau_l (d + 2) hlt
      · rw [show d + 2 = J - 1 by omega, hget_tau_Jm1]
        have hcrz : cr.getD (J - 1) 0 = 0 := by
          rw [conj_getD hPrho.2.2 (J - 1)]
          exact countP_gt_eq_zero_of_head_le hPrho.2.2 (by
            cases rho with | nil => simp | cons a _ => simp only [List.headD_cons]; exact hrho_le a (by simp))
        rw [hcrz]; simp
    have hmu_sub : mu.getD (d + 1) 0 = mult nu (d + 2) + mu.getD (d + 2) 0 :=
      conj_getD_sub hPnu.2.2 (d + 1)
    have hmu_m := hmult (d + 2) (by omega) (by omega)
    have hcr_sub : cr.getD (d + 1) 0 = mult rho (d + 2) + cr.getD (d + 2) 0 :=
      conj_getD_sub hPrho.2.2 (d + 1)
    have hdiff : tau.getD (d + 1) 0 - tau.getD (d + 2) 0 = mult nu (d + 2) + 2 * mult rho (d + 2) := by
      rw [h1, h2, hmu_sub, hcr_sub]; omega
    rw [hdiff]; omega
  have hrho_rec : (List.range (J - 2)).reverse.flatMap
      (fun d => List.replicate ((tau.getD (d + 1) 0 - tau.getD (d + 2) 0) / 2) (d + 2)) = rho := by
    let rho' := (List.range (J - 2)).reverse.flatMap
      (fun d => List.replicate ((tau.getD (d + 1) 0 - tau.getD (d + 2) 0) / 2) (d + 2))
    have hpw' : rho'.Pairwise (· ≥ ·) := by
      have aux : ∀ ds : List Nat, ds.Pairwise (· > ·) →
          (ds.flatMap (fun d => List.replicate ((tau.getD (d + 1) 0 - tau.getD (d + 2) 0) / 2) (d + 2))).Pairwise (· ≥ ·) := by
        intro ds hpw_ds; induction ds with
        | nil => simp
        | cons d ds ih =>
          have ⟨hd, hds⟩ := List.pairwise_cons.mp hpw_ds
          rw [List.flatMap_cons, List.pairwise_append]
          have hpw_rep : ∀ n a : Nat, (List.replicate n a).Pairwise (· ≥ ·) := by
            intro n a; induction n with
            | zero => simp
            | succ n ih =>
              simp only [List.replicate_succ]
              exact List.Pairwise.cons (fun x hx => by rw [List.mem_replicate] at hx; omega) ih
          refine ⟨hpw_rep _ _, ih hds, fun x hx y hy => by
            rw [List.mem_replicate] at hx; rw [List.mem_flatMap] at hy
            rcases hy with ⟨d', hd', hy'⟩; rw [List.mem_replicate] at hy'
            have := hd d' hd'; omega⟩
      exact aux _ (by rw [List.pairwise_reverse]; exact pairwise_lt_range _)
    have hperm' : rho'.Perm rho := by
      rw [perm_iff_count']; intro a
      have aux : ∀ ds : List Nat, ds.Nodup →
          (ds.flatMap (fun d => List.replicate ((tau.getD (d + 1) 0 - tau.getD (d + 2) 0) / 2) (d + 2))).count a =
          if (a - 2) ∈ ds ∧ 2 ≤ a then (tau.getD (a - 1) 0 - tau.getD a 0) / 2 else 0 := by
        intro ds hnd; induction ds with
        | nil => simp
        | cons d ds ih =>
          have ⟨hnot, hdnd⟩ := List.nodup_cons.mp hnd
          rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hdnd]
          by_cases heq : d + 2 = a
          · have ha2 : 2 ≤ a := by omega
            have hda : d = a - 2 := by omega
            subst hda
            have hnot2 : ¬((a - 2) ∈ ds ∧ 2 ≤ a) := fun h => hnot h.1
            simp only [List.mem_cons, true_or, ha2, and_self, ↓reduceIte,
              show a - 2 + 2 = a by omega, beq_self_eq_true,
              show a - 2 + 1 = a - 1 by omega]
            rw [if_neg (fun h => hnot h.1), Nat.add_zero]
          · have hne : (d + 2 == a) = false := by simpa using heq
            have hiff : ((a - 2) ∈ d :: ds ∧ 2 ≤ a) ↔ ((a - 2) ∈ ds ∧ 2 ≤ a) := by
              simp only [List.mem_cons]; constructor
              · rintro ⟨h1 | h2, ha⟩
                · exfalso; omega
                · exact ⟨h2, ha⟩
              · rintro ⟨h2, ha⟩; exact ⟨Or.inr h2, ha⟩
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            by_cases hc : (a - 2) ∈ ds ∧ 2 ≤ a
            · simp only [hc, ↓reduceIte, hiff.mpr hc]
            · simp only [hc, ↓reduceIte, show ¬((a - 2) ∈ d :: ds ∧ 2 ≤ a) from fun h => hc (hiff.mp h)]
      rw [show rho'.count a = _ from aux _ (List.pairwise_reverse.mpr ((pairwise_lt_range _).imp fun h => Nat.ne_of_gt h))]
      have hmem_iff : ((a - 2) ∈ (List.range (J - 2)).reverse ∧ 2 ≤ a) ↔ (2 ≤ a ∧ a ≤ J - 1) := by
        simp [List.mem_reverse, List.mem_range]; omega
      by_cases hrange : 2 ≤ a ∧ a ≤ J - 1
      · simp only [hmem_iff.mpr hrange, hrange, and_self, ↓reduceIte]
        have := hmult_rec (a - 2) (by omega)
        rwa [show a - 2 + 1 = a - 1 by omega, show a - 2 + 2 = a by omega] at this
      · simp only [show ¬((a - 2) ∈ (List.range (J - 2)).reverse ∧ 2 ≤ a) from fun h => hrange (hmem_iff.mp h),
          hrange, ↓reduceIte]
        symm; apply List.count_eq_zero.mpr; intro hm'
        have := hrho_ge2 a hm'; have := hrho_le a hm'; omega
    exact sortDesc_eq_of_perm_pairwise hperm' hpw' hPrho.2.2
  show lemma2Case2Inv J (lemma2Case2Map J nu rho) (decide (mult nu J = 1)) = (nu, rho)
  rw [htau_eq]
  unfold lemma2Case2Inv
  simp only [hrho_rec, hget_tau_Jm1, hdrop_tau]
  have hpref_rec : (List.range (J - 1)).map (fun i => tau.getD i 0 - 2 * cr.getD i 0) =
      (List.range (J - 1)).map (fun i => mu.getD i 0) := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; rw [hget_tau_l i hi]; omega
  have hmuJ_rec : (if decide (mult nu J = 1) then mu.getD (J - 1) 0 - 1 else mu.getD (J - 1) 0) =
      mu.getD J 0 := by
    have hs : mu.getD (J - 1) 0 = mult nu J + mu.getD J 0 := by
      have := conj_getD_sub hPnu.2.2 (J - 1)
      rwa [show J - 1 + 1 = J by omega] at this
    have hmj := hmult J (by omega) (Nat.le_refl J)
    by_cases h1 : mult nu J = 1
    · have : decide (mult nu J = 1) = true := by simp [h1]
      rw [this]; simp only [↓reduceIte]; omega
    · have : decide (mult nu J = 1) = false := by simp [h1]
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  rw [hpref_rec, hmuJ_rec]
  have herase_eq : sorted_tail.erase (mu.getD J 0 - 2 * rho.sum) = mu.drop (J + 1) :=
    sortDesc_eq_of_perm_pairwise
      (by simpa [tail_raw, sorted_tail] using (sortDesc_perm tail_raw).erase (mu.getD J 0 - 2 * rho.sum))
      ((sortDesc_pairwise tail_raw).sublist (List.erase_sublist _ _))
      (hPmu.2.2.sublist (List.drop_sublist _ _))
  rw [herase_eq, hmu_split, conj_involutive hPnu.2.1 hPnu.2.2]

theorem lemma2_V_bound (J T m : Nat) (hJ : 4 ≤ J) (hT : J + 1 ≤ T) (hm : 1 ≤ m)
    (hM : 1 ≤ ceilDiv m (T - 1) - (T + 1) / 2 - (J - 1)) :
    cardV J m * (v1_V J T * C2_V J (ceilDiv m (T - 1) - (T + 1) / 2 - (J - 1))) ≤
      (C2_V J (ceilDiv m (T - 1) - (T + 1) / 2 - (J - 1)) + 2 * v1_V J T) * p m := by
  let L := ceilDiv m (T - 1)
  let M := L - (T + 1) / 2 - (J - 1)
  let V := VSet J m
  let B1 := V.filter (fun nu => decide (T ≤ nu.headD 0))
  let B2 := V.filter (fun nu => decide (nu.headD 0 < T))
  have hsplit : B1.length + B2.length = V.length := by
    have h1 := length_filter_add_not (fun nu : List Nat => decide (T ≤ nu.headD 0)) V
    have hnot : V.filter (fun nu : List Nat => !decide (T ≤ nu.headD 0)) = B2 := by
      apply List.filter_congr; intro nu _
      show (!decide (T ≤ nu.headD 0)) = decide (nu.headD 0 < T)
      cases nu with
      | nil =>
        simp only [List.headD_nil]
        cases h : decide (T ≤ 0) with
        | true => have := of_decide_eq_true h; simp [show ¬(0 < T) by omega]
        | false => have := of_decide_eq_false h; simp [show 0 < T by omega]
      | cons a _ =>
        simp only [List.headD_cons]
        cases h : decide (T ≤ a) with
        | true => have := of_decide_eq_true h; simp [show ¬(a < T) by omega]
        | false => have := of_decide_eq_false h; simp [show a < T by omega]
    rwa [hnot] at h1
  have hws_pos : ∀ w ∈ v1Weights J, 0 < w := fun w hw => by
    simp only [v1Weights, List.mem_cons, List.mem_map, List.mem_range] at hw
    rcases hw with rfl | rfl | ⟨_, _, rfl⟩ <;> omega
  have hcase1 : B1.length * v1_V J T ≤ p m := by
    let src1 := B1.flatMap (fun nu => (solsFrom (v1Weights J) (nu.headD 0)).map (nu, ·))
    have hlen_ge : B1.length * v1_V J T ≤ src1.length := by
      have aux : ∀ xs : List (List Nat), (∀ nu ∈ xs, T ≤ nu.headD 0) →
          xs.length * v1_V J T ≤
          (xs.flatMap (fun nu => (solsFrom (v1Weights J) (nu.headD 0)).map (nu, ·))).length := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons nu t ih =>
          have hv := v1_V_le_c1_V J T (nu.headD 0) (hxs nu (by simp))
          have ht := ih (fun x hx => hxs x (by simp [hx]))
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [Nat.succ_mul]
          show t.length * v1_V J T + v1_V J T ≤ c1_V J (nu.headD 0) + _
          omega
      exact aux B1 (fun nu hnu => by simpa using (List.mem_filter.mp hnu).2)
    have hnodup1 : src1.Nodup := by
      have aux : ∀ xs : List (List Nat), xs.Nodup →
          (xs.flatMap (fun nu => (solsFrom (v1Weights J) (nu.headD 0)).map (nu, ·))).Nodup := by
        intro xs hnd; induction xs with
        | nil => simp
        | cons nu t ih =>
          have ⟨hnot, htnd⟩ := List.nodup_cons.mp hnd
          simp only [List.flatMap_cons]; rw [nodup_append_iff]
          refine ⟨nodup_map_of_inj (solsFrom_spec (v1Weights J) (nu.headD 0) hws_pos).2.1 (fun _ _ h => (Prod.mk.inj h).2),
            ih htnd, fun p hp1 hp2 => by
              rw [List.mem_map] at hp1; rcases hp1 with ⟨_, _, rfl⟩
              rw [List.mem_flatMap] at hp2; rcases hp2 with ⟨nu', hnu', hm2⟩
              rw [List.mem_map] at hm2; rcases hm2 with ⟨_, _, he⟩
              have : nu' = nu := (Prod.mk.inj he).1; subst this; exact hnot hnu'⟩
      exact aux B1 (((allPartitions_nodup m).filter _).filter _)
    apply Nat.le_trans hlen_ge; unfold p
    apply length_le_of_inj (fun pair => lemma2Case1Map J pair.1 pair.2) hnodup1
    · intro ⟨nu, qs⟩ hmem
      simp only [src1, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨nu', hnu', qs', hqs', he⟩
      rcases Prod.mk.inj he with ⟨h1, h2⟩; subst h1; subst h2
      rw [List.mem_filter] at hnu'
      have ⟨hP, _, _⟩ := mem_VSet_props hnu'.1
      have hTle : T ≤ nu'.headD 0 := by simpa using hnu'.2
      have ⟨hqlen, hqdot⟩ := (solsFrom_spec (v1Weights J) (nu'.headD 0) hws_pos).1 qs' hqs'
      refine (mem_allPartitions_iff m _).mpr (sortDesc_isPartition ?_ ?_)
      · rw [sum_append, expandV1_sum J qs' hqlen, hqdot]
        cases nu' with | nil => simp at hTle; omega | cons a t =>
          have hsum := hP.1; simp only [List.sum_cons] at hsum; simp only [List.headD_cons, List.tail_cons]; omega
      · intro x hx
        cases List.mem_append.mp hx with
        | inl h1 => exact hP.2.1 x (List.mem_of_mem_tail h1)
        | inr h2 =>
          simp only [expandV1, List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range] at h2
          rcases h2 with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, _, rfl⟩ <;> omega
    · intro ⟨nu1, qs1⟩ h1 ⟨nu2, qs2⟩ h2 heq
      have unpack : ∀ (nu qs : List Nat), (nu, qs) ∈ src1 →
          IsPartition m nu ∧ (∀ i, 2 ≤ i → i ≤ J → mult nu i ≤ 1) ∧ T ≤ nu.headD 0 ∧
          qs.length = (v1Weights J).length ∧ wdot (v1Weights J) qs = nu.headD 0 := by
        intro nu qs hmem
        simp only [src1, List.mem_flatMap, List.mem_map] at hmem
        rcases hmem with ⟨nu', hnu', qs', hqs', he⟩
        rcases Prod.mk.inj he with ⟨h1, h2⟩; subst h1; subst h2
        rw [List.mem_filter] at hnu'
        have ⟨hP, hm', _⟩ := mem_VSet_props hnu'.1
        have ⟨hl, hd⟩ := (solsFrom_spec (v1Weights J) (nu'.headD 0) hws_pos).1 qs' hqs'
        exact ⟨hP, hm', by simpa using hnu'.2, hl, hd⟩
      have ⟨hP1, hm1, hT1, hl1, hd1⟩ := unpack nu1 qs1 h1
      have ⟨hP2, hm2, hT2, hl2, hd2⟩ := unpack nu2 qs2 h2
      have hperm : (nu1.tail ++ expandV1 J qs1).Perm (nu2.tail ++ expandV1 J qs2) := by
        have heq' : sortDesc (nu1.tail ++ expandV1 J qs1) = sortDesc (nu2.tail ++ expandV1 J qs2) := heq
        exact (sortDesc_perm _).symm.trans (heq' ▸ sortDesc_perm _)
      have hqs_eq : qs1 = qs2 := by
        apply list_eq_of_length_getD (by omega); intro idx hidx
        have hlen_eq : (v1Weights J).length = J - 1 := by simp [v1Weights]; omega
        have hi2 : 2 ≤ idx + 2 := by omega
        have hiJ : idx + 2 ≤ J := by omega
        have hcnt_eq := (perm_iff_count'.mp hperm) (idx + 2)
        rw [List.count_append, List.count_append,
            expandV1_count J qs1 (idx + 2) hi2 hiJ, expandV1_count J qs2 (idx + 2) hi2 hiJ] at hcnt_eq
        have ht1 : nu1.tail.count (idx + 2) ≤ 1 := Nat.le_trans ((List.tail_sublist nu1).count_le _) (hm1 _ hi2 hiJ)
        have ht2 : nu2.tail.count (idx + 2) ≤ 1 := Nat.le_trans ((List.tail_sublist nu2).count_le _) (hm2 _ hi2 hiJ)
        cases idx with
        | zero =>
          simp only [Nat.zero_add, ↓reduceIte] at hcnt_eq
          have ht1' : nu1.tail.count 2 ≤ 1 := by simpa using ht1
          have ht2' : nu2.tail.count 2 ≤ 1 := by simpa using ht2
          change qs1.getD 0 0 = qs2.getD 0 0; omega
        | succ idx' => cases idx' with
          | zero =>
            simp only [Nat.zero_add, show 1 + 2 = 3 by omega, show (3 : Nat) ≠ 2 by omega, ↓reduceIte] at hcnt_eq
            have ht1' : nu1.tail.count 3 ≤ 1 := by simpa using ht1
            have ht2' : nu2.tail.count 3 ≤ 1 := by simpa using ht2
            change qs1.getD 1 0 = qs2.getD 1 0; omega
          | succ d =>
            simp only [show d + 1 + 1 + 2 = d + 4 by omega, show d + 4 ≠ 2 by omega,
              show d + 4 ≠ 3 by omega, ↓reduceIte, show d + 4 - 2 = d + 2 by omega] at hcnt_eq
            have ht1' : nu1.tail.count (d + 4) ≤ 1 := by simpa [show d + 1 + 1 + 2 = d + 4 by omega] using ht1
            have ht2' : nu2.tail.count (d + 4) ≤ 1 := by simpa [show d + 1 + 1 + 2 = d + 4 by omega] using ht2
            have : qs1.getD (d + 2) 0 = qs2.getD (d + 2) 0 := by omega
            simpa using this
      subst hqs_eq
      have hhead_eq : nu1.headD 0 = nu2.headD 0 := by rw [← hd1, ← hd2]
      have htail_eq : nu1.tail = nu2.tail :=
        sortDesc_eq_of_perm_pairwise ((perm_append_right_iff').mp hperm) hP1.2.2.tail hP2.2.2.tail
      have hnu_eq : nu1 = nu2 := by
        cases nu1 with
        | nil => simp at hT1; omega
        | cons _ _ => cases nu2 with
          | nil => simp at hT2; omega
          | cons _ _ => simp at hhead_eq htail_eq; rw [hhead_eq, htail_eq]
      exact Prod.ext hnu_eq rfl
  have hcase2 : B2.length * C2_V J M ≤ 2 * p m := by
    let src2 := listProd B2 (allParts2UpTo J M)
    let dst2 := listProd (allPartitions m) [false, true]
    rw [show B2.length * C2_V J M = src2.length by rw [length_listProd, allParts2UpTo_length]]
    rw [show 2 * p m = dst2.length by rw [length_listProd, Nat.mul_comm]; rfl]
    apply length_le_of_inj (fun pair => (lemma2Case2Map J pair.1 pair.2, decide (mult pair.1 J = 1)))
      (nodup_listProd (((allPartitions_nodup m).filter _).filter _) (allParts2UpTo_nodup J M))
    · intro ⟨nu, rho⟩ hmem
      rcases mem_listProd.mp hmem with ⟨hnu', hrho⟩
      rw [List.mem_filter] at hnu'
      have ⟨hP, _⟩ := lemma2_case2_map_and_inv hJ hT hm hnu'.1 (by simpa using hnu'.2) hM hrho
      exact mem_listProd.mpr ⟨(mem_allPartitions_iff m _).mpr hP, by cases decide (mult nu J = 1) <;> simp⟩
    · intro ⟨nu1, rho1⟩ h1 ⟨nu2, rho2⟩ h2 heq
      rcases mem_listProd.mp h1 with ⟨hnu1, hrho1⟩
      rcases mem_listProd.mp h2 with ⟨hnu2, hrho2⟩
      rw [List.mem_filter] at hnu1 hnu2
      have hinv1 := (lemma2_case2_map_and_inv hJ hT hm hnu1.1 (by simpa using hnu1.2) hM hrho1).2
      have hinv2 := (lemma2_case2_map_and_inv hJ hT hm hnu2.1 (by simpa using hnu2.2) hM hrho2).2
      have ⟨htau, hb⟩ := Prod.mk.inj heq
      have hres : lemma2Case2Inv J (lemma2Case2Map J nu1 rho1) (decide (mult nu1 J = 1)) =
                  lemma2Case2Inv J (lemma2Case2Map J nu2 rho2) (decide (mult nu2 J = 1)) := by
        rw [htau, hb]
      rwa [hinv1, hinv2] at hres
  have hc1 := Nat.mul_le_mul_right (C2_V J M) hcase1
  have hc2 := Nat.mul_le_mul_right (v1_V J T) hcase2
  show V.length * (v1_V J T * C2_V J M) ≤ (C2_V J M + 2 * v1_V J T) * p m
  rw [← hsplit, Nat.add_mul, Nat.add_mul]
  rw [show B1.length * (v1_V J T * C2_V J M) = B1.length * v1_V J T * C2_V J M by rw [Nat.mul_assoc]]
  rw [show B2.length * (v1_V J T * C2_V J M) = B2.length * C2_V J M * v1_V J T by
    rw [Nat.mul_comm (v1_V J T) (C2_V J M), Nat.mul_assoc]]
  have hc2' : B2.length * C2_V J M * v1_V J T ≤ 2 * v1_V J T * p m := by
    calc B2.length * C2_V J M * v1_V J T
        ≤ (2 * p m) * v1_V J T := hc2
      _ = 2 * v1_V J T * p m := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.add_le_add (by rwa [Nat.mul_comm (C2_V J M) (p m)]) hc2'

end PartitionParity
