/-
  Proposition 1.4 (exact bijective identities for Q_eu^od,(A)(n)):
    - p_ge 2 r + p (r - 1) = p r  (for r ≥ 1)
    - q_eu_od_A (2 * m + 1) = ∑_{k=0}^{m} (p (m - 2k² - 2k) - p_le (2k) (m - 2k² - 2k))
    - 2 * p m ≤ q_eu_od_A (2 * m + 1) + 4 * p_ge 2 m + m  (for m ≥ 5)

  Pure Lean 4 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Conjugate
import PartitionParity.Transfer

namespace PartitionParity

theorem p_ge2_eq_sub (r : Nat) (hr : 1 ≤ r) : p_ge 2 r + p (r - 1) = p r := by
  let P := allPartitions r
  let has1 := P.filter (fun l => l.contains 1)
  let no1 := P.filter (fun l => !l.contains 1)
  have hsplit : has1.length + no1.length = P.length := length_filter_add_not _ P
  have hno1 : no1.length = p_ge 2 r := by
    unfold p_ge; congr 1; apply List.filter_congr
    intro l hl
    have hP := (mem_allPartitions_iff r l).mp hl
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have hnc : ¬(1 ∈ l) := by simpa [contains_iff_mem'] using h
      apply List.all_eq_true.mpr
      intro x hx
      have hxpos := hP.2.1 x hx
      have hxne : x ≠ 1 := fun he => hnc (he ▸ hx)
      simp only [decide_eq_true_eq]; omega
    · intro h
      have hall := List.all_eq_true.mp h
      by_cases hm : 1 ∈ l
      · have h2 : 2 ≤ 1 := by simpa using hall 1 hm
        omega
      · simp [contains_iff_mem', hm]
  have hhas1 : has1.length = p (r - 1) := by
    unfold p; symm
    apply length_eq_of_inj_surj (fun l => l ++ [1]) (allPartitions_nodup (r - 1)) ((allPartitions_nodup r).filter _)
    · intro l hl
      have hP := (mem_allPartitions_iff (r - 1) l).mp hl
      rw [List.mem_filter]
      refine ⟨(mem_allPartitions_iff r (l ++ [1])).mpr ⟨?_, ?_, ?_⟩, by simp [contains_iff_mem']⟩
      · rw [sum_append, sum_singleton, hP.1]; omega
      · intro x hx
        cases List.mem_append.mp hx with
        | inl h => exact hP.2.1 x h
        | inr h => simp at h; omega
      · rw [List.pairwise_append]
        exact ⟨hP.2.2, List.pairwise_singleton _ _, fun x hx y hy => by simp at hy; subst hy; exact hP.2.1 x hx⟩
    · intro _ _ _ _ heq; exact List.append_cancel_right heq
    · intro w hw
      rw [List.mem_filter] at hw
      rcases hw with ⟨hwP, hwc⟩
      have hP := (mem_allPartitions_iff r w).mp hwP
      have h1in : 1 ∈ w := by simpa [contains_iff_mem'] using hwc
      have hw_ne : w ≠ [] := fun h => by simp [h] at h1in
      have hlast : w.getLast hw_ne = 1 := by
        have hpos := hP.2.1 _ (List.getLast_mem hw_ne)
        have hsplit_w := dropLast_append_getLast' hw_ne
        have hpw := hP.2.2
        rw [← hsplit_w, List.pairwise_append] at hpw
        have hle1 : w.getLast hw_ne ≤ 1 := by
          have : 1 ∈ w.dropLast ++ [w.getLast hw_ne] := by rwa [hsplit_w]
          cases List.mem_append.mp this with
          | inl h => exact hpw.2.2 1 h (w.getLast hw_ne) (by simp)
          | inr h => simp at h; omega
        omega
      refine ⟨w.dropLast, ?_, by have h := dropLast_append_getLast' hw_ne; rwa [hlast] at h⟩
      have hsplit_w := dropLast_append_getLast' hw_ne
      rw [hlast] at hsplit_w
      refine (mem_allPartitions_iff (r - 1) w.dropLast).mpr ⟨?_, ?_, ?_⟩
      · have hs : (w.dropLast ++ [1]).sum = r := by rw [hsplit_w]; exact hP.1
        rw [sum_append, sum_singleton] at hs
        exact show w.dropLast.sum = r - 1 by omega
      · intro x hx; exact hP.2.1 x (by rw [← hsplit_w]; exact List.mem_append_left _ hx)
      · have hpw := hP.2.2; rw [← hsplit_w, List.pairwise_append] at hpw; exact hpw.1
  show p_ge 2 r + p (r - 1) = p r
  have hp_eq : P.length = p r := rfl
  omega

theorem p_le_two (n : Nat) : p_le 2 n = n / 2 + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [p_le_succ_zero]
    | succ m =>
      rw [p_le_succ_succ 1 m]
      have h1 : p_le 1 (m + 1) = 1 := by
        have aux : ∀ t : Nat, p_le 1 t = 1 := by
          intro t; induction t with
          | zero => simp [p_le_succ_zero]
          | succ t' iht => rw [p_le_succ_succ 0 t', p_le_zero]; simp [iht]
        exact aux (m + 1)
      rw [h1]
      by_cases hm : 2 ≤ m + 1
      · simp only [hm, ↓reduceIte]; rw [ih (m - 1) (by omega)]; omega
      · simp only [hm, ↓reduceIte]; omega

theorem p_sub_four_le (m : Nat) (hm : 5 ≤ m) : p m ≤ p (m - 4) + 4 * p_ge 2 m := by
  have s0 := p_ge2_eq_sub m (by omega)
  have s1 := p_ge2_eq_sub (m - 1) (by omega)
  have s2 := p_ge2_eq_sub (m - 2) (by omega)
  have s3 := p_ge2_eq_sub (m - 3) (by omega)
  have e1 : m - 1 - 1 = m - 2 := by omega
  have e2 : m - 2 - 1 = m - 3 := by omega
  have e3 : m - 3 - 1 = m - 4 := by omega
  rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
  have m1 : p_ge 2 (m - 1) ≤ p_ge 2 m := p_ge_mono (by omega) (by omega)
  have m2 : p_ge 2 (m - 2) ≤ p_ge 2 m := p_ge_mono (by omega) (by omega)
  have m3 : p_ge 2 (m - 3) ≤ p_ge 2 m := p_ge_mono (by omega) (by omega)
  omega

/-! ## Descending Staircase Bijection -/

def subDescStair : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, x :: xs => (x - k) :: subDescStair k xs

def addDescStair : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, x :: xs => (x + k) :: addDescStair k xs

theorem subDescStair_length (t : Nat) (xs : List Nat) : (subDescStair t xs).length = xs.length := by
  induction t generalizing xs with
  | zero => simp [subDescStair]
  | succ k ih => cases xs with | nil => simp [subDescStair] | cons _ xs => simp [subDescStair, ih]

theorem addDescStair_length (t : Nat) (xs : List Nat) : (addDescStair t xs).length = xs.length := by
  induction t generalizing xs with
  | zero => simp [addDescStair]
  | succ k ih => cases xs with | nil => simp [addDescStair] | cons _ xs => simp [addDescStair, ih]

theorem subDescStair_addDescStair (t : Nat) (xs : List Nat) :
    subDescStair t (addDescStair t xs) = xs := by
  induction t generalizing xs with
  | zero => simp [subDescStair, addDescStair]
  | succ k ih => cases xs with | nil => simp [subDescStair, addDescStair] | cons _ xs => simp [subDescStair, addDescStair, ih]

theorem addDescStair_sum (t : Nat) : ∀ xs, t ≤ xs.length →
    (addDescStair t xs).sum = xs.sum + t * (t - 1) / 2 := by
  induction t with
  | zero => intro xs _; simp [addDescStair]
  | succ k ih =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons] at hlen
      simp only [addDescStair, List.sum_cons, ih xs (by omega)]
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ j =>
          have h1 : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by
            calc (j + 2) * (j + 1) = (j + 1) * (j + 2) := Nat.mul_comm _ _
              _ = (j + 1) * j + (j + 1) * 2 := Nat.mul_add _ _ _
              _ = (j + 1) * j + 2 * (j + 1) := by rw [Nat.mul_comm (j + 1) 2]
          have h2 : ((j + 1) * j + 2 * (j + 1)) / 2 = (j + 1) * j / 2 + (j + 1) := by
            rw [Nat.add_comm, Nat.mul_add_div (by omega), Nat.add_comm]
          rw [show j + 1 - 1 = j by omega, h1, h2]
      rw [show k + 1 - 1 = k by omega, htri]; omega

theorem addDescStair_preserves_partition (t : Nat) : ∀ xs,
    t ≤ xs.length → (∀ x ∈ xs, 0 < x) → xs.Pairwise (· ≥ ·) →
    (∀ x ∈ addDescStair t xs, 0 < x) ∧
    (addDescStair t xs).Pairwise (· ≥ ·) ∧
    ((addDescStair t xs).take t).Pairwise (· > ·) ∧
    (∀ a ∈ (addDescStair t xs).take t, ∀ b ∈ (addDescStair t xs).drop t, b ≤ a) := by
  induction t with
  | zero => intro xs _ hpos hpw; exact ⟨hpos, hpw, by simp, by simp⟩
  | succ k ih =>
    intro xs hlen hpos hpw
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons] at hlen
      have ⟨hx, hpw_xs⟩ := List.pairwise_cons.mp hpw
      have hx_pos := hpos x (by simp)
      have ⟨hih_pos, hih_pw, hih_take, hih_sep⟩ := ih xs (by omega) (fun y hy => hpos y (by simp [hy])) hpw_xs
      simp only [addDescStair, List.take_succ_cons, List.drop_succ_cons]
      have hhead_ge : ∀ y ∈ addDescStair k xs, y ≤ x + k := by
        intro y hy
        cases k with
        | zero => simp [addDescStair] at hy; have := hx y hy; omega
        | succ j =>
          cases xs with
          | nil => simp at hlen
          | cons x2 xs2 =>
            simp only [addDescStair, List.mem_cons] at hy
            simp only [addDescStair] at hih_pw
            have hx2 := hx x2 (by simp)
            cases hy with
            | inl he => subst he; omega
            | inr hm => have := (List.pairwise_cons.mp hih_pw).1 y hm; omega
      have hhead_gt_take : ∀ y ∈ (addDescStair k xs).take k, y < x + k := by
        intro y hy
        cases k with
        | zero => simp at hy
        | succ j =>
          cases xs with
          | nil => simp at hlen
          | cons x2 xs2 =>
            simp only [addDescStair, List.take_succ_cons, List.mem_cons] at hy
            simp only [addDescStair, List.take_succ_cons] at hih_take
            have hx2 := hx x2 (by simp)
            cases hy with
            | inl he => subst he; omega
            | inr hm => have := (List.pairwise_cons.mp hih_take).1 y hm; omega
      refine ⟨fun y hy => by
        cases List.mem_cons.mp hy with | inl he => subst he; omega | inr hm => exact hih_pos y hm,
        List.Pairwise.cons hhead_ge hih_pw,
        List.Pairwise.cons hhead_gt_take hih_take,
        fun a ha b hb => by
          cases List.mem_cons.mp ha with
          | inl he => subst he; exact hhead_ge b (List.mem_of_mem_drop hb)
          | inr hm => exact hih_sep a hm b hb⟩

theorem subDescStair_preserves_partition (t : Nat) : ∀ xs,
    t ≤ xs.length →
    (∀ x ∈ xs, 0 < x) →
    (xs.take t).Pairwise (· > ·) →
    (xs.drop t).Pairwise (· ≥ ·) →
    (∀ a ∈ xs.take t, ∀ b ∈ xs.drop t, b ≤ a) →
    (∀ x ∈ subDescStair t xs, 0 < x) ∧
    (subDescStair t xs).Pairwise (· ≥ ·) ∧
    (subDescStair t xs).sum + t * (t - 1) / 2 = xs.sum := by
  induction t with
  | zero => intro xs _ hpos _ hpw_d _; simp [subDescStair]; exact ⟨hpos, hpw_d⟩
  | succ k ih =>
    intro xs hlen hpos hpw_t hpw_d hsep
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons] at hlen
      simp only [List.take_succ_cons, List.drop_succ_cons] at hpw_t hpw_d hsep
      have ⟨hx_gt, hxs_gt⟩ := List.pairwise_cons.mp hpw_t
      have ⟨hih_pos, hih_pw, hih_sum⟩ := ih xs (by omega)
        (fun y hy => hpos y (by simp [hy])) hxs_gt hpw_d (fun a ha b hb => hsep a (by simp [ha]) b hb)
      have hhead_ge : ∀ y ∈ subDescStair k xs, y ≤ x - k := by
        intro y hy
        cases k with
        | zero => simp only [subDescStair] at hy; have := hsep x (by simp) y hy; omega
        | succ j =>
          cases xs with
          | nil => simp at hlen
          | cons x2 xs2 =>
            simp only [subDescStair, List.mem_cons] at hy
            simp only [subDescStair] at hih_pw
            have hx2 : x2 < x := hx_gt x2 (by simp)
            cases hy with
            | inl he => subst he; omega
            | inr hm => have := (List.pairwise_cons.mp hih_pw).1 y hm; omega
      have hx_sub_pos : 0 < x - k := by
        cases k with
        | zero => have := hpos x (by simp); omega
        | succ j =>
          cases xs with
          | nil => simp at hlen
          | cons x2 xs2 =>
            have hx2 : x2 < x := hx_gt x2 (by simp)
            have hx2_pos : 0 < x2 - j := hih_pos (x2 - j) (by simp [subDescStair])
            omega
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ j =>
          have h1 : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by
            calc (j + 2) * (j + 1) = (j + 1) * (j + 2) := Nat.mul_comm _ _
              _ = (j + 1) * j + (j + 1) * 2 := Nat.mul_add _ _ _
              _ = (j + 1) * j + 2 * (j + 1) := by rw [Nat.mul_comm (j + 1) 2]
          have h2 : ((j + 1) * j + 2 * (j + 1)) / 2 = (j + 1) * j / 2 + (j + 1) := by
            rw [Nat.add_comm, Nat.mul_add_div (by omega), Nat.add_comm]
          rw [show j + 1 - 1 = j by omega, h1, h2]
      simp only [subDescStair]
      refine ⟨fun y hy => by
        cases List.mem_cons.mp hy with | inl he => subst he; exact hx_sub_pos | inr hm => exact hih_pos y hm,
        List.Pairwise.cons hhead_ge hih_pw, ?_⟩
      simp only [List.sum_cons]
      rw [show k + 1 - 1 = k by omega, htri]; omega

def encodeQeuOdd (k : Nat) (nu : List Nat) : List Nat :=
  let mu := addDescStair (2 * k + 1) nu
  let odds := (mu.take (2 * k + 1)).map (fun a => 2 * a + 1)
  let evens := (mu.drop (2 * k + 1)).map (fun b => 2 * b)
  odds ++ evens

def decodeQeuOdd (lam : List Nat) : Nat × List Nat :=
  let odds := lam.filter (· % 2 == 1)
  let evens := lam.filter (· % 2 == 0)
  let k := odds.length / 2
  let mu := odds.map (fun o => (o - 1) / 2) ++ evens.map (fun e => e / 2)
  (k, subDescStair (2 * k + 1) mu)

theorem encodeQeuOdd_mem_and_inv (m k : Nat) (nu : List Nat)
    (hk : 2 * k * k + 2 * k ≤ m)
    (hP : IsPartition (m - (2 * k * k + 2 * k)) nu)
    (hlen : 2 * k + 1 ≤ nu.length) :
    IsPartition (2 * m + 1) (encodeQeuOdd k nu) ∧
    isQeuOdABool (encodeQeuOdd k nu) = true ∧
    decodeQeuOdd (encodeQeuOdd k nu) = (k, nu) := by
  let t := 2 * k + 1
  let mu := addDescStair t nu
  have hmu_len : mu.length = nu.length := addDescStair_length t nu
  have htri_eq : t * (t - 1) / 2 = 2 * k * k + k := by
    rw [show t - 1 = 2 * k by omega]
    have h2 : (2 * k + 1) * (2 * k) = 2 * (2 * k * k + k) := by
      calc (2 * k + 1) * (2 * k) = (2 * k) * (2 * k) + 2 * k := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * (2 * k * k) + 2 * k := by
            rw [Nat.mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k)]
        _ = 2 * (2 * k * k + k) := by rw [Nat.mul_add]
    rw [h2, Nat.mul_div_right _ (by omega)]
  have hmu_sum : mu.sum = m - k := by
    have hs := addDescStair_sum t nu hlen
    rw [hP.1, htri_eq] at hs
    have : m - (2 * k * k + 2 * k) + (2 * k * k + k) = m - k := by omega
    rw [this] at hs; exact hs
  have ⟨hmu_pos, hmu_pw, hmu_take_gt, hmu_sep⟩ := addDescStair_preserves_partition t nu hlen hP.2.1 hP.2.2
  have hmu_drop_ge : (mu.drop t).Pairwise (· ≥ ·) := hmu_pw.sublist (List.drop_sublist t mu)
  let odds := (mu.take t).map (fun a => 2 * a + 1)
  let evens := (mu.drop t).map (fun b => 2 * b)
  have hodds_len : odds.length = t := by simp [odds, hmu_len]; omega
  have hsum_lam : (odds ++ evens).sum = 2 * m + 1 := by
    have hmap21 : ∀ xs : List Nat, (xs.map (fun a => 2 * a + 1)).sum = 2 * xs.sum + xs.length := by
      intro xs; induction xs with | nil => simp | cons a xs ih => simp [ih]; omega
    have hmap2 : ∀ xs : List Nat, (xs.map (fun b => 2 * b)).sum = 2 * xs.sum := by
      intro xs; induction xs with | nil => simp | cons a xs ih => simp [ih]; omega
    have hsplit : (mu.take t).sum + (mu.drop t).sum = mu.sum := by
      rw [← sum_append, List.take_append_drop]
    have htlen : (mu.take t).length = t := by simp [hmu_len]; omega
    simp only [sum_append, odds, evens, hmap21, hmap2, htlen]
    omega
  have hodds_gt : odds.Pairwise (· > ·) := by
    rw [List.pairwise_map]; exact hmu_take_gt.imp (fun h => by omega)
  have hevens_ge : evens.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]; exact hmu_drop_ge.imp (fun h => by omega)
  have hord : ∀ e ∈ evens, ∀ o ∈ odds, e < o := by
    intro e he o ho
    rw [List.mem_map] at he ho
    rcases he with ⟨b, hb, rfl⟩; rcases ho with ⟨a, ha, rfl⟩
    have := hmu_sep a ha b hb; omega
  have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by
    rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; omega
  have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by
    rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; omega
  have hge2_lam : ∀ x ∈ odds ++ evens, 2 ≤ x := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; have := hmu_pos a (List.mem_of_mem_take ha); omega
    | inr h => rw [List.mem_map] at h; rcases h with ⟨b, hb, rfl⟩; have := hmu_pos b (List.mem_of_mem_drop hb); omega
  have hpw_lam : (odds ++ evens).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    exact ⟨hodds_gt.imp Nat.le_of_lt, hevens_ge, fun o ho e he => Nat.le_of_lt (hord e he o ho)⟩
  have hf_odd : (odds ++ evens).filter (· % 2 == 1) = odds := by
    rw [List.filter_append, filter_eq_of_all (fun x hx => by simp [hodds_odd x hx]),
        filter_eq_nil_of_all_false (fun x hx => by have := hevens_even x hx; simp; omega)]
    simp
  have hf_even : (odds ++ evens).filter (· % 2 == 0) = evens := by
    rw [List.filter_append, filter_eq_nil_of_all_false (fun x hx => by have := hodds_odd x hx; simp; omega),
        filter_eq_of_all (fun x hx => by simp [hevens_even x hx])]
    simp
  have hodds_nodup : odds.Nodup := hodds_gt.imp (fun h => by omega)
  show IsPartition (2 * m + 1) (odds ++ evens) ∧
       isQeuOdABool (odds ++ evens) = true ∧
       decodeQeuOdd (odds ++ evens) = (k, nu)
  refine ⟨⟨hsum_lam, fun x hx => by have := hge2_lam x hx; omega, hpw_lam⟩, ?_, ?_⟩
  · simp only [isQeuOdABool, Bool.and_eq_true, Bool.and_assoc, List.all_eq_true, decide_eq_true_eq,
      hf_odd, hf_even]
    refine ⟨hge2_lam, (isNonInc_iff_pairwise odds).mpr (hodds_gt.imp Nat.le_of_lt),
      fun x hx => by simpa using nodup_count_eq_one_of_mem hodds_nodup hx,
      fun e he o ho => hord e he o ho⟩
  · simp only [decodeQeuOdd, hf_odd, hf_even, hodds_len]
    rw [show t / 2 = k by omega]
    have ho_map : odds.map (fun o => (o - 1) / 2) = mu.take t := by
      simp only [odds, List.map_map]
      have : ((fun o => (o - 1) / 2) ∘ (fun a => 2 * a + 1)) = id := by funext a; simp
      rw [this, List.map_id]
    have he_map : evens.map (fun e => e / 2) = mu.drop t := by
      simp only [evens, List.map_map]
      have : ((fun e => e / 2) ∘ (fun b => 2 * b)) = id := by funext b; simp
      rw [this, List.map_id]
    rw [ho_map, he_map, List.take_append_drop]
    exact Prod.ext rfl (subDescStair_addDescStair t nu)

/-- Exact formula for `q_eu_od_A (2 * m + 1)` (Proposition 1.4, equation (1.5)). -/
theorem q_eu_od_odd_formula (m : Nat) :
    q_eu_od_A (2 * m + 1) =
      ((List.range (m + 1)).map (fun k =>
        let s := 2 * k * k + 2 * k
        if s ≤ m then p (m - s) - p_le (2 * k) (m - s) else 0)).sum := by
  let src := (List.range (m + 1)).flatMap fun k =>
    let s := 2 * k * k + 2 * k
    if s ≤ m then
      ((allPartitions (m - s)).filter (fun nu => decide (2 * k + 1 ≤ nu.length))).map (k, ·)
    else []
  have hsrc_len : src.length =
      ((List.range (m + 1)).map (fun k =>
        let s := 2 * k * k + 2 * k
        if s ≤ m then p (m - s) - p_le (2 * k) (m - s) else 0)).sum := by
    have aux : ∀ ks : List Nat,
        (ks.flatMap fun k =>
          let s := 2 * k * k + 2 * k
          if s ≤ m then
            ((allPartitions (m - s)).filter (fun nu => decide (2 * k + 1 ≤ nu.length))).map (k, ·)
          else []).length =
        (ks.map fun k =>
          let s := 2 * k * k + 2 * k
          if s ≤ m then p (m - s) - p_le (2 * k) (m - s) else 0).sum := by
      intro ks; induction ks with
      | nil => simp
      | cons k ks ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
        congr 1; split
        · simp only [List.length_map]
          have hpart := length_filter_add_not (fun nu : List Nat => decide (2 * k + 1 ≤ nu.length))
            (allPartitions (m - (2 * k * k + 2 * k)))
          have hnot_eq : ((allPartitions (m - (2 * k * k + 2 * k))).filter
              (fun nu => !decide (2 * k + 1 ≤ nu.length))).length = p_le (2 * k) (m - (2 * k * k + 2 * k)) := by
            rw [← length_filter_len_le_eq_p_le (2 * k) (m - (2 * k * k + 2 * k))]
            congr 1; apply List.filter_congr; intro nu _
            show (!decide (2 * k + 1 ≤ nu.length)) = decide (nu.length ≤ 2 * k)
            by_cases h : 2 * k + 1 ≤ nu.length <;> simp [h, show nu.length ≤ 2 * k ↔ ¬(2 * k + 1 ≤ nu.length) by omega]
          unfold p; omega
        · simp
    exact aux (List.range (m + 1))
  have hsrc_nodup : src.Nodup := by
    have aux : ∀ ks : List Nat, ks.Nodup →
        (ks.flatMap fun k =>
          let s := 2 * k * k + 2 * k
          if s ≤ m then
            ((allPartitions (m - s)).filter (fun nu => decide (2 * k + 1 ≤ nu.length))).map (k, ·)
          else []).Nodup := by
      intro ks hnd; induction ks with
      | nil => simp
      | cons k ks ih =>
        have ⟨hknot, hksnd⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons]; rw [nodup_append_iff]
        refine ⟨?_, ih hksnd, fun x hx1 hx2 => by
            have hfst1 : x.1 = k := by
              split at hx1
              · rw [List.mem_map] at hx1; rcases hx1 with ⟨_, _, rfl⟩; rfl
              · simp at hx1
            rw [List.mem_flatMap] at hx2; rcases hx2 with ⟨k', hk', hm2⟩
            have hfst2 : x.1 = k' := by
              split at hm2
              · rw [List.mem_map] at hm2; rcases hm2 with ⟨_, _, rfl⟩; rfl
              · simp at hm2
            exact hknot (by rw [← hfst1, hfst2]; exact hk')⟩
        split
        · exact nodup_map_of_inj ((allPartitions_nodup _).filter _) (fun _ _ h => (Prod.mk.inj h).2)
        · exact List.Pairwise.nil
    exact aux (List.range (m + 1)) (nodup_range' _)
  rw [← hsrc_len]; symm
  apply length_eq_of_inj_surj (fun pair => encodeQeuOdd pair.1 pair.2) hsrc_nodup
    ((allPartitions_nodup (2 * m + 1)).filter _)
  · intro ⟨k, nu⟩ hmem
    simp only [src, List.mem_flatMap, List.mem_range] at hmem
    rcases hmem with ⟨k', _, hmem'⟩
    split at hmem'
    · rename_i hsm
      rw [List.mem_map] at hmem'; rcases hmem' with ⟨nu', hnu', heq⟩
      have h1 : k' = k := (Prod.mk.inj heq).1
      have h2 : nu' = nu := (Prod.mk.inj heq).2
      subst h1; subst h2
      rw [List.mem_filter] at hnu'
      have ⟨hPlam, hQlam, _⟩ := encodeQeuOdd_mem_and_inv m k' nu' hsm
        ((mem_allPartitions_iff _ nu').mp hnu'.1) (by simpa using hnu'.2)
      rw [List.mem_filter]
      exact ⟨(mem_allPartitions_iff (2 * m + 1) _).mpr hPlam, hQlam⟩
    · simp at hmem'
  · intro ⟨k1, nu1⟩ h1 ⟨k2, nu2⟩ h2 heq
    have hinv_of : ∀ (k : Nat) (nu : List Nat), (k, nu) ∈ src →
        decodeQeuOdd (encodeQeuOdd k nu) = (k, nu) := by
      intro k nu hmem
      simp only [src, List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with ⟨k', _, hmem'⟩
      split at hmem'
      · rename_i hsm
        rw [List.mem_map] at hmem'; rcases hmem' with ⟨nu', hnu', he⟩
        have h1 : k' = k := (Prod.mk.inj he).1
        have h2 : nu' = nu := (Prod.mk.inj he).2
        subst h1; subst h2
        rw [List.mem_filter] at hnu'
        exact (encodeQeuOdd_mem_and_inv m k' nu' hsm ((mem_allPartitions_iff _ nu').mp hnu'.1)
          (by simpa using hnu'.2)).2.2
      · simp at hmem'
    have hd := congrArg decodeQeuOdd heq
    rw [hinv_of k1 nu1 h1, hinv_of k2 nu2 h2] at hd
    exact hd
  · intro lam hlam
    rw [List.mem_filter] at hlam
    rcases hlam with ⟨hlamP, hlamQ⟩
    have hP := (mem_allPartitions_iff (2 * m + 1) lam).mp hlamP
    simp only [isQeuOdABool, Bool.and_eq_true, Bool.and_assoc, List.all_eq_true, decide_eq_true_eq] at hlamQ
    rcases hlamQ with ⟨hall2, hodds_ni, hodds_dist, hord⟩
    let odds := lam.filter (· % 2 == 1)
    let evens := lam.filter (· % 2 == 0)
    have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by simpa using (List.mem_filter.mp hx).2
    have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
    have hsum_split : evens.sum + odds.sum = 2 * m + 1 := by
      have := perm_sum_eq (perm_filter_even_odd lam)
      rw [sum_append, hP.1] at this; exact this.symm
    have hs1 : 2 * (odds.map (fun o => (o - 1) / 2)).sum + odds.length = odds.sum := by
      have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) →
          2 * (xs.map (fun o => (o - 1) / 2)).sum + xs.length = xs.sum := by
        intro xs hx; induction xs with | nil => simp | cons a r ih =>
          have := hx a (by simp); have := ih (fun y hy => hx y (by simp [hy])); simp; omega
      exact aux odds hodds_odd
    have hs2 : 2 * (evens.map (fun e => e / 2)).sum = evens.sum := by
      have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 0) →
          2 * (xs.map (fun e => e / 2)).sum = xs.sum := by
        intro xs hx; induction xs with | nil => simp | cons a r ih =>
          have := hx a (by simp); have := ih (fun y hy => hx y (by simp [hy])); simp; omega
      exact aux evens hevens_even
    have hodd_len_parity : odds.length % 2 = 1 := by omega
    let k := odds.length / 2
    let t := 2 * k + 1
    have hodds_len_eq : odds.length = t := by omega
    let as := odds.map (fun o => (o - 1) / 2)
    let bs := evens.map (fun e => e / 2)
    let mu := as ++ bs
    have hodds_ge3 : ∀ x ∈ odds, 3 ≤ x := fun x hx => by
      have := hall2 x (List.mem_filter.mp hx).1; have := hodds_odd x hx; omega
    have hevens_ge2 : ∀ x ∈ evens, 2 ≤ x := fun x hx => hall2 x (List.mem_filter.mp hx).1
    have hmu_pos : ∀ x ∈ mu, 0 < x := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h => rw [List.mem_map] at h; rcases h with ⟨o, ho, rfl⟩; have := hodds_ge3 o ho; omega
      | inr h => rw [List.mem_map] at h; rcases h with ⟨e, he, rfl⟩; have := hevens_ge2 e he; omega
    have hodds_gt : odds.Pairwise (· > ·) :=
      strictDesc_of_pairwise_nodup odds ((isNonInc_iff_pairwise odds).mp hodds_ni)
        (List.all_eq_true.mpr hodds_dist)
    have has_gt : as.Pairwise (· > ·) := by
      rw [List.pairwise_map]
      exact hodds_gt.imp_of_mem (fun {o1 o2} h1 h2 hgt => by
        have := hodds_odd o1 h1; have := hodds_odd o2 h2; omega)
    have hbs_ge : bs.Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]; exact (hP.2.2.filter _).imp (fun h => by omega)
    have hsep : ∀ a ∈ as, ∀ b ∈ bs, b ≤ a := by
      intro a ha b hb
      rw [List.mem_map] at ha hb
      rcases ha with ⟨o, ho, rfl⟩; rcases hb with ⟨e, he, rfl⟩
      have hlt : e < o := hord e he o ho
      have := hodds_odd o ho; have := hevens_even e he; omega
    have has_len : as.length = t := by simp [as, hodds_len_eq]
    have hmu_take : mu.take t = as := by simp [mu, has_len]
    have hmu_drop : mu.drop t = bs := by simp [mu, has_len]
    let nu := subDescStair t mu
    have ⟨hnu_pos, hnu_pw, hnu_sum_eq⟩ := subDescStair_preserves_partition t mu
      (by simp [mu, has_len]) hmu_pos (by rwa [hmu_take]) (by rwa [hmu_drop])
      (by rwa [hmu_take, hmu_drop])
    have hmu_sum : mu.sum = m - k := by simp only [mu, sum_append, as, bs]; omega
    have htri_eq : t * (t - 1) / 2 = 2 * k * k + k := by
      rw [show t - 1 = 2 * k by omega]
      have h2 : (2 * k + 1) * (2 * k) = 2 * (2 * k * k + k) := by
        calc (2 * k + 1) * (2 * k) = (2 * k) * (2 * k) + 2 * k := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 * (2 * k * k) + 2 * k := by
            rw [Nat.mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k)]
          _ = 2 * (2 * k * k + k) := by rw [Nat.mul_add]
      rw [h2, Nat.mul_div_right _ (by omega)]
    have hs_le_m : 2 * k * k + 2 * k ≤ m := by
      have h1 : t * (t - 1) / 2 ≤ mu.sum := by
        have := hnu_sum_eq; omega
      have h2 : 2 * k * k + k ≤ m - k := by rw [htri_eq] at h1; omega
      omega
    have hnu_sum : nu.sum = m - (2 * k * k + 2 * k) := by
      have h1 : nu.sum + t * (t - 1) / 2 = mu.sum := hnu_sum_eq
      rw [htri_eq, hmu_sum] at h1
      omega
    have hnu_len : t ≤ nu.length := by rw [subDescStair_length]; simp [mu, has_len]
    refine ⟨(k, nu), ?_, ?_⟩
    · simp only [src, List.mem_flatMap, List.mem_range]
      refine ⟨k, by omega, ?_⟩
      simp only [hs_le_m, ↓reduceIte, List.mem_map, List.mem_filter]
      exact ⟨nu, ⟨(mem_allPartitions_iff _ nu).mpr ⟨hnu_sum, hnu_pos, hnu_pw⟩, by simpa using hnu_len⟩, rfl⟩
    · have hadd_sub : addDescStair t nu = mu := by
        have hge : ∀ r : Nat, ∀ xs : List Nat,
            (∀ x ∈ subDescStair r xs, 0 < x) → addDescStair r (subDescStair r xs) = xs := by
          intro r; induction r with
          | zero => intro xs _; simp [addDescStair, subDescStair]
          | succ r' ih =>
            intro xs hp; cases xs with
            | nil => simp [addDescStair, subDescStair]
            | cons x xs =>
              simp only [subDescStair] at hp
              have hxpos : 0 < x - r' := hp (x - r') (by simp)
              simp only [subDescStair, addDescStair, Nat.sub_add_cancel (by omega : r' ≤ x),
                ih xs (fun y hy => hp y (by simp [hy]))]
        exact hge t mu hnu_pos
      unfold encodeQeuOdd
      simp only [hadd_sub, hmu_take, hmu_drop]
      have ho_back : as.map (fun a => 2 * a + 1) = odds := by
        simp only [as, List.map_map]
        have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) →
            xs.map ((fun a => 2 * a + 1) ∘ (fun o => (o - 1) / 2)) = xs := by
          intro xs hx; induction xs with | nil => simp | cons a r ih =>
            have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
        exact aux odds hodds_odd
      have he_back : bs.map (fun b => 2 * b) = evens := by
        simp only [bs, List.map_map]
        have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 0) →
            xs.map ((fun b => 2 * b) ∘ (fun e => e / 2)) = xs := by
          intro xs hx; induction xs with | nil => simp | cons a r ih =>
            have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
        exact aux evens hevens_even
      rw [ho_back, he_back]
      have hpw_oe : (odds ++ evens).Pairwise (· ≥ ·) := by
        rw [List.pairwise_append]
        exact ⟨(isNonInc_iff_pairwise odds).mp hodds_ni, hP.2.2.filter _,
          fun o ho e he => Nat.le_of_lt (hord e he o ho)⟩
      exact sortDesc_eq_of_perm_pairwise (List.perm_append_comm.trans (perm_filter_even_odd lam).symm) hpw_oe hP.2.2

theorem q_eu_od_odd_lower (m : Nat) (hm : 5 ≤ m) :
    2 * p m ≤ q_eu_od_A (2 * m + 1) + 4 * p_ge 2 m + m := by
  have hform := q_eu_od_odd_formula m
  have hterms :
      (if 0 ≤ m then p m - p_le 0 m else 0) +
      (if 4 ≤ m then p (m - 4) - p_le 2 (m - 4) else 0) ≤
      q_eu_od_A (2 * m + 1) := by
    rw [hform]
    let f : Nat → Nat := fun k =>
      let s := 2 * k * k + 2 * k
      if s ≤ m then p (m - s) - p_le (2 * k) (m - s) else 0
    have hsplit : List.range (m + 1) = 0 :: 1 :: (List.range (m - 1)).map (· + 2) := by
      have h1 : m + 1 = (m - 1) + 2 := by omega
      rw [h1, List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.comp_def, List.map_cons, List.map_map]
    rw [hsplit, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have hle : f 0 + f 1 ≤ f 0 + (f 1 + ((List.range (m - 1)).map (fun x => f (x + 2))).sum) := by omega
    rw [List.map_map]
    exact hle
  simp only [Nat.zero_le m, show 4 ≤ m by omega, ↓reduceIte] at hterms
  have hple0 : p_le 0 m = 0 := by rw [p_le_zero]; simp; omega
  have hple2 : p_le 2 (m - 4) ≤ m := by rw [p_le_two]; omega
  have hsub4 := p_sub_four_le m hm
  omega

end PartitionParity
