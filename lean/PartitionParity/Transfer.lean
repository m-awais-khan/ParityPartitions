/-
  Monotonicity lemmas for restricted partition functions and the staircase transfer
  injection (Lemma 2.1 / Theorem 1.4 & Remark 10.4 of arXiv:2611.38934):
      q_od_eu_A (2 * m) + p m ≤ q_eu_od_A (2 * m)   for all m ≥ 1.

  Pure Lean 4 (no Mathlib dependency).
-/

import PartitionParity.Defs

namespace PartitionParity

/-! ## Elementary Monotonicity Helpers -/

theorem p_le_mono_n {k n1 n2 : Nat} (hk : 1 ≤ k) (h : n1 ≤ n2) : p_le k n1 ≤ p_le k n2 := by
  cases k with
  | zero => omega
  | succ k =>
    have hstep : ∀ m, p_le (k + 1) m ≤ p_le (k + 1) (m + 1) := by
      intro m
      apply length_le_of_inj (fun l => l ++ [1])
      · exact partsLe_nodup (k + 1) m
      · intro l hl
        rw [mem_partsLe_iff] at hl ⊢
        rcases hl with ⟨⟨hsum, hpos, hpw⟩, hle⟩
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · have : ∀ xs ys : List Nat, (xs ++ ys).sum = xs.sum + ys.sum := by
            intro xs ys; induction xs with | nil => simp | cons a t ih => simp [ih]; omega
          rw [this]; simp [hsum]
        · intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hpos x h
          | inr h => simp at h; omega
        · rw [List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
          intro x hx y hy
          simp at hy; subst hy
          exact hpos x hx
        · intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hle x h
          | inr h => simp at h; omega
      · intro _ _ _ _ heq
        exact List.append_cancel_right heq
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (hstep _)

theorem p_mono {n1 n2 : Nat} (h : n1 ≤ n2) : p n1 ≤ p n2 := by
  cases n1 with
  | zero =>
    have hp0 : p 0 = 1 := by simp [p, allPartitions, partsLe]
    have h10 : p_le 1 0 = 1 := by simp [p_le, partsLe]
    rw [hp0]
    have h1 : 1 ≤ p_le 1 n2 := by
      calc 1 = p_le 1 0 := h10.symm
        _ ≤ p_le 1 n2 := p_le_mono_n (Nat.le_refl 1) (Nat.zero_le n2)
    have h2 : p_le 1 n2 ≤ p n2 := by
      rw [← p_le_eq_p_of_ge (Nat.le_refl n2)]
      cases n2 with
      | zero => simp [p_le, partsLe]
      | succ m =>
        apply length_le_of_inj id (partsLe_nodup 1 (m + 1))
        · intro l hl
          rw [mem_partsLe_iff] at hl ⊢
          exact ⟨hl.1, fun x hx => Nat.le_trans (hl.2 x hx) (by omega)⟩
        · intro _ _ _ _ heq; exact heq
    omega
  | succ m =>
    rw [← p_le_eq_p_of_ge (Nat.le_refl (m + 1)), ← p_le_eq_p_of_ge (Nat.le_refl n2)]
    calc p_le (m + 1) (m + 1)
        ≤ p_le (m + 1) n2 := p_le_mono_n (by omega) h
      _ ≤ p_le n2 n2 := by
        apply length_le_of_inj id (partsLe_nodup (m + 1) n2)
        · intro l hl
          rw [mem_partsLe_iff] at hl ⊢
          exact ⟨hl.1, fun x hx => Nat.le_trans (hl.2 x hx) h⟩
        · intro _ _ _ _ heq; exact heq

theorem p_ge_mono_step (s r : Nat) (hr : 1 ≤ r) : p_ge s r ≤ p_ge s (r + 1) := by
  apply length_le_of_inj (fun l => match l with | [] => [1] | a :: t => (a + 1) :: t)
  · exact (allPartitions_nodup r).filter _
  · intro l hl
    rw [List.mem_filter] at hl ⊢
    rcases hl with ⟨hmem, hge⟩
    have hP := (mem_allPartitions_iff r l).mp hmem
    cases l with
    | nil =>
      have := hP.1; simp at this; omega
    | cons a t =>
      have hsum : a + t.sum = r := by simpa using hP.1
      have ⟨ha, htpw⟩ := List.pairwise_cons.mp hP.2.2
      have hge_a : s ≤ a := by simpa using (List.all_eq_true.mp hge) a (by simp)
      refine ⟨(mem_allPartitions_iff (r + 1) ((a + 1) :: t)).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; omega
      · intro x hx
        cases List.mem_cons.mp hx with
        | inl h => subst h; omega
        | inr h => exact hP.2.1 x (by simp [h])
      · refine List.Pairwise.cons ?_ htpw
        intro x hx; have := ha x hx; omega
      · apply List.all_eq_true.mpr
        intro x hx
        cases List.mem_cons.mp hx with
        | inl h => subst h; simp; omega
        | inr h => exact (List.all_eq_true.mp hge) x (by simp [h])
  · intro l1 hl1 l2 hl2 heq
    have hP1 := (mem_allPartitions_iff r l1).mp (List.mem_filter.mp hl1).1
    have hP2 := (mem_allPartitions_iff r l2).mp (List.mem_filter.mp hl2).1
    cases l1 with
    | nil => have := hP1.1; simp at this; omega
    | cons a1 t1 =>
      cases l2 with
      | nil => have := hP2.1; simp at this; omega
      | cons a2 t2 =>
        simp at heq
        rcases heq with ⟨ha, ht⟩
        have : a1 = a2 := by omega
        subst this; subst ht; rfl

theorem p_ge_mono {s r1 r2 : Nat} (hr1 : 1 ≤ r1) (h : r1 ≤ r2) : p_ge s r1 ≤ p_ge s r2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hle ih => exact Nat.le_trans ih (p_ge_mono_step s _ (Nat.le_trans hr1 hle))

/-! ## Staircase Transfer Injection -/

def staircaseShifts (r : Nat) : List Nat :=
  (List.range r).map (fun i => 2 * (r - i) - 1)

theorem staircaseShifts_length (r : Nat) : (staircaseShifts r).length = r := by
  simp [staircaseShifts]

theorem staircaseShifts_getElem {r i : Nat} (hi : i < r) :
    (staircaseShifts r)[i]'(by simpa [staircaseShifts] using hi) = 2 * (r - i) - 1 := by
  simp [staircaseShifts]

def addShifts : List Nat → List Nat → List Nat
  | [], _ => []
  | xs, [] => xs
  | x :: xs, s :: ss => (x + s) :: addShifts xs ss

def subShifts : List Nat → List Nat → List Nat
  | [], _ => []
  | xs, [] => xs
  | x :: xs, s :: ss => (x - s) :: subShifts xs ss

theorem sum_addShifts : ∀ (xs ss : List Nat), ss.length ≤ xs.length →
    (addShifts xs ss).sum = xs.sum + ss.sum
  | [], [], _ => by simp [addShifts]
  | _ :: _, [], _ => by simp [addShifts]
  | [], _ :: _, h => by simp at h
  | x :: xs, s :: ss, h => by
    simp only [List.length_cons] at h
    simp only [addShifts, List.sum_cons, sum_addShifts xs ss (by omega)]
    omega

theorem sum_subShifts : ∀ (xs ss : List Nat) (hlen : ss.length ≤ xs.length),
    (∀ i (hi : i < ss.length), ss[i] ≤ xs[i]'(Nat.lt_of_lt_of_le hi hlen)) →
    (subShifts xs ss).sum + ss.sum = xs.sum
  | [], [], _, _ => by simp [subShifts]
  | _ :: _, [], _, _ => by simp [subShifts]
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, s :: ss, h, hle => by
    simp only [List.length_cons] at h
    have h0 : s ≤ x := hle 0 (by simp)
    have hrest : ∀ i (hi : i < ss.length), ss[i] ≤ xs[i]'(Nat.lt_of_lt_of_le hi (by omega)) := by
      intro i hi; exact hle (i + 1) (by simp; omega)
    have ih := sum_subShifts xs ss (by omega) hrest
    simp only [subShifts, List.sum_cons]
    omega

theorem subShifts_addShifts : ∀ (xs ss : List Nat), ss.length ≤ xs.length →
    subShifts (addShifts xs ss) ss = xs
  | [], [], _ => by simp [addShifts, subShifts]
  | _ :: _, [], _ => by simp [addShifts, subShifts]
  | [], _ :: _, h => by simp at h
  | x :: xs, s :: ss, h => by
    simp only [List.length_cons] at h
    simp [addShifts, subShifts, subShifts_addShifts xs ss (by omega)]

theorem addShifts_subShifts : ∀ (xs ss : List Nat) (hlen : ss.length ≤ xs.length),
    (∀ i (hi : i < ss.length), ss[i] ≤ xs[i]'(Nat.lt_of_lt_of_le hi hlen)) →
    addShifts (subShifts xs ss) ss = xs
  | [], [], _, _ => by simp [addShifts, subShifts]
  | _ :: _, [], _, _ => by simp [addShifts, subShifts]
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, s :: ss, h, hle => by
    simp only [List.length_cons] at h
    have h0 : s ≤ x := hle 0 (by simp)
    have hrest : ∀ i (hi : i < ss.length), ss[i] ≤ xs[i]'(Nat.lt_of_lt_of_le hi (by omega)) := by
      intro i hi; exact hle (i + 1) (by simp; omega)
    simp only [addShifts, subShifts, Nat.sub_add_cancel h0,
      addShifts_subShifts xs ss (by omega) hrest]

def transferMap (l : List Nat) : List Nat :=
  let odds := l.filter (· % 2 == 1)
  let evens := l.filter (· % 2 == 0)
  if evens.isEmpty then
    odds
  else
    let a := evens.length
    let b := odds.length
    let r := min a b
    let ss := staircaseShifts r
    let upper := addShifts (evens.take r) ss ++ odds.take (b - r)
    let lower := evens.drop r ++ subShifts (odds.drop (b - r)) ss
    upper ++ lower

def transferInv (w : List Nat) : List Nat :=
  let odds := w.filter (· % 2 == 1)
  let evens := w.filter (· % 2 == 0)
  if evens.isEmpty then
    odds
  else
    let b := odds.length
    let a := evens.length
    let r := min a b
    let ss := staircaseShifts r
    let origEvens := subShifts (odds.take r) ss ++ evens.take (a - r)
    let origOdds := odds.drop r ++ addShifts (evens.drop (a - r)) ss
    origEvens ++ origOdds

theorem strictDesc_gap_ge_two {d1 d2 : Nat}
    (ho1 : d1 % 2 = 1) (ho2 : d2 % 2 = 1) (hgt : d2 < d1) : d2 + 2 ≤ d1 := by
  omega

theorem getElem_add_gap_ge_two : ∀ (ds : List Nat),
    ds.Pairwise (· > ·) → (∀ x ∈ ds, x % 2 = 1) →
    ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j →
      ds[j] + 2 * (j - i) ≤ ds[i]
  | [], _, _, _, _, hi, _, _ => by simp at hi
  | d :: rest, hpw, hodd, i, j, hi, hj, hij => by
    have ⟨hd, hrest⟩ := List.pairwise_cons.mp hpw
    have hod : d % 2 = 1 := hodd d (by simp)
    have hore : ∀ x ∈ rest, x % 2 = 1 := fun x hx => hodd x (by simp [hx])
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < rest.length := by simp at hj; omega
        have hstep := getElem_add_gap_ge_two rest hrest hore 0 j' (by omega) hj' (Nat.zero_le _)
        have hfirst : rest[0]'(by omega) + 2 ≤ d := by
          have h1 := hd (rest[0]'(by omega)) (List.getElem_mem (by omega))
          have h2 := hore (rest[0]'(by omega)) (List.getElem_mem (by omega))
          omega
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hi' : i' < rest.length := by simp at hi; omega
        have hj' : j' < rest.length := by simp at hj; omega
        have hsub : j' + 1 - (i' + 1) = j' - i' := by omega
        rw [hsub]
        exact getElem_add_gap_ge_two rest hrest hore i' j' hi' hj' (by omega)

theorem odd_drop_ge_shift {ds : List Nat} {r : Nat}
    (hpw : ds.Pairwise (· > ·))
    (hodd : ∀ x ∈ ds, x % 2 = 1)
    (hge3 : ∀ x ∈ ds, 3 ≤ x)
    (hr : r ≤ ds.length) :
    ∀ i (hi : i < (staircaseShifts r).length),
      (staircaseShifts r)[i] + 2 ≤ (ds.drop (ds.length - r))[i]'(by
        simp [staircaseShifts] at hi ⊢; omega) := by
  intro i hi
  simp only [staircaseShifts_length] at hi
  rw [staircaseShifts_getElem hi, List.getElem_drop]
  have hlast_idx : ds.length - 1 < ds.length := by omega
  have hcur_idx : ds.length - r + i < ds.length := by omega
  have hgap := getElem_add_gap_ge_two ds hpw hodd (ds.length - r + i) (ds.length - 1)
    hcur_idx hlast_idx (by omega)
  have hlast_ge : 3 ≤ ds[ds.length - 1]'hlast_idx := hge3 _ (List.getElem_mem hlast_idx)
  omega

theorem strictDesc_of_pairwise_nodup : ∀ (l : List Nat),
    l.Pairwise (· ≥ ·) → l.all (fun a => l.count a == 1) = true → l.Pairwise (· > ·)
  | [], _, _ => List.Pairwise.nil
  | a :: t, hpw, hall => by
    have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
    have ha_cnt : (a :: t).count a = 1 := by
      simpa using (List.all_eq_true.mp hall) a (by simp)
    have ha_not_in_t : a ∉ t := by
      intro hmem
      have : 1 ≤ t.count a := List.count_pos_iff.mpr hmem
      simp [List.count_cons] at ha_cnt
      omega
    have ht_all : t.all (fun b => t.count b == 1) = true := by
      apply List.all_eq_true.mpr
      intro b hb
      have hb_cnt : (a :: t).count b = 1 := by
        simpa using (List.all_eq_true.mp hall) b (by simp [hb])
      have hne : a ≠ b := fun h => ha_not_in_t (h ▸ hb)
      have hbeq : (a == b) = false := by simpa using hne
      simp [List.count_cons, hbeq] at hb_cnt
      simpa using hb_cnt
    refine List.Pairwise.cons ?_ (strictDesc_of_pairwise_nodup t htpw ht_all)
    intro x hx
    have hxa : x ≤ a := ha x hx
    have hne : x ≠ a := fun h => ha_not_in_t (h ▸ hx)
    omega

theorem addShifts_odd_and_strict (xs : List Nat) (r : Nat)
    (hlen : xs.length = r) (hpw : xs.Pairwise (· ≥ ·)) (hev : ∀ x ∈ xs, x % 2 = 0) :
    (∀ y ∈ addShifts xs (staircaseShifts r), y % 2 = 1) ∧
    (addShifts xs (staircaseShifts r)).Pairwise (· > ·) := by
  have aux : ∀ (us : List Nat) (k : Nat), us.length = k → us.Pairwise (· ≥ ·) →
      (∀ x ∈ us, x % 2 = 0) →
      let ss := (List.range k).map (fun i => 2 * (k - i) - 1)
      (∀ y ∈ addShifts us ss, y % 2 = 1) ∧ (addShifts us ss).Pairwise (· > ·) := by
    intro us
    induction us with
    | nil =>
      intro k hk _ _
      simp only [List.length_nil] at hk; subst hk
      simp [addShifts]
    | cons u rest ih =>
      intro k hk hpwu hevu
      cases k with
      | zero => simp at hk
      | succ k' =>
        have hk' : rest.length = k' := by simp at hk; omega
        have ⟨hu, hrest⟩ := List.pairwise_cons.mp hpwu
        have heu : u % 2 = 0 := hevu u (by simp)
        have here : ∀ x ∈ rest, x % 2 = 0 := fun x hx => hevu x (by simp [hx])
        have hss : (List.range (k' + 1)).map (fun i => 2 * (k' + 1 - i) - 1) =
            (2 * (k' + 1) - 1) :: (List.range k').map (fun i => 2 * (k' - i) - 1) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1; apply List.map_congr_left
          intro i _; simp only [Function.comp_apply]; omega
        simp only [hss, addShifts]
        have ⟨hih_odd, hih_pw⟩ := ih k' hk' hrest here
        refine ⟨?_, ?_⟩
        · intro y hy
          cases List.mem_cons.mp hy with
          | inl h => subst h; omega
          | inr h => exact hih_odd y h
        · refine List.Pairwise.cons ?_ hih_pw
          intro y hy
          cases rest with
          | nil =>
            have : k' = 0 := by simpa using hk'.symm
            subst this; simp [addShifts] at hy
          | cons u2 rest2 =>
            cases k' with
            | zero => simp at hk'
            | succ k'' =>
              have hss2 : (List.range (k'' + 1)).map (fun i => 2 * (k'' + 1 - i) - 1) =
                  (2 * (k'' + 1) - 1) :: (List.range k'').map (fun i => 2 * (k'' - i) - 1) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                congr 1; apply List.map_congr_left
                intro i _; simp only [Function.comp_apply]; omega
              simp only [hss2, addShifts] at hy hih_pw
              have hu2 : u ≥ u2 := hu u2 (by simp)
              cases List.mem_cons.mp hy with
              | inl h => subst h; omega
              | inr h =>
                have hgt2 := (List.pairwise_cons.mp hih_pw).1 y h
                omega
  exact aux xs r hlen hpw hev

theorem subShifts_even_and_noninc : ∀ (ds : List Nat) (r : Nat),
    ds.length = r → ds.Pairwise (· > ·) → (∀ x ∈ ds, x % 2 = 1) → (∀ x ∈ ds, 3 ≤ x) →
    let ss := staircaseShifts r
    (∀ y ∈ subShifts ds ss, y % 2 = 0 ∧ 2 ≤ y) ∧ (subShifts ds ss).Pairwise (· ≥ ·)
  | [], r, hr, _, _, _ => by
    simp only [List.length_nil] at hr; subst hr
    simp [subShifts]
  | d :: rest, r, hr, hpw, hodd, hge3 => by
    cases r with
    | zero => simp at hr
    | succ r' =>
      have hr' : rest.length = r' := by simp at hr; omega
      have ⟨hd, hrest⟩ := List.pairwise_cons.mp hpw
      have hod : d % 2 = 1 := hodd d (by simp)
      have hore : ∀ x ∈ rest, x % 2 = 1 := fun x hx => hodd x (by simp [hx])
      have hge3d : 3 ≤ d := hge3 d (by simp)
      have hge3re : ∀ x ∈ rest, 3 ≤ x := fun x hx => hge3 x (by simp [hx])
      have hss : staircaseShifts (r' + 1) = (2 * (r' + 1) - 1) :: staircaseShifts r' := by
        unfold staircaseShifts
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; apply List.map_congr_left
        intro i _; simp only [Function.comp_apply]; omega
      simp only [hss, subShifts]
      have ⟨hih_ep, hih_pw⟩ := subShifts_even_and_noninc rest r' hr' hrest hore hge3re
      have hd_ge : 2 * (r' + 1) + 1 ≤ d := by
        have hdrop := odd_drop_ge_shift hpw hodd hge3 (Nat.le_of_eq hr.symm) 0 (by
          rw [staircaseShifts_length]; omega)
        rw [staircaseShifts_getElem (by omega)] at hdrop
        simp only [hr, Nat.sub_self, List.drop_zero, List.getElem_cons_zero] at hdrop
        omega
      refine ⟨?_, ?_⟩
      · intro y hy
        cases List.mem_cons.mp hy with
        | inl h => subst h; omega
        | inr h => exact hih_ep y h
      · refine List.Pairwise.cons ?_ hih_pw
        intro y hy
        cases rest with
        | nil =>
          have : r' = 0 := by simpa using hr'.symm
          subst this; simp [staircaseShifts, subShifts] at hy
        | cons d2 rest2 =>
          cases r' with
          | zero => simp at hr'
          | succ r'' =>
            have hss2 : staircaseShifts (r'' + 1) = (2 * (r'' + 1) - 1) :: staircaseShifts r'' := by
              unfold staircaseShifts
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              congr 1; apply List.map_congr_left
              intro i _; simp only [Function.comp_apply]; omega
            simp only [hss2, subShifts] at hy hih_pw
            have hd2 : d2 + 2 ≤ d := strictDesc_gap_ge_two hod (hore d2 (by simp)) (hd d2 (by simp))
            cases List.mem_cons.mp hy with
            | inl h => subst h; omega
            | inr h =>
              have hle2 := (List.pairwise_cons.mp hih_pw).1 y h
              omega

theorem perm_filter_even_odd (l : List Nat) :
    l.Perm (l.filter (· % 2 == 0) ++ l.filter (· % 2 == 1)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a % 2 = 0
    · have he : (a % 2 == 0) = true := by simp [h]
      have ho : (a % 2 == 1) = false := by
        have : a % 2 ≠ 1 := by omega
        simpa using this
      simp only [List.filter_cons, he, ho, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    · have h1 : a % 2 = 1 := by omega
      have he : (a % 2 == 0) = false := by
        have : a % 2 ≠ 0 := by omega
        simpa using this
      have ho : (a % 2 == 1) = true := by simp [h1]
      simp only [List.filter_cons, he, ho, ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans perm_middle'

theorem transferMap_mem_and_inv {n : Nat} {l : List Nat}
    (hP : IsPartition n l) (hQ : isQodEuABool l = true) :
    IsPartition n (transferMap l) ∧
    isQeuOdABool (transferMap l) = true ∧
    ((transferMap l).filter (· % 2 == 1)).isEmpty = false ∧
    transferInv (transferMap l) = l.filter (· % 2 == 0) ++ l.filter (· % 2 == 1) := by
  simp only [isQodEuABool, Bool.and_eq_true, Bool.and_assoc, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hQ
  rcases hQ with ⟨hall2, hodds_ne, hodds_ni, hodds_dist, hord⟩
  let odds := l.filter (· % 2 == 1)
  let evens := l.filter (· % 2 == 0)
  have ho_def : odds = l.filter (· % 2 == 1) := rfl
  have he_def : evens = l.filter (· % 2 == 0) := rfl
  have hodds_pw_ge : odds.Pairwise (· ≥ ·) := (isNonInc_iff_pairwise odds).mp hodds_ni
  have hodds_pw_gt : odds.Pairwise (· > ·) :=
    strictDesc_of_pairwise_nodup odds hodds_pw_ge (List.all_eq_true.mpr hodds_dist)
  have hevens_pw_ge : evens.Pairwise (· ≥ ·) := hP.2.2.filter _
  have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by
    simpa using (List.mem_filter.mp hx).2
  have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by
    simpa using (List.mem_filter.mp hx).2
  have hodds_ge3 : ∀ x ∈ odds, 3 ≤ x := fun x hx => by
    have h1 := hall2 x (List.mem_filter.mp hx).1
    have h2 := hodds_odd x hx
    omega
  have hevens_ge2 : ∀ x ∈ evens, 2 ≤ x := fun x hx =>
    hall2 x (List.mem_filter.mp hx).1
  have hord' : ∀ o ∈ odds, ∀ e ∈ evens, o < e := fun o ho e he => hord o ho e he
  have hsum_l : evens.sum + odds.sum = n := by
    have := perm_sum_eq (perm_filter_even_odd l)
    rw [sum_append, hP.1] at this
    exact this.symm
  by_cases hempty : evens.isEmpty = true
  · have hev_nil : evens = [] := List.isEmpty_iff.mp hempty
    simp only [transferMap, he_def.symm, hempty, ↓reduceIte]
    have hodds_sum : odds.sum = n := by rw [hev_nil] at hsum_l; simpa using hsum_l
    have hodds_fe : odds.filter (· % 2 == 0) = [] :=
      filter_eq_nil_of_all_false (fun x hx => by have := hodds_odd x hx; simp; omega)
    have hodds_fo : odds.filter (· % 2 == 1) = odds :=
      filter_eq_of_all (fun x hx => by simp [hodds_odd x hx])
    refine ⟨⟨hodds_sum, fun x hx => by have := hodds_ge3 x hx; omega, hodds_pw_ge⟩, ?_, ?_, ?_⟩
    · simp only [isQeuOdABool, Bool.and_eq_true, Bool.and_assoc, List.all_eq_true, decide_eq_true_eq,
        hodds_fo, hodds_fe]
      refine ⟨?_, hodds_ni, hodds_dist, by simp⟩
      intro x hx; have := hodds_ge3 x hx; omega
    · rw [hodds_fo]; simp [List.isEmpty_iff_length_eq_zero, hodds_ne]
    · simp [transferInv, hodds_fe, hodds_fo, hev_nil]
  · have hfe : evens.isEmpty = false := by cases h : evens.isEmpty <;> simp_all
    have ha_pos : 0 < evens.length := by
      cases h : evens with | nil => rw [h] at hfe; simp at hfe | cons _ _ => simp
    have hb_pos : 0 < odds.length := by
      cases h : odds.length with
      | zero =>
        have : odds = [] := List.eq_nil_of_length_eq_zero h
        have hne : odds.isEmpty = false := hodds_ne
        rw [this] at hne; simp at hne
      | succ _ => omega
    let a := evens.length
    let b := odds.length
    let r := min a b
    let ss := staircaseShifts r
    let u_pref := evens.take r
    let u_suff := evens.drop r
    let d_pref := odds.take (b - r)
    let d_suff := odds.drop (b - r)
    let upper := addShifts u_pref ss ++ d_pref
    let lower := u_suff ++ subShifts d_suff ss
    have hup_len : u_pref.length = r := by simp [u_pref, r, a]
    have hds_len : d_suff.length = r := by simp [d_suff, r, b]; omega
    have hss_len : ss.length = r := staircaseShifts_length r
    have hdp_len : d_pref.length = b - r := by simp [d_pref, b]; omega
    have hus_len : u_suff.length = a - r := by simp [u_suff, a]
    have hds_ge_ss : ∀ i (hi : i < ss.length),
        ss[i] ≤ d_suff[i]'(by rw [hss_len] at hi; rw [hds_len]; exact hi) := by
      intro i hi
      exact Nat.le_trans (Nat.le_add_right _ 2)
        (odd_drop_ge_shift hodds_pw_gt hodds_odd hodds_ge3 (by omega : r ≤ odds.length) i hi)
    have ⟨hadd_odd, hadd_gt⟩ := addShifts_odd_and_strict u_pref r hup_len
      (hevens_pw_ge.sublist (List.take_sublist r evens))
      (fun x hx => hevens_even x (List.mem_of_mem_take hx))
    have ⟨hsub_ep, hsub_ge⟩ := subShifts_even_and_noninc d_suff r hds_len
      (hodds_pw_gt.sublist (List.drop_sublist (b - r) odds))
      (fun x hx => hodds_odd x (List.mem_of_mem_drop hx))
      (fun x hx => hodds_ge3 x (List.mem_of_mem_drop hx))
    have hadd_len : (addShifts u_pref ss).length = r := by
      have aux : ∀ xs ys : List Nat, ys.length ≤ xs.length → (addShifts xs ys).length = xs.length := by
        intro xs ys h; induction xs generalizing ys with
        | nil => simp [addShifts]
        | cons x xs ih => cases ys with
          | nil => simp [addShifts]
          | cons y ys => simp [addShifts, ih ys (by simp at h; omega)]
      rw [aux u_pref ss (by omega), hup_len]
    have hsub_len : (subShifts d_suff ss).length = r := by
      have aux : ∀ xs ys : List Nat, ys.length ≤ xs.length → (subShifts xs ys).length = xs.length := by
        intro xs ys h; induction xs generalizing ys with
        | nil => simp [subShifts]
        | cons x xs ih => cases ys with
          | nil => simp [subShifts]
          | cons y ys => simp [subShifts, ih ys (by simp at h; omega)]
      rw [aux d_suff ss (by omega), hds_len]
    have hupper_odd : ∀ x ∈ upper, x % 2 = 1 := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hadd_odd x h
      | inr h => exact hodds_odd x (List.mem_of_mem_take h)
    have hlower_even : ∀ x ∈ lower, x % 2 = 0 ∧ 2 ≤ x := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h => have hm := List.mem_of_mem_drop h; exact ⟨hevens_even x hm, hevens_ge2 x hm⟩
      | inr h => exact hsub_ep x h
    have hupper_ge3 : ∀ x ∈ upper, 3 ≤ x := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h =>
        have hmem : ∀ xs ys : List Nat, ys.length = xs.length → (∀ u ∈ xs, 2 ≤ u) →
            (∀ s ∈ ys, 1 ≤ s) → ∀ z ∈ addShifts xs ys, 3 ≤ z := by
          intro xs ys hl h2 h1 z hz
          induction xs generalizing ys with
          | nil => simp [addShifts] at hz
          | cons u us ih =>
            cases ys with
            | nil => simp at hl
            | cons s ss' =>
              simp only [addShifts, List.mem_cons] at hz
              cases hz with
              | inl he => subst he; have := h2 u (by simp); have := h1 s (by simp); omega
              | inr hm =>
                exact ih ss' (by simp at hl; omega)
                  (fun w hw => h2 w (by simp [hw])) (fun w hw => h1 w (by simp [hw])) hm
        exact hmem u_pref ss (by omega)
          (fun u hu => hevens_ge2 u (List.mem_of_mem_take hu))
          (fun s hs => by
            simp only [ss, staircaseShifts, List.mem_map, List.mem_range] at hs
            rcases hs with ⟨i, hi, rfl⟩; omega) x h
      | inr h => exact hodds_ge3 x (List.mem_of_mem_take h)
    have hadd_gt_odds : ∀ x ∈ addShifts u_pref ss, ∀ y ∈ odds, y < x := by
      intro x hx y hy
      have hmem : ∀ xs ys : List Nat, (∀ u ∈ xs, y < u) → ∀ z ∈ addShifts xs ys, y < z := by
        intro xs ys hgt z hz
        induction xs generalizing ys with
        | nil => simp [addShifts] at hz
        | cons u us ih =>
          cases ys with
          | nil => simp only [addShifts] at hz; exact hgt z hz
          | cons s ss' =>
            simp only [addShifts, List.mem_cons] at hz
            cases hz with
            | inl he => subst he; have := hgt u (by simp); omega
            | inr hm => exact ih ss' (fun w hw => hgt w (by simp [hw])) hm
      exact hmem u_pref ss (fun u hu => hord' y hy u (List.mem_of_mem_take hu)) x hx
    have hev_gt_sub : ∀ x ∈ evens, ∀ y ∈ subShifts d_suff ss, y < x := by
      intro x hx y hy
      have hmem : ∀ xs ys : List Nat, (∀ d ∈ xs, d < x) → ∀ z ∈ subShifts xs ys, z < x := by
        intro xs ys hlt z hz
        induction xs generalizing ys with
        | nil => simp [subShifts] at hz
        | cons d ds' ih =>
          cases ys with
          | nil => simp only [subShifts] at hz; exact hlt z hz
          | cons s ss' =>
            simp only [subShifts, List.mem_cons] at hz
            cases hz with
            | inl he => subst he; have := hlt d (by simp); omega
            | inr hm => exact ih ss' (fun w hw => hlt w (by simp [hw])) hm
      exact hmem d_suff ss (fun d hd => hord' d (List.mem_of_mem_drop hd) x hx) y hy
    have hupper_gt : upper.Pairwise (· > ·) := by
      rw [List.pairwise_append]
      exact ⟨hadd_gt, hodds_pw_gt.sublist (List.take_sublist (b - r) odds),
        fun x hx y hy => hadd_gt_odds x hx y (List.mem_of_mem_take hy)⟩
    have hlower_ge : lower.Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      exact ⟨hevens_pw_ge.sublist (List.drop_sublist r evens), hsub_ge,
        fun x hx y hy => Nat.le_of_lt (hev_gt_sub x (List.mem_of_mem_drop hx) y hy)⟩
    have hupper_gt_lower : ∀ x ∈ upper, ∀ y ∈ lower, y < x := by
      intro x hx y hy
      cases List.mem_append.mp hx with
      | inl hx1 =>
        cases List.mem_append.mp hy with
        | inl hy1 =>
          have hmem_ge : ∀ xs ys : List Nat, (∀ u ∈ xs, y ≤ u) → (∀ s ∈ ys, 1 ≤ s) →
              ys.length = xs.length → ∀ z ∈ addShifts xs ys, y < z := by
            intro xs ys hge h1 hl z hz
            induction xs generalizing ys with
            | nil => simp [addShifts] at hz
            | cons u us ih =>
              cases ys with
              | nil => simp at hl
              | cons s ss' =>
                simp only [addShifts, List.mem_cons] at hz
                cases hz with
                | inl he => subst he; have := hge u (by simp); have := h1 s (by simp); omega
                | inr hm =>
                  exact ih ss' (fun w hw => hge w (by simp [hw]))
                    (fun w hw => h1 w (by simp [hw])) (by simp at hl; omega) hm
          have hpw' := hevens_pw_ge
          rw [← List.take_append_drop r evens, List.pairwise_append] at hpw'
          exact hmem_ge u_pref ss (fun u hu => hpw'.2.2 u hu y hy1)
            (fun s hs => by
              simp only [ss, staircaseShifts, List.mem_map, List.mem_range] at hs
              rcases hs with ⟨i, hi, rfl⟩; omega) (by omega) x hx1
        | inr hy2 =>
          have hd_of : ∀ xs ys : List Nat, ∀ z ∈ subShifts xs ys, ∃ d ∈ xs, z ≤ d := by
            intro xs ys z hz
            induction xs generalizing ys with
            | nil => simp [subShifts] at hz
            | cons d ds' ih =>
              cases ys with
              | nil => simp only [subShifts] at hz; exact ⟨z, hz, Nat.le_refl _⟩
              | cons s ss' =>
                simp only [subShifts, List.mem_cons] at hz
                cases hz with
                | inl he => subst he; exact ⟨d, by simp, Nat.sub_le d s⟩
                | inr hm =>
                  rcases ih ss' hm with ⟨d', hd', hle'⟩
                  exact ⟨d', by simp [hd'], hle'⟩
          rcases hd_of d_suff ss y hy2 with ⟨d, hd, hyle⟩
          have hlt := hadd_gt_odds x hx1 d (List.mem_of_mem_drop hd)
          omega
      | inr hx2 =>
        cases List.mem_append.mp hy with
        | inl hy1 =>
          have hlen_d : 0 < d_pref.length := List.length_pos_of_mem hx2
          have hu_nil : u_suff = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hu_nil] at hy1; simp at hy1
        | inr hy2 =>
          have hd_of : ∀ xs ys : List Nat, ∀ z ∈ subShifts xs ys, ∃ d ∈ xs, z ≤ d := by
            intro xs ys z hz
            induction xs generalizing ys with
            | nil => simp [subShifts] at hz
            | cons d ds' ih =>
              cases ys with
              | nil => simp only [subShifts] at hz; exact ⟨z, hz, Nat.le_refl _⟩
              | cons s ss' =>
                simp only [subShifts, List.mem_cons] at hz
                cases hz with
                | inl he => subst he; exact ⟨d, by simp, Nat.sub_le d s⟩
                | inr hm =>
                  rcases ih ss' hm with ⟨d', hd', hle'⟩
                  exact ⟨d', by simp [hd'], hle'⟩
          rcases hd_of d_suff ss y hy2 with ⟨d, hd, hyle⟩
          have hpw' := hodds_pw_gt
          rw [← List.take_append_drop (b - r) odds, List.pairwise_append] at hpw'
          have hlt := hpw'.2.2 x hx2 d hd
          omega
    have htr_eq : transferMap l = upper ++ lower := by
      simp [transferMap, he_def.symm, hfe, upper, lower, u_pref, u_suff, d_pref, d_suff, ss, r, a, b]
    rw [htr_eq]
    have hsum_tr : (upper ++ lower).sum = n := by
      simp only [upper, lower, sum_append]
      rw [sum_addShifts u_pref ss (by omega)]
      have hsub_s := sum_subShifts d_suff ss (by omega) hds_ge_ss
      have hev_s : u_pref.sum + u_suff.sum = evens.sum := by
        rw [← sum_append, List.take_append_drop]
      have hod_s : d_pref.sum + d_suff.sum = odds.sum := by
        rw [← sum_append, List.take_append_drop]
      omega
    have hpw_tr : (upper ++ lower).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      exact ⟨hupper_gt.imp Nat.le_of_lt, hlower_ge,
        fun x hx y hy => Nat.le_of_lt (hupper_gt_lower x hx y hy)⟩
    have hpos_tr : ∀ x ∈ upper ++ lower, 0 < x := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h => have := hupper_ge3 x h; omega
      | inr h => have := (hlower_even x h).2; omega
    have hf_odd : (upper ++ lower).filter (· % 2 == 1) = upper := by
      rw [List.filter_append,
          filter_eq_of_all (fun x hx => by simp [hupper_odd x hx]),
          filter_eq_nil_of_all_false (fun x hx => by have := (hlower_even x hx).1; simp; omega)]
      simp
    have hf_even : (upper ++ lower).filter (· % 2 == 0) = lower := by
      rw [List.filter_append,
          filter_eq_nil_of_all_false (fun x hx => by have := hupper_odd x hx; simp; omega),
          filter_eq_of_all (fun x hx => by simp [(hlower_even x hx).1])]
      simp
    have hupper_nodup : upper.Nodup := hupper_gt.imp (fun h => by omega)
    have hupper_cnt : upper.all (fun x => upper.count x == 1) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      simpa using nodup_count_eq_one_of_mem hupper_nodup hx
    refine ⟨⟨hsum_tr, hpos_tr, hpw_tr⟩, ?_, ?_, ?_⟩
    · simp only [isQeuOdABool, Bool.and_eq_true, Bool.and_assoc, List.all_eq_true, decide_eq_true_eq,
        hf_odd, hf_even]
      refine ⟨?_, (isNonInc_iff_pairwise upper).mpr (hupper_gt.imp Nat.le_of_lt),
        List.all_eq_true.mp hupper_cnt, ?_⟩
      · intro x hx
        cases List.mem_append.mp hx with
        | inl h => have := hupper_ge3 x h; omega
        | inr h => exact (hlower_even x h).2
      · intro e he o ho
        exact hupper_gt_lower o ho e he
    · rw [hf_odd]
      have : upper.length = b := by simp [upper, hadd_len, hdp_len]; omega
      cases hup : upper with | nil => simp [hup] at this; omega | cons _ _ => rfl
    · have hup_len_eq : upper.length = b := by simp [upper, hadd_len, hdp_len]; omega
      have hlo_len_eq : lower.length = a := by simp [lower, hus_len, hsub_len]; omega
      have hlow_ne : lower.isEmpty = false := by
        cases hlo : lower with | nil => simp [hlo] at hlo_len_eq; omega | cons _ _ => rfl
      have htake_u : upper.take r = addShifts u_pref ss := by
        show (addShifts u_pref ss ++ d_pref).take r = addShifts u_pref ss
        rw [List.take_append_of_le_length (by rw [hadd_len]; exact Nat.le_refl r),
            List.take_of_length_le (by rw [hadd_len]; exact Nat.le_refl r)]
      have hdrop_u : upper.drop r = d_pref := by
        show (addShifts u_pref ss ++ d_pref).drop r = d_pref
        rw [List.drop_append_of_le_length (by rw [hadd_len]; exact Nat.le_refl r),
            List.drop_of_length_le (by rw [hadd_len]; exact Nat.le_refl r), List.nil_append]
      have htake_l : lower.take (a - r) = u_suff := by
        show (u_suff ++ subShifts d_suff ss).take (a - r) = u_suff
        rw [List.take_append_of_le_length (by rw [hus_len]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [hus_len]; exact Nat.le_refl _)]
      have hdrop_l : lower.drop (a - r) = subShifts d_suff ss := by
        show (u_suff ++ subShifts d_suff ss).drop (a - r) = subShifts d_suff ss
        rw [List.drop_append_of_le_length (by rw [hus_len]; exact Nat.le_refl _),
            List.drop_of_length_le (by rw [hus_len]; exact Nat.le_refl _), List.nil_append]
      simp only [transferInv, hf_odd, hf_even, hlow_ne, Bool.false_eq_true, ↓reduceIte,
        hup_len_eq, hlo_len_eq]
      show subShifts (upper.take r) ss ++ lower.take (a - r) ++
           (upper.drop r ++ addShifts (lower.drop (a - r)) ss) = evens ++ odds
      rw [htake_u, hdrop_u, htake_l, hdrop_l,
          subShifts_addShifts u_pref ss (by omega),
          addShifts_subShifts d_suff ss (by omega) hds_ge_ss,
          List.take_append_drop, List.take_append_drop]

theorem q_eu_od_ge_add_p (m : Nat) (_hm : 1 ≤ m) :
    q_od_eu_A (2 * m) + p m ≤ q_eu_od_A (2 * m) := by
  let Qod := (allPartitions (2 * m)).filter isQodEuABool
  let Qeu := (allPartitions (2 * m)).filter isQeuOdABool
  let QeuOdd := Qeu.filter (fun w => !(w.filter (· % 2 == 1)).isEmpty)
  let QeuEven := Qeu.filter (fun w => (w.filter (· % 2 == 1)).isEmpty)
  have hsplit : QeuOdd.length + QeuEven.length = Qeu.length := by
    have h := length_filter_add_not (fun w => !(w.filter (· % 2 == 1)).isEmpty) Qeu
    have heq : Qeu.filter (fun w => !(!(w.filter (· % 2 == 1)).isEmpty)) = QeuEven := by
      apply List.filter_congr
      intro w _; simp
    rw [heq] at h
    exact h
  have h1 : Qod.length ≤ QeuOdd.length := by
    apply length_le_of_inj transferMap ((allPartitions_nodup (2 * m)).filter _)
    · intro l hl
      rw [List.mem_filter] at hl
      have hP := (mem_allPartitions_iff (2 * m) l).mp hl.1
      have ⟨hPtr, hQtr, hodd_ne, _⟩ := transferMap_mem_and_inv hP hl.2
      rw [List.mem_filter, List.mem_filter]
      exact ⟨⟨(mem_allPartitions_iff (2 * m) _).mpr hPtr, hQtr⟩, by simp [hodd_ne]⟩
    · intro l1 hl1 l2 hl2 heq
      rw [List.mem_filter] at hl1 hl2
      have hP1 := (mem_allPartitions_iff (2 * m) l1).mp hl1.1
      have hP2 := (mem_allPartitions_iff (2 * m) l2).mp hl2.1
      have hinv1 := (transferMap_mem_and_inv hP1 hl1.2).2.2.2
      have hinv2 := (transferMap_mem_and_inv hP2 hl2.2).2.2.2
      have hp1 : l1.Perm l2 :=
        (perm_filter_even_odd l1).trans (by
          rw [← hinv1, heq, hinv2]
          exact (perm_filter_even_odd l2).symm)
      exact sortDesc_eq_of_perm_pairwise hp1 hP1.2.2 hP2.2.2
  have h2 : p m ≤ QeuEven.length := by
    unfold p
    apply length_le_of_inj (fun l => l.map (2 * ·)) (allPartitions_nodup m)
    · intro l hl
      have hP := (mem_allPartitions_iff m l).mp hl
      have hsum : (l.map (2 * ·)).sum = 2 * m := by
        have aux : ∀ xs : List Nat, (xs.map (2 * ·)).sum = 2 * xs.sum := by
          intro xs; induction xs with | nil => simp | cons a t ih => simp [ih]; omega
        rw [aux, hP.1]
      have hpos : ∀ x ∈ l.map (2 * ·), 0 < x := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩
        have := hP.2.1 a ha; omega
      have hpw : (l.map (2 * ·)).Pairwise (· ≥ ·) := by
        rw [List.pairwise_map]; exact hP.2.2.imp (fun h => by omega)
      have hfo : (l.map (2 * ·)).filter (· % 2 == 1) = [] :=
        filter_eq_nil_of_all_false (fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; simp)
      have hfe : (l.map (2 * ·)).filter (· % 2 == 0) = l.map (2 * ·) :=
        filter_eq_of_all (fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; simp)
      rw [List.mem_filter, List.mem_filter]
      refine ⟨⟨(mem_allPartitions_iff (2 * m) _).mpr ⟨hsum, hpos, hpw⟩, ?_⟩, by simp [hfo]⟩
      simp only [isQeuOdABool, Bool.and_eq_true, Bool.and_assoc, List.all_eq_true,
        decide_eq_true_eq, hfo, hfe]
      refine ⟨?_, by simp [isNonInc], by simp, by simp⟩
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩
      have := hP.2.1 a ha; omega
    · intro l1 _ l2 _ heq
      have hinj : ∀ a b : Nat, 2 * a = 2 * b → a = b := fun _ _ h => by omega
      have aux : ∀ xs ys : List Nat, xs.map (2 * ·) = ys.map (2 * ·) → xs = ys := by
        intro xs
        induction xs with
        | nil => intro ys h; cases ys <;> simp at h ⊢
        | cons x xs ih =>
          intro ys h; cases ys with
          | nil => simp at h
          | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at h
            rw [hinj x y h.1, ih ys h.2]
      exact aux l1 l2 heq
  show Qod.length + p m ≤ Qeu.length
  omega

end PartitionParity
