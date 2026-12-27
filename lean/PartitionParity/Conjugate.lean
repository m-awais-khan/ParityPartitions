/-
  Partition conjugation and its basic properties (pure Lean 4 v4.14.0).
-/

import PartitionParity.Defs

namespace PartitionParity

/-- Conjugate (transpose of the Ferrers diagram) of a partition `l`. -/
def conj (l : List Nat) : List Nat :=
  (List.range (l.headD 0)).map (fun i => l.countP (fun x => decide (i < x)))

theorem countP_gt_mono {l : List Nat} {i j : Nat} (h : i ≤ j) :
    l.countP (fun x => decide (j < x)) ≤ l.countP (fun x => decide (i < x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    by_cases h1 : j < a
    · have h2 : i < a := by omega
      simp [h1, h2]; omega
    · by_cases h2 : i < a
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

theorem countP_gt_eq_count_add {l : List Nat} (i : Nat) :
    l.countP (fun x => decide (i < x)) =
      l.count (i + 1) + l.countP (fun x => decide (i + 1 < x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.count_cons, ih]
    by_cases h1 : a = i + 1
    · subst h1; simp [Nat.lt_succ_self]; omega
    · by_cases h2 : i + 1 < a
      · have h3 : i < a := by omega
        have hne : (a == i + 1) = false := by simpa using h1
        simp [h3, h2, hne]; omega
      · have h3 : ¬(i < a) := by omega
        have hne : (a == i + 1) = false := by simpa using h1
        simp [h3, h2, hne]

theorem countP_gt_eq_zero_of_head_le {l : List Nat} {i : Nat}
    (hpw : l.Pairwise (· ≥ ·)) (h : l.headD 0 ≤ i) :
    l.countP (fun x => decide (i < x)) = 0 := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [List.headD_cons] at h
    rw [List.countP_eq_zero]
    intro x hx
    simp only [decide_eq_true_eq]
    have hxa : x ≤ a := by
      cases List.mem_cons.mp hx with
      | inl he => subst he; exact Nat.le_refl _
      | inr hm => exact (List.pairwise_cons.mp hpw).1 x hm
    omega

theorem conj_length (l : List Nat) : (conj l).length = l.headD 0 := by
  simp [conj]

theorem conj_getD {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (i : Nat) :
    (conj l).getD i 0 = l.countP (fun x => decide (i < x)) := by
  unfold conj
  have hhd : l.head?.getD 0 = l.headD 0 := by cases l <;> rfl
  by_cases hi : i < l.headD 0
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp
  · have hge : l.headD 0 ≤ i := by omega
    rw [countP_gt_eq_zero_of_head_le hpw hge]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    simp

theorem conj_getD_sub {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (i : Nat) :
    (conj l).getD i 0 = mult l (i + 1) + (conj l).getD (i + 1) 0 := by
  rw [conj_getD hpw i, conj_getD hpw (i + 1)]
  exact countP_gt_eq_count_add i

theorem conj_head_eq_length {l : List Nat} (hpos : ∀ x ∈ l, 0 < x) :
    (conj l).headD 0 = l.length := by
  cases l with
  | nil => simp [conj]
  | cons a t =>
    have ha : 0 < a := hpos a (by simp)
    unfold conj
    simp only [List.headD_cons]
    have hne : List.range a = 0 :: (List.range (a - 1)).map (· + 1) := by
      cases a with
      | zero => omega
      | succ k => rw [List.range_succ_eq_map]; rfl
    rw [hne, List.map_cons, List.headD_cons]
    exact List.countP_eq_length.mpr (fun x hx => by simpa using hpos x hx)

theorem conj_pairwise (l : List Nat) : (conj l).Pairwise (· ≥ ·) := by
  unfold conj
  rw [List.pairwise_map]
  exact (pairwise_lt_range _).imp (fun hij => countP_gt_mono (Nat.le_of_lt hij))

theorem conj_pos {l : List Nat} : ∀ x ∈ conj l, 0 < x := by
  intro y hy
  unfold conj at hy
  rw [List.mem_map] at hy
  rcases hy with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  cases l with
  | nil => simp at hi
  | cons a t =>
    simp only [List.headD_cons] at hi
    simp only [List.countP_cons, decide_eq_true hi, ↓reduceIte]
    omega

theorem sum_range_countP_gt : ∀ (k : Nat) (l : List Nat), (∀ x ∈ l, x ≤ k) →
    ((List.range k).map (fun i => l.countP (fun x => decide (i < x)))).sum = l.sum
  | k, [], _ => by
    have h0 : ∀ rs : List Nat, (rs.map (fun _ => (0 : Nat))).sum = 0 := by
      intro rs; induction rs with | nil => rfl | cons _ _ ih => simp [ih]
    simpa using h0 (List.range k)
  | k, a :: t, hle => by
    have ha : a ≤ k := hle a (by simp)
    have ht : ∀ x ∈ t, x ≤ k := fun x hx => hle x (by simp [hx])
    have ih := sum_range_countP_gt k t ht
    have hsplit :
        ((List.range k).map (fun i => (a :: t).countP (fun x => decide (i < x)))).sum =
        ((List.range k).map (fun i => (if i < a then 1 else 0) + t.countP (fun x => decide (i < x)))).sum := by
      congr 1
      apply List.map_congr_left
      intro i _
      simp [List.countP_cons]
      split <;> omega
    have hadd : ∀ (rs : List Nat) (f g : Nat → Nat),
        (rs.map (fun i => f i + g i)).sum = (rs.map f).sum + (rs.map g).sum := by
      intro rs f g
      induction rs with
      | nil => simp
      | cons r rs ihs => simp [ihs]; omega
    have hones : ∀ (k' a' : Nat), a' ≤ k' →
        ((List.range k').map (fun i => if i < a' then 1 else 0)).sum = a' := by
      intro k'
      induction k' with
      | zero =>
        intro a' ha'
        have : a' = 0 := by omega
        subst this; simp
      | succ k' ihk =>
        intro a' ha'
        rw [List.range_succ, List.map_append, sum_append]
        simp only [List.map_singleton, List.sum_cons, List.sum_nil]
        by_cases hlt : a' ≤ k'
        · have hnot : ¬(k' < a') := by omega
          simp [hnot, ihk a' hlt]
        · have heq : a' = k' + 1 := by omega
          subst heq
          have hklt : k' < k' + 1 := Nat.lt_succ_self k'
          simp only [hklt, ↓reduceIte]
          have heqmap : (List.range k').map (fun i => if i < k' + 1 then 1 else 0) =
              (List.range k').map (fun i => if i < k' then 1 else 0) := by
            apply List.map_congr_left
            intro i hi
            rw [List.mem_range] at hi
            simp [hi, show i < k' + 1 by omega]
          rw [heqmap, ihk k' (Nat.le_refl _)]
          omega
    rw [hsplit, hadd, hones k a ha, ih]
    simp

theorem conj_sum {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) : (conj l).sum = l.sum := by
  unfold conj
  apply sum_range_countP_gt
  intro x hx
  cases l with
  | nil => simp at hx
  | cons a t =>
    simp only [List.headD_cons]
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact Nat.le_refl _
    | inr h => exact (List.pairwise_cons.mp hpw).1 x h

theorem conj_isPartition {n : Nat} {l : List Nat} (hP : IsPartition n l) :
    IsPartition n (conj l) := by
  rcases hP with ⟨hsum, _, hpw⟩
  exact ⟨by rw [conj_sum hpw, hsum], conj_pos, conj_pairwise l⟩

theorem gt_countP_iff_lt_getD : ∀ (l : List Nat) (_ : l.Pairwise (· ≥ ·)) (i j : Nat),
    i < l.countP (fun x => decide (j < x)) ↔ j < l.getD i 0
  | [], _, _, _ => by simp
  | a :: t, hpw, i, j => by
    have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.countP_cons]
      by_cases hja : j < a
      · simp [hja]
      · have hall : t.countP (fun x => decide (j < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hxa := ha x hx
          simp only [decide_eq_true_eq]; omega
        simp [hja, hall]
    | succ i =>
      simp only [List.getD_cons_succ, List.countP_cons]
      by_cases hja : j < a
      · simp only [decide_eq_true hja, ↓reduceIte]
        have ih := gt_countP_iff_lt_getD t htpw i j
        omega
      · have hall : t.countP (fun x => decide (j < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hxa := ha x hx
          simp only [decide_eq_true_eq]; omega
        have hget0 : t.getD i 0 ≤ j := by
          by_cases hlt : i < t.length
          · have hxa := ha t[i] (List.getElem_mem hlt)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simp only [Option.getD_some]
            omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            simp only [Option.getD_none]
            omega
        simp only [decide_eq_false hja, Bool.false_eq_true, ↓reduceIte, hall, Nat.zero_add,
          Nat.not_lt_zero, false_iff, Nat.not_lt]
        exact hget0

theorem conj_involutive {l : List Nat} (hpos : ∀ x ∈ l, 0 < x) (hpw : l.Pairwise (· ≥ ·)) :
    conj (conj l) = l := by
  apply list_eq_of_length_getD
  · rw [conj_length, conj_head_eq_length hpos]
  · intro i hi
    rw [conj_length, conj_head_eq_length hpos] at hi
    rw [conj_getD (conj_pairwise l) i]
    unfold conj
    have hcount :
        ((List.range (l.headD 0)).map (fun j => l.countP (fun x => decide (j < x)))).countP
          (fun y => decide (i < y)) =
        (List.range (l.headD 0)).countP (fun j => decide (j < l.getD i 0)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro j _
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact gt_countP_iff_lt_getD l hpw i j
    rw [hcount]
    have hle : l.getD i 0 ≤ l.headD 0 := by
      cases l with
      | nil => simp at hi
      | cons a t =>
        simp only [List.headD_cons]
        cases i with
        | zero => simp
        | succ i' =>
          simp only [List.getD_cons_succ]
          by_cases hlt : i' < t.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simp only [Option.getD_some]
            exact (List.pairwise_cons.mp hpw).1 t[i'] (List.getElem_mem hlt)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            simp only [Option.getD_none]
            omega
    have hcnt : ∀ (k b : Nat), b ≤ k →
        (List.range k).countP (fun j => decide (j < b)) = b := by
      intro k'
      induction k' with
      | zero =>
        intro b' hb'
        have : b' = 0 := by omega
        subst this; simp
      | succ k' ihk =>
        intro b' hb'
        rw [List.range_succ, List.countP_append, List.countP_singleton]
        by_cases hlt : b' ≤ k'
        · have hnot : ¬(k' < b') := by omega
          simp [hnot, ihk b' hlt]
        · have heq : b' = k' + 1 := by omega
          subst heq
          have hklt : k' < k' + 1 := Nat.lt_succ_self k'
          simp only [decide_eq_true hklt, ↓reduceIte]
          have hcongr : (List.range k').countP (fun j => decide (j < k' + 1)) =
              (List.range k').countP (fun j => decide (j < k')) := by
            apply List.countP_congr
            intro j hj
            rw [List.mem_range] at hj
            simp [hj, show j < k' + 1 by omega]
          rw [hcongr, ihk k' (Nat.le_refl _)]
    exact hcnt (l.headD 0) (l.getD i 0) hle

theorem sum_le_mul_length {l : List Nat} {B : Nat} (hle : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ B * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hle a (by simp)
    have iht := ih (fun x hx => hle x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem ceilDiv_le_conj_zero {r T : Nat} {l : List Nat}
    (hT : 2 ≤ T) (hP : IsPartition r l) (hle : ∀ x ∈ l, x ≤ T - 1) :
    ceilDiv r (T - 1) ≤ (conj l).getD 0 0 := by
  rw [conj_getD hP.2.2 0]
  have hlen : l.countP (fun x => decide (0 < x)) = l.length :=
    List.countP_eq_length.mpr (fun x hx => by simpa using hP.2.1 x hx)
  rw [hlen]
  have hsum : r ≤ (T - 1) * l.length := by
    rw [← hP.1]
    exact sum_le_mul_length hle
  unfold ceilDiv
  have hne : (T - 1 == 0) = false := by
    cases h : T - 1 with
    | zero => omega
    | succ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h1 : r + (T - 1) - 1 ≤ (T - 1) * l.length + (T - 2) := by omega
  have h2 : ((T - 1) * l.length + (T - 2)) / (T - 1) = l.length := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega)]
    have hlt : (T - 2) / (T - 1) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  calc (r + (T - 1) - 1) / (T - 1)
      ≤ ((T - 1) * l.length + (T - 2)) / (T - 1) := div_le_div_right' h1
    _ = l.length := h2

theorem conj_getD_eq_length_of_all_ge {l : List Nat} {s i : Nat}
    (hpw : l.Pairwise (· ≥ ·)) (hge : ∀ x ∈ l, s ≤ x) (hi : i < s) :
    (conj l).getD i 0 = l.length := by
  rw [conj_getD hpw i]
  apply List.countP_eq_length.mpr
  intro x hx
  have hxge := hge x hx
  simp only [decide_eq_true_eq]
  omega

theorem length_filter_len_le_eq_p_le (k n : Nat) :
    ((allPartitions n).filter (fun l => decide (l.length ≤ k))).length = p_le k n := by
  apply length_eq_of_inj_surj conj
  · exact (allPartitions_nodup n).filter _
  · exact partsLe_nodup k n
  · intro l hl
    rw [List.mem_filter] at hl
    rcases hl with ⟨hmem, hlen⟩
    have hlen' : l.length ≤ k := by simpa using hlen
    have hP := (mem_allPartitions_iff n l).mp hmem
    rw [mem_partsLe_iff]
    refine ⟨conj_isPartition hP, ?_⟩
    intro x hx
    have hle : x ≤ (conj l).headD 0 := by
      cases hcl : conj l with
      | nil => simp [hcl] at hx
      | cons a t =>
        simp only [List.headD_cons]
        rw [hcl] at hx
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact Nat.le_refl _
        | inr h =>
          have hpw := conj_pairwise l
          rw [hcl] at hpw
          exact (List.pairwise_cons.mp hpw).1 x h
    rw [conj_head_eq_length hP.2.1] at hle
    exact Nat.le_trans hle hlen'
  · intro l1 hl1 l2 hl2 heq
    have hP1 := (mem_allPartitions_iff n l1).mp (List.mem_filter.mp hl1).1
    have hP2 := (mem_allPartitions_iff n l2).mp (List.mem_filter.mp hl2).1
    have h1 := conj_involutive hP1.2.1 hP1.2.2
    have h2 := conj_involutive hP2.2.1 hP2.2.2
    rw [← h1, ← h2, heq]
  · intro mu hmu
    rw [mem_partsLe_iff] at hmu
    rcases hmu with ⟨hP, hle⟩
    refine ⟨conj mu, ?_, conj_involutive hP.2.1 hP.2.2⟩
    rw [List.mem_filter]
    refine ⟨(mem_allPartitions_iff n (conj mu)).mpr (conj_isPartition hP), ?_⟩
    simp only [decide_eq_true_eq, conj_length]
    cases mu with
    | nil => simp
    | cons a t =>
      simp only [List.headD_cons]
      exact hle a (by simp)

end PartitionParity
