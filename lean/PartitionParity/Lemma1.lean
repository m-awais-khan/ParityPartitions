/-
  Lemma 3.1 (Elementary conjugation-injection bound for p_ge s r, s ≥ 3):
    For any integers s ≥ 3, T ≥ s, r ≥ 1, letting L = ceilDiv r (T - 1) and
    C_pge s L = ∑_{u=0}^{L-1} p_le (s - 2) u,
      p_ge s r * (p_le (s - 1) T * C_pge s L) ≤ (C_pge s L + p_le (s - 1) T) * p r.

  Pure Lean 4 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Conjugate
import PartitionParity.Transfer

namespace PartitionParity

def C_pge (s L : Nat) : Nat :=
  ((List.range L).map (fun u => p_le (s - 2) u)).sum

def allPartsLeUpTo (k L : Nat) : List (List Nat) :=
  (List.range L).flatMap (fun u => partsLe k u)

theorem allPartsLeUpTo_length (k L : Nat) :
    (allPartsLeUpTo k L).length = ((List.range L).map (fun u => p_le k u)).sum := by
  unfold allPartsLeUpTo p_le
  have aux : ∀ us : List Nat,
      (us.flatMap (fun u => partsLe k u)).length = (us.map (fun u => (partsLe k u).length)).sum := by
    intro us; induction us with | nil => simp | cons u us ih => simp [ih]
  exact aux (List.range L)

theorem allPartsLeUpTo_nodup (k L : Nat) : (allPartsLeUpTo k L).Nodup := by
  have aux : ∀ us : List Nat, us.Nodup → (us.flatMap (fun u => partsLe k u)).Nodup := by
    intro us hnd; induction us with
    | nil => simp
    | cons u us ih =>
      have ⟨hunot, husnd⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]; rw [nodup_append_iff]
      refine ⟨partsLe_nodup k u, ih husnd, fun r hr1 hr2 => by
        rw [List.mem_flatMap] at hr2; rcases hr2 with ⟨u', hu', hr2'⟩
        have h1 := ((mem_partsLe_iff k u r).mp hr1).1.1
        have h2 := ((mem_partsLe_iff k u' r).mp hr2').1.1
        exact hunot (by rw [← h1, h2]; exact hu')⟩
  exact aux (List.range L) (nodup_range' L)

theorem sum_conj_prefix {k u : Nat} {rho : List Nat} (h : rho ∈ partsLe k u) :
    let cr := conj rho
    (∀ i, i + 1 < k → cr.getD (i + 1) 0 ≤ cr.getD i 0) ∧
    (∀ i, k ≤ i → cr.getD i 0 = 0) ∧
    ((List.range k).map (fun i => cr.getD i 0)).sum = u := by
  have ⟨hP, hle⟩ := (mem_partsLe_iff k u rho).mp h
  refine ⟨fun i _ => by
      rw [conj_getD hP.2.2 i, conj_getD hP.2.2 (i + 1)]
      exact countP_gt_mono (Nat.le_succ i),
    fun i hi => by
      rw [conj_getD hP.2.2 i]
      exact countP_gt_eq_zero_of_head_le hP.2.2 (by
        cases rho with | nil => simp | cons a _ => simp only [List.headD_cons]; exact Nat.le_trans (hle a (by simp)) hi),
    by
      have hmap : (List.range k).map (fun i => (conj rho).getD i 0) =
          (List.range k).map (fun i => rho.countP (fun x => decide (i < x))) := by
        apply List.map_congr_left; intro i _; exact conj_getD hP.2.2 i
      rw [hmap, sum_range_countP_gt k rho hle, hP.1]⟩

def lemma1Case2Map (s : Nat) (lam rho : List Nat) : List Nat :=
  let mu := conj lam
  let h := mu.getD 0 0
  let cr := conj rho
  let lifted := (List.range (s - 2)).map (fun i => h + cr.getD i 0)
  sortDesc (lifted ++ [h, h - rho.sum] ++ mu.drop s)

def lemma1Case2Inv (s : Nat) (tau : List Nat) : List Nat × List Nat :=
  let h := tau.getD (s - 2) 0
  let cr_vals := (List.range (s - 2)).map (fun i => tau.getD i 0 - h)
  let rho := conj cr_vals
  let tail := (tau.drop (s - 1)).erase (h - rho.sum)
  (conj (List.replicate s h ++ tail), rho)

theorem lemma1_case2_map_and_inv {s T r : Nat} {lam rho : List Nat}
    (hs : 3 ≤ s) (hT : s ≤ T) (_hr : 1 ≤ r)
    (hP : IsPartition r lam) (hge : ∀ x ∈ lam, s ≤ x) (hle : ∀ x ∈ lam, x ≤ T - 1)
    (hrho : rho ∈ allPartsLeUpTo (s - 2) (ceilDiv r (T - 1))) :
    IsPartition r (lemma1Case2Map s lam rho) ∧
    lemma1Case2Inv s (lemma1Case2Map s lam rho) = (lam, rho) := by
  let L := ceilDiv r (T - 1)
  simp only [allPartsLeUpTo, List.mem_flatMap, List.mem_range] at hrho
  rcases hrho with ⟨u, huL, hrho_mem⟩
  have ⟨hPrho, hrho_le⟩ := (mem_partsLe_iff (s - 2) u rho).mp hrho_mem
  have ⟨_, _, hcr_sum⟩ := sum_conj_prefix hrho_mem
  let mu := conj lam
  have hPmu : IsPartition r mu := conj_isPartition hP
  have hlen_lam : L ≤ lam.length := by
    have h1 := ceilDiv_le_conj_zero (by omega : 2 ≤ T) hP hle
    have h2 := conj_getD_eq_length_of_all_ge hP.2.2 hge (by omega : 0 < s)
    rwa [h2] at h1
  let h := lam.length
  have hmu_get0 : mu.getD 0 0 = h := conj_getD_eq_length_of_all_ge hP.2.2 hge (by omega)
  have hmu_pref : mu.take s = List.replicate s h := by
    apply list_eq_of_length_getD
    · have : s ≤ mu.length := by
        rw [conj_length]
        cases lam with
        | nil =>
          simp [h] at hlen_lam
          have := le_mul_ceilDiv r (T - 1) (by omega); omega
        | cons a _ => simp only [List.headD_cons]; exact hge a (by simp)
      simp; omega
    · intro i hi
      have his : i < s := by simp at hi; omega
      have h1 : (mu.take s).getD i 0 = mu.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt his]
      rw [h1, conj_getD_eq_length_of_all_ge hP.2.2 hge his]
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, his]
  have hmu_split : List.replicate s h ++ mu.drop s = mu := by rw [← hmu_pref, List.take_append_drop]
  have hdrop_le : ∀ x ∈ mu.drop s, x ≤ h := by
    intro x hx
    have hmem := List.mem_of_mem_drop hx
    cases hml : mu with
    | nil => rw [hml] at hmem; simp at hmem
    | cons a t =>
      rw [hml] at hmem hmu_get0; simp only [List.getD_cons_zero] at hmu_get0
      cases List.mem_cons.mp hmem with
      | inl he => subst he; omega
      | inr hm => have hpw := hPmu.2.2; rw [hml] at hpw; have := (List.pairwise_cons.mp hpw).1 x hm; omega
  let cr := conj rho
  let lifted := (List.range (s - 2)).map (fun i => h + cr.getD i 0)
  let tail_raw := (h - rho.sum) :: mu.drop s
  let sorted_tail := sortDesc tail_raw
  have hu_lt_h : rho.sum < h := by rw [hPrho.1]; omega
  have hlifted_pw : (lifted ++ [h]).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, fun x hx y hy => by
      simp at hy; subst hy
      simp only [lifted, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i, _, rfl⟩; omega⟩
    simp only [lifted]; rw [List.pairwise_map]
    refine (pairwise_lt_range _).imp fun {i j} hij => by
      have : cr.getD j 0 ≤ cr.getD i 0 := by
        rw [conj_getD hPrho.2.2 i, conj_getD hPrho.2.2 j]; exact countP_gt_mono (Nat.le_of_lt hij)
      omega
  have htail_le : ∀ x ∈ sorted_tail, x ≤ h := fun x hx => by
    have hx' := (sortDesc_perm tail_raw).subset hx
    cases List.mem_cons.mp hx' with | inl he => subst he; omega | inr hm => exact hdrop_le x hm
  have htau_eq : lemma1Case2Map s lam rho = (lifted ++ [h]) ++ sorted_tail := by
    unfold lemma1Case2Map; simp only [hmu_get0]
    have hperm : (lifted ++ [h, h - rho.sum] ++ mu.drop s).Perm ((lifted ++ [h]) ++ sorted_tail) := by
      rw [show lifted ++ [h, h - rho.sum] ++ mu.drop s = (lifted ++ [h]) ++ tail_raw by
        simp [tail_raw, List.append_assoc]]
      exact (sortDesc_perm tail_raw).symm.append_left (lifted ++ [h])
    have hpw_rhs : ((lifted ++ [h]) ++ sorted_tail).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨hlifted_pw, sortDesc_pairwise tail_raw, fun x hx y hy => ?_⟩
      have hxge : h ≤ x := by
        cases List.mem_append.mp hx with
        | inl h1 => simp only [lifted, List.mem_map, List.mem_range] at h1; rcases h1 with ⟨_, _, rfl⟩; omega
        | inr h2 => simp at h2; omega
      have := htail_le y hy; omega
    exact sortDesc_eq_of_perm_pairwise ((sortDesc_perm _).trans hperm) (sortDesc_pairwise _) hpw_rhs
  have hsum_tau : (lemma1Case2Map s lam rho).sum = r := by
    rw [htau_eq, sum_append, sum_append, perm_sum_eq (sortDesc_perm tail_raw)]
    have hl_sum : lifted.sum = (s - 2) * h + rho.sum := by
      have hadd : ∀ rs : List Nat,
          (rs.map (fun i => h + cr.getD i 0)).sum = rs.length * h + (rs.map (fun i => cr.getD i 0)).sum := by
        intro rs; induction rs with | nil => simp | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
      simp only [lifted, hadd, List.length_range, hcr_sum, hPrho.1]
    have hmu_sum : s * h + (mu.drop s).sum = r := by
      have := congrArg List.sum hmu_split
      rw [sum_append, sum_replicate] at this
      rw [this, hPmu.1]
    have hsh : (s - 2) * h + h + h = s * h := by
      calc (s - 2) * h + h + h = (s - 2 + 2) * h := by rw [Nat.add_mul]; omega
        _ = s * h := by rw [show s - 2 + 2 = s by omega]
    simp only [sum_singleton, tail_raw, List.sum_cons, List.sum_nil, hl_sum]; omega
  have hpos_tau : ∀ x ∈ lemma1Case2Map s lam rho, 0 < x := by
    rw [htau_eq]; intro x hx
    cases List.mem_append.mp hx with
    | inl h1 => cases List.mem_append.mp h1 with
      | inl hl => simp only [lifted, List.mem_map, List.mem_range] at hl; rcases hl with ⟨_, _, rfl⟩; omega
      | inr hh => simp at hh; subst hh; omega
    | inr ht =>
      cases List.mem_cons.mp ((sortDesc_perm tail_raw).subset ht) with
      | inl he => subst he; omega
      | inr hm => exact hPmu.2.1 x (List.mem_of_mem_drop hm)
  refine ⟨⟨hsum_tau, hpos_tau, by unfold lemma1Case2Map; exact sortDesc_pairwise _⟩, ?_⟩
  let tau := (lifted ++ [h]) ++ sorted_tail
  have hl_len : lifted.length = s - 2 := by simp [lifted]
  have hpref_len : (lifted ++ [h]).length = s - 1 := by simp [lifted]; omega
  have hget_h : tau.getD (s - 2) 0 = h := by
    simp [tau, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : s - 2 < (lifted ++ [h]).length),
      List.getElem?_append_right (by omega : lifted.length ≤ s - 2), hl_len]
  have hget_cr : (List.range (s - 2)).map (fun i => tau.getD i 0 - h) =
      (List.range (s - 2)).map (fun i => cr.getD i 0) := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    have h1 : tau.getD i 0 = h + cr.getD i 0 := by
      have hi1 : i < (lifted ++ [h]).length := by rw [hpref_len]; omega
      have hi2 : i < lifted.length := by rw [hl_len]; omega
      rw [show tau = (lifted ++ [h]) ++ sorted_tail from rfl,
          List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi1,
          List.getElem?_append_left hi2]
      simp [lifted, List.getElem?_map, List.getElem?_range hi, List.getD_eq_getElem?_getD]
    omega
  have hdrop_tau : tau.drop (s - 1) = sorted_tail := by simp [tau, ← hpref_len]
  have hcr_vals_eq : conj ((List.range (s - 2)).map (fun i => cr.getD i 0)) = rho := by
    have hcr_len_le : cr.length ≤ s - 2 := by
      rw [conj_length]
      cases rho with | nil => simp | cons a _ => simp only [List.headD_cons]; exact hrho_le a (by simp)
    have hconj_eq : conj ((List.range (s - 2)).map (fun i => cr.getD i 0)) = conj cr := by
      unfold conj
      have hhead : ((List.range (s - 2)).map (fun i => cr.getD i 0)).headD 0 = cr.headD 0 := by
        cases hsm : s - 2 with
        | zero => omega
        | succ _ => rw [List.range_succ_eq_map, List.map_cons, List.headD_cons]; cases cr <;> simp
      rw [hhead]; apply List.map_congr_left; intro j _
      rw [List.countP_map]
      have hmap_cr : cr = (List.range cr.length).map (fun i => cr.getD i 0) := by
        apply list_eq_of_length_getD; · simp
        · intro i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_range, hi]
      have h2 : cr.countP (fun x => decide (j < x)) =
          (List.range cr.length).countP ((fun x => decide (j < x)) ∘ fun i => cr.getD i 0) := by
        have := congrArg (List.countP (fun x => decide (j < x))) hmap_cr
        rwa [List.countP_map] at this
      rw [h2]
      have hsp : List.range (s - 2) =
          List.range cr.length ++ (List.range (s - 2 - cr.length)).map (cr.length + ·) := by
        calc List.range (s - 2)
            = List.range (cr.length + (s - 2 - cr.length)) := by rw [Nat.add_sub_of_le hcr_len_le]
          _ = List.range cr.length ++ (List.range (s - 2 - cr.length)).map (cr.length + ·) := List.range_add _ _
      rw [hsp, List.countP_append]
      have hz : ((List.range (s - 2 - cr.length)).map (cr.length + ·)).countP
          ((fun x => decide (j < x)) ∘ fun i => cr.getD i 0) = 0 := by
        rw [List.countP_eq_zero]; intro i hi
        rw [List.mem_map] at hi; rcases hi with ⟨d, _, rfl⟩
        simp only [Function.comp_apply, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : cr.length ≤ cr.length + d), Option.getD_none,
          decide_eq_true_eq]
        omega
      rw [hz, Nat.add_zero]
    rw [hconj_eq]; exact conj_involutive hPrho.2.1 hPrho.2.2
  show lemma1Case2Inv s (lemma1Case2Map s lam rho) = (lam, rho)
  rw [htau_eq]
  unfold lemma1Case2Inv
  simp only [hget_h, hget_cr, hcr_vals_eq, hdrop_tau]
  have herase_eq : sorted_tail.erase (h - rho.sum) = mu.drop s :=
    sortDesc_eq_of_perm_pairwise
      (by simpa [tail_raw] using (sortDesc_perm tail_raw).erase (h - rho.sum))
      ((sortDesc_pairwise tail_raw).sublist (List.erase_sublist _ _))
      (hPmu.2.2.sublist (List.drop_sublist s mu))
  rw [herase_eq, hmu_split, conj_involutive hP.2.1 hP.2.2]

theorem lemma1_p_ge_bound (s T r : Nat) (hs : 3 ≤ s) (hT : s ≤ T) (hr : 1 ≤ r) :
    p_ge s r * (p_le (s - 1) T * C_pge s (ceilDiv r (T - 1))) ≤
      (C_pge s (ceilDiv r (T - 1)) + p_le (s - 1) T) * p r := by
  let L := ceilDiv r (T - 1)
  let Pge := (allPartitions r).filter (fun l => l.all (· ≥ s))
  let A1 := Pge.filter (fun l => decide (T ≤ l.headD 0))
  let A2 := Pge.filter (fun l => decide (l.headD 0 < T))
  have hsplit : A1.length + A2.length = Pge.length := by
    have h1 := length_filter_add_not (fun l : List Nat => decide (T ≤ l.headD 0)) Pge
    have hnot : Pge.filter (fun l : List Nat => !decide (T ≤ l.headD 0)) = A2 := by
      apply List.filter_congr; intro l _
      show (!decide (T ≤ l.headD 0)) = decide (l.headD 0 < T)
      cases l with
      | nil =>
        simp only [List.headD_nil]
        cases h : decide (T ≤ 0) with
        | true =>
          have : T ≤ 0 := of_decide_eq_true h
          simp [show ¬(0 < T) by omega]
        | false =>
          have : ¬(T ≤ 0) := of_decide_eq_false h
          simp [show 0 < T by omega]
      | cons a _ =>
        simp only [List.headD_cons]
        cases h : decide (T ≤ a) with
        | true =>
          have : T ≤ a := of_decide_eq_true h
          simp [show ¬(a < T) by omega]
        | false =>
          have : ¬(T ≤ a) := of_decide_eq_false h
          simp [show a < T by omega]
    rwa [hnot] at h1
  have hcase1 : A1.length * p_le (s - 1) T ≤ p r := by
    let src1 := A1.flatMap (fun lam => (partsLe (s - 1) (lam.headD 0)).map (lam, ·))
    have hlen_ge : A1.length * p_le (s - 1) T ≤ src1.length := by
      have aux : ∀ xs : List (List Nat), (∀ lam ∈ xs, T ≤ lam.headD 0) →
          xs.length * p_le (s - 1) T ≤
          (xs.flatMap (fun lam => (partsLe (s - 1) (lam.headD 0)).map (lam, ·))).length := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons lam t ih =>
          have hmono := p_le_mono_n (by omega : 1 ≤ s - 1) (hxs lam (by simp))
          have ht := ih (fun x hx => hxs x (by simp [hx]))
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [Nat.succ_mul]
          show t.length * p_le (s - 1) T + p_le (s - 1) T ≤ p_le (s - 1) (lam.headD 0) + _
          omega
      exact aux A1 (fun lam hl => by simpa using (List.mem_filter.mp hl).2)
    have hnodup1 : src1.Nodup := by
      have aux : ∀ xs : List (List Nat), xs.Nodup →
          (xs.flatMap (fun lam => (partsLe (s - 1) (lam.headD 0)).map (lam, ·))).Nodup := by
        intro xs hnd; induction xs with
        | nil => simp
        | cons lam t ih =>
          have ⟨hnot, htnd⟩ := List.nodup_cons.mp hnd
          simp only [List.flatMap_cons]; rw [nodup_append_iff]
          refine ⟨nodup_map_of_inj (partsLe_nodup _ _) (fun _ _ h => (Prod.mk.inj h).2), ih htnd,
            fun p hp1 hp2 => by
              rw [List.mem_map] at hp1; rcases hp1 with ⟨_, _, rfl⟩
              rw [List.mem_flatMap] at hp2; rcases hp2 with ⟨lam', hlam', hm2⟩
              rw [List.mem_map] at hm2; rcases hm2 with ⟨_, _, he⟩
              have : lam' = lam := (Prod.mk.inj he).1; subst this; exact hnot hlam'⟩
      exact aux A1 (((allPartitions_nodup r).filter _).filter _)
    apply Nat.le_trans hlen_ge; unfold p
    apply length_le_of_inj (fun pair => sortDesc (pair.1.tail ++ pair.2)) hnodup1
    · intro ⟨lam, rho⟩ hmem
      simp only [src1, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨lam', hl, rho', hr', he⟩
      rcases Prod.mk.inj he with ⟨h1, h2⟩; subst h1; subst h2
      rw [List.mem_filter, List.mem_filter] at hl
      have hP := (mem_allPartitions_iff r lam').mp hl.1.1
      have hTle : T ≤ lam'.headD 0 := by simpa using hl.2
      have ⟨hPr, _⟩ := (mem_partsLe_iff (s - 1) (lam'.headD 0) rho').mp hr'
      cases lam' with
      | nil => simp at hTle; omega
      | cons a t =>
        simp only [List.headD_cons] at hPr
        refine (mem_allPartitions_iff r _).mpr (sortDesc_isPartition ?_ ?_)
        · simp [sum_append, hPr.1]; have := hP.1; simp at this; omega
        · intro x hx
          cases List.mem_append.mp hx with
          | inl h1 => exact hP.2.1 x (List.mem_cons_of_mem a h1)
          | inr h2 => exact hPr.2.1 x h2
    · intro ⟨lam1, rho1⟩ h1 ⟨lam2, rho2⟩ h2 heq
      have unpack : ∀ (lam rho : List Nat), (lam, rho) ∈ src1 →
          IsPartition r lam ∧ (∀ x ∈ lam, s ≤ x) ∧ T ≤ lam.headD 0 ∧
          IsPartition (lam.headD 0) rho ∧ (∀ x ∈ rho, x ≤ s - 1) := by
        intro lam rho hmem
        simp only [src1, List.mem_flatMap, List.mem_map] at hmem
        rcases hmem with ⟨lam', hl, rho', hr', he⟩
        rcases Prod.mk.inj he with ⟨h1, h2⟩; subst h1; subst h2
        rw [List.mem_filter, List.mem_filter] at hl
        have ⟨hPr, hle⟩ := (mem_partsLe_iff (s - 1) (lam'.headD 0) rho').mp hr'
        exact ⟨(mem_allPartitions_iff r lam').mp hl.1.1,
          fun x hx => by simpa using (List.all_eq_true.mp hl.1.2) x hx,
          by simpa using hl.2, hPr, hle⟩
      have ⟨hP1, hge1, hT1, hPr1, hle1⟩ := unpack lam1 rho1 h1
      have ⟨hP2, hge2, hT2, hPr2, hle2⟩ := unpack lam2 rho2 h2
      have hperm : (lam1.tail ++ rho1).Perm (lam2.tail ++ rho2) :=
        (sortDesc_perm _).symm.trans (heq ▸ sortDesc_perm _)
      have htail_eq : lam1.tail = lam2.tail := by
        have hf := hperm.filter (fun x => decide (s ≤ x))
        have hkeep : ∀ (t rho : List Nat), (∀ x ∈ t, s ≤ x) → (∀ x ∈ rho, x ≤ s - 1) →
            (t ++ rho).filter (fun x => decide (s ≤ x)) = t := fun t rho ht hr' => by
          rw [List.filter_append, filter_eq_of_all (fun x hx => by simpa using ht x hx),
              filter_eq_nil_of_all_false (fun x hx => by have := hr' x hx; simp; omega)]
          simp
        rw [hkeep _ _ (fun x hx => hge1 x (List.mem_of_mem_tail hx)) hle1,
            hkeep _ _ (fun x hx => hge2 x (List.mem_of_mem_tail hx)) hle2] at hf
        exact sortDesc_eq_of_perm_pairwise hf hP1.2.2.tail hP2.2.2.tail
      have hrho_eq : rho1 = rho2 := by
        have hf := hperm.filter (fun x => decide (x ≤ s - 1))
        have hkeep : ∀ (t rho : List Nat), (∀ x ∈ t, s ≤ x) → (∀ x ∈ rho, x ≤ s - 1) →
            (t ++ rho).filter (fun x => decide (x ≤ s - 1)) = rho := fun t rho ht hr' => by
          rw [List.filter_append, filter_eq_nil_of_all_false (fun x hx => by have := ht x hx; simp; omega),
              filter_eq_of_all (fun x hx => by simpa using hr' x hx)]
          simp
        rw [hkeep _ _ (fun x hx => hge1 x (List.mem_of_mem_tail hx)) hle1,
            hkeep _ _ (fun x hx => hge2 x (List.mem_of_mem_tail hx)) hle2] at hf
        exact sortDesc_eq_of_perm_pairwise hf hPr1.2.2 hPr2.2.2
      have hhead_eq : lam1.headD 0 = lam2.headD 0 := by rw [← hPr1.1, ← hPr2.1, hrho_eq]
      have hlam_eq : lam1 = lam2 := by
        cases lam1 with
        | nil => simp at hT1; omega
        | cons a1 t1 => cases lam2 with
          | nil => simp at hT2; omega
          | cons a2 t2 => simp at hhead_eq htail_eq; rw [hhead_eq, htail_eq]
      exact Prod.ext hlam_eq hrho_eq
  have hcase2 : A2.length * C_pge s L ≤ p r := by
    let src2 := listProd A2 (allPartsLeUpTo (s - 2) L)
    rw [show A2.length * C_pge s L = src2.length by rw [length_listProd, allPartsLeUpTo_length]; rfl]
    unfold p
    apply length_le_of_inj (fun pair => lemma1Case2Map s pair.1 pair.2)
      (nodup_listProd (((allPartitions_nodup r).filter _).filter _) (allPartsLeUpTo_nodup (s - 2) L))
    · intro ⟨lam, rho⟩ hmem
      rcases mem_listProd.mp hmem with ⟨hl, hrho⟩
      rw [List.mem_filter, List.mem_filter] at hl
      have hP := (mem_allPartitions_iff r lam).mp hl.1.1
      have hhead_lt : lam.headD 0 < T := by simpa using hl.2
      have hle : ∀ x ∈ lam, x ≤ T - 1 := fun x hx => by
        cases lam with | nil => simp at hx | cons a _ =>
          simp only [List.headD_cons] at hhead_lt
          cases List.mem_cons.mp hx with
          | inl he => subst he; omega
          | inr hm => have := (List.pairwise_cons.mp hP.2.2).1 x hm; omega
      exact (mem_allPartitions_iff r _).mpr
        (lemma1_case2_map_and_inv hs hT hr hP (fun x hx => by simpa using (List.all_eq_true.mp hl.1.2) x hx) hle hrho).1
    · intro ⟨lam1, rho1⟩ h1 ⟨lam2, rho2⟩ h2 heq
      have inv_of : ∀ (lam rho : List Nat), (lam, rho) ∈ src2 →
          lemma1Case2Inv s (lemma1Case2Map s lam rho) = (lam, rho) := by
        intro lam rho hmem
        rcases mem_listProd.mp hmem with ⟨hl, hrho⟩
        rw [List.mem_filter, List.mem_filter] at hl
        have hP := (mem_allPartitions_iff r lam).mp hl.1.1
        have hhead_lt : lam.headD 0 < T := by simpa using hl.2
        have hle : ∀ x ∈ lam, x ≤ T - 1 := fun x hx => by
          cases lam with | nil => simp at hx | cons a _ =>
            simp only [List.headD_cons] at hhead_lt
            cases List.mem_cons.mp hx with
            | inl he => subst he; omega
            | inr hm => have := (List.pairwise_cons.mp hP.2.2).1 x hm; omega
        exact (lemma1_case2_map_and_inv hs hT hr hP (fun x hx => by simpa using (List.all_eq_true.mp hl.1.2) x hx) hle hrho).2
      have hd := congrArg (lemma1Case2Inv s) heq
      rw [inv_of lam1 rho1 h1, inv_of lam2 rho2 h2] at hd
      exact hd
  have hc1 := Nat.mul_le_mul_right (C_pge s L) hcase1
  have hc2 := Nat.mul_le_mul_right (p_le (s - 1) T) hcase2
  show Pge.length * (p_le (s - 1) T * C_pge s L) ≤ (C_pge s L + p_le (s - 1) T) * p r
  rw [← hsplit, Nat.add_mul, Nat.add_mul]
  rw [show A1.length * (p_le (s - 1) T * C_pge s L) = A1.length * p_le (s - 1) T * C_pge s L by rw [Nat.mul_assoc]]
  rw [show A2.length * (p_le (s - 1) T * C_pge s L) = A2.length * C_pge s L * p_le (s - 1) T by
    rw [Nat.mul_comm (p_le (s - 1) T) (C_pge s L), Nat.mul_assoc]]
  rw [Nat.mul_comm (C_pge s L) (p r), Nat.mul_comm (p_le (s - 1) T) (p r)]
  exact Nat.add_le_add hc1 hc2

end PartitionParity
