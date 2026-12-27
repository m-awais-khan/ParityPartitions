/-
  Proposition 4.1 (Head-plus-tail decomposition of Q_od^eu,(A)(2m + delta)).

  Pure Lean 4 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Transfer
import PartitionParity.Lemma2

namespace PartitionParity

def subsetsOfRange : Nat → List (List Nat)
  | 0 => [[]]
  | k' + 1 =>
    let prev := subsetsOfRange k'
    prev ++ prev.map ((k' + 1) :: ·)

theorem subsetsOfRange_spec (k : Nat) :
    (∀ s ∈ subsetsOfRange k, s.Pairwise (· > ·) ∧ ∀ x ∈ s, 1 ≤ x ∧ x ≤ k) ∧
    (subsetsOfRange k).Nodup ∧
    (∀ s : List Nat, s.Pairwise (· > ·) → (∀ x ∈ s, 1 ≤ x ∧ x ≤ k) → s ∈ subsetsOfRange k) := by
  induction k with
  | zero =>
    refine ⟨by simp [subsetsOfRange], by simp [subsetsOfRange], fun s _ hs => by
      cases s with | nil => simp [subsetsOfRange] | cons a _ => have := hs a (by simp); omega⟩
  | succ k ih =>
    have ⟨ihs, ihnd, ihc⟩ := ih
    unfold subsetsOfRange
    refine ⟨?_, ?_, ?_⟩
    · intro s hs; rw [List.mem_append] at hs
      cases hs with
      | inl h1 => have ⟨hpw, hb⟩ := ihs s h1
                  exact ⟨hpw, fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩⟩
      | inr h2 => rw [List.mem_map] at h2; rcases h2 with ⟨t, ht, rfl⟩
                  have ⟨hpw, hb⟩ := ihs t ht
                  exact ⟨List.Pairwise.cons (fun x hx => by have := (hb x hx).2; omega) hpw,
                    fun x hx => by cases List.mem_cons.mp hx with
                      | inl he => subst he; omega
                      | inr hm => exact ⟨(hb x hm).1, by have := (hb x hm).2; omega⟩⟩
    · rw [nodup_append_iff]
      exact ⟨ihnd, nodup_map_of_inj ihnd (fun _ _ h => (List.cons.inj h).2), fun s h1 h2 => by
        rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩
        have := (ihs ((k + 1) :: _) h1).2 (k + 1) (by simp); omega⟩
    · intro s hpw hb; rw [List.mem_append]
      cases s with
      | nil => left; exact ihc [] List.Pairwise.nil (by simp)
      | cons a t =>
        have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
        have hab := hb a (by simp)
        by_cases heq : a = k + 1
        · subst heq; right; rw [List.mem_map]
          exact ⟨t, ihc t htpw (fun x hx => ⟨(hb x (by simp [hx])).1, by have := ha x hx; omega⟩), rfl⟩
        · left
          exact ihc (a :: t) hpw (fun x hx => by cases List.mem_cons.mp hx with
            | inl h => subst h; exact ⟨hab.1, by omega⟩
            | inr hm => exact ⟨(hb x (List.mem_cons_of_mem a hm)).1, by have := ha x hm; omega⟩)

theorem subsets_parity_count (k : Nat) (hk : 1 ≤ k) (wantOdd : Bool) :
    ((subsetsOfRange k).filter (fun s => decide (s.length % 2 == 1) == wantOdd)).length =
      2 ^ (k - 1) := by
  induction k generalizing wantOdd with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => cases wantOdd <;> decide
    | succ k'' =>
      unfold subsetsOfRange
      rw [List.filter_append, List.length_append, List.filter_map]
      have hflip : ((subsetsOfRange (k'' + 1)).filter
          ((fun s => decide (s.length % 2 == 1) == wantOdd) ∘ ((k'' + 2) :: ·))).length =
          ((subsetsOfRange (k'' + 1)).filter
            (fun s => decide (s.length % 2 == 1) == !wantOdd)).length := by
        congr 1; apply List.filter_congr; intro s _
        simp only [Function.comp_apply, List.length_cons]
        have h2 : s.length % 2 = 0 ∨ s.length % 2 = 1 := by omega
        rcases h2 with h | h <;> cases wantOdd <;> simp [h, Nat.add_mod]
      rw [List.length_map, hflip, ih (by omega) wantOdd, ih (by omega) (!wantOdd)]
      simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.mul_two]

theorem sum_odd_half : ∀ (odds : List Nat), (∀ x ∈ odds, x % 2 = 1) →
    2 * (odds.map (fun o => (o - 1) / 2)).sum + odds.length = odds.sum
  | [], _ => by simp
  | o :: os, h => by
    have := h o (by simp); have := sum_odd_half os (fun x hx => h x (by simp [hx])); simp; omega

theorem sum_even_half : ∀ (evens : List Nat), (∀ x ∈ evens, x % 2 = 0) →
    2 * (evens.map (fun e => e / 2)).sum = evens.sum
  | [], _ => by simp
  | e :: es, h => by
    have := h e (by simp); have := sum_even_half es (fun x hx => h x (by simp [hx])); simp; omega

theorem sum_strictDesc_le_tri : ∀ (k : Nat) (s : List Nat),
    s.Pairwise (· > ·) → (∀ x ∈ s, 1 ≤ x ∧ x ≤ k) →
    s.sum ≤ k * (k + 1) / 2
  | 0, s, _, hb => by cases s with | nil => simp | cons a _ => have := hb a (by simp); omega
  | k + 1, s, hpw, hb => by
    have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.mul_comm (k + 1) (k + 2), Nat.add_mul k 2 (k + 1)]
      rw [h1, Nat.add_mul_div_left _ _ (by omega)]
    cases s with
    | nil => simp
    | cons a t =>
      have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
      have hab := hb a (by simp)
      by_cases heq : a = k + 1
      · subst heq
        have := sum_strictDesc_le_tri k t htpw (fun x hx => ⟨(hb x (by simp [hx])).1, by have := ha x hx; omega⟩)
        rw [show k + 1 + 1 = k + 2 from rfl, htri]; simp only [List.sum_cons]; omega
      · have := sum_strictDesc_le_tri k (a :: t) hpw (fun x hx => by
          cases List.mem_cons.mp hx with
          | inl h => subst h; exact ⟨hab.1, by omega⟩
          | inr hm => exact ⟨(hb x (List.mem_cons_of_mem a hm)).1, by have := ha x hm; omega⟩)
        rw [show k + 1 + 1 = k + 2 from rfl, htri]; omega

def tailMap (l : List Nat) : List Nat × Bool :=
  let odds := l.filter (· % 2 == 1)
  let evens := l.filter (· % 2 == 0)
  let cs := odds.map (fun o => (o - 1) / 2)
  let ds := evens.map (fun e => e / 2)
  let k := cs.length / 2
  let eps := cs.contains 1
  (sortDesc (ds ++ cs.filter (· > 1) ++ List.replicate (k + if eps then 1 else 0) 1), eps)

def tailInv (delta : Nat) (nu : List Nat) (eps : Bool) : List Nat :=
  let k := mult nu 1 - (if eps then 1 else 0)
  let no1 := nu.filter (· > 1)
  let need := 2 * k + delta - (if eps then 1 else 0)
  let cRest := no1.drop (no1.length - need)
  let ds := no1.take (no1.length - need)
  let cs := cRest ++ (if eps then [1] else [])
  ds.map (fun d => 2 * d) ++ cs.map (fun c => 2 * c + 1)

theorem tailMap_spec {J delta m : Nat} {l : List Nat}
    (hdelta : delta ≤ 1)
    (hP : IsPartition (2 * m + delta) l)
    (hQ : isQodEuABool l = true)
    (hJ_le : J ≤ ((l.filter (· % 2 == 1)).headD 0 - 1) / 2)
    (hJ : 2 ≤ J) :
    (tailMap l).1 ∈ VSet J m ∧
    tailInv delta (tailMap l).1 (tailMap l).2 =
      l.filter (· % 2 == 0) ++ l.filter (· % 2 == 1) := by
  simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hQ
  rcases hQ with ⟨hall2, hodds_ne, hodds_ni, hodds_dist, hord⟩
  let odds := l.filter (· % 2 == 1)
  let evens := l.filter (· % 2 == 0)
  have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by simpa using (List.mem_filter.mp hx).2
  have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
  have hodds_ge3 : ∀ x ∈ odds, 3 ≤ x := fun x hx => by
    have := hall2 x (List.mem_filter.mp hx).1; have := hodds_odd x hx; omega
  have hord' : ∀ o ∈ odds, ∀ e ∈ evens, o < e := hord
  let cs := odds.map (fun o => (o - 1) / 2)
  let ds := evens.map (fun e => e / 2)
  have hsum_split : evens.sum + odds.sum = 2 * m + delta := by
    have := perm_sum_eq (perm_filter_even_odd l); rw [sum_append] at this; exact this.symm.trans hP.1
  have h1 := sum_odd_half odds hodds_odd
  have h2 := sum_even_half evens hevens_even
  have hlen_mod : cs.length % 2 = delta := by simp [cs]; omega
  let k := cs.length / 2
  have hcs_len : cs.length = 2 * k + delta := by omega
  have hsum_half : ds.sum + cs.sum + k = m := by simp only [cs, ds, List.length_map] at hcs_len ⊢; omega
  have hodds_gt : odds.Pairwise (· > ·) :=
    strictDesc_of_pairwise_nodup odds ((isNonInc_iff_pairwise odds).mp hodds_ni) (List.all_eq_true.mpr hodds_dist)
  have hcs_gt : cs.Pairwise (· > ·) := by
    rw [List.pairwise_map]
    exact hodds_gt.imp_of_mem (fun {o1 o2} ho1 ho2 hgt => by
      have := hodds_odd o1 ho1; have := hodds_odd o2 ho2; omega)
  have hds_ge : ds.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]; exact (hP.2.2.filter _).imp (fun h => by omega)
  have hcs_ge1 : ∀ c ∈ cs, 1 ≤ c := fun c hc => by
    rw [List.mem_map] at hc; rcases hc with ⟨o, ho, rfl⟩; have := hodds_ge3 o ho; omega
  have hodds_nonnil : odds ≠ [] := by
    intro hnil
    first
    | (rcases hodds_ne with ⟨x, hx1, hx2⟩; have hx : x ∈ odds := List.mem_filter.mpr ⟨hx1, by simp [hx2]⟩; rw [hnil] at hx; cases hx)
    | (have h' : odds.isEmpty = false := hodds_ne; rw [hnil] at h'; simp at h')
  have hcs_head_ge_J : J ≤ cs.headD 0 := by
    cases ho : odds with
    | nil => exact absurd ho hodds_nonnil
    | cons o1 os =>
      have hJ' : J ≤ (odds.headD 0 - 1) / 2 := hJ_le
      rw [ho, List.headD_cons] at hJ'
      show J ≤ (odds.map (fun o => (o - 1) / 2)).headD 0
      rw [ho]; exact hJ'
  have hds_gt_cs : ∀ d ∈ ds, ∀ c ∈ cs, c < d := fun d hd c hc => by
    rw [List.mem_map] at hd hc; rcases hd with ⟨e, he, rfl⟩; rcases hc with ⟨o, ho, rfl⟩
    have := hord' o ho e he; have := hodds_odd o ho; have := hevens_even e he; omega
  have hds_ge_Jp1 : ∀ d ∈ ds, J + 1 ≤ d := fun d hd => by
    cases hc : cs with | nil => simp [hc] at hcs_head_ge_J; omega | cons c1 _ =>
      have := hcs_head_ge_J; simp [hc] at this; have := hds_gt_cs d hd c1 (by simp [hc]); omega
  let eps := cs.contains 1
  let epsN := if eps then 1 else 0
  have hcs_gt1_len : (cs.filter (· > 1)).length + epsN = cs.length := by
    have hpart := length_filter_add_not (· > 1) cs
    have heq_f : cs.filter (fun x : Nat => !decide (x > 1)) = cs.filter (· == 1) := by
      apply List.filter_congr; intro x hx; have := hcs_ge1 x hx
      show (!decide (x > 1)) = (x == 1)
      by_cases h : x = 1
      · subst h; rfl
      · have h' : x > 1 := by omega
        simp [h, h']
    have h1_cnt : (cs.filter (· == 1)).length = epsN := by
      have auxl : ∀ xs : List Nat, (xs.filter (· == 1)).length = xs.count 1 := by
        intro xs; induction xs with
        | nil => rfl
        | cons a t ih =>
          by_cases h : a = 1
          · subst h; simp [List.filter_cons, List.count_cons, ih]
          · simp [List.filter_cons, List.count_cons, h, ih]
      rw [auxl]
      by_cases hm : 1 ∈ cs
      · have hnd : cs.Nodup := hcs_gt.imp (fun h => by omega)
        simp [epsN, eps, contains_iff_mem', hm, nodup_count_eq_one_of_mem hnd hm]
      · simp [epsN, eps, contains_iff_mem', hm, List.count_eq_zero.mpr hm]
    rw [heq_f, h1_cnt] at hpart; exact hpart
  let raw := ds ++ cs.filter (· > 1) ++ List.replicate (k + epsN) 1
  let nu := sortDesc raw
  have hraw_sum : raw.sum = m := by
    have hs := sum_filter_add_not (· > 1) cs
    have heq_f : cs.filter (fun x : Nat => !decide (x > 1)) = cs.filter (· == 1) := by
      apply List.filter_congr; intro x hx; have := hcs_ge1 x hx
      show (!decide (x > 1)) = (x == 1)
      by_cases h : x = 1
      · subst h; rfl
      · have h' : x > 1 := by omega
        simp [h, h']
    have h1sum : (cs.filter (· == 1)).sum = epsN := by
      have aux : ∀ xs : List Nat, (xs.filter (· == 1)).sum = xs.count 1 := by
        intro xs; induction xs with | nil => simp | cons a _ ih =>
          by_cases h : a = 1
          · subst h; simp [List.filter_cons, List.count_cons, ih]; omega
          · simp [List.filter_cons, List.count_cons, h, ih]
      rw [aux]
      by_cases hm : 1 ∈ cs
      · have hnd : cs.Nodup := hcs_gt.imp (fun h => by omega)
        simp [epsN, eps, contains_iff_mem', hm, nodup_count_eq_one_of_mem hnd hm]
      · simp [epsN, eps, contains_iff_mem', hm, List.count_eq_zero.mpr hm]
    rw [heq_f, h1sum] at hs
    simp only [raw, sum_append, sum_replicate, Nat.mul_one]; omega
  have hraw_pos : ∀ x ∈ raw, 0 < x := fun x hx => by
    simp only [raw, List.mem_append, List.mem_replicate] at hx
    rcases hx with (h1' | h2') | ⟨_, rfl⟩
    · have := hds_ge_Jp1 x h1'; omega
    · have := (List.mem_filter.mp h2').2; simp at this; omega
    · omega
  have hPnu : IsPartition m nu := sortDesc_isPartition hraw_sum hraw_pos
  have hperm_nu : nu.Perm raw := sortDesc_perm raw
  have hmult_nu : ∀ i, 2 ≤ i → i ≤ J → mult nu i ≤ 1 := fun i hi2 _ => by
    unfold mult; rw [hperm_nu.count_eq]; simp only [raw, List.count_append, List.count_replicate]
    have hd_z : ds.count i = 0 := List.count_eq_zero.mpr (fun hm => by have := hds_ge_Jp1 i hm; omega)
    have hr_z : (if 1 == i then k + epsN else 0) = 0 := by simp [show (1 == i) = false by simp; omega]
    have hc_le : (cs.filter (· > 1)).count i ≤ 1 := by
      have hnd : (cs.filter (· > 1)).Nodup := (hcs_gt.imp (fun h => by omega)).filter _
      by_cases hm : i ∈ cs.filter (· > 1)
      · rw [nodup_count_eq_one_of_mem hnd hm]; exact Nat.le_refl 1
      · rw [List.count_eq_zero.mpr hm]; omega
    omega
  have hm1_eq : mult nu 1 = k + epsN := by
    unfold mult; rw [hperm_nu.count_eq]; simp only [raw, List.count_append, List.count_replicate]
    have hd_z : ds.count 1 = 0 := List.count_eq_zero.mpr (fun hm => by have := hds_ge_Jp1 1 hm; omega)
    have hc_z : (cs.filter (· > 1)).count 1 = 0 := List.count_eq_zero.mpr (fun hm => by
      have := (List.mem_filter.mp hm).2; simp at this)
    simp [hd_z, hc_z]
  have hc1_ge_len : cs.length ≤ cs.headD 0 := by
    have aux : ∀ xs : List Nat, xs.Pairwise (· > ·) → (∀ x ∈ xs, 1 ≤ x) → xs.length ≤ xs.headD 0 := by
      intro xs hpw hp; induction xs with | nil => simp | cons a t ih =>
        have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
        have ht := ih htpw (fun x hx => hp x (by simp [hx]))
        cases t with | nil => simp; exact hp a (by simp) | cons b _ =>
          simp at ht ⊢; have := ha b (by simp); omega
    exact aux cs hcs_gt hcs_ge1
  have hc1_le_head : cs.headD 0 ≤ nu.headD 0 := by
    cases hcs_c : cs with | nil => simp [hcs_c] at hcs_head_ge_J; omega | cons c1 _ =>
      have hc1_gt1 : 1 < c1 := by simp [hcs_c] at hcs_head_ge_J; omega
      have hc1_in : c1 ∈ nu := hperm_nu.symm.subset (by simp [raw, List.mem_append, List.mem_filter, hcs_c, hc1_gt1])
      cases hnu_c : nu with | nil => rw [hnu_c] at hc1_in; simp at hc1_in | cons _ _ =>
        simp only [List.headD_cons, hcs_c]; rw [hnu_c] at hc1_in
        cases List.mem_cons.mp hc1_in with
        | inl he => subst he; exact Nat.le_refl _
        | inr hm => have hpw := hPnu.2.2; rw [hnu_c] at hpw; exact (List.pairwise_cons.mp hpw).1 c1 hm
  have hmem_V : nu ∈ VSet J m := by
    rw [VSet, List.mem_filter]
    refine ⟨(mem_allPartitions_iff m nu).mpr hPnu, ?_⟩
    simp only [isVBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun d hd => hmult_nu (d + 2) (by omega) (by rw [List.mem_range] at hd; omega), ?_⟩
    have : epsN ≤ 1 := by simp [epsN]; split <;> omega
    rw [hm1_eq]; omega
  have hno1_eq : nu.filter (· > 1) = ds ++ cs.filter (· > 1) := by
    have hpw_rhs : (ds ++ cs.filter (· > 1)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      exact ⟨hds_ge, (hcs_gt.filter _).imp Nat.le_of_lt,
        fun d hd c hc => Nat.le_of_lt (hds_gt_cs d hd c (List.mem_filter.mp hc).1)⟩
    have hr : raw.filter (· > 1) = ds ++ cs.filter (· > 1) := by
      simp only [raw, List.filter_append]
      have hf1 : ds.filter (· > 1) = ds := filter_eq_of_all (fun x hx => by have := hds_ge_Jp1 x hx; simp; omega)
      have hf2 : (cs.filter (· > 1)).filter (· > 1) = cs.filter (· > 1) := filter_eq_of_all (fun x hx => (List.mem_filter.mp hx).2)
      have hf3 : (List.replicate (k + epsN) 1).filter (· > 1) = [] :=
        filter_eq_nil_of_all_false (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
      rw [hf1, hf2, hf3, List.append_nil]
    exact sortDesc_eq_of_perm_pairwise (by rw [← hr]; exact hperm_nu.filter _) (hPnu.2.2.filter _) hpw_rhs
  have hcs_back : cs.filter (· > 1) ++ (if eps then [1] else []) = cs := by
    by_cases h1' : 1 ∈ cs
    · have heps : eps = true := by simp [eps, contains_iff_mem', h1']
      simp only [heps, ↓reduceIte]
      have hpw_lhs : (cs.filter (· > 1) ++ [1]).Pairwise (· ≥ ·) := by
        rw [List.pairwise_append]
        exact ⟨(hcs_gt.filter _).imp Nat.le_of_lt, List.pairwise_singleton _ _,
          fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; have := (List.mem_filter.mp hx).2; simp only [decide_eq_true_eq] at this; omega⟩
      have hperm_c : (cs.filter (· > 1) ++ [1]).Perm cs := by
        rw [perm_iff_count']; intro x; rw [List.count_append]
        by_cases hx1 : x = 1
        · subst hx1
          have h1 : (cs.filter (· > 1)).count 1 = 0 :=
            List.count_eq_zero.mpr (fun hm => by have := (List.mem_filter.mp hm).2; simp at this)
          have h2 : [1].count 1 = 1 := rfl
          rw [h1, h2, nodup_count_eq_one_of_mem (hcs_gt.imp (fun h => by omega)) h1']
        · by_cases hgt : 1 < x
          · have h1 : (cs.filter (· > 1)).count x = cs.count x := by
              rw [List.count_filter]; exact decide_eq_true (by omega)
            have h2 : [1].count x = 0 := List.count_eq_zero.mpr (by simp; omega)
            rw [h1, h2, Nat.add_zero]
          · have hx0 : x = 0 := by omega
            subst hx0
            have h1 : (cs.filter (· > 1)).count 0 = 0 :=
              List.count_eq_zero.mpr (fun hm => by have := (List.mem_filter.mp hm).2; simp at this)
            have h2 : [1].count 0 = 0 := rfl
            rw [h1, h2, List.count_eq_zero.mpr (fun hm => by have := hcs_ge1 0 hm; omega)]
      exact sortDesc_eq_of_perm_pairwise hperm_c hpw_lhs (hcs_gt.imp Nat.le_of_lt)
    · have heps : eps = false := by simp [eps, contains_iff_mem', h1']
      simp only [heps, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact filter_eq_of_all (fun x hx => by have := hcs_ge1 x hx; have : x ≠ 1 := fun h => h1' (h ▸ hx); simp; omega)
  refine ⟨hmem_V, ?_⟩
  unfold tailInv
  have hk_rec : mult nu 1 - epsN = k := by rw [hm1_eq]; omega
  have hneed_eq : 2 * k + delta - epsN = (cs.filter (· > 1)).length := by omega
  change (let k' := mult nu 1 - epsN; let no1 := nu.filter (· > 1); let need := 2 * k' + delta - epsN;
          (no1.take (no1.length - need)).map (fun d => 2 * d) ++
          (no1.drop (no1.length - need) ++ if eps then [1] else []).map (fun c => 2 * c + 1)) = evens ++ odds
  simp only [hk_rec, hneed_eq, hno1_eq, show (ds ++ cs.filter (· > 1)).length - (cs.filter (· > 1)).length = ds.length by simp,
    List.take_left, List.drop_left, hcs_back]
  congr 1
  · simp only [ds, List.map_map]; have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 0) →
      xs.map ((fun d => 2 * d) ∘ (fun e => e / 2)) = xs := by
        intro xs hx; induction xs with | nil => simp | cons a _ ih =>
          have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
    exact aux evens hevens_even
  · simp only [cs, List.map_map]; have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) →
      xs.map ((fun c => 2 * c + 1) ∘ (fun o => (o - 1) / 2)) = xs := by
        intro xs hx; induction xs with | nil => simp | cons a _ ih =>
          have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
    exact aux odds hodds_odd

/-- Proposition 4.1 (clean unified form using monotonic upper bound `p_ge (j + 1) m`). -/
theorem decomp_bound (J delta m : Nat) (hdelta : delta ≤ 1) (hJ : 4 ≤ J)
    (hm : J * (J - 1) / 2 + J / 2 < m) :
    q_od_eu_A (2 * m + delta) ≤
      (if delta = 1 then p_ge 2 (m - 1) else 0) +
      ((List.range (J - 2)).map (fun i =>
        let j := i + 2
        2 ^ (j - 2) * p_ge (j + 1) m)).sum +
      2 * cardV J m := by
  let Q := (allPartitions (2 * m + delta)).filter isQodEuABool
  let c1Of : List Nat → Nat := fun l => ((l.filter (· % 2 == 1)).headD 0 - 1) / 2
  let Qtail := Q.filter (fun l => decide (J ≤ c1Of l))
  let Qhead := Q.filter (fun l => decide (c1Of l < J))
  have hsplit : Qtail.length + Qhead.length = Q.length := by
    have h1 := length_filter_add_not (fun l => decide (J ≤ c1Of l)) Q
    have hnot : (Q.filter (fun l => !decide (J ≤ c1Of l))).length = Qhead.length := by
      congr 1; apply List.filter_congr; intro l _
      show (!decide (J ≤ c1Of l)) = decide (c1Of l < J)
      by_cases h : J ≤ c1Of l <;> simp [h] <;> omega
    rw [hnot] at h1; exact h1
  have hc1_pos : ∀ l ∈ Q, 1 ≤ c1Of l := fun l hl => by
    have hlQ := (List.mem_filter.mp hl).2
    simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hlQ
    have hall2 := hlQ.1; have hne := hlQ.2.1
    cases ho : l.filter (· % 2 == 1) with | nil => (first | simp [ho] at hne | (rcases hne with ⟨x, hx1, hx2⟩; have hx : x ∈ l.filter (· % 2 == 1) := List.mem_filter.mpr ⟨hx1, by simp [hx2]⟩; rw [ho] at hx; cases hx)) | cons o1 _ =>
      have hmem_o1 : o1 ∈ l.filter (· % 2 == 1) := by rw [ho]; exact List.mem_cons_self _ _
      have hge := hall2 o1 (List.mem_filter.mp hmem_o1).1
      have hod : o1 % 2 = 1 := beq_iff_eq.mp (List.mem_filter.mp hmem_o1).2
      simp only [c1Of, ho, List.headD_cons]; omega
  have htail : Qtail.length ≤ 2 * cardV J m := by
    let dst := listProd (VSet J m) [false, true]
    rw [show 2 * cardV J m = dst.length by rw [length_listProd, Nat.mul_comm]; rfl]
    apply length_le_of_inj tailMap (((allPartitions_nodup _).filter _).filter _)
    · intro l hl
      rw [List.mem_filter, List.mem_filter] at hl
      have hJ_le' : J ≤ ((l.filter (· % 2 == 1)).headD 0 - 1) / 2 := by
        simpa [c1Of] using hl.2
      have hV := (tailMap_spec (J := J) hdelta ((mem_allPartitions_iff _ l).mp hl.1.1) hl.1.2 hJ_le' (by omega)).1
      have hbool : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
      exact mem_listProd.mpr ⟨hV, hbool (tailMap l).2⟩
    · intro l1 h1 l2 h2 heq
      rw [List.mem_filter, List.mem_filter] at h1 h2
      have hP1 := (mem_allPartitions_iff _ l1).mp h1.1.1
      have hP2 := (mem_allPartitions_iff _ l2).mp h2.1.1
      have hJ1 : J ≤ ((l1.filter (· % 2 == 1)).headD 0 - 1) / 2 := by simpa [c1Of] using h1.2
      have hJ2 : J ≤ ((l2.filter (· % 2 == 1)).headD 0 - 1) / 2 := by simpa [c1Of] using h2.2
      have hi1 := (tailMap_spec (J := J) hdelta hP1 h1.1.2 hJ1 (by omega)).2
      have hi2 := (tailMap_spec (J := J) hdelta hP2 h2.1.2 hJ2 (by omega)).2
      have hres : tailInv delta (tailMap l1).1 (tailMap l1).2 = tailInv delta (tailMap l2).1 (tailMap l2).2 := by rw [heq]
      rw [hi1, hi2] at hres
      exact sortDesc_eq_of_perm_pairwise
        ((perm_filter_even_odd l1).trans (hres ▸ (perm_filter_even_odd l2).symm)) hP1.2.2 hP2.2.2
  let extractS : List Nat → List Nat := fun l => ((l.filter (· % 2 == 1)).tail).map (fun o => (o - 1) / 2)
  let extractDs : List Nat → List Nat := fun l => (l.filter (· % 2 == 0)).map (fun e => e / 2)
  let sigmaOf : Nat → List Nat → Nat := fun j s => j + s.sum + (s.length + 1 - delta) / 2
  have hhead_j : ∀ j : Nat, 2 ≤ j → j ≤ J - 1 →
      (Q.filter (fun l => decide (c1Of l = j))).length ≤ 2 ^ (j - 2) * p_ge (j + 1) m := by
    intro j hj2 hjJ
    let wantOdd : Bool := decide (delta = 0)
    let subs := (subsetsOfRange (j - 1)).filter (fun s => decide (s.length % 2 == 1) == wantOdd)
    let src := subs.flatMap (fun s =>
      ((allPartitions (m - sigmaOf j s)).filter (fun d => d.all (· ≥ j + 1))).map (s, ·))
    have hsubs_len : subs.length = 2 ^ (j - 2) := by
      have := subsets_parity_count (j - 1) (by omega) wantOdd
      rwa [show j - 1 - 1 = j - 2 by omega] at this
    have hall_pos : ∀ s ∈ subs, 1 ≤ m - sigmaOf j s := fun s hs => by
      have ⟨hpw, hb⟩ := (subsetsOfRange_spec (j - 1)).1 s (List.mem_filter.mp hs).1
      have hss := sum_strictDesc_le_tri (j - 1) s hpw hb
      have hlen_le : s.length ≤ j - 1 := by
        have aux : ∀ k (s' : List Nat), s'.Pairwise (· > ·) → (∀ x ∈ s', 1 ≤ x ∧ x ≤ k) → s'.length ≤ k := by
          intro k; induction k with
          | zero => intro s' _ hb'; cases s' with | nil => simp | cons a _ => have := hb' a (by simp); omega
          | succ k ih => intro s' hpw' hb'; cases s' with | nil => simp | cons a t =>
            have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw'
            have hab := hb' a (by simp)
            have := ih t htpw (fun x hx => ⟨(hb' x (by simp [hx])).1, by have := ha x hx; omega⟩)
            simp; omega
        exact aux (j - 1) s hpw hb
      have htri : j + (j - 1) * j / 2 = j * (j + 1) / 2 := by
        have h1' : j * (j + 1) = (j - 1) * j + 2 * j := by
          rw [Nat.mul_comm j (j + 1), show j + 1 = (j - 1) + 2 by omega, Nat.add_mul]
        rw [h1', Nat.add_mul_div_left _ _ (by omega)]; omega
      rw [show (j - 1) * (j - 1 + 1) = (j - 1) * j by congr 1; omega] at hss
      have h1' : j * (j + 1) / 2 ≤ J * (J - 1) / 2 := by
        apply div_le_div_right'
        have := Nat.mul_le_mul hjJ (by omega : j + 1 ≤ J)
        rwa [Nat.mul_comm (J - 1) J] at this
      unfold sigmaOf; omega
    have hsrc_le : src.length ≤ 2 ^ (j - 2) * p_ge (j + 1) m := by
      have aux : ∀ xs : List (List Nat), (∀ s ∈ xs, 1 ≤ m - sigmaOf j s) →
          (xs.flatMap (fun s =>
            ((allPartitions (m - sigmaOf j s)).filter (fun d => d.all (· ≥ j + 1))).map (s, ·))).length ≤
          xs.length * p_ge (j + 1) m := by
        intro xs hxs; induction xs with | nil => simp | cons s xs ih =>
          have hmono := p_ge_mono (s := j + 1) (hxs s (by simp)) (Nat.sub_le m (sigmaOf j s))
          have ht := ih (fun t ht => hxs t (by simp [ht]))
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [Nat.succ_mul]
          show p_ge (j + 1) (m - sigmaOf j s) + _ ≤ xs.length * p_ge (j + 1) m + p_ge (j + 1) m
          omega
      rw [← hsubs_len]; exact aux subs hall_pos
    have hextract : ∀ l ∈ Q.filter (fun l => decide (c1Of l = j)),
        extractS l ∈ subs ∧ IsPartition (m - sigmaOf j (extractS l)) (extractDs l) ∧
        (∀ d ∈ extractDs l, j + 1 ≤ d) ∧
        l.filter (· % 2 == 0) ++ l.filter (· % 2 == 1) =
          (extractDs l).map (fun d => 2 * d) ++ (j :: extractS l).map (fun c => 2 * c + 1) := by
      intro l hl; rw [List.mem_filter, List.mem_filter] at hl
      rcases hl with ⟨⟨hlP, hlQ⟩, hc1_eq⟩
      have hP := (mem_allPartitions_iff _ l).mp hlP
      have hc1_eq' : c1Of l = j := by simpa using hc1_eq
      simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hlQ
      rcases hlQ with ⟨hall2, hodds_ne, hodds_ni, hodds_dist, hord⟩
      let odds := l.filter (· % 2 == 1); let evens := l.filter (· % 2 == 0)
      have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by simpa using (List.mem_filter.mp hx).2
      have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
      have hodds_ge3 : ∀ x ∈ odds, 3 ≤ x := fun x hx => by
        have := hall2 x (List.mem_filter.mp hx).1; have := hodds_odd x hx; omega
      have hord' : ∀ o ∈ odds, ∀ e ∈ evens, o < e := hord
      have hodds_gt := strictDesc_of_pairwise_nodup odds ((isNonInc_iff_pairwise odds).mp hodds_ni)
        (List.all_eq_true.mpr hodds_dist)
      have hodds_nonnil : odds ≠ [] := by
        intro hnil
        first
        | (rcases hodds_ne with ⟨x, hx1, hx2⟩; have hx : x ∈ odds := List.mem_filter.mpr ⟨hx1, by simp [hx2]⟩; rw [hnil] at hx; cases hx)
        | (have h' : odds.isEmpty = false := hodds_ne; rw [hnil] at h'; simp at h')
      let cs := odds.map (fun o => (o - 1) / 2); let ds := evens.map (fun e => e / 2)
      have hcs_gt : cs.Pairwise (· > ·) := by
        rw [List.pairwise_map]
        exact hodds_gt.imp_of_mem (fun {o1 o2} h1 h2 hgt => by have := hodds_odd o1 h1; have := hodds_odd o2 h2; omega)
      have hcs_eq : cs = j :: extractS l := by
        cases ho : odds with
        | nil => exact absurd ho hodds_nonnil
        | cons o1 os =>
          have hc : (odds.headD 0 - 1) / 2 = j := hc1_eq'
          rw [ho, List.headD_cons] at hc
          show odds.map (fun o => (o - 1) / 2) = j :: (odds.tail).map (fun o => (o - 1) / 2)
          rw [ho]; simp [hc]
      have hs_pw : (extractS l).Pairwise (· > ·) := by rw [hcs_eq] at hcs_gt; exact (List.pairwise_cons.mp hcs_gt).2
      have hs_b : ∀ x ∈ extractS l, 1 ≤ x ∧ x ≤ j - 1 := fun x hx => by
        have hhead : x < j := by rw [hcs_eq] at hcs_gt; exact (List.pairwise_cons.mp hcs_gt).1 x hx
        have hm : x ∈ cs := by rw [hcs_eq]; exact List.mem_cons_of_mem j hx
        rw [List.mem_map] at hm; rcases hm with ⟨o, ho, rfl⟩; have := hodds_ge3 o ho; omega
      have hsum_split : evens.sum + odds.sum = 2 * m + delta := by
        have := perm_sum_eq (perm_filter_even_odd l); rw [sum_append] at this; exact this.symm.trans hP.1
      have h1 := sum_odd_half odds hodds_odd; have h2 := sum_even_half evens hevens_even
      have hcs_len_eq : odds.length = (extractS l).length + 1 := by
        have : cs.length = (extractS l).length + 1 := by rw [hcs_eq]; rfl
        simpa [cs] using this
      have hcs_sum_eq : (odds.map (fun o => (o - 1) / 2)).sum = j + (extractS l).sum := by
        show cs.sum = _; rw [hcs_eq]; simp
      have hwant : decide ((extractS l).length % 2 = 1) = wantOdd := by
        show _ = decide (delta = 0)
        by_cases hd : delta = 0 <;> simp [hd] <;> omega
      have hds_ge : ∀ d ∈ ds, j + 1 ≤ d := fun d hd => by
        rw [List.mem_map] at hd; rcases hd with ⟨e, he, rfl⟩
        have ho1_mem : odds.headD 0 ∈ odds := by cases ho : odds with | nil => exact absurd ho hodds_nonnil | cons _ _ => simp
        have hc1_o : (odds.headD 0 - 1) / 2 = j := hc1_eq'
        have := hord' _ ho1_mem e he; have := hodds_odd _ ho1_mem; have := hevens_even e he; omega
      have hback : evens ++ odds = ds.map (fun d => 2 * d) ++ (j :: extractS l).map (fun c => 2 * c + 1) := by
        congr 1
        · simp only [ds, List.map_map]; symm; have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 0) →
            xs.map ((fun d => 2 * d) ∘ (fun e => e / 2)) = xs := by
              intro xs hx; induction xs with | nil => simp | cons a _ ih =>
                have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
          exact aux evens hevens_even
        · rw [← hcs_eq]; simp only [cs, List.map_map]; symm; have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) →
            xs.map ((fun c => 2 * c + 1) ∘ (fun o => (o - 1) / 2)) = xs := by
              intro xs hx; induction xs with | nil => simp | cons a _ ih =>
                have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
          exact aux odds hodds_odd
      exact ⟨List.mem_filter.mpr ⟨(subsetsOfRange_spec (j - 1)).2.2 _ hs_pw hs_b, by simp [hwant]⟩,
        ⟨by have hds_eq : (extractDs l).sum = (evens.map (fun e => e / 2)).sum := rfl; unfold sigmaOf; omega, fun d hd => by have := hds_ge d hd; omega,
         by rw [List.pairwise_map]; exact (hP.2.2.filter _).imp (fun h => by omega)⟩,
        hds_ge, hback⟩
    apply Nat.le_trans _ hsrc_le
    apply length_le_of_inj (fun l => (extractS l, extractDs l)) (((allPartitions_nodup _).filter _).filter _)
    · intro l hl
      have ⟨hs_m, hds_P, hds_ge, _⟩ := hextract l hl
      simp only [src, List.mem_flatMap, List.mem_map, List.mem_filter]
      exact ⟨extractS l, hs_m, extractDs l, ⟨(mem_allPartitions_iff _ _).mpr hds_P,
        List.all_eq_true.mpr (fun d hd => by simpa using hds_ge d hd)⟩, rfl⟩
    · intro l1 h1 l2 h2 heq
      have hb1 := (hextract l1 h1).2.2.2; have hb2 := (hextract l2 h2).2.2.2
      have ⟨hs_eq, hds_eq⟩ := Prod.mk.inj heq
      have hP1 := (mem_allPartitions_iff _ l1).mp (List.mem_filter.mp (List.mem_filter.mp h1).1).1
      have hP2 := (mem_allPartitions_iff _ l2).mp (List.mem_filter.mp (List.mem_filter.mp h2).1).1
      exact sortDesc_eq_of_perm_pairwise
        ((perm_filter_even_odd l1).trans (by rw [hb1, hs_eq, hds_eq, ← hb2]; exact (perm_filter_even_odd l2).symm))
        hP1.2.2 hP2.2.2
  have hhead_1 : (Q.filter (fun l => decide (c1Of l = 1))).length ≤ if delta = 1 then p_ge 2 (m - 1) else 0 := by
    have hodd_eq3 : ∀ l ∈ Q.filter (fun l => decide (c1Of l = 1)), l.filter (· % 2 == 1) = [3] := by
      intro l hl; rw [List.mem_filter, List.mem_filter] at hl
      rcases hl with ⟨⟨_, hlQ⟩, hc1⟩
      have hc1' : c1Of l = 1 := by simpa using hc1
      simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hlQ
      rcases hlQ with ⟨hall2, hodds_ne, hodds_ni, hodds_dist, _⟩
      have hodds_odd : ∀ x ∈ l.filter (· % 2 == 1), x % 2 = 1 := fun x hx => by simpa using (List.mem_filter.mp hx).2
      have hodds_gt := strictDesc_of_pairwise_nodup _ ((isNonInc_iff_pairwise _).mp hodds_ni)
        (List.all_eq_true.mpr hodds_dist)
      cases ho : l.filter (· % 2 == 1) with | nil => (first | simp [ho] at hodds_ne | (rcases hodds_ne with ⟨x, hx1, hx2⟩; have hx : x ∈ l.filter (· % 2 == 1) := List.mem_filter.mpr ⟨hx1, by simp [hx2]⟩; rw [ho] at hx; cases hx)) | cons o1 os =>
        have : (o1 - 1) / 2 = 1 := by
          have hc : ((l.filter (· % 2 == 1)).headD 0 - 1) / 2 = 1 := hc1'
          rw [ho, List.headD_cons] at hc; exact hc
        have := hodds_odd o1 (by simp [ho])
        have ho1_3 : o1 = 3 := by omega
        subst ho1_3
        cases os with | nil => rfl | cons o2 _ =>
          rw [ho] at hodds_gt
          have := (List.pairwise_cons.mp hodds_gt).1 o2 (by simp)
          have := hall2 o2 (List.mem_filter.mp (by rw [ho]; simp)).1
          have := hodds_odd o2 (by rw [ho]; simp); omega
    by_cases hd1 : delta = 1
    · subst hd1; simp only [↓reduceIte]; unfold p_ge
      apply length_le_of_inj extractDs (((allPartitions_nodup _).filter _).filter _)
      · intro l hl
        have ho3 := hodd_eq3 l hl
        rw [List.mem_filter, List.mem_filter] at hl
        rcases hl with ⟨⟨hlP, hlQ⟩, _⟩
        have hP := (mem_allPartitions_iff _ l).mp hlP
        simp only [isQodEuABool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlQ
        let evens := l.filter (· % 2 == 0)
        have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
        have hsum_split : evens.sum + (l.filter (· % 2 == 1)).sum = 2 * m + 1 := by
          have := perm_sum_eq (perm_filter_even_odd l); rw [sum_append] at this; exact this.symm.trans hP.1
        rw [ho3] at hsum_split; simp at hsum_split
        have hev_h := sum_even_half evens hevens_even
        have hds_ge2 : ∀ d ∈ extractDs l, 2 ≤ d := fun d hd => by
          rw [List.mem_map] at hd; rcases hd with ⟨e, he, rfl⟩
          have : 3 < e := hlQ.2.2 3 (by simp [ho3]) e he
          have := hevens_even e he; omega
        rw [List.mem_filter]
        have hex_sum : (extractDs l).sum = m - 1 := by
          change (evens.map (fun e => e / 2)).sum = m - 1; omega
        exact ⟨(mem_allPartitions_iff _ _).mpr ⟨hex_sum, fun d hd => by have := hds_ge2 d hd; omega,
          by rw [List.pairwise_map]; exact (hP.2.2.filter _).imp (fun h => by omega)⟩,
          List.all_eq_true.mpr (fun d hd => by simpa using hds_ge2 d hd)⟩
      · intro l1 h1 l2 h2 heq
        have back : ∀ l, l.filter (· % 2 == 0) = (extractDs l).map (fun d => 2 * d) := fun l => by
          simp only [extractDs, List.map_map]; symm
          have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 0) →
              xs.map ((fun d => 2 * d) ∘ (fun e => e / 2)) = xs := by
            intro xs hx; induction xs with | nil => simp | cons a _ ih =>
              have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
          exact aux _ (fun x hx => by simpa using (List.mem_filter.mp hx).2)
        have hP1 := (mem_allPartitions_iff _ l1).mp (List.mem_filter.mp (List.mem_filter.mp h1).1).1
        have hP2 := (mem_allPartitions_iff _ l2).mp (List.mem_filter.mp (List.mem_filter.mp h2).1).1
        exact sortDesc_eq_of_perm_pairwise
          ((perm_filter_even_odd l1).trans (by
            rw [back l1, heq, ← back l2, hodd_eq3 l1 h1, ← hodd_eq3 l2 h2]
            exact (perm_filter_even_odd l2).symm)) hP1.2.2 hP2.2.2
    · have hd0 : delta = 0 := by omega
      subst hd0; simp only [Nat.zero_ne_one, ↓reduceIte]
      have hemp : Q.filter (fun l => decide (c1Of l = 1)) = [] := by
        apply eq_nil_of_forall_not_mem; intro l hl
        have ho3 := hodd_eq3 l hl
        have hP := (mem_allPartitions_iff _ l).mp (List.mem_filter.mp (List.mem_filter.mp hl).1).1
        have hsum_split : (l.filter (· % 2 == 0)).sum + (l.filter (· % 2 == 1)).sum = 2 * m := by
          have := perm_sum_eq (perm_filter_even_odd l); rw [sum_append] at this; exact this.symm.trans (by simpa using hP.1)
        have := sum_even_half (l.filter (· % 2 == 0)) (fun x hx => by simpa using (List.mem_filter.mp hx).2)
        rw [ho3] at hsum_split; simp at hsum_split; omega
      simp [hemp]
  have hhead_sum : Qhead.length =
      (Q.filter (fun l => decide (c1Of l = 1))).length +
      ((List.range (J - 2)).map (fun i => (Q.filter (fun l => decide (c1Of l = i + 2))).length)).sum := by
    have hsplit_k : ∀ k : Nat,
        (Q.filter (fun l => decide (c1Of l < k + 2))).length =
        (Q.filter (fun l => decide (c1Of l = 1))).length +
        ((List.range k).map (fun i => (Q.filter (fun l => decide (c1Of l = i + 2))).length)).sum := by
      intro k; induction k with
      | zero =>
        simp only [Nat.zero_add, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
        congr 1; apply List.filter_congr; intro l hl
        have := hc1_pos l hl; simp; omega
      | succ k ih =>
        rw [List.range_succ, List.map_append, sum_append, List.map_singleton, sum_singleton]
        have hpart := length_filter_add_not (fun l : List Nat => decide (c1Of l = k + 2))
          (Q.filter (fun l => decide (c1Of l < k + 3)))
        have h1' : ((Q.filter (fun l => decide (c1Of l < k + 3))).filter
            (fun l => decide (c1Of l = k + 2))).length =
            (Q.filter (fun l => decide (c1Of l = k + 2))).length := by
          congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _; simp; omega
        have h2' : ((Q.filter (fun l => decide (c1Of l < k + 3))).filter
            (fun l => !decide (c1Of l = k + 2))).length =
            (Q.filter (fun l => decide (c1Of l < k + 2))).length := by
          congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _
          show (!decide (c1Of l = k + 2) && decide (c1Of l < k + 3)) = decide (c1Of l < k + 2)
          by_cases h1 : c1Of l = k + 2 <;> by_cases h2 : c1Of l < k + 2 <;> simp [h1, h2, show c1Of l < k + 3 ↔ c1Of l < k + 2 ∨ c1Of l = k + 2 by omega]
        rw [show k + 1 + 2 = k + 3 from rfl]
        omega
    have := hsplit_k (J - 2); rwa [show J - 2 + 2 = J by omega] at this
  have hsum_j :
      ((List.range (J - 2)).map (fun i => (Q.filter (fun l => decide (c1Of l = i + 2))).length)).sum ≤
      ((List.range (J - 2)).map (fun i => 2 ^ (i + 2 - 2) * p_ge (i + 2 + 1) m)).sum := by
    have aux : ∀ is : List Nat, (∀ i ∈ is, i + 2 ≤ J - 1) →
        (is.map (fun i => (Q.filter (fun l => decide (c1Of l = i + 2))).length)).sum ≤
        (is.map (fun i => 2 ^ (i + 2 - 2) * p_ge (i + 2 + 1) m)).sum := by
      intro is hi; induction is with | nil => simp | cons i _ ih =>
        have h1' := hhead_j (i + 2) (by omega) (hi i (by simp))
        have h2' := ih (fun j hj => hi j (by simp [hj]))
        simp only [List.map_cons, List.sum_cons]; omega
    exact aux (List.range (J - 2)) (fun i hi => by rw [List.mem_range] at hi; omega)
  show Q.length ≤ (if delta = 1 then p_ge 2 (m - 1) else 0) +
      ((List.range (J - 2)).map (fun i => 2 ^ (i + 2 - 2) * p_ge (i + 2 + 1) m)).sum +
      2 * cardV J m
  omega

end PartitionParity
