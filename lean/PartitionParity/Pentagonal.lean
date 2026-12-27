/-
  Elementary combinatorial identities needed for pure-kernel finite verification:
    1. Euler's Pentagonal Number Theorem (`pentagonal_identity`) via toggle + Franklin involution.
    2. Shifted-Maya Frobenius Arm-Leg Hook Bound (`q_odd1_sq_le`):
         q_odd1(n)^2 ≤ p(n) + 2 * ∑_{j ≥ 1, 2*j^2 ≤ n} p(n - 2*j^2).
    3. Signed polynomial representation `Rep p` for `p_ge (s + 1)` (`G_poly`) and
       head counts `Q_head K delta` (`H_poly`).
    4. Head-plus-tail split (`q_od_eu_head_tail` and `q_od_eu_eq_Q_head`).

  Pure Lean 4.14.0 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Conjugate
import PartitionParity.Transfer
import PartitionParity.Decomp
import PartitionParity.Kronecker

namespace PartitionParity

/-! ## Generic Parity-Flipping Involution Principle -/

theorem involution_parity_eq {α : Type} [DecidableEq α] (S : List α) (hnd : S.Nodup)
    (f : α → α) (par : α → Bool)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hflip : ∀ x ∈ S, par (f x) = !par x) :
    (S.filter (fun x => par x == false)).length =
    (S.filter (fun x => par x == true)).length := by
  apply Nat.le_antisymm
  · apply length_le_of_inj f (hnd.filter _)
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨hmem x hx.1, ?_⟩
      rw [hflip x hx.1]
      have h0 : par x = false := by simpa using hx.2
      simp [h0]
    · intro x1 h1 x2 h2 heq
      have h1' := (List.mem_filter.mp h1).1
      have h2' := (List.mem_filter.mp h2).1
      have := congrArg f heq
      rwa [hinv x1 h1', hinv x2 h2'] at this
  · apply length_le_of_inj f (hnd.filter _)
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨hmem x hx.1, ?_⟩
      rw [hflip x hx.1]
      have h1 : par x = true := by simpa using hx.2
      simp [h1]
    · intro x1 h1 x2 h2 heq
      have h1' := (List.mem_filter.mp h1).1
      have h2' := (List.mem_filter.mp h2).1
      have := congrArg f heq
      rwa [hinv x1 h1', hinv x2 h2'] at this

/-! ## Part 1: Euler's Pentagonal Number Theorem -/

def isDistPart (n : Nat) (d : List Nat) : Prop :=
  d.sum = n ∧ (∀ x ∈ d, 0 < x) ∧ d.Pairwise (· > ·)

def distParts (n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => l.all (fun a => l.count a == 1))

theorem distParts_nodup (n : Nat) : (distParts n).Nodup :=
  (allPartitions_nodup n).filter _

theorem mem_distParts_iff (n : Nat) (d : List Nat) :
    d ∈ distParts n ↔ isDistPart n d := by
  unfold distParts isDistPart
  rw [List.mem_filter, mem_allPartitions_iff]
  constructor
  · rintro ⟨⟨hsum, hpos, hpw⟩, hdist⟩
    exact ⟨hsum, hpos, strictDesc_of_pairwise_nodup d hpw hdist⟩
  · rintro ⟨hsum, hpos, hgt⟩
    refine ⟨⟨hsum, hpos, hgt.imp Nat.le_of_lt⟩, ?_⟩
    rw [List.all_eq_true]
    intro a ha
    have hnd : d.Nodup := hgt.imp (fun h => by omega)
    simp [nodup_count_eq_one_of_mem hnd ha]

def distEven (k : Nat) : Nat := ((distParts k).filter (fun d => d.length % 2 == 0)).length
def distOdd  (k : Nat) : Nat := ((distParts k).filter (fun d => d.length % 2 == 1)).length

theorem getLastD_append_singleton (xs : List Nat) (x : Nat) :
    (xs ++ [x]).getLastD 0 = x := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih

theorem list_isEmpty_eq_false {α : Type} {xs : List α} (hne : xs ≠ []) : xs.isEmpty = false := by
  cases xs with | nil => exact absurd rfl hne | cons _ _ => rfl

theorem range_reverse_getD (n i : Nat) (hi : i < n) :
    (List.range n).reverse.getD i 0 = n - 1 - i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.reverse_append]
    change ([n] ++ (List.range n).reverse).getD i 0 = n + 1 - 1 - i
    rw [List.singleton_append]
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getD_cons_succ]
      rw [ih i' (by omega)]; omega

theorem dropLast_append_singleton (xs : List Nat) (x : Nat) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      change a :: (b :: t' ++ [x]).dropLast = a :: b :: t'
      rw [ih]

theorem dropLast_append_getLastD {xs : List Nat} (hne : xs ≠ []) :
    xs.dropLast ++ [xs.getLastD 0] = xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      change a :: ((b :: t').dropLast ++ [(b :: t').getLastD 0]) = a :: b :: t'
      rw [ih (by simp)]

theorem length_dropLast_add_one {xs : List Nat} (hne : xs ≠ []) :
    xs.dropLast.length + 1 = xs.length := by
  have h := congrArg List.length (dropLast_append_getLastD hne)
  rw [List.length_append, List.length_singleton] at h
  exact h

theorem pairwise_append_singleton {R : Nat → Nat → Prop} {xs : List Nat} {x : Nat}
    (hpw : xs.Pairwise R) (hrel : ∀ a ∈ xs, R a x) : (xs ++ [x]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hrel a ha⟩

theorem getLastD_le_mem {xs : List Nat} (hpw : xs.Pairwise (· ≥ ·)) (hne : xs ≠ []) :
    ∀ a ∈ xs, xs.getLastD 0 ≤ a := by
  have hsp := dropLast_append_getLastD hne
  intro a ha
  rw [← hsp] at hpw ha
  rw [List.pairwise_append] at hpw
  cases List.mem_append.mp ha with
  | inl h1 => exact hpw.2.2 a h1 _ (by simp)
  | inr h2 => rw [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _

theorem getLastD_lt_dropLast {xs : List Nat} (hpw : xs.Pairwise (· > ·)) (hne : xs ≠ []) :
    ∀ a ∈ xs.dropLast, xs.getLastD 0 < a := by
  have hsp := dropLast_append_getLastD hne
  intro a ha
  rw [← hsp] at hpw
  rw [List.pairwise_append] at hpw
  exact hpw.2.2 a ha _ (by simp)

theorem getLastD_mem {xs : List Nat} (hne : xs ≠ []) : xs.getLastD 0 ∈ xs := by
  rw [← dropLast_append_getLastD hne]; simp

theorem pairwise_dropLast {R : Nat → Nat → Prop} {xs : List Nat} (hpw : xs.Pairwise R) :
    xs.dropLast.Pairwise R := by
  cases xs with
  | nil => exact List.Pairwise.nil
  | cons a t =>
    have hsp := dropLast_append_getLastD (xs := a :: t) (by simp)
    rw [← hsp, List.pairwise_append] at hpw
    exact hpw.1

/-- Toggle involution on `(d, mu)` with `d.sum + mu.sum = n ≥ 1`. -/
def togglePair (p : List Nat × List Nat) : List Nat × List Nat :=
  let (d, mu) := p
  if !d.isEmpty && (mu.isEmpty || decide (d.getLastD 0 ≤ mu.getLastD 0)) then
    (d.dropLast, mu ++ [d.getLastD 0])
  else
    (d ++ [mu.getLastD 0], mu.dropLast)

theorem toggle_parity_eq (n : Nat) (hn : 1 ≤ n) :
    ((List.range (n + 1)).map (fun k => distEven k * p (n - k))).sum =
    ((List.range (n + 1)).map (fun k => distOdd k * p (n - k))).sum := by
  let S := (List.range (n + 1)).flatMap (fun k => listProd (distParts k) (allPartitions (n - k)))
  have hS_nodup : S.Nodup := by
    have aux : ∀ ks : List Nat, ks.Nodup →
        (ks.flatMap (fun k => listProd (distParts k) (allPartitions (n - k)))).Nodup := by
      intro ks hnd; induction ks with
      | nil => simp
      | cons k ks ih =>
        have ⟨hknot, hksnd⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons]; rw [nodup_append_iff]
        refine ⟨nodup_listProd (distParts_nodup k) (allPartitions_nodup (n - k)), ih hksnd,
          fun pr h1 h2 => by
            rcases mem_listProd.mp h1 with ⟨hd1, _⟩
            rw [List.mem_flatMap] at h2; rcases h2 with ⟨k', hk', h2'⟩
            rcases mem_listProd.mp h2' with ⟨hd2, _⟩
            have hs1 := ((mem_distParts_iff k pr.1).mp hd1).1
            have hs2 := ((mem_distParts_iff k' pr.1).mp hd2).1
            exact hknot (by rw [← hs1, hs2]; exact hk')⟩
    exact aux _ (nodup_range' _)
  have hS_mem : ∀ pr : List Nat × List Nat,
      pr ∈ S ↔ isDistPart pr.1.sum pr.1 ∧ IsPartition pr.2.sum pr.2 ∧ pr.1.sum + pr.2.sum = n := by
    intro ⟨d, mu⟩; simp only [S, List.mem_flatMap, List.mem_range, mem_listProd,
      mem_distParts_iff, mem_allPartitions_iff]
    constructor
    · rintro ⟨k, hk, hd, hm⟩
      have h1 : d.sum = k := hd.1
      have h2 : mu.sum = n - k := hm.1
      exact ⟨by rwa [h1], by rwa [h2], by omega⟩
    · rintro ⟨hd, hm, hsum⟩
      exact ⟨d.sum, by omega, hd, by rwa [show n - d.sum = mu.sum by omega]⟩
  have htoggle_mem : ∀ pr ∈ S, togglePair pr ∈ S ∧ togglePair (togglePair pr) = pr ∧
      ((togglePair pr).1.length % 2 == 1) = !(pr.1.length % 2 == 1) := by
    intro ⟨d, mu⟩ hpr
    have ⟨hd, hmu, hsum⟩ : isDistPart d.sum d ∧ IsPartition mu.sum mu ∧ d.sum + mu.sum = n := by
      simpa using (hS_mem (d, mu)).mp hpr
    by_cases hbr : (!d.isEmpty && (mu.isEmpty || decide (d.getLastD 0 ≤ mu.getLastD 0))) = true
    · have hd_ne : d ≠ [] := by
        intro h; rw [h] at hbr; simp at hbr
      have hcond : mu = [] ∨ d.getLastD 0 ≤ mu.getLastD 0 := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
        rcases hbr.2 with h1 | h2
        · left; cases mu with | nil => rfl | cons _ _ => simp at h1
        · right; exact h2
      have hsp := dropLast_append_getLastD hd_ne
      have hsd : d.dropLast.sum + d.getLastD 0 = d.sum := by
        have := congrArg List.sum hsp; rw [sum_append, sum_singleton] at this; exact this
      have hx_pos : 0 < d.getLastD 0 := hd.2.1 _ (getLastD_mem hd_ne)
      have hd'_dist : isDistPart d.dropLast.sum d.dropLast :=
        ⟨rfl, fun x hx => hd.2.1 x (by rw [← hsp]; exact List.mem_append_left _ hx), pairwise_dropLast hd.2.2⟩
      have hmu'_part : IsPartition (mu ++ [d.getLastD 0]).sum (mu ++ [d.getLastD 0]) := by
        refine ⟨rfl, fun x hx => ?_, pairwise_append_singleton hmu.2.2 ?_⟩
        · cases List.mem_append.mp hx with
          | inl h => exact hmu.2.1 x h
          | inr h => rw [List.mem_singleton] at h; subst h; exact hx_pos
        · intro a ha
          rcases hcond with rfl | hle
          · cases ha
          · exact Nat.le_trans hle (getLastD_le_mem hmu.2.2 (by intro h; rw [h] at ha; cases ha) a ha)
      have hsum' : d.dropLast.sum + (mu ++ [d.getLastD 0]).sum = n := by
        rw [sum_append, sum_singleton]; omega
      have hlen_d : d.dropLast.length + 1 = d.length := length_dropLast_add_one hd_ne
      have hbr2 : (!d.dropLast.isEmpty &&
          ((mu ++ [d.getLastD 0]).isEmpty || decide (d.dropLast.getLastD 0 ≤ (mu ++ [d.getLastD 0]).getLastD 0))) = false := by
        cases hdl : d.dropLast with
        | nil => simp
        | cons a t =>
          have hne' : d.dropLast ≠ [] := by rw [hdl]; simp
          have hlt : d.getLastD 0 < d.dropLast.getLastD 0 :=
            getLastD_lt_dropLast hd.2.2 hd_ne _ (getLastD_mem hne')
          rw [hdl] at hlt
          rw [getLastD_append_singleton]
          have hmu_ne : (mu ++ [d.getLastD 0]).isEmpty = false := by
            cases mu <;> simp
          simp only [hmu_ne, Bool.false_or, decide_eq_false (show ¬((a :: t).getLastD 0 ≤ d.getLastD 0) by omega),
            Bool.and_false]
      have hinv : togglePair (d.dropLast, mu ++ [d.getLastD 0]) = (d, mu) := by
        show (if (!d.dropLast.isEmpty && ((mu ++ [d.getLastD 0]).isEmpty ||
            decide (d.dropLast.getLastD 0 ≤ (mu ++ [d.getLastD 0]).getLastD 0))) = true then _ else _) = (d, mu)
        rw [hbr2]; simp only [Bool.false_eq_true, ↓reduceIte, getLastD_append_singleton,
          dropLast_append_singleton, hsp]
      have hteq : togglePair (d, mu) = (d.dropLast, mu ++ [d.getLastD 0]) := by
        show (if (!d.isEmpty && (mu.isEmpty || decide (d.getLastD 0 ≤ mu.getLastD 0))) = true then _ else _) = _
        rw [hbr]; rfl
      rw [hteq]
      refine ⟨(hS_mem _).mpr ⟨hd'_dist, hmu'_part, hsum'⟩, hinv, ?_⟩
      show (d.dropLast.length % 2 == 1) = !(d.length % 2 == 1)
      rw [← hlen_d, Nat.add_mod]
      have hmod : d.dropLast.length % 2 = 0 ∨ d.dropLast.length % 2 = 1 := by omega
      rcases hmod with hm | hm <;> rw [hm] <;> rfl
    · have hbrf : (!d.isEmpty && (mu.isEmpty || decide (d.getLastD 0 ≤ mu.getLastD 0))) = false := by
        cases h : (!d.isEmpty && (mu.isEmpty || decide (d.getLastD 0 ≤ mu.getLastD 0)))
        · rfl
        · exact absurd h hbr
      have hmu_ne : mu ≠ [] := by
        intro hnil; subst hnil
        cases hd_c : d with
        | nil => simp [hd_c] at hsum; omega
        | cons _ _ => simp [hd_c] at hbrf
      have hcond : d = [] ∨ mu.getLastD 0 < d.getLastD 0 := by
        cases hd_c : d with
        | nil => left; rfl
        | cons a t =>
          right
          have hmu_is : mu.isEmpty = false := list_isEmpty_eq_false hmu_ne
          simp only [hd_c, List.isEmpty_cons, Bool.not_false, Bool.true_and, hmu_is, Bool.false_or,
            decide_eq_false_iff_not] at hbrf
          omega
      have hsp := dropLast_append_getLastD hmu_ne
      have hsm : mu.dropLast.sum + mu.getLastD 0 = mu.sum := by
        have := congrArg List.sum hsp; rw [sum_append, sum_singleton] at this; exact this
      have hx_pos : 0 < mu.getLastD 0 := hmu.2.1 _ (getLastD_mem hmu_ne)
      have hd'_dist : isDistPart (d ++ [mu.getLastD 0]).sum (d ++ [mu.getLastD 0]) := by
        refine ⟨rfl, fun x hx => ?_, pairwise_append_singleton hd.2.2 ?_⟩
        · cases List.mem_append.mp hx with
          | inl h => exact hd.2.1 x h
          | inr h => rw [List.mem_singleton] at h; subst h; exact hx_pos
        · intro a ha
          rcases hcond with rfl | hlt
          · cases ha
          · exact Nat.lt_of_lt_of_le hlt (getLastD_le_mem (hd.2.2.imp Nat.le_of_lt) (by intro h; rw [h] at ha; cases ha) a ha)
      have hmu'_part : IsPartition mu.dropLast.sum mu.dropLast :=
        ⟨rfl, fun x hx => hmu.2.1 x (by rw [← hsp]; exact List.mem_append_left _ hx), pairwise_dropLast hmu.2.2⟩
      have hsum' : (d ++ [mu.getLastD 0]).sum + mu.dropLast.sum = n := by
        rw [sum_append, sum_singleton]; omega
      have hbr2 : (!(d ++ [mu.getLastD 0]).isEmpty &&
          (mu.dropLast.isEmpty || decide ((d ++ [mu.getLastD 0]).getLastD 0 ≤ mu.dropLast.getLastD 0))) = true := by
        have hd_is : (d ++ [mu.getLastD 0]).isEmpty = false := by cases d <;> simp
        simp only [hd_is, Bool.not_false, Bool.true_and, getLastD_append_singleton]
        cases hml : mu.dropLast with
        | nil => simp
        | cons a t =>
          simp only [List.isEmpty_cons, Bool.false_or, decide_eq_true_eq]
          have hne' : mu.dropLast ≠ [] := by rw [hml]; simp
          have hmem' : mu.dropLast.getLastD 0 ∈ mu := by
            have h := List.mem_append_left [mu.getLastD 0] (getLastD_mem hne')
            rwa [hsp] at h
          rw [hml] at hmem'
          exact getLastD_le_mem hmu.2.2 hmu_ne _ hmem'
      have hinv : togglePair (d ++ [mu.getLastD 0], mu.dropLast) = (d, mu) := by
        show (if (!(d ++ [mu.getLastD 0]).isEmpty &&
            (mu.dropLast.isEmpty || decide ((d ++ [mu.getLastD 0]).getLastD 0 ≤ mu.dropLast.getLastD 0))) = true then _ else _) = (d, mu)
        rw [hbr2]; simp only [↓reduceIte, getLastD_append_singleton, dropLast_append_singleton, hsp]
      have hteq : togglePair (d, mu) = (d ++ [mu.getLastD 0], mu.dropLast) := by
        show (if (!d.isEmpty && (mu.isEmpty || decide (d.getLastD 0 ≤ mu.getLastD 0))) = true then _ else _) = _
        rw [hbrf]; rfl
      rw [hteq]
      refine ⟨(hS_mem _).mpr ⟨hd'_dist, hmu'_part, hsum'⟩, hinv, ?_⟩
      simp only [List.length_append, List.length_singleton]
      have hmod : d.length % 2 = 0 ∨ d.length % 2 = 1 := by omega
      rcases hmod with hm | hm <;> simp [hm, Nat.add_mod]
  have heq := involution_parity_eq S hS_nodup togglePair (fun pr => pr.1.length % 2 == 1)
    (fun pr h => (htoggle_mem pr h).1)
    (fun pr h => (htoggle_mem pr h).2.1)
    (fun pr h => (htoggle_mem pr h).2.2)
  have hcount : ∀ b : Bool,
      (S.filter (fun pr => (pr.1.length % 2 == 1) == b)).length =
      ((List.range (n + 1)).map (fun k =>
        ((distParts k).filter (fun d => (d.length % 2 == 1) == b)).length * p (n - k))).sum := by
    intro b
    have aux : ∀ ks : List Nat,
        ((ks.flatMap (fun k => listProd (distParts k) (allPartitions (n - k)))).filter
          (fun pr => (pr.1.length % 2 == 1) == b)).length =
        (ks.map (fun k => ((distParts k).filter (fun d => (d.length % 2 == 1) == b)).length * p (n - k))).sum := by
      intro ks; induction ks with
      | nil => simp
      | cons k ks ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
        congr 1
        have hfp : ∀ (xs ys : List (List Nat)) (q : List Nat → Bool),
            ((listProd xs ys).filter (fun pr => q pr.1)).length = (xs.filter q).length * ys.length := by
          intro xs ys q; induction xs with
          | nil => simp [listProd]
          | cons x xs ihx =>
            change ((ys.map (x, ·) ++ listProd xs ys).filter (fun pr => q pr.1)).length = _
            rw [List.filter_append, List.length_append, ihx]
            cases hq : q x
            · have hf : ((ys.map (x, ·)).filter (fun pr => q pr.1)) = [] :=
                filter_eq_nil_of_all_false (fun pr hpr => by rw [List.mem_map] at hpr; rcases hpr with ⟨_, _, rfl⟩; exact hq)
              rw [hf, List.length_nil, Nat.zero_add, List.filter_cons, hq]; rfl
            · have hf : ((ys.map (x, ·)).filter (fun pr => q pr.1)) = ys.map (x, ·) :=
                filter_eq_of_all (fun pr hpr => by rw [List.mem_map] at hpr; rcases hpr with ⟨_, _, rfl⟩; exact hq)
              rw [hf, List.length_map, List.filter_cons, hq]
              simp only [↓reduceIte, List.length_cons, Nat.succ_mul]; omega
        exact hfp (distParts k) (allPartitions (n - k)) (fun d => (d.length % 2 == 1) == b)
    exact aux (List.range (n + 1))
  rw [hcount false, hcount true] at heq
  have hf_ev : ∀ k, ((distParts k).filter (fun d => (d.length % 2 == 1) == false)).length = distEven k := by
    intro k; unfold distEven; congr 1; apply List.filter_congr; intro d _
    have h2 : d.length % 2 = 0 ∨ d.length % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h]
  have hf_od : ∀ k, ((distParts k).filter (fun d => (d.length % 2 == 1) == true)).length = distOdd k := by
    intro k; unfold distOdd; congr 1; apply List.filter_congr; intro d _
    have h2 : d.length % 2 = 0 ∨ d.length % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h]
  have h1 : (List.range (n + 1)).map (fun k => ((distParts k).filter (fun d => (d.length % 2 == 1) == false)).length * p (n - k)) =
      (List.range (n + 1)).map (fun k => distEven k * p (n - k)) := by
    apply List.map_congr_left; intro k _; rw [hf_ev]
  have h2 : (List.range (n + 1)).map (fun k => ((distParts k).filter (fun d => (d.length % 2 == 1) == true)).length * p (n - k)) =
      (List.range (n + 1)).map (fun k => distOdd k * p (n - k)) := by
    apply List.map_congr_left; intro k _; rw [hf_od]
  rw [h1, h2] at heq; exact heq

/-! ### Franklin's Involution on Distinct Partitions -/

def topStairLen : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: t => if a = b + 1 then 1 + topStairLen (b :: t) else 1

def incPrefix : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | r + 1, x :: xs => (x + 1) :: incPrefix r xs

def decPrefix : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | r + 1, x :: xs => (x - 1) :: decPrefix r xs

def isFranklinFixed (d : List Nat) : Bool :=
  d.isEmpty ||
  (let s := d.getLastD 0
   let t := topStairLen d
   (d.length == t) && ((s == t) || (s == t + 1)))

def franklinStep (d : List Nat) : List Nat :=
  let s := d.getLastD 0
  let t := topStairLen d
  if s ≤ t then incPrefix s d.dropLast
  else decPrefix t d ++ [t]

theorem topStairLen_le_length : ∀ d : List Nat, topStairLen d ≤ d.length
  | [] => by simp [topStairLen]
  | [_] => by simp [topStairLen]
  | a :: b :: t => by
    simp only [topStairLen, List.length_cons]
    split
    · have := topStairLen_le_length (b :: t); simp only [List.length_cons] at this; omega
    · omega

theorem topStairLen_pos : ∀ {d : List Nat}, d ≠ [] → 1 ≤ topStairLen d
  | [], h => absurd rfl h
  | [_], _ => by simp [topStairLen]
  | _ :: _ :: _, _ => by simp only [topStairLen]; split <;> omega

theorem incPrefix_length (r : Nat) (xs : List Nat) : (incPrefix r xs).length = xs.length := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => cases xs with | nil => rfl | cons _ t => simp [incPrefix, ih]

theorem decPrefix_length (r : Nat) (xs : List Nat) : (decPrefix r xs).length = xs.length := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => cases xs with | nil => rfl | cons _ t => simp [decPrefix, ih]

theorem incPrefix_sum (r : Nat) (xs : List Nat) (hr : r ≤ xs.length) :
    (incPrefix r xs).sum = xs.sum + r := by
  induction r generalizing xs with
  | zero => simp [incPrefix]
  | succ r ih =>
    cases xs with
    | nil => simp at hr
    | cons x t => simp only [incPrefix, List.sum_cons, ih t (by simp at hr; omega)]; omega

theorem decPrefix_sum (r : Nat) (xs : List Nat) (hr : r ≤ xs.length) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (decPrefix r xs).sum + r = xs.sum := by
  induction r generalizing xs with
  | zero => simp [decPrefix]
  | succ r ih =>
    cases xs with
    | nil => simp at hr
    | cons x t =>
      have hx := hpos x (by simp)
      have ht := ih t (by simp at hr; omega) (fun y hy => hpos y (by simp [hy]))
      simp only [decPrefix, List.sum_cons]; omega

theorem decPrefix_incPrefix (r : Nat) (xs : List Nat) : decPrefix r (incPrefix r xs) = xs := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => cases xs with | nil => rfl | cons x t => simp [incPrefix, decPrefix, ih]

theorem incPrefix_decPrefix (r : Nat) (xs : List Nat) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    incPrefix r (decPrefix r xs) = xs := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih =>
    cases xs with
    | nil => rfl
    | cons x t =>
      have hx := hpos x (by simp)
      simp only [decPrefix, incPrefix, show x - 1 + 1 = x by omega, ih t (fun y hy => hpos y (by simp [hy]))]

theorem topStairLen_getD : ∀ (d : List Nat) (i : Nat),
    i < topStairLen d → d.getD i 0 + i = d.headD 0
  | [], _, hi => by simp [topStairLen] at hi
  | [a], i, hi => by
    simp only [topStairLen] at hi
    have : i = 0 := by omega
    subst this; simp
  | a :: b :: t, i, hi => by
    simp only [topStairLen] at hi
    by_cases heq : a = b + 1
    · simp only [heq, ↓reduceIte] at hi
      cases i with
      | zero => simp
      | succ i' =>
        have hrec := topStairLen_getD (b :: t) i' (by omega)
        simp only [List.headD_cons] at hrec ⊢
        simp only [List.getD_cons_succ]; omega
    · simp only [heq, ↓reduceIte] at hi
      have : i = 0 := by omega
      subst this; simp

theorem topStairLen_gap : ∀ (d : List Nat),
    d.Pairwise (· > ·) → topStairLen d < d.length →
    d.getD (topStairLen d) 0 + 1 < d.getD (topStairLen d - 1) 0
  | [], _, hlt => by simp at hlt
  | [_], _, hlt => by simp [topStairLen] at hlt
  | a :: b :: t, hpw, hlt => by
    have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
    have hab : b < a := ha b (by simp)
    simp only [topStairLen] at hlt ⊢
    by_cases heq : a = b + 1
    · simp only [heq, ↓reduceIte] at hlt ⊢
      have hpos := topStairLen_pos (d := b :: t) (by simp)
      have hrec := topStairLen_gap (b :: t) htpw (by simp only [List.length_cons] at hlt ⊢; omega)
      have h1 : 1 + topStairLen (b :: t) - 1 = topStairLen (b :: t) := by omega
      rw [h1]
      cases hts : topStairLen (b :: t) with
      | zero => omega
      | succ m =>
        rw [hts] at hrec
        simp only [show 1 + (m + 1) = (m + 1) + 1 by omega, List.getD_cons_succ]
        simpa using hrec
    · simp only [heq, ↓reduceIte, Nat.sub_self, List.getD_cons_zero, List.getD_cons_succ]; omega

theorem incPrefix_getD (r : Nat) (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    (incPrefix r xs).getD i 0 = xs.getD i 0 + if i < r then 1 else 0 := by
  induction r generalizing xs i with
  | zero => simp [incPrefix]
  | succ r ih =>
    cases xs with
    | nil => simp at hi
    | cons x t =>
      cases i with
      | zero => simp [incPrefix]
      | succ i' =>
        simp only [incPrefix, List.getD_cons_succ]
        rw [ih t i' (by simp at hi; omega)]
        by_cases h : i' < r <;> simp [h, show i' + 1 < r + 1 ↔ i' < r by omega]

theorem decPrefix_getD (r : Nat) (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    (decPrefix r xs).getD i 0 = xs.getD i 0 - if i < r then 1 else 0 := by
  induction r generalizing xs i with
  | zero => simp [decPrefix]
  | succ r ih =>
    cases xs with
    | nil => simp at hi
    | cons x t =>
      cases i with
      | zero => simp [decPrefix]
      | succ i' =>
        simp only [decPrefix, List.getD_cons_succ]
        rw [ih t i' (by simp at hi; omega)]
        by_cases h : i' < r <;> simp [h, show i' + 1 < r + 1 ↔ i' < r by omega]

theorem pairwise_gt_of_getD (xs : List Nat)
    (h : ∀ i, i + 1 < xs.length → xs.getD (i + 1) 0 < xs.getD i 0) :
    xs.Pairwise (· > ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have htpw : t.Pairwise (· > ·) := ih (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [List.getD_cons_succ] using this)
    refine List.Pairwise.cons ?_ htpw
    cases t with
    | nil => intro x hx; cases hx
    | cons b t' =>
      have hab : b < a := by simpa using h 0 (by simp)
      intro x hx
      cases List.mem_cons.mp hx with
      | inl he => subst he; exact hab
      | inr hm => exact Nat.lt_trans ((List.pairwise_cons.mp htpw).1 x hm) hab

theorem getD_lt_succ_of_pairwise_gt {xs : List Nat} (hpw : xs.Pairwise (· > ·)) {i : Nat}
    (hi : i + 1 < xs.length) : xs.getD (i + 1) 0 < xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
    cases i with
    | zero =>
      cases t with
      | nil => simp at hi
      | cons b _ => simpa using ha b (by simp)
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact ih htpw (by simp at hi; omega)

theorem topStairLen_eq_of_getD (xs : List Nat) (t : Nat) (ht : 1 ≤ t) (htle : t ≤ xs.length)
    (hstair : ∀ i, i + 1 < t → xs.getD i 0 = xs.getD (i + 1) 0 + 1)
    (hstop : t < xs.length → xs.getD (t - 1) 0 ≠ xs.getD t 0 + 1) :
    topStairLen xs = t := by
  induction t generalizing xs with
  | zero => omega
  | succ t' ih =>
    cases xs with
    | nil => simp at htle
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.length_cons, List.length_nil] at htle
        have : t' = 0 := by omega
        subst this; rfl
      | cons b rest' =>
        simp only [topStairLen]
        cases t' with
        | zero =>
          have hne : a ≠ b + 1 := by
            have := hstop (by simp)
            simpa using this
          simp [hne]
        | succ t'' =>
          have hab : a = b + 1 := by simpa using hstair 0 (by omega)
          simp only [hab, ↓reduceIte]
          have hrec := ih (b :: rest') (by omega) (by simp at htle ⊢; omega)
            (fun i hi => by simpa [List.getD_cons_succ] using hstair (i + 1) (by omega))
            (fun hlt => by
              have := hstop (by simp at hlt ⊢; omega)
              simpa [List.getD_cons_succ] using this)
          omega

theorem getLastD_eq_getD {xs : List Nat} (hne : xs ≠ []) :
    xs.getLastD 0 = xs.getD (xs.length - 1) 0 := by
  have hsp := dropLast_append_getLastD hne
  have hlen : xs.dropLast.length = xs.length - 1 := by have := length_dropLast_add_one hne; omega
  have h1 : (xs.dropLast ++ [xs.getLastD 0]).getD (xs.length - 1) 0 = xs.getLastD 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  rw [hsp] at h1; exact h1.symm

theorem dropLast_getD {xs : List Nat} {i : Nat} (hi : i < xs.length - 1) :
    xs.dropLast.getD i 0 = xs.getD i 0 := by
  have hne : xs ≠ [] := by intro h; subst h; simp at hi
  have hsp := dropLast_append_getLastD hne
  have hlen : xs.dropLast.length = xs.length - 1 := by have := length_dropLast_add_one hne; omega
  have h1 : (xs.dropLast ++ [xs.getLastD 0]).getD i 0 = xs.dropLast.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  rw [hsp] at h1; exact h1.symm

theorem franklinStep_spec (k : Nat) (d : List Nat)
    (hd : d ∈ distParts k) (hnf : isFranklinFixed d = false) :
    franklinStep d ∈ distParts k ∧
    isFranklinFixed (franklinStep d) = false ∧
    franklinStep (franklinStep d) = d ∧
    ((franklinStep d).length % 2 == 1) = !(d.length % 2 == 1) := by
  have hD := (mem_distParts_iff k d).mp hd
  have hd_ne : d ≠ [] := by intro h; subst h; simp [isFranklinFixed] at hnf
  let s := d.getLastD 0
  let t := topStairLen d
  have hs_pos : 1 ≤ s := hD.2.1 _ (getLastD_mem hd_ne)
  have ht_pos : 1 ≤ t := topStairLen_pos hd_ne
  have ht_le : t ≤ d.length := topStairLen_le_length d
  have hnf' : ¬(d.length = t ∧ (s = t ∨ s = t + 1)) := by
    intro ⟨h1, h2⟩
    have his : d.isEmpty = false := by cases d with | nil => exact absurd rfl hd_ne | cons _ _ => rfl
    simp only [isFranklinFixed, his, Bool.false_or, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hnf
    rcases hnf with hne1 | ⟨hne2, hne3⟩
    · exact hne1 h1
    · rcases h2 with h2 | h2
      · exact hne2 h2
      · exact hne3 h2
  have hsp := dropLast_append_getLastD hd_ne
  have hdl_len : d.dropLast.length = d.length - 1 := by have := length_dropLast_add_one hd_ne; omega
  have hstair_d : ∀ i, i + 1 < t → d.getD i 0 = d.getD (i + 1) 0 + 1 := fun i hi => by
    have h1 := topStairLen_getD d i (by omega)
    have h2 := topStairLen_getD d (i + 1) (by omega)
    omega
  by_cases hst : s ≤ t
  · -- Case A: s ≤ t -> d' = incPrefix s d.dropLast
    have hs_le_dl : s ≤ d.dropLast.length := by
      by_cases hlt : s < t
      · omega
      · have hseq : s = t := by omega
        have : d.length ≠ t := fun h => hnf' ⟨h, Or.inl hseq⟩
        omega
    let d' := incPrefix s d.dropLast
    have hd'_eq : franklinStep d = d' := by
      show (if s ≤ t then incPrefix s d.dropLast else _) = d'; simp only [hst, ↓reduceIte]
    have hd'_len : d'.length = d.length - 1 := by simp [d', incPrefix_length, hdl_len]
    have hd'_ne : d' ≠ [] := by intro h; have := congrArg List.length h; simp [hd'_len] at this; omega
    have hd'_getD : ∀ i < d.length - 1, d'.getD i 0 = d.getD i 0 + if i < s then 1 else 0 := fun i hi => by
      rw [incPrefix_getD s d.dropLast i (by omega), dropLast_getD hi]
    have hd'_sum : d'.sum = k := by
      have hsdl : d.dropLast.sum + s = k := by
        have := congrArg List.sum hsp; rw [sum_append, sum_singleton, hD.1] at this; exact this
      rw [incPrefix_sum s d.dropLast hs_le_dl]; omega
    have hd'_pos : ∀ x ∈ d', 0 < x := fun x hx => by
      rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
      have hi' : i < d.length - 1 := by omega
      have hge : d'[i] = d'.getD i 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hge, hd'_getD i hi']
      have : d.getD i 0 ∈ d := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
      have := hD.2.1 _ this; omega
    have hd'_gt : d'.Pairwise (· > ·) := by
      apply pairwise_gt_of_getD; intro i hi
      rw [hd'_getD i (by omega), hd'_getD (i + 1) (by omega)]
      have hlt := getD_lt_succ_of_pairwise_gt hD.2.2 (by omega : i + 1 < d.length)
      by_cases h1 : i < s <;> by_cases h2 : i + 1 < s <;> simp only [h1, h2, ↓reduceIte] <;> omega
    have ht'_eq : topStairLen d' = s := by
      apply topStairLen_eq_of_getD d' s hs_pos (by omega)
      · intro i hi
        rw [hd'_getD i (by omega), hd'_getD (i + 1) (by omega)]
        have hst1 := hstair_d i (by omega)
        simp only [show i < s by omega, show i + 1 < s by omega, ↓reduceIte]; omega
      · intro hlt
        rw [hd'_getD (s - 1) (by omega), hd'_getD s (by omega)]
        have h1 : s - 1 < s := by omega
        have h2 : ¬(s < s) := by omega
        simp only [h1, h2, ↓reduceIte, Nat.add_zero]
        have hlt_d := getD_lt_succ_of_pairwise_gt hD.2.2 (by omega : (s - 1) + 1 < d.length)
        rw [show s - 1 + 1 = s by omega] at hlt_d
        omega
    have hs'_gt : s < d'.getLastD 0 := by
      rw [getLastD_eq_getD hd'_ne, hd'_len, hd'_getD (d.length - 1 - 1) (by omega)]
      have hlt_d := getD_lt_succ_of_pairwise_gt hD.2.2 (by omega : (d.length - 1 - 1) + 1 < d.length)
      have hlast : d.getD ((d.length - 1 - 1) + 1) 0 = s := by
        rw [show d.length - 1 - 1 + 1 = d.length - 1 by omega, ← getLastD_eq_getD hd_ne]
      rw [hlast] at hlt_d; omega
    have hnf2 : isFranklinFixed d' = false := by
      have his : d'.isEmpty = false := list_isEmpty_eq_false hd'_ne
      simp only [isFranklinFixed, his, Bool.false_or, ht'_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      by_cases hlen_eq : d'.length = s
      · right
        have hlast_ge : s + 2 ≤ d'.getLastD 0 := by
          rw [getLastD_eq_getD hd'_ne, hd'_len, hd'_getD (d.length - 1 - 1) (by omega)]
          have hlt_d := getD_lt_succ_of_pairwise_gt hD.2.2 (by omega : (d.length - 1 - 1) + 1 < d.length)
          have hlast : d.getD ((d.length - 1 - 1) + 1) 0 = s := by
            rw [show d.length - 1 - 1 + 1 = d.length - 1 by omega, ← getLastD_eq_getD hd_ne]
          rw [hlast] at hlt_d
          have hlt_s : d.length - 1 - 1 < s := by omega
          simp only [hlt_s, ↓reduceIte]; omega
        exact ⟨by omega, by omega⟩
      · left; exact hlen_eq
    have hinv : franklinStep d' = d := by
      show (if d'.getLastD 0 ≤ topStairLen d' then _ else decPrefix (topStairLen d') d' ++ [topStairLen d']) = d
      have hnot : ¬(d'.getLastD 0 ≤ topStairLen d') := by rw [ht'_eq]; omega
      rw [if_neg hnot, ht'_eq]
      simp only [d', decPrefix_incPrefix, hsp]
    rw [hd'_eq]
    refine ⟨(mem_distParts_iff k d').mpr ⟨hd'_sum, hd'_pos, hd'_gt⟩, hnf2, hinv, ?_⟩
    have hdl : d.length = d'.length + 1 := by omega
    rw [hdl]
    have h2 : d'.length % 2 = 0 ∨ d'.length % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h, Nat.add_mod]
  · -- Case B: t < s -> d' = decPrefix t d ++ [t]
    have hts : t < s := by omega
    let d' := decPrefix t d ++ [t]
    have hd'_eq : franklinStep d = d' := by
      show (if s ≤ t then _ else decPrefix t d ++ [t]) = d'; simp only [hst, ↓reduceIte]
    have hd'_len : d'.length = d.length + 1 := by simp [d', decPrefix_length]
    have hd'_ne : d' ≠ [] := by cases decPrefix t d <;> simp [d']
    have hd'_getD : ∀ i < d.length, d'.getD i 0 = d.getD i 0 - if i < t then 1 else 0 := fun i hi => by
      simp only [d']
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [decPrefix_length]; exact hi),
          ← List.getD_eq_getElem?_getD, decPrefix_getD t d i hi]
    have hd'_sum : d'.sum = k := by
      rw [show d' = decPrefix t d ++ [t] from rfl, sum_append, sum_singleton]
      have hds := decPrefix_sum t d ht_le (fun x hx => hD.2.1 x hx)
      have hkd : d.sum = k := hD.1
      omega
    have hd'_pos : ∀ x ∈ d', 0 < x := fun x hx => by
      cases List.mem_append.mp hx with
      | inr h => rw [List.mem_singleton] at h; subst h; exact ht_pos
      | inl h =>
        rw [List.mem_iff_getElem] at h; rcases h with ⟨i, hi, rfl⟩
        have hlen_dec : (decPrefix t d).length = d.length := decPrefix_length t d
        have hge : (decPrefix t d)[i] = (decPrefix t d).getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        rw [hge, decPrefix_getD t d i (by omega)]
        have hmem_d : d.getD i 0 ∈ d := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
        have hge_s : s ≤ d.getD i 0 := getLastD_le_mem (hD.2.2.imp Nat.le_of_lt) hd_ne _ hmem_d
        by_cases h : i < t <;> simp only [h, ↓reduceIte] <;> omega
    have hd'_gt : d'.Pairwise (· > ·) := by
      apply pairwise_gt_of_getD; intro i hi
      rw [hd'_len] at hi
      by_cases hlast : i + 1 = d.length
      · have hd'last : d'.getD (i + 1) 0 = t := by
          rw [hlast, show d' = decPrefix t d ++ [t] from rfl, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [decPrefix_length]; exact Nat.le_refl _),
              decPrefix_length, Nat.sub_self]; rfl
        rw [hd'last, hd'_getD i (by omega)]
        have his : d.getD i 0 = s := by rw [show i = d.length - 1 by omega, ← getLastD_eq_getD hd_ne]
        rw [his]
        by_cases hlt_t : i < t
        · have hdl_eq_t : d.length = t := by omega
          have hs_ne : s ≠ t + 1 := fun he => hnf' ⟨hdl_eq_t, Or.inr he⟩
          simp only [hlt_t, ↓reduceIte]; omega
        · simp only [hlt_t, ↓reduceIte]; omega
      · rw [hd'_getD i (by omega), hd'_getD (i + 1) (by omega)]
        have hlt_d := getD_lt_succ_of_pairwise_gt hD.2.2 (by omega : i + 1 < d.length)
        by_cases h1 : i + 1 < t
        · have h0 : i < t := by omega
          have hge_s : s ≤ d.getD (i + 1) 0 := by
            have : d.getD (i + 1) 0 ∈ d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
            exact getLastD_le_mem (hD.2.2.imp Nat.le_of_lt) hd_ne _ this
          simp only [h0, h1, ↓reduceIte]; omega
        · by_cases h0 : i < t
          · have hit : i + 1 = t := by omega
            have hgap : d.getD t 0 + 2 ≤ d.getD (t - 1) 0 := topStairLen_gap d hD.2.2 (by omega)
            rw [show t - 1 = i by omega] at hgap
            simp only [h0, h1, ↓reduceIte, hit]; omega
          · simp only [h0, h1, ↓reduceIte, Nat.sub_zero]; exact hlt_d
    have hs'_eq : d'.getLastD 0 = t := getLastD_append_singleton (decPrefix t d) t
    have ht'_ge : t ≤ topStairLen d' := by
      have aux : ∀ (r : Nat) (xs : List Nat), 1 ≤ r → r ≤ xs.length →
          (∀ i, i + 1 < r → xs.getD i 0 = xs.getD (i + 1) 0 + 1) → r ≤ topStairLen xs := by
        intro r; induction r with
        | zero => intro _ h; omega
        | succ r' ih =>
          intro xs _ hle hst'
          cases xs with
          | nil => simp at hle
          | cons a rest =>
            cases r' with
            | zero => exact topStairLen_pos (by simp)
            | succ r'' =>
              cases rest with
              | nil => simp at hle
              | cons b rest' =>
                have hab : a = b + 1 := by simpa using hst' 0 (by omega)
                simp only [topStairLen, hab, ↓reduceIte]
                have hrec := ih (b :: rest') (by omega) (by simp at hle ⊢; omega)
                  (fun i hi => by simpa [List.getD_cons_succ] using hst' (i + 1) (by omega))
                omega
      apply aux t d' ht_pos (by omega)
      intro i hi
      rw [hd'_getD i (by omega), hd'_getD (i + 1) (by omega)]
      have hst1 := hstair_d i hi
      have hge_s : s ≤ d.getD (i + 1) 0 := by
        have : d.getD (i + 1) 0 ∈ d := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
        exact getLastD_le_mem (hD.2.2.imp Nat.le_of_lt) hd_ne _ this
      simp only [show i < t by omega, hi, ↓reduceIte]; omega
    have hnf2 : isFranklinFixed d' = false := by
      have his : d'.isEmpty = false := list_isEmpty_eq_false hd'_ne
      simp only [isFranklinFixed, his, Bool.false_or, hs'_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      by_cases hlt : topStairLen d' = t
      · left; rw [hlt, hd'_len]; omega
      · right; exact ⟨by omega, by omega⟩
    have hinv : franklinStep d' = d := by
      show (if d'.getLastD 0 ≤ topStairLen d' then incPrefix (d'.getLastD 0) d'.dropLast else _) = d
      have hle' : d'.getLastD 0 ≤ topStairLen d' := by rw [hs'_eq]; exact ht'_ge
      rw [if_pos hle', hs'_eq]
      simp only [d', dropLast_append_singleton]
      exact incPrefix_decPrefix t d (fun x hx => hD.2.1 x hx)
    rw [hd'_eq]
    refine ⟨(mem_distParts_iff k d').mpr ⟨hd'_sum, hd'_pos, hd'_gt⟩, hnf2, hinv, ?_⟩
    have h2 : d.length % 2 = 0 ∨ d.length % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h, hd'_len, Nat.add_mod]

def pent1 (t : Nat) : Nat := t * (3 * t - 1) / 2
def pent2 (t : Nat) : Nat := t * (3 * t + 1) / 2

def pentFixed (t : Nat) (plus : Bool) : List Nat :=
  (List.range t).reverse.map (fun i => (if plus then t + 1 else t) + i)

theorem pentFixed_length (t : Nat) (plus : Bool) : (pentFixed t plus).length = t := by
  simp [pentFixed]

theorem pentFixed_sum (t : Nat) (plus : Bool) :
    (pentFixed t plus).sum = if plus then pent2 t else pent1 t := by
  have hsum_range : ∀ n : Nat, 2 * (List.range n).sum = n * (n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, sum_append, sum_singleton, Nat.mul_add, ih]
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) * m + 2 * (m + 1) = (m + 1) * (m + 2) := by
          rw [Nat.mul_comm 2 (m + 1), ← Nat.mul_add]
        rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
            Nat.mul_comm (m + 2) (m + 1), h1]
  have hmap_add : ∀ (c : Nat) (xs : List Nat), (xs.map (c + ·)).sum = c * xs.length + xs.sum := by
    intro c xs; induction xs with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega
  unfold pentFixed
  rw [hmap_add, List.length_reverse, List.length_range,
      perm_sum_eq (List.reverse_perm _)]
  have hr := hsum_range t
  cases plus with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pent1]
    have h2 : 2 * (t * t + (List.range t).sum) = t * (3 * t - 1) := by
      cases t with
      | zero => simp
      | succ m =>
        rw [Nat.mul_add, hr, show m + 1 - 1 = m by omega,
            show 3 * (m + 1) - 1 = 2 * (m + 1) + m by omega,
            Nat.mul_add (m + 1) (2 * (m + 1)) m, Nat.mul_left_comm (m + 1) 2 (m + 1)]
    omega
  | true =>
    simp only [↓reduceIte, pent2]
    have h2 : 2 * ((t + 1) * t + (List.range t).sum) = t * (3 * t + 1) := by
      cases t with
      | zero => simp
      | succ m =>
        rw [Nat.mul_add, hr, show m + 1 - 1 = m by omega,
            show 3 * (m + 1) + 1 = 2 * (m + 2) + m by omega,
            Nat.mul_add (m + 1) (2 * (m + 2)) m, Nat.mul_left_comm (m + 1) 2 (m + 2),
            Nat.mul_comm (m + 1) (m + 2)]
    omega

theorem franklin_fixed_eq {k : Nat} {d : List Nat}
    (hd : d ∈ distParts k) (hfix : isFranklinFixed d = true) (hne : d ≠ []) :
    ∃ (plus : Bool), d = pentFixed d.length plus ∧ k = if plus then pent2 d.length else pent1 d.length := by
  have hD := (mem_distParts_iff k d).mp hd
  have his : d.isEmpty = false := by cases d with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [isFranklinFixed, his, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfix
  rcases hfix with ⟨hlen_t, hs_eq⟩
  let t := d.length
  have ht_pos : 1 ≤ t := by cases d with | nil => exact absurd rfl hne | cons _ _ => simp [t]
  have htop : ∀ i < t, d.getD i 0 + i = d.headD 0 := fun i hi => topStairLen_getD d i (by omega)
  have hlast : d.getD (t - 1) 0 = d.getLastD 0 := (getLastD_eq_getD hne).symm
  have hhead_rel : d.headD 0 = d.getLastD 0 + (t - 1) := by
    have := htop (t - 1) (by omega); rw [hlast] at this; omega
  have hmatch : ∀ plus : Bool, d.getLastD 0 = (if plus then t + 1 else t) → d = pentFixed t plus := by
    intro plus hls
    apply list_eq_of_length_getD (by simp [pentFixed, t])
    intro i hi
    have hi_t : i < t := hi
    have hdi : d.getD i 0 = (if plus then t + 1 else t) + (t - 1 - i) := by
      have := htop i hi_t; omega
    rw [hdi]; unfold pentFixed
    have hrev := range_reverse_getD t i hi_t
    have hir : i < (List.range t).reverse.length := by simp [hi_t]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hir]
    dsimp only [Option.map, Option.getD]
    have hget : (List.range t).reverse[i] = (List.range t).reverse.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]; rfl
    rw [hget, hrev]
  rcases hs_eq with hs1 | hs2
  · have heq : d = pentFixed t false := hmatch false (hs1.trans hlen_t.symm)
    refine ⟨false, heq, ?_⟩
    have hsum_eq : d.sum = pent1 t := by rw [heq, pentFixed_sum]; rfl
    exact hD.1.symm.trans hsum_eq
  · have heq : d = pentFixed t true := hmatch true (hs2.trans (congrArg (· + 1) hlen_t.symm))
    refine ⟨true, heq, ?_⟩
    have hsum_eq : d.sum = pent2 t := by rw [heq, pentFixed_sum]; rfl
    exact hD.1.symm.trans hsum_eq

theorem pentFixed_mem_distParts (t : Nat) (ht : 1 ≤ t) (plus : Bool) :
    pentFixed t plus ∈ distParts (if plus then pent2 t else pent1 t) := by
  rw [mem_distParts_iff]
  refine ⟨pentFixed_sum t plus, ?_, ?_⟩
  · intro x hx; unfold pentFixed at hx; rw [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩; cases plus <;> simp <;> omega
  · unfold pentFixed; rw [List.pairwise_map]
    have hrev : (List.range t).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]; exact pairwise_lt_range t
    exact hrev.imp (fun h => by cases plus <;> simp <;> omega)

theorem pent_strict_mono : ∀ t : Nat, 1 ≤ t →
    pent1 t < pent2 t ∧ pent2 t < pent1 (t + 1) := by
  intro t ht; unfold pent1 pent2
  constructor
  · have h1 : t * (3 * t + 1) = t * (3 * t - 1) + 2 * t := by
      cases t with | zero => omega | succ m =>
        rw [show 3 * (m + 1) + 1 = (3 * (m + 1) - 1) + 2 by omega, Nat.mul_add, Nat.mul_comm (m + 1) 2]
    omega
  · have h1 : (t + 1) * (3 * (t + 1) - 1) = t * (3 * t + 1) + (4 * t + 2) := by
      have h3 : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
      calc (t + 1) * (3 * (t + 1) - 1) = (t + 1) * (3 * t + 2) := by rw [h3]
        _ = t * (3 * t + 2) + 1 * (3 * t + 2) := Nat.add_mul t 1 (3 * t + 2)
        _ = t * (3 * t) + t * 2 + (3 * t + 2) := by rw [Nat.mul_add, Nat.one_mul]
        _ = t * (3 * t) + t * 1 + (4 * t + 2) := by rw [Nat.mul_comm t 2, Nat.mul_one]; omega
        _ = t * (3 * t + 1) + (4 * t + 2) := by rw [Nat.mul_add]
    rw [h1]; omega

theorem pent_ge_idx (t : Nat) : t ≤ pent1 t := by
  unfold pent1
  cases t with
  | zero => simp
  | succ m =>
    have h1 : 2 * (m + 1) ≤ (m + 1) * (3 * (m + 1) - 1) := by
      rw [Nat.mul_comm 2 (m + 1)]
      exact Nat.mul_le_mul_left (m + 1) (by omega)
    omega

theorem pent_mono_le {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : pent1 a ≤ pent1 b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step b h ih =>
    have hb1 : 1 ≤ b := Nat.le_trans ha h
    have hsm := pent_strict_mono b hb1
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_trans hsm.1 hsm.2))

theorem pent_inj {t1 t2 : Nat} {p1 p2 : Bool} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    (heq : (if p1 then pent2 t1 else pent1 t1) = (if p2 then pent2 t2 else pent1 t2)) :
    t1 = t2 ∧ p1 = p2 := by
  have hlt_lt : ∀ a b : Nat, 1 ≤ a → a < b → pent2 a < pent1 b := fun a b ha hab => by
    have h1' := (pent_strict_mono a ha).2
    have h2' := pent_mono_le (by omega : 1 ≤ a + 1) hab
    omega
  by_cases hlt : t1 < t2
  · have h12 := (pent_strict_mono t1 h1).1
    have h23 := hlt_lt t1 t2 h1 hlt
    have h34 := (pent_strict_mono t2 h2).1
    cases p1 <;> cases p2 <;> simp at heq <;> omega
  · by_cases hgt : t2 < t1
    · have h12 := (pent_strict_mono t2 h2).1
      have h23 := hlt_lt t2 t1 h2 hgt
      have h34 := (pent_strict_mono t1 h1).1
      cases p1 <;> cases p2 <;> simp at heq <;> omega
    · have hteq : t1 = t2 := by omega
      subst hteq
      have h12 := (pent_strict_mono t1 h1).1
      cases p1 <;> cases p2 <;> simp at heq <;> first | exact ⟨rfl, rfl⟩ | omega

/-! ### Sparse Pentagonal Polynomial Terms (`phiPosTerms`, `phiNegTerms`) -/

def phiTermsGo (N k : Nat) (wantEven : Bool) : Nat → List (Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    let g1 := pent1 k
    if N ≤ g1 then []
    else
      let g2 := pent2 k
      let here := if (k % 2 == 0) == wantEven then
          (g1, 1) :: (if g2 < N then [(g2, 1)] else [])
        else []
      here ++ phiTermsGo N (k + 1) wantEven fuel

def phiPosTerms (N : Nat) : List (Nat × Nat) := (0, 1) :: phiTermsGo N 1 true N
def phiNegTerms (N : Nat) : List (Nat × Nat) := phiTermsGo N 1 false N

theorem phiTermsGo_lt (N k : Nat) (wantEven : Bool) (fuel : Nat) :
    ∀ tc ∈ phiTermsGo N k wantEven fuel, tc.1 < N := by
  induction fuel generalizing k with
  | zero => intro tc h; cases h
  | succ fuel ih =>
    intro tc h; unfold phiTermsGo at h
    by_cases hle : N ≤ pent1 k
    · simp [hle] at h
    · simp only [hle, ↓reduceIte, List.mem_append] at h
      rcases h with h1 | h2
      · by_cases hp : ((k % 2 == 0) == wantEven) = true
        · simp only [hp, ↓reduceIte, List.mem_cons] at h1
          rcases h1 with rfl | h1'
          · omega
          · by_cases hg2 : pent2 k < N
            · simp only [hg2, ↓reduceIte, List.mem_singleton] at h1'; rw [h1']; exact hg2
            · simp [hg2] at h1'
        · simp [hp] at h1
      · exact ih (k + 1) tc h2

theorem phiPosTerms_lt (N : Nat) (hN : 1 ≤ N) : ∀ tc ∈ phiPosTerms N, tc.1 < N := by
  intro tc h; cases List.mem_cons.mp h with
  | inl he => rw [he]; omega
  | inr hr => exact phiTermsGo_lt N 1 true N tc hr

theorem phiNegTerms_lt (N : Nat) : ∀ tc ∈ phiNegTerms N, tc.1 < N :=
  phiTermsGo_lt N 1 false N

theorem phiTermsGo_snd (N k : Nat) (wantEven : Bool) (fuel : Nat) :
    ∀ tc ∈ phiTermsGo N k wantEven fuel, tc.2 = 1 := by
  induction fuel generalizing k with
  | zero => intro tc h; cases h
  | succ fuel ih =>
    intro tc h; unfold phiTermsGo at h
    by_cases hle : N ≤ pent1 k
    · simp [hle] at h
    · simp only [hle, ↓reduceIte, List.mem_append] at h
      rcases h with h1 | h2
      · by_cases hp : ((k % 2 == 0) == wantEven) = true
        · simp only [hp, ↓reduceIte, List.mem_cons] at h1
          rcases h1 with rfl | h1'
          · rfl
          · by_cases hg2 : pent2 k < N
            · simp only [hg2, ↓reduceIte, List.mem_singleton] at h1'; rw [h1']
            · simp [hg2] at h1'
        · simp [hp] at h1
      · exact ih (k + 1) tc h2

theorem phiTermsGo_mem_iff (N k : Nat) (hk : 1 ≤ k) (wantEven : Bool) (fuel : Nat)
    (hfuel : N ≤ k + fuel) (m : Nat) :
    (m, 1) ∈ phiTermsGo N k wantEven fuel ↔
    m < N ∧ ∃ t ≥ k, ((t % 2 == 0) == wantEven) = true ∧ (m = pent1 t ∨ m = pent2 t) := by
  induction fuel generalizing k with
  | zero =>
    have hge : N ≤ pent1 k := Nat.le_trans (by omega) (pent_ge_idx k)
    simp only [phiTermsGo, List.not_mem_nil, false_iff]
    rintro ⟨hm, t, ht, _, h1 | h2⟩
    · have := pent_mono_le hk ht; omega
    · have := pent_mono_le hk ht; have := (pent_strict_mono t (by omega)).1; omega
  | succ fuel ih =>
    unfold phiTermsGo
    by_cases hle : N ≤ pent1 k
    · simp only [hle, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨hm, t, ht, _, h1 | h2⟩
      · have := pent_mono_le hk ht; omega
      · have := pent_mono_le hk ht; have := (pent_strict_mono t (by omega)).1; omega
    · simp only [hle, ↓reduceIte, List.mem_append]
      rw [ih (k + 1) (by omega) (by omega)]
      constructor
      · rintro (h1 | ⟨hm, t, ht, hp, h12⟩)
        · by_cases hp : ((k % 2 == 0) == wantEven) = true
          · simp only [hp, ↓reduceIte, List.mem_cons] at h1
            rcases h1 with he | h1'
            · have hm := (Prod.mk.inj he).1; exact ⟨by omega, k, Nat.le_refl k, hp, Or.inl hm⟩
            · by_cases hg2 : pent2 k < N
              · simp only [hg2, ↓reduceIte, List.mem_singleton] at h1'
                have hm := (Prod.mk.inj h1').1; exact ⟨by omega, k, Nat.le_refl k, hp, Or.inr hm⟩
              · simp [hg2] at h1'
          · simp [hp] at h1
        · exact ⟨hm, t, by omega, hp, h12⟩
      · rintro ⟨hm, t, ht, hp, h12⟩
        by_cases htk : t = k
        · subst htk; left; simp only [hp, ↓reduceIte, List.mem_cons]
          rcases h12 with rfl | rfl
          · left; rfl
          · right; simp [hm]
        · right; exact ⟨hm, t, by omega, hp, h12⟩

theorem phiTermsGo_pairwise (N k : Nat) (hk : 1 ≤ k) (wantEven : Bool) (fuel : Nat) :
    (phiTermsGo N k wantEven fuel).Pairwise (fun a b => a.1 < b.1) := by
  induction fuel generalizing k with
  | zero => exact List.Pairwise.nil
  | succ fuel ih =>
    unfold phiTermsGo
    by_cases hle : N ≤ pent1 k
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      rw [List.pairwise_append]
      have htail := ih (k + 1) (by omega)
      have hge_tail : ∀ b ∈ phiTermsGo N (k + 1) wantEven fuel, pent2 k < b.1 := by
        intro b hb
        have h2 := phiTermsGo_snd N (k + 1) wantEven fuel b hb
        have hb' : (b.1, 1) ∈ phiTermsGo N (k + 1) wantEven fuel := by
          cases b; simp at h2; subst h2; exact hb
        -- Wait: fuel may not satisfy N ≤ k + 1 + fuel in general, use direct induction!
        have aux : ∀ (f k0 : Nat), 1 ≤ k0 → ∀ x ∈ phiTermsGo N k0 wantEven f, pent1 k0 ≤ x.1 := by
          intro f; induction f with
          | zero => intro _ _ _ h; cases h
          | succ f ihf =>
            intro k0 hk0 x hx; unfold phiTermsGo at hx
            by_cases hle0 : N ≤ pent1 k0
            · simp [hle0] at hx
            · simp only [hle0, ↓reduceIte, List.mem_append] at hx
              rcases hx with h1 | h2
              · by_cases hp : ((k0 % 2 == 0) == wantEven) = true
                · simp only [hp, ↓reduceIte, List.mem_cons] at h1
                  rcases h1 with rfl | h1'
                  · exact Nat.le_refl _
                  · by_cases hg2 : pent2 k0 < N
                    · simp only [hg2, ↓reduceIte, List.mem_singleton] at h1'
                      rw [h1']; exact Nat.le_of_lt (pent_strict_mono k0 hk0).1
                    · simp [hg2] at h1'
                · simp [hp] at h1
              · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans (pent_strict_mono k0 hk0).1 (pent_strict_mono k0 hk0).2))
                  (ihf (k0 + 1) (by omega) x h2)
        have hge1 := aux fuel (k + 1) (by omega) b hb
        exact Nat.lt_of_lt_of_le (pent_strict_mono k hk).2 hge1
      by_cases hp : ((k % 2 == 0) == wantEven) = true
      · simp only [hp, ↓reduceIte]
        refine ⟨?_, htail, fun a ha b hb => ?_⟩
        · by_cases hg2 : pent2 k < N
          · simp only [hg2, ↓reduceIte]
            exact List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact (pent_strict_mono k hk).1)
              (List.pairwise_singleton _ _)
          · simp [hg2]
        · have hgt := hge_tail b hb
          cases List.mem_cons.mp ha with
          | inl he => rw [he]; exact Nat.lt_trans (pent_strict_mono k hk).1 hgt
          | inr hr =>
            by_cases hg2 : pent2 k < N
            · simp only [hg2, ↓reduceIte, List.mem_singleton] at hr; rw [hr]; exact hgt
            · simp [hg2] at hr
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact ⟨List.Pairwise.nil, htail, fun _ h => by cases h⟩

theorem evalSparse_eq_sum_range {terms : List (Nat × Nat)} {a : Nat → Nat} {n : Nat}
    (hnd : (terms.map Prod.fst).Nodup) (h1 : ∀ tc ∈ terms, tc.2 = 1) :
    evalSparse terms a n =
    ((List.range (n + 1)).map (fun k => (if (k, 1) ∈ terms then 1 else 0) * a (n - k))).sum := by
  induction terms with
  | nil =>
    simp only [evalSparse, List.map_nil, List.sum_nil]
    symm
    have hz : ∀ l : List Nat, (l.map (fun k => (if (k, 1) ∈ ([] : List (Nat × Nat)) then 1 else 0) * a (n - k))).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; simp
    exact hz (List.range (n + 1))
  | cons tc ts ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have htc2 : tc.2 = 1 := h1 tc (by simp)
    have hrec := ih hnd.2 (fun x hx => h1 x (by simp [hx]))
    simp only [evalSparse, List.map_cons, List.sum_cons, hrec, htc2]
    have hsplit : ∀ l : List Nat, l.Nodup →
        (l.map (fun k => (if (k, 1) ∈ tc :: ts then 1 else 0) * a (n - k))).sum =
        (if tc.1 ∈ l then a (n - tc.1) else 0) +
        (l.map (fun k => (if (k, 1) ∈ ts then 1 else 0) * a (n - k))).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons k ks ihk =>
        have ⟨hknot, hksnd⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.sum_cons, ihk hksnd]
        by_cases hkeq : k = tc.1
        · have hmem_head : (k, 1) ∈ tc :: ts :=
            List.mem_cons.mpr (Or.inl (by cases tc; simp at htc2 hkeq; subst htc2; subst hkeq; rfl))
          have hnot_ts : (k, 1) ∉ ts := fun hm => hnd.1 (hkeq ▸ List.mem_map.mpr ⟨(k, 1), hm, rfl⟩)
          have hnot_ks : tc.1 ∉ ks := hkeq ▸ hknot
          have hmem_kks : tc.1 ∈ k :: ks := List.mem_cons.mpr (Or.inl hkeq.symm)
          rw [if_pos hmem_head, if_neg hnot_ts, if_neg hnot_ks, if_pos hmem_kks, hkeq]
          simp only [Nat.one_mul, Nat.zero_mul, Nat.zero_add]
        · have hne_head : (k, 1) ≠ tc := fun h => hkeq (congrArg Prod.fst h)
          have hne_sym : tc.1 ≠ k := Ne.symm hkeq
          simp only [List.mem_cons, hne_head, hne_sym, false_or]; omega
    rw [hsplit (List.range (n + 1)) (nodup_range' (n + 1))]
    have hmem_iff : tc.1 ∈ List.range (n + 1) ↔ tc.1 ≤ n := by rw [List.mem_range]; omega
    by_cases hle : tc.1 ≤ n
    · rw [if_pos hle, if_pos (hmem_iff.mpr hle), Nat.one_mul]
      exact congrArg (a (n - tc.1) + ·) hrec
    · rw [if_neg hle, if_neg (fun h => hle (hmem_iff.mp h)), Nat.zero_add, Nat.zero_add]
      exact hrec

/-- Euler's Pentagonal Number Theorem in sparse convolution form. -/
theorem pentagonal_identity (N n : Nat) (hn : n < N) :
    evalSparse (phiPosTerms N) p n =
    (if n = 0 then 1 else 0) + evalSparse (phiNegTerms N) p n := by
  have hp_nd : ((phiPosTerms N).map Prod.fst).Nodup := by
    unfold phiPosTerms; rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm; rw [List.mem_map] at hm; rcases hm with ⟨tc, htc, h0⟩
      have h2 := phiTermsGo_snd N 1 true N tc htc
      have htc' : (0, 1) ∈ phiTermsGo N 1 true N := by cases tc; simp at h0 h2; subst h0; subst h2; exact htc
      rcases (phiTermsGo_mem_iff N 1 (by omega) true N (by omega) 0).mp htc' with ⟨_, t, ht, _, h1 | h2'⟩
      · have := pent_ge_idx t; omega
      · have := pent_ge_idx t; have := (pent_strict_mono t ht).1; omega
    · rw [List.Nodup, List.pairwise_map]
      exact (phiTermsGo_pairwise N 1 (by omega) true N).imp (fun h => by omega)
  have hn_nd : ((phiNegTerms N).map Prod.fst).Nodup := by
    unfold phiNegTerms; rw [List.Nodup, List.pairwise_map]
    exact (phiTermsGo_pairwise N 1 (by omega) false N).imp (fun h => by omega)
  have hp_1 : ∀ tc ∈ phiPosTerms N, tc.2 = 1 := fun tc h => by
    cases List.mem_cons.mp h with | inl he => rw [he] | inr hr => exact phiTermsGo_snd _ _ _ _ _ hr
  have hn_1 : ∀ tc ∈ phiNegTerms N, tc.2 = 1 := phiTermsGo_snd _ _ _ _
  rw [evalSparse_eq_sum_range hp_nd hp_1, evalSparse_eq_sum_range hn_nd hn_1]
  cases n with
  | zero =>
    have h0p : (0, 1) ∈ phiPosTerms N := by simp [phiPosTerms]
    have h0n : (0, 1) ∉ phiNegTerms N := by
      intro hm
      rcases (phiTermsGo_mem_iff N 1 (by omega) false N (by omega) 0).mp hm with ⟨_, t, ht, _, h1 | h2⟩
      · have := pent_ge_idx t; omega
      · have := pent_ge_idx t; have := (pent_strict_mono t ht).1; omega
    have hp0 : p 0 = 1 := by simp [p, allPartitions, partsLe]
    simp [List.range_succ, h0p, h0n, hp0]
  | succ n' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_add]
    have hdiff : ∀ k < N,
        distEven k + (if (k, 1) ∈ phiNegTerms N then 1 else 0) =
        distOdd k + (if (k, 1) ∈ phiPosTerms N then 1 else 0) := by
      intro k hk
      cases k with
      | zero =>
        have h0p : (0, 1) ∈ phiPosTerms N := by simp [phiPosTerms]
        have h0n : (0, 1) ∉ phiNegTerms N := by
          intro hm
          rcases (phiTermsGo_mem_iff N 1 (by omega) false N (by omega) 0).mp hm with ⟨_, t, ht, _, h1 | h2⟩
          · have := pent_ge_idx t; omega
          · have := pent_ge_idx t; have := (pent_strict_mono t ht).1; omega
        have hde0 : distEven 0 = 1 := by simp [distEven, distParts, allPartitions, partsLe]
        have hdo0 : distOdd 0 = 0 := by simp [distOdd, distParts, allPartitions, partsLe]
        simp [h0p, h0n, hde0, hdo0]
      | succ k' =>
        let D := distParts (k' + 1)
        let F := D.filter isFranklinFixed
        let NF := D.filter (fun d => !isFranklinFixed d)
        have hnf_eq : (NF.filter (fun d => d.length % 2 == 0)).length =
            (NF.filter (fun d => d.length % 2 == 1)).length := by
          have hinv := involution_parity_eq NF ((distParts_nodup _).filter _) franklinStep
            (fun d => d.length % 2 == 1)
            (fun d hd => by
              rw [List.mem_filter] at hd ⊢
              have hnf : isFranklinFixed d = false := by simpa using hd.2
              have hs := franklinStep_spec (k' + 1) d hd.1 hnf
              exact ⟨hs.1, by simp [hs.2.1]⟩)
            (fun d hd => by
              rw [List.mem_filter] at hd
              exact (franklinStep_spec (k' + 1) d hd.1 (by simpa using hd.2)).2.2.1)
            (fun d hd => by
              rw [List.mem_filter] at hd
              exact (franklinStep_spec (k' + 1) d hd.1 (by simpa using hd.2)).2.2.2)
          have h0 : (NF.filter (fun d => (d.length % 2 == 1) == false)).length =
              (NF.filter (fun d => d.length % 2 == 0)).length := by
            congr 1; apply List.filter_congr; intro d _
            have h2 : d.length % 2 = 0 ∨ d.length % 2 = 1 := by omega
            rcases h2 with h | h <;> simp [h]
          have h1 : (NF.filter (fun d => (d.length % 2 == 1) == true)).length =
              (NF.filter (fun d => d.length % 2 == 1)).length := by
            congr 1; apply List.filter_congr; intro d _
            have h2 : d.length % 2 = 0 ∨ d.length % 2 = 1 := by omega
            rcases h2 with h | h <;> simp [h]
          rw [← h0, ← h1]; exact hinv
        have hsplit_ev : distEven (k' + 1) =
            (F.filter (fun d => d.length % 2 == 0)).length + (NF.filter (fun d => d.length % 2 == 0)).length := by
          have h := length_filter_add_not isFranklinFixed (D.filter (fun d => d.length % 2 == 0))
          have h1 : ((D.filter (fun d => d.length % 2 == 0)).filter isFranklinFixed).length =
              (F.filter (fun d => d.length % 2 == 0)).length := by
            congr 1; rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro d _; simp [Bool.and_comm]
          have h2 : ((D.filter (fun d => d.length % 2 == 0)).filter (fun d => !isFranklinFixed d)).length =
              (NF.filter (fun d => d.length % 2 == 0)).length := by
            congr 1; rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro d _; simp [Bool.and_comm]
          rw [h1, h2] at h; exact h.symm
        have hsplit_od : distOdd (k' + 1) =
            (F.filter (fun d => d.length % 2 == 1)).length + (NF.filter (fun d => d.length % 2 == 1)).length := by
          have h := length_filter_add_not isFranklinFixed (D.filter (fun d => d.length % 2 == 1))
          have h1 : ((D.filter (fun d => d.length % 2 == 1)).filter isFranklinFixed).length =
              (F.filter (fun d => d.length % 2 == 1)).length := by
            congr 1; rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro d _; simp [Bool.and_comm]
          have h2 : ((D.filter (fun d => d.length % 2 == 1)).filter (fun d => !isFranklinFixed d)).length =
              (NF.filter (fun d => d.length % 2 == 1)).length := by
            congr 1; rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro d _; simp [Bool.and_comm]
          rw [h1, h2] at h; exact h.symm
        have hF_count : ∀ wantEven : Bool,
            (F.filter (fun d => (d.length % 2 == 0) == wantEven)).length =
            if (k' + 1, 1) ∈ phiTermsGo N 1 wantEven N then 1 else 0 := by
          intro wantEven
          by_cases hmem : (k' + 1, 1) ∈ phiTermsGo N 1 wantEven N
          · simp only [hmem, ↓reduceIte]
            rcases (phiTermsGo_mem_iff N 1 (by omega) wantEven N (by omega) (k' + 1)).mp hmem with
              ⟨_, t, ht, hp, h12⟩
            let plus : Bool := decide (k' + 1 = pent2 t)
            have hkeq : k' + 1 = if plus then pent2 t else pent1 t := by
              rcases h12 with h1 | h2
              · have hne : k' + 1 ≠ pent2 t := by have := (pent_strict_mono t ht).1; omega
                have hp0 : plus = false := decide_eq_false hne
                rw [hp0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h1
              · have hp1 : plus = true := decide_eq_true h2
                rw [hp1]; simp only [↓reduceIte]; exact h2
            let d0 := pentFixed t plus
            have hd0_D : d0 ∈ D := by
              show d0 ∈ distParts (k' + 1)
              rw [hkeq]; exact pentFixed_mem_distParts t ht plus
            have hd0_F : d0 ∈ F.filter (fun d => (d.length % 2 == 0) == wantEven) := by
              rw [List.mem_filter, List.mem_filter]
              refine ⟨⟨hd0_D, ?_⟩, by simpa [d0, pentFixed_length] using hp⟩
              have hd0_ne : d0 ≠ [] := by intro h; have := congrArg List.length h; simp [d0, pentFixed_length] at this; omega
              have hd0_get : ∀ i < t, d0.getD i 0 = (if plus then t + 1 else t) + (t - 1 - i) := fun i hi => by
                have hir : i < (List.range t).reverse.length := by simp [hi]
                have hrev := range_reverse_getD t i hi
                unfold d0 pentFixed
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hir]
                dsimp only [Option.map, Option.getD]
                have hget : (List.range t).reverse[i] = (List.range t).reverse.getD i 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]; rfl
                rw [hget, hrev]
              have hst : topStairLen d0 = t := by
                apply topStairLen_eq_of_getD d0 t ht (by simp [d0, pentFixed_length])
                · intro i hi
                  rw [hd0_get i (by omega), hd0_get (i + 1) (by omega)]; omega
                · intro hlt; simp [d0, pentFixed_length] at hlt
              have hlast : d0.getLastD 0 = if plus then t + 1 else t := by
                rw [getLastD_eq_getD hd0_ne, pentFixed_length, hd0_get (t - 1) (by omega),
                    Nat.sub_self, Nat.add_zero]
              have his : d0.isEmpty = false := list_isEmpty_eq_false hd0_ne
              simp only [isFranklinFixed, his, Bool.false_or, hst, hlast]
              have hd0_len : d0.length = t := pentFixed_length t plus
              rw [hd0_len]
              cases plus <;> simp
            have huniq : ∀ d ∈ F.filter (fun d => (d.length % 2 == 0) == wantEven), d = d0 := by
              intro d hd_f
              rw [List.mem_filter, List.mem_filter] at hd_f
              have hd_ne : d ≠ [] := by
                intro h; subst h; have := ((mem_distParts_iff (k' + 1) []).mp hd_f.1.1).1; simp at this
              have ⟨p', hd_eq, hk_eq⟩ := franklin_fixed_eq hd_f.1.1 hd_f.1.2 hd_ne
              have hd_len_pos : 1 ≤ d.length := by cases d with | nil => exact absurd rfl hd_ne | cons _ _ => simp
              have ⟨hteq, hpeq⟩ := pent_inj hd_len_pos ht (hk_eq.symm.trans hkeq)
              rw [hd_eq, hteq, hpeq]
            have hsub1 : F.filter (fun d => (d.length % 2 == 0) == wantEven) ⊆ [d0] :=
              fun d hd => by simp [huniq d hd]
            have hsub2 : [d0] ⊆ F.filter (fun d => (d.length % 2 == 0) == wantEven) :=
              fun d hd => by rw [List.mem_singleton] at hd; subst hd; exact hd0_F
            have hle1 : (F.filter (fun d => (d.length % 2 == 0) == wantEven)).length ≤ ([d0] : List (List Nat)).length :=
              length_le_of_subset_nodup (((distParts_nodup _).filter _).filter _) hsub1
            have hle2 : ([d0] : List (List Nat)).length ≤ (F.filter (fun d => (d.length % 2 == 0) == wantEven)).length :=
              length_le_of_subset_nodup (by simp) hsub2
            simp only [List.length_singleton] at hle1 hle2; omega
          · simp only [hmem, ↓reduceIte]
            have hemp : F.filter (fun d => (d.length % 2 == 0) == wantEven) = [] := by
              apply eq_nil_of_forall_not_mem; intro d hd_f
              rw [List.mem_filter, List.mem_filter] at hd_f
              have hd_ne : d ≠ [] := by
                intro h; subst h; have := ((mem_distParts_iff (k' + 1) []).mp hd_f.1.1).1; simp at this
              have ⟨p', _, hk_eq⟩ := franklin_fixed_eq hd_f.1.1 hd_f.1.2 hd_ne
              have hd_len_pos : 1 ≤ d.length := by cases d with | nil => exact absurd rfl hd_ne | cons _ _ => simp
              have h12 : k' + 1 = pent1 d.length ∨ k' + 1 = pent2 d.length := by
                cases p' with
                | false => left; simpa using hk_eq
                | true => right; simpa using hk_eq
              exact hmem ((phiTermsGo_mem_iff N 1 (by omega) wantEven N (by omega) (k' + 1)).mpr
                ⟨hk, d.length, hd_len_pos, hd_f.2, h12⟩)
            rw [hemp]; rfl
        have hF_ev := hF_count true
        have hF_od := hF_count false
        have hfe1 : (F.filter (fun d => (d.length % 2 == 0) == true)).length =
            (F.filter (fun d => d.length % 2 == 0)).length := by
          congr 1; apply List.filter_congr; intro d _; simp
        have hfo1 : (F.filter (fun d => (d.length % 2 == 0) == false)).length =
            (F.filter (fun d => d.length % 2 == 1)).length := by
          congr 1; apply List.filter_congr; intro d _
          have h2 : d.length % 2 = 0 ∨ d.length % 2 = 1 := by omega
          rcases h2 with h | h <;> simp [h]
        have hpos_iff : (k' + 1, 1) ∈ phiPosTerms N ↔ (k' + 1, 1) ∈ phiTermsGo N 1 true N := by
          unfold phiPosTerms; simp
        rw [hfe1] at hF_ev; rw [hfo1] at hF_od
        rw [hsplit_ev, hsplit_od, hF_ev, hF_od]
        unfold phiNegTerms
        by_cases h1 : (k' + 1, 1) ∈ phiTermsGo N 1 true N <;>
        by_cases h2 : (k' + 1, 1) ∈ phiTermsGo N 1 false N <;>
        simp [h1, h2, hpos_iff] <;> omega
    have hsum_eq :
        ((List.range (n' + 1 + 1)).map (fun k => distEven k * p (n' + 1 - k))).sum +
        ((List.range (n' + 1 + 1)).map (fun k => (if (k, 1) ∈ phiNegTerms N then 1 else 0) * p (n' + 1 - k))).sum =
        ((List.range (n' + 1 + 1)).map (fun k => distOdd k * p (n' + 1 - k))).sum +
        ((List.range (n' + 1 + 1)).map (fun k => (if (k, 1) ∈ phiPosTerms N then 1 else 0) * p (n' + 1 - k))).sum := by
      have aux : ∀ ks : List Nat, (∀ k ∈ ks, k < N) →
          (ks.map (fun k => distEven k * p (n' + 1 - k))).sum +
          (ks.map (fun k => (if (k, 1) ∈ phiNegTerms N then 1 else 0) * p (n' + 1 - k))).sum =
          (ks.map (fun k => distOdd k * p (n' + 1 - k))).sum +
          (ks.map (fun k => (if (k, 1) ∈ phiPosTerms N then 1 else 0) * p (n' + 1 - k))).sum := by
        intro ks hks; induction ks with
        | nil => simp
        | cons k ks ih =>
          have h1 := congrArg (· * p (n' + 1 - k)) (hdiff k (hks k (by simp)))
          simp only [Nat.add_mul] at h1
          have h2 := ih (fun x hx => hks x (by simp [hx]))
          simp only [List.map_cons, List.sum_cons]; omega
      exact aux (List.range (n' + 1 + 1)) (fun k hk => by rw [List.mem_range] at hk; omega)
    have htoggle := toggle_parity_eq (n' + 1) (by omega)
    omega

/-! ## Part 2: Shifted-Maya Frobenius Arm-Leg Hook Bound (`q_odd1_sq_le`) -/

def oddDistParts (n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => l.all (fun x => x % 2 == 1) && l.all (fun a => l.count a == 1))

def q_odd1 (n : Nat) : Nat := (oddDistParts n).length

theorem oddDistParts_nodup (n : Nat) : (oddDistParts n).Nodup :=
  (allPartitions_nodup n).filter _

theorem mem_oddDistParts_iff (n : Nat) (l : List Nat) :
    l ∈ oddDistParts n ↔ l.sum = n ∧ (∀ x ∈ l, x % 2 = 1) ∧ l.Pairwise (· > ·) := by
  unfold oddDistParts
  rw [List.mem_filter, mem_allPartitions_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hsum, _, hpw⟩, hodd, hdist⟩
    exact ⟨hsum, hodd, strictDesc_of_pairwise_nodup l hpw (List.all_eq_true.mpr (fun a ha => by simp [hdist a ha]))⟩
  · rintro ⟨hsum, hodd, hgt⟩
    refine ⟨⟨hsum, fun x hx => by have := hodd x hx; omega, hgt.imp Nat.le_of_lt⟩, hodd, ?_⟩
    intro a ha; exact nodup_count_eq_one_of_mem (hgt.imp (fun h => by omega)) ha

def thetaTermsGo (N j : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    if N ≤ 2 * j * j then []
    else (2 * j * j, 2) :: thetaTermsGo N (j + 1) fuel

def thetaTerms (N : Nat) : List (Nat × Nat) := (0, 1) :: thetaTermsGo N 1 N

theorem thetaTermsGo_lt (N j fuel : Nat) : ∀ tc ∈ thetaTermsGo N j fuel, tc.1 < N := by
  induction fuel generalizing j with
  | zero => intro _ h; cases h
  | succ fuel ih =>
    intro tc h; unfold thetaTermsGo at h
    by_cases hle : N ≤ 2 * j * j
    · simp [hle] at h
    · simp only [hle, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hr
      · omega
      · exact ih (j + 1) tc hr

theorem thetaTerms_lt (N : Nat) (hN : 1 ≤ N) : ∀ tc ∈ thetaTerms N, tc.1 < N := by
  intro tc h; cases List.mem_cons.mp h with
  | inl he => rw [he]; omega
  | inr hr => exact thetaTermsGo_lt N 1 N tc hr

theorem mem_thetaTermsGo (N j0 fuel j : Nat) (hj0 : j0 ≤ j) (hfuel : N ≤ j0 + fuel)
    (hlt : 2 * j * j < N) : (2 * j * j, 2) ∈ thetaTermsGo N j0 fuel := by
  induction fuel generalizing j0 with
  | zero =>
    have hsq : j ≤ j * j := by cases j with | zero => simp | succ m => rw [Nat.mul_succ]; omega
    have h2 : 2 * j * j = 2 * (j * j) := Nat.mul_assoc 2 j j
    omega
  | succ fuel ih =>
    unfold thetaTermsGo
    by_cases hle : N ≤ 2 * j0 * j0
    · have : 2 * j0 * j0 ≤ 2 * j * j := by
        have := Nat.mul_le_mul hj0 hj0
        have := Nat.mul_le_mul_left 2 this
        simpa [Nat.mul_assoc] using this
      omega
    · simp only [hle, ↓reduceIte, List.mem_cons]
      by_cases heq : j0 = j
      · left; subst heq; rfl
      · right; exact ih (j0 + 1) (by omega) (by omega)

/-- Pure-`Nat` shifted Maya map for `S1.length ≥ S2.length`, `r = S1.length - S2.length`. -/
def mayaShift (r : Nat) (S1 S2 : List Nat) : List Nat × List Nat :=
  let A := (S1.filter (· ≥ r)).map (· - r)
  let B := S2.map (· + r) ++ ((List.range r).filter (fun a => !(S1.contains a))).map (fun a => r - 1 - a)
  (A, B)

def mayaUnshift (r : Nat) (A B : List Nat) : List Nat × List Nat :=
  let S2 := (B.filter (· ≥ r)).map (· - r)
  let S1 := A.map (· + r) ++ ((List.range r).reverse).filter (fun a => !(B.contains (r - 1 - a)))
  (S1, S2)

theorem mayaShift_spec {r : Nat} {S1 S2 : List Nat}
    (h1 : S1.Pairwise (· > ·)) (h2 : S2.Pairwise (· > ·))
    (hr : r + S2.length = S1.length) :
    let (A, B) := mayaShift r S1 S2
    A.Pairwise (· > ·) ∧ B.Pairwise (· > ·) ∧ A.length = B.length ∧
    (A.map (fun a => 2 * a + 1)).sum + (B.map (fun b => 2 * b + 1)).sum + r * r =
      (S1.map (fun a => 2 * a + 1)).sum + (S2.map (fun b => 2 * b + 1)).sum ∧
    mayaUnshift r A B = (S1, S2) := by
  let S1_hi := S1.filter (· ≥ r)
  let S1_lo := S1.filter (fun x => !decide (x ≥ r))
  let A := S1_hi.map (· - r)
  let B_hi := S2.map (· + r)
  let B_lo := ((List.range r).filter (fun a => !(S1.contains a))).map (fun a => r - 1 - a)
  let B := B_hi ++ B_lo
  have hA_gt : A.Pairwise (· > ·) := by
    rw [List.pairwise_map]
    exact (h1.filter _).imp_of_mem (fun {x y} hx hy hgt => by
      have hxr : r ≤ x := by simpa using (List.mem_filter.mp hx).2
      have hyr : r ≤ y := by simpa using (List.mem_filter.mp hy).2
      omega)
  have hBhi_gt : B_hi.Pairwise (· > ·) := by
    rw [List.pairwise_map]; exact h2.imp (fun h => by omega)
  have hBlo_gt : B_lo.Pairwise (· > ·) := by
    rw [List.pairwise_map]
    exact ((pairwise_lt_range r).filter _).imp_of_mem (fun {x y} hx hy hlt => by
      have hx' : x < r := by have := (List.mem_filter.mp hx).1; rw [List.mem_range] at this; exact this
      have hy' : y < r := by have := (List.mem_filter.mp hy).1; rw [List.mem_range] at this; exact this
      omega)
  have hB_gt : B.Pairwise (· > ·) := by
    rw [List.pairwise_append]
    refine ⟨hBhi_gt, hBlo_gt, fun x hx y hy => ?_⟩
    rw [List.mem_map] at hx hy
    rcases hx with ⟨b, _, rfl⟩
    rcases hy with ⟨a, ha, rfl⟩
    have har : a < r := by have := (List.mem_filter.mp ha).1; rw [List.mem_range] at this; exact this
    omega
  -- Partition `List.range r` by `S1.contains a`:
  have hS1_lo_perm : S1_lo.Perm ((List.range r).filter (fun a => S1.contains a)) := by
    have hnd1 : S1_lo.Nodup := (h1.imp (fun h => by omega)).filter _
    have hnd2 : ((List.range r).filter (fun a => S1.contains a)).Nodup := (nodup_range' r).filter _
    rw [perm_iff_count']; intro x
    have hmem_iff : x ∈ S1_lo ↔ x ∈ (List.range r).filter (fun a => S1.contains a) := by
      simp only [S1_lo, List.mem_filter, List.mem_range, contains_iff_mem', Bool.not_eq_true',
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨hx, hnot⟩; exact ⟨by omega, hx⟩
      · rintro ⟨hlt, hx⟩; exact ⟨hx, by omega⟩
    by_cases hm : x ∈ S1_lo
    · rw [nodup_count_eq_one_of_mem hnd1 hm, nodup_count_eq_one_of_mem hnd2 (hmem_iff.mp hm)]
    · rw [List.count_eq_zero.mpr hm, List.count_eq_zero.mpr (fun h => hm (hmem_iff.mpr h))]
  have hr_len_split := length_filter_add_not (fun a => S1.contains a) (List.range r)
  rw [List.length_range] at hr_len_split
  have hS1_split_len := length_filter_add_not (· ≥ r) S1
  have hlen_eq : A.length = B.length := by
    simp only [A, B, B_hi, B_lo, List.length_append, List.length_map]
    have h1' : S1_lo.length = ((List.range r).filter (fun a => S1.contains a)).length := hS1_lo_perm.length_eq
    have h1'' : S1_hi.length + S1_lo.length = S1.length := hS1_split_len
    omega
  -- Exact weight identity:
  have hsum_A : (A.map (fun a => 2 * a + 1)).sum + 2 * r * S1_hi.length =
      (S1_hi.map (fun a => 2 * a + 1)).sum := by
    have aux : ∀ xs : List Nat, (∀ x ∈ xs, r ≤ x) →
        ((xs.map (· - r)).map (fun a => 2 * a + 1)).sum + 2 * r * xs.length =
        (xs.map (fun a => 2 * a + 1)).sum := by
      intro xs hx; induction xs with
      | nil => simp
      | cons x t ih =>
        have hxr := hx x (by simp)
        have ht := ih (fun y hy => hx y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    exact aux S1_hi (fun x hx => by simpa using (List.mem_filter.mp hx).2)
  have hsum_Bhi : (B_hi.map (fun b => 2 * b + 1)).sum =
      (S2.map (fun b => 2 * b + 1)).sum + 2 * r * S2.length := by
    have aux : ∀ xs : List Nat,
        ((xs.map (· + r)).map (fun b => 2 * b + 1)).sum =
        (xs.map (fun b => 2 * b + 1)).sum + 2 * r * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons x t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega
    exact aux S2
  have hsum_range_odd : ∀ m : Nat, ((List.range m).map (fun a => 2 * (m - 1 - a) + 1)).sum = m * m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have hcongr : (List.range m).map ((fun a => 2 * (m + 1 - 1 - a) + 1) ∘ Nat.succ) =
          (List.range m).map (fun a => 2 * (m - 1 - a) + 1) := by
        apply List.map_congr_left; intro a _
        simp only [Function.comp_apply, show m + 1 - 1 - (a + 1) = m - 1 - a by omega]
      rw [hcongr, ih]
      have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
      omega
  have hsum_Blo : (B_lo.map (fun b => 2 * b + 1)).sum + 2 * r * S1_lo.length =
      r * r + (S1_lo.map (fun a => 2 * a + 1)).sum := by
    have hpart : ∀ (xs : List Nat) (q : Nat → Bool) (f : Nat → Nat),
        ((xs.filter q).map f).sum + ((xs.filter (fun a => !q a)).map f).sum = (xs.map f).sum := by
      intro xs q f; induction xs with
      | nil => simp
      | cons a t ih =>
        cases h : q a <;>
          simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
            List.map_cons, List.sum_cons] <;> omega
    have hp := hpart (List.range r) (fun a => S1.contains a) (fun a => 2 * (r - 1 - a) + 1)
    rw [hsum_range_odd r] at hp
    have hcomp : ∀ xs : List Nat, (∀ a ∈ xs, a < r) →
        (xs.map (fun a => 2 * (r - 1 - a) + 1)).sum + (xs.map (fun a => 2 * a + 1)).sum = 2 * r * xs.length := by
      intro xs hx; induction xs with
      | nil => simp
      | cons a t ih =>
        have har := hx a (by simp)
        have ht := ih (fun y hy => hx y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    have hcomp_in := hcomp ((List.range r).filter (fun a => S1.contains a))
      (fun a ha => by have := (List.mem_filter.mp ha).1; rw [List.mem_range] at this; exact this)
    have hp1 := perm_sum_eq (hS1_lo_perm.map (fun a => 2 * a + 1))
    have hp2 := hS1_lo_perm.length_eq
    rw [← hp1, ← hp2] at hcomp_in
    have hblo_eq : (B_lo.map (fun b => 2 * b + 1)).sum =
        (((List.range r).filter (fun a => !S1.contains a)).map (fun a => 2 * (r - 1 - a) + 1)).sum := by
      simp [B_lo, List.map_map, Function.comp_def]
    rw [hblo_eq]; omega
  have hsum_S1 : (S1_hi.map (fun a => 2 * a + 1)).sum + (S1_lo.map (fun a => 2 * a + 1)).sum =
      (S1.map (fun a => 2 * a + 1)).sum := by
    have aux : ∀ xs : List Nat,
        ((xs.filter (· ≥ r)).map (fun a => 2 * a + 1)).sum +
        ((xs.filter (fun x => !decide (x ≥ r))).map (fun a => 2 * a + 1)).sum =
        (xs.map (fun a => 2 * a + 1)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a t ih =>
        cases h : decide (a ≥ r) <;>
          simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
            List.map_cons, List.sum_cons] <;> omega
    exact aux S1
  have hweight : (A.map (fun a => 2 * a + 1)).sum + (B.map (fun b => 2 * b + 1)).sum + r * r =
      (S1.map (fun a => 2 * a + 1)).sum + (S2.map (fun b => 2 * b + 1)).sum := by
    simp only [B, List.map_append, sum_append]
    have hS1_split_len' : S1_hi.length + S1_lo.length = S1.length := hS1_split_len
    have hmul_eq : 2 * r * S1_hi.length + 2 * r * S1_lo.length = 2 * r * S2.length + 2 * r * r := by
      rw [← Nat.mul_add, ← Nat.mul_add, hS1_split_len', ← hr, Nat.add_comm]
    have h2r : 2 * r * r = r * r + r * r := by rw [Nat.two_mul, Nat.add_mul]
    omega
  -- Exact recovery by `mayaUnshift`:
  have hunshift : mayaUnshift r A B = (S1, S2) := by
    unfold mayaUnshift
    have hB_ge : B.filter (· ≥ r) = B_hi := by
      simp only [B, List.filter_append]
      have hf1 : B_hi.filter (· ≥ r) = B_hi :=
        filter_eq_of_all (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; simp)
      have hf2 : B_lo.filter (· ≥ r) = [] :=
        filter_eq_nil_of_all_false (fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩
          have har : a < r := by have := (List.mem_filter.mp ha).1; rw [List.mem_range] at this; exact this
          simp; omega)
      rw [hf1, hf2, List.append_nil]
    have hS2_back : (B.filter (· ≥ r)).map (· - r) = S2 := by
      rw [hB_ge]; simp only [B_hi, List.map_map]
      have aux : ∀ xs : List Nat, xs.map ((· - r) ∘ (· + r)) = xs := by
        intro xs; induction xs with | nil => rfl | cons a t ih => simp [ih]
      exact aux S2
    have hS1_hi_back : A.map (· + r) = S1_hi := by
      simp only [A, List.map_map]
      have aux : ∀ xs : List Nat, (∀ x ∈ xs, r ≤ x) → xs.map ((· + r) ∘ (· - r)) = xs := by
        intro xs hx; induction xs with
        | nil => rfl
        | cons a t ih =>
          have := hx a (by simp)
          simp [show a - r + r = a by omega, ih (fun y hy => hx y (by simp [hy]))]
      exact aux S1_hi (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    have hS1_lo_back : ((List.range r).reverse).filter (fun a => !(B.contains (r - 1 - a))) = S1_lo := by
      have hpw_lhs : (((List.range r).reverse).filter (fun a => !(B.contains (r - 1 - a)))).Pairwise (· ≥ ·) :=
        ((List.pairwise_reverse.mpr (pairwise_lt_range r)).filter _).imp Nat.le_of_lt
      have hperm : (((List.range r).reverse).filter (fun a => !(B.contains (r - 1 - a)))).Perm S1_lo := by
        have hnd1 : (((List.range r).reverse).filter (fun a => !(B.contains (r - 1 - a)))).Nodup :=
          (List.pairwise_reverse.mpr ((pairwise_lt_range r).imp (fun h => by omega))).filter _
        have hnd2 : S1_lo.Nodup := (h1.imp (fun h => by omega)).filter _
        rw [perm_iff_count']; intro x
        have hnot_contains : ∀ z, B.contains z = false ↔ z ∉ B := by
          intro z; constructor
          · intro hf hm; rw [contains_iff_mem'.mpr hm] at hf; cases hf
          · intro hnm
            cases h : B.contains z with
            | false => rfl
            | true => exact absurd (contains_iff_mem'.mp h) hnm
        have hiff : x ∈ ((List.range r).reverse).filter (fun a => !(B.contains (r - 1 - a))) ↔ x ∈ S1_lo := by
          simp only [S1_lo, List.mem_filter, List.mem_reverse, List.mem_range, Bool.not_eq_true',
            hnot_contains, decide_eq_false_iff_not]
          constructor
          · rintro ⟨hxr, hnotB⟩
            refine ⟨?_, by omega⟩
            by_cases hx1 : x ∈ S1
            · exact hx1
            · exfalso; apply hnotB; rw [List.mem_append]; right; rw [List.mem_map]
              exact ⟨x, List.mem_filter.mpr ⟨by rw [List.mem_range]; exact hxr, by simp [contains_iff_mem', hx1]⟩, rfl⟩
          · rintro ⟨hx1, hnotr⟩
            have hxr : x < r := by omega
            refine ⟨hxr, ?_⟩
            intro hmemB
            cases List.mem_append.mp hmemB with
            | inl hbh => rw [List.mem_map] at hbh; rcases hbh with ⟨b, _, heq⟩; omega
            | inr hbl =>
              rw [List.mem_map] at hbl; rcases hbl with ⟨a, ha, heq⟩
              have har : a < r := by have := (List.mem_filter.mp ha).1; rw [List.mem_range] at this; exact this
              have hax : a = x := by omega
              subst hax
              have := (List.mem_filter.mp ha).2
              simp [contains_iff_mem', hx1] at this
        by_cases hm : x ∈ S1_lo
        · rw [nodup_count_eq_one_of_mem hnd1 (hiff.mpr hm), nodup_count_eq_one_of_mem hnd2 hm]
        · rw [List.count_eq_zero.mpr (fun h => hm (hiff.mp h)), List.count_eq_zero.mpr hm]
      exact sortDesc_eq_of_perm_pairwise hperm hpw_lhs ((h1.filter _).imp Nat.le_of_lt)
    have hS1_back : S1_hi ++ S1_lo = S1 := by
      have hpw_lhs : (S1_hi ++ S1_lo).Pairwise (· ≥ ·) := by
        rw [List.pairwise_append]
        exact ⟨(h1.filter _).imp Nat.le_of_lt, (h1.filter _).imp Nat.le_of_lt,
          fun x hx y hy => by
            have hx' : r ≤ x := by simpa using (List.mem_filter.mp hx).2
            have hy' : ¬(r ≤ y) := by simpa using (List.mem_filter.mp hy).2
            omega⟩
      have hperm : (S1_hi ++ S1_lo).Perm S1 := by
        have aux : ∀ xs : List Nat, (xs.filter (· ≥ r) ++ xs.filter (fun x => !decide (x ≥ r))).Perm xs := by
          intro xs; induction xs with
          | nil => exact List.Perm.nil
          | cons a t ih =>
            cases h : decide (a ≥ r)
            · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              exact perm_middle'.symm.trans (List.Perm.cons a ih)
            · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
              exact List.Perm.cons a ih
        exact aux S1
      exact sortDesc_eq_of_perm_pairwise hperm hpw_lhs (h1.imp Nat.le_of_lt)
    exact Prod.ext (by rw [hS1_hi_back, hS1_lo_back, hS1_back]) hS2_back
  exact ⟨hA_gt, hB_gt, hlen_eq, hweight, hunshift⟩

/-- Frobenius reconstruction `(A, B) ↦ μ` and inverse `partToFrob`. -/
def frobToPart (A B : List Nat) : List Nat :=
  let d := A.length
  let top := (List.range d).map (fun i => A.getD i 0 + i + 1)
  let botCols := ((List.range d).map (fun j => B.getD j 0 + j + 1 - d)).filter (· > 0)
  top ++ conj botCols

def partToFrob (mu : List Nat) : List Nat × List Nat :=
  let d := (List.range mu.length).countP (fun i => decide (i + 1 ≤ mu.getD i 0))
  let c := conj mu
  let A := (List.range d).map (fun i => mu.getD i 0 - (i + 1))
  let B := (List.range d).map (fun j => c.getD j 0 - (j + 1))
  (A, B)

theorem strictly_desc_ge_tail {xs : List Nat} (hpw : xs.Pairwise (· > ·)) :
    ∀ i < xs.length, xs.length - 1 - i ≤ xs.getD i 0 := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
    intro i hi
    cases i with
    | zero =>
      cases t with
      | nil => simp
      | cons b t' =>
        have h0 := ih htpw 0 (by simp)
        have hab : b < a := ha b (by simp)
        simp only [List.length_cons, List.getD_cons_zero, Nat.sub_zero] at h0 ⊢
        omega
    | succ i' =>
      simp only [List.length_cons, List.getD_cons_succ] at hi ⊢
      have := ih htpw i' (by omega); omega

theorem frobToPart_spec {A B : List Nat} {m : Nat}
    (hA : A.Pairwise (· > ·)) (hB : B.Pairwise (· > ·))
    (hlen : A.length = B.length)
    (hsum : (A.map (fun a => 2 * a + 1)).sum + (B.map (fun b => 2 * b + 1)).sum = 2 * m) :
    IsPartition m (frobToPart A B) ∧ partToFrob (frobToPart A B) = (A, B) := by
  let d := A.length
  let top := (List.range d).map (fun i => A.getD i 0 + i + 1)
  let rawBot := (List.range d).map (fun j => B.getD j 0 + j + 1 - d)
  let botCols := rawBot.filter (· > 0)
  let bot := conj botCols
  let mu := top ++ bot
  have hA_ge : ∀ i < d, d - 1 - i ≤ A.getD i 0 := strictly_desc_ge_tail hA
  have hB_ge : ∀ j < d, d - 1 - j ≤ B.getD j 0 := fun j hj => by
    have := strictly_desc_ge_tail hB j (by omega); omega
  have htop_pw : top.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact (pairwise_lt_range d).imp_of_mem (fun {i j} hi hj hij => by
      rw [List.mem_range] at hi hj
      have hstep : ∀ k l, k < l → l < d → A.getD l 0 + (l - k) ≤ A.getD k 0 := by
        intro k l hkl; induction l with
        | zero => omega
        | succ l' ih =>
          intro hlt
          have hlt1 := getD_lt_succ_of_pairwise_gt hA (by omega : l' + 1 < A.length)
          by_cases heq : k = l'
          · subst heq; omega
          · have := ih (by omega) (by omega); omega
      have := hstep i j hij hj; omega)
  have hrawBot_pw : rawBot.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact (pairwise_lt_range d).imp_of_mem (fun {i j} hi hj hij => by
      rw [List.mem_range] at hi hj
      have hstep : ∀ k l, k < l → l < d → B.getD l 0 + (l - k) ≤ B.getD k 0 := by
        intro k l hkl; induction l with
        | zero => omega
        | succ l' ih =>
          intro hlt
          have hlt1 := getD_lt_succ_of_pairwise_gt hB (by omega : l' + 1 < B.length)
          by_cases heq : k = l'
          · subst heq; omega
          · have := ih (by omega) (by omega); omega
      have := hstep i j hij hj
      have := hB_ge i hi; have := hB_ge j hj; omega)
  have hbotCols_pos : ∀ x ∈ botCols, 0 < x := fun x hx => by
    have := (List.mem_filter.mp hx).2; simp at this; exact this
  have hbotCols_pw : botCols.Pairwise (· ≥ ·) := hrawBot_pw.filter _
  have hbotP : IsPartition botCols.sum bot := conj_isPartition ⟨rfl, hbotCols_pos, hbotCols_pw⟩
  have hbot_le_d : ∀ x ∈ bot, x ≤ d := fun x hx => by
    rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
    have hge : bot[i] = bot.getD i 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hge, conj_getD hbotCols_pw i]
    have h1 := List.countP_le_length (p := fun y => decide (i < y)) (l := botCols)
    have h2 : botCols.length ≤ rawBot.length := List.length_filter_le _ _
    have h3 : rawBot.length = d := by simp only [rawBot, List.length_map, List.length_range]
    omega
  have htop_ge_d : ∀ x ∈ top, d ≤ x := fun x hx => by
    rw [List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; have := hA_ge i hi; omega
  have hmu_pw : mu.Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    exact ⟨htop_pw, hbotP.2.2, fun x hx y hy => Nat.le_trans (hbot_le_d y hy) (htop_ge_d x hx)⟩
  have hmu_pos : ∀ x ∈ mu, 0 < x := fun x hx => by
    cases List.mem_append.mp hx with
    | inl h => rw [List.mem_map] at h; rcases h with ⟨i, _, rfl⟩; omega
    | inr h => exact hbotP.2.1 x h
  have hbotCols_sum : botCols.sum = rawBot.sum := by
    have hs : botCols.sum + (rawBot.filter (fun x => !decide (x > 0))).sum = rawBot.sum :=
      sum_filter_add_not (· > 0) rawBot
    have hz : (rawBot.filter (fun x => !decide (x > 0))).sum = 0 := by
      have aux : ∀ xs : List Nat, (∀ x ∈ xs, x = 0) → xs.sum = 0 := by
        intro xs hx; induction xs with
        | nil => rfl
        | cons a t ih =>
          have ha0 := hx a (by simp)
          have ht0 := ih (fun y hy => hx y (by simp [hy]))
          simp only [List.sum_cons, ha0, ht0]
      exact aux _ (fun x hx => by have := (List.mem_filter.mp hx).2; simp at this; omega)
    omega
  have hmu_sum : mu.sum = m := by
    have h2sum : 2 * (top.sum + rawBot.sum) =
        (A.map (fun a => 2 * a + 1)).sum + (B.map (fun b => 2 * b + 1)).sum := by
      have htop_s : ∀ (k : Nat), k ≤ d →
          ((List.range k).map (fun i => A.getD i 0 + i + 1)).sum =
          ((List.range k).map (fun i => A.getD i 0)).sum + ((List.range k).map (fun i => i + 1)).sum := by
        intro k _; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_append, List.map_append,
              sum_append, sum_append, sum_append]
          simp only [List.map_singleton, sum_singleton, ih]; omega
      have hbot_s : ∀ (k : Nat), k ≤ d →
          ((List.range k).map (fun j => B.getD j 0 + j + 1 - d)).sum + k * d =
          ((List.range k).map (fun j => B.getD j 0)).sum + ((List.range k).map (fun j => j + 1)).sum := by
        intro k hk; induction k with | zero => simp | succ k ih =>
          have hgk := hB_ge k (by omega)
          rw [List.range_succ, List.map_append, List.map_append, List.map_append,
              sum_append, sum_append, sum_append]
          have := ih (by omega)
          simp only [List.map_singleton, sum_singleton, Nat.succ_mul]; omega
      have htri : 2 * ((List.range d).map (fun i => i + 1)).sum = d * d + d := by
        have aux : ∀ m : Nat, 2 * ((List.range m).map (fun i => i + 1)).sum = m * m + m := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, sum_append, List.map_singleton, sum_singleton, Nat.mul_add, ih]
            have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
            omega
        exact aux d
      have hmap_sum : ∀ xs : List Nat,
          (xs.map (fun a => 2 * a + 1)).sum = 2 * ((List.range xs.length).map (fun i => xs.getD i 0)).sum + xs.length := by
        intro xs
        have hxs_eq : (List.range xs.length).map (fun i => xs.getD i 0) = xs := by
          apply list_eq_of_length_getD (by simp)
          intro i hi; simp only [List.length_map, List.length_range] at hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
        rw [hxs_eq]
        have aux : ∀ ys : List Nat, (ys.map (fun a => 2 * a + 1)).sum = 2 * ys.sum + ys.length := by
          intro ys; induction ys with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
        exact aux xs
      have h1 := htop_s d (Nat.le_refl d)
      have h2 := hbot_s d (Nat.le_refl d)
      have hAd : A.length = d := rfl
      have hA_s := hmap_sum A
      have hB_s := hmap_sum B
      rw [hAd] at hA_s
      rw [← hlen, hAd] at hB_s
      change 2 * (((List.range d).map (fun i => A.getD i 0 + i + 1)).sum +
        ((List.range d).map (fun j => B.getD j 0 + j + 1 - d)).sum) = _
      omega
    have hms : mu.sum = top.sum + rawBot.sum := by
      simp only [mu, sum_append, hbotP.1, hbotCols_sum]
    omega
  -- Recovery of `(A, B)` from `mu`:
  have hmu_top : ∀ i < d, mu.getD i 0 = A.getD i 0 + i + 1 := fun i hi => by
    simp only [mu, top]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_map, List.length_range]; exact hi),
        List.getElem?_map, List.getElem?_range hi]; rfl
  have hd_rec : (List.range mu.length).countP (fun i => decide (i + 1 ≤ mu.getD i 0)) = d := by
    have hlen_mu : mu.length = d + bot.length := by simp only [mu, top, List.length_append, List.length_map, List.length_range]
    rw [hlen_mu, List.range_add, List.countP_append]
    have hc1 : (List.range d).countP (fun i => decide (i + 1 ≤ mu.getD i 0)) = d := by
      have hall : ∀ i ∈ List.range d, decide (i + 1 ≤ mu.getD i 0) = true := fun i hi => by
        rw [List.mem_range] at hi
        rw [hmu_top i hi]; simp only [decide_eq_true_eq]; omega
      rw [List.countP_eq_length.mpr hall, List.length_range]
    have hc2 : ((List.range bot.length).map (d + ·)).countP (fun i => decide (i + 1 ≤ mu.getD i 0)) = 0 := by
      rw [List.countP_eq_zero]; intro i hi
      rw [List.mem_map] at hi; rcases hi with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      have hget : mu.getD (d + k) 0 = bot.getD k 0 := by
        simp only [mu]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp only [top, List.length_map, List.length_range]; omega)]
        simp only [top, List.length_map, List.length_range, show d + k - d = k by omega]
      have hmem_b : bot.getD k 0 ∈ bot := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
      have hle := hbot_le_d _ hmem_b
      rw [hget]; simp only [decide_eq_true_eq]; omega
    rw [hc1, hc2, Nat.add_zero]
  have hA_rec : (List.range d).map (fun i => mu.getD i 0 - (i + 1)) = A := by
    apply list_eq_of_length_getD (by simp only [List.length_map, List.length_range, d])
    intro i hi; simp only [List.length_map, List.length_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    dsimp only [Option.map, Option.getD]; rw [hmu_top i hi]; omega
  have hB_rec : (List.range d).map (fun j => (conj mu).getD j 0 - (j + 1)) = B := by
    apply list_eq_of_length_getD (by simp only [List.length_map, List.length_range, d, hlen])
    intro j hj; simp only [List.length_map, List.length_range] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    dsimp only [Option.map, Option.getD]
    rw [conj_getD hmu_pw j, List.countP_append]
    have hctop : top.countP (fun x => decide (j < x)) = d := by
      have hall : ∀ x ∈ top, decide (j < x) = true := fun x hx => by
        have := htop_ge_d x hx; simp only [decide_eq_true_eq]; omega
      rw [List.countP_eq_length.mpr hall]; simp only [top, List.length_map, List.length_range]
    have hcbot : bot.countP (fun x => decide (j < x)) = B.getD j 0 + j + 1 - d := by
      have h1 : bot.countP (fun x => decide (j < x)) = (conj bot).getD j 0 := (conj_getD hbotP.2.2 j).symm
      rw [h1, conj_involutive hbotCols_pos hbotCols_pw]
      have hpref : ∀ (xs : List Nat), xs.Pairwise (· ≥ ·) → ∀ idx, (xs.filter (· > 0)).getD idx 0 = xs.getD idx 0 := by
        intro xs; induction xs with
        | nil => intro _ _; simp
        | cons a t ih =>
          intro hpw idx
          have ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
          by_cases ha0 : 0 < a
          · simp only [List.filter_cons, show decide (a > 0) = true by simp [ha0], ↓reduceIte]
            cases idx with | zero => simp | succ idx' => simp only [List.getD_cons_succ]; exact ih htpw idx'
          · have ha_eq : a = 0 := by omega
            have ht0 : ∀ x ∈ t, x = 0 := fun x hx => by have := ha x hx; omega
            have hf : (a :: t).filter (· > 0) = [] := filter_eq_nil_of_all_false (fun x hx => by
              cases List.mem_cons.mp hx with
              | inl h => subst h; simp [ha_eq]
              | inr h => simp [ht0 x h])
            rw [hf, List.getD_nil]
            cases idx with
            | zero => simp [ha_eq]
            | succ idx' =>
              by_cases hlt : idx' < t.length
              · have hmemt : t.getD idx' 0 ∈ t := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
                rw [List.getD_cons_succ, ht0 _ hmemt]
              · rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hpref rawBot hrawBot_pw j]
      simp only [rawBot]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
    rw [hctop, hcbot]
    have := hB_ge j hj; omega
  refine ⟨⟨hmu_sum, hmu_pos, hmu_pw⟩, ?_⟩
  unfold partToFrob
  change (let d' := (List.range mu.length).countP (fun i => decide (i + 1 ≤ mu.getD i 0));
          ((List.range d').map (fun i => mu.getD i 0 - (i + 1)),
           (List.range d').map (fun j => (conj mu).getD j 0 - (j + 1)))) = (A, B)
  simp only [hd_rec, hA_rec, hB_rec]

/-- Shifted-Maya Frobenius arm-leg hook bound: `q_odd1(n)^2 ≤ evalSparse (thetaTerms N) p n`. -/
theorem q_odd1_sq_le (N n : Nat) (hn : n < N) :
    q_odd1 n * q_odd1 n ≤ evalSparse (thetaTerms N) p n := by
  let src := listProd (oddDistParts n) (oddDistParts n)
  let dst := (allPartitions n).map (fun mu => (0, false, mu)) ++
    (thetaTermsGo N 1 N).flatMap (fun tc =>
      if tc.1 ≤ n then
        (allPartitions (n - tc.1)).flatMap (fun mu => [(tc.1, false, mu), (tc.1, true, mu)])
      else [])
  have hdst_len : dst.length = evalSparse (thetaTerms N) p n := by
    simp only [dst, thetaTerms, evalSparse, List.length_append, List.length_map, List.map_cons,
      List.sum_cons, Nat.zero_le, ↓reduceIte, Nat.one_mul, Nat.sub_zero]
    congr 1
    have aux : ∀ ts : List (Nat × Nat), (∀ tc ∈ ts, tc.2 = 2) →
        (ts.flatMap (fun tc => if tc.1 ≤ n then
          (allPartitions (n - tc.1)).flatMap (fun mu => [(tc.1, false, mu), (tc.1, true, mu)])
          else [])).length =
        (ts.map (fun tc => if tc.1 ≤ n then tc.2 * p (n - tc.1) else 0)).sum := by
      intro ts h2; induction ts with
      | nil => simp
      | cons tc ts ih =>
        have htc2 := h2 tc (by simp)
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
          ih (fun x hx => h2 x (by simp [hx])), htc2]
        congr 1
        by_cases hle : tc.1 ≤ n
        · simp only [hle, ↓reduceIte]
          have hfm : ∀ xs : List (List Nat),
              (xs.flatMap (fun mu => [(tc.1, false, mu), (tc.1, true, mu)])).length = 2 * xs.length := by
            intro xs; induction xs with | nil => simp | cons _ _ ihx => simp [ihx]; omega
          exact hfm (allPartitions (n - tc.1))
        · simp [hle]
    have h2 : ∀ tc ∈ thetaTermsGo N 1 N, tc.2 = 2 := by
      have aux2 : ∀ (j f : Nat), ∀ tc ∈ thetaTermsGo N j f, tc.2 = 2 := by
        intro j f; induction f generalizing j with
        | zero => intro _ h; cases h
        | succ f ih =>
          intro tc h; unfold thetaTermsGo at h
          by_cases hle : N ≤ 2 * j * j
          · simp [hle] at h
          · simp only [hle, ↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · rfl
            · exact ih (j + 1) tc hr
      exact aux2 1 N
    exact aux (thetaTermsGo N 1 N) h2
  rw [show q_odd1 n * q_odd1 n = src.length by rw [length_listProd]; rfl, ← hdst_len]
  let encode : List Nat × List Nat → Nat × Bool × List Nat := fun (l1, l2) =>
    let S1 := l1.map (fun o => (o - 1) / 2)
    let S2 := l2.map (fun o => (o - 1) / 2)
    if S2.length ≤ S1.length then
      let r := S1.length - S2.length
      let (A, B) := mayaShift r S1 S2
      (r * r / 2, false, frobToPart A B)
    else
      let r := S2.length - S1.length
      let (A, B) := mayaShift r S2 S1
      (r * r / 2, true, frobToPart A B)
  let decode : Nat × Bool × List Nat → List Nat × List Nat := fun (s, sgn, mu) =>
    let r := isqrt (2 * s)
    let (A, B) := partToFrob mu
    let (X, Y) := mayaUnshift r A B
    let lx := X.map (fun c => 2 * c + 1)
    let ly := Y.map (fun c => 2 * c + 1)
    if sgn then (ly, lx) else (lx, ly)
  have henc_spec : ∀ pr ∈ src, encode pr ∈ dst ∧ decode (encode pr) = pr := by
    intro ⟨l1, l2⟩ hpr
    rcases mem_listProd.mp hpr with ⟨hl1, hl2⟩
    have ⟨hsum1, hodd1, hgt1⟩ := (mem_oddDistParts_iff n l1).mp hl1
    have ⟨hsum2, hodd2, hgt2⟩ := (mem_oddDistParts_iff n l2).mp hl2
    let S1 := l1.map (fun o => (o - 1) / 2)
    let S2 := l2.map (fun o => (o - 1) / 2)
    have hS1_gt : S1.Pairwise (· > ·) := by
      rw [List.pairwise_map]
      exact hgt1.imp_of_mem (fun {a b} ha hb hgt => by have := hodd1 a ha; have := hodd1 b hb; omega)
    have hS2_gt : S2.Pairwise (· > ·) := by
      rw [List.pairwise_map]
      exact hgt2.imp_of_mem (fun {a b} ha hb hgt => by have := hodd2 a ha; have := hodd2 b hb; omega)
    have hS1_back : S1.map (fun c => 2 * c + 1) = l1 := by
      simp only [S1, List.map_map]
      have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) → xs.map ((fun c => 2 * c + 1) ∘ fun o => (o - 1) / 2) = xs := by
        intro xs hx; induction xs with | nil => rfl | cons a t ih =>
          have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
      exact aux l1 hodd1
    have hS2_back : S2.map (fun c => 2 * c + 1) = l2 := by
      simp only [S2, List.map_map]
      have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) → xs.map ((fun c => 2 * c + 1) ∘ fun o => (o - 1) / 2) = xs := by
        intro xs hx; induction xs with | nil => rfl | cons a t ih =>
          have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
      exact aux l2 hodd2
    have hS1_sum : (S1.map (fun c => 2 * c + 1)).sum = n := by rw [hS1_back]; exact hsum1
    have hS2_sum : (S2.map (fun c => 2 * c + 1)).sum = n := by rw [hS2_back]; exact hsum2
    have hmod_len : (S1.length + S2.length) % 2 = 0 := by
      have h1 := sum_odd_half l1 hodd1
      have h2 := sum_odd_half l2 hodd2
      simp only [S1, S2, List.length_map]; omega
    have hisqrt_sq : ∀ r : Nat, isqrt (r * r) = r := fun r =>
      Nat.le_antisymm
        (isqrt_le_iff.mpr (by rw [Nat.succ_mul, Nat.mul_succ]; omega))
        (le_isqrt_of_sq_le (Nat.le_refl _))
    by_cases hle : S2.length ≤ S1.length
    · let r := S1.length - S2.length
      have hr_even : r % 2 = 0 := by omega
      let j := r / 2
      have hr_eq : r = 2 * j := by omega
      have hrr : r * r = 2 * (2 * j * j) := by
        rw [hr_eq]
        calc (2 * j) * (2 * j) = 2 * (j * (2 * j)) := Nat.mul_assoc 2 j (2 * j)
          _ = 2 * (2 * j * j) := by rw [Nat.mul_comm j (2 * j)]
      have hhalf : r * r / 2 = 2 * j * j := by rw [hrr]; omega
      have hms := mayaShift_spec hS1_gt hS2_gt (show r + S2.length = S1.length by omega)
      rcases hms with ⟨hA_gt, hB_gt, hAB_len, hAB_w, hAB_inv⟩
      rw [hS1_sum, hS2_sum, hrr] at hAB_w
      have h2j_le : 2 * j * j ≤ n := by omega
      have hfp := frobToPart_spec hA_gt hB_gt hAB_len (m := n - 2 * j * j) (by omega)
      have henc : encode (l1, l2) = (2 * j * j, false, frobToPart (mayaShift r S1 S2).1 (mayaShift r S1 S2).2) := by
        dsimp only [encode]
        simp only [hle, ↓reduceIte]
        exact congrArg (fun x => (x, false, frobToPart (mayaShift r S1 S2).1 (mayaShift r S1 S2).2)) hhalf
      rw [henc]
      refine ⟨?_, ?_⟩
      · by_cases hj0 : j = 0
        · rw [hj0] at hfp ⊢
          simp only [Nat.mul_zero, Nat.zero_mul, Nat.sub_zero] at hfp ⊢
          rw [List.mem_append]; left; rw [List.mem_map]
          exact ⟨_, (mem_allPartitions_iff n _).mpr hfp.1, rfl⟩
        · rw [List.mem_append]; right; rw [List.mem_flatMap]
          refine ⟨(2 * j * j, 2), mem_thetaTermsGo N 1 N j (by omega) (by omega) (by omega), ?_⟩
          simp only [h2j_le, ↓reduceIte, List.mem_flatMap]
          dsimp only [mayaShift]
          exact ⟨_, (mem_allPartitions_iff _ _).mpr hfp.1, List.mem_cons_self _ _⟩
      · dsimp only [decode, mayaShift]
        rw [show 2 * (2 * j * j) = r * r from hrr.symm, hisqrt_sq r, hfp.2, hAB_inv]
        simp only [Bool.false_eq_true, ↓reduceIte, hS1_back, hS2_back]
    · let r := S2.length - S1.length
      have hr_even : r % 2 = 0 := by omega
      let j := r / 2
      have hj_pos : 1 ≤ j := by omega
      have hr_eq : r = 2 * j := by omega
      have hrr : r * r = 2 * (2 * j * j) := by
        rw [hr_eq]
        calc (2 * j) * (2 * j) = 2 * (j * (2 * j)) := Nat.mul_assoc 2 j (2 * j)
          _ = 2 * (2 * j * j) := by rw [Nat.mul_comm j (2 * j)]
      have hhalf : r * r / 2 = 2 * j * j := by rw [hrr]; omega
      have hms := mayaShift_spec hS2_gt hS1_gt (show r + S1.length = S2.length by omega)
      rcases hms with ⟨hA_gt, hB_gt, hAB_len, hAB_w, hAB_inv⟩
      rw [hS1_sum, hS2_sum, hrr] at hAB_w
      have h2j_le : 2 * j * j ≤ n := by omega
      have hfp := frobToPart_spec hA_gt hB_gt hAB_len (m := n - 2 * j * j) (by omega)
      have henc : encode (l1, l2) = (2 * j * j, true, frobToPart (mayaShift r S2 S1).1 (mayaShift r S2 S1).2) := by
        dsimp only [encode]
        simp only [hle, ↓reduceIte]
        exact congrArg (fun x => (x, true, frobToPart (mayaShift r S2 S1).1 (mayaShift r S2 S1).2)) hhalf
      rw [henc]
      refine ⟨?_, ?_⟩
      · rw [List.mem_append]; right; rw [List.mem_flatMap]
        refine ⟨(2 * j * j, 2), mem_thetaTermsGo N 1 N j hj_pos (by omega) (by omega), ?_⟩
        simp only [h2j_le, ↓reduceIte, List.mem_flatMap]
        dsimp only [mayaShift]
        exact ⟨_, (mem_allPartitions_iff _ _).mpr hfp.1, List.mem_cons_of_mem _ (List.mem_cons_self _ _)⟩
      · dsimp only [decode, mayaShift]
        rw [show 2 * (2 * j * j) = r * r from hrr.symm, hisqrt_sq r, hfp.2, hAB_inv]
        simp only [↓reduceIte, hS1_back, hS2_back]
  exact length_le_of_inj encode (nodup_listProd (oddDistParts_nodup n) (oddDistParts_nodup n))
    (fun pr h => (henc_spec pr h).1)
    (fun pr1 h1 pr2 h2 heq => by
      have := congrArg decode heq
      rwa [(henc_spec pr1 h1).2, (henc_spec pr2 h2).2] at this)

/-! ## Part 3: Signed Polynomial Representation `Rep`, `G_poly`, `subPoly`, `H_poly` -/

def evalConv (cs : List Nat) (a : Nat → Nat) (n : Nat) : Nat :=
  ((List.range cs.length).map (fun i => if i ≤ n then cs.getD i 0 * a (n - i) else 0)).sum

def Rep (a f : Nat → Nat) (P Q : List Nat) : Prop :=
  ∀ n, f n + evalConv Q a n = evalConv P a n

theorem evalConv_nil (a : Nat → Nat) (n : Nat) : evalConv [] a n = 0 := rfl

theorem evalConv_singleton_one (a : Nat → Nat) (n : Nat) : evalConv [1] a n = a n := by
  simp [evalConv, List.range_succ]

theorem evalConv_zipAdd (P1 P2 : List Nat) (a : Nat → Nat) (n : Nat) :
    evalConv (zipAdd P1 P2) a n = evalConv P1 a n + evalConv P2 a n := by
  have hlen : (zipAdd P1 P2).length = max P1.length P2.length := by
    induction P1 generalizing P2 with
    | nil => simp [zipAdd]
    | cons _ _ ih => cases P2 with | nil => simp [zipAdd] | cons _ _ => simp [zipAdd, ih]; omega
  have hext : ∀ (xs : List Nat) (L : Nat), xs.length ≤ L →
      evalConv xs a n = ((List.range L).map (fun i => if i ≤ n then xs.getD i 0 * a (n - i) else 0)).sum := by
    intro xs L hL
    unfold evalConv
    have hr : List.range L = List.range xs.length ++ (List.range (L - xs.length)).map (xs.length + ·) := by
      calc List.range L = List.range (xs.length + (L - xs.length)) := by congr 1; omega
        _ = _ := List.range_add _ _
    rw [hr, List.map_append, sum_append]
    have hz : (((List.range (L - xs.length)).map (xs.length + ·)).map
        (fun i => if i ≤ n then xs.getD i 0 * a (n - i) else 0)).sum = 0 := by
      have aux : ∀ l : List Nat, (∀ i ∈ l, xs.length ≤ i) →
          (l.map (fun i => if i ≤ n then xs.getD i 0 * a (n - i) else 0)).sum = 0 := by
        intro l hl; induction l with | nil => rfl | cons i r ih =>
          have hi := hl i (by simp)
          have h0 : xs.getD i 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl
          simp only [List.map_cons, List.sum_cons, h0, Nat.zero_mul, ite_self,
            ih (fun x hx => hl x (by simp [hx]))]
      exact aux _ (fun i hi => by rw [List.mem_map] at hi; rcases hi with ⟨_, _, rfl⟩; omega)
    omega
  let L := max P1.length P2.length
  rw [hext P1 L (Nat.le_max_left _ _), hext P2 L (Nat.le_max_right _ _)]
  unfold evalConv; rw [hlen]
  have aux : ∀ l : List Nat,
      (l.map (fun i => if i ≤ n then (zipAdd P1 P2).getD i 0 * a (n - i) else 0)).sum =
      (l.map (fun i => if i ≤ n then P1.getD i 0 * a (n - i) else 0)).sum +
      (l.map (fun i => if i ≤ n then P2.getD i 0 * a (n - i) else 0)).sum := by
    intro l; induction l with
    | nil => simp
    | cons i r ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, zipAdd_getD]
      by_cases h : i ≤ n
      · simp only [h, ↓reduceIte, Nat.add_mul]; omega
      · simp only [h, ↓reduceIte]; omega
  exact aux (List.range L)

def polyShift (d : Nat) (P : List Nat) : List Nat := List.replicate d 0 ++ P

theorem evalConv_polyShift (d : Nat) (P : List Nat) (a : Nat → Nat) (n : Nat) :
    evalConv (polyShift d P) a n = if d ≤ n then evalConv P a (n - d) else 0 := by
  unfold evalConv polyShift
  rw [List.length_append, List.length_replicate, List.range_add, List.map_append, sum_append]
  have hz : ((List.range d).map (fun i => if i ≤ n then (List.replicate d 0 ++ P).getD i 0 * a (n - i) else 0)).sum = 0 := by
    have aux : ∀ l : List Nat, (∀ i ∈ l, i < d) →
        (l.map (fun i => if i ≤ n then (List.replicate d 0 ++ P).getD i 0 * a (n - i) else 0)).sum = 0 := by
      intro l hl; induction l with | nil => rfl | cons i r ih =>
        have hi := hl i (by simp)
        have h0 : (List.replicate d 0 ++ P).getD i 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi]),
              List.getElem?_eq_getElem (by simp [hi]), List.getElem_replicate]; rfl
        simp only [List.map_cons, List.sum_cons, h0, Nat.zero_mul, ite_self,
          ih (fun x hx => hl x (by simp [hx]))]
    exact aux (List.range d) (fun i hi => by rw [List.mem_range] at hi; exact hi)
  rw [hz, Nat.zero_add, List.map_map]
  by_cases hdn : d ≤ n
  · simp only [hdn, ↓reduceIte]
    congr 1; apply List.map_congr_left; intro i _
    simp only [Function.comp_apply]
    have hget : (List.replicate d 0 ++ P).getD (d + i) 0 = P.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp), List.length_replicate, show d + i - d = i by omega]
    rw [hget]
    by_cases h : i ≤ n - d
    · simp only [h, show d + i ≤ n by omega, show n - (d + i) = n - d - i by omega, ↓reduceIte]
    · simp only [h, show ¬(d + i ≤ n) by omega, ↓reduceIte]
  · simp only [hdn, ↓reduceIte]
    have aux : ∀ l : List Nat,
        (l.map ((fun i => if i ≤ n then (List.replicate d 0 ++ P).getD i 0 * a (n - i) else 0) ∘ (d + ·))).sum = 0 := by
      intro l; induction l with | nil => rfl | cons i r ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, show ¬(d + i ≤ n) by omega, ↓reduceIte, ih]
    exact aux (List.range P.length)

theorem evalConv_convList (A B : List Nat) (a : Nat → Nat) (n : Nat) :
    evalConv (convList A B) a n = evalConv A (fun m => evalConv B a m) n := by
  induction A generalizing n with
  | nil => simp [convList, evalConv]
  | cons x xs ih =>
    simp only [convList]
    rw [evalConv_zipAdd]
    have hscale : evalConv (scaleList x B) a n = x * evalConv B a n := by
      unfold evalConv scaleList
      simp only [List.length_map]
      have aux : ∀ l : List Nat,
          (l.map (fun i => if i ≤ n then (B.map (x * ·)).getD i 0 * a (n - i) else 0)).sum =
          x * (l.map (fun i => if i ≤ n then B.getD i 0 * a (n - i) else 0)).sum := by
        intro l; induction l with
        | nil => simp
        | cons i r ihr =>
          have hget : (B.map (x * ·)).getD i 0 = x * B.getD i 0 := scaleList_getD x B i
          simp only [List.map_cons, List.sum_cons, ihr, Nat.mul_add, hget]
          by_cases h : i ≤ n
          · simp only [h, ↓reduceIte, Nat.mul_assoc]
          · simp only [h, ↓reduceIte, Nat.mul_zero]
      exact aux (List.range B.length)
    have hcons0 : evalConv (0 :: convList xs B) a n = if 1 ≤ n then evalConv (convList xs B) a (n - 1) else 0 :=
      evalConv_polyShift 1 (convList xs B) a n
    rw [hscale, hcons0]
    cases n with
    | zero =>
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte]
      unfold evalConv; simp only [List.length_cons]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [Nat.zero_le, ↓reduceIte, List.getD_cons_zero, Nat.sub_zero]
      congr 1; symm
      have aux : ∀ l : List Nat,
          (l.map ((fun i => if i ≤ 0 then (x :: xs).getD i 0 * evalConv B a (0 - i) else 0) ∘ Nat.succ)).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons k _ ihr =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, show ¬(k.succ ≤ 0) by omega,
            ↓reduceIte, Nat.zero_add, ihr]
      exact aux (List.range xs.length)
    | succ n' =>
      rw [if_pos (by omega), show n' + 1 - 1 = n' by omega, ih n']
      change x * evalConv B a (n' + 1) + evalConv xs (fun m => evalConv B a m) n' =
        ((List.range (x :: xs).length).map (fun i => if i ≤ n' + 1 then (x :: xs).getD i 0 * evalConv B a (n' + 1 - i) else 0)).sum
      simp only [List.length_cons]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [Nat.zero_le, ↓reduceIte, List.getD_cons_zero, Nat.sub_zero]
      congr 1
      change ((List.range xs.length).map (fun i => if i ≤ n' then xs.getD i 0 * evalConv B a (n' - i) else 0)).sum = _
      congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_apply, List.getD_cons_succ]
      by_cases h : i ≤ n'
      · simp only [h, show i + 1 ≤ n' + 1 by omega, show n' + 1 - (i + 1) = n' - i by omega, ↓reduceIte]
      · simp only [h, show ¬(i + 1 ≤ n' + 1) by omega, ↓reduceIte]

def trimZeros : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let t := trimZeros xs
    if t.isEmpty && x == 0 then [] else x :: t

theorem evalConv_trimZeros (P : List Nat) (a : Nat → Nat) (n : Nat) :
    evalConv (trimZeros P) a n = evalConv P a n := by
  induction P generalizing n with
  | nil => rfl
  | cons x xs ih =>
    unfold trimZeros
    by_cases hc : ((trimZeros xs).isEmpty && (x == 0)) = true
    · simp only [hc, ↓reduceIte, evalConv_nil]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hte : trimZeros xs = [] := by cases ht : trimZeros xs with | nil => rfl | cons _ _ => rw [ht] at hc; simp at hc
      have hxs0 : ∀ m, evalConv xs a m = 0 := fun m => by rw [← ih m, hte]; rfl
      have hxeq : x = 0 := hc.2
      subst hxeq
      have h0 : evalConv (0 :: xs) a n = if 1 ≤ n then evalConv xs a (n - 1) else 0 :=
        evalConv_polyShift 1 xs a n
      rw [h0]
      by_cases h1 : 1 ≤ n
      · simp only [h1, ↓reduceIte]; exact (hxs0 _).symm
      · simp only [h1, ↓reduceIte]
    · have hcf : ((trimZeros xs).isEmpty && (x == 0)) = false := by
        cases h : ((trimZeros xs).isEmpty && (x == 0))
        · rfl
        · exact absurd h hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hstep : ∀ (c : Nat) (ys : List Nat),
          evalConv (c :: ys) a n = c * a n + if 1 ≤ n then evalConv ys a (n - 1) else 0 := fun c ys => by
        have := evalConv_zipAdd [c] (0 :: ys) a n
        have hzc : zipAdd [c] (0 :: ys) = c :: ys := by simp [zipAdd]
        rw [hzc] at this
        change _ = evalConv [c] a n + evalConv (polyShift 1 ys) a n at this
        rw [evalConv_polyShift 1 ys a n] at this
        have h1 : evalConv [c] a n = c * a n := by simp [evalConv, List.range_succ]
        rw [h1] at this; exact this
      rw [hstep, hstep, ih]

def reduceSPolyGo : List Nat → List Nat → List Nat × List Nat
  | [], qs => ([], qs)
  | ps, [] => (ps, [])
  | p :: ps, q :: qs =>
    let m := min p q
    let (rp, rq) := reduceSPolyGo ps qs
    ((p - m) :: rp, (q - m) :: rq)

def reduceSPoly (pq : List Nat × List Nat) : List Nat × List Nat :=
  let (rp, rq) := reduceSPolyGo pq.1 pq.2
  (trimZeros rp, trimZeros rq)

theorem Rep_reduce {a f : Nat → Nat} {P Q : List Nat} (h : Rep a f P Q) :
    Rep a f (reduceSPoly (P, Q)).1 (reduceSPoly (P, Q)).2 := by
  have hdiff : ∀ (ps qs : List Nat) (n : Nat),
      evalConv ps a n + evalConv (reduceSPolyGo ps qs).2 a n =
      evalConv qs a n + evalConv (reduceSPolyGo ps qs).1 a n := by
    intro ps; induction ps with
    | nil => intro qs n; simp [reduceSPolyGo, evalConv_nil]
    | cons x xs ih =>
      intro qs n
      cases qs with
      | nil => simp [reduceSPolyGo, evalConv_nil]
      | cons y ys =>
        simp only [reduceSPolyGo]
        have hstep : ∀ (c : Nat) (zs : List Nat) (m : Nat),
            evalConv (c :: zs) a m = c * a m + if 1 ≤ m then evalConv zs a (m - 1) else 0 := fun c zs m => by
          have := evalConv_zipAdd [c] (0 :: zs) a m
          have hzc : zipAdd [c] (0 :: zs) = c :: zs := by simp [zipAdd]
          rw [hzc] at this
          change _ = evalConv [c] a m + evalConv (polyShift 1 zs) a m at this
          rw [evalConv_polyShift 1 zs a m] at this
          have h1 : evalConv [c] a m = c * a m := by simp [evalConv, List.range_succ]
          rw [h1] at this; exact this
        rw [hstep, hstep, hstep, hstep]
        have hm : x + (y - min x y) = y + (x - min x y) := by omega
        have hmul : x * a n + (y - min x y) * a n = y * a n + (x - min x y) * a n := by
          rw [← Nat.add_mul, ← Nat.add_mul, hm]
        by_cases hn1 : 1 ≤ n
        · simp only [hn1, ↓reduceIte]
          have hrec := ih ys (n - 1)
          omega
        · simp only [hn1, ↓reduceIte]; omega
  intro n
  unfold reduceSPoly
  simp only [evalConv_trimZeros]
  have h1 := h n
  have h2 := hdiff P Q n
  omega

theorem Rep_self (a : Nat → Nat) : Rep a a [1] [] := fun n => by
  rw [evalConv_nil, evalConv_singleton_one, Nat.add_zero]

theorem Rep_add {a f1 f2 : Nat → Nat} {P1 Q1 P2 Q2 : List Nat}
    (h1 : Rep a f1 P1 Q1) (h2 : Rep a f2 P2 Q2) :
    Rep a (fun n => f1 n + f2 n) (zipAdd P1 P2) (zipAdd Q1 Q2) := fun n => by
  dsimp only
  rw [evalConv_zipAdd, evalConv_zipAdd]
  have h1n := h1 n; have h2n := h2 n; omega

theorem Rep_conv {a f : Nat → Nat} {P Q : List Nat} (C : List Nat) (h : Rep a f P Q) :
    Rep a (fun n => evalConv C f n) (convList C P) (convList C Q) := fun n => by
  rw [evalConv_convList, evalConv_convList]
  have aux : ∀ l : List Nat,
      (l.map (fun i => if i ≤ n then C.getD i 0 * f (n - i) else 0)).sum +
      (l.map (fun i => if i ≤ n then C.getD i 0 * evalConv Q a (n - i) else 0)).sum =
      (l.map (fun i => if i ≤ n then C.getD i 0 * evalConv P a (n - i) else 0)).sum := by
    intro l; induction l with
    | nil => simp
    | cons i r ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hi : i ≤ n
      · simp only [hi, ↓reduceIte]
        have hni := congrArg (C.getD i 0 * ·) (h (n - i))
        dsimp only at hni
        rw [Nat.mul_add] at hni; omega
      · simp only [hi, ↓reduceIte]; omega
  exact aux (List.range C.length)

/-! ### `p_ge` Recurrence and `G_poly` -/

theorem p_ge_one (n : Nat) : p_ge 1 n = p n := by
  unfold p_ge p
  congr 1
  apply filter_eq_of_all
  intro l hl
  have hP := (mem_allPartitions_iff n l).mp hl
  rw [List.all_eq_true]; intro x hx; simp; exact hP.2.1 x hx

theorem p_ge_step (s n : Nat) (hs : 1 ≤ s) :
    p_ge (s + 1) n + (if s ≤ n then p_ge s (n - s) else 0) = p_ge s n := by
  let S := (allPartitions n).filter (fun l => l.all (· ≥ s))
  let A := S.filter (fun l => l.all (· ≥ s + 1))
  let B := S.filter (fun l => !l.all (· ≥ s + 1))
  have hsplit : A.length + B.length = S.length := length_filter_add_not _ S
  have hA : A.length = p_ge (s + 1) n := by
    unfold p_ge; congr 1; simp only [A, S, List.filter_filter]
    apply List.filter_congr; intro l _
    by_cases h : l.all (· ≥ s + 1) = true
    · have h2 : l.all (· ≥ s) = true := by
        rw [List.all_eq_true] at h ⊢; intro x hx; have := h x hx; simp at this ⊢; omega
      simp [h, h2]
    · simp [h]
  have hB_last : ∀ l ∈ B, l ≠ [] ∧ l.getLastD 0 = s := by
    intro l hl
    rw [List.mem_filter] at hl
    have hlS := hl.1
    rw [List.mem_filter] at hlS
    have hP := (mem_allPartitions_iff n l).mp hlS.1
    have hall : ∀ x ∈ l, s ≤ x := fun x hx => by simpa using (List.all_eq_true.mp hlS.2) x hx
    have hnot : l.all (· ≥ s + 1) = false := by simpa using hl.2
    have hne : l ≠ [] := by intro h; subst h; simp at hnot
    refine ⟨hne, ?_⟩
    have hge : s ≤ l.getLastD 0 := hall _ (getLastD_mem hne)
    cases Nat.lt_or_ge s (l.getLastD 0) with
    | inr hle => omega
    | inl hgt =>
      exfalso
      have hall1 : l.all (· ≥ s + 1) = true := by
        rw [List.all_eq_true]; intro x hx
        have := getLastD_le_mem hP.2.2 hne x hx; simp; omega
      rw [hall1] at hnot; cases hnot
  have hB : B.length = if s ≤ n then p_ge s (n - s) else 0 := by
    by_cases hsn : s ≤ n
    · simp only [hsn, ↓reduceIte]; unfold p_ge
      apply Nat.le_antisymm
      · apply length_le_of_inj List.dropLast (((allPartitions_nodup n).filter _).filter _)
        · intro l hl
          have ⟨hne, hlast⟩ := hB_last l hl
          have hlS := (List.mem_filter.mp hl).1
          rw [List.mem_filter] at hlS
          have hP := (mem_allPartitions_iff n l).mp hlS.1
          have hsp := dropLast_append_getLastD hne
          have hsum : l.dropLast.sum = n - s := by
            have := congrArg List.sum hsp; rw [sum_append, sum_singleton, hP.1, hlast] at this; omega
          rw [List.mem_filter]
          refine ⟨(mem_allPartitions_iff (n - s) l.dropLast).mpr
            ⟨hsum, fun x hx => hP.2.1 x (by rw [← hsp]; exact List.mem_append_left _ hx), pairwise_dropLast hP.2.2⟩,
            List.all_eq_true.mpr (fun x hx => (List.all_eq_true.mp hlS.2) x (by rw [← hsp]; exact List.mem_append_left _ hx))⟩
        · intro l1 h1 l2 h2 heq
          have ⟨hne1, hl1⟩ := hB_last l1 h1
          have ⟨hne2, hl2⟩ := hB_last l2 h2
          rw [← dropLast_append_getLastD hne1, ← dropLast_append_getLastD hne2, heq, hl1, hl2]
      · apply length_le_of_inj (· ++ [s]) ((allPartitions_nodup (n - s)).filter _)
        · intro l hl
          rw [List.mem_filter] at hl
          have hP := (mem_allPartitions_iff (n - s) l).mp hl.1
          have hall : ∀ x ∈ l, s ≤ x := fun x hx => by simpa using (List.all_eq_true.mp hl.2) x hx
          rw [List.mem_filter, List.mem_filter]
          refine ⟨⟨(mem_allPartitions_iff n (l ++ [s])).mpr
            ⟨by rw [sum_append, sum_singleton, hP.1]; omega,
             fun x hx => by cases List.mem_append.mp hx with | inl h => exact hP.2.1 x h | inr h => rw [List.mem_singleton] at h; omega,
             pairwise_append_singleton hP.2.2 hall⟩,
            List.all_eq_true.mpr (fun x hx => by
              cases List.mem_append.mp hx with
              | inl h => exact (List.all_eq_true.mp hl.2) x h
              | inr h => rw [List.mem_singleton] at h; subst h; simp)⟩, ?_⟩
          have hns : (l ++ [s]).all (· ≥ s + 1) = false := by
            cases h : (l ++ [s]).all (· ≥ s + 1)
            · rfl
            · have := List.all_eq_true.mp h s (by simp); simp at this; omega
          simp [hns]
        · intro _ _ _ _ heq; exact List.append_cancel_right heq
    · simp only [hsn, ↓reduceIte]
      have hemp : B = [] := by
        apply eq_nil_of_forall_not_mem; intro l hl
        have ⟨hne, hlast⟩ := hB_last l hl
        have hP := (mem_allPartitions_iff n l).mp (List.mem_filter.mp (List.mem_filter.mp hl).1).1
        have hmem := getLastD_mem hne
        rw [hlast] at hmem
        have hsum := hP.1
        have := le_sum_of_mem hmem; omega
      rw [hemp]; rfl
  show p_ge (s + 1) n + _ = S.length
  rw [← hsplit, hA, hB]

def G_poly : Nat → List Nat × List Nat
  | 0 => ([1], [])
  | s + 1 =>
    let (P, Q) := G_poly s
    reduceSPoly (zipAdd P (polyShift (s + 1) Q), zipAdd Q (polyShift (s + 1) P))

theorem G_poly_spec (s : Nat) : Rep p (p_ge (s + 1)) (G_poly s).1 (G_poly s).2 := by
  induction s with
  | zero =>
    intro n; rw [p_ge_one]; exact Rep_self p n
  | succ s ih =>
    unfold G_poly
    apply Rep_reduce
    intro n
    have hstep := p_ge_step (s + 1) n (by omega)
    have h1 := ih n
    rw [evalConv_zipAdd, evalConv_zipAdd, evalConv_polyShift, evalConv_polyShift]
    by_cases hle : s + 1 ≤ n
    · simp only [hle, ↓reduceIte] at hstep ⊢
      have h2 := ih (n - (s + 1))
      omega
    · simp only [hle, ↓reduceIte] at hstep ⊢
      omega

/-! ### Subset Parity Polynomial `subPoly` and Head Polynomial `H_poly` -/

/-- `(ev, od)` polynomials where `ev[s]` counts even-sized subsets `S ⊆ {1..k}` with
    `sum(S) + (|S| + 1 - delta) / 2 = s`, and `od[s]` counts odd-sized subsets. -/
def subPoly (delta : Nat) : Nat → List Nat × List Nat
  | 0 => ([1], [])
  | k + 1 =>
    let (ev, od) := subPoly delta k
    if delta = 0 then
      (zipAdd ev (polyShift (k + 1) od), zipAdd od (polyShift (k + 2) ev))
    else
      (zipAdd ev (polyShift (k + 2) od), zipAdd od (polyShift (k + 1) ev))

theorem subPoly_spec (delta k : Nat) (hd : delta ≤ 1) (s : Nat) :
    (subPoly delta k).1.getD s 0 =
      ((subsetsOfRange k).filter (fun S =>
        decide (S.length % 2 = 0) && decide (S.sum + (S.length + 1 - delta) / 2 = s))).length ∧
    (subPoly delta k).2.getD s 0 =
      ((subsetsOfRange k).filter (fun S =>
        decide (S.length % 2 = 1) && decide (S.length + 1 - delta ≥ 0) &&
        decide (S.sum + (S.length + 1 - delta) / 2 = s))).length := by
  induction k generalizing s with
  | zero =>
    have h0 : (0 + 1 - delta) / 2 = 0 := by omega
    cases s with
    | zero =>
      simp only [subPoly, subsetsOfRange, List.getD_cons_zero, List.getD_nil, List.filter_cons,
        List.filter_nil, List.length_nil, List.sum_nil, Nat.zero_mod, h0, Nat.zero_add,
        decide_eq_true rfl, decide_eq_true trivial, decide_eq_false (show ¬(0 = 1) by omega),
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      exact ⟨trivial, trivial⟩
    | succ s' =>
      simp only [subPoly, subsetsOfRange, List.getD_cons_succ, List.getD_nil, List.filter_cons,
        List.filter_nil, List.length_nil, List.sum_nil, Nat.zero_mod, h0, Nat.zero_add,
        decide_eq_true rfl, decide_eq_true trivial, decide_eq_false (show ¬(0 = 1) by omega),
        decide_eq_false (show ¬(0 = s' + 1) by omega),
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      exact ⟨trivial, trivial⟩
  | succ k ih =>
    have hfilt_cons : ∀ (want : Nat) (s' : Nat),
        ((subsetsOfRange (k + 1)).filter (fun S =>
          decide (S.length % 2 = want) && decide (S.sum + (S.length + 1 - delta) / 2 = s'))).length =
        ((subsetsOfRange k).filter (fun S =>
          decide (S.length % 2 = want) && decide (S.sum + (S.length + 1 - delta) / 2 = s'))).length +
        ((subsetsOfRange k).filter (fun S =>
          decide ((S.length + 1) % 2 = want) &&
          decide ((k + 1) + S.sum + (S.length + 2 - delta) / 2 = s'))).length := by
      intro want s'
      change ((subsetsOfRange k ++ (subsetsOfRange k).map ((k + 1) :: ·)).filter _).length = _
      rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
      rfl
    have hshift_getD : ∀ (d : Nat) (P : List Nat) (idx : Nat),
        (polyShift d P).getD idx 0 = if d ≤ idx then P.getD (idx - d) 0 else 0 := by
      intro d P idx; unfold polyShift
      by_cases h : d ≤ idx
      · simp only [h, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [h]), List.length_replicate]
      · simp only [h, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]; rfl
    have hsimp_od : ∀ k' s',
        ((subsetsOfRange k').filter (fun S =>
          decide (S.length % 2 = 1) && decide (S.length + 1 - delta ≥ 0) &&
          decide (S.sum + (S.length + 1 - delta) / 2 = s'))).length =
        ((subsetsOfRange k').filter (fun S =>
          decide (S.length % 2 = 1) && decide (S.sum + (S.length + 1 - delta) / 2 = s'))).length := by
      intro k' s'; congr 1; apply List.filter_congr; intro S _; simp
    simp only [subPoly]
    by_cases hd0 : delta = 0
    · subst hd0
      simp only [↓reduceIte, zipAdd_getD, hshift_getD, hsimp_od]
      constructor
      · rw [hfilt_cons 0 s, (ih s).1]
        congr 1
        by_cases hle : k + 1 ≤ s
        · simp only [hle, ↓reduceIte]
          rw [(ih (s - (k + 1))).2, hsimp_od]
          congr 1; apply List.filter_congr; intro S _
          have h2 : S.length % 2 = 0 ∨ S.length % 2 = 1 := by omega
          rcases h2 with h | h
          · simp [h, show (S.length + 1) % 2 = 1 by omega]
          · simp only [h, show (S.length + 1) % 2 = 0 by omega, Nat.sub_zero,
              show (S.length + 2) / 2 = (S.length + 1) / 2 by omega,
              decide_eq_true rfl, decide_eq_true trivial, Bool.true_and, decide_eq_decide]
            constructor <;> intro _ <;> omega
        · simp only [hle, ↓reduceIte]; symm
          have hemp : (subsetsOfRange k).filter (fun S =>
              decide ((S.length + 1) % 2 = 0) && decide (k + 1 + S.sum + (S.length + 2 - 0) / 2 = s)) = [] := by
            apply eq_nil_of_forall_not_mem; intro S hS
            rw [List.mem_filter] at hS; simp at hS; omega
          rw [hemp]; rfl
      · rw [hfilt_cons 1 s, (ih s).2, hsimp_od]
        congr 1
        by_cases hle : k + 2 ≤ s
        · simp only [hle, ↓reduceIte]
          rw [(ih (s - (k + 2))).1]
          congr 1; apply List.filter_congr; intro S _
          have h2 : S.length % 2 = 0 ∨ S.length % 2 = 1 := by omega
          rcases h2 with h | h
          · simp only [h, show (S.length + 1) % 2 = 1 by omega, Nat.sub_zero,
              show (S.length + 2) / 2 = (S.length + 1) / 2 + 1 by omega,
              decide_eq_true rfl, decide_eq_true trivial, Bool.true_and, decide_eq_decide]
            constructor <;> intro _ <;> omega
          · simp [h, show (S.length + 1) % 2 = 0 by omega]
        · simp only [hle, ↓reduceIte]; symm
          have hemp : (subsetsOfRange k).filter (fun S =>
              decide ((S.length + 1) % 2 = 1) && decide (k + 1 + S.sum + (S.length + 2 - 0) / 2 = s)) = [] := by
            apply eq_nil_of_forall_not_mem; intro S hS
            rw [List.mem_filter] at hS; simp at hS; omega
          rw [hemp]; rfl
    · have hd1 : delta = 1 := by omega
      subst hd1
      simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, zipAdd_getD, hshift_getD, hsimp_od]
      constructor
      · rw [hfilt_cons 0 s, (ih s).1]
        congr 1
        by_cases hle : k + 2 ≤ s
        · simp only [hle, ↓reduceIte]
          rw [(ih (s - (k + 2))).2, hsimp_od]
          congr 1; apply List.filter_congr; intro S _
          have h2 : S.length % 2 = 0 ∨ S.length % 2 = 1 := by omega
          rcases h2 with h | h
          · simp [h, show (S.length + 1) % 2 = 1 by omega]
          · simp only [h, show (S.length + 1) % 2 = 0 by omega,
              show (S.length + 2 - 1) / 2 = (S.length + 1 - 1) / 2 + 1 by omega,
              decide_eq_true rfl, decide_eq_true trivial, Bool.true_and, decide_eq_decide]
            constructor <;> intro _ <;> omega
        · simp only [hle, ↓reduceIte]; symm
          have hemp : (subsetsOfRange k).filter (fun S =>
              decide ((S.length + 1) % 2 = 0) && decide (k + 1 + S.sum + (S.length + 2 - 1) / 2 = s)) = [] := by
            apply eq_nil_of_forall_not_mem; intro S hS
            rw [List.mem_filter] at hS; simp at hS
            have : 1 ≤ S.length := by omega
            omega
          rw [hemp]; rfl
      · rw [hfilt_cons 1 s, (ih s).2, hsimp_od]
        congr 1
        by_cases hle : k + 1 ≤ s
        · simp only [hle, ↓reduceIte]
          rw [(ih (s - (k + 1))).1]
          congr 1; apply List.filter_congr; intro S _
          have h2 : S.length % 2 = 0 ∨ S.length % 2 = 1 := by omega
          rcases h2 with h | h
          · simp only [h, show (S.length + 1) % 2 = 1 by omega,
              show (S.length + 2 - 1) / 2 = (S.length + 1 - 1) / 2 by omega,
              decide_eq_true rfl, decide_eq_true trivial, Bool.true_and, decide_eq_decide]
            constructor <;> intro _ <;> omega
          · simp [h, show (S.length + 1) % 2 = 0 by omega]
        · simp only [hle, ↓reduceIte]; symm
          have hemp : (subsetsOfRange k).filter (fun S =>
              decide ((S.length + 1) % 2 = 1) && decide (k + 1 + S.sum + (S.length + 2 - 1) / 2 = s)) = [] := by
            apply eq_nil_of_forall_not_mem; intro S hS
            rw [List.mem_filter] at hS; simp at hS; omega
          rw [hemp]; rfl

theorem subPoly_len_ge (delta k : Nat) (hd : delta ≤ 1) (S : List Nat) (hS : S ∈ subsetsOfRange k) :
    (S.length % 2 = 0 → S.sum + (S.length + 1 - delta) / 2 < (subPoly delta k).1.length) ∧
    (S.length % 2 = 1 → S.sum + (S.length + 1 - delta) / 2 < (subPoly delta k).2.length) := by
  have hlen_za : ∀ xs ys : List Nat, (zipAdd xs ys).length = max xs.length ys.length := by
    intro xs; induction xs with
    | nil => intro ys; simp [zipAdd]
    | cons _ _ ihx => intro ys; cases ys with | nil => simp [zipAdd] | cons _ _ => simp [zipAdd, ihx]; omega
  induction k generalizing S with
  | zero =>
    simp only [subsetsOfRange, List.mem_singleton] at hS; subst hS
    simp only [subPoly, List.length_nil, List.sum_nil, List.length_singleton, Nat.zero_mod]
    exact ⟨fun _ => by omega, fun h => by omega⟩
  | succ k ih =>
    unfold subsetsOfRange at hS
    simp only [subPoly]
    cases List.mem_append.mp hS with
    | inl hSk =>
      have ⟨h0, h1⟩ := ih S hSk
      by_cases hd0 : delta = 0
      · subst hd0
        simp only [↓reduceIte, hlen_za]
        exact ⟨fun he => Nat.lt_of_lt_of_le (h0 he) (Nat.le_max_left _ _),
               fun ho => Nat.lt_of_lt_of_le (h1 ho) (Nat.le_max_left _ _)⟩
      · simp only [hd0, ↓reduceIte, hlen_za]
        exact ⟨fun he => Nat.lt_of_lt_of_le (h0 he) (Nat.le_max_left _ _),
               fun ho => Nat.lt_of_lt_of_le (h1 ho) (Nat.le_max_left _ _)⟩
    | inr hmap =>
      rw [List.mem_map] at hmap; rcases hmap with ⟨S', hS', rfl⟩
      have ⟨h0, h1⟩ := ih S' hS'
      simp only [List.length_cons, List.sum_cons]
      by_cases hd0 : delta = 0
      · subst hd0
        simp only [↓reduceIte, hlen_za, polyShift, List.length_append, List.length_replicate]
        constructor
        · intro he
          have ho' := h1 (by omega)
          have hle := Nat.le_max_right (subPoly 0 k).1.length (k + 1 + (subPoly 0 k).2.length)
          omega
        · intro ho
          have he' := h0 (by omega)
          have hle := Nat.le_max_right (subPoly 0 k).2.length (k + 2 + (subPoly 0 k).1.length)
          omega
      · have hd1 : delta = 1 := by omega
        subst hd1
        simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, hlen_za, polyShift, List.length_append, List.length_replicate]
        constructor
        · intro he
          have ho' := h1 (by omega)
          have hle := Nat.le_max_right (subPoly 1 k).1.length (k + 2 + (subPoly 1 k).2.length)
          omega
        · intro ho
          have he' := h0 (by omega)
          have hle := Nat.le_max_right (subPoly 1 k).2.length (k + 1 + (subPoly 1 k).1.length)
          omega

/-- Exact count of partitions in `Q_od^eu,(A)(2m + delta)` with `c_1 = j` (`1 ≤ j`). -/
def Q_layer (j delta m : Nat) : Nat :=
  ((allPartitions (2 * m + delta)).filter (fun l =>
    isQodEuABool l && decide (((l.filter (· % 2 == 1)).headD 0 - 1) / 2 = j))).length

/-- Exact head count `Q_head K delta m` = sum over `1 ≤ j ≤ K` of `Q_layer j delta m`. -/
def Q_head (K delta m : Nat) : Nat :=
  ((allPartitions (2 * m + delta)).filter (fun l =>
    isQodEuABool l && decide (((l.filter (· % 2 == 1)).headD 0 - 1) / 2 ≤ K))).length

theorem Q_layer_eq_evalConv (j delta m : Nat) (hj : 1 ≤ j) (hd : delta ≤ 1) :
    Q_layer j delta m =
    evalConv (polyShift j (if delta = 0 then (subPoly delta (j - 1)).2 else (subPoly delta (j - 1)).1))
      (p_ge (j + 1)) m := by
  let wantOdd : Bool := decide (delta = 0)
  let subs := (subsetsOfRange (j - 1)).filter (fun S => decide (S.length % 2 = 1) == wantOdd)
  let sigmaOf : List Nat → Nat := fun S => j + S.sum + (S.length + 1 - delta) / 2
  let target := subs.flatMap (fun S =>
    if sigmaOf S ≤ m then
      ((allPartitions (m - sigmaOf S)).filter (fun d => d.all (· ≥ j + 1))).map (S, ·)
    else [])
  have hQ_eq_target : Q_layer j delta m = target.length := by
    let Qj := (allPartitions (2 * m + delta)).filter (fun l =>
      isQodEuABool l && decide (((l.filter (· % 2 == 1)).headD 0 - 1) / 2 = j))
    let enc : List Nat → List Nat × List Nat := fun l =>
      (((l.filter (· % 2 == 1)).tail).map (fun o => (o - 1) / 2),
       (l.filter (· % 2 == 0)).map (fun e => e / 2))
    let dec : List Nat × List Nat → List Nat := fun (S, ds) =>
      sortDesc (ds.map (fun d => 2 * d) ++ (j :: S).map (fun c => 2 * c + 1))
    apply Nat.le_antisymm
    · apply length_le_of_inj enc ((allPartitions_nodup _).filter _)
      · intro l hl
        rw [List.mem_filter] at hl
        have hP := (mem_allPartitions_iff _ l).mp hl.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
        have ⟨hlQ, hc1⟩ := hl.2
        simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hlQ
        rcases hlQ with ⟨hall2, hodds_ne, hodds_ni, hodds_dist, hord⟩
        let odds := l.filter (· % 2 == 1); let evens := l.filter (· % 2 == 0)
        have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by simpa using (List.mem_filter.mp hx).2
        have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
        have hodds_ge3 : ∀ x ∈ odds, 3 ≤ x := fun x hx => by
          have := hall2 x (List.mem_filter.mp hx).1; have := hodds_odd x hx; omega
        have hodds_gt := strictDesc_of_pairwise_nodup odds ((isNonInc_iff_pairwise odds).mp hodds_ni)
          (List.all_eq_true.mpr hodds_dist)
        have hodds_nonnil : odds ≠ [] := by
          intro h; change odds.isEmpty = false at hodds_ne; rw [h] at hodds_ne; cases hodds_ne
        let cs := odds.map (fun o => (o - 1) / 2); let ds := evens.map (fun e => e / 2)
        have hcs_gt : cs.Pairwise (· > ·) := by
          rw [List.pairwise_map]
          exact hodds_gt.imp_of_mem (fun {o1 o2} h1 h2 hgt => by have := hodds_odd o1 h1; have := hodds_odd o2 h2; omega)
        have hcs_eq : cs = j :: (enc l).1 := by
          cases ho : odds with
          | nil => exact absurd ho hodds_nonnil
          | cons o1 os =>
            have hc : (odds.headD 0 - 1) / 2 = j := hc1
            rw [ho, List.headD_cons] at hc
            show odds.map (fun o => (o - 1) / 2) = j :: (odds.tail).map (fun o => (o - 1) / 2)
            rw [ho]; simp [hc]
        have hs_pw : (enc l).1.Pairwise (· > ·) := by rw [hcs_eq] at hcs_gt; exact (List.pairwise_cons.mp hcs_gt).2
        have hs_b : ∀ x ∈ (enc l).1, 1 ≤ x ∧ x ≤ j - 1 := fun x hx => by
          have hhead : x < j := by rw [hcs_eq] at hcs_gt; exact (List.pairwise_cons.mp hcs_gt).1 x hx
          have hm : x ∈ cs := by rw [hcs_eq]; exact List.mem_cons_of_mem j hx
          rw [List.mem_map] at hm; rcases hm with ⟨o, ho, rfl⟩; have := hodds_ge3 o ho; omega
        have hsum_split : evens.sum + odds.sum = 2 * m + delta := by
          have := perm_sum_eq (perm_filter_even_odd l); rw [sum_append] at this; exact this.symm.trans hP.1
        have h1 := sum_odd_half odds hodds_odd; have h2 := sum_even_half evens hevens_even
        have hcs_len_eq : odds.length = (enc l).1.length + 1 := by
          have : cs.length = (enc l).1.length + 1 := by rw [hcs_eq]; rfl
          simpa [cs] using this
        have hcs_sum_eq : (odds.map (fun o => (o - 1) / 2)).sum = j + (enc l).1.sum := by
          show cs.sum = _; rw [hcs_eq]; simp
        have hpar_od : odds.length % 2 = delta := by omega
        have hpar_L : ((enc l).1.length + 1) % 2 = delta := by rw [← hcs_len_eq]; exact hpar_od
        have hwant : decide ((enc l).1.length % 2 = 1) = wantOdd := by
          show decide ((enc l).1.length % 2 = 1) = decide (delta = 0)
          generalize (enc l).1.length = L at hpar_L ⊢
          by_cases h0 : delta = 0
          · subst h0
            have hL1 : L % 2 = 1 := by omega
            rw [hL1]; rfl
          · have h1' : delta = 1 := by omega
            subst h1'
            have hL0 : L % 2 = 0 := by omega
            rw [hL0]; rfl
        have hdiv_enc : 2 * (((enc l).1.length + 1 - delta) / 2) = (enc l).1.length + 1 - delta := by
          generalize (enc l).1.length = L at hpar_L ⊢
          by_cases h0 : delta = 0
          · subst h0; omega
          · have h1' : delta = 1 := by omega
            subst h1'; omega
        have h2sig : 2 * (j + (enc l).1.sum + ((enc l).1.length + 1 - delta) / 2) +
            2 * (evens.map (fun e => e / 2)).sum = 2 * m := by
          rw [Nat.mul_add, hdiv_enc]
          have hB : 2 * (j + (enc l).1.sum) + ((enc l).1.length + 1) = odds.sum := by
            rw [← hcs_sum_eq, ← hcs_len_eq]; exact h1
          have hC : 2 * (evens.map (fun e => e / 2)).sum + odds.sum = 2 * m + delta := by
            rw [h2]; exact hsum_split
          omega
        have hsig_le : sigmaOf (enc l).1 ≤ m := by
          change j + (enc l).1.sum + ((enc l).1.length + 1 - delta) / 2 ≤ m; omega
        have hds_sum : ds.sum = m - sigmaOf (enc l).1 := by
          change (evens.map (fun e => e / 2)).sum = m - (j + (enc l).1.sum + ((enc l).1.length + 1 - delta) / 2); omega
        have hds_ge : ∀ d ∈ ds, j + 1 ≤ d := fun d hd' => by
          rw [List.mem_map] at hd'; rcases hd' with ⟨e, he, rfl⟩
          have ho1_mem : odds.headD 0 ∈ odds := by cases ho : odds with | nil => exact absurd ho hodds_nonnil | cons _ _ => simp
          have hc1_o : (odds.headD 0 - 1) / 2 = j := hc1
          have := hord _ ho1_mem e he; have := hodds_odd _ ho1_mem; have := hevens_even e he; omega
        simp only [target, List.mem_flatMap]
        refine ⟨(enc l).1, List.mem_filter.mpr ⟨(subsetsOfRange_spec (j - 1)).2.2 _ hs_pw hs_b, by simp only [hwant, beq_self_eq_true]⟩, ?_⟩
        simp only [hsig_le, ↓reduceIte, List.mem_map, List.mem_filter]
        exact ⟨ds, ⟨(mem_allPartitions_iff _ ds).mpr ⟨hds_sum, fun d hd' => by have := hds_ge d hd'; omega,
          by rw [List.pairwise_map]; exact (hP.2.2.filter _).imp (fun h => by omega)⟩,
          List.all_eq_true.mpr (fun d hd' => by simpa using hds_ge d hd')⟩, rfl⟩
      · intro l1 h1 l2 h2 heq
        have hrec : ∀ l ∈ Qj, dec (enc l) = l := fun l hl => by
          rw [List.mem_filter] at hl
          have hP := (mem_allPartitions_iff _ l).mp hl.1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
          have ⟨hlQ, hc1⟩ := hl.2
          simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hlQ
          let odds := l.filter (· % 2 == 1); let evens := l.filter (· % 2 == 0)
          have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by simpa using (List.mem_filter.mp hx).2
          have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
          have hodds_nonnil : odds ≠ [] := by
            intro h; have hne : odds.isEmpty = false := hlQ.2.1; rw [h] at hne; cases hne
          have hcs_eq : odds.map (fun o => (o - 1) / 2) = j :: (enc l).1 := by
            cases ho : odds with | nil => exact absurd ho hodds_nonnil | cons o1 os =>
              have hc : (odds.headD 0 - 1) / 2 = j := hc1
              rw [ho, List.headD_cons] at hc
              have htail : (l.filter (· % 2 == 1)).tail = os := by change odds.tail = os; rw [ho]; rfl
              change (o1 :: os).map (fun o => (o - 1) / 2) = j :: (l.filter (· % 2 == 1)).tail.map (fun o => (o - 1) / 2)
              rw [htail, List.map_cons, hc]
          have hback : (enc l).2.map (fun d => 2 * d) ++ (j :: (enc l).1).map (fun c => 2 * c + 1) = evens ++ odds := by
            congr 1
            · simp only [enc, List.map_map]
              have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 0) → xs.map ((fun d => 2 * d) ∘ fun e => e / 2) = xs := by
                intro xs hx; induction xs with | nil => rfl | cons a t ih =>
                  have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
              exact aux evens hevens_even
            · rw [← hcs_eq]; simp only [List.map_map]
              have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) → xs.map ((fun c => 2 * c + 1) ∘ fun o => (o - 1) / 2) = xs := by
                intro xs hx; induction xs with | nil => rfl | cons a t ih =>
                  have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
              exact aux odds hodds_odd
          dsimp only [dec]; rw [hback]
          exact sortDesc_eq_of_perm_pairwise ((sortDesc_perm _).trans (perm_filter_even_odd l).symm)
            (sortDesc_pairwise _) hP.2.2
        have h1' := hrec l1 h1; have h2' := hrec l2 h2
        rw [← h1', ← h2', heq]
    · have ht_nodup : target.Nodup := by
        have aux : ∀ xs : List (List Nat), xs.Nodup →
            (xs.flatMap (fun S => if sigmaOf S ≤ m then
              ((allPartitions (m - sigmaOf S)).filter (fun d => d.all (· ≥ j + 1))).map (S, ·)
              else [])).Nodup := by
          intro xs hnd; induction xs with
          | nil => simp
          | cons S xs ih =>
            have ⟨hnot, hxsnd⟩ := List.nodup_cons.mp hnd
            simp only [List.flatMap_cons]; rw [nodup_append_iff]
            refine ⟨?_, ih hxsnd, fun pr h1 h2 => by
              have hS : pr.1 = S := by
                by_cases hs : sigmaOf S ≤ m
                · simp only [hs, ↓reduceIte, List.mem_map] at h1; rcases h1 with ⟨_, _, rfl⟩; rfl
                · simp [hs] at h1
              rw [List.mem_flatMap] at h2; rcases h2 with ⟨S', hS', h2'⟩
              have hS'eq : pr.1 = S' := by
                by_cases hs : sigmaOf S' ≤ m
                · simp only [hs, ↓reduceIte, List.mem_map] at h2'; rcases h2' with ⟨_, _, rfl⟩; rfl
                · simp [hs] at h2'
              exact hnot (by rw [← hS, hS'eq]; exact hS')⟩
            by_cases hs : sigmaOf S ≤ m
            · simp only [hs, ↓reduceIte]
              exact nodup_map_of_inj ((allPartitions_nodup _).filter _) (fun _ _ h => (Prod.mk.inj h).2)
            · simp [hs]
        exact aux subs ((subsetsOfRange_spec (j - 1)).2.1.filter _)
      apply length_le_of_inj dec ht_nodup
      · intro ⟨S, ds⟩ hmem
        simp only [target, List.mem_flatMap] at hmem
        rcases hmem with ⟨S', hS', hm2⟩
        by_cases hsig : sigmaOf S' ≤ m
        · simp only [hsig, ↓reduceIte, List.mem_map, List.mem_filter] at hm2
          rcases hm2 with ⟨ds', ⟨hdsP', hdsge'⟩, heq⟩
          rw [(Prod.mk.inj heq).1] at hS' hsig hdsP'
          rw [(Prod.mk.inj heq).2] at hdsP' hdsge'
          have hPds := (mem_allPartitions_iff _ ds).mp hdsP'
          have hds_ge : ∀ d ∈ ds, j + 1 ≤ d := fun d hd' => by simpa using (List.all_eq_true.mp hdsge') d hd'
          have ⟨hS_gt, hS_b⟩ := (subsetsOfRange_spec (j - 1)).1 S (List.mem_filter.mp hS').1
          have hS_par : decide (S.length % 2 = 1) = wantOdd := by simpa using (List.mem_filter.mp hS').2
          let ev := ds.map (fun d => 2 * d)
          let od := (j :: S).map (fun c => 2 * c + 1)
          have hpw_raw : (ev ++ od).Pairwise (· ≥ ·) := by
            rw [List.pairwise_append]
            refine ⟨by rw [List.pairwise_map]; exact hPds.2.2.imp (fun h => by omega),
              by rw [List.pairwise_map]; exact (List.Pairwise.cons (fun x hx => by have := hS_b x hx; omega) hS_gt).imp (fun h => by omega),
              fun e he o ho => by
                rw [List.mem_map] at he ho; rcases he with ⟨d, hd', rfl⟩; rcases ho with ⟨c, hc, rfl⟩
                have := hds_ge d hd'
                cases List.mem_cons.mp hc with
                | inl h => subst h; omega
                | inr h => have := hS_b c h; omega⟩
          have hdec_eq : dec (S, ds) = ev ++ od :=
            sortDesc_eq_of_perm_pairwise (sortDesc_perm _) (sortDesc_pairwise _) hpw_raw
          have hfev : (ev ++ od).filter (· % 2 == 0) = ev := by
            rw [List.filter_append, filter_eq_of_all (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨d, _, rfl⟩; simp),
                filter_eq_nil_of_all_false (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨c, _, rfl⟩; simp; omega),
                List.append_nil]
          have hfod : (ev ++ od).filter (· % 2 == 1) = od := by
            rw [List.filter_append, filter_eq_nil_of_all_false (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨d, _, rfl⟩; simp),
                filter_eq_of_all (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨c, _, rfl⟩; simp; omega),
                List.nil_append]
          have hsum_ev : ev.sum = 2 * ds.sum := by
            have aux : ∀ xs : List Nat, (xs.map (fun d => 2 * d)).sum = 2 * xs.sum := by
              intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
            exact aux ds
          have hsum_od : od.sum = 2 * (j + S.sum) + (S.length + 1) := by
            have aux : ∀ xs : List Nat, (xs.map (fun c => 2 * c + 1)).sum = 2 * xs.sum + xs.length := by
              intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
            simpa [od] using aux (j :: S)
          have hpar_eq : (S.length + 1) % 2 = delta := by
            by_cases h0 : delta = 0 <;> simp [wantOdd, h0] at hS_par <;> omega
          have hdiv_S : 2 * ((S.length + 1 - delta) / 2) = S.length + 1 - delta := by
            by_cases h0 : delta = 0
            · subst h0; omega
            · have h1' : delta = 1 := by omega
              subst h1'; omega
          have hsum_all : (ev ++ od).sum = 2 * m + delta := by
            rw [sum_append, hsum_ev, hsum_od, hPds.1]; unfold sigmaOf at hsig ⊢; omega
          have hpos_all : ∀ x ∈ ev ++ od, 0 < x := fun x hx => by
            cases List.mem_append.mp hx with
            | inl h => rw [List.mem_map] at h; rcases h with ⟨d, hd', rfl⟩; have := hds_ge d hd'; omega
            | inr h => rw [List.mem_map] at h; rcases h with ⟨_, _, rfl⟩; omega
          rw [hdec_eq, List.mem_filter]
          refine ⟨(mem_allPartitions_iff _ _).mpr ⟨hsum_all, hpos_all, hpw_raw⟩, (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩⟩
          · simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
              Bool.not_eq_true', List.isEmpty_iff_length_eq_zero, hfod, hfev]
            have hod_gt : od.Pairwise (· > ·) := by
              simp only [od]; rw [List.pairwise_map]
              exact (List.Pairwise.cons (fun x hx => by have := hS_b x hx; omega) hS_gt).imp (fun h => by omega)
            refine ⟨fun x hx => ?_, by simp [od], (isNonInc_iff_pairwise od).mpr (hod_gt.imp Nat.le_of_lt),
              fun a ha => by simp [nodup_count_eq_one_of_mem (hod_gt.imp (fun h => by omega)) ha],
              fun o ho e he => ?_⟩
            · cases List.mem_append.mp hx with
              | inl h => rw [List.mem_map] at h; rcases h with ⟨d, hd', rfl⟩; have := hds_ge d hd'; omega
              | inr h =>
                simp only [od] at h; rw [List.mem_map] at h; rcases h with ⟨c, hc, rfl⟩
                cases List.mem_cons.mp hc with
                | inl h' => subst h'; omega
                | inr h' => have := hS_b c h'; omega
            · simp only [od, ev] at ho he
              rw [List.mem_map] at ho he; rcases ho with ⟨c, hc, rfl⟩; rcases he with ⟨d, hd', rfl⟩
              have := hds_ge d hd'
              cases List.mem_cons.mp hc with
              | inl h' => subst h'; omega
              | inr h' => have := hS_b c h'; omega
          · rw [hfod]; simp only [od, List.map_cons, List.headD_cons, decide_eq_true_eq]; omega
        · simp [hsig] at hm2
      · intro ⟨S1, ds1⟩ h1 ⟨S2, ds2⟩ h2 heq
        have hback : ∀ S ds, (S, ds) ∈ target → enc (dec (S, ds)) = (S, ds) := by
          intro S ds hm
          simp only [target, List.mem_flatMap] at hm; rcases hm with ⟨S', hS', hm2⟩
          by_cases hsig : sigmaOf S' ≤ m
          · simp only [hsig, ↓reduceIte, List.mem_map, List.mem_filter] at hm2
            rcases hm2 with ⟨ds', ⟨hdsP', hdsge'⟩, heq'⟩
            rw [(Prod.mk.inj heq').1] at hS' hsig hdsP'
            rw [(Prod.mk.inj heq').2] at hdsP' hdsge'
            have hPds := (mem_allPartitions_iff _ ds).mp hdsP'
            have hds_ge : ∀ d ∈ ds, j + 1 ≤ d := fun d hd' => by simpa using (List.all_eq_true.mp hdsge') d hd'
            have ⟨hS_gt, hS_b⟩ := (subsetsOfRange_spec (j - 1)).1 S (List.mem_filter.mp hS').1
            let ev := ds.map (fun d => 2 * d)
            let od := (j :: S).map (fun c => 2 * c + 1)
            have hpw_raw : (ev ++ od).Pairwise (· ≥ ·) := by
              rw [List.pairwise_append]
              refine ⟨by rw [List.pairwise_map]; exact hPds.2.2.imp (fun h => by omega),
                by rw [List.pairwise_map]; exact (List.Pairwise.cons (fun x hx => by have := hS_b x hx; omega) hS_gt).imp (fun h => by omega),
                fun e he o ho => by
                  rw [List.mem_map] at he ho; rcases he with ⟨d, hd', rfl⟩; rcases ho with ⟨c, hc, rfl⟩
                  have := hds_ge d hd'
                  cases List.mem_cons.mp hc with
                  | inl h => subst h; omega
                  | inr h => have := hS_b c h; omega⟩
            have hdec_eq : dec (S, ds) = ev ++ od :=
              sortDesc_eq_of_perm_pairwise (sortDesc_perm _) (sortDesc_pairwise _) hpw_raw
            have hfev : (ev ++ od).filter (· % 2 == 0) = ev := by
              rw [List.filter_append, filter_eq_of_all (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨d, _, rfl⟩; simp),
                  filter_eq_nil_of_all_false (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨c, _, rfl⟩; simp; omega),
                  List.append_nil]
            have hfod : (ev ++ od).filter (· % 2 == 1) = od := by
              rw [List.filter_append, filter_eq_nil_of_all_false (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨d, _, rfl⟩; simp),
                  filter_eq_of_all (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨c, _, rfl⟩; simp; omega),
                  List.nil_append]
            unfold enc; rw [hdec_eq, hfev, hfod]
            simp only [ev, od, List.map_cons, List.tail_cons, List.map_map]
            refine Prod.ext ?_ ?_
            · have aux : ∀ xs : List Nat, xs.map ((fun o => (o - 1) / 2) ∘ fun c => 2 * c + 1) = xs := by
                intro xs; induction xs with | nil => rfl | cons a t ih => simp [ih]
              exact aux S
            · have aux : ∀ xs : List Nat, xs.map ((fun e => e / 2) ∘ fun d => 2 * d) = xs := by
                intro xs; induction xs with | nil => rfl | cons a t ih => simp [ih]
              exact aux ds
          · simp [hsig] at hm2
        have := congrArg enc heq
        rwa [hback S1 ds1 h1, hback S2 ds2 h2] at this
  -- Relate `target.length` to `evalConv` via `subPoly_spec`:
  rw [hQ_eq_target, evalConv_polyShift]
  let act := if delta = 0 then (subPoly delta (j - 1)).2 else (subPoly delta (j - 1)).1
  have htarget_len : target.length =
      (subs.map (fun S => if sigmaOf S ≤ m then p_ge (j + 1) (m - sigmaOf S) else 0)).sum := by
    have aux : ∀ xs : List (List Nat),
        (xs.flatMap (fun S => if sigmaOf S ≤ m then
          ((allPartitions (m - sigmaOf S)).filter (fun d => d.all (· ≥ j + 1))).map (S, ·) else [])).length =
        (xs.map (fun S => if sigmaOf S ≤ m then p_ge (j + 1) (m - sigmaOf S) else 0)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons S xs ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
        by_cases h : sigmaOf S ≤ m <;> simp [h, p_ge]
    exact aux subs
  rw [htarget_len]
  by_cases hjm : j ≤ m
  · simp only [hjm, ↓reduceIte]
    unfold evalConv
    have hact_cnt : ∀ s : Nat, act.getD s 0 =
        (subs.filter (fun S => decide (S.sum + (S.length + 1 - delta) / 2 = s))).length := by
      intro s
      have hsp := subPoly_spec delta (j - 1) hd s
      by_cases h0 : delta = 0
      · subst h0; simp only [act, ↓reduceIte, hsp.2]
        simp only [subs, wantOdd, List.filter_filter]
        congr 1; apply List.filter_congr; intro S _
        have h2 : S.length % 2 = 0 ∨ S.length % 2 = 1 := by omega
        rcases h2 with h | h <;> simp [h, Bool.and_comm]
      · simp only [act, h0, ↓reduceIte, hsp.1]
        simp only [subs, wantOdd, List.filter_filter]
        congr 1; apply List.filter_congr; intro S _
        have h2 : S.length % 2 = 0 ∨ S.length % 2 = 1 := by omega
        rcases h2 with h | h <;> simp [h, h0, Bool.and_comm]
    have hall_lt : ∀ S ∈ subs, S.sum + (S.length + 1 - delta) / 2 < act.length := fun S hS => by
      have hsub := (List.mem_filter.mp hS).1
      have hpar : decide (S.length % 2 = 1) = wantOdd := by simpa using (List.mem_filter.mp hS).2
      by_cases h0 : delta = 0
      · subst h0
        have hlg := subPoly_len_ge 0 (j - 1) hd S hsub
        simp only [act, ↓reduceIte]
        have hod : S.length % 2 = 1 := by simp [wantOdd] at hpar; exact hpar
        exact hlg.2 hod
      · have hlg := subPoly_len_ge delta (j - 1) hd S hsub
        simp only [act, h0, ↓reduceIte]
        have hev : S.length % 2 = 0 := by simp [wantOdd, h0] at hpar; omega
        exact hlg.1 hev
    -- Regroup sum over `S ∈ subs` by `s = S.sum + (S.length + 1 - delta) / 2`:
    have hregroup : ∀ (L : Nat) (xs : List (List Nat)), (∀ S ∈ xs, S.sum + (S.length + 1 - delta) / 2 < L) →
        (xs.map (fun S => if sigmaOf S ≤ m then p_ge (j + 1) (m - sigmaOf S) else 0)).sum =
        ((List.range L).map (fun s =>
          if s ≤ m - j then (xs.filter (fun S => decide (S.sum + (S.length + 1 - delta) / 2 = s))).length *
            p_ge (j + 1) (m - j - s) else 0)).sum := by
      intro L xs; induction xs with
      | nil =>
        intro _; simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Nat.zero_mul]
        symm
        have hz : ∀ l : List Nat, (l.map (fun s => if s ≤ m - j then 0 else 0)).sum = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; simp
        exact hz (List.range L)
      | cons S xs ih =>
        intro hlt
        have hSlt := hlt S (by simp)
        have hrec := ih (fun x hx => hlt x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, hrec]
        let s0 := S.sum + (S.length + 1 - delta) / 2
        have hstep : ∀ l : List Nat, l.Nodup →
            (l.map (fun s => if s ≤ m - j then
              ((S :: xs).filter (fun T => decide (T.sum + (T.length + 1 - delta) / 2 = s))).length *
                p_ge (j + 1) (m - j - s) else 0)).sum =
            (if s0 ∈ l ∧ s0 ≤ m - j then p_ge (j + 1) (m - j - s0) else 0) +
            (l.map (fun s => if s ≤ m - j then
              (xs.filter (fun T => decide (T.sum + (T.length + 1 - delta) / 2 = s))).length *
                p_ge (j + 1) (m - j - s) else 0)).sum := by
          intro l hnd; induction l with
          | nil => simp
          | cons s ls ihs =>
            have ⟨hsnot, hlsnd⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.sum_cons, ihs hlsnd, List.map_cons, List.sum_cons, List.filter_cons]
            by_cases heq : s0 = s
            · subst heq
              have hnot2 : ¬(s0 ∈ ls ∧ s0 ≤ m - j) := fun h => hsnot h.1
              rw [if_neg hnot2, Nat.zero_add]
              by_cases hle : s0 ≤ m - j
              · have hdec : decide (S.sum + (S.length + 1 - delta) / 2 = s0) = true := decide_eq_true rfl
                rw [hdec]
                simp only [hle, ↓reduceIte, List.length_cons, Nat.succ_mul, List.mem_cons, true_or, and_self]; omega
              · simp only [s0, hle, ↓reduceIte, List.mem_cons, true_or, and_false, Nat.zero_add]
            · have hne : decide (s0 = s) = false := decide_eq_false heq
              have hne' : decide (S.sum + (S.length + 1 - delta) / 2 = s) = false := hne
              rw [hne']
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, heq, false_or]; omega
        rw [hstep (List.range L) (nodup_range' L)]
        have hmem : s0 ∈ List.range L := by rw [List.mem_range]; exact hSlt
        have hiff : sigmaOf S ≤ m ↔ s0 ≤ m - j := by unfold sigmaOf; omega
        have hsub : m - sigmaOf S = m - j - s0 := by unfold sigmaOf; omega
        by_cases hle : s0 ≤ m - j
        · simp [hmem, hle, hiff.mpr hle, hsub]
        · simp [hmem, hle, show ¬(sigmaOf S ≤ m) from fun h => hle (hiff.mp h)]
    rw [hregroup act.length subs hall_lt]
    congr 1; apply List.map_congr_left; intro s _
    rw [hact_cnt s]
  · simp only [hjm, ↓reduceIte]
    have hz : ∀ xs : List (List Nat),
        (xs.map (fun S => if sigmaOf S ≤ m then p_ge (j + 1) (m - sigmaOf S) else 0)).sum = 0 := by
      intro xs; induction xs with | nil => rfl | cons S _ ih =>
        have : ¬(sigmaOf S ≤ m) := by unfold sigmaOf; omega
        simp [this, ih]
    exact hz subs

def H_poly (K delta : Nat) : List Nat × List Nat :=
  (List.range K).foldl (fun acc i =>
    let j := i + 1
    let G := G_poly j
    let act := if delta = 0 then (subPoly delta i).2 else (subPoly delta i).1
    let sa := polyShift j act
    reduceSPoly (zipAdd acc.1 (convList sa G.1), zipAdd acc.2 (convList sa G.2))) ([], [])

theorem Q_head_eq_sum_layers (K delta m : Nat) :
    Q_head K delta m = ((List.range K).map (fun i => Q_layer (i + 1) delta m)).sum := by
  let Q := (allPartitions (2 * m + delta)).filter isQodEuABool
  let c1Of : List Nat → Nat := fun l => ((l.filter (· % 2 == 1)).headD 0 - 1) / 2
  have hc1_pos : ∀ l ∈ Q, 1 ≤ c1Of l := fun l hl => by
    have hlQ := (List.mem_filter.mp hl).2
    simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hlQ
    have hall2 := hlQ.1; have hne := hlQ.2.1
    cases ho : l.filter (· % 2 == 1) with
    | nil => simp [ho] at hne
    | cons o1 _ =>
      have hmem_o1 : o1 ∈ l.filter (· % 2 == 1) := by rw [ho]; exact List.mem_cons_self _ _
      have hge := hall2 o1 (List.mem_filter.mp hmem_o1).1
      have hod : o1 % 2 = 1 := beq_iff_eq.mp (List.mem_filter.mp hmem_o1).2
      simp only [c1Of, ho, List.headD_cons]; omega
  have hQ_eq : ∀ k, Q_head k delta m = (Q.filter (fun l => decide (c1Of l ≤ k))).length := fun k => by
    unfold Q_head; congr 1; simp only [Q, List.filter_filter]
    apply List.filter_congr; intro l _; exact Bool.and_comm _ _
  have hL_eq : ∀ j, Q_layer j delta m = (Q.filter (fun l => decide (c1Of l = j))).length := fun j => by
    unfold Q_layer; congr 1; simp only [Q, List.filter_filter]
    apply List.filter_congr; intro l _; exact Bool.and_comm _ _
  rw [hQ_eq]
  induction K with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    have hemp : Q.filter (fun l => decide (c1Of l ≤ 0)) = [] := by
      apply eq_nil_of_forall_not_mem; intro l hl
      rw [List.mem_filter] at hl
      have := hc1_pos l hl.1; simp at hl; omega
    rw [hemp]; rfl
  | succ K ih =>
    rw [List.range_succ, List.map_append, sum_append, List.map_singleton, sum_singleton, ← ih, hL_eq]
    have hpart := length_filter_add_not (fun l => decide (c1Of l = K + 1)) (Q.filter (fun l => decide (c1Of l ≤ K + 1)))
    have h1 : ((Q.filter (fun l => decide (c1Of l ≤ K + 1))).filter (fun l => decide (c1Of l = K + 1))).length =
        (Q.filter (fun l => decide (c1Of l = K + 1))).length := by
      congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _
      by_cases h : c1Of l = K + 1 <;> simp [h]
    have h2 : ((Q.filter (fun l => decide (c1Of l ≤ K + 1))).filter (fun l => !decide (c1Of l = K + 1))).length =
        (Q.filter (fun l => decide (c1Of l ≤ K))).length := by
      congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _
      by_cases h1' : c1Of l = K + 1 <;> by_cases h2' : c1Of l ≤ K <;>
        simp [h1', h2', show c1Of l ≤ K + 1 ↔ c1Of l ≤ K ∨ c1Of l = K + 1 by omega]
    omega

theorem Q_head_eq_sum_subPoly (K delta m : Nat) (hd : delta ≤ 1) :
    Q_head K delta m = ((List.range K).map (fun i =>
      evalConv (polyShift (i + 1) (if delta = 0 then (subPoly delta i).2 else (subPoly delta i).1))
        (p_ge (i + 2)) m)).sum := by
  rw [Q_head_eq_sum_layers]
  congr 1; apply List.map_congr_left; intro i _
  simpa using Q_layer_eq_evalConv (i + 1) delta m (by omega) hd

theorem H_poly_spec (K delta : Nat) (hd : delta ≤ 1) :
    Rep p (Q_head K delta) (H_poly K delta).1 (H_poly K delta).2 := by
  unfold H_poly
  induction K with
  | zero =>
    intro m; rw [Q_head_eq_sum_layers]; simp [evalConv]
  | succ K ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply Rep_reduce
    have hlayer : Rep p (Q_layer (K + 1) delta)
        (convList (polyShift (K + 1) (if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1)) (G_poly (K + 1)).1)
        (convList (polyShift (K + 1) (if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1)) (G_poly (K + 1)).2) := by
      intro m
      rw [Q_layer_eq_evalConv (K + 1) delta m (by omega) hd]
      exact Rep_conv _ (G_poly_spec (K + 1)) m
    intro m
    have hsum : Q_head (K + 1) delta m = Q_head K delta m + Q_layer (K + 1) delta m := by
      rw [Q_head_eq_sum_layers, Q_head_eq_sum_layers, List.range_succ, List.map_append, sum_append,
          List.map_singleton, sum_singleton]
    rw [hsum]
    exact Rep_add ih hlayer m

/-! ## Part 4: Head + Tail Split (`q_od_eu_head_tail` & `q_od_eu_eq_Q_head`) -/

theorem q_od_eu_head_tail (K delta m : Nat) (_hK : 1 ≤ K) (hd : delta ≤ 1) :
    q_od_eu_A (2 * m + delta) ≤
    Q_head K delta m +
    ((List.range (m + 1)).map (fun E =>
      if K + 1 ≤ m - E then p_ge (K + 2) E * q_odd1 (2 * (m - E) + delta) else 0)).sum := by
  let Q := (allPartitions (2 * m + delta)).filter isQodEuABool
  let c1Of : List Nat → Nat := fun l => ((l.filter (· % 2 == 1)).headD 0 - 1) / 2
  let Qhd := Q.filter (fun l => decide (c1Of l ≤ K))
  let Qtl := Q.filter (fun l => !decide (c1Of l ≤ K))
  have hsplit : Qhd.length + Qtl.length = Q.length := length_filter_add_not _ Q
  have hhd_eq : Qhd.length = Q_head K delta m := by
    unfold Q_head; congr 1; simp only [Qhd, Q, List.filter_filter]
    apply List.filter_congr; intro l _; exact Bool.and_comm _ _
  let dst := (List.range (m + 1)).flatMap (fun E =>
    if K + 1 ≤ m - E then
      listProd ((allPartitions E).filter (fun d => d.all (· ≥ K + 2))) (oddDistParts (2 * (m - E) + delta))
    else [])
  have hdst_len : dst.length = ((List.range (m + 1)).map (fun E =>
      if K + 1 ≤ m - E then p_ge (K + 2) E * q_odd1 (2 * (m - E) + delta) else 0)).sum := by
    have aux : ∀ xs : List Nat,
        (xs.flatMap (fun E => if K + 1 ≤ m - E then
          listProd ((allPartitions E).filter (fun d => d.all (· ≥ K + 2))) (oddDistParts (2 * (m - E) + delta))
          else [])).length =
        (xs.map (fun E => if K + 1 ≤ m - E then p_ge (K + 2) E * q_odd1 (2 * (m - E) + delta) else 0)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons E xs ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
        by_cases h : K + 1 ≤ m - E
        · simp [h, length_listProd, p_ge, q_odd1]
        · simp [h]
    exact aux (List.range (m + 1))
  have htl_le : Qtl.length ≤ dst.length := by
    let enc : List Nat → List Nat × List Nat := fun l =>
      ((l.filter (· % 2 == 0)).map (· / 2), l.filter (· % 2 == 1))
    apply length_le_of_inj enc (((allPartitions_nodup _).filter _).filter _)
    · intro l hl
      rw [List.mem_filter, List.mem_filter] at hl
      have hP := (mem_allPartitions_iff _ l).mp hl.1.1
      have hlQ := hl.1.2
      have hgtK : K + 1 ≤ c1Of l := by simp at hl; omega
      simp only [isQodEuABool, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', List.isEmpty_iff_length_eq_zero] at hlQ
      rcases hlQ with ⟨_, hodds_ne, hodds_ni, hodds_dist, hord⟩
      let evens := l.filter (· % 2 == 0); let odds := l.filter (· % 2 == 1)
      let ds := evens.map (· / 2)
      let E := ds.sum
      have hodds_odd : ∀ x ∈ odds, x % 2 = 1 := fun x hx => by simpa using (List.mem_filter.mp hx).2
      have hevens_even : ∀ x ∈ evens, x % 2 = 0 := fun x hx => by simpa using (List.mem_filter.mp hx).2
      have hodds_nonnil : odds ≠ [] := by
        intro h; change odds.isEmpty = false at hodds_ne; rw [h] at hodds_ne; cases hodds_ne
      have hsum_split : evens.sum + odds.sum = 2 * m + delta := by
        have := perm_sum_eq (perm_filter_even_odd l); rw [sum_append] at this; exact this.symm.trans hP.1
      have h2E : 2 * E = evens.sum := sum_even_half evens hevens_even
      have hho_mem : odds.headD 0 ∈ odds := by cases ho : odds with | nil => exact absurd ho hodds_nonnil | cons _ _ => simp
      have hho_ge : 2 * (K + 1) + 1 ≤ odds.headD 0 := by
        have := hodds_odd _ hho_mem
        change K + 1 ≤ (odds.headD 0 - 1) / 2 at hgtK; omega
      have hodds_ge : 2 * (K + 1) + 1 ≤ odds.sum := Nat.le_trans hho_ge (le_sum_of_mem hho_mem)
      have hE_le : E ≤ m := by omega
      have hmE_ge : K + 1 ≤ m - E := by omega
      have hodds_sum : odds.sum = 2 * (m - E) + delta := by omega
      have hds_ge : ∀ d ∈ ds, K + 2 ≤ d := fun d hd' => by
        rw [List.mem_map] at hd'; rcases hd' with ⟨e, he, rfl⟩
        have := hord _ hho_mem e he; have := hevens_even e he; omega
      have hodds_gt := strictDesc_of_pairwise_nodup odds ((isNonInc_iff_pairwise odds).mp hodds_ni)
        (List.all_eq_true.mpr hodds_dist)
      simp only [dst, List.mem_flatMap, List.mem_range]
      refine ⟨E, by omega, ?_⟩
      simp only [hmE_ge, ↓reduceIte]
      rw [mem_listProd, List.mem_filter, mem_allPartitions_iff, mem_oddDistParts_iff]
      exact ⟨⟨⟨rfl, fun d hd' => by have := hds_ge d hd'; omega,
        by rw [List.pairwise_map]; exact (hP.2.2.filter _).imp (fun h => by omega)⟩,
        List.all_eq_true.mpr (fun d hd' => by simpa using hds_ge d hd')⟩,
        ⟨hodds_sum, hodds_odd, hodds_gt⟩⟩
    · intro l1 h1 l2 h2 heq
      have ⟨hds_eq, hod_eq⟩ := Prod.mk.inj heq
      have hP1 := (mem_allPartitions_iff _ l1).mp (List.mem_filter.mp (List.mem_filter.mp h1).1).1
      have hP2 := (mem_allPartitions_iff _ l2).mp (List.mem_filter.mp (List.mem_filter.mp h2).1).1
      have hback : ∀ l : List Nat, ((l.filter (· % 2 == 0)).map (· / 2)).map (2 * ·) = l.filter (· % 2 == 0) := fun l => by
        rw [List.map_map]
        have aux : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 0) → xs.map ((2 * ·) ∘ (· / 2)) = xs := by
          intro xs hx; induction xs with | nil => rfl | cons a t ih =>
            have := hx a (by simp); simp [ih (fun y hy => hx y (by simp [hy]))]; omega
        exact aux _ (fun x hx => by simpa using (List.mem_filter.mp hx).2)
      have hev_eq : l1.filter (· % 2 == 0) = l2.filter (· % 2 == 0) := by
        rw [← hback l1, ← hback l2]; exact congrArg (List.map (2 * ·)) hds_eq
      exact sortDesc_eq_of_perm_pairwise
        ((perm_filter_even_odd l1).trans (by rw [hev_eq, hod_eq]; exact (perm_filter_even_odd l2).symm))
        hP1.2.2 hP2.2.2
  show Q.length ≤ _
  omega

theorem q_od_eu_eq_Q_head (K delta m : Nat) (hd : delta ≤ 1) (hm : m ≤ K) :
    q_od_eu_A (2 * m + delta) = Q_head K delta m := by
  unfold q_od_eu_A Q_head
  congr 1; symm
  apply List.filter_congr; intro l hl
  have hP := (mem_allPartitions_iff (2 * m + delta) l).mp hl
  by_cases hQ : isQodEuABool l = true
  · simp only [hQ, Bool.true_and]
    have hle : ((l.filter (· % 2 == 1)).headD 0 - 1) / 2 ≤ K := by
      cases ho : l.filter (· % 2 == 1) with
      | nil => simp
      | cons o1 _ =>
        have hmem : o1 ∈ l := (List.mem_filter.mp (by rw [ho]; exact List.mem_cons_self _ _)).1
        have hsum := hP.1
        have := le_sum_of_mem hmem
        simp only [List.headD_cons]; omega
    rw [decide_eq_true hle]
  · simp [hQ]

end PartitionParity
