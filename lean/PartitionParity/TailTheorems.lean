/-
  Tail Theorems (Theorem 1.1 for m ≥ 2000 and Theorem 1.2 for m ≥ 2400):
  Combines Decomp, Lemma 1, Lemma 2, Lemma 3, and Prop 1 with fast kernel-checked
  exact List DP tables and per-term scaled rational caps (zero native_decide, zero sorry!).

  Pure Lean 4.14.0 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Transfer
import PartitionParity.Prop1
import PartitionParity.Lemma1
import PartitionParity.Lemma2
import PartitionParity.Lemma3
import PartitionParity.Decomp

namespace PartitionParity

/-! ## Elementary Cancellation Helper -/

theorem le_of_mul_le_mul_right' {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hgt =>
    have h1 : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c hgt
    rw [Nat.succ_mul] at h1
    omega

/-! ## Fast Kernel-Checked Reversed-Accumulator Coin DP (Zero `Array`, Zero `native_decide`) -/

/-- One coin-addition pass with positive weight `w`: `rev` stores `[row[s-1], ..., row[0]]`,
    so `rev.getD (w - 1) 0` is `row[s - w]` for `w ≤ s` and `0` for `s < w`. -/
def addCoinGo (w : Nat) : List Nat → List Nat → List Nat
  | [], rev => rev.reverse
  | x :: xs, rev =>
    let v := x + rev.getD (w - 1) 0
    addCoinGo w xs (v :: rev)

def addCoin (w : Nat) (prev : List Nat) : List Nat := addCoinGo w prev []

def initRow (maxN : Nat) : List Nat := 1 :: List.replicate maxN 0

theorem initRow_length (maxN : Nat) : (initRow maxN).length = maxN + 1 := by
  simp [initRow]

theorem initRow_getD (maxN s : Nat) :
    (initRow maxN).getD s 0 = if s = 0 then 1 else 0 := by
  cases s with
  | zero => simp [initRow]
  | succ s' =>
    simp only [initRow, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD]
    by_cases h : s' < maxN
    · rw [List.getElem?_eq_getElem (by simp [h]), List.getElem_replicate]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem getD_reverse {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    xs.reverse.getD i 0 = xs.getD (xs.length - 1 - i) 0 := by
  have hi1 : i < xs.reverse.length := by simp [hi]
  have hi2 : xs.length - 1 - i < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  simp [List.getElem_reverse]

theorem addCoinGo_sound (w : Nat) (hw : 0 < w) (f g : Nat → Nat)
    (xs rev : List Nat)
    (hxs : ∀ i < xs.length, xs.getD i 0 = f (rev.length + i))
    (hrev : ∀ j < rev.length, rev.getD j 0 = g (rev.length - 1 - j))
    (hg : ∀ s < rev.length + xs.length, g s = f s + if w ≤ s then g (s - w) else 0) :
    (addCoinGo w xs rev).length = rev.length + xs.length ∧
    ∀ s < rev.length + xs.length, (addCoinGo w xs rev).getD s 0 = g s := by
  induction xs generalizing rev with
  | nil =>
    simp only [addCoinGo, List.length_reverse, List.length_nil, Nat.add_zero]
    refine ⟨trivial, fun s hs => ?_⟩
    rw [getD_reverse hs, hrev (rev.length - 1 - s) (by omega)]
    congr 1; omega
  | cons x xs ih =>
    simp only [addCoinGo, List.length_cons]
    have hx : x = f rev.length := by
      have := hxs 0 (by simp)
      simpa using this
    have hlook : rev.getD (w - 1) 0 = if w ≤ rev.length then g (rev.length - w) else 0 := by
      by_cases hle : w ≤ rev.length
      · simp only [hle, ↓reduceIte]
        rw [hrev (w - 1) (by omega)]
        congr 1; omega
      · simp only [hle, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    let v := x + rev.getD (w - 1) 0
    have hv : v = g rev.length := by
      show x + rev.getD (w - 1) 0 = g rev.length
      rw [hx, hlook, hg rev.length (by simp)]
    have hrev' : ∀ j < (v :: rev).length,
        (v :: rev).getD j 0 = g ((v :: rev).length - 1 - j) := by
      intro j hj
      simp only [List.length_cons] at hj ⊢
      cases j with
      | zero => simp [hv]
      | succ j' =>
        simp only [List.getD_cons_succ]
        rw [hrev j' (by omega)]
        congr 1; omega
    have hxs' : ∀ i < xs.length, xs.getD i 0 = f ((v :: rev).length + i) := by
      intro i hi
      have := hxs (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      simp only [List.length_cons]
      rw [this]; congr 1; omega
    have hg' : ∀ s < (v :: rev).length + xs.length,
        g s = f s + if w ≤ s then g (s - w) else 0 := by
      intro s hs; simp only [List.length_cons] at hs; exact hg s (by simp; omega)
    have hres := ih (v :: rev) hxs' hrev' hg'
    simp only [List.length_cons] at hres
    have hlen_res : (addCoinGo w xs (v :: rev)).length = rev.length + 1 + xs.length := hres.1
    exact ⟨by change (addCoinGo w xs (v :: rev)).length = rev.length + (xs.length + 1); rw [hlen_res]; omega,
           fun s hs => hres.2 s (by omega)⟩

theorem addCoin_sound (w maxN : Nat) (hw : 0 < w) (f g : Nat → Nat) (prev : List Nat)
    (hlen : prev.length = maxN + 1)
    (hprev : ∀ s ≤ maxN, prev.getD s 0 = f s)
    (hg : ∀ s ≤ maxN, g s = f s + if w ≤ s then g (s - w) else 0) :
    (addCoin w prev).length = maxN + 1 ∧ ∀ s ≤ maxN, (addCoin w prev).getD s 0 = g s := by
  unfold addCoin
  have h := addCoinGo_sound w hw f g prev []
    (fun i hi => by simp only [List.length_nil, Nat.zero_add]; exact hprev i (by omega))
    (fun j hj => by simp at hj)
    (fun s hs => by simp only [List.length_nil, Nat.zero_add] at hs; exact hg s (by omega))
  exact ⟨by simp only [List.length_nil, Nat.zero_add] at h; omega, fun s hs => h.2 s (by omega)⟩

def dpPleRow (k maxN : Nat) : List Nat :=
  (List.range k).foldl (fun prev i => addCoin (i + 1) prev) (initRow maxN)

theorem dpPleRow_sound (k maxN : Nat) :
    (dpPleRow k maxN).length = maxN + 1 ∧ ∀ s ≤ maxN, (dpPleRow k maxN).getD s 0 = p_le k s := by
  unfold dpPleRow
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    refine ⟨initRow_length maxN, fun s _ => ?_⟩
    rw [initRow_getD, p_le_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine addCoin_sound (k + 1) maxN (Nat.succ_pos k) (p_le k) (p_le (k + 1)) _ ih.1 ih.2 ?_
    intro s _
    cases s with
    | zero =>
      rw [p_le_succ_zero]
      have hk0 : p_le k 0 = 1 := by
        cases k with | zero => simp [p_le_zero] | succ k' => exact p_le_succ_zero k'
      simp [hk0]
    | succ s' =>
      rw [p_le_succ_succ k s']
      by_cases h : k + 1 ≤ s' + 1
      · simp [h, show s' + 1 - (k + 1) = s' - k by omega]
      · simp [h]

def fastPle (k n : Nat) : Nat := (dpPleRow k n).getD n 0

theorem fastPle_eq (k n : Nat) : fastPle k n = p_le k n :=
  (dpPleRow_sound k n).2 n (Nat.le_refl n)

def fastCpge (s L : Nat) : Nat :=
  let row := dpPleRow (s - 2) (L - 1)
  (row.take L).sum

theorem fastCpge_eq (s L : Nat) : fastCpge s L = C_pge s L := by
  unfold fastCpge C_pge
  cases L with
  | zero => simp
  | succ L' =>
    have hrow := dpPleRow_sound (s - 2) L'
    have hlen : ((dpPleRow (s - 2) L').take (L' + 1)).length = L' + 1 := by
      rw [List.length_take]; omega
    have heq : (dpPleRow (s - 2) L').take (L' + 1) =
        (List.range (L' + 1)).map (fun u => p_le (s - 2) u) := by
      apply list_eq_of_length_getD (by simp [hlen])
      intro u hu
      rw [hlen] at hu
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu,
          ← List.getD_eq_getElem?_getD, hrow.2 u (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
      rfl
    simpa [Nat.add_sub_cancel] using congrArg List.sum heq

theorem solsFrom_len_rec (w : Nat) (ws : List Nat) (hw : 0 < w) (t : Nat) :
    (solsFrom (w :: ws) t).length =
      (solsFrom ws t).length + if w ≤ t then (solsFrom (w :: ws) (t - w)).length else 0 := by
  have hunf : solsFrom (w :: ws) t =
      (solsFrom ws t).map (0 :: ·) ++
      if 0 < w ∧ w ≤ t then (solsFrom (w :: ws) (t - w)).map (fun qs => (qs.headD 0 + 1) :: qs.tail) else [] := by
    rw [solsFrom]
  rw [hunf, List.length_append, List.length_map]
  by_cases h : w ≤ t
  · simp [hw, h]
  · simp [hw, h]

def dpSolsRow : List Nat → Nat → List Nat
  | [], maxT => initRow maxT
  | w :: ws, maxT => addCoin w (dpSolsRow ws maxT)

theorem dpSolsRow_sound (ws : List Nat) (maxT : Nat) (hpos : ∀ w ∈ ws, 0 < w) :
    (dpSolsRow ws maxT).length = maxT + 1 ∧
    ∀ s ≤ maxT, (dpSolsRow ws maxT).getD s 0 = (solsFrom ws s).length := by
  induction ws with
  | nil =>
    simp only [dpSolsRow]
    refine ⟨initRow_length maxT, fun s _ => ?_⟩
    rw [initRow_getD]; cases s <;> simp [solsFrom]
  | cons w ws ih =>
    have hw : 0 < w := hpos w (by simp)
    have ⟨hlen, hval⟩ := ih (fun x hx => hpos x (by simp [hx]))
    exact addCoin_sound w maxT hw
      (fun t => (solsFrom ws t).length)
      (fun t => (solsFrom (w :: ws) t).length) _ hlen hval
      (fun t _ => solsFrom_len_rec w ws hw t)

def fastV1 (J T : Nat) : Nat :=
  let row := dpSolsRow (v1Weights J) (T + 3)
  min (min (row.getD T 0) (row.getD (T + 1) 0)) (min (row.getD (T + 2) 0) (row.getD (T + 3) 0))

theorem fastV1_eq (J T : Nat) : fastV1 J T = v1_V J T := by
  have hp : ∀ w ∈ v1Weights J, 0 < w := fun w hw => by
    simp only [v1Weights, List.mem_cons, List.mem_map, List.mem_range] at hw
    rcases hw with rfl | rfl | ⟨_, _, rfl⟩ <;> omega
  have h := (dpSolsRow_sound (v1Weights J) (T + 3) hp).2
  unfold fastV1 v1_V c1_V
  dsimp only
  rw [h T (by omega), h (T + 1) (by omega), h (T + 2) (by omega), h (T + 3) (by omega)]

/-! ## Clean Pascal Recurrence for `p2_le` and `fastC2V` -/

theorem p2_le_one (u : Nat) : p2_le 1 u = if u = 0 then 1 else 0 := by
  unfold p2_le partsIn2
  cases u with
  | zero => simp [partsLe]
  | succ u' =>
    have hemp : (partsLe 1 (u' + 1)).filter (fun rho => rho.all (· ≥ 2)) = [] := by
      apply eq_nil_of_forall_not_mem; intro rho hrho
      rw [List.mem_filter] at hrho
      have ⟨⟨hsum, _, _⟩, hle⟩ := (mem_partsLe_iff 1 (u' + 1) rho).mp hrho.1
      cases rho with
      | nil => simp at hsum
      | cons a _ =>
        have h1 : a ≤ 1 := hle a (by simp)
        have h2 : 2 ≤ a := by simpa using (List.all_eq_true.mp hrho.2) a (by simp)
        omega
    rw [hemp]; simp

theorem p2_le_succ_succ (hi u : Nat) (hhi : 1 ≤ hi) :
    p2_le (hi + 1) u = p2_le hi u + if hi + 1 ≤ u then p2_le (hi + 1) (u - (hi + 1)) else 0 := by
  let S := partsIn2 (hi + 1) u
  let A := S.filter (fun l => decide (l.headD 0 ≤ hi))
  let B := S.filter (fun l => decide (l.headD 0 = hi + 1))
  have hsplit : A.length + B.length = S.length := by
    have h1 := length_filter_add_not (fun l : List Nat => decide (l.headD 0 ≤ hi)) S
    have hnot : S.filter (fun l : List Nat => !decide (l.headD 0 ≤ hi)) = B := by
      apply List.filter_congr; intro l hl
      have ⟨⟨_, _, _⟩, hle⟩ := (mem_partsLe_iff (hi + 1) u l).mp (List.mem_filter.mp hl).1
      cases l with
      | nil => simp [show 0 ≤ hi by omega]
      | cons a _ =>
        have ha : a ≤ hi + 1 := hle a (by simp)
        show (!decide (a ≤ hi)) = decide (a = hi + 1)
        by_cases h : a ≤ hi <;> simp [h, show a = hi + 1 ↔ ¬(a ≤ hi) by omega]
    rwa [hnot] at h1
  have hA : A.length = p2_le hi u := by
    unfold p2_le
    apply Nat.le_antisymm
    · apply length_le_of_inj id (((partsLe_nodup (hi + 1) u).filter _).filter _)
      · intro l hl
        rw [List.mem_filter] at hl
        have hl1 := hl.1
        rw [List.mem_filter] at hl1
        have ⟨hP, hle⟩ := (mem_partsLe_iff (hi + 1) u l).mp hl1.1
        have hh : l.headD 0 ≤ hi := by simpa using hl.2
        unfold partsIn2; rw [List.mem_filter]
        refine ⟨(mem_partsLe_iff hi u l).mpr ⟨hP, fun x hx => ?_⟩, hl1.2⟩
        cases l with
        | nil => simp at hx
        | cons a t =>
          simp only [List.headD_cons] at hh
          cases List.mem_cons.mp hx with
          | inl h => subst h; exact hh
          | inr h => exact Nat.le_trans ((List.pairwise_cons.mp hP.2.2).1 x h) hh
      · intro _ _ _ _ h; exact h
    · apply length_le_of_inj id ((partsLe_nodup hi u).filter _)
      · intro l hl
        unfold partsIn2 at hl; rw [List.mem_filter] at hl
        have ⟨hP, hle⟩ := (mem_partsLe_iff hi u l).mp hl.1
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · unfold S partsIn2; rw [List.mem_filter]
          exact ⟨(mem_partsLe_iff (hi + 1) u l).mpr
            ⟨hP, fun x hx => Nat.le_trans (hle x hx) (Nat.le_succ hi)⟩, hl.2⟩
        · cases l with
          | nil => simp
          | cons a _ => simp [hle a (by simp)]
      · intro _ _ _ _ h; exact h
  have hB : B.length = if hi + 1 ≤ u then p2_le (hi + 1) (u - (hi + 1)) else 0 := by
    by_cases hu : hi + 1 ≤ u
    · simp only [hu, ↓reduceIte]; unfold p2_le
      apply Nat.le_antisymm
      · apply length_le_of_inj List.tail (((partsLe_nodup (hi + 1) u).filter _).filter _)
        · intro l hl
          rw [List.mem_filter] at hl
          have hmem := hl.1
          rw [List.mem_filter] at hmem
          have ⟨⟨hsum, hpos, hpw⟩, hle⟩ := (mem_partsLe_iff (hi + 1) u l).mp hmem.1
          have hh : l.headD 0 = hi + 1 := by simpa using hl.2
          cases l with
          | nil => simp at hh
          | cons a t =>
            simp only [List.headD_cons] at hh; subst hh
            simp only [List.tail_cons]
            unfold partsIn2; rw [List.mem_filter]
            exact ⟨(mem_partsLe_iff (hi + 1) (u - (hi + 1)) t).mpr
              ⟨⟨by simp at hsum; omega, fun x hx => hpos x (by simp [hx]), (List.pairwise_cons.mp hpw).2⟩,
               fun x hx => hle x (by simp [hx])⟩,
              List.all_eq_true.mpr (fun x hx => (List.all_eq_true.mp hmem.2) x (by simp [hx]))⟩
        · intro l1 h1 l2 h2 heq
          have hh1 : l1.headD 0 = hi + 1 := by simpa using (List.mem_filter.mp h1).2
          have hh2 : l2.headD 0 = hi + 1 := by simpa using (List.mem_filter.mp h2).2
          cases l1 with
          | nil => simp at hh1
          | cons a1 t1 => cases l2 with
            | nil => simp at hh2
            | cons a2 t2 =>
              simp only [List.headD_cons] at hh1 hh2
              simp only [List.tail_cons] at heq
              rw [hh1, hh2, heq]
      · apply length_le_of_inj ((hi + 1) :: ·) ((partsLe_nodup (hi + 1) (u - (hi + 1))).filter _)
        · intro t ht
          unfold partsIn2 at ht; rw [List.mem_filter] at ht
          have ⟨⟨hsum, hpos, hpw⟩, hle⟩ := (mem_partsLe_iff (hi + 1) (u - (hi + 1)) t).mp ht.1
          rw [List.mem_filter]
          refine ⟨?_, by simp⟩
          unfold S partsIn2; rw [List.mem_filter]
          exact ⟨(mem_partsLe_iff (hi + 1) u ((hi + 1) :: t)).mpr
            ⟨⟨by simp [hsum]; omega,
              fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; omega | inr h => exact hpos x h,
              List.Pairwise.cons (fun x hx => hle x hx) hpw⟩,
             fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; exact Nat.le_refl _ | inr h => exact hle x h⟩,
            List.all_eq_true.mpr (fun x hx => by
              cases List.mem_cons.mp hx with
              | inl h => subst h; simp; omega
              | inr h => exact (List.all_eq_true.mp ht.2) x h)⟩
        · intro _ _ _ _ heq; exact (List.cons.inj heq).2
    · simp only [hu, ↓reduceIte]
      have hemp : B = [] := by
        apply eq_nil_of_forall_not_mem; intro l hl
        rw [List.mem_filter] at hl
        have hmem := hl.1
        unfold S partsIn2 at hmem; rw [List.mem_filter] at hmem
        have ⟨⟨hsum, _, _⟩, _⟩ := (mem_partsLe_iff (hi + 1) u l).mp hmem.1
        have hh : l.headD 0 = hi + 1 := by simpa using hl.2
        cases l with
        | nil => simp at hh
        | cons a t => simp only [List.headD_cons] at hh; subst hh; simp at hsum; omega
      rw [hemp]; simp
  show S.length = _
  rw [← hsplit, hA, hB]

def dpP2LeRow (hi maxU : Nat) : List Nat :=
  (List.range (hi - 1)).foldl (fun prev i => addCoin (i + 2) prev) (initRow maxU)

theorem dpP2LeRow_sound (hi maxU : Nat) (hhi : 1 ≤ hi) :
    (dpP2LeRow hi maxU).length = maxU + 1 ∧ ∀ u ≤ maxU, (dpP2LeRow hi maxU).getD u 0 = p2_le hi u := by
  unfold dpP2LeRow
  have haux : ∀ k : Nat,
      let out := (List.range k).foldl (fun prev i => addCoin (i + 2) prev) (initRow maxU)
      out.length = maxU + 1 ∧ ∀ u ≤ maxU, out.getD u 0 = p2_le (k + 1) u := by
    intro k; induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨initRow_length maxU, fun u _ => ?_⟩
      rw [initRow_getD, p2_le_one]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact addCoin_sound (k + 2) maxU (by omega) (p2_le (k + 1)) (p2_le (k + 2)) _ ih.1 ih.2
        (fun s _ => p2_le_succ_succ (k + 1) s (by omega))
  have h := haux (hi - 1)
  rwa [show hi - 1 + 1 = hi by omega] at h

def fastC2V (J M : Nat) : Nat :=
  let B := (M - 1) / 2
  (dpP2LeRow (J - 1) B).sum

theorem fastC2V_eq (J M : Nat) (hJ : 2 ≤ J) : fastC2V J M = C2_V J M := by
  unfold fastC2V C2_V
  let B := (M - 1) / 2
  have hrow := dpP2LeRow_sound (J - 1) B (by omega)
  have heq : dpP2LeRow (J - 1) B = (List.range (B + 1)).map (fun u => p2_le (J - 1) u) := by
    apply list_eq_of_length_getD (by simp [hrow.1])
    intro u hu
    rw [hrow.1] at hu
    rw [hrow.2 u (by omega), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
    rfl
  exact congrArg List.sum heq

/-! ## Monotonicity of Fixed-Parameter Ratios -/

theorem ceilDiv_mono_num {a1 a2 b : Nat} (h : a1 ≤ a2) : ceilDiv a1 b ≤ ceilDiv a2 b := by
  cases b with
  | zero => simp [ceilDiv]
  | succ b' =>
    simp only [ceilDiv, Nat.succ_ne_zero, ↓reduceIte]
    exact div_le_div_right' (by omega)

theorem C_pge_mono {s L1 L2 : Nat} (h : L1 ≤ L2) : C_pge s L1 ≤ C_pge s L2 := by
  unfold C_pge
  have hr : List.range L2 = List.range L1 ++ (List.range (L2 - L1)).map (L1 + ·) := by
    calc List.range L2 = List.range (L1 + (L2 - L1)) := by congr 1; omega
      _ = List.range L1 ++ (List.range (L2 - L1)).map (L1 + ·) := List.range_add _ _
  rw [hr, List.map_append, sum_append]
  omega

theorem C2_V_mono {J M1 M2 : Nat} (h : M1 ≤ M2) : C2_V J M1 ≤ C2_V J M2 := by
  unfold C2_V
  have hb : (M1 - 1) / 2 + 1 ≤ (M2 - 1) / 2 + 1 := by omega
  have hr : List.range ((M2 - 1) / 2 + 1) =
      List.range ((M1 - 1) / 2 + 1) ++
      (List.range (((M2 - 1) / 2 + 1) - ((M1 - 1) / 2 + 1))).map (((M1 - 1) / 2 + 1) + ·) := by
    calc List.range ((M2 - 1) / 2 + 1)
        = List.range (((M1 - 1) / 2 + 1) + (((M2 - 1) / 2 + 1) - ((M1 - 1) / 2 + 1))) := by congr 1; omega
      _ = _ := List.range_add _ _
  rw [hr, List.map_append, sum_append]
  omega

theorem frac_bound_mono {a b0 b c : Nat} (h : b0 ≤ b) :
    (b + c * a) * b0 ≤ (b0 + c * a) * b := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm b b0]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (c * a) h) _

theorem lemma1_at_m0 {s T m0 m : Nat} (hs : 3 ≤ s) (hT : s ≤ T) (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (_hv1 : 0 < p_le (s - 1) T) (hv2 : 0 < C_pge s (ceilDiv m0 (T - 1))) :
    p_ge s m * (p_le (s - 1) T * C_pge s (ceilDiv m0 (T - 1))) ≤
      (C_pge s (ceilDiv m0 (T - 1)) + p_le (s - 1) T) * p m := by
  have h1 := lemma1_p_ge_bound s T m hs hT (by omega)
  let v1 := p_le (s - 1) T
  let v20 := C_pge s (ceilDiv m0 (T - 1))
  let v2 := C_pge s (ceilDiv m (T - 1))
  have hmono : v20 ≤ v2 := C_pge_mono (ceilDiv_mono_num hm)
  have hstep : p_ge s m * (v1 * v20) * v2 ≤ (v20 + v1) * p m * v2 := by
    calc p_ge s m * (v1 * v20) * v2
        = (p_ge s m * (v1 * v2)) * v20 := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((v2 + v1) * p m) * v20 := Nat.mul_le_mul_right v20 h1
      _ = ((v2 + 1 * v1) * v20) * p m := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((v20 + 1 * v1) * v2) * p m := Nat.mul_le_mul_right (p m) (frac_bound_mono hmono)
      _ = (v20 + v1) * p m * v2 := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hv2_pos : 0 < v2 := Nat.lt_of_lt_of_le hv2 hmono
  exact le_of_mul_le_mul_right' hstep hv2_pos

theorem lemma2_at_m0 {J T m0 m : Nat} (hJ : 4 ≤ J) (hT : J + 1 ≤ T) (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hM0 : 1 ≤ ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1))
    (hv2 : 0 < C2_V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1))) :
    cardV J m * (v1_V J T * C2_V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1))) ≤
      (C2_V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1)) + 2 * v1_V J T) * p m := by
  have hLmono := ceilDiv_mono_num (b := T - 1) hm
  let M0 := ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1)
  let M := ceilDiv m (T - 1) - (T + 1) / 2 - (J - 1)
  have hMmono : M0 ≤ M := by omega
  have h1 := lemma2_V_bound J T m hJ hT (by omega) (by omega)
  let v1 := v1_V J T
  let v20 := C2_V J M0
  let v2 := C2_V J M
  have hmono : v20 ≤ v2 := C2_V_mono hMmono
  have hstep : cardV J m * (v1 * v20) * v2 ≤ (v20 + 2 * v1) * p m * v2 := by
    calc cardV J m * (v1 * v20) * v2
        = (cardV J m * (v1 * v2)) * v20 := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((v2 + 2 * v1) * p m) * v20 := Nat.mul_le_mul_right v20 h1
      _ = ((v2 + 2 * v1) * v20) * p m := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((v20 + 2 * v1) * v2) * p m := Nat.mul_le_mul_right (p m) (frac_bound_mono hmono)
      _ = (v20 + 2 * v1) * p m * v2 := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hv2_pos : 0 < v2 := Nat.lt_of_lt_of_le hv2 hmono
  exact le_of_mul_le_mul_right' hstep hv2_pos

/-! ## Scaled Rational Cap Helpers (Zero Giant Denominator Blowup!) -/

theorem lem1_scaled {s T m0 m scale cap : Nat}
    (hs : 3 ≤ s) (hT : s ≤ T) (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hv1 : 0 < fastPle (s - 1) T)
    (hv2 : 0 < fastCpge s (ceilDiv m0 (T - 1)))
    (hcap : 2 ^ (s - 3) * (fastCpge s (ceilDiv m0 (T - 1)) + fastPle (s - 1) T) * scale ≤
            cap * (fastPle (s - 1) T * fastCpge s (ceilDiv m0 (T - 1)))) :
    2 ^ (s - 3) * p_ge s m * scale ≤ cap * p m := by
  have hv1' : 0 < p_le (s - 1) T := by rwa [fastPle_eq] at hv1
  have hv2' : 0 < C_pge s (ceilDiv m0 (T - 1)) := by rwa [fastCpge_eq] at hv2
  have hcap' : 2 ^ (s - 3) * (C_pge s (ceilDiv m0 (T - 1)) + p_le (s - 1) T) * scale ≤
      cap * (p_le (s - 1) T * C_pge s (ceilDiv m0 (T - 1))) := by
    rwa [fastPle_eq, fastCpge_eq] at hcap
  let v1 := p_le (s - 1) T
  let v2 := C_pge s (ceilDiv m0 (T - 1))
  have h1 := lemma1_at_m0 hs hT hm0 hm hv1' hv2'
  have hstep : 2 ^ (s - 3) * p_ge s m * scale * (v1 * v2) ≤ cap * p m * (v1 * v2) := by
    calc 2 ^ (s - 3) * p_ge s m * scale * (v1 * v2)
        = 2 ^ (s - 3) * (p_ge s m * (v1 * v2)) * scale := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 2 ^ (s - 3) * ((v2 + v1) * p m) * scale :=
          Nat.mul_le_mul_right scale (Nat.mul_le_mul_left (2 ^ (s - 3)) h1)
      _ = (2 ^ (s - 3) * (v2 + v1) * scale) * p m := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (cap * (v1 * v2)) * p m := Nat.mul_le_mul_right (p m) hcap'
      _ = cap * p m * (v1 * v2) := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact le_of_mul_le_mul_right' hstep (Nat.mul_pos hv1' hv2')

theorem lem2_scaled {J T m0 m scale cap : Nat}
    (hJ : 4 ≤ J) (hT : J + 1 ≤ T) (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hM0 : 1 ≤ ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1))
    (hv1 : 0 < fastV1 J T)
    (hv2 : 0 < fastC2V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1)))
    (hcap : 2 * (fastC2V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1)) + 2 * fastV1 J T) * scale ≤
            cap * (fastV1 J T * fastC2V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1)))) :
    2 * cardV J m * scale ≤ cap * p m := by
  have hv1' : 0 < v1_V J T := by rwa [fastV1_eq] at hv1
  have hv2' : 0 < C2_V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1)) := by
    rwa [fastC2V_eq J _ (by omega)] at hv2
  have hcap' : 2 * (C2_V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1)) + 2 * v1_V J T) * scale ≤
      cap * (v1_V J T * C2_V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1))) := by
    rwa [fastV1_eq, fastC2V_eq J _ (by omega)] at hcap
  let v1 := v1_V J T
  let v2 := C2_V J (ceilDiv m0 (T - 1) - (T + 1) / 2 - (J - 1))
  have h1 := lemma2_at_m0 hJ hT hm0 hm hM0 hv2'
  have hstep : 2 * cardV J m * scale * (v1 * v2) ≤ cap * p m * (v1 * v2) := by
    calc 2 * cardV J m * scale * (v1 * v2)
        = 2 * (cardV J m * (v1 * v2)) * scale := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 2 * ((v2 + 2 * v1) * p m) * scale :=
          Nat.mul_le_mul_right scale (Nat.mul_le_mul_left 2 h1)
      _ = (2 * (v2 + 2 * v1) * scale) * p m := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (cap * (v1 * v2)) * p m := Nat.mul_le_mul_right (p m) hcap'
      _ = cap * p m * (v1 * v2) := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact le_of_mul_le_mul_right' hstep (Nat.mul_pos hv1' hv2')

theorem lem3_term_scaled {r0 S r u scale cap : Nat}
    (hr0 : 1 ≤ r0) (hr : r0 ≤ r) (hS : 2 ≤ S) (hu : 1 ≤ u)
    (hexp : (3 * u - 1) / 2 < S - 1)
    (hcap : lem3TailNum S u * scale ≤ cap * lem3TailDen r0 S u) :
    (((allPartitions r).filter (fun l => l.all (· ≥ 2))).filter
      (fun l => decide ((distinctParts l).length = u))).length * scale ≤ cap * p r := by
  have hden_pos : 0 < lem3TailDen r0 S u := by
    unfold lem3TailDen
    exact Nat.mul_pos (fact_pos _) (Nat.pow_pos (by omega))
  have h1 := lemma3_term_bound hr0 hr hS hu hexp
  have hstep : (((allPartitions r).filter (fun l => l.all (· ≥ 2))).filter
      (fun l => decide ((distinctParts l).length = u))).length * scale * lem3TailDen r0 S u ≤
      cap * p r * lem3TailDen r0 S u := by
    calc _ * scale * lem3TailDen r0 S u
        = (_ * lem3TailDen r0 S u) * scale := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (lem3TailNum S u * p r) * scale := Nat.mul_le_mul_right scale h1
      _ = (lem3TailNum S u * scale) * p r := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (cap * lem3TailDen r0 S u) * p r := Nat.mul_le_mul_right (p r) hcap
      _ = cap * p r * lem3TailDen r0 S u := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact le_of_mul_le_mul_right' hstep hden_pos

theorem lem3_ge2_scaled_D9 {r0 S r scale c0 c1 c2 c3 c4 c5 c6 c7 c8 : Nat}
    (hr0 : 1 ≤ r0) (hr : r0 ≤ r) (hS : 13 ≤ S)
    (h0 : scale ≤ c0 * 9)
    (h1 : lem3TailNum S 1 * scale ≤ c1 * lem3TailDen r0 S 1)
    (h2 : lem3TailNum S 2 * scale ≤ c2 * lem3TailDen r0 S 2)
    (h3 : lem3TailNum S 3 * scale ≤ c3 * lem3TailDen r0 S 3)
    (h4 : lem3TailNum S 4 * scale ≤ c4 * lem3TailDen r0 S 4)
    (h5 : lem3TailNum S 5 * scale ≤ c5 * lem3TailDen r0 S 5)
    (h6 : lem3TailNum S 6 * scale ≤ c6 * lem3TailDen r0 S 6)
    (h7 : lem3TailNum S 7 * scale ≤ c7 * lem3TailDen r0 S 7)
    (h8 : lem3TailNum S 8 * scale ≤ c8 * lem3TailDen r0 S 8) :
    p_ge 2 r * scale ≤ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8) * p r := by
  let P2 := (allPartitions r).filter (fun l => l.all (· ≥ 2))
  let cntU : Nat → Nat := fun u => (P2.filter (fun l => decide ((distinctParts l).length = u))).length
  let cntGe9 := (P2.filter (fun l => decide (9 ≤ (distinctParts l).length))).length
  have hsplit : P2.length = cntGe9 + cntU 1 + cntU 2 + cntU 3 + cntU 4 + cntU 5 + cntU 6 + cntU 7 + cntU 8 := by
    have hsplit_all : ∀ k : Nat,
        P2.length = (P2.filter (fun l => decide (k + 1 ≤ (distinctParts l).length))).length +
          ((List.range k).map (fun i => cntU (i + 1))).sum := by
      intro k; induction k with
      | zero =>
        simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
        congr 1; symm
        apply filter_eq_of_all; intro lam hlam
        have hP := (mem_allPartitions_iff r lam).mp (List.mem_filter.mp hlam).1
        cases lam with
        | nil => have := hP.1; simp at this; omega
        | cons a t =>
          simp only [decide_eq_true_eq]
          exact List.length_pos_of_mem ((mem_distinctParts (a :: t) a).mpr (by simp))
      | succ k ih =>
        rw [List.range_succ, List.map_append, sum_append, List.map_singleton, sum_singleton]
        have hstep := length_filter_add_not (fun l : List Nat => decide ((distinctParts l).length = k + 1))
          (P2.filter (fun l => decide (k + 1 ≤ (distinctParts l).length)))
        have heq1 : ((P2.filter (fun l => decide (k + 1 ≤ (distinctParts l).length))).filter
            (fun l => decide ((distinctParts l).length = k + 1))).length = cntU (k + 1) := by
          unfold cntU; congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _
          show (decide ((distinctParts l).length = k + 1) && decide (k + 1 ≤ (distinctParts l).length)) =
            decide ((distinctParts l).length = k + 1)
          by_cases ha : (distinctParts l).length = k + 1 <;> simp [ha]
        have heq2 : ((P2.filter (fun l => decide (k + 1 ≤ (distinctParts l).length))).filter
            (fun l => !decide ((distinctParts l).length = k + 1))).length =
            (P2.filter (fun l => decide (k + 2 ≤ (distinctParts l).length))).length := by
          congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _
          show (!decide ((distinctParts l).length = k + 1) && decide (k + 1 ≤ (distinctParts l).length)) =
            decide (k + 2 ≤ (distinctParts l).length)
          by_cases ha : (distinctParts l).length = k + 1
          · simp [ha, show ¬(k + 2 ≤ k + 1) by omega]
          · by_cases hb : k + 1 ≤ (distinctParts l).length
            · simp [ha, hb, show k + 2 ≤ (distinctParts l).length by omega]
            · simp [ha, hb, show ¬(k + 2 ≤ (distinctParts l).length) by omega]
        rw [heq1, heq2] at hstep
        rw [show k + 1 + 1 = k + 2 from rfl]
        omega
    have h8s := hsplit_all 8
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [hr8] at h8s
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h8s
    have h8s' : P2.length = cntGe9 + (cntU 1 + (cntU 2 + (cntU 3 + (cntU 4 + (cntU 5 + (cntU 6 + (cntU 7 + (cntU 8 + 0)))))))) := h8s
    omega
  have hb0 : cntGe9 * scale ≤ c0 * p r := by
    have hA := lemma3_partA 9 r
    have hs : cntGe9 * scale * 9 ≤ c0 * p r * 9 := by
      calc cntGe9 * scale * 9 = (9 * cntGe9) * scale := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ p r * scale := Nat.mul_le_mul_right scale hA
        _ ≤ p r * (c0 * 9) := Nat.mul_le_mul_left (p r) h0
        _ = c0 * p r * 9 := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact le_of_mul_le_mul_right' hs (by omega)
  have hb1 : cntU 1 * scale ≤ c1 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h1
  have hb2 : cntU 2 * scale ≤ c2 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h2
  have hb3 : cntU 3 * scale ≤ c3 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h3
  have hb4 : cntU 4 * scale ≤ c4 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h4
  have hb5 : cntU 5 * scale ≤ c5 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h5
  have hb6 : cntU 6 * scale ≤ c6 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h6
  have hb7 : cntU 7 * scale ≤ c7 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h7
  have hb8 : cntU 8 * scale ≤ c8 * p r := lem3_term_scaled hr0 hr (by omega) (by omega) (by omega) h8
  show P2.length * scale ≤ _
  rw [hsplit]
  simp only [Nat.add_mul]
  omega

theorem p_pos_of_pos (m : Nat) : 0 < p m := by
  have h0 : p 0 = 1 := by simp [p, allPartitions, partsLe]
  have := p_mono (Nat.zero_le m)
  omega

/-! ## Theorem 1.1 Tail (`m ≥ 2000`): `4 * q_od_eu_A (2 * m) < p m` -/

theorem even_tail (m : Nat) (hm : 2000 ≤ m) : 4 * q_od_eu_A (2 * m) < p m := by
  have hd := decomp_bound 8 0 m (by omega) (by omega) (by omega)
  have hr8 : List.range (8 - 2) = [0, 1, 2, 3, 4, 5] := by decide
  rw [hr8] at hd
  simp only [Nat.zero_ne_one, ↓reduceIte, Nat.zero_add, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at hd
  have hd' : q_od_eu_A (2 * m) ≤
      (2 ^ 0 * p_ge 3 m + (2 ^ 1 * p_ge 4 m + (2 ^ 2 * p_ge 5 m +
        (2 ^ 3 * p_ge 6 m + (2 ^ 4 * p_ge 7 m + 2 ^ 5 * p_ge 8 m))))) + 2 * cardV 8 m := hd
  -- Scale = 10000; per-term caps: 612, 125, 49, 30, 26, 27, 1525 (sum = 2394, 4*2394 = 9576 < 10000)
  have hj2 : 2 ^ 0 * p_ge 3 m * 10000 ≤ 612 * p m :=
    lem1_scaled (s := 3) (T := 58) (m0 := 2000) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj3 : 2 ^ 1 * p_ge 4 m * 10000 ≤ 125 * p m :=
    lem1_scaled (s := 4) (T := 61) (m0 := 2000) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj4 : 2 ^ 2 * p_ge 5 m * 10000 ≤ 49 * p m :=
    lem1_scaled (s := 5) (T := 56) (m0 := 2000) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj5 : 2 ^ 3 * p_ge 6 m * 10000 ≤ 30 * p m :=
    lem1_scaled (s := 6) (T := 56) (m0 := 2000) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj6 : 2 ^ 4 * p_ge 7 m * 10000 ≤ 26 * p m :=
    lem1_scaled (s := 7) (T := 54) (m0 := 2000) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj7 : 2 ^ 5 * p_ge 8 m * 10000 ≤ 27 * p m :=
    lem1_scaled (s := 8) (T := 54) (m0 := 2000) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hv : 2 * cardV 8 m * 10000 ≤ 1525 * p m :=
    lem2_scaled (J := 8) (T := 40) (m0 := 2000) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide) (by decide)
  have hsum : q_od_eu_A (2 * m) * 10000 ≤ 2394 * p m := by
    have hmul := Nat.mul_le_mul_right 10000 hd'
    simp only [Nat.add_mul] at hmul
    omega
  have hp_pos := p_pos_of_pos m
  omega

/-! ## Theorem 1.2 Tail (`m ≥ 2400`): `5 * q_od_eu_A (2 * m + 1) < q_eu_od_A (2 * m + 1)` -/

theorem odd_tail (m : Nat) (hm : 2400 ≤ m) :
    5 * q_od_eu_A (2 * m + 1) < q_eu_od_A (2 * m + 1) := by
  have hd := decomp_bound 8 1 m (by omega) (by omega) (by omega)
  have hr8 : List.range (8 - 2) = [0, 1, 2, 3, 4, 5] := by decide
  rw [hr8] at hd
  simp only [↓reduceIte, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at hd
  have hd' : q_od_eu_A (2 * m + 1) ≤
      p_ge 2 (m - 1) +
        (2 ^ 0 * p_ge 3 m + (2 ^ 1 * p_ge 4 m + (2 ^ 2 * p_ge 5 m +
          (2 ^ 3 * p_ge 6 m + (2 ^ 4 * p_ge 7 m + 2 ^ 5 * p_ge 8 m))))) +
      2 * cardV 8 m := hd
  have hlow := q_eu_od_odd_lower m (by omega)
  -- Scale = 1000000
  have hj2 : 2 ^ 0 * p_ge 3 m * 1000000 ≤ 55960 * p m :=
    lem1_scaled (s := 3) (T := 64) (m0 := 2400) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj3 : 2 ^ 1 * p_ge 4 m * 1000000 ≤ 10460 * p m :=
    lem1_scaled (s := 4) (T := 67) (m0 := 2400) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj4 : 2 ^ 2 * p_ge 5 m * 1000000 ≤ 3800 * p m :=
    lem1_scaled (s := 5) (T := 62) (m0 := 2400) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj5 : 2 ^ 3 * p_ge 6 m * 1000000 ≤ 2180 * p m :=
    lem1_scaled (s := 6) (T := 62) (m0 := 2400) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj6 : 2 ^ 4 * p_ge 7 m * 1000000 ≤ 1740 * p m :=
    lem1_scaled (s := 7) (T := 60) (m0 := 2400) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hj7 : 2 ^ 5 * p_ge 8 m * 1000000 ≤ 1720 * p m :=
    lem1_scaled (s := 8) (T := 60) (m0 := 2400) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide)
  have hv : 2 * cardV 8 m * 1000000 ≤ 110820 * p m :=
    lem2_scaled (J := 8) (T := 40) (m0 := 2400) (by omega) (by omega) (by omega) hm
      (by decide) (by decide) (by decide) (by decide)
  -- Lemma 3 for r = m - 1 and r = m (both ≥ r0 = 2399) with S = 49, D = 9
  have hl3_m1 : p_ge 2 (m - 1) * 1000000 ≤ 114455 * p (m - 1) :=
    lem3_ge2_scaled_D9 (r0 := 2399) (S := 49) (r := m - 1) (scale := 1000000)
      (c0 := 111112) (c1 := 1) (c2 := 1) (c3 := 1) (c4 := 1)
      (c5 := 1) (c6 := 1) (c7 := 5) (c8 := 3332)
      (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hl3_m : p_ge 2 m * 1000000 ≤ 114455 * p m :=
    lem3_ge2_scaled_D9 (r0 := 2399) (S := 49) (r := m) (scale := 1000000)
      (c0 := 111112) (c1 := 1) (c2 := 1) (c3 := 1) (c4 := 1)
      (c5 := 1) (c6 := 1) (c7 := 5) (c8 := 3332)
      (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hl3_m1' : p_ge 2 (m - 1) * 1000000 ≤ 114455 * p m :=
    Nat.le_trans hl3_m1 (Nat.mul_le_mul_left 114455 (p_mono (by omega)))
  -- m / p m ≤ 100 / 1000000
  have hmp : m * 1000000 ≤ 100 * p m := by
    let Dpow := 2399 ^ 47
    have h1 : m * Dpow ≤ fact 49 * fact 48 * p m :=
      m_over_p_bound 2399 49 m (by omega) (by omega) (by omega)
    have hcap : fact 49 * fact 48 * 1000000 ≤ 100 * Dpow := by decide
    have hpos : 0 < Dpow := Nat.pow_pos (by omega)
    have hstep : m * 1000000 * Dpow ≤ 100 * p m * Dpow := by
      calc m * 1000000 * Dpow
          = (m * Dpow) * 1000000 := by rw [Nat.mul_right_comm]
        _ ≤ (fact 49 * fact 48 * p m) * 1000000 := Nat.mul_le_mul_right 1000000 h1
        _ = (fact 49 * fact 48 * 1000000) * p m := by rw [Nat.mul_right_comm]
        _ ≤ (100 * Dpow) * p m := Nat.mul_le_mul_right (p m) hcap
        _ = 100 * p m * Dpow := by rw [Nat.mul_right_comm]
    exact le_of_mul_le_mul_right' hstep hpos
  have hsum_q : 5 * q_od_eu_A (2 * m + 1) * 1000000 ≤
      (5 * 114455 + 5 * (55960 + 10460 + 3800 + 2180 + 1740 + 1720 + 110820)) * p m := by
    have hmul := Nat.mul_le_mul_right 1000000 (Nat.mul_le_mul_left 5 hd')
    simp only [Nat.mul_add, Nat.add_mul] at hmul
    omega
  have hp_pos := p_pos_of_pos m
  -- 5 * 114455 + 5 * 186680 + 4 * 114455 + 100 = 1963595 < 2000000!
  omega

end PartitionParity
