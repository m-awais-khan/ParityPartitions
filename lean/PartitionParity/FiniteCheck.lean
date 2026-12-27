/-
  Pure-kernel finite verification (ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`):
    - Part A: Unreduced signed polynomials `G_raw`, `H_raw` and their pure-GMP
      base-`2^256` packed evaluators `Gpk`, `Hpk`, `HpkMod`, with symbolic
      coefficient-sum headroom bounds (`2^s` and `2^(2K)`).
    - Part B: Medium range (`60 ≤ m < 2000` even, `60 ≤ m < 2400` odd) via
      8 Kronecker-packed base-`2^256` polynomial identities (`rfl`) +
      3 leaf-by-leaf balanced `PTree` verifiers (`rfl`).
    - Part C: Small range (`m < 60`) via exact base-`2^256` certificates mod `B^60`
      (`rfl`) + `Prop1.q_eu_od_odd_formula` + `checkSmall60` (`decide`).

  Pure Lean 4.14.0 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Transfer
import PartitionParity.Prop1
import PartitionParity.TailTheorems
import PartitionParity.Kronecker
import PartitionParity.Pentagonal
import PartitionParity.FiniteData

namespace PartitionParity

/-! ## Part A: Pure-GMP Packed Evaluators (`Gpk`, `Hpk`, `HpkMod`) -/

theorem pack_nil : pack [] = 0 := rfl
theorem pack_one : pack [1] = 1 := rfl

theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
  have h2 : 0 < 2 ^ a := Nat.pow_pos (by omega)
  rw [Nat.pow_succ] at h1; omega

theorem pack_replicate_zero (d : Nat) : pack (List.replicate d 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, pack, ih]

theorem pack_polyShift (d : Nat) (P : List Nat) :
    pack (polyShift d P) = pack P * B ^ d := by
  unfold polyShift
  rw [pack_append, pack_replicate_zero, List.length_replicate, Nat.zero_add, Nat.mul_comm]

theorem sum_zipAdd (xs ys : List Nat) : (zipAdd xs ys).sum = xs.sum + ys.sum := by
  induction xs generalizing ys with
  | nil => simp [zipAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipAdd]
    | cons y ys => simp only [zipAdd, List.sum_cons, ih ys]; omega

theorem sum_polyShift (d : Nat) (P : List Nat) : (polyShift d P).sum = P.sum := by
  unfold polyShift
  rw [sum_append, sum_replicate, Nat.mul_zero, Nat.zero_add]

theorem sum_scaleList (c : Nat) (ys : List Nat) : (scaleList c ys).sum = c * ys.sum := by
  induction ys with
  | nil => simp [scaleList]
  | cons y ys ih => simp only [scaleList, List.map_cons, List.sum_cons, Nat.mul_add]; rw [← ih]; rfl

theorem sum_convList (xs ys : List Nat) : (convList xs ys).sum = xs.sum * ys.sum := by
  induction xs with
  | nil => simp [convList]
  | cons x xs ih =>
    simp only [convList, sum_zipAdd, sum_scaleList, List.sum_cons, Nat.zero_add, ih, Nat.add_mul]

/-- Unreduced signed polynomial for `p_ge (s + 1)`: `\prod_{k=1}^s (1 - x^k)`. -/
def G_raw : Nat → List Nat × List Nat
  | 0 => ([1], [])
  | s + 1 =>
    let (P, Q) := G_raw s
    (zipAdd P (polyShift (s + 1) Q), zipAdd Q (polyShift (s + 1) P))

theorem G_raw_spec (s : Nat) : Rep p (p_ge (s + 1)) (G_raw s).1 (G_raw s).2 := by
  induction s with
  | zero =>
    intro n; rw [p_ge_one]; exact Rep_self p n
  | succ s ih =>
    unfold G_raw
    intro n
    have hstep := p_ge_step (s + 1) n (by omega)
    have h1 := ih n
    rw [evalConv_zipAdd, evalConv_zipAdd, evalConv_polyShift, evalConv_polyShift]
    by_cases hle : s + 1 ≤ n
    · simp only [hle, ↓reduceIte] at hstep ⊢
      have h2 := ih (n - (s + 1))
      omega
    · simp only [hle, ↓reduceIte] at hstep ⊢; omega

theorem G_raw_sum (s : Nat) : (G_raw s).1.sum + (G_raw s).2.sum = 2 ^ s := by
  induction s with
  | zero => simp [G_raw]
  | succ s ih =>
    simp only [G_raw, sum_zipAdd, sum_polyShift, Nat.pow_succ]
    omega

theorem subPoly_sum (delta k : Nat) : (subPoly delta k).1.sum + (subPoly delta k).2.sum = 2 ^ k := by
  induction k with
  | zero => simp [subPoly]
  | succ k ih =>
    simp only [subPoly]
    by_cases h0 : delta = 0
    · subst h0; simp only [↓reduceIte, sum_zipAdd, sum_polyShift, Nat.pow_succ]; omega
    · simp only [h0, ↓reduceIte, sum_zipAdd, sum_polyShift, Nat.pow_succ]; omega

/-- Unreduced signed polynomial for `Q_head K delta`. -/
def H_raw : Nat → Nat → List Nat × List Nat
  | 0, _ => ([], [])
  | K + 1, delta =>
    let (hp, hn) := H_raw K delta
    let j := K + 1
    let G := G_raw j
    let act := if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1
    let sa := polyShift j act
    (zipAdd hp (convList sa G.1), zipAdd hn (convList sa G.2))

theorem H_raw_spec (K delta : Nat) (hd : delta ≤ 1) :
    Rep p (Q_head K delta) (H_raw K delta).1 (H_raw K delta).2 := by
  induction K with
  | zero =>
    intro m; rw [Q_head_eq_sum_layers]; simp [H_raw, evalConv]
  | succ K ih =>
    have hlayer : Rep p (Q_layer (K + 1) delta)
        (convList (polyShift (K + 1) (if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1)) (G_raw (K + 1)).1)
        (convList (polyShift (K + 1) (if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1)) (G_raw (K + 1)).2) := by
      intro m
      rw [Q_layer_eq_evalConv (K + 1) delta m (by omega) hd]
      exact Rep_conv _ (G_raw_spec (K + 1)) m
    intro m
    have hsum : Q_head (K + 1) delta m = Q_head K delta m + Q_layer (K + 1) delta m := by
      rw [Q_head_eq_sum_layers, Q_head_eq_sum_layers, List.range_succ, List.map_append, sum_append,
          List.map_singleton, sum_singleton]
    rw [hsum]
    exact Rep_add ih hlayer m

theorem H_raw_sum (K delta : Nat) :
    (H_raw K delta).1.sum + (H_raw K delta).2.sum ≤ 2 ^ (2 * K) := by
  induction K with
  | zero => simp [H_raw]
  | succ K ih =>
    simp only [H_raw, sum_zipAdd, sum_convList, sum_polyShift]
    have hG := G_raw_sum (K + 1)
    have hS := subPoly_sum delta K
    have hact_le : (if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1).sum ≤ 2 ^ K := by
      by_cases h0 : delta = 0
      · subst h0; simp only [↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]; omega
    have hmul : (if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1).sum * (G_raw (K + 1)).1.sum +
        (if delta = 0 then (subPoly delta K).2 else (subPoly delta K).1).sum * (G_raw (K + 1)).2.sum ≤
        2 ^ K * 2 ^ (K + 1) := by
      rw [← Nat.mul_add, hG]
      exact Nat.mul_le_mul_right _ hact_le
    have hpow1 : 2 ^ K * 2 ^ (K + 1) = 2 * 2 ^ (2 * K) := by
      rw [← Nat.pow_add, show K + (K + 1) = 2 * K + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (2 * (K + 1)) = 4 * 2 ^ (2 * K) := by
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      omega
    omega

/-- Pure-GMP packed evaluator for `G_raw s` (no list reduction!). -/
def Gpk : Nat → Nat × Nat
  | 0 => (1, 0)
  | s + 1 =>
    let (gp, gn) := Gpk s
    let ps := powB (s + 1)
    (gp + gn * ps, gn + gp * ps)

theorem G_raw_pack (s : Nat) (hs : s < 8000) :
    pack (G_raw s).1 = (Gpk s).1 ∧ pack (G_raw s).2 = (Gpk s).2 := by
  induction s with
  | zero => simp [G_raw, Gpk, pack]
  | succ s ih =>
    have ⟨h1, h2⟩ := ih (by omega)
    simp only [G_raw, Gpk, pack_zipAdd, pack_polyShift, powB_eq_pow (s + 1) (by omega), h1, h2]
    exact ⟨trivial, trivial⟩

/-- Pure-GMP packed loop computing `(H_raw K, G_raw K, subPoly delta K)` simultaneously. -/
def HpkLoop (delta : Nat) : Nat → Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (0, 0, 1, 0, 1, 0)
  | k + 1 =>
    let (hp, hn, gp, gn, sev, sod) := HpkLoop delta k
    let j := k + 1
    let pj := powB j
    let gp' := gp + gn * pj
    let gn' := gn + gp * pj
    let act := if delta = 0 then sod else sev
    let sa := act * pj
    let hp' := hp + sa * gp'
    let hn' := hn + sa * gn'
    let pj1 := powB (j + 1)
    let (sev', sod') :=
      if delta = 0 then (sev + sod * pj, sod + sev * pj1)
      else (sev + sod * pj1, sod + sev * pj)
    (hp', hn', gp', gn', sev', sod')

def Hpk (K delta : Nat) : Nat × Nat :=
  let res := HpkLoop delta K
  (res.1, res.2.1)

theorem H_raw_pack (K delta : Nat) (hK : K < 4000) :
    let res := HpkLoop delta K
    pack (H_raw K delta).1 = res.1 ∧
    pack (H_raw K delta).2 = res.2.1 ∧
    pack (G_raw K).1 = res.2.2.1 ∧
    pack (G_raw K).2 = res.2.2.2.1 ∧
    pack (subPoly delta K).1 = res.2.2.2.2.1 ∧
    pack (subPoly delta K).2 = res.2.2.2.2.2 := by
  induction K with
  | zero =>
    simp [HpkLoop, H_raw, G_raw, subPoly, pack]
  | succ k ih =>
    rcases ih (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hpj : powB (k + 1) = B ^ (k + 1) := powB_eq_pow (k + 1) (by omega)
    have hpj1 : powB (k + 1 + 1) = B ^ (k + 1 + 1) := powB_eq_pow (k + 1 + 1) (by omega)
    simp only [HpkLoop, H_raw, G_raw, subPoly, pack_zipAdd, pack_convList, pack_polyShift, hpj, hpj1]
    by_cases h0 : delta = 0
    · subst h0
      simp only [↓reduceIte, pack_zipAdd, pack_polyShift, h1, h2, h3, h4, h5, h6]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    · simp only [h0, ↓reduceIte, pack_zipAdd, pack_polyShift, h1, h2, h3, h4, h5, h6]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Modular pure-GMP packed loop (takes `% M` at each step, fast for `K = 59`, `M = B^60`). -/
def HpkLoopMod (M delta : Nat) : Nat → Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (0, 0, 1, 0, 1, 0)
  | k + 1 =>
    let (hp, hn, gp, gn, sev, sod) := HpkLoopMod M delta k
    let j := k + 1
    let pj := powB j
    let gp' := (gp + gn * pj) % M
    let gn' := (gn + gp * pj) % M
    let act := if delta = 0 then sod else sev
    let sa := (act * pj) % M
    let hp' := (hp + sa * gp') % M
    let hn' := (hn + sa * gn') % M
    let pj1 := powB (j + 1)
    let (sev', sod') :=
      if delta = 0 then ((sev + sod * pj) % M, (sod + sev * pj1) % M)
      else ((sev + sod * pj1) % M, (sod + sev * pj) % M)
    (hp', hn', gp', gn', sev', sod')

def HpkMod (N K delta : Nat) : Nat × Nat :=
  let res := HpkLoopMod (powB N) delta K
  (res.1, res.2.1)

theorem mod_add_congr {a a' b b' M : Nat} (ha : a % M = a' % M) (hb : b % M = b' % M) :
    (a + b) % M = (a' + b') % M := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem mod_mul_congr {a a' b b' M : Nat} (ha : a % M = a' % M) (hb : b % M = b' % M) :
    (a * b) % M = (a' * b') % M := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

theorem HpkLoopMod_eq (M delta K : Nat) :
    let r1 := HpkLoopMod M delta K
    let r2 := HpkLoop delta K
    r1.1 % M = r2.1 % M ∧
    r1.2.1 % M = r2.2.1 % M ∧
    r1.2.2.1 % M = r2.2.2.1 % M ∧
    r1.2.2.2.1 % M = r2.2.2.2.1 % M ∧
    r1.2.2.2.2.1 % M = r2.2.2.2.2.1 % M ∧
    r1.2.2.2.2.2 % M = r2.2.2.2.2.2 % M := by
  induction K with
  | zero => simp [HpkLoopMod, HpkLoop]
  | succ k ih =>
    rcases hr1 : HpkLoopMod M delta k with ⟨hp1, hn1, gp1, gn1, sev1, sod1⟩
    rcases hr2 : HpkLoop delta k with ⟨hp2, hn2, gp2, gn2, sev2, sod2⟩
    rw [hr1, hr2] at ih
    rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [HpkLoopMod, HpkLoop, hr1, hr2]
    have hgp : (gp1 + gn1 * powB (k + 1)) % M % M = (gp2 + gn2 * powB (k + 1)) % M := by
      rw [Nat.mod_mod]; exact mod_add_congr h3 (mod_mul_congr h4 rfl)
    have hgn : (gn1 + gp1 * powB (k + 1)) % M % M = (gn2 + gp2 * powB (k + 1)) % M := by
      rw [Nat.mod_mod]; exact mod_add_congr h4 (mod_mul_congr h3 rfl)
    by_cases h0 : delta = 0
    · simp only [h0, ↓reduceIte]
      have hsa : (sod1 * powB (k + 1)) % M % M = (sod2 * powB (k + 1)) % M := by
        rw [Nat.mod_mod]; exact mod_mul_congr h6 rfl
      refine ⟨?_, ?_, hgp, hgn, ?_, ?_⟩
      · rw [Nat.mod_mod]; exact mod_add_congr h1 (mod_mul_congr hsa hgp)
      · rw [Nat.mod_mod]; exact mod_add_congr h2 (mod_mul_congr hsa hgn)
      · rw [Nat.mod_mod]; exact mod_add_congr h5 (mod_mul_congr h6 rfl)
      · rw [Nat.mod_mod]; exact mod_add_congr h6 (mod_mul_congr h5 rfl)
    · simp only [h0, ↓reduceIte]
      have hsa : (sev1 * powB (k + 1)) % M % M = (sev2 * powB (k + 1)) % M := by
        rw [Nat.mod_mod]; exact mod_mul_congr h5 rfl
      refine ⟨?_, ?_, hgp, hgn, ?_, ?_⟩
      · rw [Nat.mod_mod]; exact mod_add_congr h1 (mod_mul_congr hsa hgp)
      · rw [Nat.mod_mod]; exact mod_add_congr h2 (mod_mul_congr hsa hgn)
      · rw [Nat.mod_mod]; exact mod_add_congr h5 (mod_mul_congr h6 rfl)
      · rw [Nat.mod_mod]; exact mod_add_congr h6 (mod_mul_congr h5 rfl)

theorem HpkMod_spec (N K delta : Nat) (hN : N < 8192) (hK : K < 4000) :
    (HpkMod N K delta).1 % B ^ N = pack (H_raw K delta).1 % B ^ N ∧
    (HpkMod N K delta).2 % B ^ N = pack (H_raw K delta).2 % B ^ N := by
  have h1 := HpkLoopMod_eq (powB N) delta K
  have h2 := H_raw_pack K delta hK
  have hp : powB N = B ^ N := powB_eq_pow N hN
  unfold HpkMod
  rw [hp] at h1
  exact ⟨by rw [← hp]; exact (by rw [hp]; exact h1.1.trans (congrArg (· % B ^ N) h2.1.symm)),
         by rw [← hp]; exact (by rw [hp]; exact h1.2.1.trans (congrArg (· % B ^ N) h2.2.1.symm))⟩

/-! ## Part B: Medium Range (`60 ≤ m < 2400`) via Pure-Kernel Kronecker `rfl` -/

def phiPosPk : Nat := packSparse (phiPosTerms 4800)
def phiNegPk : Nat := packSparse (phiNegTerms 4800)
def thetaPk  : Nat := packSparse (thetaTerms 4800)

-- 1. Tree word-bound certificates (`rfl`, depth 9-10 balanced trees):
theorem hB_P     : P_tree.checkBound (2 ^ 244) = true := rfl
theorem hB_Plo   : P_lo_tree.checkBound (2 ^ 170) = true := rfl
theorem hB_Psh4  : P_shift4_tree.checkBound (2 ^ 170) = true := rfl
theorem hB_C     : C_tree.checkBound (2 ^ 248) = true := rfl
theorem hB_Uev   : Uev_tree.checkBound (2 ^ 125) = true := rfl
theorem hB_Uod   : Uod_tree.checkBound (2 ^ 125) = true := rfl
theorem hB_Pge25 : Pge25_tree.checkBound (2 ^ 114) = true := rfl
theorem hB_Qev   : Qev_tree.checkBound (2 ^ 170) = true := rfl
theorem hB_Qod   : Qod_tree.checkBound (2 ^ 170) = true := rfl
theorem hB_Tev   : TailEv_tree.checkBound (2 ^ 170) = true := rfl
theorem hB_Tod   : TailOd_tree.checkBound (2 ^ 170) = true := rfl

-- 2. The 8 Kronecker base-2^256 polynomial certificates (`rfl`, zero `native_decide`!):
theorem hK_pent :
    (P_tree.eval * phiPosPk) % powB 4800 = (1 + P_tree.eval * phiNegPk) % powB 4800 := rfl

theorem hK_frob :
    C_tree.eval = (P_tree.eval * thetaPk) % powB 4800 := rfl

theorem hK_sh4 :
    P_shift4_tree.eval = (P_lo_tree.eval * b4) % powB 2400 := rfl

theorem hK_pge25 :
    (Pge25_tree.eval + P_lo_tree.eval * (Gpk 24).2) % powB 2400 =
    (P_lo_tree.eval * (Gpk 24).1) % powB 2400 := rfl

theorem hK_qev :
    (Qev_tree.eval + P_lo_tree.eval * (Hpk 23 0).2) % powB 2400 =
    (P_lo_tree.eval * (Hpk 23 0).1) % powB 2400 := rfl

theorem hK_qod :
    (Qod_tree.eval + P_lo_tree.eval * (Hpk 23 1).2) % powB 2400 =
    (P_lo_tree.eval * (Hpk 23 1).1) % powB 2400 := rfl

theorem hK_tev :
    TailEv_tree.eval = (Pge25_tree.eval * Uev_tree.eval) % powB 2400 := rfl

theorem hK_tod :
    TailOd_tree.eval = (Pge25_tree.eval * Uod_tree.eval) % powB 2400 := rfl

-- 3. The 3 leaf-by-leaf balanced tree inequality certificates (`rfl`):
theorem hT_c  : checkCvsU 0 C_tree Uev_tree Uod_tree = true := rfl
theorem hT_ev : checkEvenBound 0 P_lo_tree Qev_tree TailEv_tree = true := rfl
theorem hT_od : checkOddBound 0 P_lo_tree P_shift4_tree Qod_tree TailOd_tree = true := rfl

-- 4. Tiny sparse-series sum bounds (`decide` on lists of length ≤ 100):
theorem hSum_phiPos : ((phiPosTerms 4800).map Prod.snd).sum ≤ 100 := by decide
theorem hSum_phiNeg : ((phiNegTerms 4800).map Prod.snd).sum ≤ 100 := by decide
theorem hSum_theta  : ((thetaTerms 4800).map Prod.snd).sum ≤ 200 := by decide

theorem sparseToList_sum_le (terms : List (Nat × Nat)) (N : Nat) :
    (sparseToList terms N).sum ≤ (terms.map Prod.snd).sum := by
  induction terms with
  | nil =>
    simp only [sparseToList, List.filter_nil, List.map_nil, List.sum_nil]
    have hz : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]
    rw [hz]; exact Nat.le_refl 0
  | cons t ts ih =>
    unfold sparseToList at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∀ l : List Nat, l.Nodup →
        (l.map (fun i => ((List.filter (fun p => p.1 == i) (t :: ts)).map Prod.snd).sum)).sum ≤
        t.2 + (l.map (fun i => ((List.filter (fun p => p.1 == i) ts).map Prod.snd).sum)).sum := by
      intro l hnd; induction l with
      | nil => simp
      | cons a r ihr =>
        have ⟨hanot, hrnd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons]
        by_cases heq : t.1 = a
        · subst heq
          have hrest : (r.map (fun i => ((List.filter (fun p => p.1 == i) (t :: ts)).map Prod.snd).sum)).sum =
              (r.map (fun i => ((List.filter (fun p => p.1 == i) ts).map Prod.snd).sum)).sum := by
            congr 1; apply List.map_congr_left; intro i hi
            have hne : (t.1 == i) = false := by simp [show t.1 ≠ i from fun h => hanot (h ▸ hi)]
            rw [List.filter_cons, hne]; rfl
          simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hrest]; omega
        · have hne : (t.1 == a) = false := by simp [heq]
          have hsub := ihr hrnd
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have h1 := hsplit (List.range N) (nodup_range' N)
    omega

theorem list_sum_le_len_mul {xs : List Nat} {bnd : Nat} (h : ∀ x ∈ xs, x ≤ bnd) :
    xs.sum ≤ xs.length * bnd := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-! ### Decoding Witness Trees to Exact Partition Functions -/

theorem P_tree_eq_p : ∀ n < 4800, P_tree.toList.getD n 0 = p n := by
  have hP := P_tree.checkBound_sound (2 ^ 244) (Nat.pow_le_pow_right (by omega) (by omega)) hB_P
  have hPhiP := packSparse_eq_pack (phiPosTerms 4800) 4800 (by omega) (phiPosTerms_lt 4800 (by omega))
  have hPhiN := packSparse_eq_pack (phiNegTerms 4800) 4800 (by omega) (phiNegTerms_lt 4800)
  have hmod : (pack [] + pack (sparseToList (phiPosTerms 4800) 4800) * pack P_tree.toList) % B ^ 4800 =
      (pack [1] + pack (sparseToList (phiNegTerms 4800) 4800) * pack P_tree.toList) % B ^ 4800 := by
    have hk := hK_pent
    rw [hP.1, powB_eq_pow 4800 (by omega)] at hk
    unfold phiPosPk phiNegPk at hk
    rw [hPhiP, hPhiN] at hk
    rw [pack_nil, pack_one, Nat.zero_add,
        Nat.mul_comm (pack (sparseToList (phiPosTerms 4800) 4800)),
        Nat.mul_comm (pack (sparseToList (phiNegTerms 4800) 4800))]
    exact hk
  have hheadL : ∀ i < 4800, [].getD i 0 + evalConvList (sparseToList (phiPosTerms 4800) 4800) P_tree.toList i < B := by
    intro i _
    have h1 := evalConvList_le_sum_mul (sparseToList (phiPosTerms 4800) 4800) P_tree.toList (2 ^ 244)
      (fun x hx => Nat.le_of_lt (hP.2 x hx)) i
    have h2 : (sparseToList (phiPosTerms 4800) 4800).sum ≤ 100 :=
      Nat.le_trans (sparseToList_sum_le _ _) hSum_phiPos
    have h3 : 100 * 2 ^ 244 < B := by
      have : 100 < 2 ^ 12 := by decide
      have hm : 100 * 2 ^ 244 < 2 ^ 12 * 2 ^ 244 := Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega))
      rw [← Nat.pow_add] at hm; exact hm
    have h4 := Nat.mul_le_mul_right (2 ^ 244) h2
    rw [List.getD_nil, Nat.zero_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h4) h3
  have hheadR : ∀ i < 4800, [1].getD i 0 + evalConvList (sparseToList (phiNegTerms 4800) 4800) P_tree.toList i < B := by
    intro i _
    have h1 := evalConvList_le_sum_mul (sparseToList (phiNegTerms 4800) 4800) P_tree.toList (2 ^ 244)
      (fun x hx => Nat.le_of_lt (hP.2 x hx)) i
    have h2 : (sparseToList (phiNegTerms 4800) 4800).sum ≤ 100 :=
      Nat.le_trans (sparseToList_sum_le _ _) hSum_phiNeg
    have h3 : 1 + 100 * 2 ^ 244 < B := by
      have hlt1 : 101 < 2 ^ 12 := by decide
      have hm : 101 * 2 ^ 244 < 2 ^ 12 * 2 ^ 244 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos (by omega))
      rw [← Nat.pow_add] at hm
      have hp : 1 ≤ 2 ^ 244 := Nat.pow_pos (by omega)
      have hle : 1 + 100 * 2 ^ 244 ≤ 101 * 2 ^ 244 := by
        rw [show 101 = 1 + 100 from rfl, Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right hp _
      exact Nat.lt_of_le_of_lt hle hm
    have h4 := Nat.mul_le_mul_right (2 ^ 244) h2
    have h1get : [1].getD i 0 ≤ 1 := by cases i <;> simp
    exact Nat.lt_of_le_of_lt (Nat.add_le_add h1get (Nat.le_trans h1 h4)) h3
  have hext := extract_poly_eq hmod hheadL hheadR
  have hrec : ∀ n < 4800,
      evalSparse (phiPosTerms 4800) (fun k => P_tree.toList.getD k 0) n =
      (if n = 0 then 1 else 0) + evalSparse (phiNegTerms 4800) (fun k => P_tree.toList.getD k 0) n := by
    intro n hn
    have h := hext n hn
    rw [evalConvList_sparseToList (phiPosTerms 4800) 4800 P_tree.toList n hn (phiPosTerms_lt 4800 (by omega)),
        evalConvList_sparseToList (phiNegTerms 4800) 4800 P_tree.toList n hn (phiNegTerms_lt 4800)] at h
    have h1get : [1].getD n 0 = if n = 0 then 1 else 0 := by cases n <;> simp
    rw [List.getD_nil, Nat.zero_add, h1get] at h
    exact h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have h1 := hrec n hn
    have h2 := pentagonal_identity 4800 n hn
    unfold phiPosTerms at h1 h2
    simp only [evalSparse, List.map_cons, List.sum_cons, Nat.zero_le, ↓reduceIte, Nat.one_mul, Nat.sub_zero] at h1 h2
    have htail_eq : ∀ (ts : List (Nat × Nat)), (∀ tc ∈ ts, 1 ≤ tc.1) →
        evalSparse ts (fun k => P_tree.toList.getD k 0) n = evalSparse ts p n := by
      intro ts hpos; unfold evalSparse; apply congrArg List.sum; apply List.map_congr_left; intro tc htc
      have h1' := hpos tc htc
      by_cases hle : tc.1 ≤ n
      · simp only [hle, ↓reduceIte, ih (n - tc.1) (by omega) (by omega)]
      · simp [hle]
    have hgo_pos : ∀ (wantEven : Bool), ∀ tc ∈ phiTermsGo 4800 1 wantEven 4800, 1 ≤ tc.1 := by
      intro w tc htc
      have h2' := phiTermsGo_snd 4800 1 w 4800 tc htc
      have htc' : (tc.1, 1) ∈ phiTermsGo 4800 1 w 4800 := by cases tc; simp at h2'; subst h2'; exact htc
      rcases (phiTermsGo_mem_iff 4800 1 (by omega) w 4800 (by omega) tc.1).mp htc' with ⟨_, t, ht, _, h12⟩
      rcases h12 with h1' | h2''
      · have := pent_ge_idx t; omega
      · have := pent_ge_idx t; have := (pent_strict_mono t ht).1; omega
    have htp := htail_eq (phiTermsGo 4800 1 true 4800) (hgo_pos true)
    have htn := htail_eq (phiNegTerms 4800) (hgo_pos false)
    change P_tree.toList.getD n 0 + evalSparse (phiTermsGo 4800 1 true 4800) (fun k => P_tree.toList.getD k 0) n =
        (if n = 0 then 1 else 0) + evalSparse (phiNegTerms 4800) (fun k => P_tree.toList.getD k 0) n at h1
    change p n + evalSparse (phiTermsGo 4800 1 true 4800) p n =
        (if n = 0 then 1 else 0) + evalSparse (phiNegTerms 4800) p n at h2
    rw [htp, htn] at h1
    exact Nat.add_right_cancel (h1.trans h2.symm)

theorem P_lo_eq_p : ∀ m < 2400, P_lo_tree.toList.getD m 0 = p m := by
  intro m hm
  have hlen : P_lo_tree.toList.length = 2400 := by
    rw [PTree.toList_length]; exact (by decide : P_lo_tree.len = 2400)
  have h1 := P_tree_eq_p m (by omega)
  have hsp : P_tree.toList = P_lo_tree.toList ++ P_hi_tree.toList := rfl
  rw [hsp, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hm),
      ← List.getD_eq_getElem?_getD] at h1
  exact h1

theorem P_shift4_eq_p : ∀ m < 2400, 4 ≤ m → P_shift4_tree.toList.getD m 0 = p (m - 4) := by
  have hPlo := P_lo_tree.checkBound_sound (2 ^ 170) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Plo
  have hSh4 := P_shift4_tree.checkBound_sound (2 ^ 170) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Psh4
  have hlen : P_shift4_tree.toList.length ≤ 2400 := by
    rw [PTree.toList_length]; exact (by decide : P_shift4_tree.len ≤ 2400)
  have heq : pack P_shift4_tree.toList = (pack P_lo_tree.toList * B ^ 4) % B ^ 2400 := by
    have hk := hK_sh4
    rw [hSh4.1, hPlo.1, b4_eq, powB_eq_pow 2400 (by omega)] at hk
    exact hk
  have hlt1 : ∀ x ∈ P_shift4_tree.toList, x < B := fun x hx =>
    Nat.lt_of_lt_of_le (hSh4.2 x hx) (Nat.pow_le_pow_right (by omega) (by omega))
  have hlt2 : ∀ x ∈ P_lo_tree.toList, x < B := fun x hx =>
    Nat.lt_of_lt_of_le (hPlo.2 x hx) (Nat.pow_le_pow_right (by omega) (by omega))
  intro m hm h4
  rw [extract_shift4_eq heq hlt1 hlen hlt2 m hm h4, P_lo_eq_p (m - 4) (by omega)]

theorem C_tree_eq_frobC : ∀ n < 4800, C_tree.toList.getD n 0 = evalSparse (thetaTerms 4800) p n := by
  have hP := P_tree.checkBound_sound (2 ^ 244) (Nat.pow_le_pow_right (by omega) (by omega)) hB_P
  have hC := C_tree.checkBound_sound (2 ^ 248) (Nat.pow_le_pow_right (by omega) (by omega)) hB_C
  have hTh := packSparse_eq_pack (thetaTerms 4800) 4800 (by omega) (thetaTerms_lt 4800 (by omega))
  have hlen : C_tree.toList.length ≤ 4800 := by
    rw [PTree.toList_length]; exact (by decide : C_tree.len ≤ 4800)
  have heq : pack C_tree.toList = (pack (sparseToList (thetaTerms 4800) 4800) * pack P_tree.toList) % B ^ 4800 := by
    have hk := hK_frob
    rw [hC.1, hP.1, powB_eq_pow 4800 (by omega)] at hk
    unfold thetaPk at hk; rw [hTh] at hk
    rw [Nat.mul_comm (pack (sparseToList (thetaTerms 4800) 4800))]
    exact hk
  have hR : ∀ i < 4800, evalConvList (sparseToList (thetaTerms 4800) 4800) P_tree.toList i < B := by
    intro i _
    have h1 := evalConvList_le_sum_mul (sparseToList (thetaTerms 4800) 4800) P_tree.toList (2 ^ 244)
      (fun x hx => Nat.le_of_lt (hP.2 x hx)) i
    have h2 : (sparseToList (thetaTerms 4800) 4800).sum ≤ 200 :=
      Nat.le_trans (sparseToList_sum_le _ _) hSum_theta
    have h3 : 200 * 2 ^ 244 < B := by
      have : 200 < 2 ^ 12 := by decide
      have hm : 200 * 2 ^ 244 < 2 ^ 12 * 2 ^ 244 := Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega))
      rw [← Nat.pow_add] at hm; exact hm
    have h4 := Nat.mul_le_mul_right (2 ^ 244) h2
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h4) h3
  have hC_lt : ∀ x ∈ C_tree.toList, x < B := fun x hx =>
    Nat.lt_of_lt_of_le (hC.2 x hx) (Nat.pow_le_pow_right (by omega) (by omega))
  intro n hn
  rw [extract_mul_eq heq hC_lt hlen hR n hn,
      evalConvList_sparseToList (thetaTerms 4800) 4800 P_tree.toList n hn (thetaTerms_lt 4800 (by omega))]
  unfold evalSparse; apply congrArg List.sum; apply List.map_congr_left; intro tc _
  by_cases hle : tc.1 ≤ n
  · simp only [hle, ↓reduceIte, P_tree_eq_p (n - tc.1) (by omega)]
  · simp [hle]

/-- Generic helper: decode a signed polynomial witness `W` from a pure-GMP packed identity. -/
theorem decode_spoly_witness {W : PTree} {f : Nat → Nat} {P Q : List Nat} {Ppk Qpk wbnd sumbnd : Nat}
    (hRep : Rep p f P Q)
    (hW : W.checkBound wbnd = true)
    (hPpk : pack P = Ppk) (hQpk : pack Q = Qpk)
    (hPsum : P.sum ≤ sumbnd) (hQsum : Q.sum ≤ sumbnd)
    (hhead : wbnd + sumbnd * 2 ^ 170 < B)
    (hK : (W.eval + P_lo_tree.eval * Qpk) % powB 2400 =
          (P_lo_tree.eval * Ppk) % powB 2400) :
    ∀ m < 2400, W.toList.getD m 0 = f m := by
  have hwb : wbnd ≤ B := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right wbnd _) hhead)
  have hWs := W.checkBound_sound wbnd hwb hW
  have hPlo := P_lo_tree.checkBound_sound (2 ^ 170) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Plo
  have hmod : (pack W.toList + pack Q * pack P_lo_tree.toList) % B ^ 2400 =
      (pack [] + pack P * pack P_lo_tree.toList) % B ^ 2400 := by
    rw [hWs.1, hPlo.1, ← hQpk, ← hPpk, powB_eq_pow 2400 (by omega)] at hK
    rw [pack_nil, Nat.zero_add, Nat.mul_comm (pack Q), Nat.mul_comm (pack P)]
    exact hK
  have hL : ∀ i < 2400, W.toList.getD i 0 + evalConvList Q P_lo_tree.toList i < B := by
    intro i _
    have h1 := evalConvList_le_sum_mul Q P_lo_tree.toList (2 ^ 170) (fun x hx => Nat.le_of_lt (hPlo.2 x hx)) i
    have h2 := Nat.mul_le_mul_right (2 ^ 170) hQsum
    have hw : W.toList.getD i 0 ≤ wbnd := by
      by_cases hlt : i < W.toList.length
      · have : W.toList.getD i 0 ∈ W.toList := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
        exact Nat.le_of_lt (hWs.2 _ this)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
    exact Nat.lt_of_le_of_lt (Nat.add_le_add hw (Nat.le_trans h1 h2)) hhead
  have hR : ∀ i < 2400, [].getD i 0 + evalConvList P P_lo_tree.toList i < B := by
    intro i _
    have h1 := evalConvList_le_sum_mul P P_lo_tree.toList (2 ^ 170) (fun x hx => Nat.le_of_lt (hPlo.2 x hx)) i
    have h2 := Nat.mul_le_mul_right (2 ^ 170) hPsum
    rw [List.getD_nil, Nat.zero_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_of_le_of_lt (Nat.le_add_left _ wbnd) hhead)
  have hext := extract_poly_eq hmod hL hR
  have hconv_eq : ∀ (cs : List Nat) (m : Nat), m < 2400 →
      evalConvList cs P_lo_tree.toList m = evalConv cs p m := by
    intro cs m hm; unfold evalConvList evalConv
    apply congrArg List.sum; apply List.map_congr_left; intro i _
    by_cases hle : i ≤ m
    · simp only [hle, ↓reduceIte, P_lo_eq_p (m - i) (by omega)]
    · simp [hle]
  intro m hm
  have h1 := hext m hm
  rw [List.getD_nil, Nat.zero_add, hconv_eq Q m hm, hconv_eq P m hm] at h1
  have h2 := hRep m
  exact Nat.add_right_cancel (h1.trans h2.symm)

theorem Pge25_eq : ∀ m < 2400, Pge25_tree.toList.getD m 0 = p_ge 25 m := by
  have hGpk := G_raw_pack 24 (by omega)
  have hGsum := G_raw_sum 24
  have hhead : 2 ^ 114 + 2 ^ 24 * 2 ^ 170 < B := by
    have h1 : 2 ^ 114 ≤ 2 ^ 194 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ 24 * 2 ^ 170 = 2 ^ 194 := (Nat.pow_add 2 24 170).symm
    have h3 : 2 ^ 195 < B := pow2_lt_pow2 (by omega)
    have h4 : 2 ^ 194 + 2 ^ 194 = 2 ^ 195 := by rw [Nat.pow_succ, Nat.mul_two]
    rw [h2]; exact Nat.lt_of_le_of_lt (h4 ▸ Nat.add_le_add_right h1 (2 ^ 194)) h3
  exact decode_spoly_witness (G_raw_spec 24) hB_Pge25 hGpk.1 hGpk.2 (by omega) (by omega) hhead hK_pge25

theorem Qev_eq : ∀ m < 2400, Qev_tree.toList.getD m 0 = Q_head 23 0 m := by
  have hHpk := H_raw_pack 23 0 (by omega)
  have hHsum := H_raw_sum 23 0
  have hhead : 2 ^ 170 + 2 ^ 46 * 2 ^ 170 < B := by
    have h1 : 2 ^ 170 ≤ 2 ^ 216 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ 46 * 2 ^ 170 = 2 ^ 216 := (Nat.pow_add 2 46 170).symm
    have h3 : 2 ^ 217 < B := pow2_lt_pow2 (by omega)
    have h4 : 2 ^ 216 + 2 ^ 216 = 2 ^ 217 := by rw [Nat.pow_succ, Nat.mul_two]
    rw [h2]; exact Nat.lt_of_le_of_lt (h4 ▸ Nat.add_le_add_right h1 (2 ^ 216)) h3
  exact decode_spoly_witness (H_raw_spec 23 0 (by omega)) hB_Qev hHpk.1 hHpk.2.1 (by omega) (by omega) hhead hK_qev

theorem Qod_eq : ∀ m < 2400, Qod_tree.toList.getD m 0 = Q_head 23 1 m := by
  have hHpk := H_raw_pack 23 1 (by omega)
  have hHsum := H_raw_sum 23 1
  have hhead : 2 ^ 170 + 2 ^ 46 * 2 ^ 170 < B := by
    have h1 : 2 ^ 170 ≤ 2 ^ 216 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ 46 * 2 ^ 170 = 2 ^ 216 := (Nat.pow_add 2 46 170).symm
    have h3 : 2 ^ 217 < B := pow2_lt_pow2 (by omega)
    have h4 : 2 ^ 216 + 2 ^ 216 = 2 ^ 217 := by rw [Nat.pow_succ, Nat.mul_two]
    rw [h2]; exact Nat.lt_of_le_of_lt (h4 ▸ Nat.add_le_add_right h1 (2 ^ 216)) h3
  exact decode_spoly_witness (H_raw_spec 23 1 (by omega)) hB_Qod hHpk.1 hHpk.2.1 (by omega) (by omega) hhead hK_qod

theorem evalConvList_eq_evalConv (xs ys : List Nat) (m : Nat) :
    evalConvList xs ys m = evalConv xs (fun k => ys.getD k 0) m := rfl

theorem evalConv_eq_range_sum (cs : List Nat) (a : Nat → Nat) (r : Nat) :
    evalConv cs a r = ((List.range (r + 1)).map (fun s => cs.getD s 0 * a (r - s))).sum := by
  unfold evalConv
  by_cases hle : cs.length ≤ r + 1
  · have hr : List.range (r + 1) =
        List.range cs.length ++ (List.range (r + 1 - cs.length)).map (cs.length + ·) := by
      calc List.range (r + 1) = List.range (cs.length + (r + 1 - cs.length)) := by congr 1; omega
        _ = _ := List.range_add _ _
    rw [hr, List.map_append, sum_append]
    have hz : (((List.range (r + 1 - cs.length)).map (cs.length + ·)).map
        (fun s => cs.getD s 0 * a (r - s))).sum = 0 := by
      have aux : ∀ l : List Nat, (∀ s ∈ l, cs.length ≤ s) →
          (l.map (fun s => cs.getD s 0 * a (r - s))).sum = 0 := by
        intro l hl; induction l with | nil => rfl | cons s t ih =>
          have hs := hl s (by simp)
          have h0 : cs.getD s 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hs]; rfl
          simp only [List.map_cons, List.sum_cons, h0, Nat.zero_mul, Nat.zero_add,
            ih (fun x hx => hl x (by simp [hx]))]
      exact aux _ (fun s hs => by rw [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; omega)
    rw [hz, Nat.add_zero]
    congr 1; apply List.map_congr_left; intro s hs
    rw [List.mem_range] at hs; simp [show s ≤ r by omega]
  · have hr : List.range cs.length =
        List.range (r + 1) ++ (List.range (cs.length - (r + 1))).map (r + 1 + ·) := by
      calc List.range cs.length = List.range ((r + 1) + (cs.length - (r + 1))) := by congr 1; omega
        _ = _ := List.range_add _ _
    rw [hr, List.map_append, sum_append]
    have hz : (((List.range (cs.length - (r + 1))).map (r + 1 + ·)).map
        (fun s => if s ≤ r then cs.getD s 0 * a (r - s) else 0)).sum = 0 := by
      have aux : ∀ l : List Nat, (∀ s ∈ l, r < s) →
          (l.map (fun s => if s ≤ r then cs.getD s 0 * a (r - s) else 0)).sum = 0 := by
        intro l hl; induction l with | nil => rfl | cons s t ih =>
          have hs := hl s (by simp)
          simp only [List.map_cons, List.sum_cons, show ¬(s ≤ r) by omega, ↓reduceIte, Nat.zero_add,
            ih (fun x hx => hl x (by simp [hx]))]
      exact aux _ (fun s hs => by rw [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; omega)
    rw [hz, Nat.add_zero]
    congr 1; apply List.map_congr_left; intro s hs
    rw [List.mem_range] at hs; simp [show s ≤ r by omega]

theorem q_odd1_le_U : ∀ r < 2400, 24 ≤ r →
    q_odd1 (2 * r) ≤ Uev_tree.toList.getD r 0 ∧
    q_odd1 (2 * r + 1) ≤ Uod_tree.toList.getD r 0 := by
  have hc := checkCvsU_sound 0 C_tree Uev_tree Uod_tree hT_c
  have hlen : Uev_tree.len = 2400 := by decide
  intro r hr h24
  have ⟨h1, h2⟩ := hc.2.2 r (by omega) (by omega)
  rw [C_tree_eq_frobC (2 * r) (by omega)] at h1
  rw [C_tree_eq_frobC (2 * r + 1) (by omega)] at h2
  have hq1 := q_odd1_sq_le 4800 (2 * r) (by omega)
  have hq2 := q_odd1_sq_le 4800 (2 * r + 1) (by omega)
  have hle_of_sq : ∀ a b : Nat, a * a < (b + 1) * (b + 1) → a ≤ b := fun a b h => by
    cases Nat.lt_or_ge b a with
    | inr hle => exact hle
    | inl hgt =>
      have hge : b + 1 ≤ a := hgt
      have hsq : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hge hge
      omega
  exact ⟨hle_of_sq _ _ (Nat.lt_of_le_of_lt hq1 h1), hle_of_sq _ _ (Nat.lt_of_le_of_lt hq2 h2)⟩

theorem TailEv_ge : ∀ m < 2400,
    ((List.range (m + 1)).map (fun E =>
      if 24 ≤ m - E then p_ge 25 E * q_odd1 (2 * (m - E)) else 0)).sum ≤
    TailEv_tree.toList.getD m 0 := by
  have hP25 := Pge25_tree.checkBound_sound (2 ^ 114) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Pge25
  have hUev := Uev_tree.checkBound_sound (2 ^ 125) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Uev
  have hTev := TailEv_tree.checkBound_sound (2 ^ 170) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Tev
  have hlenT : TailEv_tree.toList.length ≤ 2400 := by rw [PTree.toList_length]; exact (by decide : TailEv_tree.len ≤ 2400)
  have hlenP : Pge25_tree.toList.length = 2400 := by rw [PTree.toList_length]; exact (by decide : Pge25_tree.len = 2400)
  have heq : pack TailEv_tree.toList = (pack Pge25_tree.toList * pack Uev_tree.toList) % B ^ 2400 := by
    have hk := hK_tev; rw [hTev.1, hP25.1, hUev.1, powB_eq_pow 2400 (by omega)] at hk; exact hk
  have hR : ∀ i < 2400, evalConvList Pge25_tree.toList Uev_tree.toList i < B := by
    intro i _
    have h1 := evalConvList_le_sum_mul Pge25_tree.toList Uev_tree.toList (2 ^ 125)
      (fun x hx => Nat.le_of_lt (hUev.2 x hx)) i
    have hsum := list_sum_le_len_mul (xs := Pge25_tree.toList) (bnd := 2 ^ 114) (fun x hx => Nat.le_of_lt (hP25.2 x hx))
    rw [hlenP] at hsum
    have h2 : 2400 * 2 ^ 114 * 2 ^ 125 < B := by
      have : 2400 < 2 ^ 12 := by decide
      have hm : 2400 * (2 ^ 114 * 2 ^ 125) < 2 ^ 12 * (2 ^ 114 * 2 ^ 125) :=
        Nat.mul_lt_mul_of_pos_right this (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      rw [← Nat.pow_add, ← Nat.pow_add] at hm
      have hle : 2 ^ (12 + (114 + 125)) ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.mul_assoc]; exact Nat.lt_of_lt_of_le hm hle
    have h3 := Nat.mul_le_mul_right (2 ^ 125) hsum
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h3) h2
  have hT_lt : ∀ x ∈ TailEv_tree.toList, x < B := fun x hx =>
    Nat.lt_of_lt_of_le (hTev.2 x hx) (Nat.pow_le_pow_right (by omega) (by omega))
  intro m hm
  rw [extract_mul_eq heq hT_lt hlenT hR m hm]
  have hconv : evalConvList Pge25_tree.toList Uev_tree.toList m =
      ((List.range (m + 1)).map (fun E => p_ge 25 E * Uev_tree.toList.getD (m - E) 0)).sum := by
    rw [evalConvList_eq_evalConv, evalConv_eq_range_sum]
    apply congrArg List.sum; apply List.map_congr_left; intro E hE
    rw [List.mem_range] at hE; rw [Pge25_eq E (by omega)]
  rw [hconv]
  have hle : ∀ l : List Nat, (∀ E ∈ l, E ≤ m) →
      (l.map (fun E => if 24 ≤ m - E then p_ge 25 E * q_odd1 (2 * (m - E)) else 0)).sum ≤
      (l.map (fun E => p_ge 25 E * Uev_tree.toList.getD (m - E) 0)).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons E r ih =>
      have hEm := hl E (by simp)
      have hr := ih (fun x hx => hl x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ hr
      by_cases h24 : 24 ≤ m - E
      · simp only [h24, ↓reduceIte]
        exact Nat.mul_le_mul_left _ (q_odd1_le_U (m - E) (by omega) h24).1
      · simp only [h24, ↓reduceIte]; exact Nat.zero_le _
  exact hle (List.range (m + 1)) (fun E hE => by rw [List.mem_range] at hE; omega)

theorem TailOd_ge : ∀ m < 2400,
    ((List.range (m + 1)).map (fun E =>
      if 24 ≤ m - E then p_ge 25 E * q_odd1 (2 * (m - E) + 1) else 0)).sum ≤
    TailOd_tree.toList.getD m 0 := by
  have hP25 := Pge25_tree.checkBound_sound (2 ^ 114) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Pge25
  have hUod := Uod_tree.checkBound_sound (2 ^ 125) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Uod
  have hTod := TailOd_tree.checkBound_sound (2 ^ 170) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Tod
  have hlenT : TailOd_tree.toList.length ≤ 2400 := by rw [PTree.toList_length]; exact (by decide : TailOd_tree.len ≤ 2400)
  have hlenP : Pge25_tree.toList.length = 2400 := by rw [PTree.toList_length]; exact (by decide : Pge25_tree.len = 2400)
  have heq : pack TailOd_tree.toList = (pack Pge25_tree.toList * pack Uod_tree.toList) % B ^ 2400 := by
    have hk := hK_tod; rw [hTod.1, hP25.1, hUod.1, powB_eq_pow 2400 (by omega)] at hk; exact hk
  have hR : ∀ i < 2400, evalConvList Pge25_tree.toList Uod_tree.toList i < B := by
    intro i _
    have h1 := evalConvList_le_sum_mul Pge25_tree.toList Uod_tree.toList (2 ^ 125)
      (fun x hx => Nat.le_of_lt (hUod.2 x hx)) i
    have hsum := list_sum_le_len_mul (xs := Pge25_tree.toList) (bnd := 2 ^ 114) (fun x hx => Nat.le_of_lt (hP25.2 x hx))
    rw [hlenP] at hsum
    have h2 : 2400 * 2 ^ 114 * 2 ^ 125 < B := by
      have : 2400 < 2 ^ 12 := by decide
      have hm : 2400 * (2 ^ 114 * 2 ^ 125) < 2 ^ 12 * (2 ^ 114 * 2 ^ 125) :=
        Nat.mul_lt_mul_of_pos_right this (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      rw [← Nat.pow_add, ← Nat.pow_add] at hm
      have hle : 2 ^ (12 + (114 + 125)) ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.mul_assoc]; exact Nat.lt_of_lt_of_le hm hle
    have h3 := Nat.mul_le_mul_right (2 ^ 125) hsum
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h3) h2
  have hT_lt : ∀ x ∈ TailOd_tree.toList, x < B := fun x hx =>
    Nat.lt_of_lt_of_le (hTod.2 x hx) (Nat.pow_le_pow_right (by omega) (by omega))
  intro m hm
  rw [extract_mul_eq heq hT_lt hlenT hR m hm]
  have hconv : evalConvList Pge25_tree.toList Uod_tree.toList m =
      ((List.range (m + 1)).map (fun E => p_ge 25 E * Uod_tree.toList.getD (m - E) 0)).sum := by
    rw [evalConvList_eq_evalConv, evalConv_eq_range_sum]
    apply congrArg List.sum; apply List.map_congr_left; intro E hE
    rw [List.mem_range] at hE; rw [Pge25_eq E (by omega)]
  rw [hconv]
  have hle : ∀ l : List Nat, (∀ E ∈ l, E ≤ m) →
      (l.map (fun E => if 24 ≤ m - E then p_ge 25 E * q_odd1 (2 * (m - E) + 1) else 0)).sum ≤
      (l.map (fun E => p_ge 25 E * Uod_tree.toList.getD (m - E) 0)).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons E r ih =>
      have hEm := hl E (by simp)
      have hr := ih (fun x hx => hl x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ hr
      by_cases h24 : 24 ≤ m - E
      · simp only [h24, ↓reduceIte]
        exact Nat.mul_le_mul_left _ (q_odd1_le_U (m - E) (by omega) h24).2
      · simp only [h24, ↓reduceIte]; exact Nat.zero_le _
  exact hle (List.range (m + 1)) (fun E hE => by rw [List.mem_range] at hE; omega)

/-! ## Part C: Small Range (`m < 60`) via Pure-GMP Certificates mod `B^60` -/

def p60 : List Nat :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
   627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143,
   12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134,
   105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276,
   526823, 614154, 715220, 831820]

def qEv60 : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 8, 9, 13, 17, 22, 27, 37, 45, 58, 72,
   90, 110, 140, 167, 207, 251, 306, 367, 448, 532, 642, 765, 915, 1083,
   1294, 1521, 1804, 2124, 2504, 2931, 3450, 4023, 4712, 5488, 6399, 7429,
   8647, 10005, 11602, 13406, 15496, 17855, 20603, 23680, 27246, 31266,
   35883, 41089, 47076, 53789]

def qOd60 : List Nat :=
  [0, 1, 1, 2, 2, 4, 4, 8, 9, 14, 17, 26, 30, 43, 52, 71, 85, 114, 136, 179,
   215, 274, 330, 419, 500, 625, 748, 924, 1102, 1352, 1606, 1955, 2319, 2798,
   3312, 3980, 4691, 5603, 6595, 7837, 9198, 10887, 12742, 15023, 17546, 20602,
   24006, 28107, 32667, 38124, 44226, 51458, 59564, 69129, 79850, 92442,
   106579, 123079, 141636, 163222]

theorem hB_p60   : p60.all (fun x => decide (x < 2 ^ 20)) = true := by decide
theorem hB_qEv60 : qEv60.all (fun x => decide (x < 2 ^ 20)) = true := by decide
theorem hB_qOd60 : qOd60.all (fun x => decide (x < 2 ^ 20)) = true := by decide

theorem hK_p60 : pack p60 = P_lo_tree.eval % powB 60 := rfl

theorem hK_qev60 :
    (pack qEv60 + pack p60 * (HpkMod 60 59 0).2) % powB 60 =
    (pack p60 * (HpkMod 60 59 0).1) % powB 60 := rfl

theorem hK_qod60 :
    (pack qOd60 + pack p60 * (HpkMod 60 59 1).2) % powB 60 =
    (pack p60 * (HpkMod 60 59 1).1) % powB 60 := rfl

theorem p60_eq : ∀ m < 60, p60.getD m 0 = p m := by
  have hPlo := P_lo_tree.checkBound_sound (2 ^ 170) (Nat.pow_le_pow_right (by omega) (by omega)) hB_Plo
  have hp60_lt : ∀ x ∈ p60, x < B := fun x hx => by
    have := (List.all_eq_true.mp hB_p60) x hx
    simp only [decide_eq_true_eq] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
  have hp60_len : p60.length = 60 := by decide
  have hmod : pack p60 % B ^ 60 = pack P_lo_tree.toList % B ^ 60 := by
    have hlt : pack p60 < B ^ 60 := by rw [← hp60_len]; exact pack_lt p60 hp60_lt
    rw [Nat.mod_eq_of_lt hlt, hK_p60, hPlo.1, powB_eq_pow 60 (by omega)]
  have hxs : ∀ i < 60, p60.getD i 0 < B := fun i hi => by
    have hmem : p60.getD i 0 ∈ p60 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact hp60_lt _ hmem
  have hys : ∀ i < 60, P_lo_tree.toList.getD i 0 < B := fun i hi => by
    have hlen : P_lo_tree.toList.length = 2400 := by
      rw [PTree.toList_length]; exact (by decide : P_lo_tree.len = 2400)
    have hmem : P_lo_tree.toList.getD i 0 ∈ P_lo_tree.toList := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact Nat.lt_of_lt_of_le (hPlo.2 _ hmem) (Nat.pow_le_pow_right (by omega) (by omega))
  intro m hm
  rw [getD_eq_of_pack_mod_eq hxs hys hmod m hm, P_lo_eq_p m (by omega)]

theorem decode_q60 (W : List Nat) (delta : Nat) (hd : delta ≤ 1)
    (hWb : W.all (fun x => decide (x < 2 ^ 20)) = true)
    (hK : (pack W + pack p60 * (HpkMod 60 59 delta).2) % powB 60 =
          (pack p60 * (HpkMod 60 59 delta).1) % powB 60) :
    ∀ m < 60, W.getD m 0 = q_od_eu_A (2 * m + delta) := by
  have ⟨h1mod, h2mod⟩ := HpkMod_spec 60 59 delta (by omega) (by omega)
  have hHsum := H_raw_sum 59 delta
  have hmod : (pack W + pack (H_raw 59 delta).2 * pack p60) % B ^ 60 =
      (pack [] + pack (H_raw 59 delta).1 * pack p60) % B ^ 60 := by
    rw [powB_eq_pow 60 (by omega)] at hK
    have hL := mod_add_congr (a := pack W) (a' := pack W) rfl (mod_mul_congr (a := pack p60) rfl h2mod)
    have hR := mod_mul_congr (a := pack p60) (a' := pack p60) rfl h1mod
    have heq := (hL.symm.trans hK).trans hR
    rw [pack_nil, Nat.zero_add,
        Nat.mul_comm (pack (H_raw 59 delta).2), Nat.mul_comm (pack (H_raw 59 delta).1)]
    exact heq
  have hp60_lt : ∀ x ∈ p60, x ≤ 2 ^ 20 := fun x hx => by
    have := (List.all_eq_true.mp hB_p60) x hx; simp only [decide_eq_true_eq] at this; exact Nat.le_of_lt this
  have hW_lt : ∀ i < 60, W.getD i 0 ≤ 2 ^ 20 := fun i hi => by
    by_cases hlt : i < W.length
    · have hmem : W.getD i 0 ∈ W := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have := (List.all_eq_true.mp hWb) _ hmem; simp only [decide_eq_true_eq] at this; exact Nat.le_of_lt this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hhead : 2 ^ 20 + 2 ^ 118 * 2 ^ 20 < B := by
    have h1 : 2 ^ 20 ≤ 2 ^ 138 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ 118 * 2 ^ 20 = 2 ^ 138 := (Nat.pow_add 2 118 20).symm
    have h3 : 2 ^ 139 < B := pow2_lt_pow2 (by omega)
    have h4 : 2 ^ 138 + 2 ^ 138 = 2 ^ 139 := by rw [Nat.pow_succ, Nat.mul_two]
    rw [h2]; exact Nat.lt_of_le_of_lt (h4 ▸ Nat.add_le_add_right h1 (2 ^ 138)) h3
  have hL : ∀ i < 60, W.getD i 0 + evalConvList (H_raw 59 delta).2 p60 i < B := fun i hi => by
    have h1 := evalConvList_le_sum_mul (H_raw 59 delta).2 p60 (2 ^ 20) hp60_lt i
    have h2 := Nat.mul_le_mul_right (2 ^ 20) (Nat.le_trans (Nat.le_add_left _ _) hHsum)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (hW_lt i hi) (Nat.le_trans h1 h2)) hhead
  have hR : ∀ i < 60, [].getD i 0 + evalConvList (H_raw 59 delta).1 p60 i < B := fun i _ => by
    have h1 := evalConvList_le_sum_mul (H_raw 59 delta).1 p60 (2 ^ 20) hp60_lt i
    have h2 := Nat.mul_le_mul_right (2 ^ 20) (Nat.le_trans (Nat.le_add_right _ _) hHsum)
    rw [List.getD_nil, Nat.zero_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_of_le_of_lt (Nat.le_add_left _ (2 ^ 20)) hhead)
  have hext := extract_poly_eq hmod hL hR
  have hconv_eq : ∀ (cs : List Nat) (m : Nat), m < 60 →
      evalConvList cs p60 m = evalConv cs p m := by
    intro cs m hm; unfold evalConvList evalConv
    apply congrArg List.sum; apply List.map_congr_left; intro i _
    by_cases hle : i ≤ m
    · simp only [hle, ↓reduceIte, p60_eq (m - i) (by omega)]
    · simp [hle]
  intro m hm
  have h1 := hext m hm
  rw [List.getD_nil, Nat.zero_add, hconv_eq _ m hm, hconv_eq _ m hm] at h1
  have h2 := H_raw_spec 59 delta hd m
  rw [q_od_eu_eq_Q_head 59 delta m hd (by omega)]
  exact Nat.add_right_cancel (h1.trans h2.symm)

theorem qEv60_eq : ∀ m < 60, qEv60.getD m 0 = q_od_eu_A (2 * m) := fun m hm => by
  simpa using decode_q60 qEv60 0 (by omega) hB_qEv60 hK_qev60 m hm

theorem qOd60_eq : ∀ m < 60, qOd60.getD m 0 = q_od_eu_A (2 * m + 1) :=
  decode_q60 qOd60 1 (by omega) hB_qOd60 hK_qod60

/-- Exact `q_eu_od_A (2 * m + 1)` for `m < 60` using `Prop1.q_eu_od_odd_formula` (5 terms!). -/
def qEuOd60 : List Nat :=
  let r0 := dpPleRow 0 59
  let r2 := dpPleRow 2 59
  let r4 := dpPleRow 4 59
  let r6 := dpPleRow 6 59
  let r8 := dpPleRow 8 59
  (List.range 60).map (fun m =>
    (p60.getD m 0 - r0.getD m 0) +
    (if 4 ≤ m then p60.getD (m - 4) 0 - r2.getD (m - 4) 0 else 0) +
    (if 12 ≤ m then p60.getD (m - 12) 0 - r4.getD (m - 12) 0 else 0) +
    (if 24 ≤ m then p60.getD (m - 24) 0 - r6.getD (m - 24) 0 else 0) +
    (if 40 ≤ m then p60.getD (m - 40) 0 - r8.getD (m - 40) 0 else 0))

theorem qEuOd60_eq (m : Nat) (hm : m < 60) :
    qEuOd60.getD m 0 = q_eu_od_A (2 * m + 1) := by
  rw [q_eu_od_odd_formula m]
  let f : Nat → Nat := fun k =>
    let s := 2 * k * k + 2 * k
    if s ≤ m then p (m - s) - p_le (2 * k) (m - s) else 0
  have h5 : ((List.range (m + 1)).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
    have hgt5 : ∀ k, 5 ≤ k → f k = 0 := fun k hk => by
      have hs : 60 ≤ 2 * k * k + 2 * k := by
        have hkk : 25 ≤ k * k := Nat.mul_le_mul hk hk
        have : 50 ≤ 2 * (k * k) := by omega
        rw [Nat.mul_assoc]; omega
      simp only [f, show ¬(2 * k * k + 2 * k ≤ m) by omega, ↓reduceIte]
    have hext : ∀ L, 5 ≤ L → ((List.range L).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
      intro L hL
      have hr : List.range L = [0, 1, 2, 3, 4] ++ (List.range (L - 5)).map (5 + ·) := by
        have h1 : List.range 5 = [0, 1, 2, 3, 4] := by decide
        rw [← h1, ← List.range_add]; congr 1; omega
      rw [hr, List.map_append, sum_append]
      have hz : (((List.range (L - 5)).map (5 + ·)).map f).sum = 0 := by
        have aux : ∀ l : List Nat, (∀ k ∈ l, 5 ≤ k) → (l.map f).sum = 0 := by
          intro l hl; induction l with | nil => rfl | cons k r ih =>
            simp only [List.map_cons, List.sum_cons, hgt5 k (hl k (by simp)), Nat.zero_add,
              ih (fun x hx => hl x (by simp [hx]))]
        exact aux _ (fun k hk => by rw [List.mem_map] at hk; rcases hk with ⟨_, _, rfl⟩; omega)
      rw [hz, Nat.add_zero]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    by_cases h5m : 5 ≤ m + 1
    · exact hext (m + 1) h5m
    · have hm4 : m ≤ 3 := by omega
      have h4z : f 4 = 0 := by simp [f]; omega
      have h3z : f 3 = 0 := by simp [f]; omega
      have h2z : f 2 = 0 := by simp [f]; omega
      have h1z : f 1 = 0 := by simp [f]; omega
      cases m with
      | zero => simp [List.range_succ, h1z, h2z, h3z, h4z]
      | succ m1 => cases m1 with
        | zero => simp [List.range_succ, h1z, h2z, h3z, h4z]
        | succ m2 => cases m2 with
          | zero => simp [List.range_succ, h1z, h2z, h3z, h4z]
          | succ m3 => cases m3 with
            | zero => simp [List.range_succ, h1z, h2z, h3z, h4z]
            | succ _ => omega
  change qEuOd60.getD m 0 = ((List.range (m + 1)).map f).sum
  rw [h5]
  unfold qEuOd60
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  dsimp only [Option.map, Option.getD]
  have hr0 := (dpPleRow_sound 0 59).2
  have hr2 := (dpPleRow_sound 2 59).2
  have hr4 := (dpPleRow_sound 4 59).2
  have hr6 := (dpPleRow_sound 6 59).2
  have hr8 := (dpPleRow_sound 8 59).2
  have h0 : p60.getD m 0 - (dpPleRow 0 59).getD m 0 = f 0 := by
    rw [p60_eq m hm, hr0 m (by omega)]
    change p m - p_le 0 m = if 0 ≤ m then p (m - 0) - p_le 0 (m - 0) else 0
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have h1 : (if 4 ≤ m then p60.getD (m - 4) 0 - (dpPleRow 2 59).getD (m - 4) 0 else 0) = f 1 := by
    change _ = if 4 ≤ m then p (m - 4) - p_le 2 (m - 4) else 0
    by_cases h : 4 ≤ m <;> simp only [h, ↓reduceIte]
    rw [p60_eq (m - 4) (by omega), hr2 (m - 4) (by omega)]
  have h2 : (if 12 ≤ m then p60.getD (m - 12) 0 - (dpPleRow 4 59).getD (m - 12) 0 else 0) = f 2 := by
    change _ = if 12 ≤ m then p (m - 12) - p_le 4 (m - 12) else 0
    by_cases h : 12 ≤ m <;> simp only [h, ↓reduceIte]
    rw [p60_eq (m - 12) (by omega), hr4 (m - 12) (by omega)]
  have h3 : (if 24 ≤ m then p60.getD (m - 24) 0 - (dpPleRow 6 59).getD (m - 24) 0 else 0) = f 3 := by
    change _ = if 24 ≤ m then p (m - 24) - p_le 6 (m - 24) else 0
    by_cases h : 24 ≤ m <;> simp only [h, ↓reduceIte]
    rw [p60_eq (m - 24) (by omega), hr6 (m - 24) (by omega)]
  have h4 : (if 40 ≤ m then p60.getD (m - 40) 0 - (dpPleRow 8 59).getD (m - 40) 0 else 0) = f 4 := by
    change _ = if 40 ≤ m then p (m - 40) - p_le 8 (m - 40) else 0
    by_cases h : 40 ≤ m <;> simp only [h, ↓reduceIte]
    rw [p60_eq (m - 40) (by omega), hr8 (m - 40) (by omega)]
  rw [h0, h1, h2, h3, h4]

def checkSmall60 : Bool :=
  let okEven := (List.range 60).all (fun m => decide (m = 0) || decide (4 * qEv60.getD m 0 < p60.getD m 0))
  let okOddFail := (List.range 30).all (fun m => decide (qEuOd60.getD m 0 ≤ 5 * qOd60.getD m 0))
  let okOddPass := (List.range 60).all (fun m => decide (m < 30) || decide (5 * qOd60.getD m 0 < qEuOd60.getD m 0))
  okEven && okOddFail && okOddPass

theorem checkSmall60_ok : checkSmall60 = true := by decide

theorem even_small (m : Nat) (h1 : 1 ≤ m) (h2 : m < 60) : 4 * q_od_eu_A (2 * m) < p m := by
  have h := checkSmall60_ok
  unfold checkSmall60 at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hm := h.1.1 m (by rw [List.mem_range]; exact h2)
  rcases hm with hm0 | hlt
  · omega
  · rw [qEv60_eq m h2, p60_eq m h2] at hlt; exact hlt

theorem odd_small_fail (m : Nat) (hm : m < 30) :
    q_eu_od_A (2 * m + 1) ≤ 5 * q_od_eu_A (2 * m + 1) := by
  have h := checkSmall60_ok
  unfold checkSmall60 at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hm' := h.1.2 m (by rw [List.mem_range]; exact hm)
  rw [qEuOd60_eq m (by omega), qOd60_eq m (by omega)] at hm'; exact hm'

theorem odd_small_pass (m : Nat) (h1 : 30 ≤ m) (h2 : m < 60) :
    5 * q_od_eu_A (2 * m + 1) < q_eu_od_A (2 * m + 1) := by
  have h := checkSmall60_ok
  unfold checkSmall60 at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hm' := h.2 m (by rw [List.mem_range]; exact h2)
  rcases hm' with hlt30 | hgt
  · omega
  · rw [qEuOd60_eq m h2, qOd60_eq m h2] at hgt; exact hgt

/-- 2-term lower bound for `q_eu_od_A (2 * m + 1)` when `m ≥ 4`:
    `p m + p (m - 4) ≤ q_eu_od_A (2 * m + 1) + ((m - 4) / 2 + 1)`. -/
theorem q_eu_od_odd_two_term (m : Nat) (hm : 4 ≤ m) :
    p m + p (m - 4) ≤ q_eu_od_A (2 * m + 1) + ((m - 4) / 2 + 1) := by
  have hform := q_eu_od_odd_formula m
  let f : Nat → Nat := fun k =>
    let s := 2 * k * k + 2 * k
    if s ≤ m then p (m - s) - p_le (2 * k) (m - s) else 0
  have hsplit : List.range (m + 1) = 0 :: 1 :: (List.range (m - 1)).map (· + 2) := by
    have h1 : m + 1 = (m - 1) + 2 := by omega
    rw [h1, List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  have hterms : (p m - p_le 0 m) + (p (m - 4) - p_le 2 (m - 4)) ≤ q_eu_od_A (2 * m + 1) := by
    have h0 : f 0 + f 1 ≤ q_eu_od_A (2 * m + 1) := by
      rw [hform]
      change f 0 + f 1 ≤ ((List.range (m + 1)).map f).sum
      rw [hsplit, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      omega
    have hf0 : f 0 = p m - p_le 0 m := by
      change (if 0 ≤ m then p (m - 0) - p_le 0 (m - 0) else 0) = _
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hf1 : f 1 = p (m - 4) - p_le 2 (m - 4) := by
      change (if 4 ≤ m then p (m - 4) - p_le 2 (m - 4) else 0) = _
      simp only [hm, ↓reduceIte]
    rwa [hf0, hf1] at h0
  have hp0 : p_le 0 m = 0 := by rw [p_le_zero]; simp; omega
  have hp2 : p_le 2 (m - 4) = (m - 4) / 2 + 1 := p_le_two (m - 4)
  rw [hp0, hp2] at hterms
  omega

/-! ## Exported Finite Range Theorems -/

theorem even_finite (m : Nat) (h1 : 1 ≤ m) (h2 : m < 2000) :
    4 * q_od_eu_A (2 * m) < p m := by
  by_cases h60 : m < 60
  · exact even_small m h1 h60
  · have hht : q_od_eu_A (2 * m) ≤ Q_head 23 0 m +
        ((List.range (m + 1)).map (fun E =>
          if 24 ≤ m - E then p_ge 25 E * q_odd1 (2 * (m - E)) else 0)).sum :=
      q_od_eu_head_tail 23 0 m (by omega) (by omega)
    have htev := TailEv_ge m (by omega)
    have hqev := Qev_eq m (by omega)
    have hp := P_lo_eq_p m (by omega)
    have hlen : P_lo_tree.len = 2400 := by decide
    have hchk := (checkEvenBound_sound 0 P_lo_tree Qev_tree TailEv_tree hT_ev).2.2 m (by omega) (by omega) (by omega)
    rw [hqev, hp] at hchk
    omega

theorem odd_finite (m : Nat) (h1 : 30 ≤ m) (h2 : m < 2400) :
    5 * q_od_eu_A (2 * m + 1) < q_eu_od_A (2 * m + 1) := by
  by_cases h60 : m < 60
  · exact odd_small_pass m h1 h60
  · have hht : q_od_eu_A (2 * m + 1) ≤ Q_head 23 1 m +
        ((List.range (m + 1)).map (fun E =>
          if 24 ≤ m - E then p_ge 25 E * q_odd1 (2 * (m - E) + 1) else 0)).sum :=
      q_od_eu_head_tail 23 1 m (by omega) (by omega)
    have htod := TailOd_ge m (by omega)
    have hqod := Qod_eq m (by omega)
    have hp := P_lo_eq_p m (by omega)
    have hp4 := P_shift4_eq_p m h2 (by omega)
    have hlow := q_eu_od_odd_two_term m (by omega)
    have hlen : P_lo_tree.len = 2400 := by decide
    have hchk := (checkOddBound_sound 0 P_lo_tree P_shift4_tree Qod_tree TailOd_tree hT_od).2.2.2 m (by omega) (by omega)
    simp only [Nat.zero_add] at hchk
    rw [hqod, hp, hp4] at hchk
    omega

end PartitionParity
