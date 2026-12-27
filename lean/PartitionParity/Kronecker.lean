/-
  Kronecker-packed polynomial arithmetic in base B = 2^256 with balanced binary
  tree (`PTree`) evaluation and leaf-by-leaf tree verification checkers.

  Enables pure-kernel (`rfl` / `decide`, zero `native_decide`, zero `sorry`)
  certification of all partition identities and inequalities on m < 2400.

  Pure Lean 4.14.0 (no Mathlib dependency).
-/

import PartitionParity.Defs

namespace PartitionParity

/-! ## Base `B = 2 ^ 256` and Fast Binary Power Evaluator `powB` -/

def B : Nat := 2 ^ 256

theorem B_pos : 0 < B := Nat.pow_pos (by omega)

theorem B_ge2 : 2 ≤ B := by
  show 2 ^ 1 ≤ 2 ^ 256
  exact Nat.pow_le_pow_right (by omega) (by omega)

set_option exponentiation.threshold 8192 in
def b1    : Nat := 1 <<< 256
def b2    : Nat := b1 * b1
def b4    : Nat := b2 * b2
def b8    : Nat := b4 * b4
def b16   : Nat := b8 * b8
def b32   : Nat := b16 * b16
def b64   : Nat := b32 * b32
def b128  : Nat := b64 * b64
def b256  : Nat := b128 * b128
def b512  : Nat := b256 * b256
def b1024 : Nat := b512 * b512
def b2048 : Nat := b1024 * b1024
def b4096 : Nat := b2048 * b2048

theorem b1_eq    : b1    = B ^ 1    := by decide
theorem b2_eq    : b2    = B ^ 2    := by rw [b2, b1_eq, ← Nat.pow_add]
theorem b4_eq    : b4    = B ^ 4    := by rw [b4, b2_eq, ← Nat.pow_add]
theorem b8_eq    : b8    = B ^ 8    := by rw [b8, b4_eq, ← Nat.pow_add]
theorem b16_eq   : b16   = B ^ 16   := by rw [b16, b8_eq, ← Nat.pow_add]
theorem b32_eq   : b32   = B ^ 32   := by rw [b32, b16_eq, ← Nat.pow_add]
theorem b64_eq   : b64   = B ^ 64   := by rw [b64, b32_eq, ← Nat.pow_add]
theorem b128_eq  : b128  = B ^ 128  := by rw [b128, b64_eq, ← Nat.pow_add]
theorem b256_eq  : b256  = B ^ 256  := by rw [b256, b128_eq, ← Nat.pow_add]
set_option exponentiation.threshold 8192 in
theorem b512_eq  : b512  = B ^ 512  := by rw [b512, b256_eq, ← Nat.pow_add]
set_option exponentiation.threshold 8192 in
theorem b1024_eq : b1024 = B ^ 1024 := by rw [b1024, b512_eq, ← Nat.pow_add]
set_option exponentiation.threshold 8192 in
theorem b2048_eq : b2048 = B ^ 2048 := by rw [b2048, b1024_eq, ← Nat.pow_add]
set_option exponentiation.threshold 8192 in
theorem b4096_eq : b4096 = B ^ 4096 := by rw [b4096, b2048_eq, ← Nat.pow_add]

/-- Fast kernel evaluation of `B ^ k` for `k < 8192` using 13 precomputed squaring powers. -/
def powB (k : Nat) : Nat :=
  (if k % 2 = 1 then b1 else 1) *
  ((if (k / 2) % 2 = 1 then b2 else 1) *
  ((if (k / 4) % 2 = 1 then b4 else 1) *
  ((if (k / 8) % 2 = 1 then b8 else 1) *
  ((if (k / 16) % 2 = 1 then b16 else 1) *
  ((if (k / 32) % 2 = 1 then b32 else 1) *
  ((if (k / 64) % 2 = 1 then b64 else 1) *
  ((if (k / 128) % 2 = 1 then b128 else 1) *
  ((if (k / 256) % 2 = 1 then b256 else 1) *
  ((if (k / 512) % 2 = 1 then b512 else 1) *
  ((if (k / 1024) % 2 = 1 then b1024 else 1) *
  ((if (k / 2048) % 2 = 1 then b2048 else 1) *
   (if (k / 4096) % 2 = 1 then b4096 else 1))))))))))))

theorem powB_step (a e : Nat) :
    (if a % 2 = 1 then B ^ e else 1) * B ^ (2 * e * (a / 2)) = B ^ (e * a) := by
  by_cases h : a % 2 = 1
  · simp only [h, ↓reduceIte, ← Nat.pow_add]
    congr 1
    calc e + 2 * e * (a / 2)
        = e * 1 + e * (2 * (a / 2)) := by rw [Nat.mul_one, Nat.mul_comm 2 e, Nat.mul_assoc]
      _ = e * (1 + 2 * (a / 2)) := (Nat.mul_add _ _ _).symm
      _ = e * a := by congr 1; omega
  · simp only [h, ↓reduceIte, Nat.one_mul]
    congr 1
    calc 2 * e * (a / 2)
        = e * (2 * (a / 2)) := by rw [Nat.mul_comm 2 e, Nat.mul_assoc]
      _ = e * a := by congr 1; omega

set_option exponentiation.threshold 8192 in
theorem powB_eq_pow (k : Nat) (hk : k < 8192) : powB k = B ^ k := by
  unfold powB
  rw [b1_eq, b2_eq, b4_eq, b8_eq, b16_eq, b32_eq, b64_eq,
      b128_eq, b256_eq, b512_eq, b1024_eq, b2048_eq, b4096_eq]
  have htop : (if (k / 4096) % 2 = 1 then B ^ 4096 else 1) = B ^ (4096 * (k / 4096)) := by
    have hlt : k / 4096 < 2 := by omega
    cases hd : k / 4096 with
    | zero => simp
    | succ n =>
      have : n = 0 := by omega
      subst this; simp
  rw [htop]
  have s11 : B ^ (4096 * (k / 4096)) = B ^ (2 * 2048 * ((k / 2048) / 2)) := by congr 1; omega
  rw [s11, powB_step (k / 2048) 2048]
  have s10 : B ^ (2048 * (k / 2048)) = B ^ (2 * 1024 * ((k / 1024) / 2)) := by congr 1; omega
  rw [s10, powB_step (k / 1024) 1024]
  have s9 : B ^ (1024 * (k / 1024)) = B ^ (2 * 512 * ((k / 512) / 2)) := by congr 1; omega
  rw [s9, powB_step (k / 512) 512]
  have s8 : B ^ (512 * (k / 512)) = B ^ (2 * 256 * ((k / 256) / 2)) := by congr 1; omega
  rw [s8, powB_step (k / 256) 256]
  have s7 : B ^ (256 * (k / 256)) = B ^ (2 * 128 * ((k / 128) / 2)) := by congr 1; omega
  rw [s7, powB_step (k / 128) 128]
  have s6 : B ^ (128 * (k / 128)) = B ^ (2 * 64 * ((k / 64) / 2)) := by congr 1; omega
  rw [s6, powB_step (k / 64) 64]
  have s5 : B ^ (64 * (k / 64)) = B ^ (2 * 32 * ((k / 32) / 2)) := by congr 1; omega
  rw [s5, powB_step (k / 32) 32]
  have s4 : B ^ (32 * (k / 32)) = B ^ (2 * 16 * ((k / 16) / 2)) := by congr 1; omega
  rw [s4, powB_step (k / 16) 16]
  have s3 : B ^ (16 * (k / 16)) = B ^ (2 * 8 * ((k / 8) / 2)) := by congr 1; omega
  rw [s3, powB_step (k / 8) 8]
  have s2 : B ^ (8 * (k / 8)) = B ^ (2 * 4 * ((k / 4) / 2)) := by congr 1; omega
  rw [s2, powB_step (k / 4) 4]
  have s1 : B ^ (4 * (k / 4)) = B ^ (2 * 2 * ((k / 2) / 2)) := by congr 1; omega
  rw [s1, powB_step (k / 2) 2]
  have s0 : B ^ (2 * (k / 2)) = B ^ (2 * 1 * (k / 2)) := by simp
  rw [s0, powB_step k 1, Nat.one_mul]

/-! ## Packed Polynomial Algebra (`pack`, `zipAdd`, `convList`, `evalConvList`) -/

/-- Little-endian base-`B` polynomial packing. -/
def pack : List Nat → Nat
  | [] => 0
  | a :: as => a + B * pack as

theorem pack_append (xs ys : List Nat) :
    pack (xs ++ ys) = pack xs + B ^ xs.length * pack ys := by
  induction xs with
  | nil => simp [pack]
  | cons a as ih =>
    change a + B * pack (as ++ ys) = (a + B * pack as) + B ^ (as.length + 1) * pack ys
    rw [ih, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (B ^ as.length) B,
        Nat.mul_assoc B (B ^ as.length), Nat.add_assoc]

theorem pack_lt (xs : List Nat) (h : ∀ x ∈ xs, x < B) : pack xs < B ^ xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons a as ih =>
    simp only [pack, List.length_cons, Nat.pow_succ]
    have ha : a < B := h a (by simp)
    have has : pack as < B ^ as.length := ih (fun x hx => h x (by simp [hx]))
    have hmul : B * (pack as + 1) ≤ B * B ^ as.length := Nat.mul_le_mul_left B has
    rw [Nat.mul_succ] at hmul
    rw [Nat.mul_comm (B ^ as.length) B]
    omega

theorem pack_mod_pow (xs : List Nat) (N : Nat) (h : ∀ i < N, xs.getD i 0 < B) :
    pack xs % B ^ N = pack (xs.take N) := by
  have htake_lt : ∀ x ∈ xs.take N, x < B := fun x hx => by
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hiN : i < N := by
      have : (xs.take N).length = min N xs.length := List.length_take N xs
      omega
    have hix : i < xs.length := by
      have : (xs.take N).length = min N xs.length := List.length_take N xs
      omega
    have hget : (xs.take N)[i] = xs.getD i 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix]
      rfl
    rw [hget]
    exact h i hiN
  have hplt : pack (xs.take N) < B ^ (xs.take N).length := pack_lt (xs.take N) htake_lt
  by_cases hle : N ≤ xs.length
  · have hlen : (xs.take N).length = N := by rw [List.length_take]; omega
    have hplt' : pack (xs.take N) < B ^ N := by rwa [hlen] at hplt
    calc pack xs % B ^ N
        = pack (xs.take N ++ xs.drop N) % B ^ N := by rw [List.take_append_drop]
      _ = (pack (xs.take N) + B ^ N * pack (xs.drop N)) % B ^ N := by rw [pack_append, hlen]
      _ = pack (xs.take N) % B ^ N := Nat.add_mul_mod_self_left _ _ _
      _ = pack (xs.take N) := Nat.mod_eq_of_lt hplt'
  · have htake_eq : xs.take N = xs := List.take_of_length_le (by omega)
    have hpow : B ^ xs.length ≤ B ^ N := Nat.pow_le_pow_right B_pos (by omega)
    rw [htake_eq] at hplt ⊢
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hplt hpow)

theorem pack_div_pow_mod (xs : List Nat) (h : ∀ x ∈ xs, x < B) (i : Nat) :
    (pack xs / B ^ i) % B = xs.getD i 0 := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [pack]
    | cons a as =>
      simp only [Nat.pow_zero, Nat.div_one, pack, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h a (by simp))]
  | succ i ih =>
    cases xs with
    | nil => simp [pack]
    | cons a as =>
      simp only [pack, List.getD_cons_succ]
      rw [Nat.pow_succ, Nat.mul_comm (B ^ i) B, ← Nat.div_div_eq_div_mul]
      have hdiv : (a + B * pack as) / B = pack as := by
        rw [Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt (h a (by simp)), Nat.zero_add]
      rw [hdiv]
      exact ih as (fun x hx => h x (by simp [hx]))

theorem getD_eq_of_pack_mod_eq {xs ys : List Nat} {N : Nat}
    (hxs : ∀ i < N, xs.getD i 0 < B)
    (hys : ∀ i < N, ys.getD i 0 < B)
    (heq : pack xs % B ^ N = pack ys % B ^ N) :
    ∀ i < N, xs.getD i 0 = ys.getD i 0 := by
  rw [pack_mod_pow xs N hxs, pack_mod_pow ys N hys] at heq
  have htx : ∀ x ∈ xs.take N, x < B := fun x hx => by
    rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
    have hjN : j < N := by rw [List.length_take] at hj; omega
    have hjx : j < xs.length := by rw [List.length_take] at hj; omega
    have : (xs.take N)[j] = xs.getD j 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx]; rfl
    rw [this]; exact hxs j hjN
  have hty : ∀ y ∈ ys.take N, y < B := fun y hy => by
    rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
    have hjN : j < N := by rw [List.length_take] at hj; omega
    have hjy : j < ys.length := by rw [List.length_take] at hj; omega
    have : (ys.take N)[j] = ys.getD j 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy]; rfl
    rw [this]; exact hys j hjN
  intro i hi
  have h1 := pack_div_pow_mod (xs.take N) htx i
  have h2 := pack_div_pow_mod (ys.take N) hty i
  rw [heq] at h1
  have hg1 : (xs.take N).getD i 0 = xs.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  have hg2 : (ys.take N).getD i 0 = ys.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  rw [← hg1, ← hg2, ← h1, h2]

def zipAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys

theorem zipAdd_getD (xs ys : List Nat) (i : Nat) :
    (zipAdd xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [zipAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipAdd]
    | cons y ys =>
      cases i with
      | zero => simp [zipAdd]
      | succ i => simp only [zipAdd, List.getD_cons_succ, ih]

theorem pack_zipAdd (xs ys : List Nat) :
    pack (zipAdd xs ys) = pack xs + pack ys := by
  induction xs generalizing ys with
  | nil => simp [zipAdd, pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipAdd, pack]
    | cons y ys =>
      simp only [zipAdd, pack, ih ys, Nat.mul_add]
      omega

def scaleList (c : Nat) (ys : List Nat) : List Nat := ys.map (c * ·)

theorem scaleList_getD (c : Nat) (ys : List Nat) (i : Nat) :
    (scaleList c ys).getD i 0 = c * ys.getD i 0 := by
  induction ys generalizing i with
  | nil => simp [scaleList]
  | cons y ys ih =>
    cases i with
    | zero => simp [scaleList]
    | succ i => simp only [scaleList, List.map_cons, List.getD_cons_succ]; exact ih i

theorem pack_scaleList (c : Nat) (ys : List Nat) :
    pack (scaleList c ys) = c * pack ys := by
  induction ys with
  | nil => simp [scaleList, pack]
  | cons y ys ih =>
    change c * y + B * pack (scaleList c ys) = c * (y + B * pack ys)
    rw [ih, Nat.mul_add, Nat.mul_left_comm]

def convList : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys => zipAdd (scaleList x ys) (0 :: convList xs ys)

theorem pack_convList (xs ys : List Nat) :
    pack (convList xs ys) = pack xs * pack ys := by
  induction xs with
  | nil => simp [convList, pack]
  | cons x xs ih =>
    simp only [convList, pack_zipAdd, pack_scaleList, pack, Nat.zero_add, ih]
    rw [Nat.add_mul, Nat.mul_assoc]

/-- Direct convolution evaluator matching `evalConv cs (fun k => ys.getD k 0) n`. -/
def evalConvList (xs ys : List Nat) (n : Nat) : Nat :=
  ((List.range xs.length).map (fun i => if i ≤ n then xs.getD i 0 * ys.getD (n - i) 0 else 0)).sum

theorem convList_getD (xs ys : List Nat) (n : Nat) :
    (convList xs ys).getD n 0 = evalConvList xs ys n := by
  induction xs generalizing n with
  | nil => simp [convList, evalConvList]
  | cons x xs ih =>
    simp only [convList, zipAdd_getD, scaleList_getD, evalConvList, List.length_cons]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.zero_le, ↓reduceIte, List.getD_cons_zero, Nat.sub_zero]
    congr 1
    cases n with
    | zero =>
      simp only [List.getD_cons_zero]
      symm
      have hz : ∀ l : List Nat, (l.map (fun i => if i + 1 ≤ 0 then (x :: xs).getD (i + 1) 0 * ys.getD (0 - (i + 1)) 0 else 0)).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ihl => simp only [List.map_cons, List.sum_cons, ihl, Nat.add_zero]; rfl
      exact hz (List.range xs.length)
    | succ n' =>
      simp only [List.getD_cons_succ, ih n', evalConvList]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, List.getD_cons_succ]
      by_cases h : i ≤ n'
      · have h1 : i + 1 ≤ n' + 1 := by omega
        simp only [h, h1, ↓reduceIte, show n' + 1 - (i + 1) = n' - i by omega]
      · have h1 : ¬(i + 1 ≤ n' + 1) := by omega
        simp only [h, h1, ↓reduceIte]

theorem evalConvList_le_sum_mul (xs ys : List Nat) (by_bnd : Nat)
    (hy : ∀ y ∈ ys, y ≤ by_bnd) (n : Nat) :
    evalConvList xs ys n ≤ xs.sum * by_bnd := by
  unfold evalConvList
  have hle : ∀ i, (if i ≤ n then xs.getD i 0 * ys.getD (n - i) 0 else 0) ≤ xs.getD i 0 * by_bnd := by
    intro i
    by_cases h : i ≤ n
    · simp only [h, ↓reduceIte]
      apply Nat.mul_le_mul_left
      by_cases hlt : n - i < ys.length
      · have : ys.getD (n - i) 0 ∈ ys := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        exact hy _ this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        exact Nat.zero_le _
    · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  have hsum_le : ∀ (is : List Nat) (f g : Nat → Nat), (∀ i ∈ is, f i ≤ g i) →
      (is.map f).sum ≤ (is.map g).sum := by
    intro is f g hfg; induction is with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hfg a (by simp)) (ih (fun x hx => hfg x (by simp [hx])))
  have h1 := hsum_le (List.range xs.length) _ (fun i => xs.getD i 0 * by_bnd) (fun i _ => hle i)
  have hmul : ((List.range xs.length).map (fun i => xs.getD i 0 * by_bnd)).sum =
      ((List.range xs.length).map (fun i => xs.getD i 0)).sum * by_bnd := by
    have aux : ∀ is : List Nat, (is.map (fun i => xs.getD i 0 * by_bnd)).sum =
        (is.map (fun i => xs.getD i 0)).sum * by_bnd := by
      intro is; induction is with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
    exact aux _
  have hxs_eq : ((List.range xs.length).map (fun i => xs.getD i 0)) = xs := by
    apply list_eq_of_length_getD (by simp)
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [hmul, hxs_eq] at h1
  exact h1

/-- Master extraction theorem: recover pointwise convolution equations from a packed mod-`B^N` identity. -/
theorem extract_poly_eq {A P X D Q Y : List Nat} {N : Nat}
    (heq : (pack A + pack P * pack X) % B ^ N = (pack D + pack Q * pack Y) % B ^ N)
    (hL : ∀ i < N, A.getD i 0 + evalConvList P X i < B)
    (hR : ∀ i < N, D.getD i 0 + evalConvList Q Y i < B) :
    ∀ i < N, A.getD i 0 + evalConvList P X i = D.getD i 0 + evalConvList Q Y i := by
  have heq' : pack (zipAdd A (convList P X)) % B ^ N = pack (zipAdd D (convList Q Y)) % B ^ N := by
    rwa [pack_zipAdd, pack_convList, pack_zipAdd, pack_convList]
  have hL' : ∀ i < N, (zipAdd A (convList P X)).getD i 0 < B := fun i hi => by
    rw [zipAdd_getD, convList_getD]; exact hL i hi
  have hR' : ∀ i < N, (zipAdd D (convList Q Y)).getD i 0 < B := fun i hi => by
    rw [zipAdd_getD, convList_getD]; exact hR i hi
  intro i hi
  have := getD_eq_of_pack_mod_eq hL' hR' heq' i hi
  rwa [zipAdd_getD, convList_getD, zipAdd_getD, convList_getD] at this

/-- Specialized extraction for `pack A = (pack P * pack X) % B ^ N`. -/
theorem extract_mul_eq {A P X : List Nat} {N : Nat}
    (heq : pack A = (pack P * pack X) % B ^ N)
    (hA : ∀ x ∈ A, x < B) (hAlen : A.length ≤ N)
    (hR : ∀ i < N, evalConvList P X i < B) :
    ∀ i < N, A.getD i 0 = evalConvList P X i := by
  have hAlt : pack A < B ^ N :=
    Nat.lt_of_lt_of_le (pack_lt A hA) (Nat.pow_le_pow_right B_pos hAlen)
  have hmod : (pack A + pack [] * pack []) % B ^ N = (pack [] + pack P * pack X) % B ^ N := by
    simp only [pack, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    rw [Nat.mod_eq_of_lt hAlt, heq]
  have h1 := extract_poly_eq hmod
    (fun i hi => by
      simp only [evalConvList, List.length_nil, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      by_cases hlt : i < A.length
      · have : A.getD i 0 ∈ A := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
        exact hA _ this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact B_pos)
    (fun i hi => by simp only [List.getD_nil, Nat.zero_add]; exact hR i hi)
  intro i hi
  have := h1 i hi
  simpa [evalConvList] using this

/-- Specialized extraction for 4-slot shift `pack A = (pack X * B ^ 4) % B ^ N`. -/
theorem extract_shift4_eq {A X : List Nat} {N : Nat}
    (heq : pack A = (pack X * B ^ 4) % B ^ N)
    (hA : ∀ x ∈ A, x < B) (hAlen : A.length ≤ N)
    (hX : ∀ x ∈ X, x < B) :
    ∀ i < N, 4 ≤ i → A.getD i 0 = X.getD (i - 4) 0 := by
  have hX4 : pack ([0, 0, 0, 0] ++ X) = pack X * B ^ 4 := by
    rw [pack_append]
    have h0 : pack [0, 0, 0, 0] = 0 := by simp [pack]
    rw [h0, Nat.zero_add, Nat.mul_comm]
    rfl
  have hAlt : pack A < B ^ N :=
    Nat.lt_of_lt_of_le (pack_lt A hA) (Nat.pow_le_pow_right B_pos hAlen)
  have hmod : pack A % B ^ N = pack ([0, 0, 0, 0] ++ X) % B ^ N := by
    rw [Nat.mod_eq_of_lt hAlt, hX4, heq]
  have hA' : ∀ i < N, A.getD i 0 < B := fun i _ => by
    by_cases hlt : i < A.length
    · have : A.getD i 0 ∈ A := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      exact hA _ this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact B_pos
  have hX' : ∀ i < N, ([0, 0, 0, 0] ++ X).getD i 0 < B := fun i _ => by
    by_cases h4 : i < 4
    · have : ([0, 0, 0, 0] ++ X).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
        cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ _ => omega
      rw [this]; exact B_pos
    · have hget : ([0, 0, 0, 0] ++ X).getD i 0 = X.getD (i - 4) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        rfl
      rw [hget]
      by_cases hlt : i - 4 < X.length
      · have : X.getD (i - 4) 0 ∈ X := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
        exact hX _ this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact B_pos
  intro i hi h4
  have hget := getD_eq_of_pack_mod_eq hA' hX' hmod i hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)] at hget
  simpa [List.getD_eq_getElem?_getD] using hget

/-! ## Balanced Binary Tree `PTree` with Base-`B` Word Leaves -/

inductive PTree where
  | leaf (len : Nat) (val : Nat)
  | node (leftLen : Nat) (l r : PTree)

def leafToList : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => (v % B) :: leafToList k (v / B)

theorem leafToList_length (k v : Nat) : (leafToList k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [leafToList, ih]

def leafAllLt : Nat → Nat → Nat → Bool
  | 0, v, _ => v == 0
  | k + 1, v, bnd => decide (v % B < bnd) && leafAllLt k (v / B) bnd

theorem leafAllLt_sound (k v bnd : Nat) (_hbnd : bnd ≤ B) (h : leafAllLt k v bnd = true) :
    pack (leafToList k v) = v ∧ ∀ x ∈ leafToList k v, x < bnd := by
  induction k generalizing v with
  | zero =>
    simp only [leafAllLt, beq_iff_eq] at h
    subst h; simp [leafToList, pack]
  | succ k ih =>
    simp only [leafAllLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hp, hall⟩ := ih (v / B) h.2
    refine ⟨?_, ?_⟩
    · simp only [leafToList, pack, hp]
      have hdiv := Nat.div_add_mod v B
      omega
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl he => subst he; exact h.1
      | inr hr => exact hall x hr

def PTree.len : PTree → Nat
  | .leaf n _ => n
  | .node _ l r => l.len + r.len

def PTree.eval : PTree → Nat
  | .leaf _ v => v
  | .node n l r => l.eval + r.eval * powB n

def PTree.toList : PTree → List Nat
  | .leaf n v => leafToList n v
  | .node _ l r => l.toList ++ r.toList

theorem PTree.toList_length (t : PTree) : t.toList.length = t.len := by
  induction t with
  | leaf n v => exact leafToList_length n v
  | node _ l r ihl ihr => simp [PTree.toList, PTree.len, ihl, ihr]

def PTree.checkBound (bnd : Nat) : PTree → Bool
  | .leaf n v => leafAllLt n v bnd
  | .node n l r => decide (n = l.len ∧ n < 8192) && l.checkBound bnd && r.checkBound bnd

theorem PTree.checkBound_sound (t : PTree) (bnd : Nat) (hbnd : bnd ≤ B)
    (h : t.checkBound bnd = true) :
    t.eval = pack t.toList ∧ ∀ x ∈ t.toList, x < bnd := by
  induction t with
  | leaf n v =>
    have ⟨hp, hall⟩ := leafAllLt_sound n v bnd hbnd h
    exact ⟨hp.symm, hall⟩
  | node n l r ihl ihr =>
    simp only [PTree.checkBound, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hnl, hnlt⟩ := h.1.1
    have ⟨hel, halll⟩ := ihl h.1.2
    have ⟨her, hallr⟩ := ihr h.2
    refine ⟨?_, ?_⟩
    · subst hnl
      simp only [PTree.eval, PTree.toList, pack_append, PTree.toList_length,
        hel, her, powB_eq_pow l.len hnlt, Nat.mul_comm (pack r.toList)]
    · intro x hx
      cases List.mem_append.mp hx with
      | inl h1 => exact halll x h1
      | inr h2 => exact hallr x h2

/-! ## Leaf-by-Leaf Balanced Tree Checkers (Frobenius `C vs U`, Even Bound, Odd Bound) -/

/-- Helper: step through `2 * k` words of `vc` paired with `k` words of `vu1` (even indices)
    and `k` words of `vu2` (odd indices), verifying `c_{2r} < (u1_r + 1)^2` and
    `c_{2r+1} < (u2_r + 1)^2` for all `r ≥ 24`. -/
def leafCheckCvsU (base : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, vc, vu1, vu2 =>
    let c0 := vc % B
    let vc1 := vc / B
    let c1 := vc1 % B
    let vc2 := vc1 / B
    let u1 := vu1 % B
    let u2 := vu2 % B
    let ok := decide (base < 24) || (decide (c0 < (u1 + 1) * (u1 + 1)) && decide (c1 < (u2 + 1) * (u2 + 1)))
    ok && leafCheckCvsU (base + 1) k vc2 (vu1 / B) (vu2 / B)

theorem leafCheckCvsU_sound (base k vc vu1 vu2 : Nat)
    (h : leafCheckCvsU base k vc vu1 vu2 = true) :
    ∀ i < k, 24 ≤ base + i →
      (leafToList (2 * k) vc).getD (2 * i) 0 < ((leafToList k vu1).getD i 0 + 1) * ((leafToList k vu1).getD i 0 + 1) ∧
      (leafToList (2 * k) vc).getD (2 * i + 1) 0 < ((leafToList k vu2).getD i 0 + 1) * ((leafToList k vu2).getD i 0 + 1) := by
  induction k generalizing base vc vu1 vu2 with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [leafCheckCvsU, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro i hi h24
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k]
    cases i with
    | zero =>
      have hge24 : ¬(base < 24) := by omega
      rcases h.1 with hlt | hok
      · exact absurd hlt hge24
      · simp only [Nat.mul_zero, Nat.zero_add, leafToList, List.getD_cons_zero, List.getD_cons_succ]
        exact hok
    | succ i' =>
      have hih := ih (base + 1) (vc / B / B) (vu1 / B) (vu2 / B) h.2 i' (by omega) (by omega)
      have he1 : 2 * (i' + 1) = (2 * i' + 1) + 1 := by omega
      have he2 : 2 * (i' + 1) + 1 = (2 * i' + 2) + 1 := by omega
      simp only [leafToList, List.getD_cons_succ, he1, he2]
      exact hih

def checkCvsU (base : Nat) : PTree → PTree → PTree → Bool
  | .leaf lc vc, .leaf l1 vu1, .leaf l2 vu2 =>
    decide (l1 = l2 ∧ lc = 2 * l1) && leafCheckCvsU base l1 vc vu1 vu2
  | .node _ cl cr, .node _ u1l u1r, .node _ u2l u2r =>
    decide (u1l.len = u2l.len ∧ cl.len = 2 * u1l.len) &&
    checkCvsU base cl u1l u2l &&
    checkCvsU (base + u1l.len) cr u1r u2r
  | _, _, _ => false

theorem checkCvsU_sound (base : Nat) (cT u1T u2T : PTree)
    (h : checkCvsU base cT u1T u2T = true) :
    u1T.len = u2T.len ∧ cT.len = 2 * u1T.len ∧
    ∀ i < u1T.len, 24 ≤ base + i →
      cT.toList.getD (2 * i) 0 < (u1T.toList.getD i 0 + 1) * (u1T.toList.getD i 0 + 1) ∧
      cT.toList.getD (2 * i + 1) 0 < (u2T.toList.getD i 0 + 1) * (u2T.toList.getD i 0 + 1) := by
  induction cT generalizing base u1T u2T with
  | leaf lc vc =>
    cases u1T with
    | node _ _ _ => simp [checkCvsU] at h
    | leaf l1 vu1 =>
      cases u2T with
      | node _ _ _ => simp [checkCvsU] at h
      | leaf l2 vu2 =>
        simp only [checkCvsU, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨hl12, hlc⟩, hleaf⟩
        subst hl12; subst hlc
        exact ⟨rfl, rfl, leafCheckCvsU_sound base l1 vc vu1 vu2 hleaf⟩
  | node nc cl cr ihcl ihcr =>
    cases u1T with
    | leaf _ _ => simp [checkCvsU] at h
    | node n1 u1l u1r =>
      cases u2T with
      | leaf _ _ => simp [checkCvsU] at h
      | node n2 u2l u2r =>
        simp only [checkCvsU, Bool.and_eq_true, decide_eq_true_eq] at h
        have ⟨hlu, hlc⟩ := h.1.1
        have ⟨hl12, hlc', hleft⟩ := ihcl base u1l u2l h.1.2
        have ⟨hr12, hrc', hright⟩ := ihcr (base + u1l.len) u1r u2r h.2
        refine ⟨by simp [PTree.len, hl12, hr12], by simp [PTree.len, hlc', hrc']; omega, ?_⟩
        intro i hi h24
        simp only [PTree.len] at hi
        by_cases hlt : i < u1l.len
        · have hget_c0 : (cl.toList ++ cr.toList).getD (2 * i) 0 = cl.toList.getD (2 * i) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
          have hget_c1 : (cl.toList ++ cr.toList).getD (2 * i + 1) 0 = cl.toList.getD (2 * i + 1) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
          have hget_u1 : (u1l.toList ++ u1r.toList).getD i 0 = u1l.toList.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
          have hget_u2 : (u2l.toList ++ u2r.toList).getD i 0 = u2l.toList.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
          simp only [PTree.toList, hget_c0, hget_c1, hget_u1, hget_u2]
          exact hleft i hlt h24
        · let j := i - u1l.len
          have hget_c0 : (cl.toList ++ cr.toList).getD (2 * i) 0 = cr.toList.getD (2 * j) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [PTree.toList_length]; omega)]
            rw [PTree.toList_length, show 2 * i - cl.len = 2 * j by omega]
          have hget_c1 : (cl.toList ++ cr.toList).getD (2 * i + 1) 0 = cr.toList.getD (2 * j + 1) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [PTree.toList_length]; omega)]
            rw [PTree.toList_length, show 2 * i + 1 - cl.len = 2 * j + 1 by omega]
          have hget_u1 : (u1l.toList ++ u1r.toList).getD i 0 = u1r.toList.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [PTree.toList_length]; omega)]
            rw [PTree.toList_length]
          have hget_u2 : (u2l.toList ++ u2r.toList).getD i 0 = u2r.toList.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [PTree.toList_length]; omega)]
            rw [PTree.toList_length, ← hl12]
          simp only [PTree.toList, hget_c0, hget_c1, hget_u1, hget_u2]
          exact hright j (by omega) (by omega)

/-- Leaf-by-leaf checker for `4 * (qEv[m] + tailEv[m]) < p[m]` on `60 ≤ m < 2000`. -/
def leafCheckEven (base : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, vp, vq, vt =>
    let ok := decide (base < 60 ∨ 2000 ≤ base) || decide (4 * (vq % B + vt % B) < vp % B)
    ok && leafCheckEven (base + 1) k (vp / B) (vq / B) (vt / B)

theorem leafCheckEven_sound (base k vp vq vt : Nat)
    (h : leafCheckEven base k vp vq vt = true) :
    ∀ i < k, 60 ≤ base + i → base + i < 2000 →
      4 * ((leafToList k vq).getD i 0 + (leafToList k vt).getD i 0) < (leafToList k vp).getD i 0 := by
  induction k generalizing base vp vq vt with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [leafCheckEven, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro i hi hlo hhi
    cases i with
    | zero =>
      rcases h.1 with hout | hok
      · omega
      · simp only [leafToList, List.getD_cons_zero]; exact hok
    | succ i' =>
      simp only [leafToList, List.getD_cons_succ]
      exact ih (base + 1) (vp / B) (vq / B) (vt / B) h.2 i' (by omega) (by omega) (by omega)

def checkEvenBound (base : Nat) : PTree → PTree → PTree → Bool
  | .leaf lp vp, .leaf lq vq, .leaf lt vt =>
    decide (lp = lq ∧ lp = lt) && leafCheckEven base lp vp vq vt
  | .node _ pl pr, .node _ ql qr, .node _ tl tr =>
    decide (pl.len = ql.len ∧ pl.len = tl.len) &&
    checkEvenBound base pl ql tl &&
    checkEvenBound (base + pl.len) pr qr tr
  | _, _, _ => false

theorem checkEvenBound_sound (base : Nat) (pT qT tT : PTree)
    (h : checkEvenBound base pT qT tT = true) :
    pT.len = qT.len ∧ pT.len = tT.len ∧
    ∀ i < pT.len, 60 ≤ base + i → base + i < 2000 →
      4 * (qT.toList.getD i 0 + tT.toList.getD i 0) < pT.toList.getD i 0 := by
  induction pT generalizing base qT tT with
  | leaf lp vp =>
    cases qT with
    | node _ _ _ => simp [checkEvenBound] at h
    | leaf lq vq =>
      cases tT with
      | node _ _ _ => simp [checkEvenBound] at h
      | leaf lt vt =>
        simp only [checkEvenBound, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨h1, h2⟩, hleaf⟩
        subst h1; subst h2
        exact ⟨rfl, rfl, leafCheckEven_sound base lp vp vq vt hleaf⟩
  | node _ pl pr ihpl ihpr =>
    cases qT with
    | leaf _ _ => simp [checkEvenBound] at h
    | node _ ql qr =>
      cases tT with
      | leaf _ _ => simp [checkEvenBound] at h
      | node _ tl tr =>
        simp only [checkEvenBound, Bool.and_eq_true, decide_eq_true_eq] at h
        have ⟨hl1, hl2, hleft⟩ := ihpl base ql tl h.1.2
        have ⟨hr1, hr2, hright⟩ := ihpr (base + pl.len) qr tr h.2
        refine ⟨by simp [PTree.len, hl1, hr1], by simp [PTree.len, hl2, hr2], ?_⟩
        intro i hi hlo hhi
        simp only [PTree.len] at hi
        by_cases hlt : i < pl.len
        · have gp : (pl.toList ++ pr.toList).getD i 0 = pl.toList.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
          have gq : (ql.toList ++ qr.toList).getD i 0 = ql.toList.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
          have gt : (tl.toList ++ tr.toList).getD i 0 = tl.toList.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
          simp only [PTree.toList, gp, gq, gt]
          exact hleft i hlt hlo hhi
        · let j := i - pl.len
          have gp : (pl.toList ++ pr.toList).getD i 0 = pr.toList.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [PTree.toList_length]; omega), PTree.toList_length]
          have gq : (ql.toList ++ qr.toList).getD i 0 = qr.toList.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [PTree.toList_length]; omega), PTree.toList_length, ← hl1]
          have gt : (tl.toList ++ tr.toList).getD i 0 = tr.toList.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [PTree.toList_length]; omega), PTree.toList_length, ← hl2]
          simp only [PTree.toList, gp, gq, gt]
          exact hright j (by omega) (by omega) (by omega)

/-- Leaf-by-leaf checker for `5 * (qOd[m] + tailOd[m]) + ((m - 4) / 2 + 1) < p[m] + p[m - 4]`
    on `60 ≤ m < 2400`. -/
def leafCheckOdd (base : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | k + 1, vp, vp4, vq, vt =>
    let ok := decide (base < 60) ||
      decide (5 * (vq % B + vt % B) + ((base - 4) / 2 + 1) < vp % B + vp4 % B)
    ok && leafCheckOdd (base + 1) k (vp / B) (vp4 / B) (vq / B) (vt / B)

theorem leafCheckOdd_sound (base k vp vp4 vq vt : Nat)
    (h : leafCheckOdd base k vp vp4 vq vt = true) :
    ∀ i < k, 60 ≤ base + i →
      5 * ((leafToList k vq).getD i 0 + (leafToList k vt).getD i 0) + ((base + i - 4) / 2 + 1) <
        (leafToList k vp).getD i 0 + (leafToList k vp4).getD i 0 := by
  induction k generalizing base vp vp4 vq vt with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [leafCheckOdd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro i hi hlo
    cases i with
    | zero =>
      rcases h.1 with hout | hok
      · omega
      · simp only [Nat.add_zero, leafToList, List.getD_cons_zero]; exact hok
    | succ i' =>
      simp only [leafToList, List.getD_cons_succ]
      have := ih (base + 1) (vp / B) (vp4 / B) (vq / B) (vt / B) h.2 i' (by omega) (by omega)
      rwa [show base + 1 + i' = base + (i' + 1) by omega] at this

def checkOddBound (base : Nat) : PTree → PTree → PTree → PTree → Bool
  | .leaf lp vp, .leaf lp4 vp4, .leaf lq vq, .leaf lt vt =>
    decide (lp = lp4 ∧ lp = lq ∧ lp = lt) && leafCheckOdd base lp vp vp4 vq vt
  | .node _ pl pr, .node _ p4l p4r, .node _ ql qr, .node _ tl tr =>
    decide (pl.len = p4l.len ∧ pl.len = ql.len ∧ pl.len = tl.len) &&
    checkOddBound base pl p4l ql tl &&
    checkOddBound (base + pl.len) pr p4r qr tr
  | _, _, _, _ => false

theorem checkOddBound_sound (base : Nat) (pT p4T qT tT : PTree)
    (h : checkOddBound base pT p4T qT tT = true) :
    pT.len = p4T.len ∧ pT.len = qT.len ∧ pT.len = tT.len ∧
    ∀ i < pT.len, 60 ≤ base + i →
      5 * (qT.toList.getD i 0 + tT.toList.getD i 0) + ((base + i - 4) / 2 + 1) <
        pT.toList.getD i 0 + p4T.toList.getD i 0 := by
  induction pT generalizing base p4T qT tT with
  | leaf lp vp =>
    cases p4T with
    | node _ _ _ => simp [checkOddBound] at h
    | leaf lp4 vp4 =>
      cases qT with
      | node _ _ _ => simp [checkOddBound] at h
      | leaf lq vq =>
        cases tT with
        | node _ _ _ => simp [checkOddBound] at h
        | leaf lt vt =>
          simp only [checkOddBound, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨h1, h2, h3⟩, hleaf⟩
          subst h1; subst h2; subst h3
          exact ⟨rfl, rfl, rfl, leafCheckOdd_sound base lp vp vp4 vq vt hleaf⟩
  | node _ pl pr ihpl ihpr =>
    cases p4T with
    | leaf _ _ => simp [checkOddBound] at h
    | node _ p4l p4r =>
      cases qT with
      | leaf _ _ => simp [checkOddBound] at h
      | node _ ql qr =>
        cases tT with
        | leaf _ _ => simp [checkOddBound] at h
        | node _ tl tr =>
          simp only [checkOddBound, Bool.and_eq_true, decide_eq_true_eq] at h
          have ⟨hl0, hl1, hl2, hleft⟩ := ihpl base p4l ql tl h.1.2
          have ⟨hr0, hr1, hr2, hright⟩ := ihpr (base + pl.len) p4r qr tr h.2
          refine ⟨by simp [PTree.len, hl0, hr0], by simp [PTree.len, hl1, hr1],
                  by simp [PTree.len, hl2, hr2], ?_⟩
          intro i hi hlo
          simp only [PTree.len] at hi
          by_cases hlt : i < pl.len
          · have gp : (pl.toList ++ pr.toList).getD i 0 = pl.toList.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
            have gp4 : (p4l.toList ++ p4r.toList).getD i 0 = p4l.toList.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
            have gq : (ql.toList ++ qr.toList).getD i 0 = ql.toList.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
            have gt : (tl.toList ++ tr.toList).getD i 0 = tl.toList.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [PTree.toList_length]; omega)]
            simp only [PTree.toList, gp, gp4, gq, gt]
            exact hleft i hlt hlo
          · let j := i - pl.len
            have gp : (pl.toList ++ pr.toList).getD i 0 = pr.toList.getD j 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by rw [PTree.toList_length]; omega), PTree.toList_length]
            have gp4 : (p4l.toList ++ p4r.toList).getD i 0 = p4r.toList.getD j 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by rw [PTree.toList_length]; omega), PTree.toList_length, ← hl0]
            have gq : (ql.toList ++ qr.toList).getD i 0 = qr.toList.getD j 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by rw [PTree.toList_length]; omega), PTree.toList_length, ← hl1]
            have gt : (tl.toList ++ tr.toList).getD i 0 = tr.toList.getD j 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by rw [PTree.toList_length]; omega), PTree.toList_length, ← hl2]
            simp only [PTree.toList, gp, gp4, gq, gt]
            have := hright j (by omega) (by omega)
            rwa [show base + pl.len + j = base + i by omega] at this

/-! ## Fast Balanced `packFast` and Sparse `packSparse` for Small Polynomials -/

def packFastAux : Nat → List Nat → Nat
  | 0, xs => pack xs
  | fuel + 1, xs =>
    if xs.length ≤ 8 then pack xs
    else
      let mid := xs.length / 2
      packFastAux fuel (xs.take mid) + packFastAux fuel (xs.drop mid) * powB mid

def packFast (xs : List Nat) : Nat := packFastAux 14 xs

theorem packFastAux_eq (fuel : Nat) (xs : List Nat) (hlen : xs.length < 8192) :
    packFastAux fuel xs = pack xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    unfold packFastAux
    by_cases hle : xs.length ≤ 8
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      let mid := xs.length / 2
      have htlen : (xs.take mid).length = mid := by rw [List.length_take]; omega
      have h1 := ih (xs.take mid) (by omega)
      have h2 := ih (xs.drop mid) (by rw [List.length_drop]; omega)
      calc packFastAux fuel (xs.take mid) + packFastAux fuel (xs.drop mid) * powB mid
          = pack (xs.take mid) + B ^ (xs.take mid).length * pack (xs.drop mid) := by
            rw [h1, h2, powB_eq_pow mid (by omega), htlen, Nat.mul_comm (pack (xs.drop mid))]
        _ = pack (xs.take mid ++ xs.drop mid) := (pack_append _ _).symm
        _ = pack xs := by rw [List.take_append_drop]

theorem packFast_eq (xs : List Nat) (hlen : xs.length < 8192) :
    packFast xs = pack xs :=
  packFastAux_eq 14 xs hlen

def packSparse (terms : List (Nat × Nat)) : Nat :=
  (terms.map (fun p => p.2 * powB p.1)).sum

def evalSparse (terms : List (Nat × Nat)) (a : Nat → Nat) (n : Nat) : Nat :=
  (terms.map (fun p => if p.1 ≤ n then p.2 * a (n - p.1) else 0)).sum

def sparseToList (terms : List (Nat × Nat)) (N : Nat) : List Nat :=
  (List.range N).map (fun i => (terms.filter (fun p => p.1 == i)).map Prod.snd |>.sum)

theorem packSparse_eq_pack (terms : List (Nat × Nat)) (N : Nat)
    (hN : N < 8192) (hlt : ∀ p ∈ terms, p.1 < N) :
    packSparse terms = pack (sparseToList terms N) := by
  induction terms with
  | nil =>
    simp only [packSparse, List.map_nil, List.sum_nil, sparseToList]
    have hz : ∀ l : List Nat, pack (l.map (fun _ => 0)) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [pack, ih]
    simpa using (hz (List.range N)).symm
  | cons t ts ih =>
    have ht : t.1 < N := hlt t (by simp)
    have hts := ih (fun p hp => hlt p (by simp [hp]))
    have hsingle : ∀ (idx c : Nat), idx < N →
        c * B ^ idx = pack ((List.range N).map (fun i => if idx == i then c else 0)) := by
      intro idx c hidx
      have hsplit : List.range N = List.range idx ++ [idx] ++ (List.range (N - idx - 1)).map (idx + 1 + ·) := by
        have h1 : N = idx + (1 + (N - idx - 1)) := by omega
        calc List.range N = List.range (idx + (1 + (N - idx - 1))) := by rw [← h1]
          _ = List.range idx ++ (List.range (1 + (N - idx - 1))).map (idx + ·) := List.range_add _ _
          _ = List.range idx ++ ([0] ++ (List.range (N - idx - 1)).map (1 + ·)).map (idx + ·) := by
              congr 2; rw [List.range_add 1 (N - idx - 1)]; rfl
          _ = List.range idx ++ [idx] ++ (List.range (N - idx - 1)).map (idx + 1 + ·) := by
              rw [List.map_append, List.map_singleton, Nat.add_zero, List.map_map, List.append_assoc]
              congr 2; apply List.map_congr_left; intro k _; simp only [Function.comp_apply]; omega
      rw [hsplit, List.map_append, List.map_append, pack_append, pack_append]
      have hz1 : ∀ l : List Nat, (∀ x ∈ l, x ≠ idx) →
          pack (l.map (fun i => if idx == i then c else 0)) = 0 := by
        intro l hl; induction l with
        | nil => rfl
        | cons a r ihr =>
          have ha : (idx == a) = false := by
            have := hl a (by simp); simp [show idx ≠ a from Ne.symm this]
          simp only [List.map_cons, ha, Bool.false_eq_true, ↓reduceIte, pack,
            ihr (fun x hx => hl x (by simp [hx])), Nat.mul_zero, Nat.add_zero]
      have h0a := hz1 (List.range idx) (fun x hx => by rw [List.mem_range] at hx; omega)
      have h0b := hz1 ((List.range (N - idx - 1)).map (idx + 1 + ·)) (fun x hx => by
        rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; omega)
      rw [h0a, h0b, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.length_map, List.length_range]
      simp [pack, Nat.mul_comm]
    change t.2 * powB t.1 + packSparse ts = pack (sparseToList (t :: ts) N)
    rw [hts, powB_eq_pow t.1 (by omega), hsingle t.1 t.2 ht, ← pack_zipAdd]
    congr 1
    apply list_eq_of_length_getD
    · have hza : ∀ xs ys : List Nat, xs.length = ys.length → (zipAdd xs ys).length = xs.length := by
        intro xs; induction xs with
        | nil => intro ys h; cases ys <;> simp_all [zipAdd]
        | cons _ _ ihx => intro ys h; cases ys with | nil => simp at h | cons _ _ => simp [zipAdd, ihx _ (by simpa using h)]
      rw [hza _ _ (by simp [sparseToList])]; simp [sparseToList]
    · intro i hi
      have hiN : i < N := by
        have hza : ∀ xs ys : List Nat, xs.length = ys.length → (zipAdd xs ys).length = xs.length := by
          intro xs; induction xs with
          | nil => intro ys h; cases ys <;> simp_all [zipAdd]
          | cons _ _ ihx => intro ys h; cases ys with | nil => simp at h | cons _ _ => simp [zipAdd, ihx _ (by simpa using h)]
        rw [hza _ _ (by simp [sparseToList]), List.length_map, List.length_range] at hi
        exact hi
      rw [zipAdd_getD]
      simp only [sparseToList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hiN, Option.map_some, Option.getD_some, List.filter_cons]
      by_cases h : t.1 = i <;> simp [h]

theorem evalConvList_sparseToList (terms : List (Nat × Nat)) (N : Nat) (ys : List Nat) (n : Nat)
    (_hn : n < N) (hlt : ∀ p ∈ terms, p.1 < N) :
    evalConvList (sparseToList terms N) ys n = evalSparse terms (fun k => ys.getD k 0) n := by
  induction terms with
  | nil =>
    simp only [evalSparse, List.map_nil, List.sum_nil, evalConvList, sparseToList,
      List.length_map, List.length_range]
    have hz : ∀ l : List Nat,
        (l.map (fun i => if i ≤ n then ((List.range N).map (fun _ => 0)).getD i 0 * ys.getD (n - i) 0 else 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons a r ihr =>
        simp only [List.map_cons, List.sum_cons, ihr, Nat.add_zero]
        by_cases h1 : a ≤ n
        · by_cases h2 : a < N
          · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h2]
          · have hgn : (List.range N)[a]? = none := List.getElem?_eq_none (by rw [List.length_range]; omega)
            simp [h1, List.getD_eq_getElem?_getD, List.getElem?_map, hgn]
        · simp [h1]
    exact hz (List.range N)
  | cons t ts ih =>
    have ht : t.1 < N := hlt t (by simp)
    have hts := ih (fun p hp => hlt p (by simp [hp]))
    simp only [evalSparse, List.map_cons, List.sum_cons, ← hts]
    unfold evalConvList
    simp only [sparseToList, List.length_map, List.length_range]
    have hadd : ∀ l : List Nat, (∀ i ∈ l, i < N) →
        (l.map (fun i => if i ≤ n then
          ((List.range N).map (fun j => ((List.filter (fun p => p.1 == j) (t :: ts)).map Prod.snd).sum)).getD i 0 * ys.getD (n - i) 0
          else 0)).sum =
        (l.map (fun i => if i ≤ n then (if t.1 == i then t.2 else 0) * ys.getD (n - i) 0 else 0)).sum +
        (l.map (fun i => if i ≤ n then
          ((List.range N).map (fun j => ((List.filter (fun p => p.1 == j) ts).map Prod.snd).sum)).getD i 0 * ys.getD (n - i) 0
          else 0)).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a r ihr =>
        have haN : a < N := hl a (by simp)
        have hr := ihr (fun x hx => hl x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, hr]
        by_cases han : a ≤ n
        · have hget1 : ((List.range N).map (fun j => ((List.filter (fun p => p.1 == j) (t :: ts)).map Prod.snd).sum)).getD a 0 =
              ((List.filter (fun p => p.1 == a) (t :: ts)).map Prod.snd).sum := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range haN]; rfl
          have hget2 : ((List.range N).map (fun j => ((List.filter (fun p => p.1 == j) ts).map Prod.snd).sum)).getD a 0 =
              ((List.filter (fun p => p.1 == a) ts).map Prod.snd).sum := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range haN]; rfl
          simp only [han, ↓reduceIte]
          rw [hget1, hget2, List.filter_cons]
          cases h : (t.1 == a)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; omega
          · simp only [↓reduceIte, List.map_cons, List.sum_cons, Nat.add_mul]; omega
        · simp only [han, ↓reduceIte]; omega
    rw [hadd (List.range N) (fun i hi => by rw [List.mem_range] at hi; exact hi)]
    have hts' : ((List.range N).map (fun i => if i ≤ n then
        ((List.range N).map (fun j => ((List.filter (fun p => p.1 == j) ts).map Prod.snd).sum)).getD i 0 * ys.getD (n - i) 0
        else 0)).sum = evalSparse ts (fun k => ys.getD k 0) n := by
      simpa [evalConvList, sparseToList] using hts
    rw [hts']
    congr 1
    have hsingle : ∀ l : List Nat, l.Nodup →
        (l.map (fun i => if i ≤ n then (if t.1 == i then t.2 else 0) * ys.getD (n - i) 0 else 0)).sum =
        if t.1 ∈ l ∧ t.1 ≤ n then t.2 * ys.getD (n - t.1) 0 else 0 := by
      intro l hnd; induction l with
      | nil => simp
      | cons a r ihr =>
        have ⟨hanot, hrnd⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, ihr hrnd]
        by_cases heq : t.1 = a
        · subst heq
          have hnot2 : ¬(t.1 ∈ r ∧ t.1 ≤ n) := fun h => hanot h.1
          rw [if_neg hnot2, Nat.add_zero]
          by_cases hle : t.1 ≤ n
          · simp [hle]
          · simp [hle]
        · have hne : (t.1 == a) = false := by simp [heq]
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
            List.mem_cons, heq, false_or]
          by_cases han : a ≤ n <;> simp [han]
    rw [hsingle (List.range N) (nodup_range' N)]
    have hmem : t.1 ∈ List.range N := by rw [List.mem_range]; exact ht
    by_cases hle : t.1 ≤ n <;> simp [hmem, hle]

end PartitionParity
