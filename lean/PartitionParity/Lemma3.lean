/-
  Lemma 3.3 (Elementary polynomial-decay bound on p_ge 2 r / p r and r / p r).

  Pure Lean 4 (no Mathlib dependency).
-/

import PartitionParity.Defs
import PartitionParity.Transfer

namespace PartitionParity

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fallingProd : Nat → Nat → Nat
  | _, 0 => 1
  | m, k + 1 => m * fallingProd (m - 1) k

theorem binom_mul_fact_eq_falling (m k : Nat) :
    binom m k * fact k = fallingProd m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [binom, fact, fallingProd]
  | succ m ih =>
    cases k with
    | zero => simp [binom, fact, fallingProd]
    | succ k =>
      have hrec : ∀ a b : Nat, binom a (b + 1) * (b + 1) = a * binom (a - 1) b := by
        intro a; induction a with
        | zero => intro _; simp [binom]
        | succ a iha =>
          intro b; cases b with
          | zero =>
            have hb1 : ∀ x : Nat, binom x 1 = x := by
              intro x; induction x with | zero => simp [binom] | succ x ihx => simp [binom, ihx]; omega
            simp [hb1, binom]; omega
          | succ b' =>
            simp only [Nat.add_sub_cancel, binom]
            rw [Nat.add_mul]
            have hleft : binom a (b' + 1) * (b' + 2) = binom a (b' + 1) * (b' + 1) + binom a (b' + 1) := by
              rw [Nat.mul_succ]
            have hright := iha (b' + 1)
            have hleft2 := iha b'
            cases a with
            | zero => simp [binom]
            | succ a' =>
              simp only [Nat.add_sub_cancel] at hright hleft2 ⊢
              rw [hleft, hleft2, hright]; simp only [binom]
              calc (a' + 1) * binom a' b' + (binom a' b' + binom a' (b' + 1)) + (a' + 1) * binom a' (b' + 1)
                  = (a' + 1) * (binom a' b' + binom a' (b' + 1)) + (binom a' b' + binom a' (b' + 1)) := by
                    rw [Nat.mul_add]; omega
                _ = (a' + 2) * (binom a' b' + binom a' (b' + 1)) := by
                    rw [Nat.add_mul (a' + 1) 1, Nat.one_mul]
      calc binom (m + 1) (k + 1) * fact (k + 1)
          = (binom (m + 1) (k + 1) * (k + 1)) * fact k := by simp [fact, Nat.mul_assoc]
        _ = ((m + 1) * binom m k) * fact k := by rw [hrec (m + 1) k, Nat.add_sub_cancel]
        _ = (m + 1) * (binom m k * fact k) := by rw [Nat.mul_assoc]
        _ = fallingProd (m + 1) (k + 1) := by rw [ih k]; rfl

theorem fallingProd_le_pow (m k : Nat) : fallingProd m k ≤ m ^ k := by
  induction k generalizing m with
  | zero => simp [fallingProd]
  | succ k ih =>
    simp only [fallingProd, Nat.pow_succ, Nat.mul_comm (m ^ k) m]
    exact Nat.mul_le_mul_left m (Nat.le_trans (ih (m - 1)) (Nat.pow_le_pow_left (Nat.sub_le m 1) k))

theorem pow_le_fallingProd_add (r k : Nat) : r ^ k ≤ fallingProd (r + k - 1) k := by
  induction k generalizing r with
  | zero => simp [fallingProd]
  | succ k ih =>
    simp only [fallingProd, Nat.pow_succ, Nat.mul_comm (r ^ k) r]
    rw [show r + (k + 1) - 1 - 1 = r + k - 1 by omega]
    exact Nat.mul_le_mul (by omega) (ih r)

theorem binom_mul_fact_le_pow (m k : Nat) : binom m k * fact k ≤ m ^ k := by
  rw [binom_mul_fact_eq_falling]; exact fallingProd_le_pow m k

theorem pow_le_binom_mul_fact (r k : Nat) : r ^ k ≤ binom (r + k) k * fact k := by
  rw [binom_mul_fact_eq_falling]
  have hmono : ∀ a b c : Nat, a ≤ b → fallingProd a c ≤ fallingProd b c := by
    intro a b c; induction c generalizing a b with
    | zero => intro _; simp [fallingProd]
    | succ c ih => intro h; simp only [fallingProd]; exact Nat.mul_le_mul h (ih (a - 1) (b - 1) (by omega))
  exact Nat.le_trans (pow_le_fallingProd_add r k) (hmono _ _ k (by omega))

/-! ## Weak Compositions (Pascal Recurrence) -/

def weakCompsP : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | 1, n => [[n]]
  | k + 2, 0 => [List.replicate (k + 2) 0]
  | k + 2, n + 1 =>
    (weakCompsP (k + 1) (n + 1)).map (0 :: ·) ++
    (weakCompsP (k + 2) n).map (fun l => (l.headD 0 + 1) :: l.tail)
termination_by k n => k + n

theorem weakCompsP_length : ∀ k n : Nat, (weakCompsP (k + 1) n).length = binom (n + k) k
  | 0, n => by simp [weakCompsP, binom]
  | k + 1, 0 => by
    have hdiag : ∀ m : Nat, binom m m = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have hgt : ∀ a b : Nat, a < b → binom a b = 0 := by
          intro a; induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ a iha => intro b hb; cases b with
            | zero => omega
            | succ b => simp only [binom, iha b (by omega), iha (b + 1) (by omega)]
        simp only [binom, ih, hgt m (m + 1) (Nat.lt_succ_self m)]
    simpa [weakCompsP] using (hdiag (k + 1)).symm
  | k + 1, n + 1 => by
    unfold weakCompsP
    rw [List.length_append, List.length_map, List.length_map,
        weakCompsP_length k (n + 1), weakCompsP_length (k + 1) n]
    rw [show n + 1 + k = n + k + 1 by omega, show n + (k + 1) = n + k + 1 by omega,
        show n + 1 + (k + 1) = n + k + 1 + 1 by omega]
    rfl

theorem weakCompsP_spec : ∀ (k n : Nat),
    (∀ c ∈ weakCompsP k n, c.length = k ∧ c.sum = n) ∧
    (weakCompsP k n).Nodup ∧
    (∀ c : List Nat, c.length = k → c.sum = n → c ∈ weakCompsP k n)
  | 0, 0 => ⟨by simp [weakCompsP], by simp [weakCompsP], fun c hl _ => by cases c <;> simp [weakCompsP] at hl ⊢⟩
  | 0, _ + 1 => ⟨by simp [weakCompsP], by simp [weakCompsP], fun c hl hs => by cases c <;> simp at hl hs⟩
  | 1, n => ⟨by simp [weakCompsP], by simp [weakCompsP], fun c hl hs => by
      cases c with | nil => simp at hl | cons a t => cases t with
        | nil => simp at hs; subst hs; simp [weakCompsP] | cons _ _ => simp at hl⟩
  | k + 2, 0 => ⟨fun c hc => by simp [weakCompsP] at hc; subst hc; simp [sum_replicate], by simp [weakCompsP],
      fun c hl hs => by
        have hz : ∀ xs : List Nat, xs.sum = 0 → xs = List.replicate xs.length 0 := by
          intro xs; induction xs with | nil => simp | cons _ _ ih =>
            intro h; simp at h; rw [h.1, ih h.2]; simp [List.replicate_succ]
        simp [weakCompsP]; rw [hz c hs, hl]⟩
  | k + 2, n + 1 => by
    have ⟨s1, nd1, c1⟩ := weakCompsP_spec (k + 1) (n + 1)
    have ⟨s2, nd2, c2⟩ := weakCompsP_spec (k + 2) n
    unfold weakCompsP
    refine ⟨?_, ?_, ?_⟩
    · intro c hc; rw [List.mem_append] at hc
      cases hc with
      | inl hl => rw [List.mem_map] at hl; rcases hl with ⟨r, hr, rfl⟩
                  have ⟨hln, hsm⟩ := s1 r hr; exact ⟨by simp [hln], by simp [hsm]⟩
      | inr hr => rw [List.mem_map] at hr; rcases hr with ⟨r, hr', rfl⟩
                  have ⟨hln, hsm⟩ := s2 r hr'
                  cases r with | nil => simp at hln | cons _ _ => simp at hln hsm ⊢; exact ⟨hln, by omega⟩
    · rw [nodup_append_iff]
      refine ⟨nodup_map_of_inj nd1 (fun _ _ h => (List.cons.inj h).2), ?_, fun x hx1 hx2 => by
        rw [List.mem_map] at hx1 hx2; rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, he⟩
        have := (List.cons.inj he).1; omega⟩
      have aux : ∀ xs : List (List Nat), xs.Nodup → (∀ l ∈ xs, 0 < l.length) →
          (xs.map (fun l => (l.headD 0 + 1) :: l.tail)).Nodup := by
        intro xs hnd hlp; induction xs with
        | nil => simp
        | cons a r ihr =>
          have ⟨han, hrn⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => by
            rw [List.mem_map] at hmem; rcases hmem with ⟨b, hb, heq⟩
            have ha0 := hlp a (by simp); have hb0 := hlp b (by simp [hb])
            cases a with | nil => simp at ha0 | cons _ _ =>
            cases b with | nil => simp at hb0 | cons _ _ =>
              simp only [List.headD_cons, List.tail_cons, List.cons.injEq] at heq
              have : _ = _ := Nat.succ.inj heq.1; subst this; rw [heq.2] at hb; exact han hb,
            ihr hrn (fun l hl => hlp l (by simp [hl]))⟩
      exact aux _ nd2 (fun l hl => by have := (s2 l hl).1; omega)
    · intro c hl hs
      cases c with | nil => simp at hl | cons a t =>
      simp only [List.length_cons] at hl; simp only [List.sum_cons] at hs
      rw [List.mem_append]
      cases a with
      | zero => left; rw [List.mem_map]; exact ⟨t, c1 t (by omega) (by omega), rfl⟩
      | succ a' => right; rw [List.mem_map]; exact ⟨a' :: t, c2 (a' :: t) (by simp; omega) (by simp; omega), by simp⟩

/-! ## Part C: Lower Bound `r^(S-1) ≤ S! * (S-1)! * p r` -/

def remTuplesD : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[]]
  | k + 2 => (List.range (k + 2)).flatMap (fun r => (remTuplesD (k + 1)).map (r :: ·))

theorem remTuplesD_length : ∀ S : Nat, (remTuplesD S).length = fact S
  | 0 => rfl
  | 1 => rfl
  | S + 2 => by
    unfold remTuplesD
    have aux : ∀ rs : List Nat,
        (rs.flatMap (fun r => (remTuplesD (S + 1)).map (r :: ·))).length =
        rs.length * (remTuplesD (S + 1)).length := by
      intro rs; induction rs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul]; omega
    rw [aux, List.length_range, remTuplesD_length (S + 1)]; rfl

def splitComp : Nat → List Nat → List Nat × List Nat
  | 0, _ => ([], [])
  | 1, _ => ([], [])
  | k + 2, zj :: rest =>
    let (pRest, rRest) := splitComp (k + 1) rest
    (List.replicate (zj / (k + 2)) (k + 2) ++ pRest, (zj % (k + 2)) :: rRest)
  | _ + 2, [] => ([], [])

def buildComp (rho : List Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | 1, _ => []
  | k + 2, rem :: rest => ((k + 2) * mult rho (k + 2) + rem) :: buildComp rho (k + 1) rest
  | _ + 2, [] => []

def partRemFromComp (r : Nat) (z : List Nat) : List Nat × List Nat :=
  let pr := splitComp z.length z
  (pr.1 ++ List.replicate (r - pr.1.sum) 1, pr.2)

def compFromPartRem (r : Nat) (rho rems : List Nat) : List Nat :=
  let hi := buildComp rho (rems.length + 1) rems
  hi ++ [r - hi.sum]

theorem partRem_is_inv (S r : Nat) (hS : 1 ≤ S) (z : List Nat)
    (hlen : z.length = S) (hsum : z.sum = r) :
    let pr := partRemFromComp r z
    pr.1 ∈ partsLe S r ∧ pr.2 ∈ remTuplesD S ∧ compFromPartRem r pr.1 pr.2 = z := by
  have hsplit : ∀ (j : Nat) (zs : List Nat), zs.length = j → 1 ≤ j →
      let pr := splitComp j zs
      pr.1.Pairwise (· ≥ ·) ∧ (∀ x ∈ pr.1, 2 ≤ x ∧ x ≤ j) ∧ pr.1.sum ≤ zs.sum ∧
      pr.2 ∈ remTuplesD j ∧ (∀ k, 2 ≤ k → k ≤ j → pr.1.count k = zs.getD (j - k) 0 / k) ∧
      pr.2.length = j - 1 := by
    intro j; induction j with
    | zero => intro _ _ h; omega
    | succ j' ih =>
      intro zs hzl _; cases j' with
      | zero =>
        simp [splitComp, remTuplesD]
        intro k hk1 hk2; omega
      | succ k => cases zs with
        | nil => simp at hzl
        | cons zj rest =>
          simp only [List.length_cons] at hzl
          have ⟨hp_r, hb_r, hs_r, hrem_r, hcnt_r, hrl_r⟩ := ih rest (by omega) (by omega)
          have hpw_rep : ∀ n a : Nat, (List.replicate n a).Pairwise (· ≥ ·) := by
            intro n a; induction n with
            | zero => simp
            | succ n ih =>
              simp only [List.replicate_succ]
              exact List.Pairwise.cons (fun x hx => by rw [List.mem_replicate] at hx; omega) ih
          simp only [splitComp]
          refine ⟨?_, ?_, ?_, ?_, ?_, by simp [hrl_r]⟩
          · rw [List.pairwise_append]
            exact ⟨hpw_rep _ _, hp_r,
              fun x hx y hy => by rw [List.mem_replicate] at hx; have := (hb_r y hy).2; omega⟩
          · intro x hx; cases List.mem_append.mp hx with
            | inl h1 => rw [List.mem_replicate] at h1; omega
            | inr h2 => have := hb_r x h2; omega
          · rw [sum_append, sum_replicate, List.sum_cons]
            have hdm := Nat.div_add_mod zj (k + 2)
            rw [Nat.mul_comm (zj / (k + 2)) (k + 2)]
            omega
          · simp only [remTuplesD, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨zj % (k + 2), Nat.mod_lt zj (by omega), (splitComp (k + 1) rest).2, hrem_r, rfl⟩
          · intro m hm2 hmj
            rw [List.count_append, List.count_replicate]
            by_cases heq : m = k + 2
            · subst heq
              have hnz : (splitComp (k + 1) rest).1.count (k + 2) = 0 :=
                List.count_eq_zero.mpr (fun hm => by have := (hb_r (k + 2) hm).2; omega)
              simp [hnz]
            · have hne : (k + 2 == m) = false := by simpa using (Ne.symm heq)
              simp [hne, show k + 2 - m = (k + 1 - m) + 1 by omega, hcnt_r m hm2 (by omega)]
  have ⟨hbp_pw, hbp_b, hbp_s, hrems_mem, hbp_cnt, hrems_len⟩ := hsplit S z hlen hS
  simp only [partRemFromComp, hlen]
  have hpw_rep : ∀ n a : Nat, (List.replicate n a).Pairwise (· ≥ ·) := by
    intro n a; induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ]
      exact List.Pairwise.cons (fun x hx => by rw [List.mem_replicate] at hx; omega) ih
  have hrho_mem : (splitComp S z).1 ++ List.replicate (r - (splitComp S z).1.sum) 1 ∈ partsLe S r := by
    rw [mem_partsLe_iff]
    refine ⟨⟨by rw [sum_append, sum_replicate, Nat.mul_one]; omega,
      fun x hx => by cases List.mem_append.mp hx with
        | inl h1 => have := (hbp_b x h1).1; omega
        | inr h2 => rw [List.mem_replicate] at h2; omega,
      by rw [List.pairwise_append]
         exact ⟨hbp_pw, hpw_rep _ _,
           fun x hx y hy => by rw [List.mem_replicate] at hy; have := (hbp_b x hx).1; omega⟩⟩,
      fun x hx => by cases List.mem_append.mp hx with
        | inl h1 => exact (hbp_b x h1).2
        | inr h2 => rw [List.mem_replicate] at h2; omega⟩
  refine ⟨hrho_mem, hrems_mem, ?_⟩
  let rho := (splitComp S z).1 ++ List.replicate (r - (splitComp S z).1.sum) 1
  have hbuild_eq : ∀ (j : Nat) (zs : List Nat), zs.length = j → 1 ≤ j →
      (∀ m, 2 ≤ m → m ≤ j → mult rho m = zs.getD (j - m) 0 / m) →
      buildComp rho j (splitComp j zs).2 = zs.dropLast := by
    intro j; induction j with
    | zero => intro _ _ h; omega
    | succ j' ih =>
      intro zs hzl _ hmult; cases j' with
      | zero => cases zs with
        | nil => simp at hzl
        | cons _ t => cases t with | nil => simp [buildComp, splitComp] | cons _ _ => simp at hzl
      | succ k => cases zs with
        | nil => simp at hzl
        | cons zj rest =>
          simp only [List.length_cons] at hzl
          simp only [splitComp, buildComp]
          have h0 := hmult (k + 2) (by omega) (Nat.le_refl _)
          simp only [Nat.sub_self, List.getD_cons_zero] at h0
          rw [h0, Nat.div_add_mod zj (k + 2)]
          rw [List.dropLast_cons_of_ne_nil (by intro h; simp [h] at hzl)]
          congr 1
          exact ih rest (by omega) (by omega) (fun m hm2 hmk => by
            simpa [show k + 2 - m = (k + 1 - m) + 1 by omega] using hmult m hm2 (by omega))
  have hb := hbuild_eq S z hlen hS (fun m hm2 hmS => by
    unfold mult; rw [List.count_append, List.count_replicate]
    simp only [show (1 == m) = false by simp; omega, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact hbp_cnt m hm2 hmS)
  unfold compFromPartRem
  rw [hrems_len, show S - 1 + 1 = S by omega, hb]
  have hz_ne : z ≠ [] := by intro h; simp [h] at hlen; omega
  have hsplit_z := dropLast_append_getLast' hz_ne
  have hsum_z : z.dropLast.sum + z.getLast hz_ne = r := by
    have hs := congrArg List.sum hsplit_z
    rw [sum_append, sum_singleton, hsum] at hs
    exact hs
  show z.dropLast ++ [r - z.dropLast.sum] = z
  rw [show r - z.dropLast.sum = z.getLast hz_ne by omega]; exact hsplit_z

theorem pow_le_fact_mul_p (S r : Nat) (hS : 1 ≤ S) :
    r ^ (S - 1) ≤ fact S * fact (S - 1) * p r := by
  have hbinom : binom (r + (S - 1)) (S - 1) ≤ fact S * p r := by
    have hlen_w : (weakCompsP S r).length = binom (r + (S - 1)) (S - 1) := by
      have := weakCompsP_length (S - 1) r; rwa [show S - 1 + 1 = S by omega] at this
    have hlen_d : (listProd (partsLe S r) (remTuplesD S)).length = p_le S r * fact S := by
      rw [length_listProd, remTuplesD_length]; rfl
    have hple_le : p_le S r ≤ p r := by
      rw [← p_le_eq_p_of_ge (Nat.le_refl r)]
      by_cases hSr : S ≤ r
      · apply length_le_of_inj id (partsLe_nodup S r)
          (fun l hl => (mem_partsLe_iff r r l).mpr ⟨((mem_partsLe_iff S r l).mp hl).1,
            fun x hx => Nat.le_trans (((mem_partsLe_iff S r l).mp hl).2 x hx) hSr⟩)
          (fun _ _ _ _ h => h)
      · rw [p_le_eq_p_of_ge (by omega : r ≤ S), p_le_eq_p_of_ge (Nat.le_refl r)]
        exact Nat.le_refl _
    have hinj : (weakCompsP S r).length ≤ (listProd (partsLe S r) (remTuplesD S)).length :=
      length_le_of_inj (partRemFromComp r) (weakCompsP_spec S r).2.1
        (fun z hz => by
          have ⟨hzl, hzs⟩ := (weakCompsP_spec S r).1 z hz
          have ⟨h1, h2, _⟩ := partRem_is_inv S r hS z hzl hzs
          exact mem_listProd.mpr ⟨h1, h2⟩)
        (fun z1 hz1 z2 hz2 heq => by
          have ⟨hl1, hs1⟩ := (weakCompsP_spec S r).1 z1 hz1
          have ⟨hl2, hs2⟩ := (weakCompsP_spec S r).1 z2 hz2
          have hi1 := (partRem_is_inv S r hS z1 hl1 hs1).2.2
          have hi2 := (partRem_is_inv S r hS z2 hl2 hs2).2.2
          have := congrArg (fun pr => compFromPartRem r pr.1 pr.2) heq
          simpa [hi1, hi2] using this)
    calc binom (r + (S - 1)) (S - 1) = (weakCompsP S r).length := hlen_w.symm
      _ ≤ (listProd (partsLe S r) (remTuplesD S)).length := hinj
      _ = fact S * p_le S r := by rw [hlen_d, Nat.mul_comm]
      _ ≤ fact S * p r := Nat.mul_le_mul_left _ hple_le
  calc r ^ (S - 1) ≤ binom (r + (S - 1)) (S - 1) * fact (S - 1) := pow_le_binom_mul_fact r (S - 1)
    _ ≤ (fact S * p r) * fact (S - 1) := Nat.mul_le_mul_right _ hbinom
    _ = fact S * fact (S - 1) * p r := by
        rw [Nat.mul_assoc, Nat.mul_comm (p r) (fact (S - 1)), ← Nat.mul_assoc]

/-! ## Parts A & B: Distinct-Part Split -/

def distinctParts : List Nat → List Nat
  | [] => []
  | a :: t => if a ∈ t then distinctParts t else a :: distinctParts t

theorem mem_distinctParts (l : List Nat) (x : Nat) : x ∈ distinctParts l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinctParts]
  | cons a t ih =>
    unfold distinctParts
    by_cases h : a ∈ t
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun hm => by cases hm with | inl he => subst he; exact h | inr hr => exact hr⟩
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

theorem nodup_distinctParts (l : List Nat) : (distinctParts l).Nodup := by
  induction l with
  | nil => simp [distinctParts]
  | cons a t ih =>
    unfold distinctParts
    by_cases h : a ∈ t
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => h ((mem_distinctParts t a).mp hm), ih⟩

theorem distinctParts_length_le (l : List Nat) : (distinctParts l).length ≤ l.length := by
  induction l with
  | nil => simp [distinctParts]
  | cons a t ih =>
    unfold distinctParts
    by_cases h : a ∈ t
    · simp only [h, ↓reduceIte, List.length_cons]; omega
    · simp only [h, ↓reduceIte, List.length_cons]; omega

theorem lemma3_partA (D r : Nat) :
    D * (((allPartitions r).filter (fun l => l.all (· ≥ 2))).filter
          (fun l => decide (D ≤ (distinctParts l).length))).length ≤ p r := by
  let AD := ((allPartitions r).filter (fun l => l.all (· ≥ 2))).filter
              (fun l => decide (D ≤ (distinctParts l).length))
  let src := AD.flatMap (fun lam => (distinctParts lam).map (lam, ·))
  have hlen_ge : D * AD.length ≤ src.length := by
    have aux : ∀ xs : List (List Nat), (∀ lam ∈ xs, D ≤ (distinctParts lam).length) →
        D * xs.length ≤ (xs.flatMap (fun lam => (distinctParts lam).map (lam, ·))).length := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons lam t ih =>
        have h1 := hxs lam (by simp); have h2 := ih (fun x hx => hxs x (by simp [hx]))
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [Nat.mul_succ]; omega
    exact aux AD (fun lam hl => by simpa using (List.mem_filter.mp hl).2)
  have hnodup : src.Nodup := by
    have aux : ∀ xs : List (List Nat), xs.Nodup →
        (xs.flatMap (fun lam => (distinctParts lam).map (lam, ·))).Nodup := by
      intro xs hnd; induction xs with
      | nil => simp
      | cons lam t ih =>
        have ⟨hnot, htnd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, nodup_append_iff]
        refine ⟨nodup_map_of_inj (nodup_distinctParts lam) (fun _ _ h => (Prod.mk.inj h).2), ih htnd,
          fun p hp1 hp2 => by
            rw [List.mem_map] at hp1; rcases hp1 with ⟨_, _, rfl⟩
            rw [List.mem_flatMap] at hp2; rcases hp2 with ⟨lam', hlam', hm2⟩
            rw [List.mem_map] at hm2; rcases hm2 with ⟨_, _, he⟩
            have : lam' = lam := (Prod.mk.inj he).1; subst this; exact hnot hlam'⟩
    exact aux AD (((allPartitions_nodup r).filter _).filter _)
  apply Nat.le_trans hlen_ge; unfold p
  apply length_le_of_inj (fun pair => sortDesc (pair.1.erase pair.2 ++ List.replicate pair.2 1)) hnodup
  · intro ⟨lam, d⟩ hmem
    simp only [src, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨lam', hl, d', hd', he⟩
    have h1 : lam' = lam := (Prod.mk.inj he).1
    have h2 : d' = d := (Prod.mk.inj he).2
    subst h1; subst h2
    rw [List.mem_filter, List.mem_filter] at hl
    have hP := (mem_allPartitions_iff r lam').mp hl.1.1
    have hd_in : d' ∈ lam' := (mem_distinctParts lam' d').mp hd'
    refine (mem_allPartitions_iff r _).mpr (sortDesc_isPartition ?_ ?_)
    · rw [sum_append, sum_replicate, Nat.mul_one]
      have hs := perm_sum_eq (List.perm_cons_erase hd_in); rw [List.sum_cons, hP.1] at hs
      change (lam'.erase d').sum + d' = r
      omega
    · intro x hx; cases List.mem_append.mp hx with
      | inl h1 => exact hP.2.1 x (List.mem_of_mem_erase h1)
      | inr h2 => rw [List.mem_replicate] at h2; have := hP.2.1 d' hd_in; omega
  · intro ⟨lam1, d1⟩ h1 ⟨lam2, d2⟩ h2 heq
    have extract : ∀ (lam : List Nat) (d : Nat), (lam, d) ∈ src →
        IsPartition r lam ∧ (∀ x ∈ lam, 2 ≤ x) ∧ d ∈ lam := by
      intro lam d hmem
      simp only [src, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨lam', hl, d', hd', he⟩
      have h1 : lam' = lam := (Prod.mk.inj he).1
      have h2 : d' = d := (Prod.mk.inj he).2
      subst h1; subst h2
      rw [List.mem_filter, List.mem_filter] at hl
      exact ⟨(mem_allPartitions_iff r lam').mp hl.1.1,
        fun x hx => by simpa using (List.all_eq_true.mp hl.1.2) x hx,
        (mem_distinctParts lam' d').mp hd'⟩
    have ⟨hP1, hge1, hd1⟩ := extract lam1 d1 h1
    have ⟨hP2, hge2, hd2⟩ := extract lam2 d2 h2
    have hperm : (lam1.erase d1 ++ List.replicate d1 1).Perm (lam2.erase d2 ++ List.replicate d2 1) :=
      (sortDesc_perm _).symm.trans (heq ▸ sortDesc_perm _)
    have hcnt1 := (perm_iff_count'.mp hperm) 1
    have hz1 : (lam1.erase d1).count 1 = 0 := List.count_eq_zero.mpr (fun hm => by have := hge1 1 (List.mem_of_mem_erase hm); omega)
    have hz2 : (lam2.erase d2).count 1 = 0 := List.count_eq_zero.mpr (fun hm => by have := hge2 1 (List.mem_of_mem_erase hm); omega)
    rw [List.count_append, List.count_append, hz1, hz2, List.count_replicate, List.count_replicate] at hcnt1
    simp at hcnt1; subst hcnt1
    have hlam_perm : lam1.Perm lam2 :=
      (List.perm_cons_erase hd1).trans ((((perm_append_right_iff').mp hperm).cons d1).trans (List.perm_cons_erase hd2).symm)
    exact Prod.ext (sortDesc_eq_of_perm_pairwise hlam_perm hP1.2.2 hP2.2.2) rfl

def factorCodes (r : Nat) : List (Bool × Nat) :=
  listProd [false, true] (List.range (isqrt r))

theorem factorCodes_length (r : Nat) : (factorCodes r).length = 2 * isqrt r := by
  rw [factorCodes, length_listProd]; simp

theorem factor_injective {r a1 m1 a2 m2 : Nat}
    (h1 : 0 < a1 ∧ 0 < m1 ∧ a1 * m1 = a2 * m2 ∧ a1 * m1 ≤ r)
    (h2 : 0 < a2 ∧ 0 < m2)
    (heq : (decide (a1 ≤ m1), min a1 m1 - 1) = (decide (a2 ≤ m2), min a2 m2 - 1)) :
    a1 = a2 ∧ m1 = m2 := by
  have ⟨hb, hm⟩ := Prod.mk.inj heq
  have hmin_eq : min a1 m1 = min a2 m2 := by omega
  by_cases hle1 : a1 ≤ m1
  · have hle2 : a2 ≤ m2 := by simp [hle1] at hb; exact hb
    have ha_eq : a1 = a2 := by
      have := Nat.min_eq_left hle1; have := Nat.min_eq_left hle2; omega
    subst ha_eq; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left h1.1 h1.2.2.1⟩
  · have hle2 : ¬(a2 ≤ m2) := by
      have : decide (a2 ≤ m2) = false := by rw [← hb]; exact decide_eq_false hle1
      exact of_decide_eq_false this
    have hm_eq : m1 = m2 := by
      have := Nat.min_eq_right (by omega : m1 ≤ a1); have := Nat.min_eq_right (by omega : m2 ≤ a2); omega
    subst hm_eq; exact ⟨Nat.eq_of_mul_eq_mul_right h1.2.1 h1.2.2.1, rfl⟩

def listPow {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | u + 1 => (listProd xs (listPow xs u)).map (fun p => p.1 :: p.2)

theorem listPow_length {α : Type} (xs : List α) : ∀ u : Nat,
    (listPow xs u).length = xs.length ^ u
  | 0 => by simp [listPow]
  | u + 1 => by simp [listPow, length_listProd, listPow_length xs u, Nat.pow_succ, Nat.mul_comm]

theorem mem_listPow {α : Type} {xs : List α} : ∀ {u : Nat} {ys : List α},
    ys ∈ listPow xs u ↔ ys.length = u ∧ ∀ y ∈ ys, y ∈ xs
  | 0, ys => by
    simp only [listPow, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | u + 1, ys => by
    simp only [listPow, List.mem_map]; constructor
    · rintro ⟨⟨a, t⟩, hmem, rfl⟩
      have ⟨ha, ht⟩ := mem_listProd.mp hmem
      have ⟨hl, hall⟩ := mem_listPow.mp ht
      exact ⟨by simp [hl], fun y hy => by cases List.mem_cons.mp hy with | inl h => subst h; exact ha | inr h => exact hall y h⟩
    · rintro ⟨hl, hall⟩
      cases ys with | nil => simp at hl | cons a t =>
        simp at hl
        exact ⟨(a, t), mem_listProd.mpr ⟨hall a (by simp), mem_listPow.mpr ⟨hl, fun y hy => hall y (by simp [hy])⟩⟩, rfl⟩

theorem sqrt_min_le {a m r : Nat} (h : a * m ≤ r) : min a m ≤ isqrt r :=
  le_isqrt_of_sq_le (Nat.le_trans (Nat.mul_le_mul (Nat.min_le_left a m) (Nat.min_le_right a m)) h)

theorem lemma3_partB (r u : Nat) (hr : 1 ≤ r) (hu : 1 ≤ u) (hur : u ≤ r) :
    (((allPartitions r).filter (fun l => l.all (· ≥ 2))).filter
      (fun l => decide ((distinctParts l).length = u))).length ≤
      binom (r - 1) (u - 1) * (2 * isqrt r) ^ u := by
  let dst := listProd (weakCompsP u (r - u)) (listPow (factorCodes r) u)
  have hlen_dst : dst.length = binom (r - 1) (u - 1) * (2 * isqrt r) ^ u := by
    rw [length_listProd, listPow_length, factorCodes_length]
    have hw := weakCompsP_length (u - 1) (r - u)
    rw [show u - 1 + 1 = u by omega, show r - u + (u - 1) = r - 1 by omega] at hw
    rw [hw]
  rw [← hlen_dst]
  have hsum_blocks : ∀ (lam ds : List Nat), ds.Nodup → (∀ x ∈ lam, x ∈ ds) →
      (ds.map (fun a => a * lam.count a)).sum = lam.sum := by
    intro lam ds hnd hall
    have hperm : (ds.flatMap (fun a => List.replicate (lam.count a) a)).Perm lam := by
      rw [perm_iff_count']; intro y
      have hcnt : ∀ xs : List Nat, xs.Nodup →
          (xs.flatMap (fun a => List.replicate (lam.count a) a)).count y =
          if y ∈ xs then lam.count y else 0 := by
        intro xs hnd'; induction xs with
        | nil => simp
        | cons x xs ih =>
          have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd'
          rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hxsnd]
          by_cases hxy : x = y
          · subst hxy; simp [hxnot]
          · simp [show (x == y) = false by simpa using hxy, hxy, show y ≠ x from Ne.symm hxy]
      rw [hcnt ds hnd]
      by_cases hy : y ∈ ds
      · simp [hy]
      · simp [hy]; symm; exact List.count_eq_zero.mpr (fun hm => hy (hall y hm))
    have h2 : ∀ xs : List Nat,
        (xs.flatMap (fun a => List.replicate (lam.count a) a)).sum =
        (xs.map (fun a => a * lam.count a)).sum := by
      intro xs; induction xs with | nil => simp | cons _ _ ih =>
        rw [List.flatMap_cons, sum_append, sum_replicate, ih, List.map_cons, List.sum_cons, Nat.mul_comm]
    rw [← h2, perm_sum_eq hperm]
  apply length_le_of_inj
    (fun lam => ((distinctParts lam).map (fun a => a * lam.count a - 1),
                 (distinctParts lam).map (fun a => (decide (a ≤ lam.count a), min a (lam.count a) - 1))))
    (((allPartitions_nodup r).filter _).filter _)
  · intro lam hlam
    rw [List.mem_filter, List.mem_filter] at hlam
    rcases hlam with ⟨⟨hmem, _⟩, hdu⟩
    have hP := (mem_allPartitions_iff r lam).mp hmem
    have hdu' : (distinctParts lam).length = u := by simpa using hdu
    have hsum_all := hsum_blocks lam (distinctParts lam) (nodup_distinctParts lam) (fun x hx => (mem_distinctParts lam x).mpr hx)
    rw [hP.1] at hsum_all
    have hxs_sum : ((distinctParts lam).map (fun a => a * lam.count a - 1)).sum = r - u := by
      have aux : ∀ xs : List Nat, (∀ a ∈ xs, 1 ≤ a * lam.count a) →
          (xs.map (fun a => a * lam.count a - 1)).sum + xs.length = (xs.map (fun a => a * lam.count a)).sum := by
        intro xs hp; induction xs with | nil => simp | cons a _ ih =>
          have := hp a (by simp); have := ih (fun x hx => hp x (by simp [hx])); simp; omega
      have := aux (distinctParts lam) (fun a ha => by
        have hm := (mem_distinctParts lam a).mp ha
        exact Nat.mul_pos (hP.2.1 a hm) (List.count_pos_iff.mpr hm))
      omega
    have hxs_mem := (weakCompsP_spec u (r - u)).2.2 _ (by simp [hdu']) hxs_sum
    have hcs_mem : (distinctParts lam).map (fun a => (decide (a ≤ lam.count a), min a (lam.count a) - 1)) ∈
        listPow (factorCodes r) u := by
      rw [mem_listPow]; refine ⟨by simp [hdu'], fun c hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨a, ha, rfl⟩
        have hm := (mem_distinctParts lam a).mp ha
        have hap := hP.2.1 a hm; have hmp := List.count_pos_iff.mpr hm
        have hle_r : a * lam.count a ≤ r := by
          have hmem_m : a * lam.count a ∈ (distinctParts lam).map (fun b => b * lam.count b) :=
            List.mem_map_of_mem (f := fun b => b * lam.count b) ha
          have := le_sum_of_mem hmem_m
          omega
        have hmin_le := sqrt_min_le hle_r
        exact mem_listProd.mpr ⟨by cases decide (a ≤ lam.count a) <;> simp, by rw [List.mem_range]; omega⟩⟩
    exact mem_listProd.mpr ⟨hxs_mem, hcs_mem⟩
  · intro lam1 h1 lam2 h2 heq
    rw [List.mem_filter, List.mem_filter] at h1 h2
    have hP1 := (mem_allPartitions_iff r lam1).mp h1.1.1
    have hP2 := (mem_allPartitions_iff r lam2).mp h2.1.1
    have hdu1 : (distinctParts lam1).length = u := by simpa using h1.2
    have hdu2 : (distinctParts lam2).length = u := by simpa using h2.2
    have ⟨hxs, hcs⟩ := Prod.mk.inj heq
    have hsum1 := hsum_blocks lam1 (distinctParts lam1) (nodup_distinctParts _) (fun x hx => (mem_distinctParts _ x).mpr hx)
    rw [hP1.1] at hsum1
    have hpairs_eq : ∀ i (hi : i < u),
        (distinctParts lam1)[i]'(by omega) = (distinctParts lam2)[i]'(by omega) ∧
        lam1.count ((distinctParts lam1)[i]'(by omega)) = lam2.count ((distinctParts lam2)[i]'(by omega)) := by
      intro i hi
      let a1 := (distinctParts lam1)[i]'(by omega)
      let a2 := (distinctParts lam2)[i]'(by omega)
      have ha1_m : a1 ∈ lam1 := (mem_distinctParts _ _).mp (List.getElem_mem (by omega))
      have ha2_m : a2 ∈ lam2 := (mem_distinctParts _ _).mp (List.getElem_mem (by omega))
      have ha1_p := hP1.2.1 a1 ha1_m; have ha2_p := hP2.2.1 a2 ha2_m
      have hm1_p := List.count_pos_iff.mpr ha1_m; have hm2_p := List.count_pos_iff.mpr ha2_m
      have hx_i := congrArg (fun l => l.getD i 0) hxs
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < (distinctParts lam1).length),
        List.getElem?_eq_getElem (by omega : i < (distinctParts lam2).length),
        Option.map_some, Option.getD_some] at hx_i
      have hprod_eq : a1 * lam1.count a1 = a2 * lam2.count a2 := by
        have hpos1 := Nat.mul_pos ha1_p hm1_p
        have hpos2 := Nat.mul_pos ha2_p hm2_p
        change a1 * lam1.count a1 - 1 = a2 * lam2.count a2 - 1 at hx_i
        omega
      have hle_r : a1 * lam1.count a1 ≤ r := by
        have hmem_m : a1 * lam1.count a1 ∈ (distinctParts lam1).map (fun b => b * lam1.count b) :=
          List.mem_map_of_mem (f := fun b => b * lam1.count b) (List.getElem_mem (by omega : i < (distinctParts lam1).length))
        have := le_sum_of_mem hmem_m
        omega
      have hc_i := congrArg (fun l => l.getD i (false, 0)) hcs
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < (distinctParts lam1).length),
        List.getElem?_eq_getElem (by omega : i < (distinctParts lam2).length),
        Option.map_some, Option.getD_some] at hc_i
      exact factor_injective ⟨ha1_p, hm1_p, hprod_eq, hle_r⟩ ⟨ha2_p, hm2_p⟩ hc_i
    have hds_eq : distinctParts lam1 = distinctParts lam2 :=
      List.ext_getElem (by omega) (fun i _ _ => (hpairs_eq i (by omega)).1)
    have hperm : lam1.Perm lam2 := by
      rw [perm_iff_count']; intro y
      by_cases hy : y ∈ distinctParts lam1
      · rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
        have ⟨ha, hm⟩ := hpairs_eq i (by omega); rwa [← ha] at hm
      · have hy2 : y ∉ distinctParts lam2 := hds_eq ▸ hy
        have h1z : lam1.count y = 0 := List.count_eq_zero.mpr (fun hm => hy ((mem_distinctParts _ y).mpr hm))
        have h2z : lam2.count y = 0 := List.count_eq_zero.mpr (fun hm => hy2 ((mem_distinctParts _ y).mpr hm))
        omega
    exact sortDesc_eq_of_perm_pairwise hperm hP1.2.2 hP2.2.2

theorem exp_identity (u : Nat) (hu : 1 ≤ u) : u - 1 + (u + 1) / 2 = (3 * u - 1) / 2 := by
  omega

theorem sqrt_pow_le (r u : Nat) : (isqrt r) ^ u ≤ r ^ ((u + 1) / 2) := by
  induction u using Nat.strongRecOn with
  | ind u ih => cases u with
    | zero => simp
    | succ u' => cases u' with
      | zero => simpa using isqrt_le_self r
      | succ u'' =>
        rw [show (isqrt r) ^ (u'' + 2) = (isqrt r * isqrt r) * (isqrt r) ^ u'' by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc (isqrt r ^ u''), Nat.mul_comm (isqrt r ^ u'')],
          show (u'' + 2 + 1) / 2 = (u'' + 1) / 2 + 1 by omega,
          Nat.pow_succ, Nat.mul_comm (r ^ _)]
        exact Nat.mul_le_mul (isqrt_sq_le r) (ih u'' (by omega))

def lem3TailNum (S u : Nat) : Nat := fact S * fact (S - 1) * 2 ^ u
def lem3TailDen (r0 S u : Nat) : Nat := fact (u - 1) * r0 ^ (S - 1 - (3 * u - 1) / 2)

def lemma3BoundPair (r0 D S : Nat) : Nat × Nat :=
  (List.range (D - 1)).foldl (fun (an, ad) i =>
    let u := i + 1
    let tn := lem3TailNum S u
    let td := lem3TailDen r0 S u
    (an * td + tn * ad, ad * td)) (1, D)

theorem lemma3_term_bound {r0 S r u : Nat}
    (_hr0 : 1 ≤ r0) (hr : r0 ≤ r) (hS : 2 ≤ S) (hu : 1 ≤ u)
    (hexp : (3 * u - 1) / 2 < S - 1) :
    (((allPartitions r).filter (fun l => l.all (· ≥ 2))).filter
      (fun l => decide ((distinctParts l).length = u))).length * lem3TailDen r0 S u ≤
      lem3TailNum S u * p r := by
  by_cases hur : u ≤ r
  · have hB := lemma3_partB r u (by omega) hu hur
    have hbin : binom (r - 1) (u - 1) * fact (u - 1) ≤ r ^ (u - 1) :=
      Nat.le_trans (binom_mul_fact_le_pow (r - 1) (u - 1)) (Nat.pow_le_pow_left (Nat.sub_le r 1) _)
    let e := S - 1 - (3 * u - 1) / 2
    unfold lem3TailDen lem3TailNum
    calc _ * (fact (u - 1) * r0 ^ e)
        ≤ (binom (r - 1) (u - 1) * (2 * isqrt r) ^ u) * (fact (u - 1) * r0 ^ e) :=
          Nat.mul_le_mul_right _ hB
      _ = (binom (r - 1) (u - 1) * fact (u - 1)) * (2 ^ u * (isqrt r) ^ u) * r0 ^ e := by
          rw [Nat.mul_pow 2 (isqrt r) u]; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ r ^ (u - 1) * (2 ^ u * r ^ ((u + 1) / 2)) * r ^ e :=
          Nat.mul_le_mul (Nat.mul_le_mul hbin (Nat.mul_le_mul_left _ (sqrt_pow_le r u))) (Nat.pow_le_pow_left hr e)
      _ = 2 ^ u * (r ^ ((3 * u - 1) / 2) * r ^ e) := by
          have : r ^ (u - 1) * r ^ ((u + 1) / 2) = r ^ ((3 * u - 1) / 2) := by
            rw [← Nat.pow_add, exp_identity u hu]
          calc r ^ (u - 1) * (2 ^ u * r ^ ((u + 1) / 2)) * r ^ e
              = 2 ^ u * (r ^ (u - 1) * r ^ ((u + 1) / 2)) * r ^ e := by
                simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = 2 ^ u * (r ^ ((3 * u - 1) / 2) * r ^ e) := by rw [this, Nat.mul_assoc]
      _ = 2 ^ u * r ^ (S - 1) := by rw [← Nat.pow_add, show (3 * u - 1) / 2 + e = S - 1 by omega]
      _ ≤ 2 ^ u * (fact S * fact (S - 1) * p r) := Nat.mul_le_mul_left _ (pow_le_fact_mul_p S r (by omega))
      _ = (fact S * fact (S - 1) * 2 ^ u) * p r := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · have hemp : ((allPartitions r).filter (fun l => l.all (· ≥ 2))).filter
        (fun l => decide ((distinctParts l).length = u)) = [] := by
      apply eq_nil_of_forall_not_mem; intro lam hlam
      rw [List.mem_filter, List.mem_filter] at hlam
      have hP := (mem_allPartitions_iff r lam).mp hlam.1.1
      have hdu : (distinctParts lam).length = u := by simpa using hlam.2
      have hlen1 := distinctParts_length_le lam
      have hlen2 : lam.length ≤ lam.sum := by
        have aux : ∀ xs : List Nat, (∀ x ∈ xs, 0 < x) → xs.length ≤ xs.sum := by
          intro xs hp; induction xs with | nil => simp | cons a _ ih =>
            have := hp a (by simp); have := ih (fun x hx => hp x (by simp [hx])); simp; omega
        exact aux lam hP.2.1
      have hsum_r : lam.sum = r := hP.1
      omega
    rw [hemp]; simp

theorem lemma3_p_ge2_bound (r0 D S r : Nat)
    (hr0 : 1 ≤ r0) (hr : r0 ≤ r) (hD : 2 ≤ D) (hS : 2 ≤ S)
    (hexp : (3 * (D - 1) - 1) / 2 < S - 1) :
    p_ge 2 r * (lemma3BoundPair r0 D S).2 ≤ (lemma3BoundPair r0 D S).1 * p r := by
  let P2 := (allPartitions r).filter (fun l => l.all (· ≥ 2))
  let cntU : Nat → Nat := fun u => (P2.filter (fun l => decide ((distinctParts l).length = u))).length
  let cntGeD := (P2.filter (fun l => decide (D ≤ (distinctParts l).length))).length
  have hsplit : P2.length = cntGeD + ((List.range (D - 1)).map (fun i => cntU (i + 1))).sum := by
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
          unfold cntU; congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _; simp; omega
        have heq2 : ((P2.filter (fun l => decide (k + 1 ≤ (distinctParts l).length))).filter
            (fun l => !decide ((distinctParts l).length = k + 1))).length =
            (P2.filter (fun l => decide (k + 2 ≤ (distinctParts l).length))).length := by
          congr 1; rw [List.filter_filter]; apply List.filter_congr; intro l _
          show (!decide ((distinctParts l).length = k + 1) && decide (k + 1 ≤ (distinctParts l).length)) =
            decide (k + 2 ≤ (distinctParts l).length)
          by_cases h1 : (distinctParts l).length = k + 1
          · simp [h1, show ¬(k + 2 ≤ k + 1) by omega]
          · by_cases h2 : k + 1 ≤ (distinctParts l).length
            · simp [h1, h2, show k + 2 ≤ (distinctParts l).length by omega]
            · simp [h1, h2, show ¬(k + 2 ≤ (distinctParts l).length) by omega]
        rw [heq1, heq2] at hstep
        have hsum_eq : P2.length =
            (P2.filter (fun l => decide (k + 2 ≤ (distinctParts l).length))).length +
            ((List.range k).map (fun i => cntU (i + 1))).sum + cntU (k + 1) := by omega
        rw [show k + 1 + 1 = k + 2 from rfl]
        omega
    have := hsplit_all (D - 1); rwa [show D - 1 + 1 = D by omega] at this
  have hfold : ∀ (is : List Nat) (an ad cnt : Nat),
      cnt * ad ≤ an * p r → (∀ i ∈ is, i + 1 ≤ D - 1) →
      let res := is.foldl (fun (an, ad) i =>
        let u := i + 1
        let tn := lem3TailNum S u
        let td := lem3TailDen r0 S u
        (an * td + tn * ad, ad * td)) (an, ad)
      (cnt + (is.map (fun i => cntU (i + 1))).sum) * res.2 ≤ res.1 * p r := by
    intro is; induction is with
    | nil => intro _ _ _ h _; simpa using h
    | cons i is ih =>
      intro an ad cnt h hb
      have hi := hb i (by simp)
      have hterm := lemma3_term_bound hr0 hr hS (by omega : 1 ≤ i + 1) (by omega)
      have hstep : (cnt + cntU (i + 1)) * (ad * lem3TailDen r0 S (i + 1)) ≤
          (an * lem3TailDen r0 S (i + 1) + lem3TailNum S (i + 1) * ad) * p r := by
        rw [Nat.add_mul, Nat.add_mul]
        apply Nat.add_le_add
        · calc cnt * (ad * lem3TailDen r0 S (i + 1))
              = (cnt * ad) * lem3TailDen r0 S (i + 1) := by rw [Nat.mul_assoc]
            _ ≤ (an * p r) * lem3TailDen r0 S (i + 1) := Nat.mul_le_mul_right _ h
            _ = an * lem3TailDen r0 S (i + 1) * p r := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        · calc cntU (i + 1) * (ad * lem3TailDen r0 S (i + 1))
              = (cntU (i + 1) * lem3TailDen r0 S (i + 1)) * ad := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ ≤ (lem3TailNum S (i + 1) * p r) * ad := Nat.mul_le_mul_right _ hterm
            _ = lem3TailNum S (i + 1) * ad * p r := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      simpa [List.foldl_cons, Nat.add_assoc] using
        ih _ _ (cnt + cntU (i + 1)) hstep (fun j hj => hb j (by simp [hj]))
  have hbase : cntGeD * D ≤ 1 * p r := by rw [Nat.one_mul, Nat.mul_comm]; exact lemma3_partA D r
  show P2.length * (lemma3BoundPair r0 D S).2 ≤ (lemma3BoundPair r0 D S).1 * p r
  rw [hsplit]
  exact hfold (List.range (D - 1)) 1 D cntGeD hbase (fun i hi => by rw [List.mem_range] at hi; omega)

theorem m_over_p_bound (r0 S m : Nat) (_hr0 : 1 ≤ r0) (hm : r0 ≤ m) (hS : 2 ≤ S) :
    m * r0 ^ (S - 2) ≤ fact S * fact (S - 1) * p m := by
  calc m * r0 ^ (S - 2)
      ≤ m * m ^ (S - 2) := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hm _)
    _ = m ^ (S - 1) := by rw [show S - 1 = (S - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    _ ≤ fact S * fact (S - 1) * p m := pow_le_fact_mul_p S m (by omega)

end PartitionParity
