/-
  Core definitions for integer partitions, restricted partition functions,
  the Alanazi-Kalita-Mahanta-Saikia families Q_od^eu and Q_eu^od under
  Convention (A), and self-contained List / Perm / Nodup helpers.

  Pure Lean 4.14.0 (no Mathlib dependency).
-/

namespace PartitionParity

/-! ## Self-Contained List / Perm / Nodup Helpers (Zero Mathlib) -/

theorem le_sum_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | [], h => by cases h
  | a :: t, h => by
    simp only [List.sum_cons]
    cases List.mem_cons.mp h with
    | inl he => subst he; omega
    | inr hm => have := le_sum_of_mem hm; omega

theorem nodup_append_iff {α : Type} {l1 l2 : List α} :
    (l1 ++ l2).Nodup ↔ l1.Nodup ∧ l2.Nodup ∧ ∀ a ∈ l1, a ∉ l2 := by
  unfold List.Nodup
  rw [List.pairwise_append]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun a ha hb => h3 a ha a hb rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun a ha b hb hab => h3 a ha (hab ▸ hb)⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have ⟨hxt, htn⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htn⟩
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
    exact hxt (hinj x y hfy.symm ▸ hy)

theorem perm_sum_eq {l1 l2 : List Nat} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih1 ih2 => omega

theorem perm_eq_of_pairwise : ∀ {l1 l2 : List Nat},
    l1.Perm l2 → l1.Pairwise (· ≥ ·) → l2.Pairwise (· ≥ ·) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | a :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: t1, b :: t2, hp, h1, h2 => by
    have ⟨ha, ht1⟩ := List.pairwise_cons.mp h1
    have ⟨hb, ht2⟩ := List.pairwise_cons.mp h2
    have hba : a ≤ b := by
      have hm : a ∈ b :: t2 := hp.subset (by simp)
      cases List.mem_cons.mp hm with
      | inl he => subst he; exact Nat.le_refl _
      | inr hr => exact hb a hr
    have hab : b ≤ a := by
      have hm : b ∈ a :: t1 := hp.symm.subset (by simp)
      cases List.mem_cons.mp hm with
      | inl he => subst he; exact Nat.le_refl _
      | inr hr => exact ha b hr
    have heq : a = b := Nat.le_antisymm hba hab
    subst heq
    congr 1
    exact perm_eq_of_pairwise (List.Perm.cons_inv hp) ht1 ht2

theorem perm_count_eq {α : Type} [DecidableEq α] {l1 l2 : List α} (hp : l1.Perm l2) (a : α) :
    l1.count a = l2.count a := hp.count_eq a

theorem perm_middle' {α : Type} {a : α} {l1 l2 : List α} :
    (a :: (l1 ++ l2)).Perm (l1 ++ a :: l2) := by
  induction l1 with
  | nil => exact List.Perm.refl _
  | cons x t ih =>
    exact (List.Perm.swap x a (t ++ l2)).trans (ih.cons x)

theorem perm_append_right_cancel' {α : Type} {l1 l2 : List α} :
    ∀ {t : List α}, (l1 ++ t).Perm (l2 ++ t) → l1.Perm l2
  | [], h => by simpa using h
  | a :: t, h => by
    have h1 : (a :: (l1 ++ t)).Perm (l1 ++ (a :: t)) := perm_middle'
    have h2 : (a :: (l2 ++ t)).Perm (l2 ++ (a :: t)) := perm_middle'
    exact perm_append_right_cancel' (List.Perm.cons_inv ((h1.trans h).trans h2.symm))

theorem perm_append_right_iff' {α : Type} {l1 l2 t : List α} :
    (l1 ++ t).Perm (l2 ++ t) ↔ l1.Perm l2 :=
  ⟨perm_append_right_cancel', fun h => h.append_right t⟩

theorem nodup_count_eq_one_of_mem {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (hnd : l.Nodup) (hm : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => cases hm
  | cons x t ih =>
    have ⟨hx, ht⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hm with
    | inl he =>
      subst he
      simp [List.count_cons, List.count_eq_zero.mpr hx]
    | inr hr =>
      have hne : x ≠ a := fun h => hx (h ▸ hr)
      simp [List.count_cons, show (x == a) = false by simpa using hne, ih ht hr]

theorem nodup_count_le_one {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (a : α) : l.count a ≤ 1 := by
  by_cases hm : a ∈ l
  · rw [nodup_count_eq_one_of_mem hnd hm]; exact Nat.le_refl 1
  · rw [List.count_eq_zero.mpr hm]; omega

theorem perm_iff_count' {α : Type} [DecidableEq α] {l1 l2 : List α} :
    l1.Perm l2 ↔ ∀ a : α, l1.count a = l2.count a :=
  ⟨fun hp a => by
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [List.count_cons, ih]
    | swap x y l =>
      simp only [List.count_cons]
      split <;> split <;> omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2, fun h => by
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => exact List.Perm.nil
      | cons b t => have := h b; simp [List.count_cons] at this
    | cons a t ih =>
      have ha_pos : 0 < l2.count a := by rw [← h a]; simp [List.count_cons]
      have ha_in : a ∈ l2 := List.count_pos_iff.mp ha_pos
      have hrest : t.Perm (l2.erase a) := ih (fun b => by
        have hb := h b
        by_cases hab : b = a
        · subst hab
          rw [List.count_erase_self]
          simp [List.count_cons] at hb; omega
        · rw [List.count_erase_of_ne (by simpa using hab)]
          simp [List.count_cons, show (a == b) = false by simpa using (Ne.symm hab)] at hb
          exact hb)
      exact (hrest.cons a).trans (List.perm_cons_erase ha_in).symm⟩

theorem filter_eq_of_all {α : Type} {f : α → Bool} : ∀ {xs : List α},
    (∀ x ∈ xs, f x = true) → xs.filter f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self _ _), ↓reduceIte]
    exact congrArg (x :: ·) (filter_eq_of_all (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem filter_eq_nil_of_all_false {α : Type} {f : α → Bool} : ∀ {xs : List α},
    (∀ x ∈ xs, f x = false) → xs.filter f = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self _ _), Bool.false_eq_true, ↓reduceIte]
    exact filter_eq_nil_of_all_false (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem length_filter_add_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x t ih => cases h : p x <;> simp [h] <;> omega

theorem sum_append : ∀ (l1 l2 : List Nat), (l1 ++ l2).sum = l1.sum + l2.sum
  | [], l2 => by simp
  | a :: t, l2 => by simp [sum_append t l2]; omega

theorem sum_singleton (a : Nat) : [a].sum = a := by simp

theorem div_le_div_right' {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  cases c with
  | zero => simp
  | succ c =>
    have : a / (c + 1) * (c + 1) ≤ b := Nat.le_trans (Nat.div_mul_le_self a (c + 1)) h
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos c)).mpr this

theorem pairwise_lt_range : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_lt_range n, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_range] at hx
    simp at hy; subst hy; exact hx

theorem nodup_range' (n : Nat) : (List.range n).Nodup :=
  (pairwise_lt_range n).imp (fun h => Nat.ne_of_lt h)

theorem sum_replicate (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem eq_nil_of_forall_not_mem {α : Type} : ∀ {l : List α}, (∀ x ∈ l, False) → l = []
  | [], _ => rfl
  | x :: _, h => False.elim (h x (by simp))

theorem dropLast_append_getLast' {α : Type} : ∀ {l : List α} (h : l ≠ []),
    l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: t, _ => by
    have ih := dropLast_append_getLast' (l := b :: t) (by simp)
    change a :: ((b :: t).dropLast ++ [(b :: t).getLast (by simp)]) = a :: b :: t
    rw [ih]

theorem contains_iff_mem' {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-- Integer square root `floor(sqrt n)` via binary search (zero Mathlib). -/
def isqrtAux (n lo hi : Nat) : Nat :=
  if hi ≤ lo + 1 then lo
  else
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then isqrtAux n mid hi else isqrtAux n lo mid
termination_by hi - lo

def isqrt (n : Nat) : Nat :=
  if n == 0 then 0 else isqrtAux n 0 (n + 1)

theorem isqrtAux_spec {n lo hi : Nat} (hlo : lo * lo ≤ n) (hhi : n < hi * hi) :
    isqrtAux n lo hi * isqrtAux n lo hi ≤ n ∧ n < (isqrtAux n lo hi + 1) * (isqrtAux n lo hi + 1) := by
  unfold isqrtAux
  split
  · rename_i hle
    have hlt : lo < hi := by
      cases Nat.lt_or_ge lo hi with
      | inl h => exact h
      | inr h =>
        have : hi * hi ≤ lo * lo := Nat.mul_le_mul h h
        omega
    have heq : hi = lo + 1 := by omega
    subst heq; exact ⟨hlo, hhi⟩
  · rename_i hgt
    let mid := (lo + hi) / 2
    have hlt1 : lo < mid := by omega
    have hlt2 : mid < hi := by omega
    by_cases hm : mid * mid ≤ n
    · simp only [hm, ↓reduceIte]
      exact isqrtAux_spec hm hhi
    · simp only [hm, ↓reduceIte]
      exact isqrtAux_spec hlo (Nat.lt_of_not_ge hm)
termination_by hi - lo

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n := by
  unfold isqrt
  by_cases h : n = 0
  · subst h; simp
  · simp only [show (n == 0) = false by simpa using h, Bool.false_eq_true, ↓reduceIte]
    have hhi : n < (n + 1) * (n + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    exact (isqrtAux_spec (by simp) hhi).1

theorem lt_succ_isqrt_sq (n : Nat) : n < (isqrt n + 1) * (isqrt n + 1) := by
  unfold isqrt
  by_cases h : n = 0
  · subst h; simp
  · simp only [show (n == 0) = false by simpa using h, Bool.false_eq_true, ↓reduceIte]
    have hhi : n < (n + 1) * (n + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    exact (isqrtAux_spec (by simp) hhi).2

theorem isqrt_le_self (n : Nat) : isqrt n ≤ n := by
  have h := isqrt_sq_le n
  cases hq : isqrt n with
  | zero => exact Nat.zero_le n
  | succ k =>
    rw [hq] at h
    have h1 : k + 1 ≤ (k + 1) * (k + 1) := by rw [Nat.mul_succ]; omega
    omega

theorem le_isqrt_of_sq_le {a n : Nat} (h : a * a ≤ n) : a ≤ isqrt n := by
  have hlt := lt_succ_isqrt_sq n
  cases Nat.lt_or_ge (isqrt n) a with
  | inr hle => exact hle
  | inl hgt =>
    have : (isqrt n + 1) * (isqrt n + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    omega

theorem isqrt_le_iff {n a : Nat} : isqrt n ≤ a ↔ n < (a + 1) * (a + 1) := by
  constructor
  · intro h
    have hlt := lt_succ_isqrt_sq n
    have hsq : (isqrt n + 1) * (isqrt n + 1) ≤ (a + 1) * (a + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro h
    have hsq := isqrt_sq_le n
    cases Nat.lt_or_ge a (isqrt n) with
    | inr hle => exact hle
    | inl hgt =>
      have : (a + 1) * (a + 1) ≤ isqrt n * isqrt n := Nat.mul_le_mul hgt hgt
      omega

theorem sum_filter_add_not (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).sum + (xs.filter (fun x => !p x)).sum = xs.sum := by
  induction xs with
  | nil => simp
  | cons x t ih => cases h : p x <;> simp [h] <;> omega

theorem list_eq_of_length_getD {l1 l2 : List Nat}
    (hlen : l1.length = l2.length)
    (hget : ∀ i < l1.length, l1.getD i 0 = l2.getD i 0) : l1 = l2 := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have := hget i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] : ∀ {l1 l2 : List α},
    l1.Nodup → l1 ⊆ l2 → l1.length ≤ l2.length
  | [], _, _, _ => by simp
  | a :: t, l2, hnd, hsb => by
    have ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l2 := hsb (by simp)
    have hts : t ⊆ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => hat (by simpa [h] using hx))).mpr (hsb (by simp [hx]))
    have hle' := length_le_of_subset_nodup htnd hts
    have hlen : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hl2_pos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-! ## Basic Partition Definitions -/

/-- A partition of `n` is a weakly decreasing list of positive natural numbers summing to `n`. -/
def IsPartition (n : Nat) (l : List Nat) : Prop :=
  l.sum = n ∧ (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· ≥ ·)

/-- Weakly decreasing boolean check. -/
def isNonInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a ≥ b) && isNonInc (b :: rest)

theorem isNonInc_iff_pairwise : ∀ l : List Nat, isNonInc l = true ↔ l.Pairwise (· ≥ ·)
  | [] => by simp [isNonInc]
  | [_] => by simp [isNonInc]
  | a :: b :: rest => by
    simp only [isNonInc, Bool.and_eq_true, decide_eq_true_eq, isNonInc_iff_pairwise (b :: rest)]
    constructor
    · rintro ⟨hab, hrest⟩
      refine List.Pairwise.cons ?_ hrest
      intro x hx
      cases List.mem_cons.mp hx with
      | inl h => subst h; exact hab
      | inr h => exact Nat.le_trans ((List.pairwise_cons.mp hrest).1 x h) hab
    · intro h
      have ⟨ha, hrest⟩ := List.pairwise_cons.mp h
      exact ⟨ha b (by simp), hrest⟩

/-- Enumeration of all partitions of `n` with all parts `≤ k`, using the Pascal recurrence. -/
def partsLe : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => [[]]
  | k + 1, n + 1 =>
    partsLe k (n + 1) ++
    if k + 1 ≤ n + 1 then
      (partsLe (k + 1) (n - k)).map ((k + 1) :: ·)
    else
      []
termination_by k n => k + n

theorem mem_partsLe_iff (k n : Nat) (l : List Nat) :
    l ∈ partsLe k n ↔ IsPartition n l ∧ ∀ x ∈ l, x ≤ k := by
  induction k generalizing n l with
  | zero =>
    cases n with
    | zero =>
      simp only [partsLe, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨⟨rfl, by simp, List.Pairwise.nil⟩, by simp⟩
      · rintro ⟨⟨hsum, hpos, _⟩, _⟩
        cases l with
        | nil => rfl
        | cons a _ => have := hpos a (by simp); simp at hsum; omega
    | succ _ =>
      simp only [partsLe, List.not_mem_nil, false_iff]
      rintro ⟨⟨hsum, hpos, _⟩, hle⟩
      cases l with
      | nil => simp at hsum
      | cons a _ => have := hle a (by simp); have := hpos a (by simp); omega
  | succ k ihk =>
    suffices ∀ m l', l' ∈ partsLe (k + 1) m ↔ IsPartition m l' ∧ ∀ x ∈ l', x ≤ k + 1 from
      this n l
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro l'
      cases m with
      | zero =>
        simp only [partsLe, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨⟨rfl, by simp, List.Pairwise.nil⟩, by simp⟩
        · rintro ⟨⟨hsum, hpos, _⟩, _⟩
          cases l' with
          | nil => rfl
          | cons a _ => have := hpos a (by simp); simp at hsum; omega
      | succ m =>
        rw [partsLe, List.mem_append, ihk (m + 1) l']
        split
        · rename_i hkm
          rw [List.mem_map]
          constructor
          · rintro (⟨hP, hle⟩ | ⟨t, ht, rfl⟩)
            · exact ⟨hP, fun x hx => Nat.le_trans (hle x hx) (Nat.le_succ k)⟩
            · have ⟨⟨hsum, hpos, hpw⟩, hle⟩ := (ihm (m - k) (by omega) t).mp ht
              refine ⟨⟨by simp [hsum]; omega,
                fun x hx => by cases List.mem_cons.mp hx with
                  | inl h => subst h; omega | inr h => exact hpos x h,
                List.Pairwise.cons (fun x hx => hle x hx) hpw⟩,
                fun x hx => by cases List.mem_cons.mp hx with
                  | inl h => subst h; exact Nat.le_refl _ | inr h => exact hle x h⟩
          · rintro ⟨⟨hsum, hpos, hpw⟩, hle⟩
            cases l' with
            | nil => simp at hsum
            | cons a t =>
              have ha_le : a ≤ k + 1 := hle a (by simp)
              by_cases hEq : a = k + 1
              · right; subst hEq
                have ⟨hhead, htpw⟩ := List.pairwise_cons.mp hpw
                refine ⟨t, (ihm (m - k) (by omega) t).mpr
                  ⟨⟨by simp at hsum; omega, fun x hx => hpos x (by simp [hx]), htpw⟩,
                   fun x hx => hhead x hx⟩, rfl⟩
              · left
                have ha_ltk : a ≤ k := by omega
                have ⟨hhead, _⟩ := List.pairwise_cons.mp hpw
                exact ⟨⟨hsum, hpos, hpw⟩, fun x hx => by
                  cases List.mem_cons.mp hx with
                  | inl h => subst h; exact ha_ltk
                  | inr h => exact Nat.le_trans (hhead x h) ha_ltk⟩
        · rename_i hkm
          simp only [List.not_mem_nil, or_false]
          constructor
          · rintro ⟨hP, hle⟩; exact ⟨hP, fun x hx => Nat.le_trans (hle x hx) (Nat.le_succ k)⟩
          · rintro ⟨⟨hsum, hpos, hpw⟩, hle⟩
            exact ⟨⟨hsum, hpos, hpw⟩, fun x hx => by
              have := le_sum_of_mem hx; omega⟩

theorem partsLe_nodup (k n : Nat) : (partsLe k n).Nodup := by
  induction k generalizing n with
  | zero => cases n <;> simp [partsLe]
  | succ k ihk =>
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      cases n with
      | zero => simp [partsLe]
      | succ m =>
        rw [partsLe]
        split
        · rename_i hkm
          rw [nodup_append_iff]
          refine ⟨ihk (m + 1),
            nodup_map_of_inj (ihn (m - k) (by omega)) (fun _ _ h => (List.cons.inj h).2),
            fun l hl1 hl2 => by
              rw [List.mem_map] at hl2; rcases hl2 with ⟨t, _, rfl⟩
              have hle := ((mem_partsLe_iff k (m + 1) ((k + 1) :: t)).mp hl1).2 (k + 1) (by simp)
              omega⟩
        · simpa using ihk (m + 1)

theorem partsLe_eq_of_ge {k n : Nat} (h : n ≤ k) : partsLe k n = partsLe n n := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ k ih =>
    by_cases hnk : n ≤ k
    · cases n with
      | zero => simp [partsLe]
      | succ m =>
        rw [partsLe]
        simp only [show ¬(k + 1 ≤ m + 1) by omega, ↓reduceIte, List.append_nil]
        exact ih hnk
    · have : n = k + 1 := by omega
      subst this; rfl

/-- All partitions of `n`. -/
def allPartitions (n : Nat) : List (List Nat) := partsLe n n

theorem mem_allPartitions_iff (n : Nat) (l : List Nat) :
    l ∈ allPartitions n ↔ IsPartition n l := by
  rw [allPartitions, mem_partsLe_iff]
  constructor
  · exact And.left
  · intro hP; exact ⟨hP, fun x hx => by have := le_sum_of_mem hx; have := hP.1; omega⟩

theorem allPartitions_nodup (n : Nat) : (allPartitions n).Nodup :=
  partsLe_nodup n n

def p (n : Nat) : Nat := (allPartitions n).length
def p_le (k n : Nat) : Nat := (partsLe k n).length
def p_ge (s n : Nat) : Nat := ((allPartitions n).filter (fun l => l.all (· ≥ s))).length

theorem p_le_eq_p_of_ge {k n : Nat} (h : n ≤ k) : p_le k n = p n := by
  unfold p_le p allPartitions; rw [partsLe_eq_of_ge h]

theorem p_le_zero (n : Nat) : p_le 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [p_le, partsLe]

theorem p_le_succ_zero (k : Nat) : p_le (k + 1) 0 = 1 := by
  simp [p_le, partsLe]

theorem p_le_succ_succ (k n : Nat) :
    p_le (k + 1) (n + 1) = p_le k (n + 1) + if k + 1 ≤ n + 1 then p_le (k + 1) (n - k) else 0 := by
  unfold p_le; rw [partsLe, List.length_append]
  split <;> simp [List.length_map]

theorem p_zero : p 0 = 1 := by simp [p, allPartitions, partsLe]

/-! ## Multiplicity and Sorting Helpers -/

def mult (l : List Nat) (k : Nat) : Nat := l.count k

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t => if x ≥ a then x :: a :: t else a :: insertDesc x t

def sortDesc : List Nat → List Nat
  | [] => []
  | a :: t => insertDesc a (sortDesc t)

theorem insertDesc_perm (x : Nat) : ∀ l : List Nat, (insertDesc x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | a :: t => by
    unfold insertDesc; split
    · exact List.Perm.refl _
    · exact ((insertDesc_perm x t).cons a).trans (List.Perm.swap x a t)

theorem sortDesc_perm : ∀ l : List Nat, (sortDesc l).Perm l
  | [] => List.Perm.nil
  | a :: t => (insertDesc_perm a (sortDesc t)).trans ((sortDesc_perm t).cons a)

theorem insertDesc_pairwise (x : Nat) :
    ∀ {l : List Nat}, l.Pairwise (· ≥ ·) → (insertDesc x l).Pairwise (· ≥ ·)
  | [], _ => by simp [insertDesc]
  | a :: t, hpw => by
    unfold insertDesc; split
    · rename_i hxa
      have ⟨ha, _⟩ := List.pairwise_cons.mp hpw
      exact List.Pairwise.cons (fun y hy => by
        cases List.mem_cons.mp hy with
        | inl h => subst h; exact hxa
        | inr h => exact Nat.le_trans (ha y h) hxa) hpw
    · rename_i hxa
      have hax : a ≥ x := by omega
      have ⟨ha, ht⟩ := List.pairwise_cons.mp hpw
      exact List.Pairwise.cons (fun y hy => by
        cases List.mem_cons.mp ((insertDesc_perm x t).subset hy) with
        | inl h => subst h; exact hax
        | inr h => exact ha y h) (insertDesc_pairwise x ht)

theorem sortDesc_pairwise : ∀ l : List Nat, (sortDesc l).Pairwise (· ≥ ·)
  | [] => List.Pairwise.nil
  | a :: t => insertDesc_pairwise a (sortDesc_pairwise t)

theorem sortDesc_isPartition {n : Nat} {l : List Nat} (hsum : l.sum = n) (hpos : ∀ x ∈ l, 0 < x) :
    IsPartition n (sortDesc l) :=
  ⟨by rw [perm_sum_eq (sortDesc_perm l), hsum],
   fun x hx => hpos x ((sortDesc_perm l).subset hx),
   sortDesc_pairwise l⟩

theorem sortDesc_eq_of_perm_pairwise {l1 l2 : List Nat}
    (hp : l1.Perm l2) (h1 : l1.Pairwise (· ≥ ·)) (h2 : l2.Pairwise (· ≥ ·)) : l1 = l2 :=
  perm_eq_of_pairwise hp h1 h2

/-! ## Convention (A) Parity-Separated Families -/

def isQodEuABool (l : List Nat) : Bool :=
  l.all (· ≥ 2) &&
  let odds := l.filter (· % 2 == 1)
  let evens := l.filter (· % 2 == 0)
  (!odds.isEmpty) &&
  isNonInc odds &&
  odds.all (fun a => odds.count a == 1) &&
  odds.all (fun o => evens.all (fun e => o < e))

def isQeuOdABool (l : List Nat) : Bool :=
  l.all (· ≥ 2) &&
  let odds := l.filter (· % 2 == 1)
  let evens := l.filter (· % 2 == 0)
  isNonInc odds &&
  odds.all (fun a => odds.count a == 1) &&
  evens.all (fun e => odds.all (fun o => e < o))

def q_od_eu_A (n : Nat) : Nat := ((allPartitions n).filter isQodEuABool).length
def q_eu_od_A (n : Nat) : Nat := ((allPartitions n).filter isQeuOdABool).length

/-! ## Counting Helpers on Nodup Lists -/

def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

theorem le_mul_ceilDiv (a b : Nat) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hbne : (b == 0) = false := by cases b with | zero => omega | succ _ => rfl
  simp only [hbne, Bool.false_eq_true, ↓reduceIte]
  have h1 : a + b - 1 = b * ((a + b - 1) / b) + (a + b - 1) % b := (Nat.div_add_mod _ _).symm
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

theorem length_le_of_inj {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hnodup : xs.Nodup)
    (hmap : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) :
    xs.length ≤ ys.length := by
  have hfnodup : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons x t ih =>
      have ⟨hxt, htn⟩ := List.nodup_cons.mp hnodup
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
        exact hxt ((hinj x (by simp) y (by simp [hy]) hfy.symm) ▸ hy),
        ih htn (fun a ha => hmap a (by simp [ha]))
          (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))⟩
  have hsub : xs.map f ⊆ ys := fun y hy => by
    rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩; exact hmap x hx
  simpa using length_le_of_subset_nodup hfnodup hsub

theorem length_eq_of_inj_surj {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hnx : xs.Nodup) (hny : ys.Nodup)
    (hmap : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2)
    (hsurj : ∀ y ∈ ys, ∃ x ∈ xs, f x = y) :
    xs.length = ys.length := by
  have h1 := length_le_of_inj f hnx hmap hinj
  have hsub : ys ⊆ xs.map f := fun y hy => by
    rcases hsurj y hy with ⟨x, hx, rfl⟩; exact List.mem_map_of_mem f hx
  have h2 : ys.length ≤ xs.length := by
    simpa using length_le_of_subset_nodup hny hsub
  omega

def listProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (x, ·)

theorem mem_listProd {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β} :
    (a, b) ∈ listProd xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [listProd, List.mem_flatMap, List.mem_map]

theorem length_listProd {α β : Type} (xs : List α) (ys : List β) :
    (listProd xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [listProd]
  | cons x t ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem nodup_listProd {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (listProd xs ys).Nodup := by
  induction xs with
  | nil => simp [listProd]
  | cons x t ih =>
    have ⟨hxt, htn⟩ := List.nodup_cons.mp hx
    unfold listProd; simp only [List.flatMap_cons]; rw [nodup_append_iff]
    exact ⟨nodup_map_of_inj hy (fun _ _ h => (Prod.mk.inj h).2), ih htn,
      fun p hp1 hp2 => by
        rw [List.mem_map] at hp1; rcases hp1 with ⟨b, _, rfl⟩
        exact hxt (mem_listProd.mp hp2).1⟩

end PartitionParity
