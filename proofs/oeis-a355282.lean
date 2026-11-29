import OMAStatements.S_oeis_a355282

namespace OEIS_A355282_Proof

open OMA.S_oeis_a355282
open scoped BigOperators

private lemma f_mul_sub (q : ℤ) (k : ℕ) : (q - 1) * f q k = q ^ k - 1 := by
  unfold f
  have hdvd : q - 1 ∣ q ^ k - 1 := by
    simpa [one_pow] using sub_dvd_pow_sub_pow q (1 : ℤ) k
  exact Int.mul_ediv_cancel' hdvd

private lemma f_zero (q : ℤ) : f q 0 = 0 := by
  simp [f]

private lemma M_diag (q : ℤ) : ∀ n : ℕ, M q n n = 1
  | 0 => rfl
  | n + 1 => by
      have hgt : ∀ a b : ℕ, a < b → M q a b = 0 := by
        intro a
        induction a with
        | zero =>
            intro b hb
            cases b with
            | zero => omega
            | succ b => rfl
        | succ a ih =>
            intro b hb
            cases b with
            | zero => omega
            | succ b =>
                simp only [M]
                rw [ih b (by omega), ih (b + 1) (by omega)]
                ring
      simp only [M, M_diag q n, hgt n (n + 1) (Nat.lt_succ_self n)]
      ring

private lemma M_gt (q : ℤ) : ∀ a b : ℕ, a < b → M q a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | a + 1, b + 1, h => by
      simp only [M, M_gt q a b (by omega), M_gt q a (b + 1) (by omega)]
      ring

private def Irec (q : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, 0 => -f q d * Irec q d 0
  | d + 1, i + 1 => Irec q d i - f q d * Irec q d (i + 1)

private lemma Irec_gt (q : ℤ) : ∀ d i : ℕ, d < i → Irec q d i = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | d + 1, 0, h => by omega
  | d + 1, i + 1, h => by
      simp only [Irec, Irec_gt q d i (by omega), Irec_gt q d (i + 1) (by omega)]
      ring

private lemma Irec_diag (q : ℤ) : ∀ d : ℕ, Irec q d d = 1
  | 0 => rfl
  | d + 1 => by
      simp only [Irec, Irec_diag q d, Irec_gt q d (d + 1) (Nat.lt_succ_self d)]
      ring

private lemma Irec_mul_M (q : ℤ) (a : ℕ) :
    ∀ b : ℕ, ∑ k ∈ Finset.range (a + 1), Irec q a k * M q k b = if a = b then 1 else 0 := by
  induction a with
  | zero =>
      intro b
      cases b with
      | zero => simp [Irec, M]
      | succ b => simp [Irec, M]
  | succ a ih =>
      intro b
      rw [Finset.sum_range_succ']
      have h0 : Irec q (a + 1) 0 * M q 0 b = -f q a * (Irec q a 0 * M q 0 b) := by
        simp [Irec]; ring
      have hsucc :
          ∑ k ∈ Finset.range (a + 1), Irec q (a + 1) (k + 1) * M q (k + 1) b =
            (∑ k ∈ Finset.range (a + 1), Irec q a k * M q (k + 1) b) -
              f q a * ∑ k ∈ Finset.range (a + 1), Irec q a (k + 1) * M q (k + 1) b := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Irec]
        ring
      have htail :
          f q a * (∑ k ∈ Finset.range (a + 1), Irec q a (k + 1) * M q (k + 1) b) +
            f q a * (Irec q a 0 * M q 0 b) =
            f q a * ∑ k ∈ Finset.range (a + 1), Irec q a k * M q k b := by
        have h1 :
            (∑ k ∈ Finset.range (a + 1), Irec q a (k + 1) * M q (k + 1) b) +
              Irec q a 0 * M q 0 b =
              ∑ k ∈ Finset.range (a + 2), Irec q a k * M q k b :=
          (Finset.sum_range_succ' (fun k => Irec q a k * M q k b) (a + 1)).symm
        have h2 :
            ∑ k ∈ Finset.range (a + 2), Irec q a k * M q k b =
              ∑ k ∈ Finset.range (a + 1), Irec q a k * M q k b := by
          rw [Finset.sum_range_succ, Irec_gt q a (a + 1) (Nat.lt_succ_self a)]
          ring
        calc
          f q a * (∑ k ∈ Finset.range (a + 1), Irec q a (k + 1) * M q (k + 1) b) +
              f q a * (Irec q a 0 * M q 0 b)
              = f q a * ((∑ k ∈ Finset.range (a + 1), Irec q a (k + 1) * M q (k + 1) b) +
                  Irec q a 0 * M q 0 b) := by ring
          _ = f q a * ∑ k ∈ Finset.range (a + 1), Irec q a k * M q k b := by rw [h1, h2]
      have hcomb :
          (∑ k ∈ Finset.range (a + 1), Irec q (a + 1) (k + 1) * M q (k + 1) b) +
            Irec q (a + 1) 0 * M q 0 b =
            (∑ k ∈ Finset.range (a + 1), Irec q a k * M q (k + 1) b) -
              f q a * ∑ k ∈ Finset.range (a + 1), Irec q a k * M q k b := by
        rw [hsucc, h0]
        linarith
      rw [hcomb, ih b]
      cases b with
      | zero =>
          have hMz : ∀ k : ℕ, M q (k + 1) 0 = 0 := fun _ => rfl
          simp only [hMz, mul_zero, Finset.sum_const_zero, zero_sub]
          by_cases ha : a = 0
          · subst ha
            simp [f_zero]
          · simp [ha]
      | succ b =>
          have hstep :
              ∑ k ∈ Finset.range (a + 1), Irec q a k * M q (k + 1) (b + 1) =
                (∑ k ∈ Finset.range (a + 1), Irec q a k * M q k b) +
                  f q (b + 1) * ∑ k ∈ Finset.range (a + 1), Irec q a k * M q k (b + 1) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [M]
            ring
          rw [hstep, ih b, ih (b + 1)]
          by_cases hab : a = b
          · subst hab
            simp
          · by_cases hab1 : a = b + 1
            · subst hab1
              simp
            · simp [hab, hab1]

private lemma I_eq_Irec (q : ℤ) (n i : ℕ) (hi : i ≤ n) : I q n i = Irec q n i := by
  unfold I
  rw [dif_pos hi]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Mtrunc q (n + 1)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun r c => Irec q r.val c.val
  have hBA : B * A = 1 := by
    ext r c
    simp only [Matrix.mul_apply, B, A, Mtrunc, Matrix.of_apply, Matrix.one_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => Irec q r.val k * M q k c.val)]
    have htrunc :
        ∑ k ∈ Finset.range (n + 1), Irec q r.val k * M q k c.val =
          ∑ k ∈ Finset.range (r.val + 1), Irec q r.val k * M q k c.val := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt r.isLt)) ?_
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [Irec_gt q r.val k (by omega), zero_mul]
    rw [htrunc, Irec_mul_M q r.val c.val]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
      simp [hrc, hne]
  have hinv : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
  rw [hinv]
  rfl

private noncomputable def gM (q : ℤ) (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => M q (r + i) r

private noncomputable def pI (q : ℤ) (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m ≤ d then Irec q d (d - m) else 0

private lemma coeff_mul_one_sub_C_X (F : PowerSeries ℤ) (c : ℤ) (m : ℕ) :
    PowerSeries.coeff m (F * (1 - PowerSeries.C c * PowerSeries.X)) =
      PowerSeries.coeff m F - if m = 0 then 0 else c * PowerSeries.coeff (m - 1) F := by
  rw [mul_sub, mul_one, map_sub]
  congr 1
  rw [← mul_assoc, mul_comm F (PowerSeries.C c), mul_assoc]
  rw [PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
      rw [PowerSeries.coeff_succ_mul_X]
      simp

private lemma gM_step (q : ℤ) (r : ℕ) :
    gM q (r + 1) * (1 - PowerSeries.C (f q (r + 1)) * PowerSeries.X) = gM q r := by
  ext m
  rw [coeff_mul_one_sub_C_X]
  cases m with
  | zero =>
      simp only [gM, PowerSeries.coeff_mk, add_zero, ↓reduceIte, sub_zero]
      rw [M_diag q (r + 1), M_diag q r]
  | succ m =>
      simp only [gM, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have heq : r + 1 + (m + 1) = (r + 1 + m) + 1 := by omega
      have heq2 : r + (m + 1) = r + 1 + m := by omega
      rw [heq, heq2]
      simp only [M]
      ring

private lemma gM_prod (q : ℤ) :
    ∀ r : ℕ, gM q r * ∏ j ∈ Finset.range (r + 1), (1 - PowerSeries.C (f q j) * PowerSeries.X) = 1
  | 0 => by
      simp only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, f_zero, map_zero, zero_mul,
        sub_zero, mul_one]
      ext m
      cases m with
      | zero => simp [gM, M]
      | succ m => simp [gM, M]
  | r + 1 => by
      rw [Finset.prod_range_succ, ← mul_assoc, mul_comm (gM q (r + 1)), mul_assoc]
      have hcomm :
          (∏ x ∈ Finset.range (r + 1), (1 - PowerSeries.C (f q x) * PowerSeries.X)) *
              (gM q (r + 1) * (1 - PowerSeries.C (f q (r + 1)) * PowerSeries.X)) =
            gM q r * ∏ x ∈ Finset.range (r + 1), (1 - PowerSeries.C (f q x) * PowerSeries.X) := by
        rw [gM_step, mul_comm]
      rw [hcomm, gM_prod q r]

private lemma pI_step (q : ℤ) (d : ℕ) :
    pI q (d + 1) = pI q d * (1 - PowerSeries.C (f q d) * PowerSeries.X) := by
  ext m
  rw [coeff_mul_one_sub_C_X]
  simp only [pI, PowerSeries.coeff_mk]
  cases m with
  | zero =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, sub_zero]
      rw [Irec_diag q (d + 1), Irec_diag q d]
  | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hm : m < d
      · have h1 : m + 1 ≤ d + 1 := by omega
        have h2 : m + 1 ≤ d := by omega
        have h3 : m ≤ d := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        have heq1 : d + 1 - (m + 1) = (d - (m + 1)) + 1 := by omega
        have heq2 : d - m = (d - (m + 1)) + 1 := by omega
        rw [heq1, heq2]
        simp only [Irec]
      · by_cases hmd : m = d
        · subst hmd
          have h1 : m + 1 ≤ m + 1 := le_rfl
          have h2 : ¬ (m + 1 ≤ m) := by omega
          simp only [h1, h2, le_rfl, ↓reduceIte, Nat.sub_self, zero_sub]
          simp only [Irec]
          ring
        · have h1 : ¬ (m + 1 ≤ d + 1) := by omega
          have h2 : ¬ (m + 1 ≤ d) := by omega
          have h3 : ¬ (m ≤ d) := by omega
          simp [h1, h2, h3]

private lemma pI_eq_prod (q : ℤ) :
    ∀ d : ℕ, pI q d = ∏ j ∈ Finset.range d, (1 - PowerSeries.C (f q j) * PowerSeries.X)
  | 0 => by
      simp only [Finset.range_zero, Finset.prod_empty]
      ext m
      cases m with
      | zero => simp [pI, Irec]
      | succ m => simp [pI]
  | d + 1 => by
      rw [pI_step, pI_eq_prod q d, Finset.prod_range_succ]

private lemma pI_mul_gM_cancel (q : ℤ) (d r : ℕ) (hdr : d ≤ r + 1) :
    (pI q d * gM q r) * ∏ j ∈ Finset.Ico d (r + 1), (1 - PowerSeries.C (f q j) * PowerSeries.X) =
      1 := by
  rw [pI_eq_prod]
  have hsplit :
      (∏ j ∈ Finset.range d, (1 - PowerSeries.C (f q j) * PowerSeries.X)) *
          (∏ j ∈ Finset.Ico d (r + 1), (1 - PowerSeries.C (f q j) * PowerSeries.X)) =
        ∏ j ∈ Finset.range (r + 1), (1 - PowerSeries.C (f q j) * PowerSeries.X) := by
    rw [← Finset.prod_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
  calc
    (∏ j ∈ Finset.range d, (1 - PowerSeries.C (f q j) * PowerSeries.X)) * gM q r *
        ∏ j ∈ Finset.Ico d (r + 1), (1 - PowerSeries.C (f q j) * PowerSeries.X)
        = gM q r * ((∏ j ∈ Finset.range d, (1 - PowerSeries.C (f q j) * PowerSeries.X)) *
            ∏ j ∈ Finset.Ico d (r + 1), (1 - PowerSeries.C (f q j) * PowerSeries.X)) := by ring
    _ = gM q r * ∏ j ∈ Finset.range (r + 1), (1 - PowerSeries.C (f q j) * PowerSeries.X) := by
        rw [hsplit]
    _ = 1 := gM_prod q r

private lemma T_eq_coeff (q : ℤ) (n k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) :
    T q n k = PowerSeries.coeff (n - k) (pI q (n - k) * gM q (n - 1)) := by
  unfold T
  rw [if_neg (Nat.ne_of_gt hk0)]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum :
      ∑ i ∈ Finset.range (n - k + 1), I q (n - k) i * M q (n - 1 + i) (n - 1) =
        ∑ i ∈ Finset.range (n - k + 1),
          PowerSeries.coeff (n - k - i) (pI q (n - k)) * PowerSeries.coeff i (gM q (n - 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hi' : i ≤ n - k := Nat.lt_succ_iff.mp hi
    rw [I_eq_Irec q (n - k) i hi']
    simp only [pI, gM, PowerSeries.coeff_mk]
    have hle : n - k - i ≤ n - k := Nat.sub_le _ _
    rw [if_pos hle, Nat.sub_sub_self hi']
  rw [hsum]
  rw [← Finset.sum_range_reflect (fun i =>
    PowerSeries.coeff (n - k - i) (pI q (n - k)) * PowerSeries.coeff i (gM q (n - 1))) (n - k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hj' : j ≤ n - k := Nat.lt_succ_iff.mp hj
  have h1 : n - k + 1 - 1 - j = n - k - j := by omega
  rw [h1, Nat.sub_sub_self hj']

private lemma part1 (q : ℤ) (n : ℕ) : T q (n + 1) 1 = (f q n) ^ n := by
  rw [T_eq_coeff q (n + 1) 1 Nat.one_pos (Nat.succ_le_succ (Nat.zero_le n))]
  simp only [Nat.add_sub_cancel]
  have h1 : (pI q n * gM q n) * (1 - PowerSeries.C (f q n) * PowerSeries.X) = 1 := by
    simpa [Nat.Ico_succ_singleton] using pI_mul_gM_cancel q n n (Nat.le_succ n)
  let G : PowerSeries ℤ := PowerSeries.mk fun m => (f q n) ^ m
  have h2 : G * (1 - PowerSeries.C (f q n) * PowerSeries.X) = 1 := by
    ext m
    rw [coeff_mul_one_sub_C_X]
    cases m with
    | zero => simp [G]
    | succ m =>
        simp only [G, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          PowerSeries.coeff_one, pow_succ']
        ring
  have heq : pI q n * gM q n = G := by
    calc
      pI q n * gM q n = (pI q n * gM q n) * 1 := (mul_one _).symm
      _ = (pI q n * gM q n) * ((1 - PowerSeries.C (f q n) * PowerSeries.X) * G) := by
          rw [mul_comm (1 - PowerSeries.C (f q n) * PowerSeries.X) G, h2]
      _ = ((pI q n * gM q n) * (1 - PowerSeries.C (f q n) * PowerSeries.X)) * G := by
          ring
      _ = 1 * G := by rw [h1]
      _ = G := one_mul G
  rw [heq]
  simp [G]

private noncomputable def scalePS (c : ℤ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => c ^ m * PowerSeries.coeff m F

private lemma scalePS_one (c : ℤ) : scalePS c 1 = 1 := by
  ext m
  cases m with
  | zero => simp [scalePS]
  | succ m => simp [scalePS]

private lemma scalePS_mul (c : ℤ) (A B : PowerSeries ℤ) :
    scalePS c (A * B) = scalePS c A * scalePS c B := by
  ext m
  simp only [scalePS, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : c ^ m = c ^ i * c ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' him]
  rw [hpow]
  ring

private lemma scalePS_prod {ι : Type*} (c : ℤ) (s : Finset ι) (F : ι → PowerSeries ℤ) :
    scalePS c (∏ j ∈ s, F j) = ∏ j ∈ s, scalePS c (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalePS_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, scalePS_mul, ih]

private lemma scalePS_linear (c a : ℤ) :
    scalePS c (1 - PowerSeries.C a * PowerSeries.X) =
      1 - PowerSeries.C (c * a) * PowerSeries.X := by
  ext m
  simp only [scalePS, PowerSeries.coeff_mk]
  have h1 : ∀ b : ℤ, PowerSeries.coeff m (1 - PowerSeries.C b * PowerSeries.X) =
      if m = 0 then 1 else if m = 1 then -b else 0 := by
    intro b
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]
    cases m with
    | zero => simp
    | succ m =>
        cases m with
        | zero => simp
        | succ m => simp
  rw [h1 a, h1 (c * a)]
  cases m with
  | zero => simp
  | succ m =>
      cases m with
      | zero => simp
      | succ m => simp

private lemma qbinom_gt (q : ℤ) : ∀ n k : ℕ, n < k → qbinom q n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      simp only [qbinom, qbinom_gt q n k (by omega), qbinom_gt q n (k + 1) (by omega)]
      ring

private def vCoeff (q : ℤ) (d k' s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (s + 1),
    (-1 : ℤ) ^ i * qbinom q (k' + s - i) k' * (Nat.choose (k' + s) i : ℤ) * q ^ (d * (s - i))

private noncomputable def Vps (q : ℤ) (d k' : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (vCoeff q d k')

private lemma vCoeff_zero_k' (q : ℤ) (d s : ℕ) : vCoeff q d 0 s = (q ^ d - 1) ^ s := by
  unfold vCoeff
  have hq0 : ∀ m : ℕ, qbinom q m 0 = 1 := fun m => by cases m <;> rfl
  simp only [Nat.zero_add, hq0, mul_one]
  rw [sub_eq_add_neg, add_comm (q ^ d) (-1), add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul]
  ring

private lemma Vps_zero (q : ℤ) (d : ℕ) :
    Vps q d 0 * (1 - PowerSeries.C (q ^ d - 1) * PowerSeries.X) = 1 := by
  ext s
  rw [coeff_mul_one_sub_C_X]
  cases s with
  | zero =>
      simp only [Vps, PowerSeries.coeff_mk, vCoeff_zero_k', pow_zero, ↓reduceIte, sub_zero,
        PowerSeries.coeff_one]
  | succ s =>
      simp only [Vps, PowerSeries.coeff_mk, vCoeff_zero_k', Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, PowerSeries.coeff_one, pow_succ']
      ring

private lemma Vps_step (q : ℤ) (d k' : ℕ) :
    Vps q d (k' + 1) * (1 - PowerSeries.C (q ^ (d + (k' + 1)) - 1) * PowerSeries.X) =
      Vps q d k' := by
  ext s
  rw [coeff_mul_one_sub_C_X]
  simp only [Vps, PowerSeries.coeff_mk]
  cases s with
  | zero =>
      have hdiag : ∀ m : ℕ, qbinom q m m = 1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
            simp only [qbinom, ih, qbinom_gt q m (m + 1) (Nat.lt_succ_self m)]
            ring
      simp [vCoeff, hdiag]
  | succ s =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hstep1 :
          vCoeff q d (k' + 1) (s + 1) + vCoeff q d (k' + 1) s =
            ∑ i ∈ Finset.range (s + 2),
              (-1 : ℤ) ^ i * qbinom q (k' + 1 + (s + 1) - i) (k' + 1) *
                (Nat.choose (k' + (s + 1)) i : ℤ) * q ^ (d * (s + 1 - i)) := by
        unfold vCoeff
        rw [Finset.sum_range_succ' (fun i => (-1 : ℤ) ^ i *
            qbinom q (k' + 1 + (s + 1) - i) (k' + 1) *
            (Nat.choose (k' + 1 + (s + 1)) i : ℤ) * q ^ (d * (s + 1 - i)))]
        rw [Finset.sum_range_succ' (fun i => (-1 : ℤ) ^ i *
            qbinom q (k' + 1 + (s + 1) - i) (k' + 1) *
            (Nat.choose (k' + (s + 1)) i : ℤ) * q ^ (d * (s + 1 - i)))]
        have hzero :
            (-1 : ℤ) ^ 0 * qbinom q (k' + 1 + (s + 1) - 0) (k' + 1) *
              (Nat.choose (k' + 1 + (s + 1)) 0 : ℤ) * q ^ (d * (s + 1 - 0)) =
            (-1 : ℤ) ^ 0 * qbinom q (k' + 1 + (s + 1) - 0) (k' + 1) *
              (Nat.choose (k' + (s + 1)) 0 : ℤ) * q ^ (d * (s + 1 - 0)) := by
          simp
        have hcomb :
            (∑ j ∈ Finset.range (s + 1),
              (-1 : ℤ) ^ (j + 1) * qbinom q (k' + 1 + (s + 1) - (j + 1)) (k' + 1) *
                (Nat.choose (k' + 1 + (s + 1)) (j + 1) : ℤ) * q ^ (d * (s + 1 - (j + 1)))) +
            (∑ j ∈ Finset.range (s + 1),
              (-1 : ℤ) ^ j * qbinom q (k' + 1 + s - j) (k' + 1) *
                (Nat.choose (k' + 1 + s) j : ℤ) * q ^ (d * (s - j))) =
            ∑ j ∈ Finset.range (s + 1),
              (-1 : ℤ) ^ (j + 1) * qbinom q (k' + 1 + (s + 1) - (j + 1)) (k' + 1) *
                (Nat.choose (k' + (s + 1)) (j + 1) : ℤ) * q ^ (d * (s + 1 - (j + 1))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : k' + 1 + (s + 1) - (j + 1) = k' + 1 + s - j := by omega
          have h2 : s + 1 - (j + 1) = s - j := by omega
          have h3 : k' + 1 + (s + 1) = (k' + (s + 1)) + 1 := by omega
          have h4 : k' + 1 + s = k' + (s + 1) := by omega
          rw [h1, h2, h3, h4, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        linarith
      have hstep2 :
          q ^ (d + (k' + 1)) * vCoeff q d (k' + 1) s =
            ∑ i ∈ Finset.range (s + 2),
              (-1 : ℤ) ^ i * (q ^ (k' + 1) * qbinom q (k' + (s + 1) - i) (k' + 1)) *
                (Nat.choose (k' + (s + 1)) i : ℤ) * q ^ (d * (s + 1 - i)) := by
        unfold vCoeff
        symm
        rw [Finset.sum_range_succ]
        have hlast :
            (-1 : ℤ) ^ (s + 1) * (q ^ (k' + 1) * qbinom q (k' + (s + 1) - (s + 1)) (k' + 1)) *
              (Nat.choose (k' + (s + 1)) (s + 1) : ℤ) * q ^ (d * (s + 1 - (s + 1))) = 0 := by
          rw [Nat.add_sub_cancel, qbinom_gt q k' (k' + 1) (Nat.lt_succ_self k')]
          ring
        rw [hlast, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : k' + 1 + s - i = k' + (s + 1) - i := by omega
        have h2 : k' + 1 + s = k' + (s + 1) := by omega
        have h3 : d + d * (s - i) = d * (s + 1 - i) := by
          have : s + 1 - i = (s - i) + 1 := by omega
          rw [this, mul_add, mul_one, add_comm]
        rw [h1, h2, pow_add, ← h3, pow_add]
        ring
      have hrw :
          vCoeff q d (k' + 1) (s + 1) - (q ^ (d + (k' + 1)) - 1) * vCoeff q d (k' + 1) s =
            (vCoeff q d (k' + 1) (s + 1) + vCoeff q d (k' + 1) s) -
              q ^ (d + (k' + 1)) * vCoeff q d (k' + 1) s := by ring
      rw [hrw, hstep1, hstep2, ← Finset.sum_sub_distrib]
      unfold vCoeff
      refine Finset.sum_congr rfl fun i hi => ?_
      have his : i ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : k' + 1 + (s + 1) - i = (k' + (s + 1) - i) + 1 := by omega
      rw [h1]
      simp only [qbinom]
      ring

private lemma Vps_prod (q : ℤ) (d : ℕ) :
    ∀ k' : ℕ,
      Vps q d k' * ∏ m ∈ Finset.range (k' + 1), (1 - PowerSeries.C (q ^ (d + m) - 1) * PowerSeries.X) =
        1
  | 0 => by
      simpa only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, add_zero] using Vps_zero q d
  | k' + 1 => by
      rw [Finset.prod_range_succ, ← mul_assoc, mul_comm (Vps q d (k' + 1)), mul_assoc]
      have hcomm :
          (∏ m ∈ Finset.range (k' + 1), (1 - PowerSeries.C (q ^ (d + m) - 1) * PowerSeries.X)) *
              (Vps q d (k' + 1) * (1 - PowerSeries.C (q ^ (d + (k' + 1)) - 1) * PowerSeries.X)) =
            Vps q d k' *
              ∏ m ∈ Finset.range (k' + 1), (1 - PowerSeries.C (q ^ (d + m) - 1) * PowerSeries.X) := by
        rw [Vps_step, mul_comm]
      rw [hcomm, Vps_prod q d k']

private lemma part2 (q : ℤ) (hq : q ≠ 1) (n k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) :
    T q n k =
      (∑ i ∈ Finset.range (n - k + 1),
        (-1 : ℤ) ^ i * qbinom q (n - 1 - i) (k - 1) * (Nat.choose (n - 1) i : ℤ) *
          q ^ ((n - k) * (n - k - i))) / (q - 1) ^ (n - k) := by
  set d := n - k with hd_def
  set k' := k - 1 with hk'_def
  have hk_eq : k = k' + 1 := by omega
  have hnm1 : n - 1 = k' + d := by omega
  have hle : d ≤ (n - 1) + 1 := by omega
  have hcancel := pI_mul_gM_cancel q d (n - 1) hle
  have hscaled := congrArg (scalePS (q - 1)) hcancel
  rw [scalePS_mul, scalePS_prod, scalePS_one] at hscaled
  have hprod_eq :
      (∏ j ∈ Finset.Ico d ((n - 1) + 1),
          scalePS (q - 1) (1 - PowerSeries.C (f q j) * PowerSeries.X)) =
        ∏ m ∈ Finset.range (k' + 1),
          (1 - PowerSeries.C (q ^ (d + m) - 1) * PowerSeries.X) := by
    let e : ℕ ↪ ℕ := addLeftEmbedding d
    have hIco : Finset.Ico d ((n - 1) + 1) = (Finset.range (k' + 1)).map e := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, e, addLeftEmbedding_apply]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨x - d, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [hIco, Finset.prod_map]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [e, addLeftEmbedding_apply, scalePS_linear, f_mul_sub q]
  rw [hprod_eq] at hscaled
  let P : PowerSeries ℤ :=
    ∏ m ∈ Finset.range (k' + 1), (1 - PowerSeries.C (q ^ (d + m) - 1) * PowerSeries.X)
  have hVP : Vps q d k' * P = 1 := Vps_prod q d k'
  have hUV : scalePS (q - 1) (pI q d * gM q (n - 1)) = Vps q d k' := by
    calc
      scalePS (q - 1) (pI q d * gM q (n - 1))
          = scalePS (q - 1) (pI q d * gM q (n - 1)) * 1 := (mul_one _).symm
      _ = scalePS (q - 1) (pI q d * gM q (n - 1)) * (P * Vps q d k') := by
          rw [mul_comm P (Vps q d k'), hVP]
      _ = (scalePS (q - 1) (pI q d * gM q (n - 1)) * P) * Vps q d k' := by
          rw [mul_assoc]
      _ = 1 * Vps q d k' := by rw [hscaled]
      _ = Vps q d k' := one_mul _
  have hcoeff := congrArg (PowerSeries.coeff d) hUV
  simp only [scalePS, Vps, PowerSeries.coeff_mk] at hcoeff
  rw [← T_eq_coeff q n k hk0 hkn] at hcoeff
  have hnum :
      vCoeff q d k' d =
        ∑ i ∈ Finset.range (n - k + 1),
          (-1 : ℤ) ^ i * qbinom q (n - 1 - i) (k - 1) * (Nat.choose (n - 1) i : ℤ) *
            q ^ ((n - k) * (n - k - i)) := by
    unfold vCoeff
    rw [← hd_def, ← hk'_def, ← hnm1]
  rw [hnum] at hcoeff
  have hden_ne : (q - 1) ^ (n - k) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hq)
  rw [← hcoeff, Int.mul_ediv_cancel_left _ hden_ne]

end OEIS_A355282_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a355282.main := by
  intro q hq
  exact ⟨OEIS_A355282_Proof.part1 q, OEIS_A355282_Proof.part2 q hq⟩
