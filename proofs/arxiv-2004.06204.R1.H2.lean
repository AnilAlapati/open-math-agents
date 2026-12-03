import OMAReductions.R_arxiv_2004_06204_R1

-- Step arxiv-2004.06204.R1.H2: hypothesis H2 of reduction arxiv-2004.06204.R1
-- Credit: @AnilAlapati
-- H2 := let E (j : ℕ) := ∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(j*(i+1)))   ∀ F : PowerSeries (ZMod 2), F * E 1 ^ 3 = E 3 →     mk (fun n => coeff (8*n+7) F) * E 1 ^ 3 = E 3 ^ 8

section Arxiv2004_H2
open PowerSeries Finset Filter Topology
open scoped PowerSeries.WithPiTopology Classical
private abbrev PS := PowerSeries (ZMod 2)
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by rcases zmod2_cases a with rfl | rfl <;> rfl
private lemma zmod2_sq (a : ZMod 2) : a * a = a := by rcases zmod2_cases a with rfl | rfl <;> rfl
private noncomputable def E (j : ℕ) : PS := ∏' i : ℕ, ((1 : PS) - X ^ (j * (i + 1)))
private lemma ps_add_self (f : PS) : f + f = 0 := by ext n; simp only [map_add]; exact zmod2_add_self _
private lemma ps_sub_eq_add (f g : PS) : f - g = f + g := by rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (ps_add_self g)]
private def ModEqN (n : ℕ) (f g : PS) : Prop := ∀ d ≤ n, coeff d f = coeff d g
private lemma modEqN_refl (n : ℕ) (f : PS) : ModEqN n f f := fun _ _ => rfl
private lemma modEqN_symm {n : ℕ} {f g : PS} (h : ModEqN n f g) : ModEqN n g f := fun d hd => (h d hd).symm
private lemma modEqN_trans {n : ℕ} {f g k : PS} (h1 : ModEqN n f g) (h2 : ModEqN n g k) : ModEqN n f k := fun d hd => (h1 d hd).trans (h2 d hd)
private lemma modEqN_mul {n : ℕ} {f₁ f₂ g₁ g₂ : PS} (h1 : ModEqN n f₁ f₂) (h2 : ModEqN n g₁ g₂) : ModEqN n (f₁ * g₁) (f₂ * g₂) := fun d hd => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]; exact sum_congr rfl fun x hx => by rw [HasAntidiagonal.mem_antidiagonal] at hx; rw [h1 x.1 (by omega), h2 x.2 (by omega)]
private lemma modEqN_cancel_left {n : ℕ} {u f g : PS} (hu : coeff 0 u = 1) (h : ModEqN n (u * f) (u * g)) : ModEqN n f g := fun d hd => by
  induction d using Nat.strong_induction_on with | h d ih =>
    have h0 := h d hd; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h0; have hmem : (0, d) ∈ antidiagonal d := HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem] at h0
    have hsum : ∑ x ∈ (antidiagonal d).erase (0, d), coeff x.1 u * coeff x.2 f = ∑ x ∈ (antidiagonal d).erase (0, d), coeff x.1 u * coeff x.2 g := sum_congr rfl fun x hx => by
      rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hx; rw [ih x.2 (by by_contra hge; exact hx.1 (Prod.ext (by omega) (by omega))) (by omega)]
    rw [hsum, hu, one_mul, one_mul] at h0; exact add_right_cancel h0
private lemma coeff_eq_trunc_of_one_add {f g : PS} {n : ℕ} (hg0 : coeff 0 g = 1) (hg : ∀ k, 1 ≤ k → k ≤ n → coeff k g = 0) (m : ℕ) (hm : m ≤ n) : coeff m (f * g) = coeff m f := by
  rw [PowerSeries.coeff_mul, sum_eq_single (m, 0)]
  · simp [hg0]
  · rintro ⟨a, b⟩ hab hne; rw [HasAntidiagonal.mem_antidiagonal] at hab; rw [hg b (Nat.pos_of_ne_zero fun h => hne (Prod.ext (by omega) h)) (by omega), mul_zero]
  · simp
private lemma prod_one_add_tail_coeff {ι : Type*} (u : ι → PS) (s : Finset ι) (n : ℕ) (hu : ∀ i ∈ s, coeff 0 (u i) = 1 ∧ ∀ k, 1 ≤ k → k ≤ n → coeff k (u i) = 0) :
    coeff 0 (∏ i ∈ s, u i) = 1 ∧ ∀ k, 1 ≤ k → k ≤ n → coeff k (∏ i ∈ s, u i) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun k hk _ => by simp only [prod_empty, coeff_one]; exact if_neg (by omega)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha]; have ha' := hu a (mem_insert_self _ _); have ih' := ih fun i hi => hu i (mem_insert_of_mem hi)
    exact ⟨by rw [coeff_eq_trunc_of_one_add ih'.1 ih'.2 0 (Nat.zero_le n), ha'.1], fun k hk1 hkn => by rw [coeff_eq_trunc_of_one_add ih'.1 ih'.2 k hkn, ha'.2 k hk1 hkn]⟩
private lemma coeff_tprod_one_sub_trunc {f : ℕ → ℕ} (hf : ∀ n, ∃ N, ∀ i ≥ N, n < f i) (hfpos : ∀ i, 0 < f i) (n N : ℕ) (hN : ∀ i ≥ N, n < f i) :
    coeff n (∏' i : ℕ, ((1 : PS) - X ^ f i)) = coeff n (∏ i ∈ range N, ((1 : PS) - X ^ f i)) := by
  have hm : Multipliable (fun i : ℕ => (1 : PS) - X ^ f i) := by
    simp_rw [sub_eq_add_neg]; apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => ?_; obtain ⟨M, hM⟩ := hf m; exact eventually_atTop.mpr ⟨M, fun i hi => by rw [PowerSeries.order_neg, PowerSeries.order_X_pow]; norm_cast; exact hM i hi⟩
  have hLim := (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) n).continuousAt.tendsto.comp hm.hasProd
  have hConst : ∀ᶠ s : Finset ℕ in atTop, coeff n (∏ i ∈ s, ((1 : PS) - X ^ f i)) = coeff n (∏ i ∈ range N, ((1 : PS) - X ^ f i)) := by
    refine eventually_atTop.mpr ⟨range N, fun s hs => ?_⟩; rw [← union_sdiff_of_subset hs, prod_union disjoint_sdiff_self_right]
    have ht := prod_one_add_tail_coeff (fun i => (1 : PS) - X ^ f i) (s \ range N) n fun i hi => by
      have hfi : n < f i := hN i (by have := (mem_sdiff.mp hi).2; simpa [mem_range] using this)
      exact ⟨by simp [(hfpos i).ne'], fun k hk1 hkn => by simp [show k ≠ f i from (lt_of_le_of_lt hkn hfi).ne, show k ≠ 0 by omega]⟩
    exact coeff_eq_trunc_of_one_add ht.1 ht.2 n le_rfl
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hConst.mono fun _ h => h.symm))
private lemma modEqN_E_trunc (j : ℕ) (hj : 1 ≤ j) (n N : ℕ) (hn : n < j * (N + 1)) : ModEqN n (E j) (∏ i ∈ range N, ((1 : PS) - X ^ (j * (i + 1)))) := fun d hd =>
  coeff_tprod_one_sub_trunc (f := fun i => j * (i + 1)) (fun m => ⟨m, fun i hi => Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hi) (Nat.le_mul_of_pos_left (i + 1) hj)⟩)
    (fun i => Nat.mul_pos hj (Nat.succ_pos i)) d N fun _i hi => lt_of_lt_of_le (lt_of_le_of_lt hd hn) (Nat.mul_le_mul_left j (Nat.add_le_add_right hi 1))
private lemma coeff_zero_E (j : ℕ) (hj : 1 ≤ j) : coeff 0 (E j) = 1 := by rw [modEqN_E_trunc j hj 0 0 (Nat.mul_pos hj (by decide)) 0 le_rfl]; simp
private lemma E_mul_cancel {j : ℕ} (hj : 1 ≤ j) {a b : PS} (h : a * E j = b * E j) : a = b :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [← coeff_zero_eq_constantCoeff, coeff_zero_E j hj]; exact isUnit_one)).mul_right_cancel h

private noncomputable def expandK (m : ℕ) (f : PS) : PS := mk (fun k => if k % m = 0 then coeff (k / m) f else 0)
private lemma coeff_expandK (m : ℕ) (f : PS) (k : ℕ) : coeff k (expandK m f) = if k % m = 0 then coeff (k / m) f else 0 := by simp [expandK]
private lemma expandK_one (m : ℕ) (_hm : 0 < m) : expandK m 1 = 1 := by
  ext k; simp only [coeff_expandK, coeff_one]; by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [if_neg hk0]; by_cases hkm : k % m = 0
    · rw [if_pos hkm, if_neg (fun h0 => hk0 (by rw [← Nat.div_add_mod k m, h0, hkm, mul_zero, add_zero]))]
    · rw [if_neg hkm]
private lemma expandK_add (m : ℕ) (f g : PS) : expandK m (f + g) = expandK m f + expandK m g := by ext k; simp only [coeff_expandK, map_add]; split_ifs <;> simp
private lemma expandK_sub (m : ℕ) (f g : PS) : expandK m (f - g) = expandK m f - expandK m g := by rw [ps_sub_eq_add, ps_sub_eq_add, expandK_add]
private lemma expandK_X_pow (m : ℕ) (hm : 0 < m) (n : ℕ) : expandK m (X ^ n) = X ^ (m * n) := by
  ext k; simp only [coeff_expandK, PowerSeries.coeff_X_pow]; by_cases hk : k = m * n
  · subst hk; simp [Nat.mul_mod_right, Nat.mul_div_cancel_left n hm]
  · rw [if_neg hk]; by_cases hkm : k % m = 0
    · rw [if_pos hkm, if_neg (fun h0 => hk (by rw [← Nat.div_add_mod k m, h0, hkm, add_zero]))]
    · rw [if_neg hkm]
private lemma expandK_mul (m : ℕ) (hm : 0 < m) (f g : PS) : expandK m (f * g) = expandK m f * expandK m g := by
  ext k; rw [coeff_expandK, PowerSeries.coeff_mul, PowerSeries.coeff_mul]; by_cases hk : k % m = 0
  · rw [if_pos hk]; symm; rw [← sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 % m = 0 ∧ x.2 % m = 0)]
    · refine sum_bij' (fun y _ => (y.1 / m, y.2 / m)) (fun x _ => (m * x.1, m * x.2)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at h; rw [HasAntidiagonal.mem_antidiagonal]
        obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero h.2.1; obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero h.2.2
        have hdiv := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk); rw [Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hm]; exact Nat.mul_left_cancel hm (by rw [mul_add, h.1, hdiv])
      · rintro ⟨a, b⟩ h; rw [HasAntidiagonal.mem_antidiagonal] at h; rw [mem_filter, HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, h, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)], Nat.mul_mod_right m a, Nat.mul_mod_right m b⟩
      · rintro ⟨a, b⟩ h; rw [mem_filter] at h; exact Prod.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.1)) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2))
      · rintro ⟨a, b⟩ _; exact Prod.ext (Nat.mul_div_cancel_left a hm) (Nat.mul_div_cancel_left b hm)
      · rintro ⟨a, b⟩ h; rw [mem_filter] at h; simp [coeff_expandK, h.2.1, h.2.2]
    · rintro ⟨a, b⟩ _ hne; simp only [coeff_expandK] at hne; by_cases ha : a % m = 0 <;> by_cases hb : b % m = 0 <;> simp_all
  · rw [if_neg hk]; symm; apply sum_eq_zero; rintro ⟨a, b⟩ hab; rw [HasAntidiagonal.mem_antidiagonal] at hab; simp only [coeff_expandK]
    by_cases ha : a % m = 0
    · obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
      have hb : b % m ≠ 0 := fun hbm => by obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero hbm; exact hk (by rw [← hab, ← mul_add]; exact Nat.mul_mod_right m (u + v))
      rw [if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]
private lemma expandK_pow (m : ℕ) (hm : 0 < m) (f : PS) (n : ℕ) : expandK m (f ^ n) = (expandK m f) ^ n := by
  induction n with
  | zero => simp [expandK_one m hm]
  | succ n ih => rw [pow_succ, expandK_mul m hm, ih, pow_succ]
private lemma sq_eq_expand2 (f : PS) : f ^ 2 = expandK 2 f := by
  rw [sq]; ext k; rw [PowerSeries.coeff_mul, coeff_expandK]; by_cases hk : k % 2 = 0
  · rw [if_pos hk, ← add_sum_erase _ _ (HasAntidiagonal.mem_antidiagonal.mpr (by omega) : (k / 2, k / 2) ∈ antidiagonal k)]
    rw [sum_involution (fun x _ => (x.2, x.1)) (fun _ _ => by rw [mul_comm]; exact zmod2_add_self _)
      (fun ⟨a, b⟩ h _ heq => (mem_erase.mp h).1 (Prod.ext (by have := congr_arg Prod.fst heq; have := HasAntidiagonal.mem_antidiagonal.mp (mem_erase.mp h).2; omega)
        (by have := congr_arg Prod.fst heq; have := HasAntidiagonal.mem_antidiagonal.mp (mem_erase.mp h).2; omega)))
      (fun ⟨a, b⟩ h => by rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at h ⊢; exact ⟨fun he => h.1 (Prod.ext (congr_arg Prod.snd he) (congr_arg Prod.fst he)), by omega⟩)
      (fun _ _ => rfl), add_zero]; exact zmod2_sq _
  · rw [if_neg hk]; exact sum_involution (fun x _ => (x.2, x.1)) (fun _ _ => by rw [mul_comm]; exact zmod2_add_self _)
      (fun ⟨a, b⟩ h _ heq => by rw [HasAntidiagonal.mem_antidiagonal] at h; have := congr_arg Prod.snd heq; omega)
      (fun ⟨a, b⟩ h => by rw [HasAntidiagonal.mem_antidiagonal] at h ⊢; omega) (fun _ _ => rfl)
private lemma E_eq_expandK (m : ℕ) (hm : 0 < m) : E m = expandK m (E 1) := by
  ext n; have hprod : ∀ M : ℕ, ∏ i ∈ range M, ((1 : PS) - X ^ (m * (i + 1))) = expandK m (∏ i ∈ range M, ((1 : PS) - X ^ (1 * (i + 1)))) := by
    intro M; induction M with
    | zero => simp [expandK_one m hm]
    | succ M ih => rw [prod_range_succ, prod_range_succ, ih, expandK_mul m hm, expandK_sub, expandK_one m hm, expandK_X_pow m hm, one_mul]
  rw [modEqN_E_trunc m hm n n (by nlinarith) n le_rfl, hprod n, coeff_expandK, coeff_expandK]; split_ifs
  · exact (modEqN_E_trunc 1 (by decide) (n / m) n (by rw [one_mul]; exact Nat.lt_succ_of_le (Nat.div_le_self n m)) (n / m) le_rfl).symm
  · rfl
private lemma expand2_expandK (k : ℕ) (_hk : 0 < k) (f : PS) : expandK 2 (expandK k f) = expandK (2 * k) f := by
  ext n; simp only [coeff_expandK]
  have heqv : n % (2 * k) = 0 ↔ n % 2 = 0 ∧ (n / 2) % k = 0 := ⟨
    fun h => by obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h; exact ⟨by rw [mul_assoc]; exact Nat.mul_mod_right 2 _, by rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]; exact Nat.mul_mod_right k c⟩,
    fun ⟨h2, hk'⟩ => by obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero h2; rw [Nat.mul_div_cancel_left _ (by decide)] at hk'; obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hk'; rw [← mul_assoc]; exact Nat.mul_mod_right (2 * k) b⟩
  by_cases h2 : n % 2 = 0
  · rw [if_pos h2]; by_cases hk' : (n / 2) % k = 0
    · rw [if_pos hk', if_pos (heqv.mpr ⟨h2, hk'⟩), Nat.div_div_eq_div_mul]
    · rw [if_neg hk', if_neg fun h => hk' (heqv.mp h).2]
  · rw [if_neg h2, if_neg fun h => h2 (heqv.mp h).1]
private lemma E_pow2 (k : ℕ) (hk : 0 < k) : E (2 * k) = E k ^ 2 := by rw [E_eq_expandK (2 * k) (Nat.mul_pos (by decide) hk), E_eq_expandK k hk, ← expand2_expandK k hk, ← sq_eq_expand2]

private noncomputable def oddPart (f : PS) : PS := mk (fun n => coeff (2 * n + 1) f)
private lemma coeff_oddPart (f : PS) (n : ℕ) : coeff n (oddPart f) = coeff (2 * n + 1) f := by simp [oddPart]
private lemma oddPart_mul_sq (g h : PS) : oddPart (g ^ 2 * h) = g * oddPart h := by
  ext n; rw [coeff_oddPart, PowerSeries.coeff_mul, PowerSeries.coeff_mul, sq_eq_expand2, ← sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 % 2 = 0)]
  · refine sum_bij' (fun y _ => (y.1 / 2, y.2 / 2)) (fun x _ => (2 * x.1, 2 * x.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hy; rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hy; rw [HasAntidiagonal.mem_antidiagonal]; omega
    · rintro ⟨a, b⟩ hx; rw [HasAntidiagonal.mem_antidiagonal] at hx; rw [mem_filter, HasAntidiagonal.mem_antidiagonal]; omega
    · rintro ⟨a, b⟩ hy; rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hy; exact Prod.ext (by omega) (by omega)
    · rintro ⟨a, b⟩ _; exact Prod.ext (by omega) (by omega)
    · rintro ⟨a, b⟩ hy; rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hy; simp only [coeff_expandK, hy.2, ↓reduceIte, coeff_oddPart]; exact congr_arg (fun t => coeff (a / 2) g * coeff t h) (by omega)
  · rintro ⟨a, b⟩ _ hne; simp only [coeff_expandK] at hne; by_cases ha : a % 2 = 0 <;> simp_all
private lemma oddPart_sq_add_X_mul_sq (a b : PS) : oddPart (a ^ 2 + X * b ^ 2) = b := by
  ext n; rw [coeff_oddPart, map_add, sq_eq_expand2 a, sq_eq_expand2 b, ← pow_one (X : PS), PowerSeries.coeff_X_pow_mul', if_pos (by omega), coeff_expandK, coeff_expandK, if_neg (by omega), if_pos (by omega), zero_add, show (2 * n + 1 - 1) / 2 = n by omega]
private lemma oddPart_oddPart_oddPart (F : PS) : oddPart (oddPart (oddPart F)) = mk (fun n => coeff (8 * n + 7) F) := by ext n; simp only [coeff_oddPart, coeff_mk]; exact congr_arg (fun t => coeff t F) (by omega)

/-! ### Jacobi's 3-power identity mod 2 (E 1 ^ 3 = tri) -/
private noncomputable def tri : PS := mk (fun n => if ∃ r : ℕ, r * (r + 1) / 2 = n then 1 else 0)
private lemma coeff_tri (n : ℕ) : coeff n tri = if ∃ r : ℕ, r * (r + 1) / 2 = n then 1 else 0 := by simp [tri]
private noncomputable def facQ (k : ℕ) : Polynomial PS := (Polynomial.X + Polynomial.C (X ^ (4 * k + 2))) * (1 + Polynomial.C (X ^ (4 * k + 2)) * Polynomial.X)
private noncomputable def QPoly (N : ℕ) : Polynomial PS := ∏ k ∈ range N, facQ k
private def IsPalin (d : ℕ) (P : Polynomial PS) : Prop := P.natDegree ≤ d ∧ ∀ j ≤ d, P.coeff (d - j) = P.coeff j

private lemma isPalin_mul {d₁ d₂ : ℕ} {P Q : Polynomial PS} (hP : IsPalin d₁ P) (hQ : IsPalin d₂ Q) : IsPalin (d₁ + d₂) (P * Q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun j hj => ?_⟩
  have hcoeff : ∀ k : ℕ, (P * Q).coeff k = ∑ x ∈ (range (d₁ + 1) ×ˢ range (d₂ + 1)).filter (fun x => x.1 + x.2 = k), P.coeff x.1 * Q.coeff x.2 := fun k => by
    rw [Polynomial.coeff_mul, ← sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂)]
    · congr 1; ext ⟨a, b⟩; simp [HasAntidiagonal.mem_antidiagonal, mem_filter, mem_product, mem_range]; tauto
    · rintro ⟨a, b⟩ _ hne; by_contra hle; rw [not_and_or] at hle; rcases hle with ha | hb
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 (lt_of_not_ge ha))] at hne
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ.1 (lt_of_not_ge hb))] at hne
  rw [hcoeff (d₁ + d₂ - j), hcoeff j]
  refine sum_bij (fun x _ => (d₁ - x.1, d₂ - x.2)) (fun ⟨a, b⟩ hx => by simp only [mem_filter, mem_product, mem_range] at hx ⊢; omega)
    (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq => by simp only [mem_filter, mem_product, mem_range] at h1 h2; simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
    (fun ⟨a, b⟩ hx => by simp only [mem_filter, mem_product, mem_range] at hx; exact ⟨(d₁ - a, d₂ - b), by simp only [mem_filter, mem_product, mem_range]; omega, Prod.ext (by omega) (by omega)⟩)
    (fun ⟨a, b⟩ hx => by simp only [mem_filter, mem_product, mem_range] at hx; rw [hP.2 a (by omega), hQ.2 b (by omega)])
private lemma isPalin_facQ (k : ℕ) : IsPalin 2 (facQ k) := by
  set a : PS := X ^ (4 * k + 2)
  have heq : facQ k = Polynomial.C a + Polynomial.C (1 + a ^ 2) * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2 := by
    dsimp [facQ]; calc (Polynomial.X + Polynomial.C a) * (1 + Polynomial.C a * Polynomial.X) = Polynomial.C a + (1 + Polynomial.C a ^ 2) * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2 := by ring
      _ = _ := by rw [← map_pow Polynomial.C, ← map_one Polynomial.C, ← map_add]
  rw [heq]; refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; split_ifs <;> first | omega | simp, fun j hj => ?_⟩
  rcases j with _ | _ | _ | j <;> first
    | omega
    | (simp only [Nat.sub_zero, Nat.sub_self, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; simp)
    | simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
private lemma isPalin_QPoly (N : ℕ) : IsPalin (2 * N) (QPoly N) := by
  induction N with
  | zero => exact ⟨by simp [QPoly], fun j hj => by rw [show j = 0 by omega]⟩
  | succ N ih => rw [QPoly, prod_range_succ]; exact isPalin_mul ih (isPalin_facQ N)
private lemma QPoly_coeff_mid (N : ℕ) : (QPoly N).coeff N = ∏ k ∈ range N, ((1 : PS) + X ^ (8 * k + 4)) := by
  have heval : (QPoly N).eval 1 = ∏ k ∈ range N, ((1 : PS) + X ^ (8 * k + 4)) := by
    rw [QPoly, Polynomial.eval_prod]; refine prod_congr rfl fun k _ => ?_
    simp only [facQ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    rw [show (1 + X ^ (4 * k + 2)) * (1 + X ^ (4 * k + 2) * 1) = ((1 : PS) + X ^ (4 * k + 2)) ^ 2 by ring, sq_eq_expand2, expandK_add, expandK_one 2 (by decide), expandK_X_pow 2 (by decide)]
    congr 2; omega
  rw [← heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (isPalin_QPoly N).1)]
  simp only [one_pow, mul_one, show (2 * N).succ = N + (1 + N) by omega, sum_range_add, sum_range_one]
  have hpair : ∑ x ∈ range N, (QPoly N).coeff (N + (1 + x)) = ∑ j ∈ range N, (QPoly N).coeff j := by
    rw [← sum_range_reflect (fun x => (QPoly N).coeff (N + (1 + x))) N]
    exact sum_congr rfl fun j hj => by rw [mem_range] at hj; rw [show N + (1 + (N - 1 - j)) = 2 * N - j by omega]; exact (isPalin_QPoly N).2 j (by omega)
  rw [hpair, add_zero]
  have hcancel : ∀ a b : PS, a + (b + a) = b := fun a b => by rw [add_comm b a, ← add_assoc, ps_add_self, zero_add]
  exact (hcancel _ _).symm
private lemma coeff_comp_C_mul_X (P : Polynomial PS) (a : PS) (d : ℕ) : (P.comp (Polynomial.C a * Polynomial.X)).coeff d = a ^ d * P.coeff d := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h <;> first | (subst h; ring) | simp
private lemma facQ_comp (k : ℕ) : (facQ k).comp (Polynomial.C (X ^ 4) * Polynomial.X) =
    (if k = 0 then Polynomial.C (X ^ 2) * (1 + Polynomial.C (X ^ 2) * Polynomial.X) else Polynomial.C (X ^ 4) * (Polynomial.X + Polynomial.C (X ^ (4 * (k - 1) + 2)))) * (1 + Polynomial.C (X ^ (4 * (k + 1) + 2)) * Polynomial.X) := by
  rw [facQ]; simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]; rcases k with _ | k
  · simp only [↓reduceIte, mul_zero, zero_add]
    rw [show Polynomial.C (X ^ 4 : PS) * Polynomial.X + Polynomial.C (X ^ 2) = Polynomial.C (X ^ 2) * (1 + Polynomial.C (X ^ 2) * Polynomial.X) by rw [show (X ^ 4 : PS) = X ^ 2 * X ^ 2 by ring, Polynomial.C_mul]; ring,
      show 1 + Polynomial.C (X ^ 2 : PS) * (Polynomial.C (X ^ 4) * Polynomial.X) = 1 + Polynomial.C (X ^ 6) * Polynomial.X by rw [← mul_assoc, ← Polynomial.C_mul, show (X ^ 2 : PS) * X ^ 4 = X ^ 6 by ring]]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show Polynomial.C (X ^ 4 : PS) * Polynomial.X + Polynomial.C (X ^ (4 * (k + 1) + 2)) = Polynomial.C (X ^ 4) * (Polynomial.X + Polynomial.C (X ^ (4 * k + 2))) by rw [show (X ^ (4 * (k + 1) + 2) : PS) = X ^ 4 * X ^ (4 * k + 2) by rw [← pow_add]; congr 1; omega, Polynomial.C_mul]; ring,
      show 1 + Polynomial.C (X ^ (4 * (k + 1) + 2) : PS) * (Polynomial.C (X ^ 4) * Polynomial.X) = 1 + Polynomial.C (X ^ (4 * (k + 1 + 1) + 2)) * Polynomial.X by rw [← mul_assoc, ← Polynomial.C_mul, ← pow_add, show 4 * (k + 1) + 2 + 4 = 4 * (k + 1 + 1) + 2 by omega]]
private lemma QPoly_func_eq (N : ℕ) (hN : 1 ≤ N) :
    (QPoly N).comp (Polynomial.C (X ^ 4) * Polynomial.X) * (Polynomial.X + Polynomial.C (X ^ (4 * N - 2))) = Polynomial.C (X ^ (4 * N - 2)) * (1 + Polynomial.C (X ^ (4 * N + 2)) * Polynomial.X) * QPoly N := by
  have hcomp : (QPoly N).comp (Polynomial.C (X ^ 4) * Polynomial.X) =
      (∏ k ∈ range N, if k = 0 then Polynomial.C (X ^ 2) * (1 + Polynomial.C (X ^ 2) * Polynomial.X) else Polynomial.C (X ^ 4) * (Polynomial.X + Polynomial.C (X ^ (4 * (k - 1) + 2)))) * (∏ k ∈ range N, (1 + Polynomial.C (X ^ (4 * (k + 1) + 2)) * Polynomial.X)) := by
    rw [QPoly, Polynomial.prod_comp, ← prod_mul_distrib]; exact prod_congr rfl fun k _ => facQ_comp k
  rw [hcomp]; obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN; rw [prod_range_succ' _ M, prod_range_succ _ M]; simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
  have hconst : ∏ k ∈ range M, (Polynomial.C (X ^ 4 : PS) * (Polynomial.X + Polynomial.C (X ^ (4 * k + 2)))) = Polynomial.C (X ^ (4 * M)) * ∏ k ∈ range M, (Polynomial.X + Polynomial.C (X ^ (4 * k + 2))) := by rw [prod_mul_distrib, prod_const, card_range, ← Polynomial.C_pow, ← pow_mul]
  have hQ : QPoly (M + 1) = (∏ k ∈ range (M + 1), (Polynomial.X + Polynomial.C (X ^ (4 * k + 2)))) * (∏ k ∈ range (M + 1), (1 + Polynomial.C (X ^ (4 * k + 2)) * Polynomial.X)) := by rw [QPoly, ← prod_mul_distrib]; rfl
  rw [hconst, hQ, prod_range_succ _ M, prod_range_succ' _ M]
  have ha : (∏ k ∈ range M, (1 + Polynomial.C (X ^ (4 * (k + 1) + 2) : PS) * Polynomial.X)) = ∏ k ∈ range M, (1 + Polynomial.C (X ^ (4 * k + 6) : PS) * Polynomial.X) := prod_congr rfl fun k _ => by rw [show 4 * (k + 1) + 2 = 4 * k + 6 by omega]
  have hc2 : Polynomial.C (X ^ (4 * M + 2) : PS) = Polynomial.C (X ^ 2) * Polynomial.C (X ^ (4 * M)) := by rw [← Polynomial.C_mul, ← pow_add, add_comm]
  rw [ha, show 4 * (M + 1) - 2 = 4 * M + 2 by omega, show 4 * (M + 1) + 2 = 4 * M + 6 by omega, hc2]; ring
private lemma QPoly_rec (N m : ℕ) (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((1 : PS) + X ^ (4 * N + 4 * m)) * (QPoly N).coeff (N + m) = X ^ (4 * m - 2) * ((1 : PS) + X ^ (4 * N - 4 * m + 4)) * (QPoly N).coeff (N + m - 1) := by
  have hfeq := congr_arg (fun P : Polynomial PS => P.coeff (N + m)) (QPoly_func_eq N hN)
  have hL : ((QPoly N).comp (Polynomial.C (X ^ 4) * Polynomial.X) * (Polynomial.X + Polynomial.C (X ^ (4 * N - 2)))).coeff (N + m) =
      X ^ (4 * N - 2) * (X ^ (4 * N + 4 * m) * (QPoly N).coeff (N + m) + X ^ (4 * m - 2) * (QPoly N).coeff (N + m - 1)) := by
    rw [mul_add, Polynomial.coeff_add, mul_comm _ (Polynomial.C _), Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
    (conv_lhs => arg 1; rw [show N + m = (N + m - 1) + 1 by omega, Polynomial.coeff_mul_X, coeff_comp_C_mul_X])
    rw [show (X ^ 4 : PS) ^ (N + m - 1) = X ^ (4 * N - 2) * X ^ (4 * m - 2) by rw [← pow_mul, ← pow_add]; congr 1; omega, show (X ^ 4 : PS) ^ (N + m) = X ^ (4 * N + 4 * m) by rw [← pow_mul]; congr 1; ring]; ring
  have hR : (Polynomial.C (X ^ (4 * N - 2)) * (1 + Polynomial.C (X ^ (4 * N + 2)) * Polynomial.X) * QPoly N).coeff (N + m) =
      X ^ (4 * N - 2) * ((QPoly N).coeff (N + m) + X ^ (4 * m - 2) * X ^ (4 * N - 4 * m + 4) * (QPoly N).coeff (N + m - 1)) := by
    rw [show Polynomial.C (X ^ (4 * N - 2)) * (1 + Polynomial.C (X ^ (4 * N + 2)) * Polynomial.X) * QPoly N = Polynomial.C (X ^ (4 * N - 2)) * (QPoly N + Polynomial.C (X ^ (4 * N + 2)) * (QPoly N * Polynomial.X)) by ring, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    (conv_lhs => arg 2; arg 2; arg 2; rw [show N + m = (N + m - 1) + 1 by omega, Polynomial.coeff_mul_X])
    rw [show (X ^ (4 * N + 2) : PS) = X ^ (4 * m - 2) * X ^ (4 * N - 4 * m + 4) by rw [← pow_add]; congr 1; omega]
  rw [hL, hR] at hfeq
  have hpow : X ^ (4 * N + 4 * m) * (QPoly N).coeff (N + m) + X ^ (4 * m - 2) * (QPoly N).coeff (N + m - 1) = (QPoly N).coeff (N + m) + X ^ (4 * m - 2) * X ^ (4 * N - 4 * m + 4) * (QPoly N).coeff (N + m - 1) := by
    ext d; have hc := congr_arg (fun z : PS => coeff (d + (4 * N - 2)) z) hfeq; rwa [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul] at hc
  have hps : ∀ a b c d : PS, a + b = c + d → c + a = b + d := fun a b c d h => by
    calc c + a = a + b + b + c := by rw [add_assoc a b b, ps_add_self, add_zero, add_comm]
      _ = c + d + b + c := congr_arg (fun z => z + b + c) h
      _ = (c + c) + (b + d) := by ring
      _ = b + d := by rw [ps_add_self, zero_add]
  calc ((1 : PS) + X ^ (4 * N + 4 * m)) * (QPoly N).coeff (N + m) = (QPoly N).coeff (N + m) + X ^ (4 * N + 4 * m) * (QPoly N).coeff (N + m) := by ring
    _ = _ := by rw [hps _ _ _ _ hpow]; ring
private lemma QPoly_coeff_modEqN (N : ℕ) (hN : 1 ≤ N) : ∀ m ≤ N, ModEqN (4 * N + 1) ((QPoly N).coeff (N + m)) (X ^ (2 * m ^ 2) * (QPoly N).coeff N) := fun m hmN => by
  induction m with
  | zero => simp [modEqN_refl]
  | succ m ih =>
    have hrec := QPoly_rec N (m + 1) hN (by omega) hmN; rw [show N + (m + 1) - 1 = N + m by omega] at hrec
    have hm1 : ModEqN (4 * N + 1) (((1 : PS) + X ^ (4 * N + 4 * (m + 1))) * (QPoly N).coeff (N + (m + 1))) ((QPoly N).coeff (N + (m + 1))) := fun d hd => by
      rw [add_mul, one_mul, map_add]; (conv_lhs => arg 2; rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]); rw [add_zero]
    have hm2 : ModEqN (4 * N + 1) (X ^ (4 * (m + 1) - 2) * ((1 : PS) + X ^ (4 * N - 4 * (m + 1) + 4)) * (QPoly N).coeff (N + m)) (X ^ (4 * (m + 1) - 2) * (QPoly N).coeff (N + m)) := fun d hd => by
      have hexp : X ^ (4 * (m + 1) - 2) * ((1 : PS) + X ^ (4 * N - 4 * (m + 1) + 4)) * (QPoly N).coeff (N + m) = X ^ (4 * (m + 1) - 2) * (QPoly N).coeff (N + m) + X ^ (4 * N + 2) * (QPoly N).coeff (N + m) := by
        have hx : X ^ (4 * (m + 1) - 2) * X ^ (4 * N - 4 * (m + 1) + 4) = (X ^ (4 * N + 2) : PS) := by rw [← pow_add]; congr 1; omega
        calc _ = X ^ (4 * (m + 1) - 2) * (QPoly N).coeff (N + m) + (X ^ (4 * (m + 1) - 2) * X ^ (4 * N - 4 * (m + 1) + 4)) * (QPoly N).coeff (N + m) := by ring
          _ = _ := by rw [hx]
      rw [hexp, map_add]; (conv_lhs => arg 2; rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]); rw [add_zero]
    have hmul : ModEqN (4 * N + 1) (X ^ (4 * (m + 1) - 2) * (QPoly N).coeff (N + m)) (X ^ (2 * (m + 1) ^ 2) * (QPoly N).coeff N) := by
      have hx : X ^ (4 * (m + 1) - 2) * (X ^ (2 * m ^ 2) * (QPoly N).coeff N) = X ^ (2 * (m + 1) ^ 2) * (QPoly N).coeff N := by rw [← mul_assoc, ← pow_add]; congr 2; zify [show 2 ≤ 4 * (m + 1) by omega]; ring
      rw [← hx]; exact modEqN_mul (modEqN_refl _ _) (ih (by omega))
    exact modEqN_trans (modEqN_symm hm1) (by rw [hrec]; exact modEqN_trans hm2 hmul)
private lemma QPoly_eval_X (N : ℕ) : (QPoly N).eval X = X ^ N * ∏ j ∈ range (2 * N), ((1 : PS) + X ^ (2 * j + 1)) := by
  have h1 : (QPoly N).eval X = (∏ k ∈ range N, (X + X ^ (4 * k + 2))) * (∏ k ∈ range N, ((1 : PS) + X ^ (4 * k + 3))) := by
    rw [QPoly, Polynomial.eval_prod, ← prod_mul_distrib]; refine prod_congr rfl fun k _ => ?_
    simp only [facQ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]; rw [← pow_succ]
  have h2 : ∏ k ∈ range N, (X + X ^ (4 * k + 2)) = X ^ N * ∏ k ∈ range N, ((1 : PS) + X ^ (4 * k + 1)) := by
    have hf : ∀ k, (X + X ^ (4 * k + 2) : PS) = X * (1 + X ^ (4 * k + 1)) := fun k => by rw [show (X ^ (4 * k + 2) : PS) = X * X ^ (4 * k + 1) by rw [← pow_succ']]; ring
    simp_rw [hf, prod_mul_distrib, prod_const, card_range]
  have h3 : ∀ M : ℕ, (∏ k ∈ range M, ((1 : PS) + X ^ (4 * k + 1))) * (∏ k ∈ range M, ((1 : PS) + X ^ (4 * k + 3))) = ∏ j ∈ range (2 * M), ((1 : PS) + X ^ (2 * j + 1)) := by
    intro M; induction M with
    | zero => simp
    | succ M ih => rw [prod_range_succ, prod_range_succ, show 2 * (M + 1) = (2 * M + 1) + 1 by omega, prod_range_succ, prod_range_succ, ← ih, show 4 * M + 1 = 2 * (2 * M) + 1 by omega, show 4 * M + 3 = 2 * (2 * M + 1) + 1 by omega]; ring
  rw [h1, h2, mul_assoc, h3 N]
private lemma Tpoly_sum_eq (M : ℕ) :
    (1 : PS) + ∑ m ∈ range M, (X ^ (2 * (m + 1) ^ 2 + (m + 1)) : PS) + ∑ m ∈ range M, (X ^ (2 * (m + 1) ^ 2 - (m + 1)) : PS) = ∑ r ∈ range (2 * M + 1), (X ^ (r * (r + 1) / 2) : PS) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ← ih]
    obtain ⟨u, hu⟩ := Nat.even_mul_succ_self (2 * M + 1); obtain ⟨v, hv⟩ := Nat.even_mul_succ_self (2 * M + 2)
    have hle : M + 1 ≤ 2 * (M + 1) ^ 2 := by nlinarith
    have hu2 : 2 * u = (2 * M + 1) * (2 * M + 2) := by linarith [hu]
    have hv2 : 2 * v = (2 * M + 2) * (2 * M + 3) := by linarith [hv]
    have hp1 : (2 * M + 1) * (2 * M + 2) = 2 * (2 * (M + 1) ^ 2 - (M + 1)) := by zify [hle]; ring
    have hp2 : (2 * M + 2) * (2 * M + 3) = 2 * (2 * (M + 1) ^ 2 + (M + 1)) := by ring
    rw [show 2 * (M + 1) ^ 2 - (M + 1) = (2 * M + 1) * ((2 * M + 1) + 1) / 2 by omega, show 2 * (M + 1) ^ 2 + (M + 1) = (2 * M + 2) * ((2 * M + 2) + 1) / 2 by omega]; ring
private lemma tri_inj_div {a b : ℕ} (h : a * (a + 1) / 2 = b * (b + 1) / 2) : a = b := by
  obtain ⟨u, hu⟩ := Nat.even_mul_succ_self a; obtain ⟨v, hv⟩ := Nat.even_mul_succ_self b; have : a * (a + 1) = b * (b + 1) := by omega
  nlinarith
private lemma odd_tri_prod_modEqN (n : ℕ) : ModEqN n (∏ j ∈ range (2 * (n + 1)), ((1 : PS) + X ^ (2 * j + 1))) ((QPoly (n + 1)).coeff (n + 1) * tri) := by
  set N := n + 1; intro d hd; have hQ := congr_arg (fun a : PS => coeff (d + N) a) (QPoly_eval_X N)
  rw [PowerSeries.coeff_X_pow_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (isPalin_QPoly N).1)] at hQ; simp only [map_sum] at hQ
  have hsplit : ∑ j ∈ range (2 * N).succ, coeff (d + N) ((QPoly N).coeff j * X ^ j) = coeff d ((QPoly N).coeff N) +
      ∑ m ∈ range N, coeff (d + N) ((QPoly N).coeff (N + (m + 1)) * X ^ (N + (m + 1))) + ∑ m ∈ range N, coeff (d + N) ((QPoly N).coeff (N - (m + 1)) * X ^ (N - (m + 1))) := by
    rw [show (2 * N).succ = N + (1 + N) by omega, sum_range_add (fun j => coeff (d + N) ((QPoly N).coeff j * X ^ j)) N (1 + N),
      sum_range_add (fun x => coeff (d + N) ((QPoly N).coeff (N + x) * X ^ (N + x))) 1 N, sum_range_one]
    have h3 : ∑ x ∈ range N, coeff (d + N) ((QPoly N).coeff (N + (1 + x)) * X ^ (N + (1 + x))) = ∑ m ∈ range N, coeff (d + N) ((QPoly N).coeff (N + (m + 1)) * X ^ (N + (m + 1))) := sum_congr rfl fun m _ => by rw [add_comm 1 m]
    have href : ∑ j ∈ range N, coeff (d + N) ((QPoly N).coeff j * X ^ j) = ∑ m ∈ range N, coeff (d + N) ((QPoly N).coeff (N - (m + 1)) * X ^ (N - (m + 1))) := by
      rw [← sum_range_reflect (fun j => coeff (d + N) ((QPoly N).coeff j * X ^ j)) N]; exact sum_congr rfl fun m hm => by rw [mem_range] at hm; rw [show N - 1 - m = N - (m + 1) by omega]
    have hmid : coeff (d + N) ((QPoly N).coeff (N + 0) * X ^ (N + 0)) = coeff d ((QPoly N).coeff N) := by rw [add_zero, mul_comm, PowerSeries.coeff_X_pow_mul]
    rw [href, hmid, h3]; abel
  have hpos : ∀ m ∈ range N, coeff (d + N) ((QPoly N).coeff (N + (m + 1)) * X ^ (N + (m + 1))) = coeff d (X ^ (2 * (m + 1) ^ 2 + (m + 1)) * (QPoly N).coeff N) := fun m hm => by
    rw [mem_range] at hm; rw [mul_comm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']; have hsub : d + N - (N + (m + 1)) = d - (m + 1) := by omega
    split_ifs with h1 h2 h3
    · rw [hsub, QPoly_coeff_modEqN N (by omega) (m + 1) (by omega) (d - (m + 1)) (by omega), PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.sub_sub, add_comm]
    · rw [hsub, QPoly_coeff_modEqN N (by omega) (m + 1) (by omega) (d - (m + 1)) (by omega), PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    · exfalso; have : m + 1 ≤ 2 * (m + 1) ^ 2 + (m + 1) := Nat.le_add_left _ _; omega
    · rfl
  have hneg : ∀ m ∈ range N, coeff (d + N) ((QPoly N).coeff (N - (m + 1)) * X ^ (N - (m + 1))) = coeff d (X ^ (2 * (m + 1) ^ 2 - (m + 1)) * (QPoly N).coeff N) := fun m hm => by
    rw [mem_range] at hm; rw [mul_comm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    have hpal : (QPoly N).coeff (N - (m + 1)) = (QPoly N).coeff (N + (m + 1)) := by have hp := (isPalin_QPoly N).2 (N + (m + 1)) (by omega); rwa [show 2 * N - (N + (m + 1)) = N - (m + 1) by omega] at hp
    rw [hpal, show d + N - (N - (m + 1)) = d + (m + 1) by omega, QPoly_coeff_modEqN N (by omega) (m + 1) (by omega) (d + (m + 1)) (by omega), PowerSeries.coeff_X_pow_mul']
    have hle : m + 1 ≤ 2 * (m + 1) ^ 2 := by nlinarith
    split_ifs <;> first | rfl | exact congr_arg (fun t => coeff t ((QPoly N).coeff N)) (by omega) | omega
  rw [hsplit, sum_congr rfl hpos, sum_congr rfl hneg] at hQ
  let Tpoly : PS := (1 : PS) + ∑ m ∈ range N, (X ^ (2 * (m + 1) ^ 2 + (m + 1)) : PS) + ∑ m ∈ range N, (X ^ (2 * (m + 1) ^ 2 - (m + 1)) : PS)
  have hmodT : ModEqN n Tpoly tri := fun k hk => by
    rw [show Tpoly = ∑ r ∈ range (2 * N + 1), (X ^ (r * (r + 1) / 2) : PS) from Tpoly_sum_eq N, map_sum, coeff_tri]; simp only [PowerSeries.coeff_X_pow]; split_ifs with hex
    · obtain ⟨r, hr⟩ := hex
      have hrle : r ≤ r * (r + 1) / 2 := by
        rcases r with _ | r; · simp
        have h1 : r + 1 = 2 * (r + 1) / 2 := by omega
        have h2 : 2 * (r + 1) ≤ (r + 1) * (r + 2) := by rw [mul_comm]; exact Nat.mul_le_mul_left (r + 1) (by omega)
        calc r + 1 = 2 * (r + 1) / 2 := h1
          _ ≤ (r + 1) * (r + 2) / 2 := Nat.div_le_div_right h2
      rw [sum_eq_single r]
      · simp [hr]
      · intro b _ hbr; rw [if_neg]; exact fun hb => hbr (tri_inj_div (hb.symm.trans hr.symm))
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    · exact sum_eq_zero fun b _ => by rw [if_neg]; exact fun hb => hex ⟨b, hb.symm⟩
  rw [← hQ, ← (modEqN_mul (modEqN_refl n ((QPoly N).coeff N)) hmodT) d hd]
  dsimp [Tpoly]; simp only [mul_add, mul_sum, map_add, map_sum, mul_one, mul_comm ((QPoly N).coeff N) (X ^ _)]
private lemma split_prod_even_odd (M : ℕ) (g : ℕ → PS) : ∏ i ∈ range (2 * M), g i = (∏ j ∈ range M, g (2 * j)) * (∏ j ∈ range M, g (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ, ih]; ring
private lemma E1_modEqN (n : ℕ) : ModEqN n (E 1) (E 1 ^ 2 * ∏ j ∈ range (2 * (n + 1)), ((1 : PS) + X ^ (2 * j + 1))) := by
  set N := n + 1; have h1 := modEqN_E_trunc 1 (by decide) n (2 * N) (by omega); have hs := split_prod_even_odd N (fun i => (1 : PS) - X ^ (1 * (i + 1))); have hE2 := modEqN_E_trunc 2 (by decide) n N (by omega)
  rw [show E 2 = E 1 ^ 2 by have h := E_pow2 1 (by decide); rw [mul_one] at h; exact h] at hE2
  have hleft : ∏ j ∈ range N, ((1 : PS) - X ^ (1 * (2 * j + 1 + 1))) = ∏ j ∈ range N, ((1 : PS) - X ^ (2 * (j + 1))) := prod_congr rfl fun j _ => by congr 2; omega
  have hright : ModEqN n (∏ j ∈ range N, ((1 : PS) - X ^ (1 * (2 * j + 1)))) (∏ j ∈ range (2 * N), ((1 : PS) + X ^ (2 * j + 1))) := fun d hd => by
    rw [(prod_range_mul_prod_Ico (fun j => (1 : PS) + X ^ (2 * j + 1)) (by omega : N ≤ 2 * N)).symm, show (∏ j ∈ range N, ((1 : PS) - X ^ (1 * (2 * j + 1)))) = ∏ j ∈ range N, ((1 : PS) + X ^ (2 * j + 1)) from prod_congr rfl fun j _ => by rw [ps_sub_eq_add, one_mul]]
    have ht := prod_one_add_tail_coeff (fun j => (1 : PS) + X ^ (2 * j + 1)) (Ico N (2 * N)) n fun j hj => by rw [mem_Ico] at hj; exact ⟨by simp, fun k hk1 hkn => by simp [show k ≠ 2 * j + 1 by omega, show k ≠ 0 by omega]⟩
    exact (coeff_eq_trunc_of_one_add ht.1 ht.2 d hd).symm
  rw [hs, mul_comm, hleft] at h1; exact modEqN_trans h1 (modEqN_mul (modEqN_symm hE2) hright)
private lemma E4_modEqN (n : ℕ) : ModEqN n (E 1 ^ 4) (E 1 ^ 8 * (QPoly (n + 1)).coeff (n + 1)) := by
  set N := n + 1; have hE2 : E 2 = E 1 ^ 2 := by have h := E_pow2 1 (by decide); rw [mul_one] at h; exact h
  have hE4 : E 4 = E 1 ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, E_pow2 2 (by decide), hE2]; ring
  have hE8p : E 8 = E 1 ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, E_pow2 4 (by decide), hE4]; ring
  rw [← hE4]; have h4 := modEqN_E_trunc 4 (by decide) n (2 * N) (by omega); have hs := split_prod_even_odd N (fun i => (1 : PS) - X ^ (4 * (i + 1)))
  have hP4 : (QPoly N).coeff N = ∏ k ∈ range N, ((1 : PS) - X ^ (4 * (2 * k + 1))) := by rw [QPoly_coeff_mid]; exact prod_congr rfl fun k _ => by rw [ps_sub_eq_add]; congr 2; omega
  have hE8 := modEqN_E_trunc 8 (by decide) n N (by omega); rw [hE8p] at hE8
  have hleft : ∏ j ∈ range N, ((1 : PS) - X ^ (4 * (2 * j + 1 + 1))) = ∏ j ∈ range N, ((1 : PS) - X ^ (8 * (j + 1))) := prod_congr rfl fun j _ => by congr 2; omega
  rw [hs, mul_comm, hleft, ← hP4] at h4; exact modEqN_trans h4 (modEqN_mul (modEqN_symm hE8) (modEqN_refl _ _))
private lemma E_one_cube_eq_tri : E 1 ^ 3 = tri := by
  ext n; set N := n + 1; have hcomb : ModEqN n (E 1 ^ 4 * E 1 ^ 3) (E 1 ^ 4 * tri) := by
    rw [show E 1 ^ 4 * E 1 ^ 3 = E 1 * E 1 ^ 6 by ring]; refine modEqN_trans (modEqN_mul (E1_modEqN n) (modEqN_refl _ _)) ?_
    rw [show E 1 ^ 2 * (∏ j ∈ range (2 * N), ((1 : PS) + X ^ (2 * j + 1))) * E 1 ^ 6 = E 1 ^ 8 * (∏ j ∈ range (2 * N), ((1 : PS) + X ^ (2 * j + 1))) by ring]
    refine modEqN_trans (modEqN_mul (modEqN_refl _ _) (odd_tri_prod_modEqN n)) ?_
    rw [show E 1 ^ 8 * ((QPoly N).coeff N * tri) = (E 1 ^ 8 * (QPoly N).coeff N) * tri by ring]; exact modEqN_mul (modEqN_symm (E4_modEqN n)) (modEqN_refl _ _)
  have hE4 : E 4 = E 1 ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, E_pow2 2 (by decide), show E 2 = E 1 ^ 2 by have h := E_pow2 1 (by decide); rw [mul_one] at h; exact h]; ring
  exact modEqN_cancel_left (by rw [← hE4]; exact coeff_zero_E 4 (by decide)) hcomb n le_rfl

/-! ### Involution proof of E 1 ^ 3 * E 3 ^ 3 = E 1 ^ 12 + X * E 3 ^ 12 -/
private lemma finset_card_involution_zmod2 {α : Type*} [DecidableEq α] (s : Finset α) (φ : α → α) (hmem : ∀ x ∈ s, φ x ∈ s) (hinv : ∀ x ∈ s, φ (φ x) = x) :
    (s.card : ZMod 2) = ((s.filter (fun x => φ x = x)).card : ZMod 2) := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun x => φ x = x), Nat.cast_add]
  have hzero : ((s.filter (fun x => ¬ φ x = x)).card : ZMod 2) = 0 := by
    rw [← nsmul_one, ← sum_const]
    exact sum_involution (fun x _ => φ x) (fun _ _ => zmod2_add_self 1) (fun x hx _ heq => (mem_filter.mp hx).2 heq)
      (fun x hx => mem_filter.mpr ⟨hmem x (mem_filter.mp hx).1, fun h => (mem_filter.mp hx).2 (by simpa [hinv x (mem_filter.mp hx).1] using congr_arg φ h)⟩) (fun x hx => hinv x (mem_filter.mp hx).1)
  rw [hzero, add_zero]
private def Sset (N : ℕ) : Finset (ℕ × ℕ) := ((range (8 * N + 5)).product (range (8 * N + 5))).filter (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = 8 * N + 4)
private def phi (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 4 = p.2 % 4 then (Int.natAbs ((p.1 : ℤ) - 3 * p.2) / 2, (p.1 + p.2) / 2) else ((p.1 + 3 * p.2) / 2, Int.natAbs ((p.1 : ℤ) - p.2) / 2)
private lemma odd_sq_sub_one_div_eight (r : ℕ) : ((2 * r + 1) ^ 2 - 1) / 8 = r * (r + 1) / 2 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r; have : (2 * r + 1) ^ 2 = 8 * k + 1 := by nlinarith
  have : 8 * k / 8 = k := Nat.mul_div_cancel_left k (by decide); omega
private lemma phi_mem {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ Sset N) : phi p ∈ Sset N := by
  rcases p with ⟨x, y⟩; simp only [Sset, mem_filter] at hp ⊢; obtain ⟨_, hx, hy, heq⟩ := hp; have heqz : (x : ℤ) ^ 2 + 3 * (y : ℤ) ^ 2 = 8 * (N : ℤ) + 4 := by exact_mod_cast heq
  have hstep : ∀ (a b : ℕ) (z w : ℤ), (2 * (a : ℤ)) ^ 2 = z ^ 2 → (2 * (b : ℤ)) ^ 2 = w ^ 2 → z ^ 2 + 3 * w ^ 2 = 4 * ((x : ℤ) ^ 2 + 3 * (y : ℤ) ^ 2) → a ^ 2 + 3 * b ^ 2 = 8 * N + 4 := fun a b z w ha hb hzw => by
    have : 4 * ((a : ℤ) ^ 2 + 3 * (b : ℤ) ^ 2) = 4 * (8 * (N : ℤ) + 4) := by linarith
    zify; linarith
  have hc : (phi (x, y)).1 % 2 = 1 ∧ (phi (x, y)).2 % 2 = 1 ∧ (phi (x, y)).1 ^ 2 + 3 * (phi (x, y)).2 ^ 2 = 8 * N + 4 := by
    dsimp [phi]; by_cases hm : x % 4 = y % 4
    · rw [if_pos hm]; dsimp only; set u := Int.natAbs ((x : ℤ) - 3 * y); set a := u / 2; set b := (x + y) / 2; have hu_even : u % 2 = 0 := by omega
      exact ⟨by omega, by omega, hstep a b ((x : ℤ) - 3 * y) ((x : ℤ) + y) (by rw [show (2 * (a : ℤ)) = u by omega]; exact Int.natAbs_sq _) (by rw [show (2 * (b : ℤ)) = x + y by omega]) (by ring)⟩
    · rw [if_neg hm]; dsimp only; set v := Int.natAbs ((x : ℤ) - y); set a := (x + 3 * y) / 2; set b := v / 2; have hv_even : v % 2 = 0 := by omega
      exact ⟨by omega, by omega, hstep a b ((x : ℤ) + 3 * y) ((x : ℤ) - y) (by rw [show (2 * (a : ℤ)) = x + 3 * y by omega]) (by rw [show (2 * (b : ℤ)) = v by omega]; exact Int.natAbs_sq _) (by ring)⟩
  obtain ⟨h1, h2, hsq⟩ := hc; exact ⟨mem_product.mpr ⟨mem_range.mpr (by nlinarith), mem_range.mpr (by nlinarith)⟩, h1, h2, hsq⟩
private lemma phi_inv {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ Sset N) : phi (phi p) = p := by
  rcases p with ⟨x, y⟩; simp only [Sset, mem_filter] at hp; obtain ⟨_, hx, hy, _⟩ := hp; dsimp [phi]; by_cases hm : x % 4 = y % 4
  · rw [if_pos hm]; by_cases hl : 3 * y ≤ x
    · rw [show Int.natAbs ((x : ℤ) - 3 * y) = x - 3 * y by omega, if_neg (by omega : (x - 3 * y) / 2 % 4 ≠ (x + y) / 2 % 4), show Int.natAbs ((((x - 3 * y) / 2 : ℕ) : ℤ) - ((x + y) / 2 : ℕ)) = (x + y) / 2 - (x - 3 * y) / 2 by omega]; ext <;> dsimp <;> omega
    · rw [show Int.natAbs ((x : ℤ) - 3 * y) = 3 * y - x by omega, if_pos (by omega : (3 * y - x) / 2 % 4 = (x + y) / 2 % 4), show Int.natAbs ((((3 * y - x) / 2 : ℕ) : ℤ) - 3 * ((x + y) / 2 : ℕ)) = 3 * ((x + y) / 2) - (3 * y - x) / 2 by omega]; ext <;> dsimp <;> omega
  · rw [if_neg hm]; by_cases hl : y ≤ x
    · rw [show Int.natAbs ((x : ℤ) - y) = x - y by omega, if_neg (by omega : (x + 3 * y) / 2 % 4 ≠ (x - y) / 2 % 4), show Int.natAbs ((((x + 3 * y) / 2 : ℕ) : ℤ) - ((x - y) / 2 : ℕ)) = (x + 3 * y) / 2 - (x - y) / 2 by omega]; ext <;> dsimp <;> omega
    · rw [show Int.natAbs ((x : ℤ) - y) = y - x by omega, if_pos (by omega : (x + 3 * y) / 2 % 4 = (y - x) / 2 % 4), show Int.natAbs ((((x + 3 * y) / 2 : ℕ) : ℤ) - 3 * ((y - x) / 2 : ℕ)) = (x + 3 * y) / 2 - 3 * ((y - x) / 2) by omega]; ext <;> dsimp <;> omega
private lemma phi_fix_iff {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ Sset N) : phi p = p ↔ p.1 = p.2 ∨ p.1 = 3 * p.2 := by
  rcases p with ⟨x, y⟩; simp only [Sset, mem_filter] at hp; obtain ⟨_, hx, hy, _⟩ := hp; dsimp [phi]; constructor
  · intro h; by_cases hm : x % 4 = y % 4 <;> simp only [hm, if_true, if_false, Prod.mk.injEq] at h <;> first | (left; omega) | (right; omega)
  · rintro (rfl | rfl)
    · rw [if_pos rfl, Prod.mk.injEq, show Int.natAbs ((x : ℤ) - 3 * x) = 2 * x by omega]; constructor <;> omega
    · rw [if_neg (by omega : (3 * y) % 4 ≠ y % 4), Prod.mk.injEq, show Int.natAbs (((3 * y : ℕ) : ℤ) - y) = 2 * y by omega]; constructor <;> omega
private lemma coeff_tri_mul_expand3 (N : ℕ) : coeff N (tri * expandK 3 tri) = ((Sset N).card : ZMod 2) := by
  rw [PowerSeries.coeff_mul]; let T := (antidiagonal N).filter (fun p => coeff p.1 tri ≠ 0 ∧ coeff p.2 (expandK 3 tri) ≠ 0)
  have hsum : ∑ x ∈ antidiagonal N, coeff x.1 tri * coeff x.2 (expandK 3 tri) = (T.card : ZMod 2) := by
    rw [← sum_filter_of_ne (p := fun p : ℕ × ℕ => coeff p.1 tri ≠ 0 ∧ coeff p.2 (expandK 3 tri) ≠ 0)]
    · rw [← nsmul_one, ← sum_const]; refine sum_congr rfl fun p hp => ?_; rw [mem_filter] at hp
      have hc1 : coeff p.1 tri = 1 := by have h := hp.2.1; rw [coeff_tri] at h ⊢; split_ifs at h ⊢; rfl; exact (h rfl).elim
      have hc2 : coeff p.2 (expandK 3 tri) = 1 := by have h := hp.2.2; rw [coeff_expandK, coeff_tri] at h ⊢; split_ifs at h ⊢ <;> first | rfl | exact (h rfl).elim
      rw [hc1, hc2, mul_one]
    · rintro p _ hne; exact ⟨fun h => hne (by simp [h]), fun h => hne (by simp [h])⟩
  rw [hsum]; congr 1; symm; refine card_bij (fun p _ => ((p.1 ^ 2 - 1) / 8, 3 * ((p.2 ^ 2 - 1) / 8))) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp; simp only [Sset, mem_filter] at hp; obtain ⟨_, hx, hy, heq⟩ := hp
    obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r + 1 := ⟨x / 2, by omega⟩; obtain ⟨s, rfl⟩ : ∃ s, y = 2 * s + 1 := ⟨y / 2, by omega⟩
    rw [odd_sq_sub_one_div_eight r, odd_sq_sub_one_div_eight s]; obtain ⟨u, hu⟩ := Nat.even_mul_succ_self r; obtain ⟨v, hv⟩ := Nat.even_mul_succ_self s
    have hru : r * (r + 1) / 2 = u := by omega
    have hsv : s * (s + 1) / 2 = v := by omega
    rw [hru, hsv]; simp only [T, mem_filter, HasAntidiagonal.mem_antidiagonal, coeff_expandK, coeff_tri]
    exact ⟨by nlinarith, by rw [if_pos ⟨r, hru⟩]; decide, by rw [if_pos (by omega), Nat.mul_div_cancel_left _ (by decide), if_pos ⟨s, hsv⟩]; decide⟩
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hpeq; simp only [Sset, mem_filter, Prod.mk.injEq] at hp₁ hp₂ hpeq
    obtain ⟨_, hx₁, hy₁, _⟩ := hp₁; obtain ⟨_, hx₂, hy₂, _⟩ := hp₂
    obtain ⟨r₁, rfl⟩ := show ∃ r, x₁ = 2 * r + 1 from ⟨x₁ / 2, by omega⟩; obtain ⟨r₂, rfl⟩ := show ∃ r, x₂ = 2 * r + 1 from ⟨x₂ / 2, by omega⟩
    obtain ⟨s₁, rfl⟩ := show ∃ r, y₁ = 2 * r + 1 from ⟨y₁ / 2, by omega⟩; obtain ⟨s₂, rfl⟩ := show ∃ r, y₂ = 2 * r + 1 from ⟨y₂ / 2, by omega⟩
    rw [odd_sq_sub_one_div_eight, odd_sq_sub_one_div_eight, odd_sq_sub_one_div_eight, odd_sq_sub_one_div_eight] at hpeq
    have hr := tri_inj_div hpeq.1; have hs := tri_inj_div (by omega : s₁ * (s₁ + 1) / 2 = s₂ * (s₂ + 1) / 2); subst hr hs; rfl
  · rintro ⟨u, v⟩ huv; simp only [T, mem_filter, coeff_tri, coeff_expandK] at huv; obtain ⟨huv_ad, hu, hv⟩ := huv
    have huvN : u + v = N := by rwa [HasAntidiagonal.mem_antidiagonal] at huv_ad
    obtain ⟨r, hr⟩ : ∃ r, r * (r + 1) / 2 = u := by by_contra h; rw [if_neg h] at hu; exact hu rfl
    have hv3 : v % 3 = 0 := by by_contra h; rw [if_neg h] at hv; exact hv rfl
    obtain ⟨s, hs⟩ : ∃ s, s * (s + 1) / 2 = v / 3 := by rw [if_pos hv3] at hv; by_contra h; rw [if_neg h] at hv; exact hv rfl
    obtain ⟨a, ha⟩ := Nat.even_mul_succ_self r; obtain ⟨b, hb⟩ := Nat.even_mul_succ_self s
    have hu' : 2 * u = r * (r + 1) := by omega
    have hv' : 2 * v = 3 * (s * (s + 1)) := by omega
    have hsq : (2 * r + 1) ^ 2 + 3 * (2 * s + 1) ^ 2 = 8 * N + 4 := by nlinarith
    exact ⟨(2 * r + 1, 2 * s + 1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by nlinarith), mem_range.mpr (by nlinarith)⟩, by omega, by omega, hsq⟩, by ext <;> dsimp <;> rw [odd_sq_sub_one_div_eight] <;> omega⟩
private lemma master_identity : E 1 ^ 3 * E 3 ^ 3 = E 1 ^ 12 + X * E 3 ^ 12 := by
  have hL : E 1 ^ 3 * E 3 ^ 3 = tri * expandK 3 tri := by rw [E_eq_expandK 3 (by decide), ← expandK_pow 3 (by decide), E_one_cube_eq_tri]
  have hR1 : E 1 ^ 12 = expandK 2 (expandK 2 tri) := by rw [show (12 : ℕ) = 3 * 2 * 2 by decide, pow_mul, pow_mul, E_one_cube_eq_tri, sq_eq_expand2, sq_eq_expand2]
  have hR2 : E 3 ^ 12 = expandK 2 (expandK 2 (expandK 3 tri)) := by rw [show (12 : ℕ) = 3 * 2 * 2 by decide, pow_mul, pow_mul, E_eq_expandK 3 (by decide), ← expandK_pow 3 (by decide), E_one_cube_eq_tri, sq_eq_expand2, sq_eq_expand2]
  rw [hL, hR1, hR2]; ext N; rw [coeff_tri_mul_expand3, finset_card_involution_zmod2 (Sset N) phi (fun _ => phi_mem) (fun _ => phi_inv)]
  have hfix : ((Sset N).filter (fun p => phi p = p)).card = ((Sset N).filter (fun p => p.1 = p.2)).card + ((Sset N).filter (fun p => p.1 = 3 * p.2)).card := by
    have heq : (Sset N).filter (fun p => phi p = p) = (Sset N).filter (fun p => p.1 = p.2) ∪ (Sset N).filter (fun p => p.1 = 3 * p.2) := by
      ext p; simp only [mem_filter, mem_union]; exact ⟨fun ⟨hp, hphi⟩ => ((phi_fix_iff hp).mp hphi).imp (⟨hp, ·⟩) (⟨hp, ·⟩), by rintro (⟨hp, h1⟩ | ⟨hp, h2⟩) <;> exact ⟨hp, (phi_fix_iff hp).mpr (by tauto)⟩⟩
    rw [heq, card_union_of_disjoint (disjoint_left.mpr fun p h1 h2 => by simp only [Sset, mem_filter] at h1 h2; omega)]
  rw [hfix, Nat.cast_add, map_add]; congr 1
  · have hA1 : ((Sset N).filter (fun p => p.1 = p.2)).card = if N % 2 = 0 ∧ (N / 2) % 2 = 0 ∧ ∃ r : ℕ, r * (r + 1) / 2 = (N / 2) / 2 then 1 else 0 := by
      split_ifs with h
      · obtain ⟨_, _, r, hr⟩ := h; obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r; have hNk : N = 4 * k := by omega
        have hsing : (Sset N).filter (fun p => p.1 = p.2) = {(2 * r + 1, 2 * r + 1)} := by
          ext ⟨x, y⟩; simp only [mem_filter, Sset, mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨⟨_, _, _, heq⟩, hxy⟩ => by { subst hxy; have hx : x = 2 * r + 1 := by { nlinarith }; exact ⟨hx, hx⟩ },
            fun ⟨hx, hy⟩ => by { subst hx hy; exact ⟨⟨mem_product.mpr ⟨mem_range.mpr (by nlinarith), mem_range.mpr (by nlinarith)⟩, by omega, by omega, by nlinarith⟩, rfl⟩ }⟩
        rw [hsing, card_singleton]
      · rw [card_eq_zero, filter_eq_empty_iff]; rintro ⟨x, y⟩ hp heq; simp only [Sset, mem_filter] at hp; obtain ⟨_, hx, _, hsq⟩ := hp; dsimp at heq; subst heq
        obtain ⟨r, rfl⟩ := show ∃ r, x = 2 * r + 1 from ⟨x / 2, by omega⟩; obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r; have hkN : N = 4 * k := by nlinarith
        exact h ⟨by omega, by omega, r, by omega⟩
    rw [hA1, coeff_expandK, coeff_expandK, coeff_tri]; split_ifs <;> simp_all
  · rw [← pow_one (X : PS), PowerSeries.coeff_X_pow_mul']; rcases Nat.eq_zero_or_pos N with rfl | hN1
    · rw [if_neg (by omega)]; have hemp : (Sset 0).filter (fun p => p.1 = 3 * p.2) = ∅ := filter_eq_empty_iff.mpr fun ⟨x, y⟩ hp heq => by
        simp only [Sset, mem_filter] at hp; obtain ⟨_, _, hy, hsq⟩ := hp; dsimp at heq; have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (by omega)); nlinarith
      rw [hemp, card_empty]; simp
    · rw [if_pos (by omega : 1 ≤ N)]; obtain ⟨t, rfl⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩; rw [Nat.add_sub_cancel]
      have hA2 : ((Sset (t + 1)).filter (fun p => p.1 = 3 * p.2)).card =
          if t % 2 = 0 ∧ (t / 2) % 2 = 0 ∧ (t / 2 / 2) % 3 = 0 ∧ ∃ r : ℕ, r * (r + 1) / 2 = t / 2 / 2 / 3 then 1 else 0 := by
        split_ifs with h
        · obtain ⟨_, _, _, r, hr⟩ := h; obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r
          have hsing : (Sset (t + 1)).filter (fun p => p.1 = 3 * p.2) = {(3 * (2 * r + 1), 2 * r + 1)} := by
            ext ⟨x, y⟩; simp only [mem_filter, Sset, mem_singleton, Prod.mk.injEq]
            exact ⟨fun ⟨⟨_, _, _, heq⟩, hxy⟩ => by { subst hxy; have hk2 : t = 12 * k := by { omega }; have hr2 : r * (r + 1) = 2 * k := by { linarith }; have hy' : y = 2 * r + 1 := by { nlinarith }; exact ⟨by omega, hy'⟩ },
              fun ⟨hx, hy⟩ => by { subst hx hy; have hk2 : t = 12 * k := by { omega }; have hr2 : r * (r + 1) = 2 * k := by { linarith }; exact ⟨⟨mem_product.mpr ⟨mem_range.mpr (by nlinarith), mem_range.mpr (by nlinarith)⟩, by omega, by omega, by nlinarith⟩, rfl⟩ }⟩
          rw [hsing, card_singleton]
        · rw [card_eq_zero, filter_eq_empty_iff]; rintro ⟨x, y⟩ hp heq; simp only [Sset, mem_filter] at hp; obtain ⟨_, _, hy, hsq⟩ := hp; dsimp at heq; rw [heq] at hsq
          obtain ⟨r, rfl⟩ := show ∃ r, y = 2 * r + 1 from ⟨y / 2, by omega⟩; obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r; have htk : t = 12 * k := by nlinarith
          exact h ⟨by omega, by omega, by omega, r, by omega⟩
      rw [hA2, coeff_expandK, coeff_expandK, coeff_expandK, coeff_tri]; split_ifs <;> simp_all
private lemma main_solution : ∀ F : PS, F * E 1 ^ 3 = E 3 → mk (fun n => coeff (8 * n + 7) F) * E 1 ^ 3 = E 3 ^ 8 := by
  intro F hF
  have h1 : F * (E 1 ^ 3 * E 3) ^ 2 = (E 1 ^ 6) ^ 2 + X * (E 3 ^ 6) ^ 2 := by calc F * (E 1 ^ 3 * E 3) ^ 2 = (F * E 1 ^ 3) * (E 1 ^ 3 * E 3 ^ 2) := by ring
    _ = E 1 ^ 3 * E 3 ^ 3 := by rw [hF]; ring
    _ = E 1 ^ 12 + X * E 3 ^ 12 := master_identity
    _ = (E 1 ^ 6) ^ 2 + X * (E 3 ^ 6) ^ 2 := by ring
  have h2 : oddPart F * (E 1 ^ 3 * E 3) = E 3 ^ 6 := by have ho := congr_arg oddPart h1; rwa [mul_comm F _, oddPart_mul_sq, oddPart_sq_add_X_mul_sq, mul_comm] at ho
  have h3 : oddPart F * E 1 ^ 3 = E 3 ^ 5 := E_mul_cancel (by decide : 1 ≤ 3) (by rw [mul_assoc, h2]; ring)
  have h4 : oddPart F = (E 3 ^ 2) ^ 2 * F := by
    have hc : oddPart F * E 1 ^ 3 = (E 3 ^ 2) ^ 2 * F * E 1 ^ 3 := by rw [h3, show (E 3 ^ 2) ^ 2 * F * E 1 ^ 3 = (E 3 ^ 2) ^ 2 * (F * E 1 ^ 3) by ring, hF]; ring
    exact E_mul_cancel (by decide : 1 ≤ 1) (E_mul_cancel (by decide : 1 ≤ 1) (E_mul_cancel (by decide : 1 ≤ 1) (by simpa [pow_succ, mul_assoc] using hc)))
  have h5 : oddPart (oddPart (oddPart F)) = E 3 ^ 3 * oddPart F := by
    have h4' : oddPart (oddPart F) = (E 3 ^ 3) ^ 2 * F := by (conv_lhs => rw [h4, oddPart_mul_sq, h4]); ring
    rw [h4', oddPart_mul_sq]
  rw [← oddPart_oddPart_oddPart, h5, mul_assoc, h3]; ring
end Arxiv2004_H2
theorem OMA.solution : OMA.R_arxiv_2004_06204_R1.H2 := by dsimp only [OMA.R_arxiv_2004_06204_R1.H2]; exact main_solution
