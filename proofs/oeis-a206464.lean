import OMAStatements.S_oeis_a206464

namespace OEIS_A206464_Proof

open OMA.S_oeis_a206464
open scoped BigOperators

private def W : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, v => if v ≤ r + 1 then ∑ u ∈ Finset.range (v + 2), W r u else 0

private lemma W_gt : ∀ r v : ℕ, r < v → W r v = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | r + 1, v, h => by
      simp only [W]
      rw [if_neg (by omega)]

private lemma W_one (r : ℕ) : (W r 1 : ℤ) = (W (r + 1) 0 : ℤ) - (W r 0 : ℤ) := by
  have h : W (r + 1) 0 = W r 0 + W r 1 := by
    simp only [W, Nat.zero_le, ↓reduceIte, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
  omega

private lemma W_step (r v : ℕ) (hv : v ≤ r) :
    (W r (v + 2) : ℤ) = (W (r + 1) (v + 1) : ℤ) - (W (r + 1) v : ℤ) := by
  have h : W (r + 1) (v + 1) = W (r + 1) v + W r (v + 2) := by
    have hv1 : v + 1 ≤ r + 1 := by omega
    have hv0 : v ≤ r + 1 := by omega
    simp only [W, hv1, hv0, ↓reduceIte]
    rw [Finset.sum_range_succ]
  omega

private def validFinset (r v : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range (r + 1)).filter fun d =>
    (∀ i : Fin r, i.val = 0 → d i = v) ∧ (∀ i : Fin r, d i ≤ r - i.val) ∧
      ∀ i j : Fin r, j.val = i.val + 1 → d j ≤ d i + 1

private lemma a_eq_validFinset_card (n : ℕ) : a n = (validFinset n 0).card := rfl

private lemma a_zero : a 0 = W 0 0 := by
  have h : validFinset 0 0 = {Fin.elim0} := by
    ext d
    simp only [validFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _
      ext i
      exact Fin.elim0 i
    · rintro rfl
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩
  rw [a_eq_validFinset_card, h, Finset.card_singleton]
  rfl

private lemma validFinset_card_succ (r : ℕ) :
    ∀ v : ℕ, (validFinset (r + 1) v).card = W (r + 1) v := by
  induction r with
  | zero =>
      intro v
      by_cases hv : v ≤ 1
      · have hset : validFinset 1 v = {fun _ : Fin 1 => v} := by
          ext d
          simp only [validFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, h0, _, _⟩
            ext i
            have hi : i.val = 0 := by omega
            exact h0 i hi
          · rintro rfl
            refine ⟨fun _ => by dsimp only; omega, fun _ _ => rfl, fun i => by dsimp only; omega, ?_⟩
            intro i j hij
            omega
        rw [hset, Finset.card_singleton]
        simp only [W, hv, ↓reduceIte]
        have hsum : ∑ u ∈ Finset.range (v + 2), W 0 u = 1 := by
          rw [Finset.sum_eq_single 0]
          · rfl
          · intro b _ hb
            cases b with
            | zero => exact absurd rfl hb
            | succ b => rfl
          · intro h0
            simp at h0
        exact hsum.symm
      · have hset : validFinset 1 v = ∅ := by
          ext d
          simp only [validFinset, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, h0, hle, _⟩
          have hd0 : d ⟨0, by omega⟩ = v := h0 ⟨0, by omega⟩ rfl
          have hdle : d ⟨0, by omega⟩ ≤ 1 - 0 := hle ⟨0, by omega⟩
          omega
        rw [hset, Finset.card_empty]
        simp only [W, hv, ↓reduceIte]
  | succ r ih =>
      intro v
      by_cases hv : v ≤ r + 2
      · rw [W, if_pos hv]
        let f : (Fin (r + 2) → ℕ) → ℕ := fun d => d ⟨1, by omega⟩
        have hmaps : ∀ d ∈ validFinset (r + 2) v, f d ∈ Finset.range (v + 2) := by
          intro d hd
          simp only [validFinset, Finset.mem_filter] at hd
          rcases hd with ⟨_, h0, _, hstep⟩
          have hd0 : d ⟨0, by omega⟩ = v := h0 ⟨0, by omega⟩ rfl
          have hd1 : d ⟨1, by omega⟩ ≤ d ⟨0, by omega⟩ + 1 :=
            hstep ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
          simp only [Finset.mem_range, f]
          omega
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← ih u]
        simp only [Finset.mem_range] at hu
        refine Finset.card_bij (fun d _ => fun i : Fin (r + 1) => d i.succ) ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, validFinset, Fintype.mem_piFinset, Finset.mem_range,
            f] at hd ⊢
          rcases hd with ⟨⟨_, _, hle, hstep⟩, hdu⟩
          refine ⟨fun i => ?_, fun i hi => ?_, fun i => ?_, fun i j hij => ?_⟩
          · have h1 := hle i.succ
            simp only [Fin.val_succ] at h1
            omega
          · have heq : i.succ = ⟨1, by omega⟩ := by
              ext
              simp only [Fin.val_succ, hi]
            rw [heq, hdu]
          · have h1 := hle i.succ
            simp only [Fin.val_succ] at h1
            omega
          · exact hstep i.succ j.succ (by simp [Fin.val_succ, hij])
        · intro d₁ hd₁ d₂ hd₂ htail
          simp only [Finset.mem_filter, validFinset] at hd₁ hd₂
          ext i
          refine Fin.cases ?_ ?_ i
          · rw [hd₁.1.2.1 0 rfl, hd₂.1.2.1 0 rfl]
          · intro j
            exact congrFun htail j
        · intro t ht
          simp only [validFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht
          rcases ht with ⟨_, ht0, htle, htstep⟩
          refine ⟨Fin.cons v t, ?_, ?_⟩
          · simp only [Finset.mem_filter, validFinset, Fintype.mem_piFinset, Finset.mem_range, f]
            refine ⟨⟨fun i => ?_, fun i hi => ?_, fun i => ?_, fun i j hij => ?_⟩, ?_⟩
            · refine Fin.cases ?_ ?_ i
              · simp only [Fin.cons_zero]; omega
              · intro j
                simp only [Fin.cons_succ]
                have := htle j
                omega
            · have hi0 : i = 0 := Fin.ext hi
              rw [hi0, Fin.cons_zero]
            · refine Fin.cases ?_ ?_ i
              · simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero]; omega
              · intro j
                simp only [Fin.cons_succ, Fin.val_succ]
                have := htle j
                omega
            · revert hij
              refine Fin.cases ?_ ?_ i
              · intro hij
                have hj1 : j = Fin.succ 0 := by
                  ext
                  simp only [Fin.val_succ, Fin.val_zero] at hij ⊢
                  exact hij
                rw [hj1, Fin.cons_zero, Fin.cons_succ, ht0 0 rfl]
                omega
              · intro i' hij
                have hjpos : j ≠ 0 := by
                  intro hj0
                  rw [hj0] at hij
                  simp only [Fin.val_zero, Fin.val_succ] at hij
                  omega
                obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hjpos
                simp only [Fin.cons_succ, Fin.val_succ] at hij ⊢
                exact htstep i' j' (by omega)
            · have h1 : (⟨1, by omega⟩ : Fin (r + 2)) = Fin.succ 0 := rfl
              rw [h1, Fin.cons_succ, ht0 0 rfl]
          · ext j
            simp only [Fin.cons_succ]
      · have hset : validFinset (r + 2) v = ∅ := by
          ext d
          simp only [validFinset, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, h0, hle, _⟩
          have hd0 : d ⟨0, by omega⟩ = v := h0 ⟨0, by omega⟩ rfl
          have hdle : d ⟨0, by omega⟩ ≤ r + 2 - 0 := hle ⟨0, by omega⟩
          omega
        rw [hset, Finset.card_empty]
        simp only [W, hv, ↓reduceIte]

private lemma a_eq_W (n : ℕ) : a n = W n 0 := by
  cases n with
  | zero => exact a_zero
  | succ r => exact validFinset_card_succ r 0

private lemma W_formula (k : ℕ) :
    ∀ n : ℕ, k ≤ n → 2 * k ≤ n + 2 →
      (W (n - k) k : ℤ) =
        ∑ m ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ m * (Nat.choose (k + 1 - m) m : ℤ) * (W (n - m) 0 : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro n hkn h2k
      match k with
      | 0 =>
          simp only [Nat.sub_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
            Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
      | 1 =>
          have hn1 : 1 ≤ n := hkn
          have hsub : n = (n - 1) + 1 := by omega
          rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
          simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
            pow_one, Nat.add_sub_cancel, Nat.choose_self, neg_mul]
          have h1 := W_one (n - 1)
          rw [← hsub] at h1
          linarith
      | k + 2 =>
          have hr : n - (k + 2) + 1 = n - (k + 1) := by omega
          have hr' : n - (k + 2) + 1 = (n - 1) - k := by omega
          have hstep := W_step (n - (k + 2)) k (by omega)
          rw [hr] at hstep
          have ih1 := ih (k + 1) (by omega) n (by omega) (by omega)
          have ih2 := ih k (by omega) (n - 1) (by omega) (by omega)
          rw [← hr', hr] at ih2
          rw [hstep, ih1, ih2]
          rw [Finset.sum_range_succ' (fun m => (-1 : ℤ) ^ m *
            (Nat.choose (k + 1 + 1 - m) m : ℤ) * (W (n - m) 0 : ℤ))]
          rw [Finset.sum_range_succ (fun m => (-1 : ℤ) ^ m *
            (Nat.choose (k + 2 + 1 - m) m : ℤ) * (W (n - m) 0 : ℤ))]
          have hlast :
              (-1 : ℤ) ^ (k + 2) * (Nat.choose (k + 2 + 1 - (k + 2)) (k + 2) : ℤ) *
                (W (n - (k + 2)) 0 : ℤ) = 0 := by
            have hc : Nat.choose (k + 2 + 1 - (k + 2)) (k + 2) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            rw [hc]
            ring
          rw [hlast, add_zero]
          rw [Finset.sum_range_succ' (fun m => (-1 : ℤ) ^ m *
            (Nat.choose (k + 2 + 1 - m) m : ℤ) * (W (n - m) 0 : ℤ))]
          have hzero :
              (-1 : ℤ) ^ 0 * (Nat.choose (k + 1 + 1 - 0) 0 : ℤ) * (W (n - 0) 0 : ℤ) =
              (-1 : ℤ) ^ 0 * (Nat.choose (k + 2 + 1 - 0) 0 : ℤ) * (W (n - 0) 0 : ℤ) := by
            simp
          have hcomb :
              (∑ j ∈ Finset.range (k + 1),
                (-1 : ℤ) ^ (j + 1) * (Nat.choose (k + 1 + 1 - (j + 1)) (j + 1) : ℤ) *
                  (W (n - (j + 1)) 0 : ℤ)) -
              (∑ j ∈ Finset.range (k + 1),
                (-1 : ℤ) ^ j * (Nat.choose (k + 1 - j) j : ℤ) *
                  (W (n - 1 - j) 0 : ℤ)) =
              ∑ j ∈ Finset.range (k + 1),
                (-1 : ℤ) ^ (j + 1) * (Nat.choose (k + 2 + 1 - (j + 1)) (j + 1) : ℤ) *
                  (W (n - (j + 1)) 0 : ℤ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have h1 : k + 1 + 1 - (j + 1) = k + 1 - j := by omega
            have h2 : k + 2 + 1 - (j + 1) = (k + 1 - j) + 1 := by omega
            have h3 : n - 1 - j = n - (j + 1) := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
            ring
          linarith

private lemma main_proof (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = ∑ k ∈ Finset.range (n / 4 + 1),
      (-1) ^ k * ((Nat.choose (n / 2 + 1 - k) (k + 1) : ℕ) : ℤ) * (a (n - 1 - k) : ℤ) := by
  set K := n / 2 + 1 with hK_def
  have hKn : K ≤ n := by omega
  have h2K : 2 * K ≤ n + 2 := by omega
  have hgt : n - K < K := by omega
  have hf := W_formula K n hKn h2K
  rw [W_gt (n - K) K hgt] at hf
  rw [Finset.sum_range_succ'] at hf
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    Nat.cast_zero] at hf
  have hneg :
      (W n 0 : ℤ) =
        ∑ k ∈ Finset.range K,
          (-1 : ℤ) ^ k * (Nat.choose (K - k) (k + 1) : ℤ) * (W (n - 1 - k) 0 : ℤ) := by
    have hsum :
        (∑ k ∈ Finset.range K,
            (-1 : ℤ) ^ (k + 1) * (Nat.choose (K + 1 - (k + 1)) (k + 1) : ℤ) *
              (W (n - (k + 1)) 0 : ℤ)) =
          -(∑ k ∈ Finset.range K,
            (-1 : ℤ) ^ k * (Nat.choose (K - k) (k + 1) : ℤ) * (W (n - 1 - k) 0 : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : K + 1 - (k + 1) = K - k := by omega
      have h2 : n - (k + 1) = n - 1 - k := by omega
      rw [h1, h2, pow_succ]
      ring
    linarith
  have hsub :
      ∑ k ∈ Finset.range K,
          (-1 : ℤ) ^ k * (Nat.choose (K - k) (k + 1) : ℤ) * (W (n - 1 - k) 0 : ℤ) =
        ∑ k ∈ Finset.range (n / 4 + 1),
          (-1 : ℤ) ^ k * (Nat.choose (K - k) (k + 1) : ℤ) * (W (n - 1 - k) 0 : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    have hc : Nat.choose (K - k) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hc]
    ring
  rw [a_eq_W, hneg, hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [a_eq_W]

end OEIS_A206464_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a206464.main :=
  OEIS_A206464_Proof.main_proof
