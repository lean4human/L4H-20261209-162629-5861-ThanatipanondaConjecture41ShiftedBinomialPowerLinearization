import Target
import Mathlib

/-!
Linearization of powers of the shifted binomial basis.

Write `B j n = C(n + d j, j)`. Take `S(·, i)` to be the coefficients of the product
`B k · B i` in the basis `B 0, …, B (i + k)`. With these coefficients the recursion of the
target expands `B k ^ (r + 1) = B k · B k ^ r` term by term, so the identity and the support
bound follow by induction on `r`.

The product expansion exists with integer coefficients for every `i`:

* `B k · B i` agrees on `ℕ` with a rational polynomial of degree at most `i + k`, so its
  forward differences of order above `i + k` vanish (`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`).
* The Gregory–Newton formula (`shift_eq_sum_fwdDiff_iter`) then writes it as an integer
  combination of `C(n, t)` with `t ≤ i + k`.
* By Vandermonde, `B t n = C(n, t) + ∑_{s < t} C(d t, t - s) C(n, s)`. So by strong induction
  every `C(n, t)` is an integer combination of `B 0, …, B t`.
-/

/-- `f` is an integer combination of `B d 0, …, B d m`, with coefficients vanishing above `m`. -/
abbrev th_rep (d m : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ c : ℕ → ℤ, (∀ j, m < j → c j = 0) ∧
    ∀ n, f n = ∑ j ∈ Finset.range (m + 1), c j * ThanatipanondaShiftedBinomial.B d j n

/-- A sum with coefficients vanishing above `m` may be taken over any longer range. -/
theorem th_ext (c x : ℕ → ℤ) (m N : ℕ) (hc : ∀ j, m < j → c j = 0) (hN : m + 1 ≤ N) :
    ∑ j ∈ Finset.range (m + 1), c j * x j = ∑ j ∈ Finset.range N, c j * x j := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  rw [hc j (by omega), zero_mul]

theorem th_rep_mono {d m m' : ℕ} {f : ℕ → ℤ} (h : th_rep d m f) (hm : m ≤ m') :
    th_rep d m' f := by
  obtain ⟨c, hc, hf⟩ := h
  refine ⟨c, fun j hj => hc j (by omega), fun n => ?_⟩
  rw [hf n]
  exact th_ext c (fun j => ThanatipanondaShiftedBinomial.B d j n) m (m' + 1) hc (by omega)

theorem th_rep_zero (d m : ℕ) : th_rep d m (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ _ => rfl, fun n => ?_⟩
  simp

theorem th_rep_B {d m j : ℕ} (hj : j ≤ m) :
    th_rep d m (fun n => ThanatipanondaShiftedBinomial.B d j n) := by
  refine ⟨fun i => if i = j then 1 else 0, fun i hi => ?_, fun n => ?_⟩
  · beta_reduce
    have hij : i ≠ j := by omega
    rw [if_neg hij]
  · beta_reduce
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, one_mul]
    · intro b _ hb
      rw [if_neg hb, zero_mul]
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))

theorem th_rep_add {d m : ℕ} {f g : ℕ → ℤ} (hf : th_rep d m f) (hg : th_rep d m g) :
    th_rep d m (fun n => f n + g n) := by
  obtain ⟨c1, hc1, hf1⟩ := hf
  obtain ⟨c2, hc2, hg2⟩ := hg
  refine ⟨fun j => c1 j + c2 j, fun j hj => ?_, fun n => ?_⟩
  · beta_reduce
    rw [hc1 j hj, hc2 j hj, add_zero]
  · beta_reduce
    rw [hf1 n, hg2 n, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem th_rep_smul {d m : ℕ} {f : ℕ → ℤ} (z : ℤ) (hf : th_rep d m f) :
    th_rep d m (fun n => z * f n) := by
  obtain ⟨c, hc, hf1⟩ := hf
  refine ⟨fun j => z * c j, fun j hj => ?_, fun n => ?_⟩
  · beta_reduce
    rw [hc j hj, mul_zero]
  · beta_reduce
    rw [hf1 n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem th_rep_sum_range {d m : ℕ} (N : ℕ) (g : ℕ → ℕ → ℤ) (h : ∀ i < N, th_rep d m (g i)) :
    th_rep d m (fun n => ∑ i ∈ Finset.range N, g i n) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact th_rep_zero d m
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact th_rep_add (ih (fun i hi => h i (by omega))) (h N (by omega))

/-- Vandermonde: `C(n, t) = B t n - ∑_{s < t} C(d t, t - s) C(n, s)`. -/
theorem th_choose_eq (d t n : ℕ) :
    (n.choose t : ℤ) = ThanatipanondaShiftedBinomial.B d t n +
      (-1) * ∑ s ∈ Finset.range t, ((d * t).choose (t - s) : ℤ) * (n.choose s : ℤ) := by
  have h := Nat.add_choose_eq n (d * t) t
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => n.choose i * (d * t).choose j) t, Nat.succ_eq_add_one, Finset.sum_range_succ,
    Nat.sub_self, Nat.choose_zero_right, mul_one] at h
  have h' : ((n + d * t).choose t : ℤ) =
      ∑ s ∈ Finset.range t, (n.choose s : ℤ) * ((d * t).choose (t - s) : ℤ) + (n.choose t : ℤ) := by
    exact_mod_cast h
  have hcomm : ∑ s ∈ Finset.range t, ((d * t).choose (t - s) : ℤ) * (n.choose s : ℤ) =
      ∑ s ∈ Finset.range t, (n.choose s : ℤ) * ((d * t).choose (t - s) : ℤ) :=
    Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  show (n.choose t : ℤ) = ((n + d * t).choose t : ℤ) +
      (-1) * ∑ s ∈ Finset.range t, ((d * t).choose (t - s) : ℤ) * (n.choose s : ℤ)
  rw [hcomm, h']
  ring

/-- Every `C(n, t)` is an integer combination of `B d 0, …, B d t`. -/
theorem th_rep_choose (d : ℕ) : ∀ t, th_rep d t (fun n => (n.choose t : ℤ)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hfun : (fun n => (n.choose t : ℤ)) = fun n => ThanatipanondaShiftedBinomial.B d t n +
        (-1) * ∑ s ∈ Finset.range t, ((d * t).choose (t - s) : ℤ) * (n.choose s : ℤ) :=
      funext fun n => th_choose_eq d t n
    rw [hfun]
    apply th_rep_add (th_rep_B (le_refl t))
    apply th_rep_smul
    apply th_rep_sum_range
    intro s hs
    apply th_rep_smul
    exact th_rep_mono (ih s hs) (le_of_lt hs)

/-- Gregory–Newton for a function whose forward differences vanish above order `m`. -/
theorem th_newton (f : ℕ → ℤ) (m : ℕ) (hv : ∀ t, m < t → (fwdDiff (1 : ℕ))^[t] f 0 = 0)
    (n : ℕ) :
    f n = ∑ t ∈ Finset.range (m + 1), (fwdDiff (1 : ℕ))^[t] f 0 * (n.choose t : ℤ) := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f n 0
  simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_id] at h
  rw [h]
  have e1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (fwdDiff (1 : ℕ))^[k] f 0 =
      ∑ k ∈ Finset.range (n + m + 1), (n.choose k : ℤ) * (fwdDiff (1 : ℕ))^[k] f 0 := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    have hz : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, Nat.cast_zero, zero_mul]
  have e2 : ∑ k ∈ Finset.range (m + 1), (fwdDiff (1 : ℕ))^[k] f 0 * (n.choose k : ℤ) =
      ∑ k ∈ Finset.range (n + m + 1), (fwdDiff (1 : ℕ))^[k] f 0 * (n.choose k : ℤ) := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [hv k (by omega), zero_mul]
  rw [e1, e2]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem th_rep_of_vanish (d : ℕ) (f : ℕ → ℤ) (m : ℕ)
    (hv : ∀ t, m < t → (fwdDiff (1 : ℕ))^[t] f 0 = 0) : th_rep d m f := by
  have h : th_rep d m
      (fun n => ∑ t ∈ Finset.range (m + 1), (fwdDiff (1 : ℕ))^[t] f 0 * (n.choose t : ℤ)) := by
    apply th_rep_sum_range
    intro t ht
    apply th_rep_smul
    exact th_rep_mono (th_rep_choose d t) (by omega)
  have hfun : (fun n => ∑ t ∈ Finset.range (m + 1),
      (fwdDiff (1 : ℕ))^[t] f 0 * (n.choose t : ℤ)) = f :=
    funext fun n => (th_newton f m hv n).symm
  rw [hfun] at h
  exact h

/-- Forward differences commute with the cast from `ℕ → ℤ` to `ℚ → ℚ`. -/
theorem th_transfer (f : ℕ → ℤ) (F : ℚ → ℚ) (h : ∀ n : ℕ, F n = f n) :
    ∀ t (n : ℕ), (((fwdDiff (1 : ℕ))^[t] f n : ℤ) : ℚ) = (fwdDiff (1 : ℚ))^[t] F (n : ℚ) := by
  intro t
  induction t with
  | zero =>
    intro n
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    exact (h n).symm
  | succ t ih =>
    intro n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show (((fwdDiff (1 : ℕ))^[t] f (n + 1) - (fwdDiff (1 : ℕ))^[t] f n : ℤ) : ℚ) =
      (fwdDiff (1 : ℚ))^[t] F ((n : ℚ) + 1) - (fwdDiff (1 : ℚ))^[t] F (n : ℚ)
    rw [Int.cast_sub, ih, ih, Nat.cast_succ]

/-- `n ↦ C(n + a, j)` is a rational polynomial of degree at most `j`. -/
theorem th_poly (j a : ℕ) : ∃ P : Polynomial ℚ, P.natDegree ≤ j ∧
    ∀ n : ℕ, P.eval (n : ℚ) = ((n + a).choose j : ℚ) := by
  refine ⟨Polynomial.C ((j.factorial : ℚ)⁻¹) *
    (descPochhammer ℚ j).comp (Polynomial.X + Polynomial.C (a : ℚ)), ?_, ?_⟩
  · calc (Polynomial.C ((j.factorial : ℚ)⁻¹) *
          (descPochhammer ℚ j).comp (Polynomial.X + Polynomial.C (a : ℚ))).natDegree
        ≤ ((descPochhammer ℚ j).comp (Polynomial.X + Polynomial.C (a : ℚ))).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ ≤ (descPochhammer ℚ j).natDegree *
          (Polynomial.X + Polynomial.C (a : ℚ)).natDegree := Polynomial.natDegree_comp_le
      _ = j := by rw [descPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
  · intro n
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X]
    rw [← Nat.cast_add, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]

/-- High forward differences of `B k · B i` vanish. -/
theorem th_prod_vanish (d k i : ℕ) : ∀ t, i + k < t →
    (fwdDiff (1 : ℕ))^[t]
      (fun n => ThanatipanondaShiftedBinomial.B d k n * ThanatipanondaShiftedBinomial.B d i n)
      0 = 0 := by
  obtain ⟨P1, hP1d, hP1e⟩ := th_poly k (d * k)
  obtain ⟨P2, hP2d, hP2e⟩ := th_poly i (d * i)
  intro t ht
  have h1 : (P1 * P2).natDegree ≤ P1.natDegree + P2.natDegree := Polynomial.natDegree_mul_le
  have hdeg : (P1 * P2).natDegree < t := by omega
  have hF : ∀ n : ℕ, (P1 * P2).eval (n : ℚ) =
      ((ThanatipanondaShiftedBinomial.B d k n * ThanatipanondaShiftedBinomial.B d i n : ℤ) : ℚ) := by
    intro n
    rw [Polynomial.eval_mul, hP1e, hP2e]
    simp only [ThanatipanondaShiftedBinomial.B, Int.cast_mul, Int.cast_natCast]
  have htr := th_transfer
    (fun n => ThanatipanondaShiftedBinomial.B d k n * ThanatipanondaShiftedBinomial.B d i n)
    (P1 * P2).eval hF t 0
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply] at htr
  exact_mod_cast htr

/-- `B k · B i` is an integer combination of `B 0, …, B (i + k)`. -/
theorem th_prod (d k : ℕ) : ∀ i, ∃ c : ℕ → ℤ, (∀ j, i + k < j → c j = 0) ∧
    ∀ n, ThanatipanondaShiftedBinomial.B d k n * ThanatipanondaShiftedBinomial.B d i n =
      ∑ j ∈ Finset.range (i + k + 1), c j * ThanatipanondaShiftedBinomial.B d j n := by
  intro i
  exact th_rep_of_vanish d _ (i + k) (th_prod_vanish d k i)

theorem th_a_one (k : ℕ) (T : ℕ → ℕ → ℤ) (j : ℕ) :
    ThanatipanondaShiftedBinomial.a k T 1 j = if j = k then 1 else 0 := rfl

theorem th_a_succ (k : ℕ) (T : ℕ → ℕ → ℤ) (s j : ℕ) :
    ThanatipanondaShiftedBinomial.a k T (s + 1 + 1) j =
      ∑ i ∈ Finset.range ((s + 1) * k + 1), T j i * ThanatipanondaShiftedBinomial.a k T (s + 1) i := by
  first
    | rfl
    | simp only [ThanatipanondaShiftedBinomial.a]

/-- Induction on the power, given the product expansion `B k · B i = ∑ T j i · B j`. -/
theorem th_main (d k : ℕ) (T : ℕ → ℕ → ℤ) (hs : ∀ i j, i + k < j → T j i = 0)
    (hp : ∀ i n, ThanatipanondaShiftedBinomial.B d k n * ThanatipanondaShiftedBinomial.B d i n =
      ∑ j ∈ Finset.range (i + k + 1), T j i * ThanatipanondaShiftedBinomial.B d j n) :
    ∀ s, (∀ j, (s + 1) * k < j → ThanatipanondaShiftedBinomial.a k T (s + 1) j = 0) ∧
      ∀ n, ThanatipanondaShiftedBinomial.B d k n ^ (s + 1) =
        ∑ j ∈ Finset.range ((s + 1) * k + 1),
          ThanatipanondaShiftedBinomial.a k T (s + 1) j * ThanatipanondaShiftedBinomial.B d j n := by
  intro s
  induction s with
  | zero =>
    simp only [zero_add, one_mul, pow_one]
    refine ⟨fun j hj => ?_, fun n => ?_⟩
    · have hjk : j ≠ k := by omega
      rw [th_a_one, if_neg hjk]
    · rw [Finset.sum_eq_single k]
      · rw [th_a_one, if_pos rfl, one_mul]
      · intro b _ hb
        rw [th_a_one, if_neg hb, zero_mul]
      · intro h
        exfalso
        exact h (Finset.mem_range.mpr (by omega))
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : (s + 1 + 1) * k = (s + 1) * k + k := by ring
    refine ⟨fun j hj => ?_, fun n => ?_⟩
    · rw [th_a_succ]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hs i j (by omega), zero_mul]
    · rw [pow_succ', ih2 n, Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range ((s + 1) * k + 1),
          ThanatipanondaShiftedBinomial.B d k n *
            (ThanatipanondaShiftedBinomial.a k T (s + 1) i * ThanatipanondaShiftedBinomial.B d i n) =
          ∑ j ∈ Finset.range ((s + 1 + 1) * k + 1),
            ThanatipanondaShiftedBinomial.a k T (s + 1) i *
              (T j i * ThanatipanondaShiftedBinomial.B d j n) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hx := th_ext (fun j => T j i) (fun j => ThanatipanondaShiftedBinomial.B d j n)
          (i + k) ((s + 1 + 1) * k + 1) (fun j hj => hs i j hj) (by omega)
        beta_reduce at hx
        rw [mul_left_comm (ThanatipanondaShiftedBinomial.B d k n), hp i n, hx, Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [th_a_succ, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro d k
  choose c hcs hc using th_prod d k
  refine ⟨fun j i => c i j, fun i j hij => hcs i j hij, ?_⟩
  intro cc r hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  exact th_main d k (fun j i => c i j) (fun i j hij => hcs i j hij) (fun i n => hc i n) s
