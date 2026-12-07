import Jsp000585.Defs
import Jsp000585.FLSTools
import Jsp000585.Linkage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Proof of Fox–Lee–Sudakov (2013): Erdős–Fajtlowicz Conjecture (Erdős #718)

Self-contained formalization of Section 2 and Section 4 of
J. Fox, C. Lee, and B. Sudakov, *Chromatic number, clique subdivisions, and the conjectures
of Hajós and Erdős–Fajtlowicz*, Combinatorica 33 (2013), 181–197 (arXiv:1107.1920):

1. Elementary calculus-free analytic inequalities (using only `Real.add_one_le_exp` and
   `Real.log_le_sub_one_of_pos`).
2. `fls_dense_i` & `fls_dense_ii` (Lemma 4.1).
3. `fls_sparse` (Lemma 4.3, strong induction on `n`).
4. `fls_indep_subdiv` (Theorem 1.2).
5. `erdos_718_upper` (Theorem 1.1): `∃ C > 0, ∀ n ≥ 2, ∀ G : SimpleGraph (Fin n),
   (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ) ≤ C * √n / log n`.
-/

open scoped Classical BigOperators

namespace Erdos718

open SimpleGraph

/-! ### 1. Elementary Calculus-Free Analytic Inequalities -/

lemma real_log_le_div_exp {a : ℝ} (ha : 0 < a) :
    Real.log a / a ≤ 1 / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.log (a / Real.exp 1) ≤ a / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ha he)
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt he), Real.log_exp] at h1
  have h2 : Real.log a ≤ a / Real.exp 1 := by linarith only [h1]
  rw [div_le_div_iff₀ ha he, one_mul]
  calc Real.log a * Real.exp 1 ≤ (a / Real.exp 1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt he)
    _ = a := div_mul_cancel₀ a (ne_of_gt he)

lemma real_exp_div_four_ge {a : ℝ} (ha : 0 < a) :
    Real.exp 1 / 4 ≤ a * Real.exp (1 / (4 * a)) := by
  have hy : 0 < 1 / (4 * a) := by positivity
  have h1 : 1 / (4 * a) ≤ Real.exp (1 / (4 * a) - 1) := by
    have := Real.add_one_le_exp (1 / (4 * a) - 1)
    linarith only [this]
  rw [Real.exp_sub] at h1
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 1 * (1 / (4 * a)) ≤ Real.exp (1 / (4 * a)) := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt he)
    rw [div_mul_cancel₀ _ (ne_of_gt he)] at this
    linarith only [this]
  have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt ha)
  have h4 : a * (Real.exp 1 * (1 / (4 * a))) = Real.exp 1 / 4 := by
    field_simp [ne_of_gt ha]
  linarith only [h3, h4]

/-- Monotonicity of `t ↦ t * log (1 / t)` on `(0, exp(-1)]` (calculus-free!). -/
lemma mul_log_inv_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.exp (-1)) :
    x * Real.log (1 / x) ≤ y * Real.log (1 / y) := by
  have hypos : 0 < y := lt_of_lt_of_le hx hxy
  have hlogy : Real.log y ≤ -1 := by
    calc Real.log y ≤ Real.log (Real.exp (-1)) := Real.log_le_log hypos hy
      _ = -1 := Real.log_exp (-1)
  have hr_pos : 0 < x / y := div_pos hx hypos
  have hr_le1 : x / y ≤ 1 := (div_le_one hypos).mpr hxy
  have hlog_inv : Real.log (y / x) ≤ y / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hypos hx)
  have hxr : x * Real.log (y / x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt hx)
    have hmul : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hx]
    linarith only [this, hmul]
  have hlog_split : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [ne_of_gt hx, ne_of_gt hypos]
  have hlog1y : 1 ≤ Real.log (1 / y) := by
    rw [one_div, Real.log_inv]; linarith only [hlogy]
  have hdiff : y - x ≤ (y - x) * Real.log (1 / y) := by
    have hnn : 0 ≤ y - x := by linarith only [hxy]
    nlinarith only [hnn, hlog1y]
  rw [hlog_split, mul_add]
  linarith only [hxr, hdiff]

/-- Monotonicity of `x ↦ √x / log x` for `e^2 ≤ x ≤ y` (calculus-free!). -/
lemma sqrt_div_log_mono {x y : ℝ} (hx : Real.exp 2 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x / Real.log x ≤ Real.sqrt y / Real.log y := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  have hlogx : 2 ≤ Real.log x := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) hx
  have hlogy : 0 < Real.log y := by
    have := Real.log_le_log hxpos hxy; linarith only [hlogx, this]
  have hrpos : 0 < Real.sqrt (y / x) := Real.sqrt_pos.mpr (div_pos hypos hxpos)
  have h1 : Real.log (Real.sqrt (y / x)) ≤ Real.sqrt (y / x) - 1 :=
    Real.log_le_sub_one_of_pos hrpos
  have hlog_yx : Real.log (y / x) = 2 * Real.log (Real.sqrt (y / x)) := by
    rw [Real.log_sqrt (le_of_lt (div_pos hypos hxpos))]; ring
  have hlog_sub : Real.log y - Real.log x ≤ 2 * (Real.sqrt (y / x) - 1) := by
    rw [← Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos), hlog_yx]
    linarith only [h1]
  have hsr_ge1 : 1 ≤ Real.sqrt (y / x) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hxpos).mpr hxy)
  have h2 : Real.log y ≤ Real.sqrt (y / x) * Real.log x := by
    have hnn : 0 ≤ Real.sqrt (y / x) - 1 := by linarith only [hsr_ge1]
    nlinarith only [hlog_sub, hlogx, hnn]
  have h3 : Real.sqrt x * Real.log y ≤ Real.sqrt y * Real.log x := by
    have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg x)
    have hmul : Real.sqrt x * (Real.sqrt (y / x) * Real.log x) = Real.sqrt y * Real.log x := by
      rw [← mul_assoc, ← Real.sqrt_mul (le_of_lt hxpos), mul_div_cancel₀ y (ne_of_gt hxpos)]
    linarith only [this, hmul]
  rw [div_le_div_iff₀ (by linarith only [hlogx]) hlogy]
  exact h3

/-- For `0 < x ≤ 1/2`, `-2 * x ≤ Real.log (1 - x)`. -/
lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith only [hx1]
  have hinv : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos h1x)
  have hsub : 1 / (1 - x) - 1 ≤ 2 * x := by
    have heq : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [ne_of_gt h1x]; ring
    rw [heq, div_le_iff₀ h1x]
    nlinarith only [hx0, hx1]
  rw [one_div, Real.log_inv] at hinv
  rw [one_div] at hsub
  linarith only [hinv, hsub]

/-- Useful crude bound: `Real.log x ≤ x ^ ((1 : ℝ) / 4) * 4` for `1 ≤ x` (and in fact `Real.log x ≤ 4 * x^(1/4)`). -/
lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith only [hx]
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1
  linarith only [h1]

/-! ### 2. Lemma 4.1 (Dense Case) -/

/-- Lemma 4.1(i) of Fox–Lee–Sudakov (adjusted for our `10⁻¹² d⁵ n` DRC constant):
For `0 < c ≤ 1`, `n ≥ 10^20 * c^(-5)`, `α ≤ 2 log n`, `d ≥ c`, we have
`10^(-7) * c^(5/2) * n^(α / (2α - 1)) ≤ cliqueSubdivNum G`. -/
lemma fls_dense_i {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hn : (10 : ℝ) ^ 20 * c⁻¹ ^ 5 ≤ (Fintype.card V : ℝ))
    (_hα_le : (indepNumNat G : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ))
    (hd_ge : c ≤ edgeDensity G) :
    (10 : ℝ) ^ (-(7 : ℤ)) * c ^ ((5 : ℝ) / 2) *
      (Fintype.card V : ℝ) ^ ((indepNumNat G : ℝ) / (2 * (indepNumNat G : ℝ) - 1)) ≤
      (cliqueSubdivNum G : ℝ) := by
  set n := Fintype.card V
  set d := edgeDensity G
  set α := indepNumNat G
  have hcinv_ge1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc0).mpr hc1
  have hn_ge20 : (10 : ℝ) ^ 20 ≤ (n : ℝ) := by
    have : (1 : ℝ) ≤ c⁻¹ ^ 5 := one_le_pow₀ hcinv_ge1
    nlinarith only [hn, this]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge20]
  have hd_pos : 0 < d := lt_of_lt_of_le hc0 hd_ge
  have hd_le1 : d ≤ 1 := by
    unfold d edgeDensity
    split_ifs with h1
    · norm_num
    · rw [div_le_one]
      · have hle : G.edgeFinset.card ≤ n.choose 2 := by
          have := two_mul_subEdges_le G Finset.univ
          have hsub : subEdges G Finset.univ = G.edgeFinset.card := by unfold subEdges; simp
          rw [hsub, Finset.card_univ] at this
          rw [Nat.choose_two_right]
          exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith only [this])
        exact_mod_cast hle
      · have hn2 : 2 ≤ n := by omega
        have : 1 ≤ n.choose 2 := Nat.choose_pos hn2
        exact_mod_cast (by omega : 0 < n.choose 2)
  have hα_pos : 1 ≤ α := by
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by
      have : (1 : ℝ) < (n : ℝ) := by linarith only [hn_ge20]
      exact_mod_cast (by linarith only [this] : (0 : ℝ) < (n : ℝ)))
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
      intro a ha b hb hab _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact False.elim (hab (ha.trans hb.symm))
    exact h1.card_le_indepNum
  -- Handle α = 1 separately: G is a clique, so cliqueSubdivNum G = n!
  by_cases hα1 : α = 1
  · have hclique : G.IsClique ((Finset.univ : Finset V) : Set V) := by
      intro u _ v _ huv
      by_contra hna
      have hind2 : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hna hadj
        · exact hna hadj.symm
        · exact hab rfl
      have hcard2 := hind2.card_le_indepNum
      rw [Finset.card_pair huv] at hcard2
      change 2 ≤ α at hcard2
      omega
    have hsig : n ≤ cliqueSubdivNum G := by
      have h := hasCliqueSubdivision_of_isClique (G := G) (S := Finset.univ) (by simpa using hclique)
      simpa using le_cliqueSubdivNum h
    rw [hα1]; simp only [Nat.cast_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one]
    have hc52 : c ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (le_of_lt hc0) hc1 (by norm_num)
    have h10 : (10 : ℝ) ^ (-(7 : ℤ)) ≤ 1 := by norm_num
    have hle : (10 : ℝ) ^ (-(7 : ℤ)) * c ^ ((5 : ℝ) / 2) * (n : ℝ) ≤ (n : ℝ) := by
      have hprod : (10 : ℝ) ^ (-(7 : ℤ)) * c ^ ((5 : ℝ) / 2) ≤ 1 := by
        nlinarith only [hc52, h10, Real.rpow_nonneg (le_of_lt hc0) ((5 : ℝ) / 2)]
      nlinarith only [hprod, hn_pos]
    exact le_trans hle (by exact_mod_cast hsig)
  -- Main case: α ≥ 2!
  have hα2 : 2 ≤ α := by omega
  have h2α_pos : (0 : ℝ) < 2 * (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα2
    linarith only [this]
  have hd5n : (10 : ℝ) ^ 20 ≤ d ^ 5 * (n : ℝ) := by
    have hc5n : (10 : ℝ) ^ 20 ≤ c ^ 5 * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ c ^ 5)
      have heq : c ^ 5 * ((10 : ℝ) ^ 20 * c⁻¹ ^ 5) = (10 : ℝ) ^ 20 := by
        field_simp [ne_of_gt hc0]
      linarith only [hmul, heq]
    have hd5 : c ^ 5 ≤ d ^ 5 := pow_le_pow_left₀ (le_of_lt hc0) hd_ge 5
    have := mul_le_mul_of_nonneg_right hd5 (le_of_lt hn_pos)
    linarith only [hc5n, this]
  have hd2n : 6400 ≤ d ^ 2 * (n : ℝ) := by
    have hd3 : d ^ 5 ≤ d ^ 2 := by
      have h1 : d ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hd_pos) hd_le1
      have h2 : d ^ 5 = d ^ 2 * d ^ 3 := by ring
      nlinarith only [h1, h2, sq_nonneg d]
    nlinarith only [hd5n, hd3, hn_pos]
  obtain ⟨U, hU_lb, hU_paths⟩ := drc_lemma G hd2n
  -- Shrink U to U₀ of exact size u₀ = ⌊d * n / 50⌋₊
  set u₀ : ℕ := ⌊d * (n : ℝ) / 50⌋₊
  have hdn_big : (10 : ℝ) ^ 20 ≤ d * (n : ℝ) := by
    have hd4 : d ^ 5 ≤ d := by
      have h1 : d ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hd_pos) hd_le1
      have h2 : d ^ 5 = d * d ^ 4 := by ring
      nlinarith only [h1, h2, hd_pos]
    nlinarith only [hd5n, hd4, hn_pos]
  have hu₀_le_U : u₀ ≤ U.card := by
    have h1 : (u₀ : ℝ) ≤ d * (n : ℝ) / 50 := Nat.floor_le (by positivity)
    exact_mod_cast le_trans h1 hU_lb
  have hu₀_ub : (u₀ : ℝ) ≤ d * (n : ℝ) / 50 := Nat.floor_le (by positivity)
  have hu₀_lb : d * (n : ℝ) / 100 ≤ (u₀ : ℝ) := by
    have h1 : d * (n : ℝ) / 50 - 1 < (u₀ : ℝ) := Nat.sub_one_lt_floor _
    linarith only [h1, hdn_big]
  obtain ⟨U₀, hU₀U, hU₀_card⟩ := Finset.exists_subset_card_eq hu₀_le_U
  have hU₀_ind : indepNumNat (G.induce (U₀ : Set V)) ≤ α := by
    obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet (G.induce (U₀ : Set V))
    rw [← hI_card]
    let I' : Finset V := I.image Subtype.val
    have hI'_card : I'.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hI'_ind : G.IsIndepSet (I' : Set V) := by
      intro a ha b hb hab hadj
      simp only [I', Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
      exact hI_ind ha' hb' (fun h => hab (congrArg Subtype.val h)) hadj
    rw [← hI'_card]; exact hI'_ind.card_le_indepNum
  -- Set ρ = (10⁻¹⁰ * d³ / n)^(1 / (2α - 1))
  set B_val : ℝ := (10 : ℝ) ^ (-(10 : ℤ)) * d ^ 3 / (n : ℝ)
  have hB_pos : 0 < B_val := by positivity
  have hB_le1 : B_val ≤ 1 := by
    have hd3 : d ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hd_pos) hd_le1
    have h10 : (10 : ℝ) ^ (-(10 : ℤ)) ≤ 1 := by norm_num
    rw [div_le_one hn_pos]
    have hprod : (10 : ℝ) ^ (-(10 : ℤ)) * d ^ 3 ≤ 1 := mul_le_one₀ h10 (by positivity) hd3
    linarith only [hprod, hn_ge20]
  set ρ : ℝ := B_val ^ ((1 : ℝ) / (2 * (α : ℝ) - 1))
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hB_pos _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one (le_of_lt hB_pos) hB_le1 (by positivity)
  have hρ_pow : ρ ^ (2 * α - 1) = B_val := by
    have hcast : ((2 * α - 1 : ℕ) : ℝ) = 2 * (α : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * α)]; push_cast; ring
    rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul (le_of_lt hB_pos),
      one_div_mul_cancel (ne_of_gt h2α_pos), Real.rpow_one]
  set x : ℝ := ρ ^ (α - 1) * (u₀ : ℝ)
  set s : ℕ := ⌈x⌉₊
  -- Lower bound x ≥ 10⁻⁷ * d^(5/2) * n^(α / (2α - 1))
  have hx_lb : (10 : ℝ) ^ (-(7 : ℤ)) * d ^ ((5 : ℝ) / 2) *
      (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1)) ≤ x := by
    have hα_sub : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ α)]; simp
    have hexp_le : ((α : ℝ) - 1) / (2 * (α : ℝ) - 1) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ h2α_pos (by norm_num)]; linarith
    have hexp_nn : (0 : ℝ) ≤ ((α : ℝ) - 1) / (2 * (α : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα2
      exact div_nonneg (by linarith only [this]) (le_of_lt h2α_pos)
    have hρ_rewrite : ρ ^ (α - 1) =
        ((10 : ℝ) ^ (-(10 : ℤ)) * d ^ 3) ^ (((α : ℝ) - 1) / (2 * (α : ℝ) - 1)) *
        (n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1))) := by
      rw [← Real.rpow_natCast, hα_sub, ← Real.rpow_mul (le_of_lt hB_pos)]
      have heq : (1 : ℝ) / (2 * (α : ℝ) - 1) * ((α : ℝ) - 1) = ((α : ℝ) - 1) / (2 * (α : ℝ) - 1) := by ring
      rw [heq]
      dsimp only [B_val]
      rw [Real.div_rpow (by positivity) (le_of_lt hn_pos), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hn_pos)]
    have hnum_le1 : (10 : ℝ) ^ (-(10 : ℤ)) * d ^ 3 ≤ 1 := by
      have hd3 : d ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hd_pos) hd_le1
      have h10 : (10 : ℝ) ^ (-(10 : ℤ)) ≤ 1 := by norm_num
      exact mul_le_one₀ h10 (by positivity) hd3
    have hnum_lb : (10 : ℝ) ^ (-(5 : ℤ)) * d ^ ((3 : ℝ) / 2) ≤
        ((10 : ℝ) ^ (-(10 : ℤ)) * d ^ 3) ^ (((α : ℝ) - 1) / (2 * (α : ℝ) - 1)) := by
      have hstep := Real.rpow_le_rpow_of_exponent_ge (by positivity) hnum_le1 hexp_le
      have heq : ((10 : ℝ) ^ (-(10 : ℤ)) * d ^ 3) ^ ((1 : ℝ) / 2) =
          (10 : ℝ) ^ (-(5 : ℤ)) * d ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        · rw [show (10 : ℝ) ^ (-(10 : ℤ)) = ((10 : ℝ) ^ (-(5 : ℤ))) ^ 2 by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]; norm_num
      linarith only [hstep, heq]
    have hn_exp : (1 : ℝ) - ((α : ℝ) - 1) / (2 * (α : ℝ) - 1) = (α : ℝ) / (2 * (α : ℝ) - 1) := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (ne_of_gt h2α_pos)]; ring
    have hd_exp : d ^ ((3 : ℝ) / 2) * d = d ^ ((5 : ℝ) / 2) := by
      calc d ^ ((3 : ℝ) / 2) * d = d ^ ((3 : ℝ) / 2) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = d ^ ((3 : ℝ) / 2 + 1) := (Real.rpow_add hd_pos _ _).symm
        _ = d ^ ((5 : ℝ) / 2) := by norm_num
    have hn_combine : (n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1))) * (n : ℝ) =
        (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1)) := by
      calc (n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1))) * (n : ℝ)
          = (n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1))) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1)) + 1) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1)) := by congr 1; linarith only [hn_exp]
    calc (10 : ℝ) ^ (-(7 : ℤ)) * d ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1))
        = ((10 : ℝ) ^ (-(5 : ℤ)) * d ^ ((3 : ℝ) / 2)) *
          ((n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1)))) * (d * (n : ℝ) / 100) := by
          rw [show (10 : ℝ) ^ (-(7 : ℤ)) = (10 : ℝ) ^ (-(5 : ℤ)) / 100 by norm_num]
          have hrearr : (10 : ℝ) ^ (-(5 : ℤ)) * d ^ ((3 : ℝ) / 2) *
              (n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1))) * (d * (n : ℝ) / 100) =
              ((10 : ℝ) ^ (-(5 : ℤ)) / 100) * (d ^ ((3 : ℝ) / 2) * d) *
              ((n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1))) * (n : ℝ)) := by ring
          rw [hrearr, hd_exp, hn_combine]
      _ ≤ ((10 : ℝ) ^ (-(10 : ℤ)) * d ^ 3) ^ (((α : ℝ) - 1) / (2 * (α : ℝ) - 1)) *
          ((n : ℝ) ^ (-(((α : ℝ) - 1) / (2 * (α : ℝ) - 1)))) * (u₀ : ℝ) := by
          apply mul_le_mul _ hu₀_lb (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hnum_lb (by positivity)
      _ = x := by rw [← hρ_rewrite]
  -- Also x ≥ 1000 (since n^(α/(2α-1)) ≥ n^(1/2) ≥ 10^10 * d^(-5/2))!
  have hx_ge10 : 10 ≤ x := by
    have hexp_ge : (1 : ℝ) / 2 ≤ (α : ℝ) / (2 * (α : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by norm_num) h2α_pos]; linarith
    have hn_half : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge20]) hexp_ge
    have hprod_ge : (10 : ℝ) ^ 10 ≤ d ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : ((10 : ℝ) ^ 20) ^ ((1 : ℝ) / 2) ≤ (d ^ 5 * (n : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hd5n (by norm_num)
      have h2 : ((10 : ℝ) ^ 20) ^ ((1 : ℝ) / 2) = (10 : ℝ) ^ 10 := by
        rw [show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h3 : (d ^ 5 * (n : ℝ)) ^ ((1 : ℝ) / 2) = d ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (le_of_lt hd_pos)]; norm_num
      linarith only [h1, h2, h3]
    have h4 : (10 : ℝ) ^ (-(7 : ℤ)) * (10 : ℝ) ^ 10 ≤ x := by
      calc (10 : ℝ) ^ (-(7 : ℤ)) * (10 : ℝ) ^ 10
          ≤ (10 : ℝ) ^ (-(7 : ℤ)) * (d ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ ≤ (10 : ℝ) ^ (-(7 : ℤ)) * (d ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hn_half (by positivity)
        _ = (10 : ℝ) ^ (-(7 : ℤ)) * d ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1)) := by ring
        _ ≤ x := hx_lb
    have hnum : (10 : ℝ) ≤ (10 : ℝ) ^ (-(7 : ℤ)) * (10 : ℝ) ^ 10 := by norm_num
    linarith only [h4, hnum]
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := le_trans (by linarith only [hx_ge10]) (Nat.le_ceil x)
    exact_mod_cast this
  have hs_leU₀ : s ≤ U₀.card := by
    rw [hU₀_card]
    apply Nat.ceil_le.mpr
    have h1 : ρ ^ (α - 1) ≤ 1 := pow_le_one₀ (le_of_lt hρ0) hρ1
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) u₀]
  obtain ⟨S, hSU₀, hScard, hSna⟩ := snlem G U₀ ρ hρ0 hρ1 α s (by omega) hs1 hU₀_ind
    (Or.inr (by rw [hU₀_card])) hs_leU₀
  -- Bound nonAdjPairCount G S ≤ 8 * 10^(-14) * d^5 * n, hence 3 * M + 1 ≤ 10^(-12) * d^5 * n!
  have hM_ub : 3 * (nonAdjPairCount G S : ℝ) + 1 ≤ (10 : ℝ) ^ (-(12 : ℤ)) * d ^ 5 * (n : ℝ) := by
    have hs_ub : (s : ℝ) ≤ x + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith only [hx_ge10]))
    have hs_sq : (s : ℝ) ^ 2 ≤ 2 * x ^ 2 := by nlinarith only [hs_ub, hx_ge10]
    have hρ_s2 : ρ * (s : ℝ) ^ 2 ≤ 2 * B_val * (u₀ : ℝ) ^ 2 := by
      have h1 : ρ * (s : ℝ) ^ 2 ≤ ρ * (2 * x ^ 2) := mul_le_mul_of_nonneg_left hs_sq (le_of_lt hρ0)
      have h2 : ρ * (2 * x ^ 2) = 2 * (ρ ^ (2 * α - 1)) * (u₀ : ℝ) ^ 2 := by
        have hpow : ρ * (ρ ^ (α - 1)) ^ 2 = ρ ^ (2 * α - 1) := by
          rw [← pow_mul, ← pow_succ']
          congr 1; omega
        calc ρ * (2 * (ρ ^ (α - 1) * (u₀ : ℝ)) ^ 2)
            = 2 * (ρ * (ρ ^ (α - 1)) ^ 2) * (u₀ : ℝ) ^ 2 := by ring
          _ = 2 * ρ ^ (2 * α - 1) * (u₀ : ℝ) ^ 2 := by rw [hpow]
      rw [hρ_pow] at h2
      linarith only [h1, h2]
    have hu₀_sq : (u₀ : ℝ) ^ 2 ≤ (d * (n : ℝ) / 50) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hu₀_ub 2
    have hM_le : (nonAdjPairCount G S : ℝ) ≤ 2 * B_val * (d * (n : ℝ) / 50) ^ 2 := by
      calc (nonAdjPairCount G S : ℝ) ≤ ρ * (s : ℝ) ^ 2 := hSna
        _ ≤ 2 * B_val * (u₀ : ℝ) ^ 2 := hρ_s2
        _ ≤ 2 * B_val * (d * (n : ℝ) / 50) ^ 2 := mul_le_mul_of_nonneg_left hu₀_sq (by positivity)
    have hB_simp : 2 * B_val * (d * (n : ℝ) / 50) ^ 2 = (2 / 2500 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * d ^ 5 * (n : ℝ) := by
      dsimp only [B_val]; field_simp [ne_of_gt hn_pos]; ring
    rw [hB_simp] at hM_le
    have hcoeff : 3 * ((2 / 2500 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ))) + (10 : ℝ) ^ (-(20 : ℤ)) ≤ (10 : ℝ) ^ (-(12 : ℤ)) := by
      norm_num
    have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ (-(20 : ℤ)) * (d ^ 5 * (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hd5n (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-(20 : ℤ)))
      have heq : (10 : ℝ) ^ (-(20 : ℤ)) * (10 : ℝ) ^ 20 = (1 : ℝ) := by norm_num
      linarith only [hmul, heq]
    have hnn : (0 : ℝ) ≤ d ^ 5 * (n : ℝ) := by positivity
    have hcomb := mul_le_mul_of_nonneg_right hcoeff hnn
    have h3M : 3 * (nonAdjPairCount G S : ℝ) ≤ 3 * ((2 / 2500 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ))) * (d ^ 5 * (n : ℝ)) := by
      have hre : (2 / 2500 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * d ^ 5 * (n : ℝ) =
          ((2 / 2500 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ))) * (d ^ 5 * (n : ℝ)) := by ring
      linarith only [hM_le, hre]
    calc 3 * (nonAdjPairCount G S : ℝ) + 1
        ≤ 3 * ((2 / 2500 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ))) * (d ^ 5 * (n : ℝ)) +
          (10 : ℝ) ^ (-(20 : ℤ)) * (d ^ 5 * (n : ℝ)) := add_le_add h3M h1_le
      _ = (3 * ((2 / 2500 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ))) + (10 : ℝ) ^ (-(20 : ℤ))) * (d ^ 5 * (n : ℝ)) := by ring
      _ ≤ (10 : ℝ) ^ (-(12 : ℤ)) * (d ^ 5 * (n : ℝ)) := hcomb
      _ = (10 : ℝ) ^ (-(12 : ℤ)) * d ^ 5 * (n : ℝ) := by ring
  have hsubdiv : HasCliqueSubdivision G S.card := by
    apply greedy_subdivision_of_len4 G S U (hSU₀.trans hU₀U)
    intro u hu v hv huv _
    obtain ⟨F, hFcard, hFval, hFdisj⟩ := hU_paths u (hU₀U (hSU₀ hu)) v (hU₀U (hSU₀ hv)) huv
    refine ⟨F, ?_, hFval, hFdisj⟩
    have hle_r : (3 * nonAdjPairCount G S + 1 : ℝ) ≤ (F.card : ℝ) := by
      linarith only [hM_ub, hFcard]
    exact_mod_cast hle_r
  have hsig : s ≤ cliqueSubdivNum G := hScard ▸ le_cliqueSubdivNum hsubdiv
  have hc_le_d : c ^ ((5 : ℝ) / 2) ≤ d ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow (le_of_lt hc0) hd_ge (by norm_num)
  calc (10 : ℝ) ^ (-(7 : ℤ)) * c ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1))
      ≤ (10 : ℝ) ^ (-(7 : ℤ)) * d ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((α : ℝ) / (2 * (α : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hc_le_d (by positivity)
    _ ≤ x := hx_lb
    _ ≤ (s : ℝ) := Nat.le_ceil x
    _ ≤ (cliqueSubdivNum G : ℝ) := by exact_mod_cast hsig

/-- Lemma 4.1(ii) of Fox–Lee–Sudakov (adjusted for our `C_BT = 400` Bollobás–Thomason constant):
For `0 < c ≤ 1`, `n ≥ 10^20 * c^(-5)`, `a ≥ 2`, `d ≥ c / (a * log a)`,
`Real.sqrt (c / 4000) * Real.sqrt (n / (a * log a)) ≤ cliqueSubdivNum G`. -/
lemma fls_dense_ii {V : Type*} [Fintype V] (G : SimpleGraph V) (c a : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (ha2 : 2 ≤ a)
    (hn : (10 : ℝ) ^ 20 * c⁻¹ ^ 5 ≤ (Fintype.card V : ℝ))
    (hd_ge : c / (a * Real.log a) ≤ edgeDensity G) :
    Real.sqrt (c / 4000) * Real.sqrt ((Fintype.card V : ℝ) / (a * Real.log a)) ≤
      (cliqueSubdivNum G : ℝ) := by
  set n := Fintype.card V
  have hcinv_ge1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc0).mpr hc1
  have hn_ge20 : (10 : ℝ) ^ 20 ≤ (n : ℝ) := by
    have : (1 : ℝ) ≤ c⁻¹ ^ 5 := one_le_pow₀ hcinv_ge1
    nlinarith only [hn, this]
  have hn_pos_nat : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge20]
    exact_mod_cast this
  haveI : Nonempty V := Fintype.card_pos_iff.mp hn_pos_nat
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith only [ha2])
  have haloga_pos : 0 < a * Real.log a := by positivity
  set X : ℝ := Real.sqrt (c / 4000) * Real.sqrt ((n : ℝ) / (a * Real.log a))
  by_cases hX1 : X ≤ 1
  · have h1 : (1 : ℝ) ≤ (cliqueSubdivNum G : ℝ) := by exact_mod_cast cliqueSubdivNum_pos G
    linarith only [hX1, h1]
  push Not at hX1
  set t : ℕ := ⌈X⌉₊
  have ht_le : (t : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ X)
    linarith only [this, hX1]
  have hX_sq : X ^ 2 = (c / 4000) * ((n : ℝ) / (a * Real.log a)) := by
    dsimp only [X]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hedges_r : (400 * (t : ℝ) ^ 2 * (n : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
    have hn2 : ¬ n ≤ 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge20]
      have : 2 ≤ n := by exact_mod_cast this
      omega
    have hed_eq : edgeDensity G = (G.edgeFinset.card : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by
      unfold edgeDensity; rw [if_neg hn2]
    have hch_eq : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have hch_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge20]
      nlinarith only [this]
    have he_ge : c / (a * Real.log a) * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ (G.edgeFinset.card : ℝ) := by
      rw [hed_eq, hch_eq, le_div_iff₀ hch_pos] at hd_ge
      exact hd_ge
    have hn1_ge : (9 : ℝ) / 10 * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith only [hn_ge20]
    have ht_sq : (t : ℝ) ^ 2 ≤ 4 * X ^ 2 := by nlinarith only [ht_le, hX1]
    have hstep1 : 400 * (t : ℝ) ^ 2 * (n : ℝ) ≤ (2 / 5 : ℝ) * (c / (a * Real.log a)) * (n : ℝ) ^ 2 := by
      have h1 : 400 * (t : ℝ) ^ 2 * (n : ℝ) ≤ 400 * (4 * X ^ 2) * (n : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge20]
        nlinarith only [ht_sq, this]
      have h2 : 400 * (4 * X ^ 2) * (n : ℝ) = (2 / 5 : ℝ) * (c / (a * Real.log a)) * (n : ℝ) ^ 2 := by
        rw [hX_sq]; ring
      linarith only [h1, h2]
    have hstep2 : (2 / 5 : ℝ) * (c / (a * Real.log a)) * (n : ℝ) ^ 2 ≤
        c / (a * Real.log a) * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      have hnn : 0 ≤ c / (a * Real.log a) * (n : ℝ) := by positivity
      have h1 : (2 / 5 : ℝ) * (n : ℝ) ≤ ((n : ℝ) - 1) / 2 := by linarith only [hn1_ge]
      have := mul_le_mul_of_nonneg_left h1 hnn
      linarith only [this]
    linarith only [hstep1, hstep2, he_ge]
  have hedges_nat : 400 * t ^ 2 * n ≤ G.edgeFinset.card := by exact_mod_cast hedges_r
  have hsubdiv : HasCliqueSubdivision G t := bollobas_thomason G t hn_pos_nat hedges_nat
  have hsig : t ≤ cliqueSubdivNum G := le_cliqueSubdivNum hsubdiv
  exact le_trans (Nat.le_ceil X) (by exact_mod_cast hsig)

/-! ### 3. Lemma 4.3 (Sparse Case — Strong Induction on `n`) -/

set_option maxHeartbeats 800000 in
/-- Lemma 4.3 of Fox–Lee–Sudakov:
For any finite graph `G` with `n` vertices, edge density `d`, and independence number `α`:
if `2 * α ≤ n`, `d ≤ 10^(-20)`, and `d * α * log (1 / d) ≤ log n / 100`, then
`(1 / 50) * d^4 * n^(1/2 + 1 / (40 * d * α)) ≤ cliqueSubdivNum G`. -/
lemma fls_sparse : ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ m →
    2 * indepNumNat G ≤ Fintype.card V →
    edgeDensity G ≤ (10 : ℝ) ^ (-(20 : ℤ)) →
    edgeDensity G * (indepNumNat G : ℝ) * Real.log (1 / edgeDensity G) ≤
      Real.log (Fintype.card V : ℝ) / 100 →
    (1 / 50 : ℝ) * (edgeDensity G) ^ 4 *
      (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * edgeDensity G * (indepNumNat G : ℝ))) ≤
      (cliqueSubdivNum G : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro V _ G hm _ _ _
    have hn0 : Fintype.card V = 0 := by omega
    have hd0 : edgeDensity G = 0 := by unfold edgeDensity; rw [if_pos (by omega)]
    rw [hd0]; simp
  | succ m ihm =>
    intro V _ G hm hα_half hd_ub hlog_cond
    set n := Fintype.card V
    set d := edgeDensity G
    set α := indepNumNat G
    by_cases hn1 : n ≤ 1
    · have hd0 : d = 0 := by unfold d edgeDensity; rw [if_pos hn1]
      rw [hd0]; simp
    have hn2 : 2 ≤ n := by omega
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hα_pos : 1 ≤ α := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have h1 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
        intro a ha b hb hab _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact False.elim (hab (ha.trans hb.symm))
      exact h1.card_le_indepNum
    have hα_pos_r : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
    -- By Turán's theorem, 1 / (2α) ≤ d, so d > 0 and d * α ≥ 1/2!
    have hd_turan : 1 / (2 * (α : ℝ)) ≤ d := turan_density G hn2 (by omega)
    have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_turan
    have hdα_ge : (1 : ℝ) / 2 ≤ d * (α : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hd_turan (le_of_lt hα_pos_r)
      have h2 : 1 / (2 * (α : ℝ)) * (α : ℝ) = 1 / 2 := by field_simp [ne_of_gt hα_pos_r]
      linarith only [h1, h2]
    -- Initial Case 1: d < n^(-1/4) ⇒ target ≤ 1 ≤ cliqueSubdivNum G!
    by_cases hd_small : d < (n : ℝ) ^ (-(1 : ℝ) / 4)
    · have hd4 : d ^ 4 ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
        have h1 : d ^ 4 ≤ ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 :=
          pow_le_pow_left₀ (le_of_lt hd_pos) (le_of_lt hd_small) 4
        have h2 : ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 = (n : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
        linarith only [h1, h2]
      have hexp : (1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ)) ≤ 1 := by
        have h1 : 1 / (40 * d * (α : ℝ)) ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hdα_ge]
        linarith only [h1]
      have hnr : (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤ (n : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) hexp
        rwa [Real.rpow_one] at this
      have hprod : d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤ 1 := by
        calc d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ)))
            ≤ (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) := mul_le_mul hd4 hnr (by positivity) (by positivity)
          _ = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt hn_pos)]
      have hsig : (1 : ℝ) ≤ (cliqueSubdivNum G : ℝ) := by exact_mod_cast cliqueSubdivNum_pos G
      nlinarith only [hprod, hsig]
    push Not at hd_small
    -- Hence n ≥ d^(-4) ≥ 10^80!
    have hn_ge80 : (10 : ℝ) ^ 80 ≤ (n : ℝ) := by
      have h1 : (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ (10 : ℝ) ^ (-(20 : ℤ)) := le_trans hd_small hd_ub
      have h2 : (10 : ℝ) ^ 20 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have hinv := (inv_le_inv₀ (by norm_num : (0 : ℝ) < (10 : ℝ) ^ (-(20 : ℤ))) (Real.rpow_pos_of_pos hn_pos _)).mpr h1
        have hl : ((10 : ℝ) ^ (-(20 : ℤ)))⁻¹ = (10 : ℝ) ^ 20 := by norm_num
        have hr : ((n : ℝ) ^ (-(1 : ℝ) / 4))⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_neg (le_of_lt hn_pos)]; norm_num
        linarith only [hinv, hl, hr]
      have h3 := pow_le_pow_left₀ (by positivity) h2 4
      have h4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
      have h5 : ((10 : ℝ) ^ 20) ^ 4 = (10 : ℝ) ^ 80 := by norm_num
      linarith only [h3, h4, h5]
    -- Initial Case 2: 16 * α > n ⇒ Bollobás–Thomason beats target easily!
    by_cases hα_big : n < 16 * α
    · set target : ℝ := (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ)))
      by_cases ht1 : target ≤ 1
      · have h1 : (1 : ℝ) ≤ (cliqueSubdivNum G : ℝ) := by exact_mod_cast cliqueSubdivNum_pos G
        linarith only [ht1, h1]
      push Not at ht1
      -- Show n^(1/(40 d α)) ≤ 3 (since 40 d α ≥ (5/2) n^(3/4) and log n ≤ 4 n^(1/4))!
      have h40dα : (5 : ℝ) / 2 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ 40 * d * (α : ℝ) := by
        have hαr : (n : ℝ) / 16 ≤ (α : ℝ) := by
          have : (n : ℝ) < 16 * (α : ℝ) := by exact_mod_cast hα_big
          linarith only [this]
        have h1 : (n : ℝ) ^ (-(1 : ℝ) / 4) * ((n : ℝ) / 16) ≤ d * (α : ℝ) :=
          mul_le_mul hd_small hαr (by positivity) (le_of_lt hd_pos)
        have h2 : (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
          calc (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (-(1 : ℝ) / 4 + 1) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
        nlinarith only [h1, h2]
      have hn_small_pow : (n : ℝ) ^ (1 / (40 * d * (α : ℝ))) ≤ 3 := by
        rw [Real.rpow_def_of_pos hn_pos]
        have hlog_ub : Real.log (n : ℝ) * (1 / (40 * d * (α : ℝ))) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          have hl := log_le_four_rpow_quarter (by linarith only [hn_ge2])
          have hn12 : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
            have h1 : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by norm_num) (by linarith only [hn_ge80]) (by norm_num)
            have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith only [h1, h2]
          have h34 : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have h4 : 4 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (5 : ℝ) / 2 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
            nlinarith only [hn12, h34, Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4)]
          linarith only [hl, h4, h40dα]
        calc Real.exp (Real.log (n : ℝ) * (1 / (40 * d * (α : ℝ))))
            ≤ Real.exp 1 := Real.exp_le_exp.mpr hlog_ub
          _ ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have htarget_ub : target ≤ (3 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        dsimp only [target]
        rw [Real.rpow_add hn_pos]
        have := mul_le_mul_of_nonneg_left hn_small_pow (by positivity : (0 : ℝ) ≤ (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2))
        linarith only [this]
      set t : ℕ := ⌈target⌉₊
      have ht_le : (t : ℝ) ≤ 2 * target := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ target)
        linarith only [this, ht1]
      have hedges_r : 400 * (t : ℝ) ^ 2 * (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
        have ht_sq : (t : ℝ) ^ 2 ≤ (36 / 2500 : ℝ) * d ^ 8 * (n : ℝ) := by
          have h1 : (t : ℝ) ≤ (6 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [ht_le, htarget_ub]
          have h2 := pow_le_pow_left₀ (Nat.cast_nonneg t) h1 2
          have h3 : ((6 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (36 / 2500 : ℝ) * d ^ 8 * (n : ℝ) := by
            have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
            rw [mul_pow, mul_pow, hsq]; ring
          linarith only [h2, h3]
        have hed_eq : d = (G.edgeFinset.card : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by
          unfold d edgeDensity; rw [if_neg (by omega)]
        have hch_eq : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
          rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have he_eq : (G.edgeFinset.card : ℝ) = d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
          rw [hed_eq, hch_eq, div_mul_cancel₀ _ (by nlinarith only [hn_ge2])]
        have hd7 : 6 * d ^ 7 ≤ (1 : ℝ) / 4 := by
          have h1 : d ^ 7 ≤ ((10 : ℝ) ^ (-(20 : ℤ))) ^ 7 := pow_le_pow_left₀ (le_of_lt hd_pos) hd_ub 7
          have h2 : (6 : ℝ) * ((10 : ℝ) ^ (-(20 : ℤ))) ^ 7 ≤ 1 / 4 := by norm_num
          exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)) h2
        have hstep1 : 400 * (t : ℝ) ^ 2 * (n : ℝ) ≤ 6 * d ^ 8 * (n : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_sq (by norm_num : (0 : ℝ) ≤ 400)) (le_of_lt hn_pos)
          have h2 : 400 * ((36 / 2500 : ℝ) * d ^ 8 * (n : ℝ)) * (n : ℝ) ≤ 6 * d ^ 8 * (n : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ d ^ 8 * (n : ℝ) ^ 2 := by positivity
            nlinarith only [this]
          linarith only [h1, h2]
        have hstep2 : 6 * d ^ 8 * (n : ℝ) ^ 2 ≤ d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
          have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith only [hn_ge2]
          have h2 : 6 * d ^ 8 ≤ d / 4 := by
            have := mul_le_mul_of_nonneg_left hd7 (le_of_lt hd_pos)
            have heq : d * (6 * d ^ 7) = 6 * d ^ 8 := by ring
            linarith only [this, heq]
          have h3 : (d / 4) * (n : ℝ) ^ 2 ≤ d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
            have hnn : 0 ≤ d * (n : ℝ) := by positivity
            nlinarith only [h1, hnn]
          nlinarith only [h2, h3, sq_nonneg (n : ℝ)]
        linarith only [hstep1, hstep2, he_eq]
      have hsub := bollobas_thomason G t (by omega) (by exact_mod_cast hedges_r)
      exact le_trans (Nat.le_ceil target) (by exact_mod_cast le_cliqueSubdivNum hsub)
    -- Main inductive step: 16 * α ≤ n, d ≥ n^(-1/4), n ≥ 10^80!
    push Not at hα_big
    -- Step A: Low-degree vertex set V' = {v | deg(v) ≤ 2 d n} has |V'| ≥ n / 2!
    let V' : Finset V := Finset.univ.filter (fun v => ((Finset.univ.filter (G.Adj v)).card : ℝ) ≤ 2 * d * (n : ℝ))
    have hV'_lb : (n : ℝ) / 2 ≤ (V'.card : ℝ) := by
      have hhand : ∑ v : V, (Finset.univ.filter (G.Adj v)).card = 2 * G.edgeFinset.card := by
        have hdeg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = G.degree v := fun v => by
          rw [SimpleGraph.degree, SimpleGraph.neighborFinset]; congr 1; ext w; simp [mem_neighborSet]
        simp_rw [hdeg]
        exact G.sum_degrees_eq_twice_card_edges
      have h2e : (2 * G.edgeFinset.card : ℝ) ≤ d * (n : ℝ) ^ 2 := by
        have hed_eq : d = (G.edgeFinset.card : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by
          unfold d edgeDensity; rw [if_neg (by omega)]
        have hch_eq : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
          rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have he_eq : (G.edgeFinset.card : ℝ) = d * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
          rw [hed_eq, hch_eq, div_mul_cancel₀ _ (by nlinarith only [hn_ge2])]
        nlinarith only [he_eq, hd_pos, hn_pos]
      have hhi : ((Finset.univ \ V').card : ℝ) * (2 * d * (n : ℝ)) ≤ d * (n : ℝ) ^ 2 := by
        calc ((Finset.univ \ V').card : ℝ) * (2 * d * (n : ℝ))
            = ∑ _v ∈ Finset.univ \ V', (2 * d * (n : ℝ)) := by simp
          _ ≤ ∑ v ∈ Finset.univ \ V', ((Finset.univ.filter (G.Adj v)).card : ℝ) := by
              apply Finset.sum_le_sum; intro v hv
              have hnot := (Finset.mem_sdiff.mp hv).2
              simp only [V', Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact le_of_lt hnot
          _ ≤ ∑ v : V, ((Finset.univ.filter (G.Adj v)).card : ℝ) := by
              apply Finset.sum_le_univ_sum_of_nonneg; intro v; positivity
          _ = (2 * G.edgeFinset.card : ℝ) := by exact_mod_cast hhand
          _ ≤ d * (n : ℝ) ^ 2 := h2e
      have hhi_le : ((Finset.univ \ V').card : ℝ) ≤ (n : ℝ) / 2 := by
        have hdn_pos : 0 < 2 * d * (n : ℝ) := by positivity
        nlinarith only [hhi, hdn_pos]
      have hpart : (V'.card : ℝ) + ((Finset.univ \ V').card : ℝ) = (n : ℝ) := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V')
        rw [Finset.card_univ] at this
        have : ((Finset.univ \ V').card : ℝ) + (V'.card : ℝ) = (n : ℝ) := by exact_mod_cast this
        linarith only [this]
      linarith only [hhi_le, hpart]
    -- Step B: Maximum independent set I in G[V']
    obtain ⟨I_sub, hI_ind_sub, hI_card_sub⟩ := exists_max_indepSet (G.induce (V' : Set V))
    let I : Finset V := I_sub.image Subtype.val
    have hIV' : I ⊆ V' := fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.prop
    have hI_card : I.card = indepNumNat (G.induce (V' : Set V)) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hI_card_sub]
    have hI_ind : G.IsIndepSet (I : Set V) := by
      intro a ha b hb hab hadj
      simp only [I, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
      exact hI_ind_sub ha' hb' (fun h => hab (congrArg Subtype.val h)) hadj
    have hI_le_α : I.card ≤ α := hI_ind.card_le_indepNum
    have hI_pos : 1 ≤ I.card := by
      have hV'ne : V'.Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < (V'.card : ℝ) := by linarith only [hV'_lb, hn_ge2]
        exact_mod_cast this)
      obtain ⟨v₀, hv₀⟩ := hV'ne
      have h1 : (G.induce (V' : Set V)).IsIndepSet (({⟨v₀, hv₀⟩} : Finset ↥V') : Set ↥V') := by
        intro a ha b hb hab _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact False.elim (hab (ha.trans hb.symm))
      rw [hI_card]; exact h1.card_le_indepNum
    have hI_max_V' : ∀ J : Finset V, J ⊆ V' → G.IsIndepSet (J : Set V) → J.card ≤ I.card := by
      intro J hJV' hJind
      let Jsub : Finset ↥V' := Finset.univ.filter (fun x => x.val ∈ J)
      have hJsub_card : Jsub.card = J.card := by
        apply Finset.card_bij (fun x _ => x.val)
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, hJV' hv⟩, by simp [Jsub, hv], rfl⟩
      have hJsub_ind : (G.induce (V' : Set V)).IsIndepSet (Jsub : Set ↥V') := by
        intro a ha b hb hab hadj
        exact hJind (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (fun h => hab (Subtype.ext h)) hadj
      rw [hI_card, ← hJsub_card]; exact hJsub_ind.card_le_indepNum
    -- Step C: X = {v ∈ V' \ I | 8 * d * |I| < |N(v) ∩ I|}, |X| ≤ n / 4, V'' = (V' \ I) \ X has |V''| ≥ n / 8!
    let X : Finset V := (V' \ I).filter (fun v => 8 * d * (I.card : ℝ) < ((I.filter (G.Adj v)).card : ℝ))
    have hX_ub : (X.card : ℝ) ≤ (n : ℝ) / 4 := by
      have hdouble : (X.card : ℝ) * (8 * d * (I.card : ℝ)) ≤ (I.card : ℝ) * (2 * d * (n : ℝ)) := by
        have hsum_eq : ∑ v ∈ X, (I.filter (G.Adj v)).card = ∑ w ∈ I, (X.filter (G.Adj w)).card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro v _
          simp [SimpleGraph.adj_comm]
        calc (X.card : ℝ) * (8 * d * (I.card : ℝ))
            = ∑ _v ∈ X, (8 * d * (I.card : ℝ)) := by simp
          _ ≤ ∑ v ∈ X, ((I.filter (G.Adj v)).card : ℝ) := by
              apply Finset.sum_le_sum; intro v hv; exact le_of_lt (Finset.mem_filter.mp hv).2
          _ = ∑ w ∈ I, ((X.filter (G.Adj w)).card : ℝ) := by exact_mod_cast hsum_eq
          _ ≤ ∑ w ∈ I, ((Finset.univ.filter (G.Adj w)).card : ℝ) := by
              apply Finset.sum_le_sum; intro w _
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ X))
          _ ≤ ∑ _w ∈ I, (2 * d * (n : ℝ)) := by
              apply Finset.sum_le_sum; intro w hw
              exact (Finset.mem_filter.mp (hIV' hw)).2
          _ = (I.card : ℝ) * (2 * d * (n : ℝ)) := by simp
      have hpos_f : 0 < 8 * d * (I.card : ℝ) := by
        have : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_pos
        positivity
      nlinarith only [hdouble, hpos_f]
    let V'' : Finset V := (V' \ I) \ X
    have hV''_sub_V' : V'' ⊆ V' := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hV''_disj_I : Disjoint V'' I := Disjoint.mono_left Finset.sdiff_subset disjoint_sdiff_self_left
    have hV''_lb : (n : ℝ) / 8 ≤ (V''.card : ℝ) := by
      have h1 : V''.card + X.card = (V' \ I).card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have h2 : (V' \ I).card + I.card = V'.card := Finset.card_sdiff_add_card_eq_card hIV'
      have h1r : (V''.card : ℝ) + (X.card : ℝ) + (I.card : ℝ) = (V'.card : ℝ) := by exact_mod_cast (by omega : V''.card + X.card + I.card = V'.card)
      have hIr : (I.card : ℝ) ≤ (n : ℝ) / 16 := by
        have : 16 * (I.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 * I.card ≤ n)
        linarith only [this]
      linarith only [h1r, hV'_lb, hX_ub, hIr]
    have hV''_le_m : V''.card ≤ m := by
      have hlt : V''.card < n := by
        have hsub : V'' ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
          exact Finset.disjoint_left.mp hV''_disj_I (h.symm ▸ Finset.mem_univ i₀) hi₀⟩
        simpa using Finset.card_lt_card hsub
      omega
    -- Induced subgraph G'' = G.induce V''
    let G'' : SimpleGraph ↥V'' := G.induce (V'' : Set V)
    set n' : ℕ := Fintype.card ↥V''
    have hn'_eq : n' = V''.card := Fintype.card_coe V''
    set d' : ℝ := edgeDensity G''
    set α' : ℕ := indepNumNat G''
    have hα'_le : α' ≤ α := by
      obtain ⟨J, hJind, hJcard⟩ := exists_max_indepSet G''
      dsimp only [α']; rw [← hJcard]
      let J' : Finset V := J.image Subtype.val
      have hJ'ind : G.IsIndepSet (J' : Set V) := by
        intro a ha b hb hab hadj
        simp only [J', Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
        rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
        exact hJind ha' hb' (fun h => hab (congrArg Subtype.val h)) hadj
      rw [← Finset.card_image_of_injective J Subtype.val_injective]
      exact hJ'ind.card_le_indepNum
    have hsig_mono : cliqueSubdivNum G'' ≤ cliqueSubdivNum G := cliqueSubdivNum_induce_le G V''
    have hn'_lb : (n : ℝ) / 8 ≤ (n' : ℝ) := by rw [hn'_eq]; exact hV''_lb
    have hn'_ge2 : 2 ≤ n' := by
      have : (2 : ℝ) ≤ (n' : ℝ) := by linarith only [hn'_lb, hn_ge80]
      exact_mod_cast this
    have hα'_half : 2 * α' ≤ n' := by
      have h1 : (2 * α' : ℝ) ≤ (n' : ℝ) := by
        have h2 : (α' : ℝ) ≤ (n : ℝ) / 16 := by
          have : 16 * (α' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 * α' ≤ n)
          linarith only [this]
        linarith only [h2, hn'_lb]
      exact_mod_cast h1
    have hd'_turan : 1 / (2 * (α' : ℝ)) ≤ d' := turan_density G'' hn'_ge2 (by omega)
    have hα'_pos : 1 ≤ α' := by
      haveI : Nonempty ↥V'' := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := ‹Nonempty ↥V''›
      have h1 : G''.IsIndepSet (({v₀} : Finset ↥V'') : Set ↥V'') := by
        intro a ha b hb hab _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact False.elim (hab (ha.trans hb.symm))
      exact h1.card_le_indepNum
    have hd'_pos : 0 < d' := lt_of_lt_of_le (by positivity) hd'_turan
    have hd'α'_ge : (1 : ℝ) / 2 ≤ d' * (α' : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hd'_turan (by positivity : (0 : ℝ) ≤ (α' : ℝ))
      have h2 : 1 / (2 * (α' : ℝ)) * (α' : ℝ) = 1 / 2 := by field_simp
      linarith only [h1, h2]
    -- Split into Case 1 (d' ≤ d / 10) vs Case 2 (d / 10 < d')!
    by_cases hcase1 : d' ≤ d / 10
    · -- CASE 1: Apply IH to G''!
      have hd'_ub : d' ≤ (10 : ℝ) ^ (-(20 : ℤ)) := by linarith only [hcase1, hd_ub, hd_pos]
      have hd10_exp : d / 10 ≤ Real.exp (-1) := by
        have h1 : d / 10 ≤ (10 : ℝ) ^ (-(20 : ℤ)) / 10 := div_le_div_of_nonneg_right hd_ub (by norm_num)
        have h1' : (10 : ℝ) ^ (-(20 : ℤ)) / 10 ≤ 1 / 3 := by norm_num
        have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos 1) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
        exact le_trans h1 (le_trans h1' h2)
      have hlog_1d : 40 ≤ Real.log (1 / d) := by
        have h1 : (10 : ℝ) ^ 20 ≤ 1 / d := by
          rw [le_div_iff₀ hd_pos]
          have hmul := mul_le_mul_of_nonneg_left hd_ub (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 20)
          have heq : (10 : ℝ) ^ 20 * (10 : ℝ) ^ (-(20 : ℤ)) = 1 := by norm_num
          linarith only [hmul, heq]
        have h2 : Real.exp 40 ≤ (10 : ℝ) ^ 20 := by
          have he2 : Real.exp 2 ≤ 10 := by
            have h := Real.exp_one_lt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith only [h, Real.exp_pos 1]
          have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 2)) he2 20
          rw [← Real.exp_nat_mul] at hpow
          have h40 : Real.exp 40 = Real.exp (((20 : ℕ) : ℝ) * 2) := by congr 1; norm_num
          rw [h40]; exact hpow
        calc (40 : ℝ) = Real.log (Real.exp 40) := (Real.log_exp 40).symm
          _ ≤ Real.log (1 / d) := Real.log_le_log (Real.exp_pos 40) (le_trans h2 h1)
      have hlog_n : 100 ≤ Real.log (n : ℝ) := by
        have h2 : Real.exp 100 ≤ (10 : ℝ) ^ 80 := by
          have he2 : Real.exp 2 ≤ 10 := by
            have h := Real.exp_one_lt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith only [h, Real.exp_pos 1]
          have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 2)) he2 50
          rw [← Real.exp_nat_mul] at hpow
          have h50 : (10 : ℝ) ^ 50 ≤ (10 : ℝ) ^ 80 := by norm_num
          norm_num at hpow; linarith only [hpow, h50]
        calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 100) (le_trans h2 hn_ge80)
      have hlog_n' : Real.log (n : ℝ) / 2 ≤ Real.log (n' : ℝ) := by
        have h1 : Real.log ((n : ℝ) / 8) ≤ Real.log (n' : ℝ) := Real.log_le_log (by positivity) hn'_lb
        rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at h1
        have hlog8 : Real.log 8 ≤ 8 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
        linarith only [h1, hlog8, hlog_n]
      have hlog_cond' : d' * (α' : ℝ) * Real.log (1 / d') ≤ Real.log (n' : ℝ) / 100 := by
        have hmono := mul_log_inv_mono hd'_pos hcase1 hd10_exp
        have hαr : (α' : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα'_le
        have hlog10 : Real.log (1 / (d / 10)) ≤ 2 * Real.log (1 / d) := by
          have heq : 1 / (d / 10) = 10 * (1 / d) := by field_simp [ne_of_gt hd_pos]
          rw [heq, Real.log_mul (by norm_num) (by positivity)]
          have hl10 : Real.log 10 ≤ 10 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
          linarith only [hl10, hlog_1d]
        have hstep1 : d' * Real.log (1 / d') ≤ (d / 5) * Real.log (1 / d) := by
          have := mul_le_mul_of_nonneg_left hlog10 (by positivity : (0 : ℝ) ≤ d / 10)
          linarith only [hmono, this]
        have hstep2 : d' * (α' : ℝ) * Real.log (1 / d') ≤ d * (α : ℝ) * Real.log (1 / d) / 2 := by
          have h1 : d' * (α' : ℝ) * Real.log (1 / d') = (α' : ℝ) * (d' * Real.log (1 / d')) := by ring
          have h2 : (α' : ℝ) * (d' * Real.log (1 / d')) ≤ (α : ℝ) * ((d / 5) * Real.log (1 / d)) :=
            mul_le_mul hαr hstep1 (by
              have h1 : (10 : ℝ) ^ (-(20 : ℤ)) ≤ 1 := by norm_num
              have : 0 ≤ Real.log (1 / d') := Real.log_nonneg ((one_le_div hd'_pos).mpr (by linarith only [hd'_ub, h1]))
              exact mul_nonneg (le_of_lt hd'_pos) this) (le_of_lt hα_pos_r)
          have hnn : 0 ≤ d * (α : ℝ) * Real.log (1 / d) := by nlinarith only [hdα_ge, hlog_1d]
          linarith only [h1, h2, hnn]
        linarith only [hstep2, hlog_cond, hlog_n']
      have hIH := ihm G'' (by change n' ≤ m; rw [hn'_eq]; exact hV''_le_m) hα'_half hd'_ub hlog_cond'
      -- Show IH bound ≥ target!
      set q : ℝ := d' / d
      have hq_pos : 0 < q := div_pos hd'_pos hd_pos
      have hq_le : q ≤ 1 / 10 := (div_le_iff₀ hd_pos).mpr (by linarith only [hcase1])
      have hd'_eq : d' = q * d := (div_mul_cancel₀ d' (ne_of_gt hd_pos)).symm
      have hexp'_le1 : (1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ)) ≤ 1 := by
        have : 1 / (40 * d' * (α' : ℝ)) ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hd'α'_ge]
        linarith only [this]
      have hn'_rpow : (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) / 8 ≤
          (n' : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) := by
        have h1 : ((n : ℝ) / 8) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) ≤
            (n' : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hn'_lb (by positivity)
        rw [Real.div_rpow (le_of_lt hn_pos) (by norm_num)] at h1
        have h8 : (8 : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) ≤ 8 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hexp'_le1
          rwa [Real.rpow_one] at this
        have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) / 8 ≤
            (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) /
            (8 : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h8
        linarith only [h1, hdiv]
      have hα_exp : (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * (q * d) * (α : ℝ))) ≤
          (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2])
        have h1 : 40 * d' * (α' : ℝ) ≤ 40 * (q * d) * (α : ℝ) := by
          rw [hd'_eq]
          have hαr : (α' : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα'_le
          have hnn : 0 ≤ 40 * (q * d) := by positivity
          nlinarith only [hαr, hnn]
        have h2 := one_div_le_one_div_of_le (by positivity) h1
        linarith only [h2]
      -- Compare q^4 / 8 * n^(1/(40 d α) * (1/q - 1)) ≥ 1!
      have hboost : 1 ≤ q ^ 4 / 8 * (n : ℝ) ^ (1 / (40 * d * (α : ℝ)) * (1 / q - 1)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        have hlog_ratio : 100 ≤ Real.log (n : ℝ) / (40 * d * (α : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 40 * (d * (α : ℝ)) ≤ d * (α : ℝ) * Real.log (1 / d) := by
            have := mul_le_mul_of_nonneg_left hlog_1d (by positivity : (0 : ℝ) ≤ d * (α : ℝ))
            linarith only [this]
          linarith only [h1, hlog_cond]
        set t := 1 / q
        have ht10 : 10 ≤ t := by
          rw [show (10 : ℝ) = 1 / (1 / 10) by norm_num]
          exact one_div_le_one_div_of_le hq_pos hq_le
        have hlogt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have hlog8 : Real.log 8 ≤ 8 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
        have hexp_ge : Real.log (8 * t ^ 4) ≤ Real.log (n : ℝ) * (1 / (40 * d * (α : ℝ)) * (t - 1)) := by
          have hl : Real.log (8 * t ^ 4) = Real.log 8 + 4 * Real.log t := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
          have hr : Real.log (n : ℝ) * (1 / (40 * d * (α : ℝ)) * (t - 1)) =
              (Real.log (n : ℝ) / (40 * d * (α : ℝ))) * (t - 1) := by ring
          rw [hl, hr]
          have hmul : 100 * (t - 1) ≤ (Real.log (n : ℝ) / (40 * d * (α : ℝ))) * (t - 1) :=
            mul_le_mul_of_nonneg_right hlog_ratio (by linarith only [ht10])
          linarith only [hlog8, hlogt, ht10, hmul]
        have he := Real.exp_le_exp.mpr hexp_ge
        rw [Real.exp_log (by positivity)] at he
        have hq4 : q ^ 4 / 8 = (8 * t ^ 4)⁻¹ := by dsimp only [t]; field_simp [ne_of_gt hq_pos]
        rw [hq4]
        have hmul := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ (8 * t ^ 4)⁻¹)
        rw [inv_mul_cancel₀ (by positivity)] at hmul
        exact hmul
      have hcomb : (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤
          (1 / 50 : ℝ) * d' ^ 4 * (n' : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) := by
        have hsplit : (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * (q * d) * (α : ℝ))) =
            (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) *
            (n : ℝ) ^ (1 / (40 * d * (α : ℝ)) * (1 / q - 1)) := by
          rw [← Real.rpow_add hn_pos]; congr 1
          field_simp [ne_of_gt hq_pos, ne_of_gt hd_pos, ne_of_gt hα_pos_r]; ring
        have h1 : (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤
            (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) *
            (q ^ 4 / 8 * (n : ℝ) ^ (1 / (40 * d * (α : ℝ)) * (1 / q - 1))) :=
          le_mul_of_one_le_right (by positivity) hboost
        have h2 : (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) *
            (q ^ 4 / 8 * (n : ℝ) ^ (1 / (40 * d * (α : ℝ)) * (1 / q - 1))) =
            (1 / 50 : ℝ) * d' ^ 4 * ((n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * (q * d) * (α : ℝ))) / 8) := by
          rw [hsplit, hd'_eq]; ring
        have h3 : (1 / 50 : ℝ) * d' ^ 4 * ((n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * (q * d) * (α : ℝ))) / 8) ≤
            (1 / 50 : ℝ) * d' ^ 4 * (n' : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d' * (α' : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans (div_le_div_of_nonneg_right hα_exp (by norm_num)) hn'_rpow
        linarith only [h1, h2, h3]
      exact le_trans hcomb (le_trans hIH (by exact_mod_cast hsig_mono))
    · -- CASE 2: d / 10 < d' ⇒ DRC + ES + snlem + greedy length-4 routing!
      push Not at hcase1
      -- Step 2.1: DRC on G''
      have hd'2n' : 6400 ≤ d' ^ 2 * (n' : ℝ) := by
        have hd2 : d ^ 2 / 100 ≤ d' ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) (le_of_lt hcase1) 2
          linarith only [this]
        have hn12 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ d ^ 2 * (n : ℝ) := by
          have h1 := pow_le_pow_left₀ (by positivity) hd_small 2
          have h2 : ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
          have h3 : (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
            calc (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(1 : ℝ) / 2 + 1) := (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
          have h4 := mul_le_mul_of_nonneg_right (by linarith only [h1, h2] : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ d ^ 2) (le_of_lt hn_pos)
          linarith only [h3, h4]
        have hn40 : (10 : ℝ) ^ 40 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1 := Real.rpow_le_rpow (by positivity) hn_ge80 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h2 : ((10 : ℝ) ^ 80) ^ ((1 : ℝ) / 2) = (10 : ℝ) ^ 40 := by
            rw [show (10 : ℝ) ^ 80 = ((10 : ℝ) ^ 40) ^ 2 by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          linarith only [h1, h2]
        have hmul := mul_le_mul hd2 hn'_lb (by positivity) (by positivity)
        have hstep : d ^ 2 * (n : ℝ) / 800 ≤ d' ^ 2 * (n' : ℝ) := by linarith only [hmul]
        linarith only [hstep, hn12, hn40]
      obtain ⟨V₁_sub, hV₁_lb, hV₁_paths⟩ := drc_lemma G'' hd'2n'
      -- Lift V₁_sub ⊆ V'' to ambient V₁ : Finset V
      let V₁ : Finset V := V₁_sub.image Subtype.val
      have hV₁_card : V₁.card = V₁_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hV₁_sub_V'' : V₁ ⊆ V'' := fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.prop
      have hV₁_lb_dn : d * (n : ℝ) / 4000 ≤ (V₁.card : ℝ) := by
        rw [hV₁_card]
        have hmul : (d / 10) * ((n : ℝ) / 8) ≤ d' * (n' : ℝ) :=
          mul_le_mul (le_of_lt hcase1) hn'_lb (by positivity) (le_of_lt hd'_pos)
        linarith only [hV₁_lb, hmul]
      -- Step 2.2: Erdős–Szekeres lemma on (I, V₁) with r = ⌊8 * d * |I|⌋₊!
      set r : ℕ := ⌊8 * d * (I.card : ℝ)⌋₊
      have hr_le_I : r ≤ I.card := by
        have h1 : (r : ℝ) ≤ 8 * d * (I.card : ℝ) := Nat.floor_le (by positivity)
        have h2 : 8 * d ≤ 1 := by
          have h10 : (8 : ℝ) * (10 : ℝ) ^ (-(20 : ℤ)) ≤ 1 := by norm_num
          linarith only [hd_ub, h10]
        have h3 : (r : ℝ) ≤ (I.card : ℝ) := by nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) I.card]
        exact_mod_cast h3
      have hV₁_deg_I : ∀ v ∈ V₁, (I.filter (G.Adj v)).card ≤ r := by
        intro v hv
        have hvV'' := hV₁_sub_V'' hv
        have hv_notX : v ∉ X := (Finset.mem_sdiff.mp hvV'').2
        have hv_V'I : v ∈ V' \ I := (Finset.mem_sdiff.mp hvV'').1
        simp only [X, Finset.mem_filter, hv_V'I, true_and, not_lt] at hv_notX
        exact Nat.le_floor hv_notX
      have hmax_V₁I : ∀ J : Finset V, J ⊆ V₁ ∪ I → G.IsIndepSet (J : Set V) → J.card ≤ I.card :=
        fun J hJ hJind => hI_max_V' J (hJ.trans (Finset.union_subset (hV₁_sub_V''.trans hV''_sub_V') hIV')) hJind
      obtain ⟨U₁, hU₁V₁, hU₁_lb, hU₁_ind⟩ := es_lemma G I V₁
        (Disjoint.mono_left hV₁_sub_V'' hV''_disj_I) hI_ind hmax_V₁I r hr_le_I hV₁_deg_I
      -- Note: U₁ is nonempty (since V₁.card ≥ d * n / 4000 ≥ 1), hence 1 ≤ r!
      have hU₁_pos : 0 < U₁.card := by
        have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := by
          have hdn_pos : 0 < d * (n : ℝ) / 4000 := by positivity
          linarith only [hV₁_lb_dn, hdn_pos]
        have hch_pos : (0 : ℝ) < (I.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr_le_I
        have : (0 : ℝ) < (U₁.card : ℝ) := lt_of_lt_of_le (div_pos hV₁_pos hch_pos) hU₁_lb
        exact_mod_cast this
      have hr1 : 1 ≤ r := by
        haveI : Nonempty ↥U₁ := Fintype.card_pos_iff.mp (by simpa using hU₁_pos)
        obtain ⟨u₀⟩ := ‹Nonempty ↥U₁›
        have h1 : (G.induce (U₁ : Set V)).IsIndepSet (({u₀} : Finset ↥U₁) : Set ↥U₁) := by
          intro a ha b hb hab _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          exact False.elim (hab (ha.trans hb.symm))
        have h2 : 1 ≤ indepNumNat (G.induce (U₁ : Set V)) := h1.card_le_indepNum
        omega
      -- Bound (I.card.choose r) ≤ (1 / d) ^ r ≤ d ^ (-8 * d * α)!
      set β : ℕ := ⌊8 * d * (α : ℝ)⌋₊
      have hβ4 : 4 ≤ β := Nat.le_floor (by
        have heq : 8 * d * (α : ℝ) = 8 * (d * (α : ℝ)) := by ring
        push_cast; linarith only [hdα_ge, heq])
      have hr_le_β : r ≤ β := Nat.floor_mono (by
        have hIr : (I.card : ℝ) ≤ (α : ℝ) := by exact_mod_cast hI_le_α
        nlinarith only [hIr, hd_pos])
      have hU₁_ge_d15 : d ^ (15 * d * (α : ℝ)) * (n : ℝ) ≤ (U₁.card : ℝ) := by
        have hch_ub : (I.card.choose r : ℝ) ≤ (1 / d) ^ r := by
          have h1 := choose_le_exp_pow I.card r hr1
          have hbase : Real.exp 1 * (I.card : ℝ) / (r : ℝ) ≤ 1 / d := by
            have hIr : 8 * d * (I.card : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have h2r : 4 * ((I.card : ℝ) * d) ≤ (r : ℝ) := by
              have hre : 8 * d * (I.card : ℝ) = 8 * ((I.card : ℝ) * d) := by ring
              linarith only [hIr, hr_ge1, hre]
            have he4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
            rw [div_le_div_iff₀ (by linarith only [hr_ge1]) hd_pos, one_mul]
            have hre2 : Real.exp 1 * (I.card : ℝ) * d = Real.exp 1 * ((I.card : ℝ) * d) := by ring
            have hnn : 0 ≤ (I.card : ℝ) * d := by positivity
            nlinarith only [h2r, he4, hre2, hnn]
          exact le_trans h1 (pow_le_pow_left₀ (by positivity) hbase r)
        have hch_d8 : (I.card.choose r : ℝ) ≤ (1 / d) ^ (8 * d * (α : ℝ)) := by
          have h1 : (1 / d) ^ r = (1 / d) ^ (r : ℝ) := (Real.rpow_natCast _ r).symm
          rw [h1] at hch_ub
          have hr_le_8 : (r : ℝ) ≤ 8 * d * (α : ℝ) := le_trans (Nat.floor_le (by positivity)) (by
            have hIr : (I.card : ℝ) ≤ (α : ℝ) := by exact_mod_cast hI_le_α
            nlinarith only [hIr, hd_pos])
          have hd_le1 : d ≤ 1 := le_trans hd_ub (by norm_num)
          have h1d_ge1 : 1 ≤ 1 / d := (one_le_div hd_pos).mpr hd_le1
          exact le_trans hch_ub (Real.rpow_le_rpow_of_exponent_le h1d_ge1 hr_le_8)
        have hdiv : (V₁.card : ℝ) / ((1 / d) ^ (8 * d * (α : ℝ))) ≤ (U₁.card : ℝ) :=
          le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast Nat.choose_pos hr_le_I) hch_d8) hU₁_lb
        have hinv_eq : ((1 / d) ^ (8 * d * (α : ℝ)))⁻¹ = d ^ (8 * d * (α : ℝ)) := by
          rw [one_div, Real.inv_rpow (le_of_lt hd_pos), inv_inv]
        have hstep : d ^ (8 * d * (α : ℝ)) * (d * (n : ℝ) / 4000) ≤ (U₁.card : ℝ) := by
          calc d ^ (8 * d * (α : ℝ)) * (d * (n : ℝ) / 4000)
              = (d * (n : ℝ) / 4000) * ((1 / d) ^ (8 * d * (α : ℝ)))⁻¹ := by rw [hinv_eq, mul_comm]
            _ = (d * (n : ℝ) / 4000) / ((1 / d) ^ (8 * d * (α : ℝ))) := (div_eq_mul_inv _ _).symm
            _ ≤ (V₁.card : ℝ) / ((1 / d) ^ (8 * d * (α : ℝ))) :=
                div_le_div_of_nonneg_right hV₁_lb_dn (by positivity)
            _ ≤ (U₁.card : ℝ) := hdiv
        have hd_extra : d ^ (7 * d * (α : ℝ)) ≤ d / 4000 := by
          have h7 : (2 : ℝ) ≤ 7 * d * (α : ℝ) := by
            have hre : 7 * d * (α : ℝ) = 7 * (d * (α : ℝ)) := by ring
            linarith only [hdα_ge, hre]
          have hd_le1 : d ≤ 1 := le_trans hd_ub (by norm_num)
          have hpow : d ^ (7 * d * (α : ℝ)) ≤ d ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 h7
          have hd2 : d ^ (2 : ℝ) ≤ d / 4000 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
            have h4000 : d ≤ 1 / 4000 := le_trans hd_ub (by norm_num)
            nlinarith only [h4000, hd_pos]
          linarith only [hpow, hd2]
        have hcomb : d ^ (15 * d * (α : ℝ)) * (n : ℝ) ≤ d ^ (8 * d * (α : ℝ)) * (d * (n : ℝ) / 4000) := by
          have h1 : d ^ (15 * d * (α : ℝ)) = d ^ (8 * d * (α : ℝ)) * d ^ (7 * d * (α : ℝ)) := by
            rw [← Real.rpow_add hd_pos]; congr 1; ring
          rw [h1]
          have := mul_le_mul_of_nonneg_left hd_extra (by positivity : (0 : ℝ) ≤ d ^ (8 * d * (α : ℝ)))
          have := mul_le_mul_of_nonneg_right this (le_of_lt hn_pos)
          linarith only [this]
        linarith only [hcomb, hstep]
      -- Step 2.3: Shrink U₁ to U of exact size u = ⌊d^(15 d α) * n⌋₊!
      set targetU : ℝ := d ^ (15 * d * (α : ℝ)) * (n : ℝ)
      have htargetU_ge2 : 2 ≤ targetU := by
        have h1 : (n : ℝ) ^ (-(3 : ℝ) / 20) ≤ d ^ (15 * d * (α : ℝ)) := by
          rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hn_pos]
          apply Real.exp_le_exp.mpr
          have hl : Real.log d = -Real.log (1 / d) := by rw [one_div, Real.log_inv, neg_neg]
          rw [hl]
          linarith only [hlog_cond]
        have h2 : (n : ℝ) ^ ((17 : ℝ) / 20) ≤ targetU := by
          have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
          have heq : (n : ℝ) ^ (-(3 : ℝ) / 20) * (n : ℝ) = (n : ℝ) ^ ((17 : ℝ) / 20) := by
            calc (n : ℝ) ^ (-(3 : ℝ) / 20) * (n : ℝ) = (n : ℝ) ^ (-(3 : ℝ) / 20) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(3 : ℝ) / 20 + 1) := (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ ((17 : ℝ) / 20) := by norm_num
          linarith only [hmul, heq]
        have h3 : (2 : ℝ) ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by
          have h10 : (10 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) := by
            have : (10 : ℝ) ^ 20 ≤ (10 : ℝ) ^ 80 := by norm_num
            linarith only [this, hn_ge80]
          have h4 := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 17 / 20)
          have h5 : ((10 : ℝ) ^ (20 : ℕ)) ^ ((17 : ℝ) / 20) = (10 : ℝ) ^ (17 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have h6 : (2 : ℝ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
          linarith only [h4, h5, h6]
        linarith only [h2, h3]
      set u : ℕ := ⌊targetU⌋₊
      have hu_le_U₁ : u ≤ U₁.card := by
        exact_mod_cast le_trans (Nat.floor_le (by positivity)) hU₁_ge_d15
      have hu_ub : (u : ℝ) ≤ targetU := Nat.floor_le (by positivity)
      have hu_lb : targetU / 2 ≤ (u : ℝ) := by
        have := Nat.sub_one_lt_floor targetU
        linarith only [this, htargetU_ge2]
      obtain ⟨U, hUU₁, hU_card⟩ := Finset.exists_subset_card_eq hu_le_U₁
      have hU_ind : indepNumNat (G.induce (U : Set V)) ≤ β := by
        obtain ⟨J, hJind, hJcard⟩ := exists_max_indepSet (G.induce (U : Set V))
        rw [← hJcard]
        let J' : Finset ↥U₁ := J.image (fun x => ⟨x.val, hUU₁ x.prop⟩)
        have hJ'_card : J'.card = J.card := Finset.card_image_of_injective _
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥U₁ → V) h))
        have hJ'_ind : (G.induce (U₁ : Set V)).IsIndepSet (J' : Set ↥U₁) := by
          intro a ha b hb hab hadj
          simp only [J', Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
          rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
          exact hJind ha' hb' (fun h => hab (Subtype.ext (congrArg (Subtype.val : ↥U → V) h))) hadj
        have h1 : J.card ≤ indepNumNat (G.induce (U₁ : Set V)) := hJ'_card ▸ hJ'_ind.card_le_indepNum
        omega
      -- Step 2.4: Apply snlem to U with ρ = (d^(6 - 30 d α) / n)^(1 / (2β - 1))!
      set B₂ : ℝ := d ^ (6 - 30 * d * (α : ℝ)) / (n : ℝ)
      have hB₂_pos : 0 < B₂ := by positivity
      have h2β_pos : (0 : ℝ) < 2 * (β : ℝ) - 1 := by
        have : (4 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ4
        linarith only [this]
      have hB₂_le1 : B₂ ≤ 1 := by
        rw [div_le_one hn_pos]
        have hd_le1 : d ≤ 1 := le_trans hd_ub (by norm_num)
        have h1 : d ^ (6 - 30 * d * (α : ℝ)) ≤ d ^ (-(30 * d * (α : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 (by linarith)
        have h2 : d ^ (-(30 * d * (α : ℝ))) ≤ (n : ℝ) ^ ((3 : ℝ) / 10) := by
          rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hn_pos]
          apply Real.exp_le_exp.mpr
          have hl : Real.log d = -Real.log (1 / d) := by rw [one_div, Real.log_inv, neg_neg]
          rw [hl]; linarith only [hlog_cond]
        have h3 : (n : ℝ) ^ ((3 : ℝ) / 10) ≤ (n : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) (by norm_num : (3 : ℝ) / 10 ≤ 1)
          rwa [Real.rpow_one] at this
        linarith only [h1, h2, h3]
      set ρ : ℝ := B₂ ^ ((1 : ℝ) / (2 * (β : ℝ) - 1))
      have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hB₂_pos _
      have hρ1 : ρ ≤ 1 := Real.rpow_le_one (le_of_lt hB₂_pos) hB₂_le1 (by positivity)
      have hρ_pow : ρ ^ (2 * β - 1) = B₂ := by
        have hcast : ((2 * β - 1 : ℕ) : ℝ) = 2 * (β : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * β)]; push_cast; ring
        rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul (le_of_lt hB₂_pos),
          one_div_mul_cancel (ne_of_gt h2β_pos), Real.rpow_one]
      set x : ℝ := ρ ^ (β - 1) * (u : ℝ)
      set s : ℕ := ⌈x⌉₊
      have hx_pos : 0 < x := by
        have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith only [hu_lb, htargetU_ge2]
        positivity
      have hs1 : 1 ≤ s := by
        have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hx_pos (Nat.le_ceil x)
        have : 0 < s := by exact_mod_cast this
        omega
      have hs_leU : s ≤ U.card := by
        rw [hU_card]
        apply Nat.ceil_le.mpr
        have h1 : ρ ^ (β - 1) ≤ 1 := pow_le_one₀ (le_of_lt hρ0) hρ1
        nlinarith only [h1, Nat.cast_nonneg (α := ℝ) u]
      obtain ⟨S, hSU, hScard, hSna⟩ := snlem G U ρ hρ0 hρ1 β s (by omega) hs1 hU_ind
        (Or.inr (by rw [hU_card])) hs_leU
      -- Lower bound s ≥ (1/2) * d^4 * n^(1/2 + 1/(40 d α))!
      have hs_lb : (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤ (s : ℝ) := by
        have hβ_sub : ((β - 1 : ℕ) : ℝ) = (β : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ β)]; simp
        have hρ_split : ρ ^ (β - 1) =
            d ^ ((6 - 30 * d * (α : ℝ)) * (((β : ℝ) - 1) / (2 * (β : ℝ) - 1))) *
            (n : ℝ) ^ (-(((β : ℝ) - 1) / (2 * (β : ℝ) - 1))) := by
          rw [← Real.rpow_natCast, hβ_sub, ← Real.rpow_mul (le_of_lt hB₂_pos)]
          have heq : (1 : ℝ) / (2 * (β : ℝ) - 1) * ((β : ℝ) - 1) = ((β : ℝ) - 1) / (2 * (β : ℝ) - 1) := by ring
          rw [heq]; dsimp only [B₂]
          rw [Real.div_rpow (by positivity) (le_of_lt hn_pos), ← Real.rpow_mul (le_of_lt hd_pos),
            div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hn_pos)]
        have hexp_d : (6 - 30 * d * (α : ℝ)) * (((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) + 15 * d * (α : ℝ) ≤ 4 := by
          have hβ_hi : 8 * d * (α : ℝ) < (β : ℝ) + 1 := Nat.lt_floor_add_one _
          have h15 : 15 * d * (α : ℝ) ≤ 2 * (β : ℝ) + 2 := by
            have hre1 : 8 * d * (α : ℝ) = 8 * (d * (α : ℝ)) := by ring
            have hre2 : 15 * d * (α : ℝ) = 15 * (d * (α : ℝ)) := by ring
            linarith only [hβ_hi, hdα_ge, hre1, hre2]
          have hne : 2 * (β : ℝ) - 1 ≠ 0 := ne_of_gt h2β_pos
          have heq : (6 - 30 * d * (α : ℝ)) * (((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) + 15 * d * (α : ℝ) =
              (6 * (β : ℝ) - 6 + 15 * d * (α : ℝ)) / (2 * (β : ℝ) - 1) := by
            rw [← mul_div_assoc, eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring
          rw [heq, div_le_iff₀ h2β_pos]
          linarith only [h15]
        have hexp_n : (1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ)) ≤ 1 - ((β : ℝ) - 1) / (2 * (β : ℝ) - 1) := by
          have heq : 1 - ((β : ℝ) - 1) / (2 * (β : ℝ) - 1) = (1 : ℝ) / 2 + 1 / (2 * (2 * (β : ℝ) - 1)) := by
            have hne : 2 * (β : ℝ) - 1 ≠ 0 := ne_of_gt h2β_pos
            apply mul_right_cancel₀ (show 2 * (2 * (β : ℝ) - 1) ≠ 0 by positivity)
            have h1 : ((β : ℝ) - 1) / (2 * (β : ℝ) - 1) * (2 * (2 * (β : ℝ) - 1)) = 2 * ((β : ℝ) - 1) := by
              rw [mul_comm (2 : ℝ) (2 * (β : ℝ) - 1), ← mul_assoc, div_mul_cancel₀ _ hne]; ring
            have h2 : 1 / (2 * (2 * (β : ℝ) - 1)) * (2 * (2 * (β : ℝ) - 1)) = 1 :=
              div_mul_cancel₀ 1 (by positivity)
            rw [sub_mul, add_mul, h1, h2]; ring
          rw [heq]
          have hβ_le : (β : ℝ) ≤ 8 * d * (α : ℝ) := Nat.floor_le (by positivity)
          have h1 : 2 * (2 * (β : ℝ) - 1) ≤ 40 * d * (α : ℝ) := by
            have hre1 : 8 * d * (α : ℝ) = 8 * (d * (α : ℝ)) := by ring
            have hre2 : 40 * d * (α : ℝ) = 40 * (d * (α : ℝ)) := by ring
            linarith only [hβ_le, hdα_ge, hre1, hre2]
          have h2 := one_div_le_one_div_of_le (by linarith only [h2β_pos]) h1
          linarith only [h2]
        have hd_le1 : d ≤ 1 := le_trans hd_ub (by norm_num)
        have hd_lb : d ^ (4 : ℝ) ≤ d ^ ((6 - 30 * d * (α : ℝ)) * (((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) + 15 * d * (α : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hexp_d
        have hn_lb' : (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤
            (n : ℝ) ^ (1 - ((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) hexp_n
        have hstep : (1 / 2 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤ x := by
          have h1 : (1 / 2 : ℝ) * d ^ (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤
              (1 / 2 : ℝ) * d ^ ((6 - 30 * d * (α : ℝ)) * (((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) + 15 * d * (α : ℝ)) *
              (n : ℝ) ^ (1 - ((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) := by
            apply mul_le_mul _ hn_lb' (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hd_lb (by norm_num)
          have h2 : (1 / 2 : ℝ) * d ^ ((6 - 30 * d * (α : ℝ)) * (((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) + 15 * d * (α : ℝ)) *
              (n : ℝ) ^ (1 - ((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) =
              ρ ^ (β - 1) * (targetU / 2) := by
            rw [hρ_split]; dsimp only [targetU]
            rw [Real.rpow_add hd_pos, show (1 : ℝ) - ((β : ℝ) - 1) / (2 * (β : ℝ) - 1) =
              -(((β : ℝ) - 1) / (2 * (β : ℝ) - 1)) + 1 by ring, Real.rpow_add hn_pos, Real.rpow_one]
            ring
          have h3 : ρ ^ (β - 1) * (targetU / 2) ≤ x :=
            mul_le_mul_of_nonneg_left hu_lb (by positivity)
          rw [show d ^ (4 : ℝ) = d ^ 4 by rw [← Real.rpow_natCast]; norm_num] at h1
          linarith only [h1, h2, h3]
        have h50 : (1 / 50 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) ≤
            (1 / 2 : ℝ) * d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) := by
          have : (0 : ℝ) ≤ d ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (40 * d * (α : ℝ))) := by positivity
          nlinarith only [this]
        exact le_trans h50 (le_trans hstep (Nat.le_ceil x))
      -- Step 2.5: Route missing edges of S through V'' \ V₁ (or S is already a clique if nonAdjPairCount = 0)!
      have hsubdiv : HasCliqueSubdivision G S.card := by
        by_cases hM0 : nonAdjPairCount G S = 0
        · -- S is a clique!
          apply hasCliqueSubdivision_of_isClique
          intro a ha b hb hab
          by_contra hna
          have hmem : (a, b) ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hna⟩
          have hpos : 0 < nonAdjPairCount G S := by
            unfold nonAdjPairCount
            have h2 := Finset.card_pos.mpr ⟨(a, b), hmem⟩
            have hsym : (b, a) ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hab.symm, fun h => hna h.symm⟩
            have hpair : ({(a, b), (b, a)} : Finset (V × V)) ⊆ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) := by
              intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
            have hge2 := Finset.card_le_card hpair
            rw [Finset.card_pair (fun h => hab (congrArg Prod.fst h))] at hge2
            omega
          omega
        · -- 1 ≤ nonAdjPairCount G S ≤ 4 * d^6 * n ⇒ 3 * M + 1 ≤ 4 * M ≤ 16 * d^6 * n ≤ 10^(-18) * d^5 * n!
          have hM1 : 1 ≤ nonAdjPairCount G S := Nat.pos_of_ne_zero hM0
          have hs2 : 2 ≤ s := by
            by_contra hlt
            have hs_eq1 : s = 1 := by omega
            have hSc1 : S.card = 1 := by omega
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hSc1
            have h0 : nonAdjPairCount G S = 0 := by
              rw [hv]; unfold nonAdjPairCount
              have : (({v} : Finset V) ×ˢ ({v} : Finset V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) = ∅ := by
                ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]
                rintro ⟨rfl, rfl⟩ hne; exact False.elim (hne rfl)
              rw [this]; simp
            omega
          have hM_ub : (nonAdjPairCount G S : ℝ) ≤ 4 * d ^ 6 * (n : ℝ) := by
            have hx_gt1 : 1 < x := by
              by_contra hle; push Not at hle
              have : s ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
              omega
            have hs_le_2x : (s : ℝ) ≤ 2 * x := by
              have := Nat.ceil_lt_add_one (le_of_lt hx_pos)
              linarith only [this, hx_gt1]
            have hs_sq : (s : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hs_le_2x, hx_pos]
            have h1 : ρ * (s : ℝ) ^ 2 ≤ 4 * B₂ * (u : ℝ) ^ 2 := by
              have ha := mul_le_mul_of_nonneg_left hs_sq (le_of_lt hρ0)
              have hb : ρ * (4 * x ^ 2) = 4 * ρ ^ (2 * β - 1) * (u : ℝ) ^ 2 := by
                have hpow : ρ * (ρ ^ (β - 1)) ^ 2 = ρ ^ (2 * β - 1) := by
                  rw [← pow_mul, ← pow_succ']; congr 1; omega
                calc ρ * (4 * (ρ ^ (β - 1) * (u : ℝ)) ^ 2)
                    = 4 * (ρ * (ρ ^ (β - 1)) ^ 2) * (u : ℝ) ^ 2 := by ring
                  _ = 4 * ρ ^ (2 * β - 1) * (u : ℝ) ^ 2 := by rw [hpow]
              rw [hρ_pow] at hb; linarith only [ha, hb]
            have hu_sq : (u : ℝ) ^ 2 ≤ targetU ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg u) hu_ub 2
            have hB2_u2 : 4 * B₂ * targetU ^ 2 = 4 * d ^ 6 * (n : ℝ) := by
              dsimp only [B₂, targetU]
              rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
              have hprod : d ^ (6 - 30 * d * (α : ℝ)) * d ^ (15 * d * (α : ℝ) * 2) = d ^ 6 := by
                rw [← Real.rpow_add hd_pos]
                have heq : (6 - 30 * d * (α : ℝ)) + 15 * d * (α : ℝ) * 2 = (6 : ℝ) := by ring
                rw [heq]; exact Real.rpow_natCast d 6
              calc 4 * (d ^ (6 - 30 * d * (α : ℝ)) / (n : ℝ)) * (d ^ (15 * d * (α : ℝ) * 2) * (n : ℝ) ^ 2)
                  = 4 * (d ^ (6 - 30 * d * (α : ℝ)) * d ^ (15 * d * (α : ℝ) * 2)) * ((n : ℝ) ^ 2 / (n : ℝ)) := by ring
                _ = 4 * d ^ 6 * (n : ℝ) := by rw [hprod, sq, mul_div_cancel_right₀ _ (ne_of_gt hn_pos)]
            calc (nonAdjPairCount G S : ℝ) ≤ ρ * (s : ℝ) ^ 2 := hSna
              _ ≤ 4 * B₂ * (u : ℝ) ^ 2 := h1
              _ ≤ 4 * B₂ * targetU ^ 2 := mul_le_mul_of_nonneg_left hu_sq (by positivity)
              _ = 4 * d ^ 6 * (n : ℝ) := hB2_u2
          -- Lift paths from G'' (on V'' \ V₁) to G (on univ \ V₁)!
          apply greedy_subdivision_of_len4 G S V₁ (hSU.trans (hUU₁.trans hU₁V₁))
          intro a ha b hb hab _
          have haV₁ : a ∈ V₁ := hU₁V₁ (hUU₁ (hSU ha))
          have hbV₁ : b ∈ V₁ := hU₁V₁ (hUU₁ (hSU hb))
          let a' : ↥V'' := ⟨a, hV₁_sub_V'' haV₁⟩
          let b' : ↥V'' := ⟨b, hV₁_sub_V'' hbV₁⟩
          have ha'_mem : a' ∈ V₁_sub := by
            rcases Finset.mem_image.mp haV₁ with ⟨x, hx, hxa⟩
            have : x = a' := Subtype.ext hxa; rwa [← this]
          have hb'_mem : b' ∈ V₁_sub := by
            rcases Finset.mem_image.mp hbV₁ with ⟨x, hx, hxb⟩
            have : x = b' := Subtype.ext hxb; rwa [← this]
          obtain ⟨F_sub, hFcard, hFval, hFdisj⟩ :=
            hV₁_paths a' ha'_mem b' hb'_mem (fun h => hab (congrArg Subtype.val h))
          let liftT : (↥V'' × ↥V'' × ↥V'') → (V × V × V) := fun t => (t.1.val, t.2.1.val, t.2.2.val)
          have hlift_inj : Function.Injective liftT := fun t₁ t₂ h => by
            rcases t₁ with ⟨x₁, y₁, z₁⟩; rcases t₂ with ⟨x₂, y₂, z₂⟩
            simp only [liftT, Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) (Prod.ext (Subtype.ext h.2.1) (Subtype.ext h.2.2))
          refine ⟨F_sub.image liftT, ?_, ?_, ?_⟩
          · rw [Finset.card_image_of_injective _ hlift_inj]
            have hF_lb : (10 : ℝ) ^ (-(18 : ℤ)) * d ^ 5 * (n : ℝ) ≤ (F_sub.card : ℝ) := by
              have hd5 : (d / 10) ^ 5 ≤ d' ^ 5 := pow_le_pow_left₀ (by positivity) (le_of_lt hcase1) 5
              have hprod : (d / 10) ^ 5 * ((n : ℝ) / 8) ≤ d' ^ 5 * (n' : ℝ) :=
                mul_le_mul hd5 hn'_lb (by positivity) (by positivity)
              have hnum : (10 : ℝ) ^ (-(18 : ℤ)) ≤ (10 : ℝ) ^ (-(12 : ℤ)) / (10 ^ 5 * 8) := by norm_num
              have hstep : (10 : ℝ) ^ (-(18 : ℤ)) * (d ^ 5 * (n : ℝ)) ≤
                  (10 : ℝ) ^ (-(12 : ℤ)) * (d' ^ 5 * (n' : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ d ^ 5 * (n : ℝ))
                have h2 : (10 : ℝ) ^ (-(12 : ℤ)) / (10 ^ 5 * 8) * (d ^ 5 * (n : ℝ)) =
                    (10 : ℝ) ^ (-(12 : ℤ)) * ((d / 10) ^ 5 * ((n : ℝ) / 8)) := by ring
                have h3 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-(12 : ℤ)))
                exact le_trans h1 (h2 ▸ h3)
              have hre1 : (10 : ℝ) ^ (-(18 : ℤ)) * (d ^ 5 * (n : ℝ)) = (10 : ℝ) ^ (-(18 : ℤ)) * d ^ 5 * (n : ℝ) := by ring
              have hre2 : (10 : ℝ) ^ (-(12 : ℤ)) * (d' ^ 5 * (n' : ℝ)) = (10 : ℝ) ^ (-(12 : ℤ)) * d' ^ 5 * (n' : ℝ) := by ring
              linarith only [hstep, hre1, hre2, hFcard]
            have hM_lt_F : (3 * nonAdjPairCount G S + 1 : ℝ) ≤ (F_sub.card : ℝ) := by
              have h4M : (3 * nonAdjPairCount G S + 1 : ℝ) ≤ 4 * (nonAdjPairCount G S : ℝ) := by
                have : (1 : ℝ) ≤ (nonAdjPairCount G S : ℝ) := by exact_mod_cast hM1
                linarith only [this]
              have h16 : 16 * d ^ 6 * (n : ℝ) ≤ (10 : ℝ) ^ (-(18 : ℤ)) * d ^ 5 * (n : ℝ) := by
                have h1 : 16 * d ≤ (10 : ℝ) ^ (-(18 : ℤ)) := by
                  have : (16 : ℝ) * (10 : ℝ) ^ (-(20 : ℤ)) ≤ (10 : ℝ) ^ (-(18 : ℤ)) := by norm_num
                  linarith only [hd_ub, this]
                have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ d ^ 5 * (n : ℝ))
                have h3 : 16 * d * (d ^ 5 * (n : ℝ)) = 16 * d ^ 6 * (n : ℝ) := by ring
                linarith only [h2, h3]
              linarith only [h4M, hM_ub, h16, hF_lb]
            exact_mod_cast hM_lt_F
          · intro t ht
            rcases Finset.mem_image.mp ht with ⟨ts, hts, rfl⟩
            rcases hFval ts hts with ⟨hv1, hv2, hv3, hne1, hne2, hne3, ha1, ha2, ha3, ha4⟩
            letI : DecidableEq ↥V'' := fun a b => Classical.propDecidable (a = b)
            rw [Finset.mem_sdiff] at hv1 hv2 hv3
            have hnotV₁ : ∀ x : ↥V'', x ∉ V₁_sub → x.val ∈ Finset.univ \ V₁ := by
              intro x hx
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxV₁ => ?_⟩
              rcases Finset.mem_image.mp hxV₁ with ⟨y, hy, hyx⟩
              exact hx (Subtype.ext hyx ▸ hy)
            exact ⟨hnotV₁ ts.1 hv1.2, hnotV₁ ts.2.1 hv2.2, hnotV₁ ts.2.2 hv3.2,
              fun h => hne1 (Subtype.ext h),
              fun h => hne2 (Subtype.ext h),
              fun h => hne3 (Subtype.ext h),
              ha1, ha2, ha3, ha4⟩
          · intro t₁ ht₁ t₂ ht₂ hne
            rcases Finset.mem_image.mp ht₁ with ⟨ts₁, hts₁, rfl⟩
            rcases Finset.mem_image.mp ht₂ with ⟨ts₂, hts₂, rfl⟩
            have hnes : ts₁ ≠ ts₂ := fun h => hne (congrArg liftT h)
            have hdis := hFdisj ts₁ hts₁ ts₂ hts₂ hnes
            unfold TupleDisjoint at hdis ⊢
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
            simp only [liftT, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have hz_sub : ∀ (x y : ↥V''), x.val = y.val → x = y := fun _ _ h => Subtype.ext h
            have hmem : ∃ w : ↥V'', (w = ts₁.1 ∨ w = ts₁.2.1 ∨ w = ts₁.2.2) ∧
                (w = ts₂.1 ∨ w = ts₂.2.1 ∨ w = ts₂.2.2) := by
              rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
                first
                | exact ⟨ts₁.1, Or.inl rfl, by rw [hz_sub _ _ h]; tauto⟩
                | exact ⟨ts₁.2.1, Or.inr (Or.inl rfl), by rw [hz_sub _ _ h]; tauto⟩
                | exact ⟨ts₁.2.2, Or.inr (Or.inr rfl), by rw [hz_sub _ _ h]; tauto⟩
            rcases hmem with ⟨w, hw1, hw2⟩
            letI : DecidableEq ↥V'' := fun a b => Classical.propDecidable (a = b)
            have hdis' := Finset.eq_empty_iff_forall_notMem.mp hdis w
            rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hdis'
            exact hdis' ⟨hw1, hw2⟩
      have hsig : s ≤ cliqueSubdivNum G := hScard ▸ le_cliqueSubdivNum hsubdiv
      exact le_trans hs_lb (by exact_mod_cast hsig)

/-! ### 4. Theorem 1.2 & Theorem 1.1 (Fox–Lee–Sudakov 2013) -/

/-- **Theorem 1.2 of Fox–Lee–Sudakov (2013):**
There exists an absolute constant `c' > 0` (`10^(-120)`) such that every graph `G` on `n ≥ 2`
vertices with independence number `α = indepNumNat G` satisfies:
- if `α ≤ 2 * log n`, then `c' * n ^ (α / (2α - 1)) ≤ cliqueSubdivNum G`;
- if `α = a * log n` with `a ≥ 2`, then `c' * √(n / (a * log a)) ≤ cliqueSubdivNum G`. -/
theorem fls_indep_subdiv {V : Type*} [Fintype V] (G : SimpleGraph V) (hn2 : 2 ≤ Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (indepNumNat G : ℝ)
    let c' : ℝ := (10 : ℝ) ^ (-(120 : ℤ))
    (α ≤ 2 * Real.log n → c' * n ^ (α / (2 * α - 1)) ≤ (cliqueSubdivNum G : ℝ)) ∧
    (∀ a : ℝ, 2 ≤ a → α = a * Real.log n →
      c' * Real.sqrt (n / (a * Real.log a)) ≤ (cliqueSubdivNum G : ℝ)) := by
  set n_nat := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  set α_nat := indepNumNat G
  set α : ℝ := (α_nat : ℝ)
  set c : ℝ := (10 : ℝ) ^ (-(20 : ℤ))
  set c' : ℝ := (10 : ℝ) ^ (-(120 : ℤ))
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsig1 : (1 : ℝ) ≤ (cliqueSubdivNum G : ℝ) := by exact_mod_cast cliqueSubdivNum_pos G
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < n_nat)
  have hn_ge2 : 2 ≤ n := by dsimp only [n]; exact_mod_cast hn2
  have hα_pos_nat : 1 ≤ α_nat := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
      intro a ha b hb hab _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact False.elim (hab (ha.trans hb.symm))
    exact h1.card_le_indepNum
  have hα_pos : 0 < α := by dsimp only [α]; exact_mod_cast hα_pos_nat
  have h2α_pos : 0 < 2 * α - 1 := by
    have : (1 : ℝ) ≤ α := by dsimp only [α]; exact_mod_cast hα_pos_nat
    linarith only [this]
  have hsmall_n : n ≤ (10 : ℝ) ^ 120 →
      (c' * n ^ (α / (2 * α - 1)) ≤ 1) ∧
      (∀ a : ℝ, 2 ≤ a → c' * Real.sqrt (n / (a * Real.log a)) ≤ 1) := by
    intro hn_le
    refine ⟨?_, ?_⟩
    · have hexp : α / (2 * α - 1) ≤ 1 := by
        rw [div_le_one h2α_pos]
        have : (1 : ℝ) ≤ α := by dsimp only [α]; exact_mod_cast hα_pos_nat
        linarith only [this]
      have h1 : n ^ (α / (2 * α - 1)) ≤ n := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) hexp
        rwa [Real.rpow_one] at this
      have h2 : c' * (10 : ℝ) ^ 120 = 1 := by dsimp only [c']; norm_num
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 hn_le) (by positivity : (0 : ℝ) ≤ c')
      linarith only [h2, h3]
    · intro a ha2
      have hloga : (1 : ℝ) / 2 ≤ Real.log a := by
        have he12 : Real.exp (1 / 2) ≤ 2 := by
          have h := Real.exp_one_lt_d9
          have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith only [h, hsq, Real.exp_pos (1 / 2)]
        calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log a := Real.log_le_log (Real.exp_pos _) (le_trans he12 ha2)
      have haloga_ge1 : 1 ≤ a * Real.log a := by nlinarith only [ha2, hloga]
      have hdiv_le : n / (a * Real.log a) ≤ n := div_le_self (le_of_lt hn_pos) haloga_ge1
      have hsqrt_le : Real.sqrt (n / (a * Real.log a)) ≤ n := by
        have h1 : Real.sqrt (n / (a * Real.log a)) ≤ Real.sqrt n := Real.sqrt_le_sqrt hdiv_le
        have h2 : Real.sqrt n ≤ n := by
          rw [Real.sqrt_le_left (le_of_lt hn_pos)]; nlinarith only [hn_ge2]
        linarith only [h1, h2]
      have h2 : c' * (10 : ℝ) ^ 120 = 1 := by dsimp only [c']; norm_num
      have h3 := mul_le_mul_of_nonneg_left (le_trans hsqrt_le hn_le) (by positivity : (0 : ℝ) ≤ c')
      linarith only [h2, h3]
  -- Helper for sparse post-processing: if d * α * log(1/d) ≤ log n / 1000 and d ≤ c, then d^4 * n^(1/(80 d α)) ≥ 1!
  have hsparse_cancel : ∀ (d : ℝ), 0 < d → d ≤ c →
      d * α * Real.log (1 / d) ≤ Real.log n / 1000 →
      1 ≤ d ^ 4 * n ^ (1 / (80 * d * α)) := by
    intro d hd_pos hd_le hlog_c
    rw [Real.rpow_def_of_pos hn_pos]
    have hlog1d : 0 ≤ Real.log (1 / d) := by
      have hc1' : c ≤ 1 := by dsimp only [c]; norm_num
      exact Real.log_nonneg ((one_le_div hd_pos).mpr (by linarith only [hd_le, hc1']))
    have h1 : 4 * Real.log (1 / d) ≤ Real.log n * (1 / (80 * d * α)) := by
      have hda_pos : 0 < 80 * d * α := by positivity
      rw [mul_one_div, le_div_iff₀ hda_pos]
      have h320 : 4 * Real.log (1 / d) * (80 * d * α) = 320 * (d * α * Real.log (1 / d)) := by ring
      have hnn : 0 ≤ d * α * Real.log (1 / d) := by positivity
      linarith only [h320, hlog_c, hnn]
    have he := Real.exp_le_exp.mpr h1
    have hleft : Real.exp (4 * Real.log (1 / d)) = (1 / d) ^ 4 := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : 0 < 1 / d), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hleft] at he
    have hmul := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ d ^ 4)
    have hcan : d ^ 4 * (1 / d) ^ 4 = 1 := by field_simp [ne_of_gt hd_pos]
    linarith only [hmul, hcan]
  -- Useful numeric constants for c = 10^(-20)
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hc1 : c ≤ 1 := by dsimp only [c]; norm_num
  have hcexp : c ≤ Real.exp (-1) := by
    have h1 : c ≤ 1 / 3 := by dsimp only [c]; norm_num
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
    exact le_trans h1 h2
  have hlog1c : Real.log (1 / c) ≤ 50 := by
    have h1 : 1 / c ≤ Real.exp 50 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have h2_70 : (10 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 70 := by norm_num
      -- Actually e >= 2.718, so e^50 >= 2.7^50 >= 10^20!
      have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have hpow := pow_le_pow_left₀ (by norm_num) he27 50
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
      have h10 : 1 / c ≤ (27 / 10 : ℝ) ^ 50 := by dsimp only [c]; norm_num
      linarith only [h10, hpow]
    calc Real.log (1 / c) ≤ Real.log (Real.exp 50) := Real.log_le_log (by positivity) h1
      _ = 50 := Real.log_exp 50
  -- Split on n ≤ 10^120 vs n > 10^120!
  by_cases hn_small : n ≤ (10 : ℝ) ^ 120
  · exact ⟨fun _ => le_trans (hsmall_n hn_small).1 hsig1,
           fun a ha2 _ => le_trans ((hsmall_n hn_small).2 a ha2) hsig1⟩
  push Not at hn_small
  have hn_cond : (10 : ℝ) ^ 20 * c⁻¹ ^ 5 ≤ n := by
    have heq : (10 : ℝ) ^ 20 * c⁻¹ ^ 5 = (10 : ℝ) ^ 120 := by dsimp only [c]; norm_num
    linarith only [hn_small, heq]
  set d : ℝ := edgeDensity G
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith only [hn_ge2])
  refine ⟨?_, ?_⟩
  · -- Case 1: α ≤ 2 * log n
    intro hα_le
    by_cases hd_ge : c ≤ d
    · have hdense := fls_dense_i G c hc0 hc1 hn_cond hα_le hd_ge
      have hconst : c' ≤ (10 : ℝ) ^ (-(7 : ℤ)) * c ^ ((5 : ℝ) / 2) := by
        have hc52 : (10 : ℝ) ^ (-(50 : ℤ)) = c ^ ((5 : ℝ) / 2) := by
          dsimp only [c]
          rw [show (10 : ℝ) ^ (-(20 : ℤ)) = ((10 : ℝ) ^ (-(10 : ℤ))) ^ 2 by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [← hc52]; dsimp only [c']; norm_num
      have hstep := mul_le_mul_of_nonneg_right hconst (by positivity : (0 : ℝ) ≤ n ^ (α / (2 * α - 1)))
      linarith only [hstep, hdense]
    · push Not at hd_ge
      have hα_half : 2 * α_nat ≤ n_nat := by
        have h1 : 4 * Real.log n ≤ n := by
          have hl := log_le_four_rpow_quarter (by linarith only [hn_ge2])
          have h16 : 16 ≤ n ^ ((3 : ℝ) / 4) := by
            have h10 : (10 : ℝ) ^ (4 : ℕ) ≤ n := by
              have : (10 : ℝ) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 120 := by norm_num
              linarith only [this, hn_small]
            have hp := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 3 / 4)
            have heq : ((10 : ℝ) ^ (4 : ℕ)) ^ ((3 : ℝ) / 4) = (10 : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            have h16_1000 : (16 : ℝ) ≤ (10 : ℝ) ^ (3 : ℕ) := by norm_num
            linarith only [hp, heq, h16_1000]
          have hprod : n ^ ((1 : ℝ) / 4) * n ^ ((3 : ℝ) / 4) = n := by
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [hl, h16, hprod, Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4)]
        have h2 : (2 * α_nat : ℝ) ≤ (n_nat : ℝ) := by
          linarith only [hα_le, h1]
        exact_mod_cast h2
      have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) (turan_density G hn2 (by omega))
      have hlog_1000 : d * α * Real.log (1 / d) ≤ Real.log n / 1000 := by
        have hmono := mul_log_inv_mono hd_pos (le_of_lt hd_ge) hcexp
        have h1 : d * Real.log (1 / d) ≤ 50 * c := by
          have := mul_le_mul_of_nonneg_left hlog1c (le_of_lt hc0)
          linarith only [hmono, this]
        have h2 : d * α * Real.log (1 / d) ≤ (2 * Real.log n) * (50 * c) := by
          have hnn : 0 ≤ d * Real.log (1 / d) :=
            mul_nonneg (le_of_lt hd_pos) (Real.log_nonneg ((one_le_div hd_pos).mpr (by linarith only [hd_ge, hc1])))
          have heq : d * α * Real.log (1 / d) = α * (d * Real.log (1 / d)) := by ring
          rw [heq]
          exact mul_le_mul hα_le h1 hnn (by positivity)
        have h3 : 100 * c ≤ (1 : ℝ) / 1000 := by dsimp only [c]; norm_num
        nlinarith only [h2, h3, hlogn_pos]
      have hsp := fls_sparse n_nat G le_rfl hα_half (le_of_lt hd_ge) (by linarith only [hlog_1000, hlogn_pos])
      have hcan := hsparse_cancel d hd_pos (le_of_lt hd_ge) hlog_1000
      have hsplit : n ^ ((1 : ℝ) / 2 + 1 / (40 * d * α)) =
          n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) * n ^ (1 / (80 * d * α)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hstep1 : (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) ≤ (cliqueSubdivNum G : ℝ) := by
        have h1 : (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) ≤
            (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) * (d ^ 4 * n ^ (1 / (80 * d * α))) :=
          le_mul_of_one_le_right (by positivity) hcan
        have h2 : (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) * (d ^ 4 * n ^ (1 / (80 * d * α))) =
            (1 / 50 : ℝ) * d ^ 4 * n ^ ((1 : ℝ) / 2 + 1 / (40 * d * α)) := by rw [hsplit]; ring
        linarith only [h1, h2, hsp]
      have hexp_ge : α / (2 * α - 1) ≤ (1 : ℝ) / 2 + 1 / (80 * d * α) := by
        have heq : α / (2 * α - 1) = (1 : ℝ) / 2 + 1 / (2 * (2 * α - 1)) := by
          rw [div_add_div _ _ (by norm_num) (by positivity), div_eq_div_iff (ne_of_gt h2α_pos) (by positivity)]; ring
        rw [heq]
        have h80d : 80 * d * α ≤ 2 * (2 * α - 1) := by
          have h1 : 80 * d ≤ 1 := by linarith only [hd_ge, show 80 * c ≤ 1 by dsimp only [c]; norm_num]
          have hα1 : (1 : ℝ) ≤ α := by dsimp only [α]; exact_mod_cast hα_pos_nat
          nlinarith only [h1, hα1]
        have h2 := one_div_le_one_div_of_le (by positivity) h80d
        linarith only [h2]
      have hn_exp := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) hexp_ge
      have hc'_le : c' ≤ (1 / 50 : ℝ) := by dsimp only [c']; norm_num
      have hstep2 : c' * n ^ (α / (2 * α - 1)) ≤ (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) :=
        mul_le_mul hc'_le hn_exp (by positivity) (by norm_num)
      linarith only [hstep2, hstep1]
  · -- Case 2: α = a * log n with a ≥ 2
    intro a ha2 hα_eq
    have hloga_ge : (1 : ℝ) / 2 ≤ Real.log a := by
      have he12 : Real.exp (1 / 2) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2)]
      calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log a := Real.log_le_log (Real.exp_pos _) (le_trans he12 ha2)
    have hloga_pos : 0 < Real.log a := by linarith only [hloga_ge]
    have haloga_ge1 : 1 ≤ a * Real.log a := by nlinarith only [ha2, hloga_ge]
    by_cases hd_ge : c / (a * Real.log a) ≤ d
    · have hdense := fls_dense_ii G c a hc0 hc1 ha2 hn_cond hd_ge
      have hconst : c' ≤ Real.sqrt (c / 4000) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        dsimp only [c', c]; norm_num
      have hstep := mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg (n / (a * Real.log a)))
      linarith only [hstep, hdense]
    · push Not at hd_ge
      -- Subcase α > n / 2 ⇒ c' * √(n / (a * log a)) ≤ 1 ≤ cliqueSubdivNum G!
      by_cases hα_big : n_nat < 2 * α_nat
      · have h2α_gt : n < 2 * α := by dsimp only [n, α]; exact_mod_cast hα_big
        -- a = α / log n > n / (2 * log n), so n / (a * log a) ≤ 4 * log n ≤ √n ≤ n? Even simpler:
        -- a ≥ n / (2 * log n) and log a ≥ 1/2 ⇒ a * log a ≥ n / (4 * log n) ⇒ n / (a * log a) ≤ 4 * log n ≤ 4 * n^(1/4) * 4!
        -- Wait: n / (a * log a) ≤ 4 * log n ≤ n, NO, we need c' * √(4 * log n) ≤ 1?
        -- Wait: n can be arbitrarily large! Is √(4 * log n) ≤ 10^120?! NO!
        -- CHECK LINE 721 OF PAPER: a > n / (2 * log n), so log a > log n - log(2 log n) ≥ log n / 2!
        -- Thus a * log a > (n / (2 * log n)) * (log n / 2) = n / 4, so n / (a * log a) < 4, hence √(n / (a * log a)) < 2!!
        -- OH!! WHAT A CLEAN 4-LINE BOUND: n / (a * log a) ≤ 4 ⇒ c' * √(n / (a * log a)) ≤ 2 * c' ≤ 1!!
        have ha_lb : n / (2 * Real.log n) ≤ a := by
          rw [div_le_iff₀ (by positivity)]
          linarith only [h2α_gt, hα_eq]
        have hloga_lb : Real.log n / 2 ≤ Real.log a := by
          -- Show n^(1/2) ≤ n / (2 * log n) (since 2 * log n ≤ n^(1/2) for n ≥ 10^120)!
          have h2logn : 2 * Real.log n ≤ n ^ ((1 : ℝ) / 2) := by
            have hl := log_le_four_rpow_quarter (by linarith only [hn_ge2])
            have h8 : 8 ≤ n ^ ((1 : ℝ) / 4) := by
              have h10 : (10 : ℝ) ^ (4 : ℕ) ≤ n := by
                have : (10 : ℝ) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 120 := by norm_num
                linarith only [this, hn_small]
              have hp := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 1 / 4)
              have heq : ((10 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 10 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith only [hp, heq]
            have hsq : n ^ ((1 : ℝ) / 4) * n ^ ((1 : ℝ) / 4) = n ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            nlinarith only [hl, h8, hsq, Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4)]
          have hn12_le_a : n ^ ((1 : ℝ) / 2) ≤ a := by
            have h1 : n ^ ((1 : ℝ) / 2) * (2 * Real.log n) ≤ n := by
              have hsq : n ^ ((1 : ℝ) / 2) * n ^ ((1 : ℝ) / 2) = n := by
                rw [← Real.rpow_add hn_pos]; norm_num
              nlinarith only [h2logn, hsq, Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 2)]
            have h2 : n ^ ((1 : ℝ) / 2) ≤ n / (2 * Real.log n) := (le_div_iff₀ (by positivity)).mpr h1
            linarith only [h2, ha_lb]
          have hlog_step := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hn12_le_a
          rw [Real.log_rpow hn_pos] at hlog_step
          linarith only [hlog_step]
        have haloga_lb : n / 4 ≤ a * Real.log a := by
          have hmul := mul_le_mul ha_lb hloga_lb (by positivity) (by positivity)
          have heq : n / (2 * Real.log n) * (Real.log n / 2) = n / 4 := by
            field_simp [ne_of_gt hlogn_pos]; ring
          linarith only [hmul, heq]
        have hdiv_le4 : n / (a * Real.log a) ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]; linarith only [haloga_lb]
        have hsqrt_le2 : Real.sqrt (n / (a * Real.log a)) ≤ 2 := by
          have hsq4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [← hsq4]
          exact Real.sqrt_le_sqrt hdiv_le4
        have hc'2 : c' * 2 ≤ 1 := by dsimp only [c']; norm_num
        have hstep := mul_le_mul_of_nonneg_left hsqrt_le2 (by positivity : (0 : ℝ) ≤ c')
        linarith only [hstep, hc'2, hsig1]
      -- Subcase 2 * α ≤ n and d < c / (a * log a) ≤ c!
      push Not at hα_big
      have hd_le_c : d ≤ c := le_trans (le_of_lt hd_ge) (div_le_self (le_of_lt hc0) haloga_ge1)
      have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) (turan_density G hn2 (by omega))
      have hlog_1000 : d * α * Real.log (1 / d) ≤ Real.log n / 1000 := by
        have hmono := mul_log_inv_mono hd_pos (le_of_lt hd_ge) (le_trans (div_le_self (le_of_lt hc0) haloga_ge1) hcexp)
        have hlog_ub : Real.log (1 / (c / (a * Real.log a))) ≤ 102 * Real.log a := by
          have heq : 1 / (c / (a * Real.log a)) = a * Real.log a * (1 / c) := by
            field_simp [ne_of_gt hc0, ne_of_gt hloga_pos]
          rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (ne_of_gt hloga_pos)]
          have hll : Real.log (Real.log a) ≤ Real.log a :=
            le_trans (Real.log_le_sub_one_of_pos hloga_pos) (by linarith)
          linarith only [hll, hlog1c, hloga_ge]
        have h1 : d * α * Real.log (1 / d) ≤ 102 * c * Real.log n := by
          have hmul1 : (c / (a * Real.log a)) * Real.log (1 / (c / (a * Real.log a))) ≤
              (c / (a * Real.log a)) * (102 * Real.log a) :=
            mul_le_mul_of_nonneg_left hlog_ub (by positivity)
          have hsimp : (c / (a * Real.log a)) * (102 * Real.log a) = 102 * c / a := by
            field_simp [ne_of_gt hloga_pos, show a ≠ 0 by linarith only [ha2]]
          have h2 : d * Real.log (1 / d) ≤ 102 * c / a := by linarith only [hmono, hmul1, hsimp]
          have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hα_pos)
          have h4 : α * (102 * c / a) = 102 * c * Real.log n := by
            rw [hα_eq]; field_simp [show a ≠ 0 by linarith only [ha2]]
          linarith only [h3, h4]
        have h102 : 102 * c ≤ (1 : ℝ) / 1000 := by dsimp only [c]; norm_num
        nlinarith only [h1, h102, hlogn_pos]
      have hsp := fls_sparse n_nat G le_rfl hα_big hd_le_c (by linarith only [hlog_1000, hlogn_pos])
      have hcan := hsparse_cancel d hd_pos hd_le_c hlog_1000
      have hsplit : n ^ ((1 : ℝ) / 2 + 1 / (40 * d * α)) =
          n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) * n ^ (1 / (80 * d * α)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hstep1 : (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2) ≤ (cliqueSubdivNum G : ℝ) := by
        have h1 : (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) ≤ (cliqueSubdivNum G : ℝ) := by
          have ha := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α))) hcan
          have hb : (1 / 50 : ℝ) * n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) * (d ^ 4 * n ^ (1 / (80 * d * α))) =
              (1 / 50 : ℝ) * d ^ 4 * n ^ ((1 : ℝ) / 2 + 1 / (40 * d * α)) := by rw [hsplit]; ring
          linarith only [ha, hb, hsp]
        have h2 : n ^ ((1 : ℝ) / 2) ≤ n ^ ((1 : ℝ) / 2 + 1 / (80 * d * α)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) (by linarith [show (0 : ℝ) ≤ 1 / (80 * d * α) by positivity])
        linarith only [h1, h2]
      have hsqrt_le : Real.sqrt (n / (a * Real.log a)) ≤ n ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (div_le_self (le_of_lt hn_pos) haloga_ge1)
      have hc'_le : c' ≤ (1 / 50 : ℝ) := by dsimp only [c']; norm_num
      have hstep2 := mul_le_mul hc'_le hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
      linarith only [hstep2, hstep1]

/-- **Theorem 1.1 of Fox–Lee–Sudakov (2013) (Resolution of the Erdős–Fajtlowicz Conjecture / Erdős #718):**
There exists an absolute constant `C > 0` such that for every `n ≥ 2` and every finite simple graph `G`
on `n` vertices,
$$\frac{\chi(G)}{\sigma(G)} \le C \frac{\sqrt{n}}{\log n}.$$ -/
theorem erdos_718_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ) ≤ C * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
  set c' : ℝ := (10 : ℝ) ^ (-(120 : ℤ))
  set C : ℝ := (10 : ℝ) ^ 125
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  -- Strong induction on m ≥ Fintype.card V for arbitrary finite V!
  suffices hstrong : ∀ (m : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → Fintype.card V ≤ m →
      (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ) ≤
        C * Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) by
    intro n hn G
    have := hstrong n G (by simpa using hn) (by simp)
    simpa using this
  intro m
  induction m with
  | zero => intro _ _ _ h2 h0; omega
  | succ m ihm =>
    intro V _ G hn2 hle_m
    set n_nat := Fintype.card V
    set n : ℝ := (n_nat : ℝ)
    set k_nat := chromaticNum G
    set k : ℝ := (k_nat : ℝ)
    set α_nat := indepNumNat G
    set α : ℝ := (α_nat : ℝ)
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < n_nat)
    have hn_ge2 : 2 ≤ n := by dsimp only [n]; exact_mod_cast hn2
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith only [hn_ge2])
    have hsig_pos : (1 : ℝ) ≤ (cliqueSubdivNum G : ℝ) := by exact_mod_cast cliqueSubdivNum_pos G
    have hk_le_n : k ≤ n := by dsimp only [k, n]; exact_mod_cast chromaticNum_le_card G
    -- First handle k ≤ C (actually if k ≤ C * √n / log n, trivial since σ(G) ≥ 1!
    -- Even better: for ALL n ≥ 2, √n / log n ≥ 1 / 2, wait: √2 / log 2 ≈ 2.04 ≥ 1! Check!)
    have hsqrt_div_log_ge1 : 1 ≤ Real.sqrt n / Real.log n := by
      rw [one_le_div hlogn_pos]
      -- Real.log n = 2 * Real.log (√n) ≤ 2 * (√n - 1) ... wait for n = 2, log 2 ≈ 0.693 < 1.414 = √2!
      -- Use log x ≤ x^(1/2) - wait: log(√n) ≤ √n - 1 gives 2*log(√n) ≤ 2*√n - 2, not ≤ √n!
      -- Instead: log(√n / 2) ≤ √n / 2 - 1 ⇒ log(√n) ≤ √n / 2 + log 2 - 1 ≤ √n / 2 (since log 2 < 1)!
      -- Multiply by 2: log n ≤ √n!! WORKS FOR ALL n > 0!!
      have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have h1 : Real.log (Real.sqrt n / 2) ≤ Real.sqrt n / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt hspos) (by norm_num)] at h1
      have hlog2 : Real.log 2 ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      have hlog_sq : Real.log n = 2 * Real.log (Real.sqrt n) := by
        rw [Real.log_sqrt (le_of_lt hn_pos)]; ring
      linarith only [h1, hlog2, hlog_sq]
    by_cases hk_small : k < C
    · have h1 : k / (cliqueSubdivNum G : ℝ) ≤ k := div_le_self (by positivity) hsig_pos
      have h2 : C ≤ C * (Real.sqrt n / Real.log n) := le_mul_of_one_le_right (by dsimp only [C]; positivity) hsqrt_div_log_ge1
      have h3 : C * (Real.sqrt n / Real.log n) = C * Real.sqrt n / Real.log n := by ring
      linarith only [h1, hk_small, h2, h3]
    push Not at hk_small
    -- Hence k ≥ C = 10^125 and n ≥ k ≥ 10^125!
    have hn_geC : C ≤ n := le_trans hk_small hk_le_n
    have hk_pos : 0 < k := lt_of_lt_of_le (by dsimp only [C]; positivity) hk_small
    have hα_pos_nat : 1 ≤ α_nat := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have h1 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
        intro a ha b hb hab _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact False.elim (hab (ha.trans hb.symm))
      exact h1.card_le_indepNum
    have hα_pos : 0 < α := by dsimp only [α]; exact_mod_cast hα_pos_nat
    -- Split on α < 4 * n / k vs α ≥ 4 * n / k!
    by_cases hα_small : α < 4 * n / k
    · have hthm12 := fls_indep_subdiv G hn2
      set a : ℝ := α / Real.log n
      have ha_pos : 0 < a := div_pos hα_pos hlogn_pos
      have hα_eq_a : α = a * Real.log n := (div_mul_cancel₀ α (ne_of_gt hlogn_pos)).symm
      by_cases hα_2log : α ≤ 2 * Real.log n
      · -- Subcase α ≤ 2 log n: use Part 1 of Theorem 1.2!
        have hsig_lb : c' * n ^ (α / (2 * α - 1)) ≤ (cliqueSubdivNum G : ℝ) := hthm12.1 hα_2log
        have hexp : (1 : ℝ) / 2 + 1 / (4 * α) ≤ α / (2 * α - 1) := by
          have h2α_pos : 0 < 2 * α - 1 := by
            have : (1 : ℝ) ≤ α := by dsimp only [α]; exact_mod_cast hα_pos_nat
            linarith only [this]
          have heq : α / (2 * α - 1) = (1 : ℝ) / 2 + 1 / (2 * (2 * α - 1)) := by
            rw [div_add_div _ _ (by norm_num) (by positivity), div_eq_div_iff (ne_of_gt h2α_pos) (by positivity)]; ring
          rw [heq]
          have h1 : 2 * (2 * α - 1) ≤ 4 * α := by linarith
          have h2 := one_div_le_one_div_of_le (by positivity) h1
          linarith only [h2]
        have hsig_lb2 : c' * Real.sqrt n * Real.exp (1 / (4 * a)) ≤ (cliqueSubdivNum G : ℝ) := by
          have h1 : n ^ ((1 : ℝ) / 2 + 1 / (4 * α)) ≤ n ^ (α / (2 * α - 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) hexp
          have h2 : n ^ ((1 : ℝ) / 2 + 1 / (4 * α)) = Real.sqrt n * Real.exp (1 / (4 * a)) := by
            rw [Real.rpow_add hn_pos, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
            congr 2; rw [hα_eq_a]; field_simp [ne_of_gt ha_pos, ne_of_gt hlogn_pos]
          have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c')
          rw [h2] at h3; linarith only [h3, hsig_lb]
        have hk_lt : k < 4 * n / α := by
          rw [lt_div_iff₀ hα_pos]; rw [lt_div_iff₀ hk_pos] at hα_small; linarith only [hα_small]
        have hexp_ge := real_exp_div_four_ge ha_pos
        have hC_ge : 16 / (c' * Real.exp 1) ≤ C := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          rw [div_le_iff₀ (by positivity)]
          have h1 : (16 : ℝ) ≤ C * (c' * 2) := by dsimp only [C, c']; norm_num
          have h2 : C * (c' * 2) ≤ C * (c' * Real.exp 1) := by
            have : (0 : ℝ) ≤ C * c' := by dsimp only [C, c']; positivity
            nlinarith only [he2, this]
          linarith only [h1, h2]
        rw [div_le_div_iff₀ (by linarith only [hsig_pos]) hlogn_pos]
        have hstep1 : k * Real.log n ≤ 4 * n / a := by
          have hmul := mul_le_mul_of_nonneg_right (le_of_lt hk_lt) (le_of_lt hlogn_pos)
          have heq : 4 * n / α * Real.log n = 4 * n / a := by
            rw [hα_eq_a]; field_simp [ne_of_gt ha_pos, ne_of_gt hlogn_pos]
          linarith only [hmul, heq]
        have hstep2 : 4 * n / a ≤ C * Real.sqrt n * (c' * Real.sqrt n * Real.exp (1 / (4 * a))) := by
          have h1 : 4 * n / a * (a * Real.exp (1 / (4 * a))) = 4 * n * Real.exp (1 / (4 * a)) := by
            field_simp [ne_of_gt ha_pos]
          have h2 : 16 * n ≤ C * c' * Real.exp 1 * n := by
            have hC' : 16 ≤ C * c' * Real.exp 1 := by
              rw [div_le_iff₀ (by positivity)] at hC_ge; linarith only [hC_ge]
            nlinarith only [hC', hn_pos]
          have h3 : (Real.exp 1 / 4) * (4 * n / a) ≤ (a * Real.exp (1 / (4 * a))) * (4 * n / a) :=
            mul_le_mul_of_nonneg_right hexp_ge (by positivity)
          have h4 : 4 * n / a ≤ (16 / Real.exp 1) * n * Real.exp (1 / (4 * a)) := by
            rw [mul_comm (a * Real.exp (1 / (4 * a))) _, h1] at h3
            have hepos : 0 < Real.exp 1 := Real.exp_pos 1
            have h3' : Real.exp 1 * (4 * n / a) ≤ 16 * n * Real.exp (1 / (4 * a)) := by linarith only [h3]
            have hdiv := (le_div_iff₀ hepos).mpr (by linarith only [h3'] : (4 * n / a) * Real.exp 1 ≤ 16 * n * Real.exp (1 / (4 * a)))
            have heq : 16 * n * Real.exp (1 / (4 * a)) / Real.exp 1 = (16 / Real.exp 1) * n * Real.exp (1 / (4 * a)) := by ring
            linarith only [hdiv, heq]
          have h5 : (16 / Real.exp 1) ≤ C * c' := by
            rw [div_le_iff₀ (Real.exp_pos 1)]
            rw [div_le_iff₀ (by positivity)] at hC_ge; linarith only [hC_ge]
          have h6 : (16 / Real.exp 1) * n * Real.exp (1 / (4 * a)) ≤
              (C * c') * n * Real.exp (1 / (4 * a)) := by
            have hnn : 0 ≤ n * Real.exp (1 / (4 * a)) := by positivity
            nlinarith only [h5, hnn]
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (le_of_lt hn_pos)
          have h7 : C * Real.sqrt n * (c' * Real.sqrt n * Real.exp (1 / (4 * a))) =
              (C * c') * n * Real.exp (1 / (4 * a)) := by
            calc C * Real.sqrt n * (c' * Real.sqrt n * Real.exp (1 / (4 * a)))
                = (C * c') * (Real.sqrt n * Real.sqrt n) * Real.exp (1 / (4 * a)) := by ring
              _ = (C * c') * n * Real.exp (1 / (4 * a)) := by rw [hsq]
          linarith only [h4, h6, h7]
        have hstep3 := mul_le_mul_of_nonneg_left hsig_lb2 (by positivity : (0 : ℝ) ≤ C * Real.sqrt n)
        linarith only [hstep1, hstep2, hstep3]
      · -- Subcase α > 2 log n (so a ≥ 2): use Part 2 of Theorem 1.2!
        push Not at hα_2log
        have ha2 : 2 ≤ a := by
          dsimp only [a]; rw [le_div_iff₀ hlogn_pos]; linarith only [hα_2log]
        have hsig_lb : c' * Real.sqrt (n / (a * Real.log a)) ≤ (cliqueSubdivNum G : ℝ) :=
          hthm12.2 a ha2 hα_eq_a
        have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith only [ha2])
        have hk_lt : k < 4 * n / α := by
          rw [lt_div_iff₀ hα_pos]; rw [lt_div_iff₀ hk_pos] at hα_small; linarith only [hα_small]
        have hlog_div : Real.log a / a ≤ 1 / Real.exp 1 := real_log_le_div_exp ha_pos
        have hsqrt_div : Real.sqrt (Real.log a / a) ≤ 1 := by
          have h1 : Real.log a / a ≤ 1 := le_trans hlog_div (by
            rw [div_le_one (Real.exp_pos 1)]; exact le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
        have hC_ge : 4 / c' ≤ C := by dsimp only [C, c']; norm_num
        rw [div_le_div_iff₀ (by linarith only [hsig_pos]) hlogn_pos]
        have hstep1 : k * Real.log n ≤ 4 * n / a := by
          have hmul := mul_le_mul_of_nonneg_right (le_of_lt hk_lt) (le_of_lt hlogn_pos)
          have heq : 4 * n / α * Real.log n = 4 * n / a := by
            rw [hα_eq_a]; field_simp [ne_of_gt ha_pos, ne_of_gt hlogn_pos]
          linarith only [hmul, heq]
        have hstep2 : 4 * n / a ≤ C * Real.sqrt n * (c' * Real.sqrt (n / (a * Real.log a))) := by
          have hsq : Real.sqrt n * Real.sqrt (n / (a * Real.log a)) = n / Real.sqrt (a * Real.log a) := by
            rw [Real.sqrt_div (le_of_lt hn_pos), ← mul_div_assoc, Real.mul_self_sqrt (le_of_lt hn_pos)]
          have h1 : 4 * n / a ≤ 4 * (n / Real.sqrt (a * Real.log a)) := by
            have hmul_eq : Real.sqrt (a * Real.log a) ≤ a := by
              rw [Real.sqrt_le_left (le_of_lt ha_pos)]
              have hl : Real.log a ≤ a := le_trans (Real.log_le_sub_one_of_pos ha_pos) (by linarith)
              nlinarith only [hl, ha_pos]
            have hdiv := div_le_div_of_nonneg_left (le_of_lt hn_pos) (Real.sqrt_pos.mpr (by positivity)) hmul_eq
            rw [mul_div_assoc]; linarith only [hdiv]
          have h2 : 4 ≤ C * c' := by rw [div_le_iff₀ (by positivity)] at hC_ge; linarith only [hC_ge]
          have h3 : 4 * (n / Real.sqrt (a * Real.log a)) ≤ (C * c') * (n / Real.sqrt (a * Real.log a)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          have h4 : C * Real.sqrt n * (c' * Real.sqrt (n / (a * Real.log a))) =
              (C * c') * (n / Real.sqrt (a * Real.log a)) := by
            calc C * Real.sqrt n * (c' * Real.sqrt (n / (a * Real.log a)))
                = (C * c') * (Real.sqrt n * Real.sqrt (n / (a * Real.log a))) := by ring
              _ = (C * c') * (n / Real.sqrt (a * Real.log a)) := by rw [hsq]
          linarith only [h1, h3, h4]
        have hstep3 := mul_le_mul_of_nonneg_left hsig_lb (by positivity : (0 : ℝ) ≤ C * Real.sqrt n)
        linarith only [hstep1, hstep2, hstep3]
    · -- Inductive case: α ≥ 4 * n / k ⇒ delete a maximum independent set I!
      push Not at hα_small
      obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
      set S : Finset V := Finset.univ \ I
      let G' : SimpleGraph ↥S := G.induce (S : Set V)
      set n'_nat : ℕ := Fintype.card ↥S
      have hn'_eq : n'_nat = S.card := Fintype.card_coe S
      set n' : ℝ := (n'_nat : ℝ)
      have hn'_add : n' + α = n := by
        have h1 : S.card + I.card = n_nat := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
          rwa [Finset.card_univ] at this
        have h2 : (S.card : ℝ) + (I.card : ℝ) = (n_nat : ℝ) := by exact_mod_cast h1
        dsimp only [n', α, α_nat, n]
        rw [hn'_eq, ← hI_card]
        exact h2
      have hn'_le_m : n'_nat ≤ m := by
        have : S.card + I.card = n_nat := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
          rwa [Finset.card_univ] at this
        omega
      have hk_le_k' : k_nat ≤ chromaticNum G' + 1 := chromaticNum_le_induce_add_one G I hI_ind
      have hsig_le : cliqueSubdivNum G' ≤ cliqueSubdivNum G := cliqueSubdivNum_induce_le G S
      -- Note n' ≥ exp 2! Because k ≤ chromaticNum G' + 1 ≤ n' + 1 and k ≥ C = 10^125!
      have hn'_ge_e2 : Real.exp 2 ≤ n' := by
        have hk'_le_n' : (chromaticNum G' : ℝ) ≤ n' := by dsimp only [n']; exact_mod_cast chromaticNum_le_card G'
        have hk_le : k ≤ n' + 1 := by
          have : k ≤ (chromaticNum G' : ℝ) + 1 := by dsimp only [k]; exact_mod_cast hk_le_k'
          linarith only [this, hk'_le_n']
        have he2 : Real.exp 2 ≤ 10 := by
          have h := Real.exp_one_lt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith only [h, Real.exp_pos 1]
        have hC_big : (11 : ℝ) ≤ C := by dsimp only [C]; norm_num
        linarith only [hk_small, hk_le, he2, hC_big]
      have hn'_ge2 : 2 ≤ n'_nat := by
        have he2 : (2 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
        have : (2 : ℝ) ≤ (n'_nat : ℝ) := le_trans he2 hn'_ge_e2
        exact_mod_cast this
      -- Apply IH to G'!
      have hIH := ihm G' hn'_ge2 hn'_le_m
      have hsig'_pos : (1 : ℝ) ≤ (cliqueSubdivNum G' : ℝ) := by
        haveI : Nonempty ↥S := Fintype.card_pos_iff.mp (by omega)
        exact_mod_cast cliqueSubdivNum_pos G'
      -- Bound k / σ(G) ≤ (k / (k - 1)) * (C * √n' / log n')!
      have hk1_pos : 0 < k - 1 := by
        have : (2 : ℝ) ≤ C := by dsimp only [C]; norm_num
        linarith only [hk_small, this]
      have hk'_ge : k - 1 ≤ (chromaticNum G' : ℝ) := by
        have : k ≤ (chromaticNum G' : ℝ) + 1 := by dsimp only [k]; exact_mod_cast hk_le_k'
        linarith only [this]
      have hstep1 : k / (cliqueSubdivNum G : ℝ) ≤ (k / (k - 1)) * (C * Real.sqrt n' / Real.log n') := by
        have h1 : k / (cliqueSubdivNum G : ℝ) ≤ k / (cliqueSubdivNum G' : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hk_pos) (by linarith only [hsig'_pos]) (by exact_mod_cast hsig_le)
        have h2 : (k - 1) / (cliqueSubdivNum G' : ℝ) ≤ (chromaticNum G' : ℝ) / (cliqueSubdivNum G' : ℝ) :=
          div_le_div_of_nonneg_right hk'_ge (by linarith only [hsig'_pos])
        have h3 := mul_le_mul_of_nonneg_left (le_trans h2 hIH) (by positivity : (0 : ℝ) ≤ k / (k - 1))
        have h4 : k / (k - 1) * ((k - 1) / (cliqueSubdivNum G' : ℝ)) = k / (cliqueSubdivNum G' : ℝ) := by
          field_simp [ne_of_gt hk1_pos]
        linarith only [h1, h3, h4]
      -- Monotonicity of √x / log x on [e^2, (1 - 4/k) * n]!
      have hn'_ub : n' ≤ (1 - 4 / k) * n := by
        have heq : (1 - 4 / k) * n = n - 4 * n / k := by ring
        linarith only [hn'_add, hα_small, heq]
      have hmono := sqrt_div_log_mono hn'_ge_e2 hn'_ub
      -- Show (k / (k - 1)) * (√((1 - 4/k) n) / log((1 - 4/k) n)) ≤ √n / log n!
      have h4k_le : 4 / k ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num)]
        have : (8 : ℝ) ≤ C := by dsimp only [C]; norm_num
        linarith only [hk_small, this]
      have h1_4k_pos : 0 < 1 - 4 / k := by linarith only [h4k_le]
      have hlog_ge8 : 8 ≤ Real.log n := by
        have he8 : Real.exp 8 ≤ C := by
          have he2 : Real.exp 2 ≤ 10 := by
            have h := Real.exp_one_lt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith only [h, Real.exp_pos 1]
          have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 2)) he2 4
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
          have h10 : (10 : ℝ) ^ 4 ≤ C := by dsimp only [C]; norm_num
          linarith only [hpow, h10]
        calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
          _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 8) (le_trans he8 hn_geC)
      have hlog_sub : Real.log n * (1 - 1 / k) ≤ Real.log ((1 - 4 / k) * n) := by
        rw [Real.log_mul (ne_of_gt h1_4k_pos) (ne_of_gt hn_pos)]
        have hl := neg_two_mul_le_log_one_sub (by positivity : 0 < 4 / k) h4k_le
        have h8 : 8 / k ≤ Real.log n / k := div_le_div_of_nonneg_right hlog_ge8 (le_of_lt hk_pos)
        have hrew1 : Real.log n * (1 - 1 / k) = Real.log n - Real.log n / k := by ring
        have hrew2 : -2 * (4 / k) = -(8 / k) := by ring
        linarith only [hl, h8, hrew1, hrew2]
      have hlog_sub_pos : 0 < Real.log ((1 - 4 / k) * n) := by
        have h1k : 0 < 1 - 1 / k := by
          have h4eq : 4 / k = 4 * (1 / k) := by ring
          have h1k_pos : 0 < 1 / k := by positivity
          linarith only [h4k_le, h4eq, h1k_pos]
        have : 0 < Real.log n * (1 - 1 / k) := mul_pos hlogn_pos h1k
        linarith only [this, hlog_sub]
      have hsqrt_factor : (k / (k - 1)) * Real.sqrt (1 - 4 / k) ≤ 1 - 1 / k := by
        have h1k_nn : 0 ≤ 1 - 1 / k := by
          have h4eq : 4 / k = 4 * (1 / k) := by ring
          have h1k_pos : 0 < 1 / k := by positivity
          linarith only [h4k_le, h4eq, h1k_pos]
        have hlhs_nn : 0 ≤ (k / (k - 1)) * Real.sqrt (1 - 4 / k) := by positivity
        have hsq_le : ((k / (k - 1)) * Real.sqrt (1 - 4 / k)) ^ 2 ≤ (1 - 1 / k) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt h1_4k_pos)]
          have hl : (k / (k - 1)) ^ 2 * (1 - 4 / k) = (k ^ 2 - 4 * k) / (k - 1) ^ 2 := by
            field_simp [ne_of_gt hk1_pos, ne_of_gt hk_pos]
          have hr : (1 - 1 / k) ^ 2 = (k - 1) ^ 2 / k ^ 2 := by
            field_simp [ne_of_gt hk_pos]
          rw [hl, hr, div_le_div_iff₀ (pow_pos hk1_pos 2) (pow_pos hk_pos 2)]
          have hpoly : (k - 1) ^ 2 * (k - 1) ^ 2 - (k ^ 2 - 4 * k) * k ^ 2 = 6 * k ^ 2 - 4 * k + 1 := by ring
          nlinarith only [hpoly, hk1_pos]
        nlinarith only [hsq_le, hlhs_nn, h1k_nn]
      have hfinal : (k / (k - 1)) * (C * Real.sqrt ((1 - 4 / k) * n) / Real.log ((1 - 4 / k) * n)) ≤
          C * Real.sqrt n / Real.log n := by
        rw [Real.sqrt_mul (le_of_lt h1_4k_pos)]
        have h1 : (k / (k - 1)) * (C * (Real.sqrt (1 - 4 / k) * Real.sqrt n) / Real.log ((1 - 4 / k) * n)) =
            C * Real.sqrt n * (((k / (k - 1)) * Real.sqrt (1 - 4 / k)) / Real.log ((1 - 4 / k) * n)) := by ring
        rw [h1]
        have h2 : ((k / (k - 1)) * Real.sqrt (1 - 4 / k)) / Real.log ((1 - 4 / k) * n) ≤ 1 / Real.log n := by
          rw [div_le_div_iff₀ hlog_sub_pos hlogn_pos, one_mul]
          have ha := mul_le_mul_of_nonneg_right hsqrt_factor (le_of_lt hlogn_pos)
          linarith only [ha, hlog_sub]
        have h3 := mul_le_mul_of_nonneg_left h2 (by dsimp only [C]; positivity : 0 ≤ C * Real.sqrt n)
        have h4 : C * Real.sqrt n * (1 / Real.log n) = C * Real.sqrt n / Real.log n := by ring
        linarith only [h3, h4]
      have hstep2 : (k / (k - 1)) * (C * Real.sqrt n' / Real.log n') ≤
          (k / (k - 1)) * (C * Real.sqrt ((1 - 4 / k) * n) / Real.log ((1 - 4 / k) * n)) := by
        have hC_mono : C * Real.sqrt n' / Real.log n' ≤ C * Real.sqrt ((1 - 4 / k) * n) / Real.log ((1 - 4 / k) * n) := by
          have := mul_le_mul_of_nonneg_left hmono (by dsimp only [C]; positivity : (0 : ℝ) ≤ C)
          simpa [mul_div_assoc] using this
        exact mul_le_mul_of_nonneg_left hC_mono (by positivity)
      linarith only [hstep1, hstep2, hfinal]

end Erdos718
