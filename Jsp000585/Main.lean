import Jsp000585.Defs
import Jsp000585.Menger
import Jsp000585.LinkageCore
import Jsp000585.Linkage
import Jsp000585.FLSTools
import Jsp000585.LowerBound
import Jsp000585.FLSMain

/-!
# Main Entrypoint for `JSP-000585` (Erdős Problem #718 — Hajós's Conjecture & Erdős–Fajtlowicz Conjecture)

Combines the Fox–Lee–Sudakov (2013) upper bound (`erdos_718_upper`) and the Erdős–Fajtlowicz
(1981) lower bound (`erdos_718_lower`) into the tight asymptotic characterization:

$$\max_{|V(G)| = n} \frac{\chi(G)}{\sigma(G)} = \Theta\!\left(\frac{\sqrt{n}}{\log n}\right).$$

All supporting pillars — Vertex Menger's Theorem (`menger`), Thomas–Wollan's Linkage Theorem
(`thomas_wollan_2k_conn`), Mader's Theorem (`mader_dense_connected`), Bollobás–Thomason's
Clique Subdivision Theorem (`bollobas_thomason`), Dependent Random Choice (`drc_lemma`),
Fox–Lee–Sudakov Theorem 1.2 (`fls_indep_subdiv`), and the Erdős–Fajtlowicz probabilistic lower
bound (`erdos_718_lower`) — are proved from first principles using only Lean 4 + Mathlib.
-/

namespace Erdos718

open SimpleGraph

/-- **Main Theorem (`JSP-000585` / Erdős Problem #718):**
There exist absolute constants `0 < c ≤ C` such that for every integer `n ≥ 2`:
1. (**Fox–Lee–Sudakov 2013, Upper Bound**): Every simple graph `G` on `n` vertices satisfies
   `χ(G) / σ(G) ≤ C * √n / log n`.
2. (**Erdős–Fajtlowicz 1981, Lower Bound**): There exists a simple graph `G` on `n` vertices
   satisfying `c * √n / log n ≤ χ(G) / σ(G)`. -/
theorem erdos_718_main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
        (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ) ≤ C * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n),
        c * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ)) := by
  obtain ⟨C, hC, hupper⟩ := erdos_718_upper
  obtain ⟨c, hc, hlower⟩ := erdos_718_lower
  refine ⟨min c (1 / 300), C, lt_min hc (by norm_num), hC, hupper, ?_⟩
  intro n hn
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨⊥, ?_⟩
    have hchi : chromaticNum (⊥ : SimpleGraph (Fin 2)) = 1 := by
      have h1 : 1 ≤ chromaticNum (⊥ : SimpleGraph (Fin 2)) := chromaticNum_pos _
      have hcol : (⊥ : SimpleGraph (Fin 2)).Colorable 1 :=
        ⟨⟨fun _ => 0, fun huv => False.elim huv⟩⟩
      have hle : (⊥ : SimpleGraph (Fin 2)).chromaticNumber ≤ 1 := hcol.chromaticNumber_le
      rw [← chromaticNum_eq_cast] at hle
      have hle' : chromaticNum (⊥ : SimpleGraph (Fin 2)) ≤ 1 := by exact_mod_cast hle
      omega
    have hsig : cliqueSubdivNum (⊥ : SimpleGraph (Fin 2)) = 1 := by
      have h1 : 1 ≤ cliqueSubdivNum (⊥ : SimpleGraph (Fin 2)) := cliqueSubdivNum_pos _
      have hle : cliqueSubdivNum (⊥ : SimpleGraph (Fin 2)) ≤ 1 := by
        by_contra hgt
        have h2 : HasCliqueSubdivision (⊥ : SimpleGraph (Fin 2)) 2 :=
          hasCliqueSubdivision_mono (by omega) (hasCliqueSubdivision_cliqueSubdivNum _)
        rcases h2 with ⟨S⟩
        have hwalk_bot : ∀ {u v : Fin 2}, (⊥ : SimpleGraph (Fin 2)).Walk u v → u = v := by
          intro u v p
          cases p with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj
        exact (by decide : (0 : Fin 2) ≠ 1) (S.branch_inj (hwalk_bot (S.path 0 1 (by decide))))
      omega
    rw [hchi, hsig, Nat.cast_one, div_one]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.log ((1 : ℝ) / 2) ≤ (1 : ℝ) / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      rw [one_div, Real.log_inv] at h1
      linarith only [h1]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmin : min c (1 / 300 : ℝ) ≤ 1 / 300 := min_le_right _ _
    have hdiv : (1 / 300 : ℝ) * Real.sqrt 2 / Real.log 2 ≤ 1 := by
      rw [div_le_one (by linarith only [hlog2])]
      linarith only [hsqrt2, hlog2]
    have hstep : min c (1 / 300 : ℝ) * Real.sqrt 2 / Real.log 2 ≤ (1 / 300 : ℝ) * Real.sqrt 2 / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ (by linarith only [hlog2])
      exact mul_le_mul_of_nonneg_right hmin (Real.sqrt_nonneg 2)
    simpa only [Nat.cast_ofNat] using le_trans hstep hdiv
  · obtain ⟨G, hG⟩ := hlower n (by omega)
    refine ⟨G, le_trans ?_ hG⟩
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog_pos)
    exact mul_le_mul_of_nonneg_right (min_le_left c _) (Real.sqrt_nonneg (n : ℝ))

end Erdos718
