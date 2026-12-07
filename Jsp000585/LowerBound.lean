import Jsp000585.Defs
import Jsp000585.FLSTools
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős–Fajtlowicz (1981) Lower Bound for Erdős Problem #718 (`JSP-000585`)

We prove the matching lower bound of Erdős and Fajtlowicz (*Combinatorica* 1, 1981, 141–143):
$$\exists c > 0,\ \forall n \ge 3,\ \exists G : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ n),\quad
  \frac{\chi(G)}{\sigma(G)} \ge c \frac{\sqrt{n}}{\log n}.$$

The proof is 100% `MeasureTheory`-free, using exact finite counting over `E_all → Bool`
(all $2^{\binom{n}{2}}$ labeled graphs on `Fin n`) and pure `Nat` binomial bounds.
-/

open scoped Classical BigOperators

namespace Erdos718

open SimpleGraph

/-- In any clique subdivision of order `p`, every non-adjacent pair among the `p` branch
vertices must have at least one internal vertex in `univ \ branchSet`, and these internal
vertices are pairwise distinct across non-adjacent pairs. Hence `nonAdjPairCount G T ≤ n - p`. -/
lemma nonAdjPairCount_le_of_subdivision {V : Type*} [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (S : CliqueSubdivision G p) :
    let T : Finset V := Finset.univ.image S.branch
    T.card = p ∧ nonAdjPairCount G T ≤ Fintype.card V - p := by
  intro T
  have hTcard : T.card = p := by
    rw [Finset.card_image_of_injective _ S.branch_inj, Finset.card_fin]
  refine ⟨hTcard, ?_⟩
  -- For each non-adjacent ordered pair i < j, extract the first internal vertex of S.path i j hij
  let miss : Finset (Fin p × Fin p) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun q => q.1 < q.2 ∧ ¬ G.Adj (S.branch q.1) (S.branch q.2))
  have hmiss_eq : miss.card = nonAdjPairCount G T := by
    have h2 : 2 * miss.card =
        ((T ×ˢ T).filter (fun q => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)).card := by
      let A1 := miss
      let A2 := ((Finset.univ : Finset (Fin p)) ×ˢ Finset.univ).filter
        (fun q => q.2 < q.1 ∧ ¬ G.Adj (S.branch q.1) (S.branch q.2))
      have hdis : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [A1, A2, miss, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2.1 h2.2.1
      have hA2 : A2.card = A1.card := by
        apply Finset.card_bij (fun q _ => (q.2, q.1))
        · intro q hq; simp only [A1, A2, miss, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨hq.1, fun h => hq.2 h.symm⟩
        · intro q₁ _ q₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq; simp only [A1, A2, miss, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨(q.2, q.1), ⟨hq.1, fun h => hq.2 h.symm⟩, rfl⟩
      have hbij : (A1 ∪ A2).card = ((T ×ˢ T).filter (fun q => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)).card := by
        apply Finset.card_bij (fun q _ => (S.branch q.1, S.branch q.2))
        · intro q hq
          simp only [Finset.mem_union, A1, A2, miss, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and] at hq ⊢
          refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
          rcases hq with ⟨hlt, hna⟩ | ⟨hlt, hna⟩
          · exact ⟨fun h => ne_of_lt hlt (S.branch_inj h), hna⟩
          · exact ⟨fun h => ne_of_gt hlt (S.branch_inj h), hna⟩
        · intro q₁ _ q₂ _ h
          exact Prod.ext (S.branch_inj (congrArg Prod.fst h)) (S.branch_inj (congrArg Prod.snd h))
        · intro ⟨u, v⟩ huv
          simp only [Finset.mem_filter, Finset.mem_product, T, Finset.mem_image, Finset.mem_univ, true_and] at huv
          rcases huv with ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, hne, hna⟩
          have hij : i ≠ j := fun h => hne (congrArg S.branch h)
          refine ⟨(i, j), ?_, rfl⟩
          simp only [Finset.mem_union, A1, A2, miss, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          rcases lt_or_gt_of_ne hij with h | h
          · left; exact ⟨h, hna⟩
          · right; exact ⟨h, hna⟩
      rw [← hbij, Finset.card_union_of_disjoint hdis, hA2]
      change 2 * A1.card = A1.card + A1.card; omega
    have h2' := nonAdjPairCount_mul_two G T
    omega
  -- Injection from miss into univ \ T
  have hwalk_step : ∀ {a b : V} (p : G.Walk a b), a ≠ b → ∃ w, G.Adj a w ∧ w ∈ p.support := by
    intro a b p hne
    cases p with
    | nil => exact False.elim (hne rfl)
    | @cons _ w _ hadj _ =>
      exact ⟨w, hadj, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩
  have hle : miss.card ≤ (Finset.univ \ T).card := by
    have hEx : ∀ q : Fin p × Fin p, q ∈ miss → ∃ v ∈ Finset.univ \ T,
        ∃ hlt : q.1 < q.2, v ∈ (S.path q.1 q.2 hlt).support ∧ v ≠ S.branch q.1 ∧ v ≠ S.branch q.2 := by
      intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
      have hna : ¬ G.Adj (S.branch q.1) (S.branch q.2) := (Finset.mem_filter.mp hq).2.2
      have hne : S.branch q.1 ≠ S.branch q.2 := fun h => ne_of_lt hlt (S.branch_inj h)
      obtain ⟨w, hadj, hw_sup⟩ := hwalk_step (S.path q.1 q.2 hlt) hne
      have hw_ne1 : w ≠ S.branch q.1 := (G.ne_of_adj hadj).symm
      have hw_ne2 : w ≠ S.branch q.2 := fun h => hna (h ▸ hadj)
      have hw_notT : w ∉ T := by
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro r hr
        exact S.internal_disjoint_branch q.1 q.2 hlt w hw_sup hw_ne1 hw_ne2 r hr.symm
      exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_notT⟩, hlt, hw_sup, hw_ne1, hw_ne2⟩
    choose f hf_mem hf_hlt hf_sup hf_ne1 hf_ne2 using hEx
    by_cases hmiss0 : miss = ∅
    · rw [hmiss0]; simp
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hmiss0
      apply Finset.card_le_card_of_injOn (fun q => if h : q ∈ miss then f q h else f q₀ hq₀)
      · intro q hq
        have hq' : q ∈ miss := Finset.mem_coe.mp hq
        dsimp only; rw [dif_pos hq']; exact Finset.mem_coe.mpr (hf_mem q hq')
      · intro q₁ hq₁ q₂ hq₂ heq
        have hq₁' : q₁ ∈ miss := Finset.mem_coe.mp hq₁
        have hq₂' : q₂ ∈ miss := Finset.mem_coe.mp hq₂
        dsimp only at heq
        rw [dif_pos hq₁', dif_pos hq₂'] at heq
        by_contra hne
        exact S.internal_disjoint q₁.1 q₁.2 (hf_hlt q₁ hq₁') q₂.1 q₂.2 (hf_hlt q₂ hq₂') hne
          (f q₁ hq₁') ⟨hf_sup q₁ hq₁', hf_ne1 q₁ hq₁', hf_ne2 q₁ hq₁'⟩
          ⟨heq ▸ hf_sup q₂ hq₂', heq ▸ hf_ne1 q₂ hq₂', heq ▸ hf_ne2 q₂ hq₂'⟩
  rw [← hmiss_eq]
  have hsdiff : (Finset.univ \ T).card = Fintype.card V - p := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hTcard]
  omega

/-- Pure `Nat` Chernoff-style bound: `∑ j ≤ n, M.choose j ≤ 4^n * 5^M / 4^M`,
stated multiplicatively without division: `4 ^ (M - n) * ∑ j ∈ range (n + 1), M.choose j ≤ 5 ^ M`. -/
lemma sum_choose_le_five_pow (M n : ℕ) (hnM : n ≤ M) :
    4 ^ (M - n) * ∑ j ∈ Finset.range (n + 1), M.choose j ≤ 5 ^ M := by
  have hbinom : (4 + 1) ^ M = ∑ j ∈ Finset.range (M + 1), 1 ^ j * 4 ^ (M - j) * M.choose j := by
    rw [add_comm, add_pow]; simp
  have h5 : 5 ^ M = ∑ j ∈ Finset.range (M + 1), 4 ^ (M - j) * M.choose j := by
    simpa using hbinom
  rw [h5, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (n + 1), 4 ^ (M - n) * M.choose j
      ≤ ∑ j ∈ Finset.range (n + 1), 4 ^ (M - j) * M.choose j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ ∑ j ∈ Finset.range (M + 1), 4 ^ (M - j) * M.choose j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- Pure `Nat` inequality: `3 * 8^n * 5^M < 8^M` whenever `7 * n ≤ M` and `1 ≤ n`. -/
lemma three_mul_eight_pow_mul_five_pow_lt (n M : ℕ) (hn : 1 ≤ n) (hM : 7 * n ≤ M) :
    3 * 8 ^ n * 5 ^ M < 8 ^ M := by
  have h1 : 3 * (8 * 5 ^ 7) ^ n < (8 ^ 7) ^ n := by
    have hbase : 8 * 5 ^ 7 = 625000 := by norm_num
    have hbase2 : 8 ^ 7 = 2097152 := by norm_num
    rw [hbase, hbase2]
    have hsplit : n = (n - 1) + 1 := by omega
    rw [hsplit, pow_succ, pow_succ]
    have hpow : 625000 ^ (n - 1) ≤ 2097152 ^ (n - 1) :=
      Nat.pow_le_pow_left (by norm_num) (n - 1)
    have hpos : 1 ≤ 2097152 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hdecomp : M = (M - 7 * n) + 7 * n := by omega
  have h2 : 5 ^ (M - 7 * n) ≤ 8 ^ (M - 7 * n) := Nat.pow_le_pow_left (by norm_num) _
  have h2pos : 1 ≤ 5 ^ (M - 7 * n) := Nat.one_le_pow _ _ (by norm_num)
  calc 3 * 8 ^ n * 5 ^ M
      = 5 ^ (M - 7 * n) * (3 * (8 * 5 ^ 7) ^ n) := by
        conv_lhs => rw [hdecomp, pow_add, pow_mul]
        rw [mul_pow]; ring
    _ < 5 ^ (M - 7 * n) * (8 ^ 7) ^ n := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    _ ≤ 8 ^ (M - 7 * n) * (8 ^ 7) ^ n := Nat.mul_le_mul_right _ h2
    _ = 8 ^ M := by conv_rhs => rw [hdecomp, pow_add, pow_mul]

/-- The set of all non-diagonal unordered pairs on `Fin n`, of size `n.choose 2`. -/
def allPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

lemma card_allPairs (n : ℕ) : (allPairs n).card = n.choose 2 := by
  have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [Fintype.card_fin] at h
  rw [← h]
  congr 1; ext e
  simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => simp [Sym2.mk_isDiag_iff]

/-- Map a Boolean edge-indicator `f : allPairs n → Bool` to a `SimpleGraph (Fin n)`. -/
def graphOfBool {n : ℕ} (f : allPairs n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : s(u, v) ∈ allPairs n, f ⟨s(u, v), h⟩ = true
  symm := ⟨fun u v ⟨h, hf⟩ => by
    refine ⟨by rwa [Sym2.eq_swap], ?_⟩
    simpa [Sym2.eq_swap] using hf⟩
  loopless := ⟨fun u ⟨h, _⟩ => by
    simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at h
    exact h trivial⟩

/-- The subset of pairs in `allPairs n` with both endpoints inside `S : Finset (Fin n)`. -/
def pairsIn {n : ℕ} (S : Finset (Fin n)) : Finset (allPairs n) :=
  Finset.univ.filter (fun e => ∀ v ∈ e.val, v ∈ S)

lemma card_pairsIn {n : ℕ} (S : Finset (Fin n)) : (pairsIn S).card = S.card.choose 2 := by
  have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := ↥S)
  rw [Fintype.card_coe] at h
  rw [← h]
  symm
  apply Finset.card_bij (fun e he =>
    (⟨e.map Subtype.val, by
      rw [mem_edgeFinset] at he
      simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun h => he (Subtype.ext h)⟩ : allPairs n))
  · intro e _
    simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    rcases Sym2.mem_map.mp hv with ⟨u, _, rfl⟩
    exact u.prop
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)
  · intro ⟨e, he_all⟩ he
    simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huS : u ∈ S := he u (Sym2.mem_mk_left u v)
      have hvS : v ∈ S := he v (Sym2.mem_mk_right u v)
      have hne : u ≠ v := by
        have hnd := (Finset.mem_filter.mp he_all).2
        rw [Sym2.mk_isDiag_iff] at hnd; exact hnd
      refine ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_, ?_⟩
      · rw [mem_edgeFinset]
        exact fun h => hne (congrArg Subtype.val h)
      · apply Subtype.ext; rfl

/-- For any finite type `α` and subset `P : Finset α`, the number of `f : α → Bool`
whose `false`-set inside `P` has cardinality `j` is `P.card.choose j * 2 ^ (Fintype.card α - P.card)`. -/
lemma card_bool_false_eq {α : Type*} [Fintype α] (P : Finset α) (j : ℕ) :
    (Finset.univ.filter (fun f : α → Bool => (P.filter (fun x => f x = false)).card = j)).card =
      P.card.choose j * 2 ^ (Fintype.card α - P.card) := by
  -- Bijection with (P.powersetCard j) × ((univ \ P) → Bool)
  let T := P.powersetCard j ×ˢ (Finset.univ : Finset ((Finset.univ \ P : Finset α) → Bool))
  have hTcard : T.card = P.card.choose j * 2 ^ (Fintype.card α - P.card) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ]
  rw [← hTcard]
  apply Finset.card_bij (fun f _ => (P.filter (fun x => f x = false), fun x => f x.val))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hf⟩, Finset.mem_univ _⟩
  · intro f₁ _ f₂ _ heq
    have h1 : P.filter (fun x => f₁ x = false) = P.filter (fun x => f₂ x = false) := congrArg Prod.fst heq
    have h2 : (fun x : ↥(Finset.univ \ P) => f₁ x.val) = (fun x => f₂ x.val) := congrArg Prod.snd heq
    funext x
    by_cases hx : x ∈ P
    · have hiff : (f₁ x = false) ↔ (f₂ x = false) := by
        have := Finset.ext_iff.mp h1 x
        simpa [hx] using this
      cases hf1 : f₁ x <;> cases hf2 : f₂ x <;> simp_all
    · exact congrFun h2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
  · intro ⟨Q, g⟩ hQg
    simp only [T, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_univ, and_true] at hQg
    let f : α → Bool := fun x =>
      if hx : x ∈ P then !(decide (x ∈ Q))
      else g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
    refine ⟨f, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfilt : P.filter (fun x => f x = false) = Q := by
        ext x
        simp only [Finset.mem_filter, f]
        by_cases hx : x ∈ P
        · simp [hx]
        · exact ⟨fun h => False.elim (hx h.1), fun h => False.elim (hx (hQg.1 h))⟩
      rw [hfilt, hQg.2]
    · apply Prod.ext
      · ext x
        simp only [Finset.mem_filter, f]
        by_cases hx : x ∈ P
        · simp [hx]
        · exact ⟨fun h => False.elim (hx h.1), fun h => False.elim (hx (hQg.1 h))⟩
      · funext ⟨x, hx⟩
        have hxP : x ∉ P := (Finset.mem_sdiff.mp hx).2
        simp [f, hxP]

/-- Erdős–Fajtlowicz (1981) lower bound: for all `n ≥ 3`, there exists a graph `G` on `Fin n`
with `χ(G) / σ(G) ≥ (1 / 300) * √n / log n`. -/
theorem erdos_718_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ G : SimpleGraph (Fin n),
        c * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤
          (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ) := by
  refine ⟨1 / 300, by norm_num, fun n hn => ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hle : Real.exp 1 ≤ (n : ℝ) := le_trans (le_of_lt he) (by exact_mod_cast hn)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hle
  by_cases hn_small : n < 65536
  · -- Take the empty graph ⊥: χ(⊥) = 1, σ(⊥) = 1, so χ/σ = 1 ≥ (1/300) * √n / log n!
    refine ⟨⊥, ?_⟩
    have hchi : chromaticNum (⊥ : SimpleGraph (Fin n)) = 1 := by
      have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hpos : 1 ≤ chromaticNum (⊥ : SimpleGraph (Fin n)) := chromaticNum_pos _
      have hcol : (⊥ : SimpleGraph (Fin n)).Colorable 1 :=
        ⟨⟨fun _ => 0, fun hadj => False.elim hadj⟩⟩
      have hle : (⊥ : SimpleGraph (Fin n)).chromaticNumber ≤ (1 : ℕ) := hcol.chromaticNumber_le
      rw [← chromaticNum_eq_cast] at hle
      have hle' : chromaticNum (⊥ : SimpleGraph (Fin n)) ≤ 1 := Nat.cast_le.mp hle
      omega
    have hsig : cliqueSubdivNum (⊥ : SimpleGraph (Fin n)) = 1 := by
      have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hpos : 1 ≤ cliqueSubdivNum (⊥ : SimpleGraph (Fin n)) := cliqueSubdivNum_pos _
      have hle : cliqueSubdivNum (⊥ : SimpleGraph (Fin n)) ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ cliqueSubdivNum (⊥ : SimpleGraph (Fin n)) := by omega
        obtain ⟨S⟩ := hasCliqueSubdivision_mono h2 (hasCliqueSubdivision_cliqueSubdivNum (⊥ : SimpleGraph (Fin n)))
        have h01 : (0 : Fin 2) < 1 := by decide
        have hbot_eq : ∀ {a b : Fin n} (p : (⊥ : SimpleGraph (Fin n)).Walk a b), a = b := by
          intro a b p; cases p with | nil => rfl | cons hadj _ => exact False.elim hadj
        exact (by decide : (0 : Fin 2) ≠ 1) (S.branch_inj (hbot_eq (S.path 0 1 h01)))
      omega
    rw [hchi, hsig]; norm_num
    rw [div_le_one hlog_pos]
    have hsq : Real.sqrt (n : ℝ) ≤ 256 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) ≤ 65536 := by exact_mod_cast le_of_lt hn_small
      linarith
    linarith
  · -- Large regime: n ≥ 65536
    push Not at hn_small
    set klog := Nat.clog 2 n
    set a := 3 * klog
    set t := 4 * Nat.sqrt n
    have hklog_ge : 16 ≤ klog := by
      have h1 : 2 ^ 15 < n := by omega
      have h2 : 15 < klog := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr h1
      omega
    have hsqrt_ge : 256 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]; omega
    have ha_ge : 48 ≤ a := by omega
    have ht_ge : 1024 ≤ t := by omega
    have ha_le : a ≤ n := by
      -- 3 * clog 2 n ≤ n for n ≥ 65536 (since 2^klog < 2n => klog ≤ n/3)
      have h1 : 2 ^ (klog - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have h2 : klog - 1 < 2 ^ (klog - 1) := Nat.lt_two_pow_self
      -- Actually 4 * klog ≤ 2^(klog - 1) for klog ≥ 16!
      have h3 : 4 * klog ≤ 2 ^ (klog - 1) := by
        have hrec : ∀ m, 16 ≤ m → 4 * m ≤ 2 ^ (m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm16 : m < 16
            · have hm15 : m = 15 := by omega
              subst hm15; norm_num
            · have ih1 := ihm (by omega)
              have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
              rw [hsub, pow_succ]
              omega
        exact hrec klog hklog_ge
      omega
    have ht_le : t ≤ n := by
      have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have h2 : 4 * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ (by omega)
      omega
    -- Count total graphs Ω = allPairs n → Bool, |Ω| = 2 ^ (n.choose 2)
    set E := n.choose 2
    have hcard_all : Fintype.card (allPairs n) = E := by
      rw [Fintype.card_coe, card_allPairs]
    -- Event 1: BadInd = { f | ∃ A ∈ univ.powersetCard a, ∀ e ∈ pairsIn A, f e = false }
    let BadInd : Finset (allPairs n → Bool) :=
      Finset.univ.filter (fun f => ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        ∀ e ∈ pairsIn A, f e = false)
    have hBadInd_le : 3 * BadInd.card < 2 ^ E := by
      have hcov : BadInd ⊆ ((Finset.univ : Finset (Fin n)).powersetCard a).biUnion
          (fun A => Finset.univ.filter (fun f : allPairs n → Bool =>
            ((pairsIn A).filter (fun e => f e = false)).card = (pairsIn A).card)) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨A, hA, hall⟩
        refine Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [Finset.filter_true_of_mem hall]
      have hcard_le : BadInd.card ≤ n.choose a * 2 ^ (E - a.choose 2) := by
        calc BadInd.card
            ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
                (Finset.univ.filter (fun f : allPairs n → Bool =>
                  ((pairsIn A).filter (fun e => f e = false)).card = (pairsIn A).card)).card :=
              le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
          _ = ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, 2 ^ (E - a.choose 2) := by
              apply Finset.sum_congr rfl
              intro A hA
              have hcb := card_bool_false_eq (pairsIn A) (pairsIn A).card
              rw [Nat.choose_self, one_mul, hcard_all, card_pairsIn, (Finset.mem_powersetCard.mp hA).2] at hcb
              convert hcb
              rw [card_pairsIn, (Finset.mem_powersetCard.mp hA).2]
          _ = n.choose a * 2 ^ (E - a.choose 2) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
      have hach_le : a.choose 2 ≤ E := Nat.choose_le_choose 2 ha_le
      -- Show 3 * n.choose a < 2 ^ (a.choose 2)
      have h3n : 3 * n.choose a < 2 ^ (a.choose 2) := by
        have hch : n.choose a ≤ n ^ a := by
          have h1 : n.choose a * a.factorial ≤ n ^ a := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow n a
          exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos a)) h1
        have hn_le : n ≤ 2 ^ klog := Nat.le_pow_clog (by norm_num) n
        have hpow_le : n ^ a ≤ 2 ^ (klog * a) := by
          calc n ^ a ≤ (2 ^ klog) ^ a := Nat.pow_le_pow_left hn_le a
            _ = 2 ^ (klog * a) := (pow_mul 2 klog a).symm
        have hexp_gap : klog * a + 2 ≤ a.choose 2 := by
          have h2 : 2 * a.choose 2 = a * (a - 1) := by
            rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self a with ⟨m, hm⟩; omega
          have ha_eq : a = 3 * klog := rfl
          have hk16 : 16 ≤ klog := hklog_ge
          have ha_sub : (a - 1) + 1 = a := by omega
          nlinarith
        calc 3 * n.choose a ≤ 3 * 2 ^ (klog * a) := Nat.mul_le_mul_left 3 (le_trans hch hpow_le)
          _ < 4 * 2 ^ (klog * a) := by
              have : 0 < 2 ^ (klog * a) := pow_pos (by norm_num) _
              omega
          _ = 2 ^ (klog * a + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ (a.choose 2) := Nat.pow_le_pow_right (by norm_num) hexp_gap
      calc 3 * BadInd.card
          ≤ 3 * (n.choose a * 2 ^ (E - a.choose 2)) := Nat.mul_le_mul_left 3 hcard_le
        _ = (3 * n.choose a) * 2 ^ (E - a.choose 2) := by ring
        _ < 2 ^ (a.choose 2) * 2 ^ (E - a.choose 2) :=
            Nat.mul_lt_mul_of_pos_right h3n (pow_pos (by norm_num) _)
        _ = 2 ^ E := by rw [← pow_add, Nat.add_sub_of_le hach_le]
    -- Event 2: BadSub = { f | ∃ T ∈ univ.powersetCard t, ((pairsIn T).filter (f · = false)).card ≤ n }
    let BadSub : Finset (allPairs n → Bool) :=
      Finset.univ.filter (fun f => ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ((pairsIn T).filter (fun e => f e = false)).card ≤ n)
    have hBadSub_le : 3 * BadSub.card < 2 ^ E := by
      set M := t.choose 2
      have hM_ge : 7 * n ≤ M := by
        have h2 : 2 * M = t * (t - 1) := by
          dsimp only [M]; rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self t with ⟨m, hm⟩; omega
        have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
        have ht_eq : t = 4 * Nat.sqrt n := rfl
        have hsr : 256 ≤ Nat.sqrt n := hsqrt_ge
        have ht_sub : (t - 1) + 1 = t := by omega
        nlinarith
      have hM_leE : M ≤ E := Nat.choose_le_choose 2 ht_le
      have hcov : BadSub ⊆ ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion
          (fun T => (Finset.range (n + 1)).biUnion (fun j =>
            Finset.univ.filter (fun f : allPairs n → Bool =>
              ((pairsIn T).filter (fun e => f e = false)).card = j))) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨T, hT, hle⟩
        refine Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_biUnion.mpr
          ⟨((pairsIn T).filter (fun e => f e = false)).card, Finset.mem_range.mpr (by omega), ?_⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard_le : BadSub.card ≤ n.choose t * (∑ j ∈ Finset.range (n + 1), M.choose j) * 2 ^ (E - M) := by
        calc BadSub.card
            ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                ((Finset.range (n + 1)).biUnion (fun j =>
                  Finset.univ.filter (fun f : allPairs n → Bool =>
                    ((pairsIn T).filter (fun e => f e = false)).card = j))).card :=
              le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
          _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                ∑ j ∈ Finset.range (n + 1),
                  (Finset.univ.filter (fun f : allPairs n → Bool =>
                    ((pairsIn T).filter (fun e => f e = false)).card = j)).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
          _ = ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                ∑ j ∈ Finset.range (n + 1), M.choose j * 2 ^ (E - M) := by
              apply Finset.sum_congr rfl; intro T hT
              apply Finset.sum_congr rfl; intro j _
              have hcb := card_bool_false_eq (pairsIn T) j
              rw [hcard_all, card_pairsIn, (Finset.mem_powersetCard.mp hT).2] at hcb
              convert hcb
          _ = n.choose t * (∑ j ∈ Finset.range (n + 1), M.choose j) * 2 ^ (E - M) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul,
                ← Finset.sum_mul, mul_assoc]
      have hnt_le : n.choose t ≤ 2 ^ n := by
        have := Nat.sum_range_choose n
        calc n.choose t ≤ ∑ k ∈ Finset.range (n + 1), n.choose k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ n := this
      have hsum_bd := sum_choose_le_five_pow M n (by omega)
      have h8lt := three_mul_eight_pow_mul_five_pow_lt n M (by omega) hM_ge
      -- Multiply by 4^(M - n): 4^(M - n) * (3 * n.choose t * ∑ M.choose j) ≤ 3 * 2^n * 5^M,
      -- while 4^(M - n) * 2^M = 2^(3M - 2n) = 8^M / 4^n, i.e., multiply by 4^n * 4^(M - n) = 4^M!
      have hcore : 3 * (n.choose t * ∑ j ∈ Finset.range (n + 1), M.choose j) < 2 ^ M := by
        have hmul : 4 ^ M * (3 * (n.choose t * ∑ j ∈ Finset.range (n + 1), M.choose j)) < 4 ^ M * 2 ^ M := by
          have h4eq : 4 ^ M = 4 ^ n * 4 ^ (M - n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          calc 4 ^ M * (3 * (n.choose t * ∑ j ∈ Finset.range (n + 1), M.choose j))
              = 3 * (n.choose t * 4 ^ n) * (4 ^ (M - n) * ∑ j ∈ Finset.range (n + 1), M.choose j) := by
                rw [h4eq]; ring
            _ ≤ 3 * (2 ^ n * 4 ^ n) * 5 ^ M :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hnt_le)) hsum_bd
            _ = 3 * 8 ^ n * 5 ^ M := by rw [← mul_pow]; norm_num
            _ < 8 ^ M := h8lt
            _ = 4 ^ M * 2 ^ M := by rw [← mul_pow]; norm_num
        exact Nat.lt_of_mul_lt_mul_left hmul
      calc 3 * BadSub.card
          ≤ 3 * (n.choose t * (∑ j ∈ Finset.range (n + 1), M.choose j) * 2 ^ (E - M)) :=
            Nat.mul_le_mul_left 3 hcard_le
        _ = (3 * (n.choose t * ∑ j ∈ Finset.range (n + 1), M.choose j)) * 2 ^ (E - M) := by ring
        _ < 2 ^ M * 2 ^ (E - M) := Nat.mul_lt_mul_of_pos_right hcore (pow_pos (by norm_num) _)
        _ = 2 ^ E := by rw [← pow_add, Nat.add_sub_of_le hM_leE]
    -- Therefore ∃ f ∉ BadInd ∪ BadSub!
    have htot : (BadInd ∪ BadSub).card < (Finset.univ : Finset (allPairs n → Bool)).card := by
      have huniv : (Finset.univ : Finset (allPairs n → Bool)).card = 2 ^ E := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard_all]
      have hu := Finset.card_union_le BadInd BadSub
      omega
    obtain ⟨f, hf_mem⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega : 0 < (Finset.univ \ (BadInd ∪ BadSub)).card)
    have hf_notInd : f ∉ BadInd := fun h => (Finset.mem_sdiff.mp hf_mem).2 (Finset.mem_union_left _ h)
    have hf_notSub : f ∉ BadSub := fun h => (Finset.mem_sdiff.mp hf_mem).2 (Finset.mem_union_right _ h)
    set G := graphOfBool f
    refine ⟨G, ?_⟩
    -- 1. indepNumNat G < a
    have hind_lt : indepNumNat G < a := by
      by_contra hge
      push Not at hge
      obtain ⟨I, hIind, hIcard⟩ := exists_max_indepSet G
      obtain ⟨A, hAI, hAcard⟩ := Finset.exists_subset_card_eq (by omega : a ≤ I.card)
      apply hf_notInd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, A,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩, ?_⟩
      intro ⟨e, he_all⟩ he
      cases hfval : f ⟨e, he_all⟩ with
      | false => rfl
      | true =>
        exfalso
        induction e using Sym2.ind with
        | _ u v =>
          have huA : u ∈ A := (Finset.mem_filter.mp he).2 u (Sym2.mem_mk_left u v)
          have hvA : v ∈ A := (Finset.mem_filter.mp he).2 v (Sym2.mem_mk_right u v)
          have hne : u ≠ v := by
            have hnd := (Finset.mem_filter.mp he_all).2
            rw [Sym2.mk_isDiag_iff] at hnd; exact hnd
          have hadj : G.Adj u v := ⟨he_all, hfval⟩
          exact hIind (hAI huA) (hAI hvA) hne hadj
    -- 2. cliqueSubdivNum G < t
    have hsig_lt : cliqueSubdivNum G < t := by
      by_contra hge
      push Not at hge
      obtain ⟨S⟩ := hasCliqueSubdivision_mono hge (hasCliqueSubdivision_cliqueSubdivNum G)
      obtain ⟨hTcard, hTna⟩ := nonAdjPairCount_le_of_subdivision S
      set T : Finset (Fin n) := Finset.univ.image S.branch
      have hTcard' : T.card = t := by convert hTcard
      apply hf_notSub
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, T,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard'⟩, ?_⟩
      -- Show ((pairsIn T).filter (f · = false)).card = nonAdjPairCount G T ≤ n - t ≤ n
      have heq_na : ((pairsIn T).filter (fun e => f e = false)).card = nonAdjPairCount G T := by
        have h2 : 2 * ((pairsIn T).filter (fun e => f e = false)).card =
            ((T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card := by
          -- Fiber over e = s(p.1, p.2) has size 2 for each e ∈ (pairsIn T).filter (f · = false)
          let B := (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
          have hmap : ∀ p ∈ B, ∃ h : s(p.1, p.2) ∈ allPairs n,
              (⟨s(p.1, p.2), h⟩ : allPairs n) ∈ (pairsIn T).filter (fun e => f e = false) := by
            intro ⟨u, v⟩ hp
            simp only [B, Finset.mem_filter, Finset.mem_product] at hp
            have hmem : s(u, v) ∈ allPairs n := by
              simp [allPairs, Sym2.mk_isDiag_iff, hp.2.1]
            refine ⟨hmem, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
            · intro w hw
              rcases Sym2.mem_iff.mp hw with rfl | rfl; exact hp.1.1; exact hp.1.2
            · cases hfval : f ⟨s(u, v), hmem⟩ with
              | false => rfl
              | true => exact False.elim (hp.2.2 ⟨hmem, hfval⟩)
          -- Sum fiber sizes over (pairsIn T).filter (f · = false)
          let mapE (p : Fin n × Fin n) : Sym2 (Fin n) := s(p.1, p.2)
          have hcardB : B.card = ∑ e ∈ ((pairsIn T).filter (fun e => f e = false)),
              (B.filter (fun p => mapE p = e.val)).card := by
            -- Partition B by mapE
            have h1 := Finset.card_eq_sum_card_fiberwise
              (f := mapE) (s := B) (t := ((pairsIn T).filter (fun e => f e = false)).image Subtype.val)
              (fun p hp => by
                obtain ⟨hm, hpm⟩ := hmap p hp
                exact Finset.mem_image.mpr ⟨⟨s(p.1, p.2), hm⟩, hpm, rfl⟩)
            rw [h1, Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          have hfib2 : ∀ e ∈ ((pairsIn T).filter (fun e => f e = false)),
              (B.filter (fun p => mapE p = e.val)).card = 2 := by
            intro ⟨e, he_all⟩ he
            have hfe : f ⟨e, he_all⟩ = false := (Finset.mem_filter.mp he).2
            have heT : ∀ v ∈ e, v ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
            induction e using Sym2.ind with
            | _ u v =>
              have hne : u ≠ v := by
                have := (Finset.mem_filter.mp he_all).2
                rw [Sym2.mk_isDiag_iff] at this; exact this
              have huT : u ∈ T := heT u (Sym2.mem_mk_left u v)
              have hvT : v ∈ T := heT v (Sym2.mem_mk_right u v)
              have hna : ¬ G.Adj u v := fun ⟨hmem, htrue⟩ => by
                rw [hfe] at htrue; simp at htrue
              have hset : B.filter (fun p => mapE p = s(u, v)) = {(u, v), (v, u)} := by
                ext ⟨a, b⟩
                simp only [B, mapE, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
                constructor
                · rintro ⟨_, h⟩; exact h
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨⟨huT, hvT⟩, hne, hna⟩, Or.inl ⟨rfl, rfl⟩⟩
                  · exact ⟨⟨⟨hvT, huT⟩, hne.symm, fun h => hna h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
              rw [hset, Finset.card_pair (fun h => hne (congrArg Prod.fst h))]
          rw [hcardB, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
        have h2' := nonAdjPairCount_mul_two G T
        have h2eq : ((T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card =
            2 * nonAdjPairCount G T := by
          convert h2'.symm
        omega
      rw [heq_na]
      have hTna' : nonAdjPairCount G T ≤ Fintype.card (Fin n) - t := by convert hTna
      rw [Fintype.card_fin] at hTna'
      omega
    -- 3. Combine: χ(G) ≥ n / a and σ(G) ≤ t => χ(G) / σ(G) ≥ (1 / 300) * √n / log n!
    have hchi_mul := card_le_chromaticNum_mul_indepNum G
    rw [Fintype.card_fin] at hchi_mul
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hsig_pos : 1 ≤ cliqueSubdivNum G := cliqueSubdivNum_pos G
    have hsig_pos_r : (0 : ℝ) < (cliqueSubdivNum G : ℝ) := by exact_mod_cast hsig_pos
    have ha_pos_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ht_pos_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    -- Bound a ≤ 6 * log n (since klog ≤ log n / log 2 + 1 and log 2 > 0.69)
    have ha_ub : (a : ℝ) ≤ 6 * Real.log (n : ℝ) := by
      have hk1 : (2 : ℝ) ^ (klog - 1) < (n : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hlog_pow : ((klog - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_lt_log (pow_pos (by norm_num) _) hk1
      have hksub : ((klog - 1 : ℕ) : ℝ) = (klog : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hksub] at hlog_pow
      have hk16 : (16 : ℝ) ≤ (klog : ℝ) := by exact_mod_cast hklog_ge
      have ha_eq : (a : ℝ) = 3 * (klog : ℝ) := by exact_mod_cast (rfl : a = 3 * klog)
      nlinarith
    -- Bound t ≤ 4 * √n
    have ht_ub : (t : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
      have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity), sq]
        exact_mod_cast Nat.sqrt_le n
      have ht_eq : (t : ℝ) = 4 * (Nat.sqrt n : ℝ) := by exact_mod_cast (rfl : t = 4 * Nat.sqrt n)
      linarith
    -- n ≤ χ * a and σ ≤ t ⇒ n ≤ χ * (6 log n) and σ ≤ 4 √n ⇒ (1/24) √n / log n ≤ χ / σ!
    have hn_le_chi : (n : ℝ) ≤ (chromaticNum G : ℝ) * (a : ℝ) := by
      have : n ≤ chromaticNum G * a := le_trans hchi_mul (Nat.mul_le_mul_left _ (le_of_lt hind_lt))
      exact_mod_cast this
    have hsig_le_t : (cliqueSubdivNum G : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_lt hsig_lt
    rw [div_le_div_iff₀ hlog_pos hsig_pos_r]
    have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have h1 : (1 / 300 : ℝ) * Real.sqrt (n : ℝ) * (cliqueSubdivNum G : ℝ) ≤
        (1 / 300 : ℝ) * Real.sqrt (n : ℝ) * (4 * Real.sqrt (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (le_trans hsig_le_t ht_ub) (by positivity)
    have h2 : (1 / 300 : ℝ) * Real.sqrt (n : ℝ) * (4 * Real.sqrt (n : ℝ)) = (4 / 300 : ℝ) * (n : ℝ) := by
      calc (1 / 300 : ℝ) * Real.sqrt (n : ℝ) * (4 * Real.sqrt (n : ℝ))
          = (4 / 300 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = (4 / 300 : ℝ) * (n : ℝ) := by rw [hsqrt_sq]
    have h3 : (n : ℝ) ≤ (chromaticNum G : ℝ) * (6 * Real.log (n : ℝ)) :=
      le_trans hn_le_chi (mul_le_mul_of_nonneg_left ha_ub (by positivity))
    nlinarith

end Erdos718
