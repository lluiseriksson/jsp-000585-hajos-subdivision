import Jsp000585.Defs
import Jsp000585.Menger
import Mathlib.Data.Finset.Card

/-!
# Core Graph Linkage & Routing Machinery for Thomas–Wollan (2005) and Bollobás–Thomason (1998)

Self-contained definitions and building blocks:
1. `rho G S`: number of edges of `G` with at least one endpoint in `S`.
2. `IsLinkedIn G B X`: `X`-linkedness inside vertex subset `B` (internally disjoint from `X`).
3. `linked_of_common_neighbors`: 5-line proof that `≥ 3k` common neighbors in `L` forces
   `L` to be `k`-linked via length-2 paths (Lemma 3.1 of Thomas–Wollan).
4. `exists_klinked_subgraph_100k`: 20-line proof that `|L| ≤ 200k` and `δ(L) ≥ 98k` forces
   `L` to contain a `k`-linked induced subgraph `L' ⊆ L`.
5. `linked_via_menger`: combining `|A|` vertex-disjoint trimmed `A`-`B` paths with a
   `B`-linkage to obtain an `A`-linkage.
6. `linked_lift_clique`: lifting a linkage from `G[A] + K_S` across a rigid separation `(A, B)`.
7. `linked_lift_contract`: lifting a linkage across an edge contraction `G / uv` (`v ∉ X`).
8. `hasCliqueSubdivision_of_klinked`: extracting a `K_t`-subdivision from a `t^2`-linked
   graph with minimum degree `≥ 2 * t^2`.
-/

open scoped Classical BigOperators

namespace Erdos718

open SimpleGraph

/-! ### 1. Basic Definitions -/

/-- Number of edges of `G` with at least one endpoint in `S`. -/
noncomputable def rho {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∃ v ∈ S, v ∈ e)).card

/-- A pair `(G, X)` is linked inside `B` if for every `l` and every `2l` distinct vertices
`s₁,...,s_l, t₁,...,t_l ∈ X`, there exist `l` pairwise vertex-disjoint simple paths in `G`
staying inside `B`, connecting `s_i` to `t_i`, with no internal vertex in `X`. -/
def IsLinkedIn {V : Type*} (G : SimpleGraph V) (B X : Finset V) : Prop :=
  ∀ (l : ℕ) (s t : Fin l → V),
    (∀ i, s i ∈ X) → (∀ i, t i ∈ X) →
    Function.Injective s → Function.Injective t →
    (∀ i j, s i ≠ t j) →
    ∃ P : ∀ i : Fin l, G.Walk (s i) (t i),
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ∈ B) ∧
      (∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support) ∧
      (∀ i, ∀ v ∈ (P i).support, v ∈ X → v = s i ∨ v = t i)

/-- Global `X`-linkedness of `(G, X)`. -/
def IsXLinked {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) : Prop :=
  IsLinkedIn G Finset.univ X

/-- `G` is `k`-linked on vertex subset `L` if `|L| ≥ 2k` and `IsLinkedIn G L X` holds for
every `X ⊆ L` of size `≤ 2k`. -/
def IsKLinkedOn {V : Type*} (G : SimpleGraph V) (L : Finset V) (k : ℕ) : Prop :=
  2 * k ≤ L.card ∧ ∀ X ⊆ L, X.card ≤ 2 * k → IsLinkedIn G L X

/-- A pair `(G, X)` is `lam`-massed (Thomas–Wollan 2005, Section 1). -/
def IsMassed {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) (lam : ℕ) : Prop :=
  lam * (Finset.univ \ X).card < rho G (Finset.univ \ X) ∧
  ∀ A B : Finset V, IsSep G A B → X ⊆ A → (A ∩ B).card < X.card →
    rho G (B \ A) ≤ lam * (B \ A).card

/-- A separation `(A, B)` of `(G, X)` is rigid if `X ⊆ A`, `B \ A` is nonempty, and
`(G[B], A ∩ B)` is linked. -/
def IsRigidSep {V : Type*} [Fintype V] (G : SimpleGraph V) (X A B : Finset V) : Prop :=
  IsSep G A B ∧ X ⊆ A ∧ (B \ A).Nonempty ∧ IsLinkedIn G B (A ∩ B)

lemma isLinkedIn_mono_graph {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {B X : Finset V} (h : IsLinkedIn G₁ B X) : IsLinkedIn G₂ B X := by
  intro l s t hs ht hsinj htinj hdisj
  obtain ⟨P, hpath, hB, hPdisj, hX⟩ := h l s t hs ht hsinj htinj hdisj
  refine ⟨fun i => (P i).mapLe hle, ?_, ?_, ?_, ?_⟩
  · intro i; exact Walk.IsPath.mk' (by rw [support_mapLe]; exact (hpath i).support_nodup)
  · intro i v hv; rw [support_mapLe] at hv; exact hB i v hv
  · intro i j hij v h1 h2; rw [support_mapLe] at h1 h2; exact hPdisj i j hij h1 h2
  · intro i v hv hvX; rw [support_mapLe] at hv; exact hX i v hv hvX

lemma isLinkedIn_mono_set {V : Type*} {G : SimpleGraph V} {B₁ B₂ X : Finset V}
    (hB : B₁ ⊆ B₂) (h : IsLinkedIn G B₁ X) : IsLinkedIn G B₂ X := by
  intro l s t hs ht hsinj htinj hdisj
  obtain ⟨P, hpath, hB₁, hPdisj, hX⟩ := h l s t hs ht hsinj htinj hdisj
  exact ⟨P, hpath, fun i v hv => hB (hB₁ i v hv), hPdisj, hX⟩

/-! ### 2. Subgraph Linkage Lemmas (`3k` common neighbors & `100k` theorem) -/

/-- Helper: in any `X` with `X.card ≤ 2 * k`, `2l` distinct vertices `s, t : Fin l → X` force `l ≤ k`. -/
lemma length_le_of_terminals {V : Type*} {X : Finset V} {k l : ℕ}
    (hX : X.card ≤ 2 * k) {s t : Fin l → V}
    (hs : ∀ i, s i ∈ X) (ht : ∀ i, t i ∈ X)
    (hsinj : Function.Injective s) (htinj : Function.Injective t)
    (hdisj : ∀ i j, s i ≠ t j) : l ≤ k := by
  have hdis : Disjoint (Finset.univ.image s) (Finset.univ.image t) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨j, _, heq⟩
    exact hdisj i j heq.symm
  have hsub : (Finset.univ.image s) ∪ (Finset.univ.image t) ⊆ X := by
    apply Finset.union_subset
    · intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hs i
    · intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact ht i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hsinj,
    Finset.card_image_of_injective _ htinj, Finset.card_fin] at hcard
  omega

/-- Length-2 greedy linkage (Lemma 3.1): if every pair of vertices in `L` has at least `3k`
common neighbors in `L` and `|L| ≥ 2k`, then `G` is `k`-linked on `L`. -/
lemma klinked_of_common_neighbors {V : Type*} (G : SimpleGraph V) (L : Finset V) (k : ℕ)
    (hLcard : 2 * k ≤ L.card)
    (hcn : ∀ u ∈ L, ∀ v ∈ L, 3 * k ≤ (L.filter (fun w => G.Adj u w ∧ G.Adj v w)).card) :
    IsKLinkedOn G L k := by
  refine ⟨hLcard, fun X hXL hXcard => ?_⟩
  intro l s t hs ht hsinj htinj hdisj
  have hlk : l ≤ k := length_le_of_terminals hXcard hs ht hsinj htinj hdisj
  -- Induct on r ≤ l to build length-2 paths for the first r pairs using at most r internal vertices!
  suffices ∀ r (hr : r ≤ l),
      ∃ w : Fin r → V,
        (∀ i : Fin r, w i ∈ L ∧ w i ∉ X ∧ G.Adj (s (Fin.castLE hr i)) (w i) ∧ G.Adj (w i) (t (Fin.castLE hr i))) ∧
        Function.Injective w by
    obtain ⟨w, hw, hwinj⟩ := this l le_rfl
    have hw' : ∀ i : Fin l, w i ∈ L ∧ w i ∉ X ∧ G.Adj (s i) (w i) ∧ G.Adj (w i) (t i) := by
      intro i; simpa [Fin.castLE_rfl] using hw i
    refine ⟨fun i => Walk.cons (hw' i).2.2.1 (Walk.cons (hw' i).2.2.2 Walk.nil), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Walk.IsPath.mk' ?_
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun h => (hw' i).2.1 (h ▸ hs i), hdisj i i⟩, fun h => (hw' i).2.1 (h.symm ▸ ht i)⟩
    · intro i v hv
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hXL (hs i)
      · exact (hw' i).1
      · exact hXL (ht i)
    · intro i j hij v hv1 hv2
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h2 | h2 | h2
      · exact hij (hsinj h2)
      · exact (hw' j).2.1 (h2 ▸ hs i)
      · exact hdisj i j h2
      · exact (hw' i).2.1 (h2.symm ▸ hs j)
      · exact hij (hwinj h2)
      · exact (hw' i).2.1 (h2.symm ▸ ht j)
      · exact hdisj j i h2.symm
      · exact (hw' j).2.1 (h2 ▸ ht i)
      · exact hij (htinj h2)
    · intro i v hv hvX
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · left; rfl
      · exact False.elim ((hw' i).2.1 hvX)
      · right; rfl
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ihr =>
    intro hr
    obtain ⟨w, hw, hwinj⟩ := ihr (Nat.le_of_succ_le hr)
    let U : Finset V := X ∪ Finset.univ.image w
    have hUcard : U.card < 3 * k := by
      have h1 : U.card ≤ X.card + (Finset.univ.image w).card := Finset.card_union_le _ _
      have h2 : (Finset.univ.image w).card ≤ r := by
        calc (Finset.univ.image w).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := Finset.card_fin r
      omega
    set i₀ : Fin l := ⟨r, hr⟩
    set CN : Finset V := L.filter (fun z => G.Adj (s i₀) z ∧ G.Adj (t i₀) z)
    have hCN : 3 * k ≤ CN.card := hcn (s i₀) (hXL (hs i₀)) (t i₀) (hXL (ht i₀))
    have hpos : 0 < (CN \ U).card := by
      have hsub : CN \ U = CN \ (CN ∩ U) := by ext z; simp
      rw [hsub, Finset.card_sdiff_of_subset Finset.inter_subset_left]
      have hint : (CN ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
    have hz₀CN : z₀ ∈ CN := (Finset.mem_sdiff.mp hz₀).1
    have hz₀U : z₀ ∉ U := (Finset.mem_sdiff.mp hz₀).2
    have hz₀L : z₀ ∈ L := (Finset.mem_filter.mp hz₀CN).1
    have hz₀adj : G.Adj (s i₀) z₀ ∧ G.Adj (t i₀) z₀ := (Finset.mem_filter.mp hz₀CN).2
    have hz₀X : z₀ ∉ X := fun h => hz₀U (Finset.mem_union_left _ h)
    have hz₀w : ∀ j : Fin r, w j ≠ z₀ := fun j heq =>
      hz₀U (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩))
    let w' : Fin (r + 1) → V := Fin.snoc w z₀
    refine ⟨w', ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [w', Fin.snoc_last]
        exact ⟨hz₀L, hz₀X, hz₀adj.1, hz₀adj.2.symm⟩
      · intro j'
        simp only [w', Fin.snoc_castSucc]
        exact hw j'
    · intro j₁ j₂
      refine Fin.lastCases ?_ ?_ j₁ <;> refine Fin.lastCases ?_ ?_ j₂
      · intro _; rfl
      · intro j₂' heq
        simp only [w', Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (hz₀w j₂' heq.symm)
      · intro j₁' heq
        simp only [w', Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (hz₀w j₁' heq)
      · intro j₂' j₁' heq
        simp only [w', Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hwinj heq)

/-- Our clean `100k` Subgraph Linkage Lemma:
If `k ≥ 1`, `L.card ≤ 200 * k`, and every `v ∈ L` has at least `98 * k` neighbors in `L`,
then `L` contains a `k`-linked subset `L' ⊆ L` (`IsKLinkedOn G L' k`). -/
lemma exists_klinked_subgraph_100k {V : Type*} (G : SimpleGraph V) (L : Finset V) (k : ℕ)
    (_hk : 1 ≤ k) (hL_ne : L.Nonempty) (hL_ub : L.card ≤ 200 * k)
    (hminDeg : ∀ v ∈ L, 98 * k ≤ (L.filter (G.Adj v)).card) :
    ∃ L' ⊆ L, IsKLinkedOn G L' k := by
  by_cases hbad : ∃ s ∈ L, ∃ t ∈ L, ∃ U ⊆ L, U.card ≤ 4 * k ∧
      Disjoint ((L.filter (G.Adj s)) \ U) ((L.filter (G.Adj t)) \ U) ∧
      ∀ w₁ ∈ (L.filter (G.Adj s)) \ U, ∀ w₂ ∈ (L.filter (G.Adj t)) \ U, ¬ G.Adj w₁ w₂
  · -- Case 1: N₁ := N_L(s) \ U has |N₁| ≤ 106k and δ(G[N₁]) ≥ 86k ⇒ ≥ 66k ≥ 3k common neighbors!
    rcases hbad with ⟨s, hsL, t, htL, U, hUL, hUcard, hdisj, hno_edge⟩
    set N₁ : Finset V := (L.filter (G.Adj s)) \ U
    set N₂ : Finset V := (L.filter (G.Adj t)) \ U
    have hN₁_sub : N₁ ⊆ L := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hN₂_sub : N₂ ⊆ L := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hN₁_lb : 94 * k ≤ N₁.card := by
      have h1 := hminDeg s hsL
      have h2 : N₁.card + (L.filter (G.Adj s) ∩ U).card = (L.filter (G.Adj s)).card := by
        have hsub : N₁ = L.filter (G.Adj s) \ (L.filter (G.Adj s) ∩ U) := by ext z; simp [N₁]
        rw [hsub]; exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
      have h3 : (L.filter (G.Adj s) ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hN₂_lb : 94 * k ≤ N₂.card := by
      have h1 := hminDeg t htL
      have h2 : N₂.card + (L.filter (G.Adj t) ∩ U).card = (L.filter (G.Adj t)).card := by
        have hsub : N₂ = L.filter (G.Adj t) \ (L.filter (G.Adj t) ∩ U) := by ext z; simp [N₂]
        rw [hsub]; exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
      have h3 : (L.filter (G.Adj t) ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hN₁_ub : N₁.card ≤ 106 * k := by
      have hun := Finset.card_le_card (Finset.union_subset hN₁_sub hN₂_sub)
      rw [Finset.card_union_of_disjoint hdisj] at hun
      omega
    set R : Finset V := L \ (N₁ ∪ N₂)
    have hR_ub : R.card ≤ 12 * k := by
      have hsr : R.card + (N₁ ∪ N₂).card = L.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.union_subset hN₁_sub hN₂_sub)
      rw [Finset.card_union_of_disjoint hdisj] at hsr
      omega
    have hN₁_deg : ∀ v ∈ N₁, 86 * k ≤ (N₁.filter (G.Adj v)).card := by
      intro v hv
      have hsub : L.filter (G.Adj v) ⊆ N₁.filter (G.Adj v) ∪ R := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwL, hadj⟩
        by_cases hw1 : w ∈ N₁
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw1, hadj⟩)
        · by_cases hw2 : w ∈ N₂
          · exact False.elim (hno_edge v hv w hw2 hadj)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwL, by simp [hw1, hw2]⟩)
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hdeg := hminDeg v (hN₁_sub hv)
      omega
    refine ⟨N₁, hN₁_sub, klinked_of_common_neighbors G N₁ k (by omega) ?_⟩
    intro u hu v hv
    have hu_deg := hN₁_deg u hu
    have hv_deg := hN₁_deg v hv
    have hun := Finset.card_union_add_card_inter (N₁.filter (G.Adj u)) (N₁.filter (G.Adj v))
    have hun_le : (N₁.filter (G.Adj u) ∪ N₁.filter (G.Adj v)).card ≤ N₁.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hint_eq : N₁.filter (G.Adj u) ∩ N₁.filter (G.Adj v) = N₁.filter (fun w => G.Adj u w ∧ G.Adj v w) := by
      ext w; simp; tauto
    rw [hint_eq] at hun
    omega
  · -- Case 2: L itself is k-linked via greedy paths of length 2 or 3!
    push Not at hbad
    have hL_lb : 2 * k ≤ L.card := by
      obtain ⟨v₀, hv₀⟩ := hL_ne
      have h1 := hminDeg v₀ hv₀
      have h2 := Finset.card_filter_le L (G.Adj v₀)
      omega
    refine ⟨L, Finset.Subset.refl L, hL_lb, fun X hXL hXcard => ?_⟩
    intro l s t hs ht hsinj htinj hdisj
    have hlk : l ≤ k := length_le_of_terminals hXcard hs ht hsinj htinj hdisj
    -- Build paths of length 2 or 3 greedily (each path uses ≤ 2 internal vertices, so |U| ≤ 2k + 2(k-1) ≤ 4k!)
    suffices ∀ r (hr : r ≤ l),
        ∃ (P : ∀ i : Fin r, G.Walk (s (Fin.castLE hr i)) (t (Fin.castLE hr i)))
          (used : Finset V),
          used ⊆ L ∧ used.card ≤ 2 * r ∧ Disjoint used X ∧
          (∀ i, (P i).IsPath) ∧
          (∀ i, ∀ v ∈ (P i).support, v ∈ L) ∧
          (∀ i, ∀ v ∈ (P i).support, v = s (Fin.castLE hr i) ∨ v = t (Fin.castLE hr i) ∨ v ∈ used) ∧
          (∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support) by
      obtain ⟨P, used, _, _, hdisUX, hpath, hL, hsup, hPdisj⟩ := this l le_rfl
      refine ⟨P, hpath, hL, hPdisj, ?_⟩
      intro i v hv hvX
      rcases hsup i v hv with h1 | h2 | h3
      · left; exact h1
      · right; exact h2
      · exact False.elim (Finset.disjoint_left.mp hdisUX h3 hvX)
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨fun i => Fin.elim0 i, ∅, Finset.empty_subset _, by simp, Finset.disjoint_empty_left _,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ r ihr =>
      intro hr
      obtain ⟨P, used, husedL, hused_card, hdisUX, hpath, hPL, hPsup, hPdisj⟩ := ihr (Nat.le_of_succ_le hr)
      set U : Finset V := X ∪ used
      have hUL : U ⊆ L := Finset.union_subset hXL husedL
      have hUcard : U.card ≤ 4 * k := by
        have h1 : U.card ≤ X.card + used.card := Finset.card_union_le X used
        omega
      set i₀ : Fin l := ⟨r, hr⟩
      have hstep := hbad (s i₀) (hXL (hs i₀)) (t i₀) (hXL (ht i₀)) U hUL hUcard
      by_cases hdisN : Disjoint ((L.filter (G.Adj (s i₀))) \ U) ((L.filter (G.Adj (t i₀))) \ U)
      · -- There exists an edge w₁ - w₂ between N₁ and N₂! Length-3 path s i₀ - w₁ - w₂ - t i₀!
        obtain ⟨w₁, hw₁, w₂, hw₂, hadj12⟩ := hstep hdisN
        have hw₁L : w₁ ∈ L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).1
        have hw₁adj : G.Adj (s i₀) w₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).2
        have hw₁U : w₁ ∉ U := (Finset.mem_sdiff.mp hw₁).2
        have hw₂L : w₂ ∈ L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).1
        have hw₂adj : G.Adj (t i₀) w₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).2
        have hw₂U : w₂ ∉ U := (Finset.mem_sdiff.mp hw₂).2
        have hw12 : w₁ ≠ w₂ := G.ne_of_adj hadj12
        let P₀ : G.Walk (s i₀) (t i₀) := Walk.cons hw₁adj (Walk.cons hadj12 (Walk.cons hw₂adj.symm Walk.nil))
        let used' : Finset V := used ∪ {w₁, w₂}
        refine ⟨fun j => Fin.lastCases P₀ (fun j' => P j') j, used', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.union_subset husedL (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        · have h1 : used'.card ≤ used.card + ({w₁, w₂} : Finset V).card := Finset.card_union_le used {w₁, w₂}
          have h2 : ({w₁, w₂} : Finset V).card = 2 := Finset.card_pair hw12
          omega
        · rw [Finset.disjoint_left]
          intro z hz hzX
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact Finset.disjoint_left.mp hdisUX hz1 hzX
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with rfl | rfl
            · exact hw₁U (Finset.mem_union_left _ hzX)
            · exact hw₂U (Finset.mem_union_left _ hzX)
        · intro j
          refine Fin.lastCases ?_ (fun j' => by simpa using hpath j') j
          simp only [Fin.lastCases_last]
          change P₀.IsPath
          refine Walk.IsPath.mk' ?_
          simp only [P₀, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
          exact ⟨⟨fun h => hw₁U (Finset.mem_union_left _ (h ▸ hs i₀)),
            fun h => hw₂U (Finset.mem_union_left _ (h ▸ hs i₀)), hdisj i₀ i₀⟩,
            ⟨hw12, fun h => hw₁U (Finset.mem_union_left _ (h.symm ▸ ht i₀))⟩,
            fun h => hw₂U (Finset.mem_union_left _ (h.symm ▸ ht i₀))⟩
        · intro j
          refine Fin.lastCases ?_ (fun j' => by simpa using hPL j') j
          simp only [Fin.lastCases_last]
          intro v hv
          change v ∈ P₀.support at hv
          simp only [P₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact hXL (hs i₀)
          · exact hw₁L
          · exact hw₂L
          · exact hXL (ht i₀)
        · intro j
          refine Fin.lastCases ?_ (fun j' => by
            simp only [Fin.lastCases_castSucc]
            intro v hv
            rcases hPsup j' v hv with h1 | h2 | h3
            · left; exact h1
            · right; left; exact h2
            · right; right; exact Finset.mem_union_left _ h3) j
          simp only [Fin.lastCases_last]
          intro v hv
          change v ∈ P₀.support at hv
          simp only [P₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · left; rfl
          · right; right; exact Finset.mem_union_right _ (by simp)
          · right; right; exact Finset.mem_union_right _ (by simp)
          · right; left; rfl
        · intro j₁ j₂
          -- Check pairwise disjointness: P₀ only hits s i₀, w₁, w₂, t i₀; all other P j' only hit s j', t j', used
          have hdisj_last : ∀ j' : Fin r, List.Disjoint P₀.support (P j').support := by
            intro j' v hv0 hvj
            simp only [P₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv0
            have hne_idx : i₀ ≠ Fin.castLE (Nat.le_of_succ_le hr) j' := by
              intro h; have := congrArg Fin.val h; dsimp [i₀] at this; omega
            rcases hPsup j' v hvj with h1 | h2 | h3
            · rcases hv0 with rfl | rfl | rfl | rfl
              · exact hne_idx (hsinj h1)
              · exact hw₁U (Finset.mem_union_left _ (h1 ▸ hs _))
              · exact hw₂U (Finset.mem_union_left _ (h1 ▸ hs _))
              · exact hdisj _ i₀ h1.symm
            · rcases hv0 with rfl | rfl | rfl | rfl
              · exact hdisj i₀ _ h2
              · exact hw₁U (Finset.mem_union_left _ (h2 ▸ ht _))
              · exact hw₂U (Finset.mem_union_left _ (h2 ▸ ht _))
              · exact hne_idx (htinj h2)
            · rcases hv0 with rfl | rfl | rfl | rfl
              · exact Finset.disjoint_left.mp hdisUX h3 (hs i₀)
              · exact hw₁U (Finset.mem_union_right _ h3)
              · exact hw₂U (Finset.mem_union_right _ h3)
              · exact Finset.disjoint_left.mp hdisUX h3 (ht i₀)
          refine Fin.lastCases ?_ ?_ j₁ <;> refine Fin.lastCases ?_ ?_ j₂
          · intro hne; exact False.elim (hne rfl)
          · intro j₂' _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hdisj_last j₂'
          · intro j₁' _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
            exact fun v h1 h2 => hdisj_last j₁' h2 h1
          · intro j₂' j₁' hne
            have hne' : j₁' ≠ j₂' := fun h => hne (congrArg Fin.castSucc h)
            simp only [Fin.lastCases_castSucc]; exact hPdisj j₁' j₂' hne'
      · -- N₁ and N₂ intersect at some vertex w! Length-2 path s i₀ - w - t i₀!
        rw [Finset.not_disjoint_iff] at hdisN
        rcases hdisN with ⟨w, hw₁, hw₂⟩
        have hwL : w ∈ L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).1
        have hw₁adj : G.Adj (s i₀) w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).2
        have hw₂adj : G.Adj (t i₀) w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).2
        have hwU : w ∉ U := (Finset.mem_sdiff.mp hw₁).2
        let P₀ : G.Walk (s i₀) (t i₀) := Walk.cons hw₁adj (Walk.cons hw₂adj.symm Walk.nil)
        let used' : Finset V := insert w used
        refine ⟨fun j => Fin.lastCases P₀ (fun j' => P j') j, used', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hwL husedL
        · have h1 : used'.card ≤ used.card + 1 := Finset.card_insert_le w used; omega
        · rw [Finset.disjoint_left]
          intro z hz hzX
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hwU (Finset.mem_union_left _ hzX)
          · exact Finset.disjoint_left.mp hdisUX hz' hzX
        · intro j
          refine Fin.lastCases ?_ (fun j' => by simpa using hpath j') j
          simp only [Fin.lastCases_last]
          change P₀.IsPath
          refine Walk.IsPath.mk' ?_
          simp only [P₀, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
          exact ⟨⟨fun h => hwU (Finset.mem_union_left _ (h ▸ hs i₀)), hdisj i₀ i₀⟩,
            fun h => hwU (Finset.mem_union_left _ (h.symm ▸ ht i₀))⟩
        · intro j
          refine Fin.lastCases ?_ (fun j' => by simpa using hPL j') j
          simp only [Fin.lastCases_last]
          intro v hv
          change v ∈ P₀.support at hv
          simp only [P₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact hXL (hs i₀)
          · exact hwL
          · exact hXL (ht i₀)
        · intro j
          refine Fin.lastCases ?_ (fun j' => by
            simp only [Fin.lastCases_castSucc]
            intro v hv
            rcases hPsup j' v hv with h1 | h2 | h3
            · left; exact h1
            · right; left; exact h2
            · right; right; exact Finset.mem_insert_of_mem h3) j
          simp only [Fin.lastCases_last]
          intro v hv
          change v ∈ P₀.support at hv
          simp only [P₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · left; rfl
          · right; right; exact Finset.mem_insert_self v used
          · right; left; rfl
        · intro j₁ j₂
          have hdisj_last : ∀ j' : Fin r, List.Disjoint P₀.support (P j').support := by
            intro j' v hv0 hvj
            simp only [P₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv0
            have hne_idx : i₀ ≠ Fin.castLE (Nat.le_of_succ_le hr) j' := by
              intro h; have := congrArg Fin.val h; dsimp [i₀] at this; omega
            rcases hPsup j' v hvj with h1 | h2 | h3
            · rcases hv0 with rfl | rfl | rfl
              · exact hne_idx (hsinj h1)
              · exact hwU (Finset.mem_union_left _ (h1 ▸ hs _))
              · exact hdisj _ i₀ h1.symm
            · rcases hv0 with rfl | rfl | rfl
              · exact hdisj i₀ _ h2
              · exact hwU (Finset.mem_union_left _ (h2 ▸ ht _))
              · exact hne_idx (htinj h2)
            · rcases hv0 with rfl | rfl | rfl
              · exact Finset.disjoint_left.mp hdisUX h3 (hs i₀)
              · exact hwU (Finset.mem_union_right _ h3)
              · exact Finset.disjoint_left.mp hdisUX h3 (ht i₀)
          refine Fin.lastCases ?_ ?_ j₁ <;> refine Fin.lastCases ?_ ?_ j₂
          · intro hne; exact False.elim (hne rfl)
          · intro j₂' _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hdisj_last j₂'
          · intro j₁' _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
            exact fun v h1 h2 => hdisj_last j₁' h2 h1
          · intro j₂' j₁' hne
            have hne' : j₁' ≠ j₂' := fun h => hne (congrArg Fin.castSucc h)
            simp only [Fin.lastCases_castSucc]; exact hPdisj j₁' j₂' hne'

/-! ### 3. Linkage Routing & Lifting Lemmas -/

/-- Combine `|A|` pairwise vertex-disjoint trimmed `A`-`B` paths inside `R` (meeting `B` only at
their endpoints) with a `B`-linkage inside `L` (assuming `R ∩ L ⊆ B`, or more generally that
paths meet `L` only at their endpoints in `B`) to obtain an `A`-linkage inside `R ∪ L`. -/
lemma linked_via_disjoint_paths {V : Type*} (G : SimpleGraph V) (A B R L : Finset V)
    (hP : ∃ P : Fin A.card → ABPath G A B,
      (∀ i j, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support) ∧
      (∀ i, ∀ v ∈ (P i).walk.support, v ∈ R) ∧
      (∀ i, ∀ v ∈ (P i).walk.support, v ∈ A → v = (P i).src) ∧
      (∀ i, ∀ v ∈ (P i).walk.support, v ∈ L → v = (P i).dst))
    (hlink : ∀ S ⊆ B, S.card ≤ A.card → IsLinkedIn G L S) :
    IsLinkedIn G (R ∪ L) A := by
  obtain ⟨P, hPdisj, hPR, hPA, hPL⟩ := hP
  -- i ↦ (P i).src is a bijection Fin A.card ≃ A
  have hsrc_inj : Function.Injective (fun i : Fin A.card => (⟨(P i).src, (P i).src_mem⟩ : ↥A)) := by
    intro i₁ i₂ heq
    by_contra hne
    have hval : (P i₁).src = (P i₂).src := congrArg Subtype.val heq
    exact hPdisj i₁ i₂ hne (Walk.start_mem_support _) (by rw [hval]; exact Walk.start_mem_support _)
  have hsrc_bij : Function.Bijective (fun i : Fin A.card => (⟨(P i).src, (P i).src_mem⟩ : ↥A)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hsrc_inj, by simp⟩
  let eA : Fin A.card ≃ ↥A := Equiv.ofBijective _ hsrc_bij
  -- S := image of dsts in B has size A.card
  let S : Finset V := Finset.univ.image (fun i => (P i).dst)
  have hSB : S ⊆ B := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (P i).dst_mem
  have hScard : S.card ≤ A.card := by
    calc S.card ≤ (Finset.univ : Finset (Fin A.card)).card := Finset.card_image_le
      _ = A.card := Finset.card_fin _
  have hdst_inj : Function.Injective (fun i : Fin A.card => (P i).dst) := by
    intro i₁ i₂ heq
    dsimp only at heq
    by_contra hne
    exact hPdisj i₁ i₂ hne (Walk.end_mem_support _) (by rw [heq]; exact Walk.end_mem_support _)
  intro l s t hs ht hsinj htinj hdisj
  let idxS (i : Fin l) : Fin A.card := eA.symm ⟨s i, hs i⟩
  let idxT (i : Fin l) : Fin A.card := eA.symm ⟨t i, ht i⟩
  have hsrcS : ∀ i, (P (idxS i)).src = s i := fun i => congrArg Subtype.val (eA.apply_symm_apply ⟨s i, hs i⟩)
  have hsrcT : ∀ i, (P (idxT i)).src = t i := fun i => congrArg Subtype.val (eA.apply_symm_apply ⟨t i, ht i⟩)
  let s' (i : Fin l) : V := (P (idxS i)).dst
  let t' (i : Fin l) : V := (P (idxT i)).dst
  have hs' : ∀ i, s' i ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ht' : ∀ i, t' i ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hs'inj : Function.Injective s' := fun i₁ i₂ h => by
    have := eA.symm.injective (hdst_inj h)
    exact hsinj (congrArg Subtype.val this)
  have ht'inj : Function.Injective t' := fun i₁ i₂ h => by
    have := eA.symm.injective (hdst_inj h)
    exact htinj (congrArg Subtype.val this)
  have hst'disj : ∀ i j, s' i ≠ t' j := fun i j h => by
    have := eA.symm.injective (hdst_inj h)
    exact hdisj i j (congrArg Subtype.val this)
  obtain ⟨Q, hQpath, hQL, hQdisj, hQS⟩ := hlink S hSB hScard l s' t' hs' ht' hs'inj ht'inj hst'disj
  -- Glue: P(idxS i) ++ Q i ++ (P(idxT i)).reverse!
  let glued (i : Fin l) : G.Walk (s i) (t i) :=
    ((hsrcS i ▸ (P (idxS i)).walk).append (Q i)).append (hsrcT i ▸ (P (idxT i)).walk).reverse
  have hcast_sup : ∀ {u v w : V} (he : u = w) (p : G.Walk u v), (he ▸ p).support = p.support := by
    rintro u v _ rfl p; rfl
  have hglued_sup : ∀ (i : Fin l) (v : V), v ∈ (glued i).support →
      v ∈ (P (idxS i)).walk.support ∨ v ∈ (Q i).support ∨ v ∈ (P (idxT i)).walk.support := by
    intro i v hv
    dsimp only [glued] at hv
    rw [Walk.support_append, List.mem_append] at hv
    rcases hv with h1 | h2
    · rw [Walk.support_append, List.mem_append] at h1
      rcases h1 with h1a | h1b
      · left; rwa [hcast_sup] at h1a
      · right; left; exact List.mem_of_mem_tail h1b
    · right; right
      have h2' := List.mem_of_mem_tail h2
      rw [Walk.support_reverse, List.mem_reverse, hcast_sup] at h2'
      exact h2'
  refine ⟨fun i => (glued i).toPath.val, fun i => (glued i).toPath.prop, ?_, ?_, ?_⟩
  · intro i v hv
    rcases hglued_sup i v (Walk.support_toPath_subset_support _ hv) with h1 | h2 | h3
    · exact Finset.mem_union_left _ (hPR _ v h1)
    · exact Finset.mem_union_right _ (hQL _ v h2)
    · exact Finset.mem_union_left _ (hPR _ v h3)
  · intro i j hij v hv1 hv2
    have hidxS_ne : idxS i ≠ idxS j := fun h => hij (hsinj (congrArg Subtype.val (eA.symm.injective h)))
    have hidxT_ne : idxT i ≠ idxT j := fun h => hij (htinj (congrArg Subtype.val (eA.symm.injective h)))
    have hidxST_ne : ∀ a b, idxS a ≠ idxT b := fun a b h =>
      hdisj a b (congrArg Subtype.val (eA.symm.injective h))
    rcases hglued_sup i v (Walk.support_toPath_subset_support _ hv1) with h1 | h1 | h1 <;>
    rcases hglued_sup j v (Walk.support_toPath_subset_support _ hv2) with h2 | h2 | h2
    · exact hPdisj _ _ hidxS_ne h1 h2
    · -- v ∈ P(idxS i) and v ∈ Q j ⊆ L => v = (P (idxS i)).dst = s' i ∈ S, so v = s' j or t' j!
      have hv_dst : v = (P (idxS i)).dst := hPL _ v h1 (hQL _ v h2)
      have hvS : v ∈ S := hv_dst ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases hQS j v h2 hvS with h | h
      · exact hij (hs'inj (hv_dst.symm.trans h))
      · exact hst'disj i j (hv_dst.symm.trans h)
    · exact hPdisj _ _ (hidxST_ne i j) h1 h2
    · have hv_dst : v = (P (idxS j)).dst := hPL _ v h2 (hQL _ v h1)
      have hvS : v ∈ S := hv_dst ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases hQS i v h1 hvS with h | h
      · exact hij (hs'inj (h.symm.trans hv_dst))
      · exact hst'disj j i (hv_dst.symm.trans h)
    · exact hQdisj i j hij h1 h2
    · have hv_dst : v = (P (idxT j)).dst := hPL _ v h2 (hQL _ v h1)
      have hvS : v ∈ S := hv_dst ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases hQS i v h1 hvS with h | h
      · exact hst'disj i j (h.symm.trans hv_dst)
      · exact hij (ht'inj (h.symm.trans hv_dst))
    · exact hPdisj _ _ (hidxST_ne j i).symm h1 h2
    · have hv_dst : v = (P (idxT i)).dst := hPL _ v h1 (hQL _ v h2)
      have hvS : v ∈ S := hv_dst ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases hQS j v h2 hvS with h | h
      · exact hst'disj j i (h.symm.trans hv_dst)
      · exact hij (ht'inj (hv_dst.symm.trans h))
    · exact hPdisj _ _ hidxT_ne h1 h2
  · intro i v hv hvA
    rcases hglued_sup i v (Walk.support_toPath_subset_support _ hv) with h1 | h2 | h3
    · left; exact (hPA _ v h1 hvA).trans (hsrcS i)
    · -- v ∈ Q i ⊆ L and v ∈ A: let idx = eA.symm ⟨v, hvA⟩; then v = (P idx).src ∈ L => v = (P idx).dst ∈ S!
      let idx := eA.symm ⟨v, hvA⟩
      have hsrc : (P idx).src = v := congrArg Subtype.val (eA.apply_symm_apply ⟨v, hvA⟩)
      have hdst : v = (P idx).dst := hPL idx v (hsrc ▸ Walk.start_mem_support _) (hQL i v h2)
      have hvS : v ∈ S := hdst ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases hQS i v h2 hvS with h | h
      · left
        have heq : idx = idxS i := hdst_inj (hdst.symm.trans h)
        rw [← hsrc, heq, hsrcS i]
      · right
        have heq : idx = idxT i := hdst_inj (hdst.symm.trans h)
        rw [← hsrc, heq, hsrcT i]
    · right; exact (hPA _ v h3 hvA).trans (hsrcT i)

/-- Clique-replacement graph `G + K_S`: adds all edges inside `S`. -/
def addClique {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨hne, hu, hv⟩ => Or.inr ⟨hne.symm, hv, hu⟩)⟩
  loopless := ⟨fun u h => h.elim (G.loopless.irrefl u) (fun ⟨hne, _, _⟩ => hne rfl)⟩

/-- Rigid-separation lifting lemma: if `(A, B)` is a separation of `G` with `X ⊆ A`, `S = A ∩ B`,
and `IsLinkedIn G B S`, then `IsLinkedIn (addClique G S) A X → IsLinkedIn G (A ∪ B) X`. -/
lemma linked_lift_clique {V : Type*} [Fintype V] (G : SimpleGraph V) (A B X : Finset V)
    (_hsep : IsSep G A B) (hXA : X ⊆ A) (hBlink : IsLinkedIn G B (A ∩ B))
    (hAlink : IsLinkedIn (addClique G (A ∩ B)) A X) :
    IsLinkedIn G (A ∪ B) X := by
  set S : Finset V := A ∩ B
  intro l s t hs ht hsinj htinj hdisj
  obtain ⟨P, hPpath, hPA, hPdisj, hPX⟩ := hAlink l s t hs ht hsinj htinj hdisj
  -- Split indices i : Fin l into those where P i hits S (and first ≠ last in S) vs those avoiding fake edges!
  -- Actually, any walk in (addClique G S) whose support avoids S except at endpoints has all edges in G!
  have hwalk_no_S_in_G : ∀ {u v : V} (w : (addClique G S).Walk u v),
      (∀ z ∈ w.support.dropLast, z ∉ S) →
      ∃ w' : G.Walk u v, w'.support = w.support := by
    intro u v w
    induction w with
    | nil => intro _; exact ⟨Walk.nil, rfl⟩
    | @cons a b c hadj tail ih =>
      intro hdrop
      have htne : tail.support ≠ [] := Walk.support_ne_nil tail
      have ha_notS : a ∉ S := by
        apply hdrop a; rw [Walk.support_cons, List.dropLast_cons_of_ne_nil htne]; exact List.mem_cons_self
      have hadjG : G.Adj a b := by
        rcases hadj with h | ⟨_, haS, _⟩
        · exact h
        · exact False.elim (ha_notS haS)
      have htail_drop : ∀ z ∈ tail.support.dropLast, z ∉ S := by
        intro z hz; apply hdrop z; rw [Walk.support_cons, List.dropLast_cons_of_ne_nil htne]; exact List.mem_cons_of_mem a hz
      obtain ⟨w', hw'⟩ := ih htail_drop
      exact ⟨Walk.cons hadjG w', by simp [hw']⟩
  have hwalk_tail_no_S_in_G : ∀ {u v : V} (w : (addClique G S).Walk u v),
      (∀ z ∈ w.support.tail, z ∉ S) →
      ∃ w' : G.Walk u v, w'.support = w.support := by
    intro u v w htail
    have hrev_drop : ∀ z ∈ w.reverse.support.dropLast, z ∉ S := by
      intro z hz
      have hteq : w.reverse.support.dropLast = w.support.tail.reverse := by
        rw [Walk.support_reverse]
        cases hw : w.support with
        | nil => exact False.elim (Walk.support_ne_nil w hw)
        | cons x xs => simp
      rw [hteq, List.mem_reverse] at hz
      exact htail z hz
    obtain ⟨w', hw'⟩ := hwalk_no_S_in_G w.reverse hrev_drop
    refine ⟨w'.reverse, ?_⟩
    rw [Walk.support_reverse, hw', Walk.support_reverse, List.reverse_reverse]
  -- For each i : Fin l, check whether P i visits S at ≥ 2 distinct vertices (first ≠ last in S)
  let hitsS (i : Fin l) : Prop := ∃ v ∈ (P i).support, v ∈ S
  let firstS (i : Fin l) (h : hitsS i) := prefixToFirst (P i) S h
  let lastS (i : Fin l) (h : hitsS i) := suffixFromLast (P i) S h
  let needsJump (i : Fin l) : Prop := ∃ h : hitsS i, (firstS i h).1 ≠ (lastS i h).1
  let jumpIdx : Finset (Fin l) := Finset.univ.filter needsJump
  let eJ : Fin jumpIdx.card ≃ ↥jumpIdx := jumpIdx.equivFin.symm
  let aJ (r : Fin jumpIdx.card) : V :=
    let i := (eJ r).val
    have hi : needsJump i := (Finset.mem_filter.mp (eJ r).prop).2
    (firstS i hi.1).1
  let bJ (r : Fin jumpIdx.card) : V :=
    let i := (eJ r).val
    have hi : needsJump i := (Finset.mem_filter.mp (eJ r).prop).2
    (lastS i hi.1).1
  have haJ_mem : ∀ r, aJ r ∈ S := fun r =>
    let i := (eJ r).val; have hi : needsJump i := (Finset.mem_filter.mp (eJ r).prop).2; (firstS i hi.1).2.prop.1
  have hbJ_mem : ∀ r, bJ r ∈ S := fun r =>
    let i := (eJ r).val; have hi : needsJump i := (Finset.mem_filter.mp (eJ r).prop).2; (lastS i hi.1).2.prop.1
  have haJ_inP : ∀ r, aJ r ∈ (P (eJ r).val).support := fun r =>
    let i := (eJ r).val; have hi : needsJump i := (Finset.mem_filter.mp (eJ r).prop).2
    (firstS i hi.1).2.prop.2.1 _ (Walk.end_mem_support _)
  have hbJ_inP : ∀ r, bJ r ∈ (P (eJ r).val).support := fun r =>
    let i := (eJ r).val; have hi : needsJump i := (Finset.mem_filter.mp (eJ r).prop).2
    (lastS i hi.1).2.prop.2.1 _ (Walk.start_mem_support _)
  have haJ_inj : Function.Injective aJ := fun r₁ r₂ heq => by
    by_contra hne
    have hne' : (eJ r₁).val ≠ (eJ r₂).val := fun h => hne (eJ.injective (Subtype.ext h))
    exact hPdisj _ _ hne' (haJ_inP r₁) (heq ▸ haJ_inP r₂)
  have hbJ_inj : Function.Injective bJ := fun r₁ r₂ heq => by
    by_contra hne
    have hne' : (eJ r₁).val ≠ (eJ r₂).val := fun h => hne (eJ.injective (Subtype.ext h))
    exact hPdisj _ _ hne' (hbJ_inP r₁) (heq ▸ hbJ_inP r₂)
  have habJ_disj : ∀ r₁ r₂, aJ r₁ ≠ bJ r₂ := fun r₁ r₂ heq => by
    by_cases h : r₁ = r₂
    · subst h
      have hi : needsJump (eJ r₁).val := (Finset.mem_filter.mp (eJ r₁).prop).2
      exact hi.2 heq
    · have hne' : (eJ r₁).val ≠ (eJ r₂).val := fun h' => h (eJ.injective (Subtype.ext h'))
      exact hPdisj _ _ hne' (haJ_inP r₁) (heq ▸ hbJ_inP r₂)
  -- Route all jump pairs through G[B] using hBlink!
  obtain ⟨Q, hQpath, hQB, hQdisj, hQS⟩ := hBlink jumpIdx.card aJ bJ haJ_mem hbJ_mem haJ_inj hbJ_inj habJ_disj
  -- Reconstruct a G-walk for each i : Fin l!
  have hex_walk : ∀ i : Fin l, ∃ W : G.Walk (s i) (t i),
      (∀ v ∈ W.support, v ∈ (P i).support ∨ (∃ (hi : i ∈ jumpIdx), v ∈ (Q (eJ.symm ⟨i, hi⟩)).support)) := by
    intro i
    by_cases hhit : hitsS i
    · by_cases hj : (firstS i hhit).1 = (lastS i hhit).1
      · -- Only hits S at a single vertex z = firstS = lastS; both prefix and suffix are in G!
        obtain ⟨p₁, hp₁⟩ := hwalk_no_S_in_G (firstS i hhit).2.val (firstS i hhit).2.prop.2.2.1
        obtain ⟨p₂, hp₂⟩ := hwalk_tail_no_S_in_G (lastS i hhit).2.val (lastS i hhit).2.prop.2.2.1
        refine ⟨p₁.append (hj.symm ▸ p₂), fun v hv => ?_⟩
        left
        rw [Walk.support_append, List.mem_append] at hv
        rcases hv with h1 | h2
        · rw [hp₁] at h1; exact (firstS i hhit).2.prop.2.1 v h1
        · have h2' := List.mem_of_mem_tail h2
          have hcast : ∀ {a b : V} (he : a = b) (qw : G.Walk a (t i)), (he ▸ qw).support = qw.support := by
            rintro a _ rfl qw; rfl
          rw [hcast hj.symm p₂, hp₂] at h2'
          exact (lastS i hhit).2.prop.2.1 v h2'
      · -- Jump through Q!
        have hiJ : i ∈ jumpIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhit, hj⟩
        let r : Fin jumpIdx.card := eJ.symm ⟨i, hiJ⟩
        have hr_sub : eJ r = ⟨i, hiJ⟩ := eJ.apply_symm_apply ⟨i, hiJ⟩
        have ha_eq : (firstS i hhit).1 = aJ r := by
          have hgen : ∀ (x : ↥jumpIdx), x = ⟨i, hiJ⟩ →
              (firstS i hhit).1 = (firstS x.val (Finset.mem_filter.mp x.prop).2.1).1 := by
            rintro _ rfl; rfl
          exact hgen (eJ r) hr_sub
        have hb_eq : bJ r = (lastS i hhit).1 := by
          have hgen : ∀ (x : ↥jumpIdx), x = ⟨i, hiJ⟩ →
              (lastS x.val (Finset.mem_filter.mp x.prop).2.1).1 = (lastS i hhit).1 := by
            rintro _ rfl; rfl
          exact hgen (eJ r) hr_sub
        obtain ⟨p₁, hp₁⟩ := hwalk_no_S_in_G (firstS i hhit).2.val (firstS i hhit).2.prop.2.2.1
        obtain ⟨p₂, hp₂⟩ := hwalk_tail_no_S_in_G (lastS i hhit).2.val (lastS i hhit).2.prop.2.2.1
        refine ⟨(p₁.append (ha_eq ▸ Q r)).append (hb_eq ▸ p₂), fun v hv => ?_⟩
        rw [Walk.support_append, List.mem_append] at hv
        rcases hv with h1 | h2
        · rw [Walk.support_append, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · left; rw [hp₁] at h1a; exact (firstS i hhit).2.prop.2.1 v h1a
          · right
            have h1b' := List.mem_of_mem_tail h1b
            have hcast : ∀ {a b : V} (he : a = b) (qw : G.Walk b (bJ r)), (he ▸ qw).support = qw.support := by
              rintro a _ rfl qw; rfl
            rw [hcast ha_eq] at h1b'
            exact ⟨hiJ, h1b'⟩
        · left
          have h2' := List.mem_of_mem_tail h2
          have hcast : ∀ {a b : V} (he : a = b) (qw : G.Walk b (t i)), (he ▸ qw).support = qw.support := by
            rintro a _ rfl qw; rfl
          rw [hcast hb_eq, hp₂] at h2'
          exact (lastS i hhit).2.prop.2.1 v h2'
    · -- Never hits S at all: whole walk P i is already in G!
      obtain ⟨p, hp⟩ := hwalk_no_S_in_G (P i) (fun z hz hzS => hhit ⟨z, List.mem_of_mem_dropLast hz, hzS⟩)
      exact ⟨p, fun v hv => Or.inl (hp ▸ hv)⟩
  choose W hWsup using hex_walk
  refine ⟨fun i => (W i).toPath.val, fun i => (W i).toPath.prop, ?_, ?_, ?_⟩
  · intro i v hv
    rcases hWsup i v (Walk.support_toPath_subset_support _ hv) with h1 | ⟨hi, h2⟩
    · exact Finset.mem_union_left _ (hPA i v h1)
    · exact Finset.mem_union_right _ (hQB _ v h2)
  · intro i j hij v hv1 hv2
    rcases hWsup i v (Walk.support_toPath_subset_support _ hv1) with h1 | ⟨hi, h1⟩ <;>
    rcases hWsup j v (Walk.support_toPath_subset_support _ hv2) with h2 | ⟨hj, h2⟩
    · exact hPdisj i j hij h1 h2
    · -- v ∈ P i ⊆ A and v ∈ Q r_j ⊆ B => v ∈ A ∩ B = S!
      have hvS : v ∈ S := Finset.mem_inter.mpr ⟨hPA i v h1, hQB _ v h2⟩
      rcases hQS (eJ.symm ⟨j, hj⟩) v h2 hvS with rfl | rfl
      · have heq := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)
        have hmem := haJ_inP (eJ.symm ⟨j, hj⟩); rw [heq] at hmem
        exact hPdisj i j hij h1 hmem
      · have heq := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)
        have hmem := hbJ_inP (eJ.symm ⟨j, hj⟩); rw [heq] at hmem
        exact hPdisj i j hij h1 hmem
    · have hvS : v ∈ S := Finset.mem_inter.mpr ⟨hPA j v h2, hQB _ v h1⟩
      rcases hQS (eJ.symm ⟨i, hi⟩) v h1 hvS with rfl | rfl
      · have heq := congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)
        have hmem := haJ_inP (eJ.symm ⟨i, hi⟩); rw [heq] at hmem
        exact hPdisj i j hij hmem h2
      · have heq := congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)
        have hmem := hbJ_inP (eJ.symm ⟨i, hi⟩); rw [heq] at hmem
        exact hPdisj i j hij hmem h2
    · have hne : eJ.symm ⟨i, hi⟩ ≠ eJ.symm ⟨j, hj⟩ := fun h =>
        hij (congrArg Subtype.val (eJ.symm.injective h))
      exact hQdisj _ _ hne h1 h2
  · intro i v hv hvX
    rcases hWsup i v (Walk.support_toPath_subset_support _ hv) with h1 | ⟨hi, h2⟩
    · exact hPX i v h1 hvX
    · have hvS : v ∈ S := Finset.mem_inter.mpr ⟨hXA hvX, hQB _ v h2⟩
      rcases hQS (eJ.symm ⟨i, hi⟩) v h2 hvS with rfl | rfl
      · have heq := congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)
        have hmem := haJ_inP (eJ.symm ⟨i, hi⟩); rw [heq] at hmem
        exact hPX i _ hmem hvX
      · have heq := congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)
        have hmem := hbJ_inP (eJ.symm ⟨i, hi⟩); rw [heq] at hmem
        exact hPX i _ hmem hvX

/-- Edge contraction graph: contracts `v` into `u` on the vertex set `V \ {v}` (represented as
a `SimpleGraph V` on `Finset.univ.erase v`, where `v` is isolated and `u` absorbs `N(v)`). -/
def contractEdgeGraph {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
    (G.Adj a b ∨ (a = u ∧ G.Adj v b) ∨ (b = u ∧ G.Adj v a))
  symm := ⟨fun _ _ ⟨hav, hbv, hab, h⟩ =>
    ⟨hbv, hav, hab.symm, by rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h2⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨rfl, h2⟩); exact Or.inr (Or.inl ⟨rfl, h2⟩)⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩

/-- Contraction lifting lemma: if `G.Adj u v` and `v ∉ X`, and `IsLinkedIn (contractEdgeGraph G u v) B X`
(with `u ∈ B` or not, and `v ∉ B`), then `IsLinkedIn G (insert v B) X`. -/
lemma linked_lift_contract {V : Type*} (G : SimpleGraph V) (u v : V) (B X : Finset V)
    (huv : G.Adj u v) (hvX : v ∉ X) (hvB : v ∉ B)
    (hlink : IsLinkedIn (contractEdgeGraph G u v) B X) :
    IsLinkedIn G (insert v B) X := by
  set Gc := contractEdgeGraph G u v
  -- Helper: any Gc-walk avoiding `u` is already a G-walk with identical support
  have hwalk_no_u : ∀ {a b : V} (w : Gc.Walk a b), u ∉ w.support →
      ∃ w' : G.Walk a b, w'.support = w.support := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨Walk.nil, rfl⟩
    | @cons a c b hadj tail ih =>
      intro hnou
      have hau : a ≠ u := fun h => hnou (h ▸ Walk.start_mem_support _)
      have hcu : c ≠ u := fun h => hnou (by rw [Walk.support_cons]; right; rw [← h]; exact Walk.start_mem_support _)
      have hadjG : G.Adj a c := by
        rcases hadj.2.2.2 with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (hau h)
        · exact False.elim (hcu h)
      obtain ⟨w', hw'⟩ := ih (fun hu => hnou (List.mem_cons_of_mem a hu))
      exact ⟨Walk.cons hadjG w', by simp [hw']⟩
  -- Helper: any Gc-path `p : Gc.Walk a b` (with `a, b ≠ v`) lifts to a G-walk whose support ⊆ insert v p.support!
  have hpath_lift : ∀ {a b : V} (p : Gc.Walk a b), p.IsPath →
      ∃ w : G.Walk a b, ∀ z ∈ w.support, z ∈ p.support ∨ z = v := by
    intro a b p hp
    by_cases hu : u ∈ p.support
    · -- Split p at u: p = p₁ ++ p₂ where p₁ ends at u and p₂ starts at u, and neither visits u elsewhere!
      let p₁ := p.takeUntil u hu
      let p₂ := p.dropUntil u hu
      have hp_eq : p₁.append p₂ = p := Walk.take_spec p hu
      have hp1_sub : ∀ z ∈ p₁.support, z ∈ p.support := fun z hz => Walk.support_takeUntil_subset_support p hu hz
      have hp2_sub : ∀ z ∈ p₂.support, z ∈ p.support := fun z hz => Walk.support_dropUntil_subset_support p hu hz
      have hnodup := hp.support_nodup
      -- Lift p₁ : a → u (all vertices before u are ≠ u!)
      have hp1_lift : ∃ w₁ : G.Walk a u, ∀ z ∈ w₁.support, z ∈ p₁.support ∨ z = v := by
        -- Last edge of p₁ (if length ≥ 1) enters u from some c ≠ u
        cases hp1r : p₁.reverse with
        | nil => exact ⟨Walk.nil, fun z hz => Or.inl (by simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact Walk.start_mem_support _)⟩
        | @cons _ c _ hadj tail =>
          have htail_nou : u ∉ tail.support := by
            intro hmem
            have hrev_nd : p₁.reverse.support.Nodup := by
              rw [Walk.support_reverse, List.nodup_reverse]
              exact (hp.takeUntil hu).support_nodup
            rw [hp1r, Walk.support_cons, List.nodup_cons] at hrev_nd
            exact hrev_nd.1 hmem
          obtain ⟨wt, hwt⟩ := hwalk_no_u tail htail_nou
          have hwt_sub : ∀ z ∈ wt.reverse.support, z ∈ p₁.support := by
            intro z hz
            rw [Walk.support_reverse, List.mem_reverse, hwt] at hz
            have : z ∈ p₁.reverse.support := by rw [hp1r, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
            rwa [Walk.support_reverse, List.mem_reverse] at this
          rcases hadj.2.2.2 with hadjG | ⟨_, hvc⟩ | ⟨hcu, _⟩
          · refine ⟨wt.reverse.append (Walk.cons hadjG.symm Walk.nil), fun z hz => ?_⟩
            rw [Walk.support_append, List.mem_append] at hz
            rcases hz with h1 | h2
            · exact Or.inl (hwt_sub z h1)
            · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
              exact Or.inl (by rw [h2]; exact Walk.end_mem_support p₁)
          · refine ⟨wt.reverse.append (Walk.cons hvc.symm (Walk.cons huv.symm Walk.nil)), fun z hz => ?_⟩
            rw [Walk.support_append, List.mem_append] at hz
            rcases hz with h1 | h2
            · exact Or.inl (hwt_sub z h1)
            · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (Walk.end_mem_support _)
          · exact False.elim (hadj.2.2.1 hcu.symm)
      -- Symmetrically lift p₂ : u → b
      have hp2_lift : ∃ w₂ : G.Walk u b, ∀ z ∈ w₂.support, z ∈ p₂.support ∨ z = v := by
        cases hp2 : p₂ with
        | nil => exact ⟨Walk.nil, fun z hz => Or.inl (by simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact Walk.start_mem_support _)⟩
        | @cons _ c _ hadj tail =>
          have htail_nou : u ∉ tail.support := by
            intro hmem
            have hnd : p₂.support.Nodup := (hp.dropUntil hu).support_nodup
            rw [hp2, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hmem
          obtain ⟨wt, hwt⟩ := hwalk_no_u tail htail_nou
          have hwt_sub : ∀ z ∈ wt.support, z ∈ p₂.support := by
            intro z hz
            rw [hwt] at hz
            rw [hp2, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          rcases hadj.2.2.2 with hadjG | ⟨_, hvc⟩ | ⟨hcu, _⟩
          · refine ⟨Walk.cons hadjG wt, fun z hz => ?_⟩
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | h2
            · exact Or.inl (Walk.start_mem_support _)
            · exact Or.inl (by rw [← hp2]; exact hwt_sub z h2)
          · refine ⟨Walk.cons huv (Walk.cons hvc wt), fun z hz => ?_⟩
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | rfl | h2
            · exact Or.inl (Walk.start_mem_support _)
            · exact Or.inr rfl
            · exact Or.inl (by rw [← hp2]; exact hwt_sub z h2)
          · exact False.elim (hadj.2.2.1 hcu.symm)
      obtain ⟨w₁, hw₁⟩ := hp1_lift
      obtain ⟨w₂, hw₂⟩ := hp2_lift
      refine ⟨w₁.append w₂, fun z hz => ?_⟩
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · rcases hw₁ z h1 with h1' | rfl
        · exact Or.inl (hp1_sub z h1')
        · exact Or.inr rfl
      · rcases hw₂ z (List.mem_of_mem_tail h2) with h2' | rfl
        · exact Or.inl (hp2_sub z h2')
        · exact Or.inr rfl
    · obtain ⟨w, hw⟩ := hwalk_no_u p hu
      exact ⟨w, fun z hz => Or.inl (hw ▸ hz)⟩
  -- Now apply hlink and lift every path (at most ONE path contains u, hence at most ONE uses v!)
  intro l s t hs ht hsinj htinj hdisj
  obtain ⟨P, hPpath, hPB, hPdisj, hPX⟩ := hlink l s t hs ht hsinj htinj hdisj
  have hlift : ∀ i : Fin l, ∃ w : G.Walk (s i) (t i),
      (∀ z ∈ w.support, z ∈ (P i).support ∨ (u ∈ (P i).support ∧ z = v)) := by
    intro i
    by_cases hu : u ∈ (P i).support
    · obtain ⟨w, hw⟩ := hpath_lift (P i) (hPpath i)
      exact ⟨w, fun z hz => (hw z hz).elim Or.inl (fun h => Or.inr ⟨hu, h⟩)⟩
    · obtain ⟨w, hw⟩ := hwalk_no_u (P i) hu
      exact ⟨w, fun z hz => Or.inl (hw ▸ hz)⟩
  choose W hWsup using hlift
  refine ⟨fun i => (W i).toPath.val, fun i => (W i).toPath.prop, ?_, ?_, ?_⟩
  · intro i z hz
    rcases hWsup i z (Walk.support_toPath_subset_support _ hz) with h1 | ⟨_, hz_eq⟩
    · exact Finset.mem_insert_of_mem (hPB i z h1)
    · rw [hz_eq]; exact Finset.mem_insert_self v B
  · intro i j hij z hz1 hz2
    rcases hWsup i z (Walk.support_toPath_subset_support _ hz1) with h1 | ⟨hu1, hz1_eq⟩ <;>
    rcases hWsup j z (Walk.support_toPath_subset_support _ hz2) with h2 | ⟨hu2, hz2_eq⟩
    · exact hPdisj i j hij h1 h2
    · exact hvB (hz2_eq ▸ hPB i z h1)
    · exact hvB (hz1_eq ▸ hPB j z h2)
    · exact hPdisj i j hij hu1 hu2
  · intro i z hz hzX
    rcases hWsup i z (Walk.support_toPath_subset_support _ hz) with h1 | ⟨_, hz_eq⟩
    · exact hPX i z h1 hzX
    · exact False.elim (hvX (hz_eq ▸ hzX))

/-! ### 4. Extracting a `K_t`-Subdivision from a `t^2`-Linked Dense Subgraph -/

/-- If `H` is `t^2`-linked (`IsKLinkedOn G H (t^2)`) and every vertex of `H` has degree at least
`2 * t^2` inside `H`, then `G` contains a `K_t`-subdivision (`HasCliqueSubdivision G t`). -/
lemma hasCliqueSubdivision_of_klinked {V : Type*} (G : SimpleGraph V) (H : Finset V) (t : ℕ)
    (hlink : IsKLinkedOn G H (t ^ 2))
    (hdeg : ∀ v ∈ H, 2 * t ^ 2 ≤ (H.filter (G.Adj v)).card) :
    HasCliqueSubdivision G t := by
  by_cases ht1 : t ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht1 with rfl | rfl
    · exact hasCliqueSubdivision_zero G
    · have hHne : H.Nonempty := Finset.card_pos.mp (by have := hlink.1; norm_num at this; omega)
      obtain ⟨v₀, _⟩ := hHne
      haveI : Nonempty V := ⟨v₀⟩
      exact hasCliqueSubdivision_one G
  -- t ≥ 2: pick t distinct branch vertices b : Fin t → H, t dummy vertices w : Fin t → H,
  -- and for each i ≠ j a distinct neighbor u(i, j) ∈ N_H(b i) — all t^2 + t ≤ 2 * t^2 vertices distinct!
  have ht2 : 2 ≤ t := by omega
  have h2t_le : 2 * t ≤ H.card := by have := hlink.1; nlinarith
  obtain ⟨BW, hBWH, hBWcard⟩ := Finset.exists_subset_card_eq h2t_le
  let eBW : Fin (2 * t) ≃ ↥BW := (finCongr hBWcard.symm).trans BW.equivFin.symm
  let b : Fin t → V := fun i => (eBW ⟨i.val, by omega⟩).val
  let w : Fin t → V := fun i => (eBW ⟨t + i.val, by omega⟩).val
  have hbBW : ∀ i, b i ∈ BW := fun i => (eBW _).prop
  have hwBW : ∀ i, w i ∈ BW := fun i => (eBW _).prop
  have hbH : ∀ i, b i ∈ H := fun i => hBWH (hbBW i)
  have hwH : ∀ i, w i ∈ H := fun i => hBWH (hwBW i)
  have hbinj : Function.Injective b := fun i j h => by
    have := eBW.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hwinj : Function.Injective w := fun i j h => by
    have := eBW.injective (Subtype.ext h)
    have hval := congrArg Fin.val this
    dsimp at hval
    exact Fin.ext (by omega)
  have hbw_disj : ∀ i j, b i ≠ w j := fun i j h => by
    have := congrArg Fin.val (eBW.injective (Subtype.ext h))
    dsimp at this; omega
  -- Greedily pick distinct neighbors u(i, j) ∈ N_H(b i) \ BW for all ordered off-diagonal pairs (i, j)
  let offDiag : Finset (Fin t × Fin t) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  have hoff_card : offDiag.card ≤ t ^ 2 := by
    calc offDiag.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin t)).card := Finset.card_filter_le _ _
      _ = t * t := by simp
      _ = t ^ 2 := by ring
  have hex_nbrs : ∀ P ⊆ offDiag,
      ∃ f : ∀ p ∈ P, V,
        (∀ p (hp : p ∈ P), f p hp ∈ H ∧ f p hp ∉ BW ∧ G.Adj (b p.1) (f p hp)) ∧
        (∀ p₁ (hp₁ : p₁ ∈ P) p₂ (hp₂ : p₂ ∈ P), p₁ ≠ p₂ → f p₁ hp₁ ≠ f p₂ hp₂) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert p₀ P hp₀ ih =>
      intro hsub
      obtain ⟨f, hf, hfinj⟩ := ih ((Finset.subset_insert p₀ P).trans hsub)
      let used : Finset V := BW ∪ P.attach.image (fun q => f q.val q.prop)
      have hP_lt : P.card < offDiag.card := by
        have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hp₀] at this; omega
      have hused_lt : used.card < 2 * t ^ 2 := by
        have h1 := Finset.card_union_le BW (P.attach.image (fun q => f q.val q.prop))
        have h2 : (P.attach.image (fun q => f q.val q.prop)).card ≤ P.card := by
          calc _ ≤ P.attach.card := Finset.card_image_le
            _ = P.card := Finset.card_attach
        nlinarith
      set N := H.filter (G.Adj (b p₀.1))
      have hN : 2 * t ^ 2 ≤ N.card := hdeg (b p₀.1) (hbH p₀.1)
      have hpos : 0 < (N \ used).card := by
        have hsub' : N \ used = N \ (N ∩ used) := by ext z; simp
        rw [hsub', Finset.card_sdiff_of_subset Finset.inter_subset_left]
        have hint : (N ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
      have hz₀N : z₀ ∈ N := (Finset.mem_sdiff.mp hz₀).1
      have hz₀U : z₀ ∉ used := (Finset.mem_sdiff.mp hz₀).2
      refine ⟨fun p hp => if h : p = p₀ then z₀ else f p (by
        rcases Finset.mem_insert.mp hp with rfl | hp'; exact False.elim (h rfl); exact hp'), ?_, ?_⟩
      · intro p hp; dsimp only; split_ifs with h
        · subst h
          exact ⟨(Finset.mem_filter.mp hz₀N).1, fun hBW => hz₀U (Finset.mem_union_left _ hBW),
            (Finset.mem_filter.mp hz₀N).2⟩
        · exact hf p _
      · intro p₁ hp₁ p₂ hp₂ hne; dsimp only; split_ifs with h1 h2
        · exact False.elim (hne (h1.trans h2.symm))
        · have hp₂P : p₂ ∈ P := by rcases Finset.mem_insert.mp hp₂ with rfl | h; exact False.elim (h2 rfl); exact h
          intro heq
          exact hz₀U (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨p₂, hp₂P⟩, Finset.mem_attach _ _, heq.symm⟩))
        · have hp₁P : p₁ ∈ P := by rcases Finset.mem_insert.mp hp₁ with rfl | h; exact False.elim (h1 rfl); exact h
          intro heq
          exact hz₀U (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨p₁, hp₁P⟩, Finset.mem_attach _ _, heq⟩))
        · exact hfinj p₁ _ p₂ _ hne
  obtain ⟨u, hu, huinj⟩ := hex_nbrs offDiag (Finset.Subset.refl _)
  -- Set up the linkage pairing on X = BW ∪ image(u) (size ≤ 2t + t(t-1) = t^2 + t ≤ 2 * t^2)!
  let pairsLt : Finset (Fin t × Fin t) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  let eLt : Fin pairsLt.card ≃ ↥pairsLt := pairsLt.equivFin.symm
  let L_cnt := t + pairsLt.card
  let X : Finset V := BW ∪ offDiag.attach.image (fun q => u q.val q.prop)
  have hXH : X ⊆ H := Finset.union_subset hBWH (by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩; exact (hu q.val q.prop).1)
  have hXcard : X.card ≤ 2 * t ^ 2 := by
    have h1 := Finset.card_union_le BW (offDiag.attach.image (fun q => u q.val q.prop))
    have h2 : (offDiag.attach.image (fun q => u q.val q.prop)).card ≤ offDiag.card := by
      calc _ ≤ offDiag.attach.card := Finset.card_image_le
        _ = offDiag.card := Finset.card_attach
    nlinarith
  -- Sources s and targets t_end of length L_cnt:
  -- 0 ≤ r < t: (b r, w r)
  -- t ≤ r < t + pairsLt.card: (u (i, j), u (j, i)) for (i, j) = eLt (r - t)
  let s_fn (r : Fin L_cnt) : V :=
    if hr : r.val < t then b ⟨r.val, hr⟩
    else
      let q := (eLt ⟨r.val - t, by omega⟩).val
      have hq : q ∈ offDiag := by
        have hlt := (Finset.mem_filter.mp (eLt ⟨r.val - t, by omega⟩).prop).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ne_of_lt hlt⟩
      u q hq
  let t_fn (r : Fin L_cnt) : V :=
    if hr : r.val < t then w ⟨r.val, hr⟩
    else
      let q := (eLt ⟨r.val - t, by omega⟩).val
      have hq' : (q.2, q.1) ∈ offDiag := by
        have hlt := (Finset.mem_filter.mp (eLt ⟨r.val - t, by omega⟩).prop).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ne_of_gt hlt⟩
      u (q.2, q.1) hq'
  have hsX : ∀ r, s_fn r ∈ X := fun r => by
    dsimp only [s_fn]; split_ifs with hr
    · exact Finset.mem_union_left _ (eBW _).prop
    · have hq : (eLt ⟨r.val - t, by omega⟩).val ∈ offDiag :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          ne_of_lt (Finset.mem_filter.mp (eLt ⟨r.val - t, by omega⟩).prop).2⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨_, hq⟩, Finset.mem_attach _ _, rfl⟩)
  have htX : ∀ r, t_fn r ∈ X := fun r => by
    dsimp only [t_fn]; split_ifs with hr
    · exact Finset.mem_union_left _ (eBW _).prop
    · have hq' : ((eLt ⟨r.val - t, by omega⟩).val.2, (eLt ⟨r.val - t, by omega⟩).val.1) ∈ offDiag :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          ne_of_gt (Finset.mem_filter.mp (eLt ⟨r.val - t, by omega⟩).prop).2⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨_, hq'⟩, Finset.mem_attach _ _, rfl⟩)
  have hsinj : Function.Injective s_fn := fun r₁ r₂ heq => by
    dsimp only [s_fn] at heq
    split_ifs at heq with h1 h2
    · have := congrArg Fin.val (hbinj heq); exact Fin.ext (by simpa using this)
    · exact False.elim ((hu _ _).2.1 (heq ▸ hbBW _))
    · exact False.elim ((hu _ _).2.1 (heq.symm ▸ hbBW _))
    · have hqeq : (eLt ⟨r₁.val - t, by omega⟩).val = (eLt ⟨r₂.val - t, by omega⟩).val := by
        by_contra hne
        exact huinj _ _ _ _ hne heq
      have he1 := eLt.injective (Subtype.ext hqeq)
      have hval := congrArg Fin.val he1
      dsimp at hval
      exact Fin.ext (by omega)
  have htinj : Function.Injective t_fn := fun r₁ r₂ heq => by
    dsimp only [t_fn] at heq
    split_ifs at heq with h1 h2
    · have := congrArg Fin.val (hwinj heq); exact Fin.ext (by simpa using this)
    · exact False.elim ((hu _ _).2.1 (heq ▸ hwBW _))
    · exact False.elim ((hu _ _).2.1 (heq.symm ▸ hwBW _))
    · have hqeq : ((eLt ⟨r₁.val - t, by omega⟩).val.2, (eLt ⟨r₁.val - t, by omega⟩).val.1) =
          ((eLt ⟨r₂.val - t, by omega⟩).val.2, (eLt ⟨r₂.val - t, by omega⟩).val.1) := by
        by_contra hne; exact huinj _ _ _ _ hne heq
      have hqeq' : (eLt ⟨r₁.val - t, by omega⟩).val = (eLt ⟨r₂.val - t, by omega⟩).val :=
        Prod.ext (congrArg Prod.snd hqeq) (congrArg Prod.fst hqeq)
      have hval := congrArg Fin.val (eLt.injective (Subtype.ext hqeq'))
      dsimp at hval
      exact Fin.ext (by omega)
  have hst_disj : ∀ r₁ r₂, s_fn r₁ ≠ t_fn r₂ := fun r₁ r₂ heq => by
    dsimp only [s_fn, t_fn] at heq
    split_ifs at heq with h1 h2
    · exact hbw_disj _ _ heq
    · exact (hu _ _).2.1 (heq ▸ hbBW _)
    · exact (hu _ _).2.1 (heq.symm ▸ hwBW _)
    · -- s_fn has q.1 < q.2 while t_fn has (q'.2, q'.1) with q'.2 > q'.1, so pairs are distinct!
      have hne : (eLt ⟨r₁.val - t, by omega⟩).val ≠
          ((eLt ⟨r₂.val - t, by omega⟩).val.2, (eLt ⟨r₂.val - t, by omega⟩).val.1) := by
        intro h
        have hlt1 := (Finset.mem_filter.mp (eLt ⟨r₁.val - t, by omega⟩).prop).2
        have hlt2 := (Finset.mem_filter.mp (eLt ⟨r₂.val - t, by omega⟩).prop).2
        have hf := congrArg Prod.fst h
        have hs' := congrArg Prod.snd h
        rw [hf, hs'] at hlt1
        exact lt_asymm hlt1 hlt2
      exact huinj _ _ _ _ hne heq
  -- Apply t^2-linkedness of H to X!
  obtain ⟨P, hPpath, _, hPdisj, hPX⟩ := hlink.2 X hXH hXcard L_cnt s_fn t_fn hsX htX hsinj htinj hst_disj
  -- For each i < j in Fin t, build the path b i - u(i,j) ~~ P(idx) ~~ u(j,i) - b j!
  let idxOf (i j : Fin t) (hij : i < j) : Fin L_cnt :=
    let mem : (i, j) ∈ pairsLt :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    ⟨t + (eLt.symm ⟨(i, j), mem⟩).val, by have := (eLt.symm ⟨(i, j), mem⟩).isLt; omega⟩
  have hidx_ge : ∀ i j (hij : i < j), ¬ (idxOf i j hij).val < t := fun i j hij => by
    dsimp [idxOf]; omega
  have hs_idx : ∀ i j (hij : i < j),
      s_fn (idxOf i j hij) = u (i, j) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ne_of_lt hij⟩) := by
    intro i j hij
    dsimp only [s_fn]
    rw [dif_neg (hidx_ge i j hij)]
    have mem : (i, j) ∈ pairsLt :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    have hsub : (idxOf i j hij).val - t = (eLt.symm ⟨(i, j), mem⟩).val := by dsimp [idxOf]; omega
    have hq : (eLt ⟨(idxOf i j hij).val - t, by dsimp [idxOf]; have := (eLt.symm ⟨(i, j), mem⟩).isLt; omega⟩).val = (i, j) := by
      have : (⟨(idxOf i j hij).val - t, by dsimp [idxOf]; have := (eLt.symm ⟨(i, j), mem⟩).isLt; omega⟩ : Fin pairsLt.card) = eLt.symm ⟨(i, j), mem⟩ :=
        Fin.ext hsub
      rw [this, eLt.apply_symm_apply]
    congr 1
  have ht_idx : ∀ i j (hij : i < j),
      t_fn (idxOf i j hij) = u (j, i) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ne_of_gt hij⟩) := by
    intro i j hij
    dsimp only [t_fn]
    rw [dif_neg (hidx_ge i j hij)]
    have mem : (i, j) ∈ pairsLt :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    have hsub : (idxOf i j hij).val - t = (eLt.symm ⟨(i, j), mem⟩).val := by dsimp [idxOf]; omega
    have hq : (eLt ⟨(idxOf i j hij).val - t, by dsimp [idxOf]; have := (eLt.symm ⟨(i, j), mem⟩).isLt; omega⟩).val = (i, j) := by
      have : (⟨(idxOf i j hij).val - t, by dsimp [idxOf]; have := (eLt.symm ⟨(i, j), mem⟩).isLt; omega⟩ : Fin pairsLt.card) = eLt.symm ⟨(i, j), mem⟩ :=
        Fin.ext hsub
      rw [this, eLt.apply_symm_apply]
    congr 1
    exact Prod.ext (congrArg Prod.snd hq) (congrArg Prod.fst hq)
  have hP_avoids_b : ∀ i j (hij : i < j) (r : Fin t), b r ∉ (P (idxOf i j hij)).support := by
    intro i j hij r hmem
    let r_idx : Fin L_cnt := ⟨r.val, by omega⟩
    have hbr : b r = s_fn r_idx := by dsimp [s_fn, r_idx]; rw [dif_pos r.isLt]
    have hne : r_idx ≠ idxOf i j hij := by
      intro h; have := congrArg Fin.val h; dsimp [r_idx, idxOf] at this; omega
    exact hPdisj r_idx (idxOf i j hij) hne (by rw [hbr]; exact Walk.start_mem_support _) hmem
  let fullPath (i j : Fin t) (hij : i < j) : G.Walk (b i) (b j) :=
    have hadj1 : G.Adj (b i) (s_fn (idxOf i j hij)) := by
      rw [hs_idx i j hij]; exact (hu (i, j) _).2.2
    have hadj2 : G.Adj (t_fn (idxOf i j hij)) (b j) := by
      rw [ht_idx i j hij]; exact (hu (j, i) _).2.2.symm
    Walk.cons hadj1 ((P (idxOf i j hij)).append (Walk.cons hadj2 Walk.nil))
  have hfull_sup : ∀ i j (hij : i < j) (v : V),
      v ∈ (fullPath i j hij).support ↔ v = b i ∨ v = b j ∨ v ∈ (P (idxOf i j hij)).support := by
    intro i j hij v
    set p := P (idxOf i j hij)
    change v ∈ (Walk.cons _ (p.append (Walk.cons _ Walk.nil))).support ↔ v = b i ∨ v = b j ∨ v ∈ p.support
    simp only [Walk.support_cons, Walk.support_append, Walk.support_nil,
      List.tail_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | h1 | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | h1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl h1)
  refine ⟨{
    branch := b
    branch_inj := hbinj
    path := fullPath
    path_isPath := fun i j hij => by
      refine Walk.IsPath.mk' ?_
      simp only [fullPath, Walk.support_cons, Walk.support_append, Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
      refine ⟨⟨hP_avoids_b i j hij i, fun h => ne_of_lt hij (hbinj h)⟩, ?_⟩
      rw [List.nodup_append]
      exact ⟨(hPpath _).support_nodup, List.nodup_singleton _, fun x hx y hy heq => by
        rw [List.mem_singleton] at hy; subst hy; exact hP_avoids_b i j hij j (heq ▸ hx)⟩
    internal_disjoint_branch := fun i j hij v hv hvi hvj r => by
      rw [hfull_sup i j hij] at hv
      rcases hv with h1 | h2 | h3
      · exact False.elim (hvi h1)
      · exact False.elim (hvj h2)
      · intro hr; exact hP_avoids_b i j hij r (hr ▸ h3)
    internal_disjoint := fun i₁ j₁ h₁ i₂ j₂ h₂ hne v hv₁ hv₂ => by
      rcases hv₁ with ⟨hv₁, h1i, h1j⟩
      rcases hv₂ with ⟨hv₂, h2i, h2j⟩
      rw [hfull_sup i₁ j₁ h₁] at hv₁
      rw [hfull_sup i₂ j₂ h₂] at hv₂
      have hv₁' : v ∈ (P (idxOf i₁ j₁ h₁)).support := by
        rcases hv₁ with h | h | h; exact False.elim (h1i h); exact False.elim (h1j h); exact h
      have hv₂' : v ∈ (P (idxOf i₂ j₂ h₂)).support := by
        rcases hv₂ with h | h | h; exact False.elim (h2i h); exact False.elim (h2j h); exact h
      have hidx_ne : idxOf i₁ j₁ h₁ ≠ idxOf i₂ j₂ h₂ := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [idxOf] at hval
        have mem1 : (i₁, j₁) ∈ pairsLt :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h₁⟩
        have mem2 : (i₂, j₂) ∈ pairsLt :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h₂⟩
        have he1 : (eLt.symm ⟨(i₁, j₁), mem1⟩) = eLt.symm ⟨(i₂, j₂), mem2⟩ := Fin.ext (by omega)
        exact hne (congrArg Subtype.val (eLt.symm.injective he1))
      exact hPdisj _ _ hidx_ne hv₁' hv₂'
  }⟩

end Erdos718
