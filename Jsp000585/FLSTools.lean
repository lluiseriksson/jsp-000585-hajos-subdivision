import Jsp000585.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fox–Lee–Sudakov Combinatorial Tools (`arXiv:1107.1920`, Sections 3–4)

Self-contained Lean 4 formalizations (zero `MeasureTheory`, finite double-counting only) of:
1. `turan_density`: Turán / Caro–Wei density lower bound `d ≥ 1 / (2α)` for `α ≤ n / 2`
   (Proposition 4.2 of Fox–Lee–Sudakov).
2. `drc_lemma`: Dependent Random Choice lemma yielding a large subset `U` whose pairs are
   joined by many internally vertex-disjoint length-4 paths through `V \ U` (Lemma 3.2).
3. `snlem`: Small-independence-number subset with few missing edges (Lemma 3.3).
4. `es_lemma`: Erdős–Szemerédi binomial pigeonhole lemma (Lemma 3.4).
5. `greedy_subdivision_of_len4`: Greedy routing of missing edges via length-4 paths to build
   a clique subdivision `HasCliqueSubdivision G S.card`.
-/

open scoped Classical BigOperators

namespace Erdos718

open SimpleGraph

/-! ### 1. Turán / Caro–Wei Density Lower Bound -/

/-- Elementary Turán inequality: for every finite graph `G` on `n` vertices with independence
number `α = indepNumNat G`, `n^2 ≤ α * (2 * |E(G)| + n)`. -/
lemma card_sq_le_indepNum_mul_two_edges_add_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V) ^ 2 ≤ indepNumNat G * (2 * G.edgeFinset.card + Fintype.card V) := by
  -- Prove for all Finsets S ⊆ univ by strong induction on S.card
  suffices ∀ m (S : Finset V), S.card ≤ m →
      S.card ^ 2 ≤ indepNumNat (G.induce (S : Set V)) *
        (2 * (G.induce (S : Set V)).edgeFinset.card + S.card) by
    have h := this (Fintype.card V) Finset.univ (by simp)
    have hcard : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
    rw [hcard] at h
    -- Transfer indepNumNat and edgeFinset.card from G.induce univ to G via Equiv.Set.univ
    let e : (Finset.univ : Finset V) ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, Finset.mem_univ v⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hind : indepNumNat (G.induce ((Finset.univ : Finset V) : Set V)) = indepNumNat G := by
      apply le_antisymm
      · obtain ⟨I, hIind, hIcard⟩ := exists_max_indepSet (G.induce ((Finset.univ : Finset V) : Set V))
        rw [← hIcard, ← Finset.card_image_of_injective I Subtype.val_injective]
        have hI' : G.IsIndepSet ((I.image Subtype.val : Finset V) : Set V) := by
          intro u hu v hv huv hadj
          rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
          exact hIind ha hb (fun h => huv (congrArg Subtype.val h)) hadj
        exact hI'.card_le_indepNum
      · obtain ⟨I, hIind, hIcard⟩ := exists_max_indepSet G
        let I' : Finset (Finset.univ : Finset V) := I.image (fun v => ⟨v, Finset.mem_univ v⟩)
        have hI'_card : I'.card = I.card := Finset.card_image_of_injective _ (fun a b h => congrArg Subtype.val h)
        rw [← hIcard, ← hI'_card]
        have hI'_ind : (G.induce ((Finset.univ : Finset V) : Set V)).IsIndepSet (I' : Set _) := by
          intro a ha b hb hab hadj
          rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
          exact hIind hu hv (fun h => hab (Subtype.ext h)) hadj
        exact hI'_ind.card_le_indepNum
    have hedg : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
      apply Finset.card_bij (fun p _ => p.map hiso)
      · intro p hp
        rw [mem_edgeFinset] at hp ⊢
        induction p using Sym2.ind with
        | _ a b => exact hiso.map_rel_iff.mpr hp
      · intro p₁ _ p₂ _ heq
        exact Sym2.map.injective hiso.injective heq
      · intro p hp
        rw [mem_edgeFinset] at hp
        induction p using Sym2.ind with
        | _ a b =>
          refine ⟨s(hiso.symm a, hiso.symm b), ?_, by simp⟩
          rw [mem_edgeFinset]
          exact hiso.symm.map_rel_iff.mpr hp
    rwa [hind, hedg] at h
  intro m
  induction m with
  | zero =>
    intro S hS
    have h0 : S.card = 0 := Nat.eq_zero_of_le_zero hS
    simp [h0]
  | succ m ih =>
    intro S hS
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      -- Pick a vertex v ∈ S of minimum degree inside S
      let degIn (u : V) : ℕ := (S.filter (G.Adj u)).card
      obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image degIn hSne
      set N : Finset V := S.filter (G.Adj v)
      set del : Finset V := insert v N
      set S' : Finset V := S \ del
      have hv_notN : v ∉ N := by simp [N]
      have hdel_sub : del ⊆ S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huN
        · exact hvS
        · exact (Finset.mem_filter.mp huN).1
      have hdel_card : del.card = degIn v + 1 := Finset.card_insert_of_notMem hv_notN
      have hS'_card : S'.card + del.card = S.card := Finset.card_sdiff_add_card_eq_card hdel_sub
      -- Handshaking: 2 * e(G[S]) = ∑ u ∈ S, degIn u
      have hhand : ∀ T : Finset V, 2 * (G.induce (T : Set V)).edgeFinset.card =
          ∑ u ∈ T, (T.filter (G.Adj u)).card := by
        intro T
        have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (T : Set V))
        rw [← h1, ← Finset.sum_coe_sort T (fun u => (T.filter (G.Adj u)).card)]
        apply Finset.sum_congr rfl
        intro u _
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
        apply Finset.card_bij (fun w _ => w.val)
        · intro w hw
          simp only [Set.mem_toFinset, mem_neighborSet, induce_adj] at hw
          exact Finset.mem_filter.mpr ⟨w.prop, hw⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwT, hadj⟩
          exact ⟨⟨w, hwT⟩, by simp [hadj], rfl⟩
      have hedge_diff : 2 * (G.induce (S' : Set V)).edgeFinset.card + del.card * degIn v ≤
          2 * (G.induce (S : Set V)).edgeFinset.card := by
        rw [hhand S, hhand S']
        have hsplit : ∑ u ∈ S, (S.filter (G.Adj u)).card =
            ∑ u ∈ S', (S.filter (G.Adj u)).card + ∑ u ∈ del, (S.filter (G.Adj u)).card := by
          rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hdel_sub]
        rw [hsplit]
        have h1 : ∑ u ∈ S', (S'.filter (G.Adj u)).card ≤ ∑ u ∈ S', (S.filter (G.Adj u)).card := by
          apply Finset.sum_le_sum
          intro u _
          exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        have h2 : del.card * degIn v ≤ ∑ u ∈ del, (S.filter (G.Adj u)).card := by
          calc del.card * degIn v = ∑ _u ∈ del, degIn v := by simp
            _ ≤ ∑ u ∈ del, (S.filter (G.Adj u)).card :=
              Finset.sum_le_sum (fun u hu => hvmin u (hdel_sub hu))
        omega
      -- Independence number drops by at least 1: indepNumNat G[S'] + 1 ≤ indepNumNat G[S]
      have hind_drop : indepNumNat (G.induce (S' : Set V)) + 1 ≤ indepNumNat (G.induce (S : Set V)) := by
        obtain ⟨I', hI'ind, hI'card⟩ := exists_max_indepSet (G.induce (S' : Set V))
        -- Lift I' to S and insert v!
        let I_S : Finset S := insert ⟨v, hvS⟩ (I'.image (fun u => ⟨u.val, Finset.sdiff_subset u.prop⟩))
        have hv_not_img : (⟨v, hvS⟩ : S) ∉ I'.image (fun u => ⟨u.val, Finset.sdiff_subset u.prop⟩) := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro u _ heq
          have hv_in_S' : v ∈ S' := by
            have : u.val = v := congrArg Subtype.val heq
            rw [← this]; exact u.prop
          exact (Finset.mem_sdiff.mp hv_in_S').2 (Finset.mem_insert_self v N)
        have hI_S_card : I_S.card = indepNumNat (G.induce (S' : Set V)) + 1 := by
          rw [Finset.card_insert_of_notMem hv_not_img, Finset.card_image_of_injective, hI'card]
          intro a b hab
          exact Subtype.ext (Subtype.mk.inj hab)
        have hI_S_ind : (G.induce (S : Set V)).IsIndepSet (I_S : Set S) := by
          intro a ha b hb hab hadj
          simp only [I_S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at ha hb
          rcases ha with rfl | ⟨u₁, hu₁, rfl⟩ <;> rcases hb with rfl | ⟨u₂, hu₂, rfl⟩
          · exact hab rfl
          · have : u₂.val ∈ N := Finset.mem_filter.mpr ⟨Finset.sdiff_subset u₂.prop, hadj⟩
            exact (Finset.mem_sdiff.mp u₂.prop).2 (Finset.mem_insert_of_mem this)
          · have : u₁.val ∈ N := Finset.mem_filter.mpr ⟨Finset.sdiff_subset u₁.prop, hadj.symm⟩
            exact (Finset.mem_sdiff.mp u₁.prop).2 (Finset.mem_insert_of_mem this)
          · exact hI'ind hu₁ hu₂ (fun h => hab (Subtype.ext (by rw [h]))) hadj
        have hle := hI_S_ind.card_le_indepNum
        rw [hI_S_card] at hle
        exact hle
      set α := indepNumNat (G.induce (S : Set V))
      set α' := indepNumNat (G.induce (S' : Set V))
      set E := 2 * (G.induce (S : Set V)).edgeFinset.card + S.card
      set E' := 2 * (G.induce (S' : Set V)).edgeFinset.card + S'.card
      have hE_rel : E' + del.card ^ 2 ≤ E := by
        have : del.card ^ 2 = del.card * degIn v + del.card := by rw [hdel_card]; ring
        omega
      by_cases hS'0 : S'.card = 0
      · -- Then S.card = del.card, and E ≥ del.card^2, α ≥ 1
        have hαpos : 1 ≤ α := by omega
        have hS_eq : S.card = del.card := by omega
        have h1 : S.card ^ 2 ≤ E := by rw [hS_eq]; omega
        calc S.card ^ 2 ≤ 1 * E := by omega
          _ ≤ α * E := Nat.mul_le_mul_right E hαpos
      · have hS'_le : S'.card ≤ m := by omega
        have hih := ih S' hS'_le
        have hα'pos : 1 ≤ α' := by
          have hne' : Nonempty S' := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (Nat.pos_of_ne_zero hS'0))
          have h1 : ∃ x : S', True := ⟨Classical.arbitrary S', trivial⟩
          rcases h1 with ⟨x, _⟩
          have hind1 : (G.induce (S' : Set V)).IsIndepSet (({x} : Finset S') : Set S') := by
            intro a ha b hb hab _
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
            exact hab (ha.trans hb.symm)
          have h1' : 1 ≤ indepNumNat (G.induce (S' : Set V)) := by
            have := hind1.card_le_indepNum; simpa [indepNumNat] using this
          exact h1'
        have hcs : α' * (S'.card + del.card) ^ 2 ≤ α' * ((α' + 1) * (E' + del.card ^ 2)) := by
          have h1 : α' * (S'.card + del.card) ^ 2 ≤ (α' + 1) * (S'.card ^ 2 + α' * del.card ^ 2) := by
            zify
            nlinarith [sq_nonneg ((S'.card : ℤ) - (α' : ℤ) * (del.card : ℤ))]
          have h2 : S'.card ^ 2 + α' * del.card ^ 2 ≤ α' * (E' + del.card ^ 2) := by
            have hih' : S'.card ^ 2 ≤ α' * E' := hih
            nlinarith [hih']
          calc α' * (S'.card + del.card) ^ 2
              ≤ (α' + 1) * (S'.card ^ 2 + α' * del.card ^ 2) := h1
            _ ≤ (α' + 1) * (α' * (E' + del.card ^ 2)) := Nat.mul_le_mul_left _ h2
            _ = α' * ((α' + 1) * (E' + del.card ^ 2)) := by ring
        have hcs' : (S'.card + del.card) ^ 2 ≤ (α' + 1) * (E' + del.card ^ 2) :=
          Nat.le_of_mul_le_mul_left hcs (by omega)
        calc S.card ^ 2 = (S'.card + del.card) ^ 2 := by rw [hS'_card]
          _ ≤ (α' + 1) * (E' + del.card ^ 2) := hcs'
          _ ≤ α * E := Nat.mul_le_mul hind_drop hE_rel

/-- Proposition 4.2 of Fox–Lee–Sudakov (Turán density lower bound):
If `n ≥ 2` and `α(G) ≤ n / 2`, then `d(G) ≥ 1 / (2 α(G))`. -/
lemma turan_density {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) (hα : indepNumNat G ≤ Fintype.card V / 2) :
    1 / (2 * (indepNumNat G : ℝ)) ≤ edgeDensity G := by
  have hαpos : 1 ≤ indepNumNat G := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    have hind1 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
      intro a ha b hb hab _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
    have h1' : 1 ≤ indepNumNat G := by
      have := hind1.card_le_indepNum; simpa [indepNumNat] using this
    exact h1'
  have hturan := card_sq_le_indepNum_mul_two_edges_add_card G
  set n := Fintype.card V
  set α := indepNumNat G
  set e := G.edgeFinset.card
  have h1 : n * (n - 1) ≤ 4 * α * e := by
    have hα2 : 2 * α ≤ n := by omega
    have ht' : n ^ 2 ≤ α * (2 * e + n) := hturan
    have hsub : n * (n - 1) ≤ n ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    nlinarith
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rcases heven with ⟨k, hk⟩
    omega
  have h2 : n.choose 2 ≤ 2 * α * e := by linarith only [h1, hchoose]
  unfold edgeDensity
  rw [if_neg (by omega : ¬ n ≤ 1)]
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    exact_mod_cast this
  have hα_pos : (0 : ℝ) < 2 * (α : ℝ) := by positivity
  rw [div_le_div_iff₀ hα_pos hch_pos]
  have h2r : (n.choose 2 : ℝ) ≤ 2 * (α : ℝ) * (e : ℝ) := by exact_mod_cast h2
  linarith

/-! ### 2. Erdős–Szemerédi Lemma (Lemma 3.4 of Fox–Lee–Sudakov) -/

/-- Elementary binomial upper bound: `(m.choose r : ℝ) ≤ (Real.exp 1 * m / r) ^ r` for `1 ≤ r`. -/
lemma choose_le_exp_pow (m r : ℕ) (hr : 1 ≤ r) :
    (m.choose r : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have h1nat : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  have h1 : (m.choose r : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast h1nat
  have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.pow_div_factorial_le_exp (r : ℝ) (le_of_lt hrpos) r
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h3 : (r : ℝ) ^ r ≤ Real.exp (r : ℝ) * (r.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp h2
  have hexp : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
    rw [← Real.exp_nat_mul]; simp
  rw [hexp] at h3
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hrpos r)]
  calc (m.choose r : ℝ) * (r : ℝ) ^ r
      ≤ (m.choose r : ℝ) * ((Real.exp 1) ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1) ^ r * ((m.choose r : ℝ) * (r.factorial : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ r * (m : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Lemma 3.4 of Fox–Lee–Sudakov (Erdős–Szemerédi 1972):
Let `I` be an independent set of size `α` that is maximal in `G[V₁ ∪ I]` (i.e. `indepNumNat G[V₁ ∪ I] ≤ α`),
with `V₁` disjoint from `I`, and suppose every vertex in `V₁` has at most `r` neighbors in `I`
(where `1 ≤ r ≤ α`). Then there is `U ⊆ V₁` with `|U| ≥ |V₁| / (α.choose r)` such that
`indepNumNat (G.induce U) ≤ r`. -/
lemma es_lemma {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I V₁ : Finset V) (hdisj : Disjoint V₁ I)
    (hI_ind : G.IsIndepSet (I : Set V))
    (hmax : ∀ J : Finset V, J ⊆ V₁ ∪ I → G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (r : ℕ) (hr_le : r ≤ I.card)
    (hdeg : ∀ v ∈ V₁, (I.filter (G.Adj v)).card ≤ r) :
    ∃ U : Finset V, U ⊆ V₁ ∧
      (V₁.card : ℝ) / (I.card.choose r : ℝ) ≤ (U.card : ℝ) ∧
      indepNumNat (G.induce (U : Set V)) ≤ r := by
  -- For each v ∈ V₁, pick a subset f(v) ⊆ I of size r containing N(v) ∩ I
  have hex_sub : ∀ v ∈ V₁, ∃ A ∈ I.powersetCard r, I.filter (G.Adj v) ⊆ A := by
    intro v hv
    set Nv := I.filter (G.Adj v)
    have hNv_sub : Nv ⊆ I := Finset.filter_subset _ _
    have hNv_le : Nv.card ≤ r := hdeg v hv
    have hrem : r - Nv.card ≤ (I \ Nv).card := by
      have := Finset.card_sdiff_add_card_eq_card hNv_sub
      omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hrem
    refine ⟨Nv ∪ B, Finset.mem_powersetCard.mpr ⟨Finset.union_subset hNv_sub (hB_sub.trans Finset.sdiff_subset), ?_⟩,
      Finset.subset_union_left⟩
    have hdis : Disjoint Nv B := Disjoint.mono_right hB_sub disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdis, hB_card]
    omega
  choose f hf_mem hf_sup using hex_sub
  -- Pigeonhole over I.powersetCard r
  set P := I.powersetCard r
  have hP_card : P.card = I.card.choose r := Finset.card_powersetCard r I
  have hP_pos : 0 < P.card := by rw [hP_card]; exact Nat.choose_pos hr_le
  have hP_ne : P.Nonempty := Finset.card_pos.mp hP_pos
  let fiber (A : Finset V) : Finset V := V₁.filter (fun v => ∃ hv : v ∈ V₁, f v hv = A)
  have hsum : ∑ A ∈ P, (fiber A).card = V₁.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hv, _⟩; exact hv
      · intro hv; exact ⟨f v hv, hf_mem v hv, hv, hv, rfl⟩
    · intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [fiber, Finset.mem_filter] at hv₁ hv₂
      rcases hv₁ with ⟨hv, _, rfl⟩
      rcases hv₂ with ⟨_, _, h2⟩
      exact hne h2
  obtain ⟨A₀, hA₀P, hA₀max⟩ := P.exists_max_image (fun A => (fiber A).card) hP_ne
  refine ⟨fiber A₀, Finset.filter_subset _ _, ?_, ?_⟩
  · have hmul : V₁.card ≤ P.card * (fiber A₀).card := by
      calc V₁.card = ∑ A ∈ P, (fiber A).card := hsum.symm
        _ ≤ ∑ _A ∈ P, (fiber A₀).card := Finset.sum_le_sum (fun A hA => hA₀max A hA)
        _ = P.card * (fiber A₀).card := by simp
    rw [hP_card] at hmul
    have hch_pos : (0 : ℝ) < (I.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr_le
    rw [div_le_iff₀ hch_pos]
    have hmul_r : (V₁.card : ℝ) ≤ (I.card.choose r : ℝ) * ((fiber A₀).card : ℝ) := by exact_mod_cast hmul
    linarith
  · -- Any independent set J in G[fiber A₀] can be extended by I \ A₀!
    obtain ⟨J_sub, hJ_ind, hJ_card⟩ := exists_max_indepSet (G.induce ((fiber A₀) : Set V))
    let J : Finset V := J_sub.image Subtype.val
    have hJ_card' : J.card = indepNumNat (G.induce ((fiber A₀) : Set V)) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hJ_card]
    have hJ_sub : J ⊆ fiber A₀ := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      exact a.prop
    have hA₀_sub : A₀ ⊆ I := (Finset.mem_powersetCard.mp hA₀P).1
    have hA₀_card : A₀.card = r := (Finset.mem_powersetCard.mp hA₀P).2
    have hdisj_JI : Disjoint J (I \ A₀) :=
      Disjoint.mono (hJ_sub.trans (Finset.filter_subset _ _)) Finset.sdiff_subset hdisj
    have hunion_ind : G.IsIndepSet ((J ∪ (I \ A₀) : Finset V) : Set V) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
      rcases hu with huJ | huI <;> rcases hv with hvJ | hvI
      · rcases Finset.mem_image.mp huJ with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hvJ with ⟨b, hb, rfl⟩
        exact hJ_ind ha hb (fun h => huv (congrArg Subtype.val h)) hadj
      · have hu_fib := hJ_sub huJ
        simp only [fiber, Finset.mem_filter] at hu_fib
        rcases hu_fib with ⟨huV₁, _, hfA₀⟩
        have hv_mem : v ∈ I.filter (G.Adj u) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvI).1, hadj⟩
        have hvA₀ : v ∈ A₀ := hfA₀ ▸ hf_sup u huV₁ hv_mem
        exact (Finset.mem_sdiff.mp hvI).2 hvA₀
      · have hv_fib := hJ_sub hvJ
        simp only [fiber, Finset.mem_filter] at hv_fib
        rcases hv_fib with ⟨hvV₁, _, hfA₀⟩
        have hu_mem : u ∈ I.filter (G.Adj v) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huI).1, hadj.symm⟩
        have huA₀ : u ∈ A₀ := hfA₀ ▸ hf_sup v hvV₁ hu_mem
        exact (Finset.mem_sdiff.mp huI).2 huA₀
      · exact hI_ind (Finset.mem_sdiff.mp huI).1 (Finset.mem_sdiff.mp hvI).1 huv hadj
    have hunion_sub : J ∪ (I \ A₀) ⊆ V₁ ∪ I :=
      Finset.union_subset_union (hJ_sub.trans (Finset.filter_subset _ _)) Finset.sdiff_subset
    have hle := hmax (J ∪ (I \ A₀)) hunion_sub hunion_ind
    rw [Finset.card_union_of_disjoint hdisj_JI, hJ_card'] at hle
    have hsdiff : (I \ A₀).card + A₀.card = I.card := Finset.card_sdiff_add_card_eq_card hA₀_sub
    omega

/-! ### 3. Small Independence Number Dense Subset Lemma (Lemma 3.3 of Fox–Lee–Sudakov) -/

/-- Number of unordered non-adjacent distinct pairs inside a finset `S`. -/
noncomputable def nonAdjPairCount {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card / 2

lemma nonAdjPairCount_mul_two {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    2 * nonAdjPairCount G S = ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card := by
  unfold nonAdjPairCount
  set B := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  -- B has a fixed-point-free involution (a, b) ↦ (b, a), so B.card is even!
  have heven : Even B.card := by
    have hinv : ∀ p ∈ B, (p.2, p.1) ∈ B ∧ (p.2, p.1) ≠ p := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, fun h => hp.2.2 h.symm⟩, ?_⟩
      intro heq
      exact hp.2.1 (congrArg Prod.fst heq).symm
    -- Use Finset.card_eq_two_mul_... via partitioning by linear order or simply sum over Sym2!
    let f : V × V → Sym2 V := fun p => s(p.1, p.2)
    let E_non := B.image f
    have hcard : B.card = ∑ e ∈ E_non, (B.filter (fun p => f p = e)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem f hp)
    have hfib2 : ∀ e ∈ E_non, (B.filter (fun p => f p = e)).card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      have hba : (b, a) ∈ B := (hinv (a, b) hab).1
      have hne : (a, b) ≠ (b, a) := (hinv (a, b) hab).2.symm
      have heq : B.filter (fun p => f p = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f, Sym2.eq_iff,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hba, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_pair hne]
    rw [hcard, Finset.sum_congr rfl hfib2]
    simp [even_iff_two_dvd]
  rcases heven with ⟨k, hk⟩
  omega

/-- Averaging lemma: if `T` has `|T| ≥ s ≥ 2` and `nonAdjPairCount G T` non-adjacent pairs,
then there is `S ⊆ T` of size `s` with `nonAdjPairCount G S ≤ nonAdjPairCount G T * s.choose 2 / T.card.choose 2`. -/
lemma exists_subset_few_nonAdj {V : Type*} (G : SimpleGraph V) (T : Finset V) (s : ℕ)
    (hs2 : 2 ≤ s) (hsT : s ≤ T.card) :
    ∃ S ⊆ T, S.card = s ∧
      (nonAdjPairCount G S : ℝ) * (T.card.choose 2 : ℝ) ≤
        (nonAdjPairCount G T : ℝ) * (s.choose 2 : ℝ) := by
  set P := T.powersetCard s
  have hP_pos : 0 < P.card := by rw [Finset.card_powersetCard]; exact Nat.choose_pos hsT
  -- Double count ordered non-adjacent pairs (a, b) in S × S over S ∈ P
  let ordNonAdj (A : Finset V) : Finset (V × V) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  have hsum : ∑ S ∈ P, (ordNonAdj S).card = (ordNonAdj T).card * (T.card - 2).choose (s - 2) := by
    have h1 : ∑ S ∈ P, (ordNonAdj S).card =
        ∑ p ∈ ordNonAdj T, (P.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      have hST : S ⊆ T := (Finset.mem_powersetCard.mp hS).1
      rw [← Finset.sum_filter]
      congr 1; ext p
      simp only [ordNonAdj, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hne, hna⟩; exact ⟨⟨⟨hST hp1, hST hp2⟩, hne, hna⟩, hp1, hp2⟩
      · rintro ⟨⟨_, hne, hna⟩, hp1, hp2⟩; exact ⟨⟨hp1, hp2⟩, hne, hna⟩
    rw [h1]
    have hfib : ∀ p ∈ ordNonAdj T,
        (P.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card = (T.card - 2).choose (s - 2) := by
      intro p hp
      simp only [ordNonAdj, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hp1T, hp2T⟩, hpne, _⟩
      set pair : Finset V := {p.1, p.2}
      have hpair_sub : pair ⊆ T := by intro x hx; simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hpair_card : pair.card = 2 := Finset.card_pair hpne
      have hbij : (P.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card =
          ((T \ pair).powersetCard (s - 2)).card := by
        apply Finset.card_bij (fun S _ => S \ pair)
        · intro S hS
          simp only [Finset.mem_filter, P, Finset.mem_powersetCard] at hS ⊢
          refine ⟨Finset.sdiff_subset_sdiff hS.1.1 (Finset.Subset.refl _), ?_⟩
          have hps : pair ⊆ S := by
            intro x hx; simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hS.2.1; exact hS.2.2
          have := Finset.card_sdiff_add_card_eq_card hps
          omega
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [Finset.mem_filter] at hS₁ hS₂
          have hp1 : pair ⊆ S₁ := by intro x hx; simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hS₁.2.1; exact hS₁.2.2
          have hp2 : pair ⊆ S₂ := by intro x hx; simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hS₂.2.1; exact hS₂.2.2
          rw [← Finset.sdiff_union_of_subset hp1, ← Finset.sdiff_union_of_subset hp2, heq]
        · intro R hR
          simp only [Finset.mem_powersetCard] at hR
          have hdis : Disjoint R pair := Disjoint.mono_left hR.1 disjoint_sdiff_self_left
          refine ⟨R ∪ pair, ?_, ?_⟩
          · simp only [Finset.mem_filter, P, Finset.mem_powersetCard]
            refine ⟨⟨Finset.union_subset (hR.1.trans Finset.sdiff_subset) hpair_sub, ?_⟩,
              Finset.mem_union_right _ (Finset.mem_insert_self _ _),
              Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            rw [Finset.card_union_of_disjoint hdis, hR.2, hpair_card]; omega
          · exact Finset.union_sdiff_cancel_right hdis
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hpair_sub, hpair_card]
    rw [Finset.sum_congr rfl hfib]
    simp
  -- Pick S₀ ∈ P minimizing (ordNonAdj S).card
  obtain ⟨S₀, hS₀P, hS₀min⟩ := P.exists_min_image (fun S => (ordNonAdj S).card) (Finset.card_pos.mp hP_pos)
  have hmul : P.card * (ordNonAdj S₀).card ≤ (ordNonAdj T).card * (T.card - 2).choose (s - 2) := by
    calc P.card * (ordNonAdj S₀).card = ∑ _S ∈ P, (ordNonAdj S₀).card := by simp
      _ ≤ ∑ S ∈ P, (ordNonAdj S).card := Finset.sum_le_sum (fun S hS => hS₀min S hS)
      _ = (ordNonAdj T).card * (T.card - 2).choose (s - 2) := hsum
  -- Identity: T.card.choose s * s.choose 2 = T.card.choose 2 * (T.card - 2).choose (s - 2)
  have hcomb : T.card.choose s * s.choose 2 = T.card.choose 2 * (T.card - 2).choose (s - 2) := by
    have hfac_pos : 0 < (2 : ℕ).factorial * (s - 2).factorial * (T.card - s).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    have hA : T.card.choose s * s.factorial * (T.card - s).factorial = T.card.factorial :=
      Nat.choose_mul_factorial_mul_factorial hsT
    have hB : s.choose 2 * (2 : ℕ).factorial * (s - 2).factorial = s.factorial :=
      Nat.choose_mul_factorial_mul_factorial hs2
    have hC : T.card.choose 2 * (2 : ℕ).factorial * (T.card - 2).factorial = T.card.factorial :=
      Nat.choose_mul_factorial_mul_factorial (le_trans hs2 hsT)
    have hD : (T.card - 2).choose (s - 2) * (s - 2).factorial * (T.card - 2 - (s - 2)).factorial =
        (T.card - 2).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hsub : T.card - 2 - (s - 2) = T.card - s := by omega
    rw [hsub] at hD
    calc T.card.choose s * s.choose 2 * ((2 : ℕ).factorial * (s - 2).factorial * (T.card - s).factorial)
        = T.card.choose s * (s.choose 2 * (2 : ℕ).factorial * (s - 2).factorial) * (T.card - s).factorial := by ring
      _ = T.card.choose s * s.factorial * (T.card - s).factorial := by rw [hB]
      _ = T.card.factorial := hA
      _ = T.card.choose 2 * (2 : ℕ).factorial * (T.card - 2).factorial := hC.symm
      _ = T.card.choose 2 * (2 : ℕ).factorial * ((T.card - 2).choose (s - 2) * (s - 2).factorial * (T.card - s).factorial) := by rw [hD]
      _ = T.card.choose 2 * (T.card - 2).choose (s - 2) * ((2 : ℕ).factorial * (s - 2).factorial * (T.card - s).factorial) := by ring
  have hP_card : P.card = T.card.choose s := Finset.card_powersetCard s T
  rw [hP_card] at hmul
  have h2S : 2 * nonAdjPairCount G S₀ = (ordNonAdj S₀).card := nonAdjPairCount_mul_two G S₀
  have h2T : 2 * nonAdjPairCount G T = (ordNonAdj T).card := nonAdjPairCount_mul_two G T
  -- Multiply hmul by T.card.choose 2:
  have hnat : nonAdjPairCount G S₀ * T.card.choose 2 ≤ nonAdjPairCount G T * s.choose 2 := by
    have hch_pos : 0 < T.card.choose s := Nat.choose_pos hsT
    have hstep : T.card.choose s * (2 * nonAdjPairCount G S₀ * T.card.choose 2) ≤
        T.card.choose s * (2 * nonAdjPairCount G T * s.choose 2) := by
      calc T.card.choose s * (2 * nonAdjPairCount G S₀ * T.card.choose 2)
          = (T.card.choose s * (ordNonAdj S₀).card) * T.card.choose 2 := by rw [← h2S]; ring
        _ ≤ ((ordNonAdj T).card * (T.card - 2).choose (s - 2)) * T.card.choose 2 :=
            Nat.mul_le_mul_right _ hmul
        _ = (ordNonAdj T).card * (T.card.choose 2 * (T.card - 2).choose (s - 2)) := by ring
        _ = (ordNonAdj T).card * (T.card.choose s * s.choose 2) := by rw [hcomb]
        _ = T.card.choose s * (2 * nonAdjPairCount G T * s.choose 2) := by rw [← h2T]; ring
    have hstep' := Nat.le_of_mul_le_mul_left hstep hch_pos
    exact Nat.le_of_mul_le_mul_left (by linarith only [hstep']) (by norm_num : 0 < 2)
  refine ⟨S₀, (Finset.mem_powersetCard.mp hS₀P).1, (Finset.mem_powersetCard.mp hS₀P).2, ?_⟩
  exact_mod_cast hnat

/-- Lemma 3.3 of Fox–Lee–Sudakov:
Let `0 < ρ < 1`, `α ≥ 1`, and `U ⊆ V` with `indepNumNat (G.induce U) ≤ α`.
For every positive integer `s` with `(s : ℝ) ≤ ρ ^ (α - 1) * U.card + 1` (in particular
`s ≤ ⌈ρ ^ (α - 1) * U.card⌉₊` and `s ≤ U.card`), there exists `S ⊆ U` of size `s` with
`(nonAdjPairCount G S : ℝ) ≤ ρ * (s : ℝ) ^ 2`. -/
lemma snlem {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (α s : ℕ) (hα1 : 1 ≤ α) (hs1 : 1 ≤ s)
    (hU_ind : indepNumNat (G.induce (U : Set V)) ≤ α)
    (hs_le : (s : ℝ) ≤ ρ ^ (α - 1) * (U.card : ℝ) ∨ s = ⌈ρ ^ (α - 1) * (U.card : ℝ)⌉₊)
    (hs_leU : s ≤ U.card) :
    ∃ S ⊆ U, S.card = s ∧ (nonAdjPairCount G S : ℝ) ≤ ρ * (s : ℝ) ^ 2 := by
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
    have h0 : nonAdjPairCount G {v} = 0 := by
      unfold nonAdjPairCount
      have : (({v} : Finset V) ×ˢ ({v} : Finset V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) = ∅ := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨rfl, rfl⟩ hne; exact False.elim (hne rfl)
      rw [this]; simp
    rw [h0]; simp; positivity
  have hs2 : 2 ≤ s := by omega
  have hsc : (s : ℝ) ≤ ⌈ρ ^ (α - 1) * (U.card : ℝ)⌉₊ := by
    rcases hs_le with h | rfl
    · exact le_trans h (Nat.le_ceil _)
    · exact le_rfl
  -- Step 1: Find T ⊆ U with |T| ≥ s and nonAdjPairCount G T ≤ ρ * |T|^2 / 2 (by peeling)
  suffices hT : ∃ T ⊆ U, s ≤ T.card ∧ (nonAdjPairCount G T : ℝ) ≤ ρ * (T.card : ℝ) ^ 2 / 2 by
    obtain ⟨T, hTU, hsT, hTna⟩ := hT
    obtain ⟨S, hST, hScard, hSavg⟩ := exists_subset_few_nonAdj G T s hs2 hsT
    refine ⟨S, hST.trans hTU, hScard, ?_⟩
    have hT2 : 2 ≤ T.card := le_trans hs2 hsT
    have hTch_pos : (0 : ℝ) < (T.card.choose 2 : ℝ) := by
      have : 0 < T.card.choose 2 := Nat.choose_pos hT2
      exact_mod_cast this
    have hTch_eq : (T.card.choose 2 : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) / 2 := by
      have h2 : 2 * T.card.choose 2 = T.card * (T.card - 1) := by
        rw [Nat.choose_two_right]
        rcases Nat.even_mul_pred_self T.card with ⟨k, hk⟩; omega
      have h2r : 2 * (T.card.choose 2 : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
        have hsub : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [← hsub]; exact_mod_cast h2
      linarith
    have hSch_le : (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
      have h2 : 2 * s.choose 2 = s * (s - 1) := by
        rw [Nat.choose_two_right]
        rcases Nat.even_mul_pred_self s with ⟨k, hk⟩; omega
      have h2r : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
        have hsub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [← hsub]; exact_mod_cast h2
      nlinarith
    -- Since T.card ≥ 2, T.card / (T.card - 1) ≤ 2, so (ρ T^2 / 2) / (T(T-1)/2) * (s^2/2) ≤ ρ s^2
    have hTr : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT2
    have h1 : (nonAdjPairCount G S : ℝ) * (T.card.choose 2 : ℝ) ≤
        (ρ * (T.card : ℝ) ^ 2 / 2) * ((s : ℝ) ^ 2 / 2) := by
      calc (nonAdjPairCount G S : ℝ) * (T.card.choose 2 : ℝ)
          ≤ (nonAdjPairCount G T : ℝ) * (s.choose 2 : ℝ) := hSavg
        _ ≤ (ρ * (T.card : ℝ) ^ 2 / 2) * ((s : ℝ) ^ 2 / 2) :=
          mul_le_mul hTna hSch_le (by positivity) (by positivity)
    have h2 : (T.card : ℝ) ^ 2 / 4 ≤ (T.card.choose 2 : ℝ) := by
      rw [hTch_eq]; nlinarith
    have h3 : (ρ * (T.card : ℝ) ^ 2 / 2) * ((s : ℝ) ^ 2 / 2) ≤
        (ρ * (s : ℝ) ^ 2) * (T.card.choose 2 : ℝ) := by
      have : (ρ * (T.card : ℝ) ^ 2 / 2) * ((s : ℝ) ^ 2 / 2) =
          (ρ * (s : ℝ) ^ 2) * ((T.card : ℝ) ^ 2 / 4) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact le_of_mul_le_mul_right (le_trans h1 h3) hTch_pos
  -- Prove existence of T by induction on α - 1
  suffices ∀ k (W : Finset V), indepNumNat (G.induce (W : Set V)) ≤ k + 1 →
      (s : ℝ) ≤ (⌈ρ ^ k * (W.card : ℝ)⌉₊ : ℝ) →
      ∃ T ⊆ W, s ≤ T.card ∧ (nonAdjPairCount G T : ℝ) ≤ ρ * (T.card : ℝ) ^ 2 / 2 by
    have h := this (α - 1) U (by omega) hsc
    exact h
  intro k
  induction k with
  | zero =>
    intro W hWind hsW
    -- indepNumNat G[W] ≤ 1 => W is a clique, so 0 non-adjacent pairs!
    have hsW' : s ≤ W.card := by
      simp only [pow_zero, one_mul, Nat.ceil_natCast, Nat.cast_le] at hsW
      exact hsW
    refine ⟨W, Finset.Subset.refl _, hsW', ?_⟩
    have h0 : nonAdjPairCount G W = 0 := by
      unfold nonAdjPairCount
      suffices hE : ((W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)) = ∅ by
        rw [hE]; simp
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and, not_not]
      rintro ⟨ha, hb⟩ hab
      by_contra hna
      -- {⟨a, ha⟩, ⟨b, hb⟩} is an independent set of size 2 in G[W]!
      have hind2 : (G.induce (W : Set V)).IsIndepSet (({⟨a, ha⟩, ⟨b, hb⟩} : Finset W) : Set W) := by
        intro u hu v hv huv hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hna hadj
        · exact hna hadj.symm
        · exact huv rfl
      have hcard2 : ({⟨a, ha⟩, ⟨b, hb⟩} : Finset W).card = 2 :=
        Finset.card_pair (fun h => hab (congrArg Subtype.val h))
      have hle2 : 2 ≤ indepNumNat (G.induce (W : Set V)) := by
        have h1' := hind2.card_le_indepNum
        rw [hcard2] at h1'; exact h1'
      omega
    rw [h0]; simp; positivity
  | succ k ih =>
    intro W hWind hsW
    -- Check if some vertex v ∈ W has ≥ ρ * |W| non-neighbors in W (excluding v)
    by_cases hex : ∃ v ∈ W, ρ * (W.card : ℝ) ≤ ((W.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card : ℝ)
    · rcases hex with ⟨v, hvW, hvdeg⟩
      set W' : Finset V := W.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
      have hW'_sub : W' ⊆ W := Finset.filter_subset _ _
      -- indepNumNat G[W'] ≤ k + 1 (since v can be added to any independent set in W'!)
      have hW'_ind : indepNumNat (G.induce (W' : Set V)) ≤ k + 1 := by
        obtain ⟨I', hI'ind, hI'card⟩ := exists_max_indepSet (G.induce (W' : Set V))
        let I_W : Finset W := insert ⟨v, hvW⟩ (I'.image (fun u => ⟨u.val, hW'_sub u.prop⟩))
        have hv_not : (⟨v, hvW⟩ : W) ∉ I'.image (fun u => ⟨u.val, hW'_sub u.prop⟩) := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro u _ heq
          have hv' : v ∈ W' := by
            have hval : u.val = v := congrArg Subtype.val heq
            rw [← hval]; exact u.prop
          exact (Finset.mem_filter.mp hv').2.1 rfl
        have hIW_card : I_W.card = indepNumNat (G.induce (W' : Set V)) + 1 := by
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective, hI'card]
          intro a b hab; exact Subtype.ext (Subtype.mk.inj hab)
        have hIW_ind : (G.induce (W : Set V)).IsIndepSet (I_W : Set W) := by
          intro a ha b hb hab hadj
          simp only [I_W, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at ha hb
          rcases ha with rfl | ⟨u₁, hu₁, rfl⟩ <;> rcases hb with rfl | ⟨u₂, hu₂, rfl⟩
          · exact hab rfl
          · exact (Finset.mem_filter.mp u₂.prop).2.2 hadj
          · exact (Finset.mem_filter.mp u₁.prop).2.2 hadj.symm
          · exact hI'ind hu₁ hu₂ (fun h => hab (Subtype.ext (by rw [h]))) hadj
        have hle : I_W.card ≤ indepNumNat (G.induce (W : Set V)) := hIW_ind.card_le_indepNum
        rw [hIW_card] at hle
        omega
      have hsW' : (s : ℝ) ≤ (⌈ρ ^ k * (W'.card : ℝ)⌉₊ : ℝ) := by
        have h1 : ρ ^ (k + 1) * (W.card : ℝ) ≤ ρ ^ k * (W'.card : ℝ) := by
          calc ρ ^ (k + 1) * (W.card : ℝ) = ρ ^ k * (ρ * (W.card : ℝ)) := by ring
            _ ≤ ρ ^ k * (W'.card : ℝ) := mul_le_mul_of_nonneg_left hvdeg (by positivity)
        have h2 : ⌈ρ ^ (k + 1) * (W.card : ℝ)⌉₊ ≤ ⌈ρ ^ k * (W'.card : ℝ)⌉₊ :=
          Nat.ceil_mono h1
        exact le_trans hsW (by exact_mod_cast h2)
      obtain ⟨T, hTW', hsT, hTna⟩ := ih W' hW'_ind hsW'
      exact ⟨T, hTW'.trans hW'_sub, hsT, hTna⟩
    · -- Every vertex in W has < ρ * |W| non-neighbors in W => nonAdjPairCount G W ≤ ρ * |W|^2 / 2!
      push Not at hex
      have hsW' : s ≤ W.card := by
        have hpow_le : ρ ^ (k + 1) ≤ 1 := pow_le_one₀ (le_of_lt hρ0) hρ1
        have h1 : ρ ^ (k + 1) * (W.card : ℝ) ≤ (W.card : ℝ) := by
          calc ρ ^ (k + 1) * (W.card : ℝ) ≤ 1 * (W.card : ℝ) :=
                mul_le_mul_of_nonneg_right hpow_le (by positivity)
            _ = (W.card : ℝ) := one_mul _
        have h2 : ⌈ρ ^ (k + 1) * (W.card : ℝ)⌉₊ ≤ W.card := Nat.ceil_le.mpr h1
        have h3 : (s : ℝ) ≤ (W.card : ℝ) := le_trans hsW (by exact_mod_cast h2)
        exact_mod_cast h3
      refine ⟨W, Finset.Subset.refl _, hsW', ?_⟩
      have h2 : (2 * nonAdjPairCount G W : ℝ) ≤ ρ * (W.card : ℝ) ^ 2 := by
        have hmul2 : (2 * nonAdjPairCount G W : ℕ) = ((W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card :=
          nonAdjPairCount_mul_two G W
        have hmul2r : (2 * nonAdjPairCount G W : ℝ) = (((W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card : ℝ) := by
          exact_mod_cast hmul2
        rw [hmul2r]
        have hsum_eq : ((W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card =
            ∑ v ∈ W, (W.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro u _
          by_cases h : v ≠ u ∧ ¬ G.Adj v u
          · rw [if_pos h, if_pos ⟨h.1.symm, h.2⟩]
          · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2⟩)]
        rw [hsum_eq, Nat.cast_sum]
        calc ∑ v ∈ W, ((W.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card : ℝ)
            ≤ ∑ _v ∈ W, (ρ * (W.card : ℝ)) :=
              Finset.sum_le_sum (fun v hv => le_of_lt (hex v hv))
          _ = ρ * (W.card : ℝ) ^ 2 := by simp; ring
      linarith

/-! ### 4. Dependent Random Choice (Lemma 3.2 of Fox–Lee–Sudakov) -/

/-- A length-4 path joining `u` and `v` whose 3 internal vertices `(y₁, x, y₂)` lie in `R`. -/
def IsLen4PathIn {V : Type*} (G : SimpleGraph V) (R : Finset V) (u v : V)
    (t : V × V × V) : Prop :=
  t.1 ∈ R ∧ t.2.1 ∈ R ∧ t.2.2 ∈ R ∧
  t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
  G.Adj u t.1 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 v

/-- Two 3-tuples of internal vertices are vertex-disjoint. -/
def TupleDisjoint {V : Type*} (t₁ t₂ : V × V × V) : Prop :=
  ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅

/-- Lemma 3.2 of Fox–Lee–Sudakov (Dependent Random Choice, finite double-counting proof):
If `d = edgeDensity G` and `d^2 * n ≥ 6400`, then there exists `U ⊆ univ` with
`d * n / 50 ≤ |U|` such that every pair of distinct vertices `u, v ∈ U` admits a family `F`
of pairwise vertex-disjoint length-4 paths through `univ \ U` with
`10⁻¹² * d⁵ * n ≤ |F|`. -/
lemma drc_lemma {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd2n : 6400 ≤ (edgeDensity G) ^ 2 * (Fintype.card V : ℝ)) :
    ∃ U : Finset V,
      edgeDensity G * (Fintype.card V : ℝ) / 50 ≤ (U.card : ℝ) ∧
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        ∃ F : Finset (V × V × V),
          (10 : ℝ) ^ (-(12 : ℤ)) * (edgeDensity G) ^ 5 * (Fintype.card V : ℝ) ≤ (F.card : ℝ) ∧
          (∀ t ∈ F, IsLen4PathIn G (Finset.univ \ U) u v t) ∧
          (∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → TupleDisjoint t₁ t₂) := by
  set n := Fintype.card V
  set d := edgeDensity G
  have hd_le1 : d ≤ 1 := by
    unfold d edgeDensity
    split_ifs with h
    · norm_num
    · have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
        have : 0 < n.choose 2 := Nat.choose_pos (by omega)
        exact_mod_cast this
      rw [div_le_one hch_pos]
      have hcard_le : G.edgeFinset.card ≤ n.choose 2 := by
        have h1 := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
        exact h1
      exact_mod_cast hcard_le
  have hd_nonneg : 0 ≤ d := by
    unfold d edgeDensity; split_ifs <;> positivity
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := le_antisymm (not_lt.mp h) hd_nonneg
    rw [hd0] at hd2n; norm_num at hd2n
  have hn_ge : 6400 ≤ n := by
    have hd2_le1 : d ^ 2 ≤ 1 := by nlinarith
    have : (6400 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: Max-cut bipartition V = V₁ ⊔ V₂ with e(V₁, V₂) ≥ e(G) / 2
  -- Use ordered crossing pairs directly: cutCount A = |{(a, b) ∈ A × (univ \ A) : G.Adj a b}|
  let cutCount (A : Finset V) : ℕ :=
    ((A ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2)).card
  have hex_cut : ∃ V₁ : Finset V, G.edgeFinset.card ≤ 2 * cutCount V₁ := by
    let ordAdj : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2)
    have hord_card : ordAdj.card = 2 * G.edgeFinset.card := by
      have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges G
      rw [← h1]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro v _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext u; simp [mem_neighborSet]
    have hsum : ∑ A ∈ (Finset.univ : Finset V).powerset, cutCount A =
        ordAdj.card * 2 ^ (n - 2) := by
      have h1 : ∑ A ∈ (Finset.univ : Finset V).powerset, cutCount A =
          ∑ p ∈ ordAdj, ((Finset.univ : Finset V).powerset.filter (fun A => p.1 ∈ A ∧ p.2 ∉ A)).card := by
        simp_rw [cutCount, Finset.card_eq_sum_ones, Finset.sum_filter]
        have hrew : ∀ A ∈ (Finset.univ : Finset V).powerset,
            ∑ p ∈ A ×ˢ (Finset.univ \ A), (if G.Adj p.1 p.2 then 1 else 0) =
            ∑ p ∈ ordAdj, (if p.1 ∈ A ∧ p.2 ∉ A then 1 else 0) := by
          intro A _
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          congr 1; ext ⟨a, b⟩
          simp only [ordAdj, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          tauto
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      rw [h1]
      have hfib : ∀ p ∈ ordAdj,
          ((Finset.univ : Finset V).powerset.filter (fun A => p.1 ∈ A ∧ p.2 ∉ A)).card = 2 ^ (n - 2) := by
        intro ⟨a, b⟩ hp
        have hab : a ≠ b := G.ne_of_adj (Finset.mem_filter.mp hp).2
        have hbij : ((Finset.univ : Finset V).powerset.filter (fun A => a ∈ A ∧ b ∉ A)).card =
            (((Finset.univ : Finset V) \ {a, b}).powerset).card := by
          apply Finset.card_bij (fun A _ => A.erase a)
          · intro A hA
            simp only [Finset.mem_filter] at hA
            rw [Finset.mem_powerset]
            intro x hx
            have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
            have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
            have hxb : x ≠ b := fun h => hA.2.2 (h ▸ hxA)
            simp [hxa, hxb]
          · intro A₁ hA₁ A₂ hA₂ heq
            simp only [Finset.mem_filter] at hA₁ hA₂
            rw [← Finset.insert_erase hA₁.2.1, ← Finset.insert_erase hA₂.2.1, heq]
          · intro R hR
            rw [Finset.mem_powerset] at hR
            have haR : a ∉ R := fun h => by have := hR h; simp at this
            have hbR : b ∉ R := fun h => by have := hR h; simp at this
            refine ⟨insert a R, ?_, Finset.erase_insert haR⟩
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
            exact ⟨Finset.mem_insert_self a R, fun h => by
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact hab h1.symm
              · exact hbR h2⟩
        rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Finset.card_pair hab]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    obtain ⟨V₁, _, hV₁max⟩ := ((Finset.univ : Finset V).powerset).exists_max_image
      cutCount ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hle : 2 * G.edgeFinset.card * 2 ^ (n - 2) ≤ 2 ^ n * cutCount V₁ := by
      calc 2 * G.edgeFinset.card * 2 ^ (n - 2)
          = ∑ A ∈ (Finset.univ : Finset V).powerset, cutCount A := by rw [hsum, hord_card]
        _ ≤ ∑ _A ∈ (Finset.univ : Finset V).powerset, cutCount V₁ :=
            Finset.sum_le_sum (fun A hA => hV₁max A hA)
        _ = 2 ^ n * cutCount V₁ := by simp [n]
    have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [h2n] at hle
    have hpos : 0 < 2 ^ (n - 2) := pow_pos (by norm_num) _
    have hle' : 2 * G.edgeFinset.card ≤ 4 * cutCount V₁ :=
      Nat.le_of_mul_le_mul_right (by linarith) hpos
    exact ⟨V₁, by omega⟩
  obtain ⟨V₁, hV₁cut⟩ := hex_cut
  set V₂ : Finset V := Finset.univ \ V₁
  set eB := cutCount V₁
  have heB_sum : ∑ v₀ ∈ V₂, (V₁.filter (G.Adj v₀)).card = eB := by
    simp only [eB, cutCount, V₂]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro v₀ _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : G.Adj u v₀
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have heB_lb : d * (n : ℝ) ^ 2 / 5 ≤ (eB : ℝ) := by
    have hed : (G.edgeFinset.card : ℝ) = d * (n.choose 2 : ℝ) := by
      unfold d edgeDensity
      rw [if_neg (by omega : ¬ n ≤ 1)]
      have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
        have : 0 < n.choose 2 := Nat.choose_pos (by omega); exact_mod_cast this
      exact (div_mul_cancel₀ _ (ne_of_gt hch_pos)).symm
    have hch : (n : ℝ) ^ 2 * 2 / 5 ≤ (n.choose 2 : ℝ) := by
      have h2 : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self n with ⟨k, hk⟩; omega
      have h2r : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [← hsub]; exact_mod_cast h2
      have hnr : (6400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      nlinarith
    have hcut_r : (G.edgeFinset.card : ℝ) ≤ 2 * (eB : ℝ) := by exact_mod_cast hV₁cut
    nlinarith
  have hV₂_pos : 0 < V₂.card := by
    by_contra h
    have h0 : V₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0, Finset.sum_empty] at heB_sum
    have : (0 : ℝ) < (eB : ℝ) := by nlinarith
    rw [← heB_sum] at this; norm_num at this
  -- Step 2: Dependent Random Choice over v₀ ∈ V₂
  -- Define X(v₀) = N(v₀) ∩ V₁ and bad pairs b(v₀) = ordered pairs (u, w) in X(v₀) with u ≠ w and
  -- |N(u) ∩ N(w) ∩ V₂| ≤ d^2 * n / 3200
  let Xv (v₀ : V) : Finset V := V₁.filter (G.Adj v₀)
  let IsBadPair (u w : V) : Prop :=
    u ≠ w ∧ ((V₂.filter (fun z => G.Adj u z ∧ G.Adj w z)).card : ℝ) ≤ d ^ 2 * (n : ℝ) / 3200
  let bv (v₀ : V) : ℕ :=
    ((Xv v₀ ×ˢ Xv v₀).filter (fun p => IsBadPair p.1 p.2)).card
  -- Sum of |Xv v₀|^2 over v₀ ∈ V₂: by Cauchy-Schwarz, |V₂| * ∑ |Xv|^2 ≥ (∑ |Xv|)^2 = eB^2
  have hCS : (eB : ℝ) ^ 2 ≤ (V₂.card : ℝ) * ∑ v₀ ∈ V₂, ((Xv v₀).card : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq V₂ (fun v₀ => ((Xv v₀).card : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    have hsum_r : ∑ v₀ ∈ V₂, ((Xv v₀).card : ℝ) = (eB : ℝ) := by exact_mod_cast heB_sum
    rw [hsum_r, mul_comm] at h
    exact h
  -- Sum of bv v₀ over v₀ ∈ V₂: ≤ |V₁|^2 * (d^2 * n / 3200) ≤ d^2 * n^3 / 3200
  have hsum_b : ∑ v₀ ∈ V₂, (bv v₀ : ℝ) ≤ d ^ 2 * (n : ℝ) ^ 3 / 3200 := by
    have hnat : ∑ v₀ ∈ V₂, bv v₀ =
        ∑ p ∈ (V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2),
          (V₂.filter (fun v₀ => G.Adj p.1 v₀ ∧ G.Adj p.2 v₀)).card := by
      have hrewrite : ∀ v₀ ∈ V₂,
          bv v₀ =
          ∑ p ∈ V₁ ×ˢ V₁, (if IsBadPair p.1 p.2 ∧ G.Adj p.1 v₀ ∧ G.Adj p.2 v₀ then 1 else 0) := by
        intro v₀ _
        rw [show bv v₀ = ∑ p ∈ Xv v₀ ×ˢ Xv v₀, (if IsBadPair p.1 p.2 then 1 else 0) by
          dsimp only [bv]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Xv, SimpleGraph.adj_comm]
        tauto
      calc ∑ v₀ ∈ V₂, bv v₀
          = ∑ v₀ ∈ V₂, ∑ p ∈ V₁ ×ˢ V₁,
              (if IsBadPair p.1 p.2 ∧ G.Adj p.1 v₀ ∧ G.Adj p.2 v₀ then 1 else 0) :=
            Finset.sum_congr rfl hrewrite
        _ = ∑ p ∈ V₁ ×ˢ V₁, ∑ v₀ ∈ V₂,
              (if IsBadPair p.1 p.2 ∧ G.Adj p.1 v₀ ∧ G.Adj p.2 v₀ then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ p ∈ (V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2),
              ∑ v₀ ∈ V₂, (if G.Adj p.1 v₀ ∧ G.Adj p.2 v₀ then 1 else 0) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro p _
            by_cases h : IsBadPair p.1 p.2
            · simp [h]
            · simp [h]
        _ = ∑ p ∈ (V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2),
              (V₂.filter (fun v₀ => G.Adj p.1 v₀ ∧ G.Adj p.2 v₀)).card := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Nat.cast_sum, hnat, Nat.cast_sum]
    calc ∑ p ∈ (V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2),
          ((V₂.filter (fun v₀ => G.Adj p.1 v₀ ∧ G.Adj p.2 v₀)).card : ℝ)
        ≤ ∑ _p ∈ (V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2), (d ^ 2 * (n : ℝ) / 3200) := by
          apply Finset.sum_le_sum
          intro p hp
          exact (Finset.mem_filter.mp hp).2.2
      _ = (((V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2)).card : ℝ) * (d ^ 2 * (n : ℝ) / 3200) := by
          simp
      _ ≤ ((n : ℝ) ^ 2) * (d ^ 2 * (n : ℝ) / 3200) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : ((V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2)).card ≤ n ^ 2 := by
            calc ((V₁ ×ˢ V₁).filter (fun p => IsBadPair p.1 p.2)).card
                ≤ (V₁ ×ˢ V₁).card := Finset.card_filter_le _ _
              _ = V₁.card * V₁.card := Finset.card_product _ _
              _ ≤ n * n := Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
              _ = n ^ 2 := by ring
          exact_mod_cast hcard
      _ = d ^ 2 * (n : ℝ) ^ 3 / 3200 := by ring
  -- Combine: ∑ v₀ ∈ V₂, (|Xv v₀|^2 - 40 * bv v₀) ≥ (d^2 * n^2 / 100) * |V₂|
  have hV₂_le : (V₂.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ V₂
  have hV₂_pos_r : (0 : ℝ) < (V₂.card : ℝ) := by exact_mod_cast hV₂_pos
  have hcomb_sum : (d * (n : ℝ) / 10) ^ 2 * (V₂.card : ℝ) ≤
      ∑ v₀ ∈ V₂, (((Xv v₀).card : ℝ) ^ 2 - 40 * (bv v₀ : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : d ^ 2 * (n : ℝ) ^ 4 / 25 ≤ (V₂.card : ℝ) * ∑ v₀ ∈ V₂, ((Xv v₀).card : ℝ) ^ 2 := by
      have : d ^ 2 * (n : ℝ) ^ 4 / 25 = (d * (n : ℝ) ^ 2 / 5) ^ 2 := by ring
      rw [this]
      exact le_trans (pow_le_pow_left₀ (by positivity) heB_lb 2) hCS
    have h2 : (V₂.card : ℝ) * (40 * ∑ v₀ ∈ V₂, (bv v₀ : ℝ)) ≤ d ^ 2 * (n : ℝ) ^ 4 / 80 := by
      have hsum_nn : 0 ≤ 40 * ∑ v₀ ∈ V₂, (bv v₀ : ℝ) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by positivity))
      calc (V₂.card : ℝ) * (40 * ∑ v₀ ∈ V₂, (bv v₀ : ℝ))
          ≤ (n : ℝ) * (40 * (d ^ 2 * (n : ℝ) ^ 3 / 3200)) :=
            mul_le_mul hV₂_le (mul_le_mul_of_nonneg_left hsum_b (by norm_num)) hsum_nn (by positivity)
        _ = d ^ 2 * (n : ℝ) ^ 4 / 80 := by ring
    have h3 : (V₂.card : ℝ) * ((d * (n : ℝ) / 10) ^ 2 * (V₂.card : ℝ)) ≤ d ^ 2 * (n : ℝ) ^ 4 / 100 := by
      have : (V₂.card : ℝ) * ((d * (n : ℝ) / 10) ^ 2 * (V₂.card : ℝ)) =
          (d ^ 2 * (n : ℝ) ^ 2 / 100) * (V₂.card : ℝ) ^ 2 := by ring
      rw [this]
      have hsq : (V₂.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hV₂_le 2
      have hnn : 0 ≤ d ^ 2 * (n : ℝ) ^ 2 / 100 := by positivity
      have := mul_le_mul_of_nonneg_left hsq hnn
      linarith only [this]
    have hmul : (V₂.card : ℝ) * ((d * (n : ℝ) / 10) ^ 2 * (V₂.card : ℝ)) ≤
        (V₂.card : ℝ) * (∑ v₀ ∈ V₂, ((Xv v₀).card : ℝ) ^ 2 - 40 * ∑ v₀ ∈ V₂, (bv v₀ : ℝ)) := by
      have hnn : 0 ≤ d ^ 2 * (n : ℝ) ^ 4 := by positivity
      rw [mul_sub]; linarith only [h1, h2, h3, hnn]
    exact le_of_mul_le_mul_left hmul hV₂_pos_r
  -- Pick v₀ ∈ V₂ maximizing |Xv v₀|^2 - 40 * bv v₀
  obtain ⟨v₀, hv₀V₂, hv₀max⟩ := V₂.exists_max_image
    (fun v => ((Xv v).card : ℝ) ^ 2 - 40 * (bv v : ℝ)) (Finset.card_pos.mp hV₂_pos)
  have hv₀_ge : (d * (n : ℝ) / 10) ^ 2 ≤ ((Xv v₀).card : ℝ) ^ 2 - 40 * (bv v₀ : ℝ) := by
    have hle : ∑ v ∈ V₂, (((Xv v).card : ℝ) ^ 2 - 40 * (bv v : ℝ)) ≤
        (V₂.card : ℝ) * (((Xv v₀).card : ℝ) ^ 2 - 40 * (bv v₀ : ℝ)) := by
      calc ∑ v ∈ V₂, (((Xv v).card : ℝ) ^ 2 - 40 * (bv v : ℝ))
          ≤ ∑ _v ∈ V₂, (((Xv v₀).card : ℝ) ^ 2 - 40 * (bv v₀ : ℝ)) :=
            Finset.sum_le_sum (fun v hv => hv₀max v hv)
        _ = (V₂.card : ℝ) * (((Xv v₀).card : ℝ) ^ 2 - 40 * (bv v₀ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_right (by linarith only [hcomb_sum, hle]) hV₂_pos_r
  set X : Finset V := Xv v₀
  have hX_lb : d * (n : ℝ) / 10 ≤ (X.card : ℝ) := by
    have h1 : (d * (n : ℝ) / 10) ^ 2 ≤ (X.card : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ 40 * (bv v₀ : ℝ) := by positivity
      linarith only [hv₀_ge, this]
    nlinarith only [h1, hd_nonneg, hn_pos, Nat.cast_nonneg (α := ℝ) X.card]
  have hb_ub : 40 * (bv v₀ : ℝ) ≤ (X.card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (d * (n : ℝ) / 10) ^ 2 := by positivity
    linarith only [hv₀_ge, this]
  -- Step 3: Remove bad vertices in X (those forming ≥ |X|/4 bad pairs in X)
  let badDeg (u : V) : ℕ := (X.filter (fun w => IsBadPair u w)).card
  let BadV : Finset V := X.filter (fun u => (X.card : ℝ) / 4 ≤ (badDeg u : ℝ))
  let GoodV : Finset V := X \ BadV
  have hbv_eq : ∑ u ∈ X, badDeg u = bv v₀ := by
    simp only [bv, badDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact (Finset.sum_product X X (fun p => if IsBadPair p.1 p.2 then 1 else 0)).symm
  have hBad_ub : (BadV.card : ℝ) ≤ (X.card : ℝ) / 10 := by
    have h1 : (BadV.card : ℝ) * ((X.card : ℝ) / 4) ≤ (bv v₀ : ℝ) := by
      calc (BadV.card : ℝ) * ((X.card : ℝ) / 4)
          = ∑ _u ∈ BadV, ((X.card : ℝ) / 4) := by simp
        _ ≤ ∑ u ∈ BadV, (badDeg u : ℝ) :=
            Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
        _ ≤ ∑ u ∈ X, (badDeg u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (bv v₀ : ℝ) := by exact_mod_cast hbv_eq
    have hXpos : (0 : ℝ) < (X.card : ℝ) := by nlinarith
    nlinarith
  have hGood_lb : 9 * (X.card : ℝ) / 10 ≤ (GoodV.card : ℝ) := by
    have hcard : GoodV.card + BadV.card = X.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hcard_r : (GoodV.card : ℝ) + (BadV.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hcard
    linarith
  -- Choose U ⊆ GoodV of size u_sz = X.card / 5 (note d*n ≥ d^2*n ≥ 6400 => X.card ≥ 640!)
  have hX_ge : 640 ≤ X.card := by
    have hdn : 6400 ≤ d * (n : ℝ) := by nlinarith
    have : (640 : ℝ) ≤ (X.card : ℝ) := by linarith
    exact_mod_cast this
  set u_sz := (X.card + 4) / 5
  have hu_le_good : u_sz ≤ GoodV.card := by
    have : (u_sz : ℝ) ≤ 9 * (X.card : ℝ) / 10 := by
      have h : 5 * u_sz ≤ X.card + 4 := Nat.mul_div_le (X.card + 4) 5
      have hr : 5 * (u_sz : ℝ) ≤ (X.card : ℝ) + 4 := by exact_mod_cast h
      have hXr : (640 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX_ge
      linarith
    have h2 : (u_sz : ℝ) ≤ (GoodV.card : ℝ) := le_trans this hGood_lb
    exact_mod_cast h2
  obtain ⟨U, hU_good, hU_card⟩ := Finset.exists_subset_card_eq hu_le_good
  have hU_subX : U ⊆ X := hU_good.trans Finset.sdiff_subset
  have hU_subV₁ : U ⊆ V₁ := hU_subX.trans (Finset.filter_subset _ _)
  refine ⟨U, ?_, ?_⟩
  · rw [hU_card]
    have h : X.card ≤ 5 * u_sz := by dsimp only [u_sz]; omega
    have hr : (X.card : ℝ) ≤ 5 * (u_sz : ℝ) := by exact_mod_cast h
    linarith only [hX_lb, hr]
  · -- For every distinct u, v ∈ U, build ≥ 10⁻¹² d⁵ n disjoint length-4 paths through univ \ U
    intro u huU v hvU huv
    -- Middle vertices M ⊆ X \ U that form a GOOD pair with both u and v
    let M : Finset V := (X \ U).filter (fun x => ¬ IsBadPair u x ∧ ¬ IsBadPair v x)
    have hM_lb : 3 * (X.card : ℝ) / 10 - 2 ≤ (M.card : ℝ) := by
      -- Every x ∈ X \ U not in M is either in bad(u) or in bad(v)
      have hbad_u : (badDeg u : ℝ) < (X.card : ℝ) / 4 := by
        have hu_not_bad : u ∉ BadV := (Finset.mem_sdiff.mp (hU_good huU)).2
        simp only [BadV, Finset.mem_filter, not_and, not_le] at hu_not_bad
        exact hu_not_bad (hU_subX huU)
      have hbad_v : (badDeg v : ℝ) < (X.card : ℝ) / 4 := by
        have hv_not_bad : v ∉ BadV := (Finset.mem_sdiff.mp (hU_good hvU)).2
        simp only [BadV, Finset.mem_filter, not_and, not_le] at hv_not_bad
        exact hv_not_bad (hU_subX hvU)
      have hcov : X \ U ⊆ M ∪ (X.filter (fun w => IsBadPair u w)) ∪ (X.filter (fun w => IsBadPair v w)) := by
        intro x hx
        by_cases h1 : IsBadPair u x
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h1⟩))
        · by_cases h2 : IsBadPair v x
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h2⟩))
      have hle := Finset.card_le_card hcov
      have hle2 := le_trans hle (Finset.card_union_le _ _)
      have hle3 : (X \ U).card ≤ M.card + badDeg u + badDeg v := by
        have h1 := Finset.card_union_le M (X.filter (fun w => IsBadPair u w))
        dsimp only [badDeg]
        omega
      have hsdiff : (X \ U).card + U.card = X.card := Finset.card_sdiff_add_card_eq_card hU_subX
      have hU_le : (U.card : ℝ) ≤ (X.card : ℝ) / 5 + 1 := by
        rw [hU_card]
        have h : 5 * u_sz ≤ X.card + 4 := Nat.mul_div_le (X.card + 4) 5
        have hr : 5 * (u_sz : ℝ) ≤ (X.card : ℝ) + 4 := by exact_mod_cast h
        linarith
      have hle3_r : ((X \ U).card : ℝ) ≤ (M.card : ℝ) + (badDeg u : ℝ) + (badDeg v : ℝ) := by exact_mod_cast hle3
      have hsdiff_r : ((X \ U).card : ℝ) + (U.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hsdiff
      linarith
    -- Build the set T of ALL valid length-4 internal triples (y₁, x, y₂) with x ∈ M, y₁ ∈ N(u)∩N(x)∩V₂, y₂ ∈ N(x)∩N(v)∩V₂, y₁ ≠ y₂
    let T : Finset (V × V × V) :=
      ((V₂ ×ˢ (M ×ˢ V₂)).filter (fun t =>
        t.1 ≠ t.2.2 ∧ G.Adj u t.1 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 v))
    have hT_valid : ∀ t ∈ T, IsLen4PathIn G (Finset.univ \ U) u v t := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product] at ht
      rcases ht with ⟨⟨hy1V₂, hxM, hy2V₂⟩, hne12, ha1, ha2, ha3, ha4⟩
      have hxX : t.2.1 ∈ X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxM).1).1
      have hx_notU : t.2.1 ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxM).1).2
      have hxV₁ : t.2.1 ∈ V₁ := (Finset.mem_filter.mp hxX).1
      have hy1_notV₁ : t.1 ∉ V₁ := (Finset.mem_sdiff.mp hy1V₂).2
      have hy2_notV₁ : t.2.2 ∉ V₁ := (Finset.mem_sdiff.mp hy2V₂).2
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hy1_notV₁ (hU_subV₁ h)⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_notU⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hy2_notV₁ (hU_subV₁ h)⟩,
        fun h => hy1_notV₁ (h ▸ hxV₁),
        fun h => hy2_notV₁ (h ▸ hxV₁),
        hne12, ha1, ha2, ha3, ha4⟩
    -- Lower bound |T|: for each x ∈ M, ≥ (d^2 n / 3200) * (d^2 n / 3200 - 1) pairs (y₁, y₂)
    have hT_card : (10 : ℝ) ^ (-(11 : ℤ)) * d ^ 5 * (n : ℝ) ^ 3 ≤ (T.card : ℝ) := by
      have hsumT : T.card = ∑ x ∈ M,
          ((V₂.filter (fun y₁ => G.Adj u y₁ ∧ G.Adj x y₁) ×ˢ
            V₂.filter (fun y₂ => G.Adj x y₂ ∧ G.Adj v y₂)).filter (fun p => p.1 ≠ p.2)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        -- Group by x ∈ M
        calc ∑ y₁ ∈ V₂, ∑ p ∈ M ×ˢ V₂,
              (if y₁ ≠ p.2 ∧ G.Adj u y₁ ∧ G.Adj y₁ p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v then 1 else 0)
            = ∑ y₁ ∈ V₂, ∑ x ∈ M, ∑ y₂ ∈ V₂,
                (if y₁ ≠ y₂ ∧ G.Adj u y₁ ∧ G.Adj y₁ x ∧ G.Adj x y₂ ∧ G.Adj y₂ v then 1 else 0) := by
              apply Finset.sum_congr rfl; intro y₁ _; exact Finset.sum_product _ _ _
          _ = ∑ x ∈ M, ∑ y₁ ∈ V₂, ∑ y₂ ∈ V₂,
                (if y₁ ≠ y₂ ∧ G.Adj u y₁ ∧ G.Adj y₁ x ∧ G.Adj x y₂ ∧ G.Adj y₂ v then 1 else 0) :=
              Finset.sum_comm
          _ = ∑ x ∈ M, ((V₂.filter (fun y₁ => G.Adj u y₁ ∧ G.Adj x y₁) ×ˢ
                V₂.filter (fun y₂ => G.Adj x y₂ ∧ G.Adj v y₂)).filter (fun p => p.1 ≠ p.2)).card := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro y₁ _
              by_cases h1 : G.Adj u y₁ ∧ G.Adj x y₁
              · rw [if_pos h1, Finset.sum_filter]
                apply Finset.sum_congr rfl; intro y₂ _
                by_cases h2 : G.Adj x y₂ ∧ G.Adj v y₂ <;> by_cases h3 : y₁ ≠ y₂
                · simp [h1, h2, h3, h1.2.symm, h2.2.symm]
                · simp [h1, h2, h3]
                · simp [h1, h2, h3, SimpleGraph.adj_comm]
                · simp [h1, h2, h3]
              · rw [if_neg h1]
                apply Finset.sum_eq_zero; intro y₂ _
                rw [if_neg]
                intro h
                exact h1 ⟨h.2.1, h.2.2.1.symm⟩
      have hterm : ∀ x ∈ M, (d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 3200 - 1) ≤
          (((V₂.filter (fun y₁ => G.Adj u y₁ ∧ G.Adj x y₁) ×ˢ
             V₂.filter (fun y₂ => G.Adj x y₂ ∧ G.Adj v y₂)).filter (fun p => p.1 ≠ p.2)).card : ℝ) := by
        intro x hxM
        have hx_notU : x ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxM).1).2
        have hux : u ≠ x := fun h => hx_notU (h ▸ huU)
        have hvx : v ≠ x := fun h => hx_notU (h ▸ hvU)
        have hgood_u : ¬ IsBadPair u x := (Finset.mem_filter.mp hxM).2.1
        have hgood_v : ¬ IsBadPair v x := (Finset.mem_filter.mp hxM).2.2
        have hA : d ^ 2 * (n : ℝ) / 3200 < ((V₂.filter (fun y₁ => G.Adj u y₁ ∧ G.Adj x y₁)).card : ℝ) := by
          unfold IsBadPair at hgood_u; push Not at hgood_u; exact hgood_u hux
        have hB : d ^ 2 * (n : ℝ) / 3200 < ((V₂.filter (fun y₂ => G.Adj x y₂ ∧ G.Adj v y₂)).card : ℝ) := by
          unfold IsBadPair at hgood_v; push Not at hgood_v
          have h := hgood_v hvx
          have heq : V₂.filter (fun y₂ => G.Adj x y₂ ∧ G.Adj v y₂) =
              V₂.filter (fun y₂ => G.Adj v y₂ ∧ G.Adj x y₂) := by
            ext z; simp [and_comm]
          rwa [heq]
        set A := V₂.filter (fun y₁ => G.Adj u y₁ ∧ G.Adj x y₁)
        set B := V₂.filter (fun y₂ => G.Adj x y₂ ∧ G.Adj v y₂)
        -- |(A × B).filter (p.1 ≠ p.2)| ≥ |A| * |B| - |A| = |A| * (|B| - 1)
        have hdiag : A.card * (B.card - 1) ≤ ((A ×ˢ B).filter (fun p => p.1 ≠ p.2)).card := by
          have hsum_a : ((A ×ˢ B).filter (fun p => p.1 ≠ p.2)).card =
              ∑ a ∈ A, (B.erase a).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext b
            simp only [Finset.mem_erase, Finset.mem_filter]
            tauto
          rw [hsum_a]
          calc A.card * (B.card - 1) = ∑ _a ∈ A, (B.card - 1) := by simp
            _ ≤ ∑ a ∈ A, (B.erase a).card := Finset.sum_le_sum (fun a _ => Finset.pred_card_le_card_erase)
        have hB1 : 1 ≤ B.card := by
          have : (1 : ℝ) < (B.card : ℝ) := by linarith
          exact_mod_cast le_of_lt this
        have hdiag_r : (A.card : ℝ) * ((B.card : ℝ) - 1) ≤
            (((A ×ˢ B).filter (fun p => p.1 ≠ p.2)).card : ℝ) := by
          have hsub : ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - 1 := by
            rw [Nat.cast_sub hB1]; simp
          rw [← hsub]; exact_mod_cast hdiag
        have hprod : (d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 3200 - 1) ≤
            (A.card : ℝ) * ((B.card : ℝ) - 1) :=
          mul_le_mul (le_of_lt hA) (by linarith) (by linarith) (by positivity)
        exact le_trans hprod hdiag_r
      rw [hsumT, Nat.cast_sum]
      calc (10 : ℝ) ^ (-(11 : ℤ)) * d ^ 5 * (n : ℝ) ^ 3
          ≤ (M.card : ℝ) * ((d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 3200 - 1)) := by
            have hM1 : d * (n : ℝ) / 50 ≤ (M.card : ℝ) := by
              have hd2_le : d ^ 2 ≤ d := by nlinarith only [hd_le1, hd_nonneg]
              have hdn : 6400 ≤ d * (n : ℝ) := by nlinarith only [hd2n, hd2_le, hn_pos]
              linarith only [hM_lb, hX_lb, hdn]
            have hd2_1 : d ^ 2 * (n : ℝ) / 6400 ≤ d ^ 2 * (n : ℝ) / 3200 - 1 := by linarith only [hd2n]
            have hstep : (d * (n : ℝ) / 50) * ((d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 6400)) ≤
                (M.card : ℝ) * ((d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 3200 - 1)) := by
              apply mul_le_mul hM1
              · exact mul_le_mul_of_nonneg_left hd2_1 (by positivity)
              · positivity
              · positivity
            have hnum : (10 : ℝ) ^ (-(11 : ℤ)) * d ^ 5 * (n : ℝ) ^ 3 ≤
                (d * (n : ℝ) / 50) * ((d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 6400)) := by
              have hnn : (0 : ℝ) ≤ d ^ 5 * (n : ℝ) ^ 3 := by positivity
              have hc : (10 : ℝ) ^ (-(11 : ℤ)) ≤ 1 / (50 * 3200 * 6400 : ℝ) := by norm_num
              have heq : (d * (n : ℝ) / 50) * ((d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 6400)) =
                  (1 / (50 * 3200 * 6400 : ℝ)) * (d ^ 5 * (n : ℝ) ^ 3) := by ring
              rw [heq, mul_assoc]
              exact mul_le_mul_of_nonneg_right hc hnn
            exact le_trans hnum hstep
        _ = ∑ _x ∈ M, ((d ^ 2 * (n : ℝ) / 3200) * (d ^ 2 * (n : ℝ) / 3200 - 1)) := by simp
        _ ≤ _ := Finset.sum_le_sum hterm
    -- Step 4: Greedily pick a maximal pairwise TupleDisjoint subfamily F ⊆ T!
    -- Each t ∈ F intersects at most 9 * n^2 tuples in T, so |T| ≤ 9 * n^2 * |F|!
    let validFams : Finset (Finset (V × V × V)) :=
      T.powerset.filter (fun F => ∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → TupleDisjoint t₁ t₂)
    have hvf_ne : validFams.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    obtain ⟨F, hFmem, hFmax⟩ := validFams.exists_max_image Finset.card hvf_ne
    have hFT : F ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hFmem).1
    have hFdisj : ∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → TupleDisjoint t₁ t₂ := (Finset.mem_filter.mp hFmem).2
    -- Every t ∈ T must share a vertex with some t' ∈ F (by maximality of F)
    have hcovT : T ⊆ F.biUnion (fun t' => T.filter (fun t => ¬ TupleDisjoint t t')) := by
      intro t htT
      by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and, not_not] at hnot
      have ht_notF : t ∉ F := by
        intro htF
        have hdis := hnot t htF htT
        unfold TupleDisjoint at hdis
        have : t.1 ∈ ({t.1, t.2.1, t.2.2} : Finset V) ∩ {t.1, t.2.1, t.2.2} := by simp
        rw [hdis] at this; exact Finset.notMem_empty _ this
      have hins : insert t F ∈ validFams := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset htT hFT), ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haF <;> rcases Finset.mem_insert.mp hb with rfl | hbF
        · exact False.elim (hab rfl)
        · exact hnot b hbF htT
        · have h := hnot a haF htT
          unfold TupleDisjoint at h ⊢
          rwa [Finset.inter_comm]
        · exact hFdisj a haF b hbF hab
      have hle := hFmax (insert t F) hins
      rw [Finset.card_insert_of_notMem ht_notF] at hle
      omega
    -- For each fixed t' ∈ F, at most 9 * n^2 tuples t ∈ T satisfy ¬ TupleDisjoint t t'
    have hhit_ub : ∀ t' ∈ F, (T.filter (fun t => ¬ TupleDisjoint t t')).card ≤ 9 * n ^ 2 := by
      intro t' _
      let S' : Finset V := {t'.1, t'.2.1, t'.2.2}
      have hS'_le : S'.card ≤ 3 := by
        calc S'.card ≤ ({t'.2.1, t'.2.2} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({t'.2.2} : Finset V).card + 1 + 1 := by
            have := Finset.card_insert_le t'.2.1 ({t'.2.2} : Finset V); omega
          _ = 3 := by simp
      let U1 : Finset (V × V × V) := S' ×ˢ (Finset.univ ×ˢ Finset.univ)
      let U2 : Finset (V × V × V) := Finset.univ ×ˢ (S' ×ˢ Finset.univ)
      let U3 : Finset (V × V × V) := Finset.univ ×ˢ (Finset.univ ×ˢ S')
      have hsub : T.filter (fun t => ¬ TupleDisjoint t t') ⊆ U1 ∪ U2 ∪ U3 := by
        intro t ht
        have hnd := (Finset.mem_filter.mp ht).2
        unfold TupleDisjoint at hnd
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hnd
        rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U1, S', hz2]))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [U2, S', hz2]))
        · exact Finset.mem_union_right _ (by simp [U3, S', hz2])
      have hcard_le : (U1 ∪ U2 ∪ U3).card ≤ U1.card + U2.card + U3.card := by
        have h1 := Finset.card_union_le (U1 ∪ U2) U3
        have h2 := Finset.card_union_le U1 U2
        omega
      have hU1 : U1.card ≤ 3 * n ^ 2 := by
        calc U1.card = S'.card * (n * n) := by simp [U1, n]
          _ ≤ 3 * (n * n) := Nat.mul_le_mul_right _ hS'_le
          _ = 3 * n ^ 2 := by ring
      have hU2 : U2.card ≤ 3 * n ^ 2 := by
        calc U2.card = n * (S'.card * n) := by simp [U2, n]
          _ = S'.card * (n * n) := by ring
          _ ≤ 3 * (n * n) := Nat.mul_le_mul_right _ hS'_le
          _ = 3 * n ^ 2 := by ring
      have hU3 : U3.card ≤ 3 * n ^ 2 := by
        calc U3.card = n * (n * S'.card) := by simp [U3, n]
          _ = S'.card * (n * n) := by ring
          _ ≤ 3 * (n * n) := Nat.mul_le_mul_right _ hS'_le
          _ = 3 * n ^ 2 := by ring
      calc (T.filter (fun t => ¬ TupleDisjoint t t')).card
          ≤ (U1 ∪ U2 ∪ U3).card := Finset.card_le_card hsub
        _ ≤ U1.card + U2.card + U3.card := hcard_le
        _ ≤ 9 * n ^ 2 := by omega
    have hT_le_F : T.card ≤ 9 * n ^ 2 * F.card := by
      calc T.card ≤ (F.biUnion (fun t' => T.filter (fun t => ¬ TupleDisjoint t t'))).card :=
            Finset.card_le_card hcovT
        _ ≤ ∑ t' ∈ F, (T.filter (fun t => ¬ TupleDisjoint t t')).card := Finset.card_biUnion_le
        _ ≤ ∑ _t' ∈ F, (9 * n ^ 2) := Finset.sum_le_sum hhit_ub
        _ = 9 * n ^ 2 * F.card := by simp [mul_comm]
    refine ⟨F, ?_, fun t ht => hT_valid t (hFT ht), hFdisj⟩
    have hT_le_Fr : (T.card : ℝ) ≤ 9 * (n : ℝ) ^ 2 * (F.card : ℝ) := by exact_mod_cast hT_le_F
    have h1 : (10 : ℝ) ^ (-(12 : ℤ)) * d ^ 5 * (n : ℝ) * (9 * (n : ℝ) ^ 2) ≤
        (10 : ℝ) ^ (-(11 : ℤ)) * d ^ 5 * (n : ℝ) ^ 3 := by
      have hnn : (0 : ℝ) ≤ d ^ 5 * (n : ℝ) ^ 3 := by positivity
      have hc : (10 : ℝ) ^ (-(12 : ℤ)) * 9 ≤ (10 : ℝ) ^ (-(11 : ℤ)) := by norm_num
      have heq1 : (10 : ℝ) ^ (-(12 : ℤ)) * d ^ 5 * (n : ℝ) * (9 * (n : ℝ) ^ 2) =
          ((10 : ℝ) ^ (-(12 : ℤ)) * 9) * (d ^ 5 * (n : ℝ) ^ 3) := by ring
      have heq2 : (10 : ℝ) ^ (-(11 : ℤ)) * d ^ 5 * (n : ℝ) ^ 3 =
          (10 : ℝ) ^ (-(11 : ℤ)) * (d ^ 5 * (n : ℝ) ^ 3) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hc hnn
    have h2 : (10 : ℝ) ^ (-(12 : ℤ)) * d ^ 5 * (n : ℝ) * (9 * (n : ℝ) ^ 2) ≤
        (F.card : ℝ) * (9 * (n : ℝ) ^ 2) := by
      have hT_le_Fr' : (T.card : ℝ) ≤ (F.card : ℝ) * (9 * (n : ℝ) ^ 2) := by
        linarith only [hT_le_Fr]
      linarith only [h1, hT_card, hT_le_Fr']
    exact le_of_mul_le_mul_right h2 (by positivity)

/-! ### 5. Greedy Routing of Missing Edges to Build a Clique Subdivision -/

/-- If `S ⊆ U` has `M = nonAdjPairCount G S` missing edges, and every pair of distinct
vertices in `S` admits at least `3 * M + 1` pairwise vertex-disjoint length-4 paths through
`univ \ U`, then `G` contains a `K_{|S|}`-subdivision (`HasCliqueSubdivision G S.card`). -/
lemma greedy_subdivision_of_len4 {V : Type*} [Fintype V] (G : SimpleGraph V) (S U : Finset V)
    (hSU : S ⊆ U)
    (hpaths : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v →
      ∃ F : Finset (V × V × V),
        3 * nonAdjPairCount G S + 1 ≤ F.card ∧
        (∀ t ∈ F, IsLen4PathIn G (Finset.univ \ U) u v t) ∧
        (∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → TupleDisjoint t₁ t₂)) :
    HasCliqueSubdivision G S.card := by
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  -- List of ordered pairs (i, j) with i < j that are non-adjacent in G
  let missingPairs : Finset (Fin S.card × Fin S.card) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2 ∧ ¬ G.Adj (e p.1).val (e p.2).val)
  have hmiss_card : missingPairs.card = nonAdjPairCount G S := by
    have h2 : 2 * missingPairs.card =
        ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card := by
      -- Partition ordered non-adjacent pairs in S × S into i < j and j < i via e
      let A1 := ((Finset.univ : Finset (Fin S.card)) ×ˢ Finset.univ).filter
        (fun p => p.1 < p.2 ∧ ¬ G.Adj (e p.1).val (e p.2).val)
      let A2 := ((Finset.univ : Finset (Fin S.card)) ×ˢ Finset.univ).filter
        (fun p => p.2 < p.1 ∧ ¬ G.Adj (e p.1).val (e p.2).val)
      have hdis : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [A1, A2, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2.1 h2.2.1
      have hA2_card : A2.card = A1.card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro p hp; simp only [A1, A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 h.symm⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; simp only [A1, A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨(p.2, p.1), ⟨hp.1, fun h => hp.2 h.symm⟩, rfl⟩
      have hbij : (A1 ∪ A2).card = ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card := by
        apply Finset.card_bij (fun p _ => ((e p.1).val, (e p.2).val))
        · intro p hp
          simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp ⊢
          refine ⟨⟨(e p.1).prop, (e p.2).prop⟩, ?_⟩
          rcases hp with ⟨hlt, hna⟩ | ⟨hlt, hna⟩
          · exact ⟨fun h => ne_of_lt hlt (e.injective (Subtype.ext h)), hna⟩
          · exact ⟨fun h => ne_of_gt hlt (e.injective (Subtype.ext h)), hna⟩
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst heq)))
            (e.injective (Subtype.ext (congrArg Prod.snd heq)))
        · intro ⟨u, v⟩ huv
          simp only [Finset.mem_filter, Finset.mem_product] at huv
          set i := e.symm ⟨u, huv.1.1⟩
          set j := e.symm ⟨v, huv.1.2⟩
          have hij : i ≠ j := fun h => huv.2.1 (by
            have := congrArg (fun x => (e x).val) h
            simpa [i, j] using this)
          refine ⟨(i, j), ?_, by simp [i, j]⟩
          simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · left; exact ⟨hlt, by simpa [i, j] using huv.2.2⟩
          · right; exact ⟨hgt, by simpa [i, j] using huv.2.2⟩
      rw [← hbij, Finset.card_union_of_disjoint hdis, hA2_card]
      change 2 * A1.card = A1.card + A1.card; omega
    have h2' := nonAdjPairCount_mul_two G S
    omega
  -- Greedily assign a length-4 internal triple to every subset P ⊆ missingPairs by induction on P
  have hex_assign : ∀ P : Finset (Fin S.card × Fin S.card), P ⊆ missingPairs →
      ∃ f : ∀ p ∈ P, V × V × V,
        (∀ p (hp : p ∈ P), IsLen4PathIn G (Finset.univ \ U) (e p.1).val (e p.2).val (f p hp)) ∧
        (∀ p₁ (hp₁ : p₁ ∈ P) p₂ (hp₂ : p₂ ∈ P), p₁ ≠ p₂ → TupleDisjoint (f p₁ hp₁) (f p₂ hp₂)) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ hp => False.elim (Finset.notMem_empty _ hp),
        fun _ hp => False.elim (Finset.notMem_empty _ hp),
        fun _ hp => False.elim (Finset.notMem_empty _ hp)⟩
    | @insert p₀ P hp₀ ih =>
      intro hsub
      obtain ⟨f, hf_val, hf_disj⟩ := ih ((Finset.subset_insert p₀ P).trans hsub)
      have hp₀_miss := hsub (Finset.mem_insert_self p₀ P)
      simp only [missingPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₀_miss
      have hne₀ : (e p₀.1).val ≠ (e p₀.2).val := fun h =>
        ne_of_lt hp₀_miss.1 (e.injective (Subtype.ext h))
      obtain ⟨F, hFcard, hFval, hFdisj⟩ :=
        hpaths (e p₀.1).val (e p₀.1).prop (e p₀.2).val (e p₀.2).prop hne₀ hp₀_miss.2
      -- Used internal vertices by P: at most 3 * P.card ≤ 3 * (missingPairs.card - 1)
      let used : Finset V :=
        P.attach.biUnion (fun q =>
          let t := f q.val q.prop
          {t.1, t.2.1, t.2.2})
      have hused_card : used.card ≤ 3 * P.card := by
        calc used.card ≤ ∑ q ∈ P.attach, ({(f q.val q.prop).1, (f q.val q.prop).2.1, (f q.val q.prop).2.2} : Finset V).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ P.attach, 3 := by
              apply Finset.sum_le_sum; intro q _
              calc ({(f q.val q.prop).1, (f q.val q.prop).2.1, (f q.val q.prop).2.2} : Finset V).card
                  ≤ ({(f q.val q.prop).2.1, (f q.val q.prop).2.2} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({(f q.val q.prop).2.2} : Finset V).card + 1 + 1 := by
                    have := Finset.card_insert_le (f q.val q.prop).2.1 ({(f q.val q.prop).2.2} : Finset V); omega
                _ = 3 := by simp
          _ = 3 * P.card := by simp [mul_comm]
      -- Each vertex z ∈ used can belong to at most ONE tuple t ∈ F (since F is pairwise TupleDisjoint!)
      let hitF : Finset (V × V × V) := F.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset V) ∩ used ≠ ∅)
      have hhit_le : hitF.card ≤ used.card := by
        -- Map each t ∈ hitF to an element z ∈ {t.1, t.2.1, t.2.2} ∩ used; injective by hFdisj!
        have hex_z : ∀ t ∈ hitF, ∃ z ∈ used, z ∈ ({t.1, t.2.1, t.2.2} : Finset V) := by
          intro t ht
          obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp ht).2
          exact ⟨z, (Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩
        choose g hg_used hg_in using hex_z
        apply Finset.card_le_card_of_injOn (fun t => if h : t ∈ hitF then g t h else (e p₀.1).val)
        · intro t ht; dsimp only; rw [dif_pos (Finset.mem_coe.mp ht)]; exact hg_used t (Finset.mem_coe.mp ht)
        · intro t₁ ht₁ t₂ ht₂ heq
          dsimp only at heq
          have ht₁' : t₁ ∈ hitF := Finset.mem_coe.mp ht₁
          have ht₂' : t₂ ∈ hitF := Finset.mem_coe.mp ht₂
          rw [dif_pos ht₁', dif_pos ht₂'] at heq
          by_contra hne
          have hdis := hFdisj t₁ (Finset.mem_filter.mp ht₁').1 t₂ (Finset.mem_filter.mp ht₂').1 hne
          unfold TupleDisjoint at hdis
          have hz : g t₁ ht₁' ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) ∩ {t₂.1, t₂.2.1, t₂.2.2} :=
            Finset.mem_inter.mpr ⟨hg_in t₁ ht₁', heq ▸ hg_in t₂ ht₂'⟩
          rw [hdis] at hz; exact Finset.notMem_empty _ hz
      have hP_lt : P.card < missingPairs.card := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hp₀] at hle; omega
      have hF_gt : hitF.card < F.card := by rw [hmiss_card] at hP_lt; omega
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        exact Nat.sub_pos_of_lt hF_gt : 0 < (F \ hitF).card)
      have ht₀F : t₀ ∈ F := (Finset.mem_sdiff.mp ht₀).1
      have ht₀_clean : ({t₀.1, t₀.2.1, t₀.2.2} : Finset V) ∩ used = ∅ := by
        have hnot := (Finset.mem_sdiff.mp ht₀).2
        simp only [hitF, Finset.mem_filter, ht₀F, true_and, not_not] at hnot
        exact hnot
      -- Extend f to insert p₀ P
      refine ⟨fun p hp => if h : p = p₀ then t₀ else f p (by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact False.elim (h rfl)
        · exact hp'), ?_, ?_⟩
      · intro p hp
        dsimp only
        split_ifs with h
        · subst h; exact hFval t₀ ht₀F
        · exact hf_val p _
      · intro p₁ hp₁ p₂ hp₂ hne
        dsimp only
        split_ifs with h1 h2
        · exact False.elim (hne (h1.trans h2.symm))
        · have hp₂P : p₂ ∈ P := by
            rcases Finset.mem_insert.mp hp₂ with rfl | h
            · exact False.elim (h2 rfl)
            · exact h
          unfold TupleDisjoint
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
          have hz_used : z ∈ used :=
            Finset.mem_biUnion.mpr ⟨⟨p₂, hp₂P⟩, Finset.mem_attach _ _, hz2⟩
          have := Finset.mem_inter.mpr ⟨hz1, hz_used⟩
          rw [ht₀_clean] at this; exact Finset.notMem_empty _ this
        · have hp₁P : p₁ ∈ P := by
            rcases Finset.mem_insert.mp hp₁ with rfl | h
            · exact False.elim (h1 rfl)
            · exact h
          unfold TupleDisjoint
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
          have hz_used : z ∈ used :=
            Finset.mem_biUnion.mpr ⟨⟨p₁, hp₁P⟩, Finset.mem_attach _ _, hz1⟩
          have := Finset.mem_inter.mpr ⟨hz2, hz_used⟩
          rw [ht₀_clean] at this; exact Finset.notMem_empty _ this
        · exact hf_disj p₁ _ p₂ _ hne
  obtain ⟨f, hf_val, hf_disj⟩ := hex_assign missingPairs (Finset.Subset.refl _)
  -- Construct the CliqueSubdivision G S.card!
  let buildPath (i j : Fin S.card) (hij : i < j) : G.Walk (e i).val (e j).val :=
    if hadj : G.Adj (e i).val (e j).val then
      Walk.cons hadj Walk.nil
    else
      have hmem : (i, j) ∈ missingPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, hadj⟩
      let t := f (i, j) hmem
      have ht := hf_val (i, j) hmem
      Walk.cons ht.2.2.2.2.2.2.1
        (Walk.cons ht.2.2.2.2.2.2.2.1
          (Walk.cons ht.2.2.2.2.2.2.2.2.1
            (Walk.cons ht.2.2.2.2.2.2.2.2.2 Walk.nil)))
  refine ⟨{
    branch := fun i => (e i).val
    branch_inj := fun i j hij => e.injective (Subtype.ext hij)
    path := buildPath
    path_isPath := fun i j hij => by
      dsimp only [buildPath]
      split_ifs with hadj
      · refine Walk.IsPath.cons Walk.IsPath.nil ?_
        simp only [Walk.support_nil, List.mem_singleton]
        exact fun h => ne_of_lt hij (e.injective (Subtype.ext h))
      · have hmem : (i, j) ∈ missingPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, hadj⟩
        have ht := hf_val (i, j) hmem
        set t := f (i, j) hmem
        have hiU : (e i).val ∈ U := hSU (e i).prop
        have hjU : (e j).val ∈ U := hSU (e j).prop
        have ht1U : t.1 ∉ U := (Finset.mem_sdiff.mp ht.1).2
        have ht2U : t.2.1 ∉ U := (Finset.mem_sdiff.mp ht.2.1).2
        have ht3U : t.2.2 ∉ U := (Finset.mem_sdiff.mp ht.2.2.1).2
        have hij_ne : (e i).val ≠ (e j).val := fun h => ne_of_lt hij (e.injective (Subtype.ext h))
        refine Walk.IsPath.mk' ?_
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨fun h => ht1U (h ▸ hiU), fun h => ht2U (h ▸ hiU), fun h => ht3U (h ▸ hiU), hij_ne⟩,
          ⟨ht.2.2.2.1, ht.2.2.2.2.2.1, fun h => ht1U (by rw [h]; exact hjU)⟩,
          ⟨ht.2.2.2.2.1, fun h => ht2U (by rw [h]; exact hjU)⟩,
          fun h => ht3U (by rw [h]; exact hjU)⟩
    internal_disjoint_branch := fun i j hij v hv hvi hvj r => by
      dsimp only [buildPath] at hv
      split_ifs at hv with hadj
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact False.elim (hvi rfl)
        · exact False.elim (hvj rfl)
      · have hmem : (i, j) ∈ missingPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, hadj⟩
        have ht := hf_val (i, j) hmem
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hvi rfl)
        · exact fun h => (Finset.mem_sdiff.mp ht.1).2 (h ▸ hSU (e r).prop)
        · exact fun h => (Finset.mem_sdiff.mp ht.2.1).2 (h ▸ hSU (e r).prop)
        · exact fun h => (Finset.mem_sdiff.mp ht.2.2.1).2 (h ▸ hSU (e r).prop)
        · exact False.elim (hvj rfl)
    internal_disjoint := fun i₁ j₁ h₁ i₂ j₂ h₂ hne v hv₁ hv₂ => by
      rcases hv₁ with ⟨hv₁, h1i, h1j⟩
      rcases hv₂ with ⟨hv₂, h2i, h2j⟩
      dsimp only [buildPath] at hv₁ hv₂
      split_ifs at hv₁ with hadj₁ <;> split_ifs at hv₂ with hadj₂
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv₁
        rcases hv₁ with rfl | rfl
        · exact h1i rfl
        · exact h1j rfl
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv₁
        rcases hv₁ with rfl | rfl
        · exact h1i rfl
        · exact h1j rfl
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv₂
        rcases hv₂ with rfl | rfl
        · exact h2i rfl
        · exact h2j rfl
      · have hm₁ : (i₁, j₁) ∈ missingPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h₁, hadj₁⟩
        have hm₂ : (i₂, j₂) ∈ missingPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h₂, hadj₂⟩
        have hdis := hf_disj (i₁, j₁) hm₁ (i₂, j₂) hm₂ hne
        unfold TupleDisjoint at hdis
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
        have hv_in1 : v ∈ ({(f (i₁, j₁) hm₁).1, (f (i₁, j₁) hm₁).2.1, (f (i₁, j₁) hm₁).2.2} : Finset V) := by
          rcases hv₁ with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (h1i rfl)
          · simp
          · simp
          · simp
          · exact False.elim (h1j rfl)
        have hv_in2 : v ∈ ({(f (i₂, j₂) hm₂).1, (f (i₂, j₂) hm₂).2.1, (f (i₂, j₂) hm₂).2.2} : Finset V) := by
          rcases hv₂ with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (h2i rfl)
          · simp
          · simp
          · simp
          · exact False.elim (h2j rfl)
        have hz := Finset.mem_inter.mpr ⟨hv_in1, hv_in2⟩
        rw [hdis] at hz; exact Finset.notMem_empty _ hz
  }⟩

end Erdos718
