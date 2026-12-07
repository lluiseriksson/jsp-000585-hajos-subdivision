import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions for Erdős Problem #718 (`JSP-000585`)

We define clique subdivisions (`CliqueSubdivision`, `HasCliqueSubdivision`), the clique
subdivision number `cliqueSubdivNum` ($\sigma(G)$), the finite chromatic number
`chromaticNum` ($\chi(G)$), the independence number `indepNumNat` ($\alpha(G)$), and
edge density, along with basic structural and monotonicity properties.

Reference:
- P. Erdős and S. Fajtlowicz, *On the conjecture of Hajós*, Combinatorica 1 (1981), 141–143.
- J. Fox, C. Lee, and B. Sudakov, *Chromatic number, clique subdivisions, and the conjectures
  of Hajós and Erdős–Fajtlowicz*, Combinatorica 33 (2013), 181–197 (arXiv:1107.1920).
-/

open scoped Classical

namespace Erdos718

open SimpleGraph

/-- A subdivision of the complete graph $K_p$ inside a simple graph $G$:
`p` distinct branch vertices together with internally vertex-disjoint simple paths
connecting every pair of distinct branch vertices, with all internal vertices disjoint
from the set of branch vertices. -/
structure CliqueSubdivision {V : Type*} (G : SimpleGraph V) (p : ℕ) where
  branch : Fin p → V
  branch_inj : Function.Injective branch
  path : ∀ (i j : Fin p), i < j → G.Walk (branch i) (branch j)
  path_isPath : ∀ i j (h : i < j), (path i j h).IsPath
  internal_disjoint_branch : ∀ i j (h : i < j) (v : V),
    v ∈ (path i j h).support → v ≠ branch i → v ≠ branch j →
    ∀ r : Fin p, v ≠ branch r
  internal_disjoint : ∀ i₁ j₁ (h₁ : i₁ < j₁) i₂ j₂ (h₂ : i₂ < j₂),
    (i₁, j₁) ≠ (i₂, j₂) → ∀ v : V,
    (v ∈ (path i₁ j₁ h₁).support ∧ v ≠ branch i₁ ∧ v ≠ branch j₁) →
    ¬ (v ∈ (path i₂ j₂ h₂).support ∧ v ≠ branch i₂ ∧ v ≠ branch j₂)

/-- `HasCliqueSubdivision G p` means `G` contains a topological complete subgraph $TK_p$. -/
def HasCliqueSubdivision {V : Type*} (G : SimpleGraph V) (p : ℕ) : Prop :=
  Nonempty (CliqueSubdivision G p)

/-- The order $\sigma(G)$ of the largest clique subdivision in a finite simple graph $G$. -/
noncomputable def cliqueSubdivNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup { p : ℕ | p ≤ Fintype.card V ∧ HasCliqueSubdivision G p }

/-- The chromatic number $\chi(G) \in \mathbb{N}$ of a finite simple graph $G$, defined
directly via Mathlib's `SimpleGraph.chromaticNumber`. -/
noncomputable def chromaticNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.chromaticNumber.toNat

/-- The independence number $\alpha(G) \in \mathbb{N}$ of a finite simple graph $G$,
defined via Mathlib's `SimpleGraph.indepNum`. -/
noncomputable def indepNumNat {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.indepNum

/-- The edge density $d(G) = |E(G)| / \binom{|V|}{2}$ (defined as `0` if $|V| \le 1$). -/
noncomputable def edgeDensity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  if Fintype.card V ≤ 1 then 0
  else (G.edgeFinset.card : ℝ) / ((Fintype.card V).choose 2 : ℝ)

lemma hasCliqueSubdivision_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (h : HasCliqueSubdivision G p) : p ≤ Fintype.card V := by
  rcases h with ⟨S⟩
  have := Fintype.card_le_of_injective S.branch S.branch_inj
  simpa using this

lemma hasCliqueSubdivision_zero {V : Type*} (G : SimpleGraph V) :
    HasCliqueSubdivision G 0 :=
  ⟨{
    branch := Fin.elim0
    branch_inj := fun i => Fin.elim0 i
    path := fun i => Fin.elim0 i
    path_isPath := fun i => Fin.elim0 i
    internal_disjoint_branch := fun i => Fin.elim0 i
    internal_disjoint := fun i => Fin.elim0 i
  }⟩

lemma hasCliqueSubdivision_one {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    HasCliqueSubdivision G 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨{
    branch := fun _ => v₀
    branch_inj := fun i j _ => Subsingleton.elim i j
    path := fun i j h => False.elim (by omega)
    path_isPath := fun i j h => False.elim (by omega)
    internal_disjoint_branch := fun i j h => False.elim (by omega)
    internal_disjoint := fun i j h => False.elim (by omega)
  }⟩

lemma hasCliqueSubdivision_mono {V : Type*} {G : SimpleGraph V} {p q : ℕ}
    (hpq : q ≤ p) (h : HasCliqueSubdivision G p) : HasCliqueSubdivision G q := by
  rcases h with ⟨S⟩
  refine ⟨{
    branch := fun i => S.branch (Fin.castLE hpq i)
    branch_inj := fun i j hij => by
      have := S.branch_inj hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    path := fun i j hij => S.path (Fin.castLE hpq i) (Fin.castLE hpq j) hij
    path_isPath := fun i j hij => S.path_isPath _ _ hij
    internal_disjoint_branch := fun i j hij v hv hvi hvj r =>
      S.internal_disjoint_branch _ _ hij v hv hvi hvj (Fin.castLE hpq r)
    internal_disjoint := fun i₁ j₁ h₁ i₂ j₂ h₂ hne v hv₁ hv₂ => by
      apply S.internal_disjoint (Fin.castLE hpq i₁) (Fin.castLE hpq j₁) h₁
        (Fin.castLE hpq i₂) (Fin.castLE hpq j₂) h₂ _ v hv₁ hv₂
      intro heq
      apply hne
      have h1 : i₁.val = i₂.val := congrArg (fun x => x.1.val) heq
      have h2 : j₁.val = j₂.val := congrArg (fun x => x.2.val) heq
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  }⟩

lemma hasCliqueSubdivision_of_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {p : ℕ}
    (h : HasCliqueSubdivision G p) : HasCliqueSubdivision H p := by
  rcases h with ⟨S⟩
  refine ⟨{
    branch := fun i => f (S.branch i)
    branch_inj := hf.comp S.branch_inj
    path := fun i j hij => (S.path i j hij).map f
    path_isPath := fun i j hij =>
      Walk.IsPath.mk' (by rw [Walk.support_map]; exact (S.path_isPath i j hij).support_nodup.map hf)
    internal_disjoint_branch := fun i j hij v hv hvi hvj r => by
      rw [Walk.support_map, List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩
      have hui : u ≠ S.branch i := fun heq => hvi (congrArg f heq)
      have huj : u ≠ S.branch j := fun heq => hvj (congrArg f heq)
      exact fun heq => S.internal_disjoint_branch i j hij u hu hui huj r (hf heq)
    internal_disjoint := fun i₁ j₁ h₁ i₂ j₂ h₂ hne v hv₁ hv₂ => by
      rcases hv₁ with ⟨hv₁, h1i, h1j⟩
      rcases hv₂ with ⟨hv₂, h2i, h2j⟩
      rw [Walk.support_map, List.mem_map] at hv₁ hv₂
      rcases hv₁ with ⟨u₁, hu₁, rfl⟩
      rcases hv₂ with ⟨u₂, hu₂, heq⟩
      have hu : u₂ = u₁ := hf heq
      subst hu
      exact S.internal_disjoint i₁ j₁ h₁ i₂ j₂ h₂ hne u₂
        ⟨hu₁, fun h => h1i (congrArg f h), fun h => h1j (congrArg f h)⟩
        ⟨hu₂, fun h => h2i (congrArg f h), fun h => h2j (congrArg f h)⟩
  }⟩

lemma hasCliqueSubdivision_of_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {p : ℕ}
    (h : HasCliqueSubdivision G p) : HasCliqueSubdivision H p :=
  hasCliqueSubdivision_of_map ⟨id, fun hab => hle hab⟩ Function.injective_id h

lemma hasCliqueSubdivision_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {p : ℕ}
    (h : HasCliqueSubdivision (G.induce S) p) : HasCliqueSubdivision G p :=
  hasCliqueSubdivision_of_map (Embedding.induce S).toHom Subtype.val_injective h

lemma le_cliqueSubdivNum {V : Type*} [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (h : HasCliqueSubdivision G p) : p ≤ cliqueSubdivNum G := by
  apply le_csSup
  · exact ⟨Fintype.card V, fun _ hx => hx.1⟩
  · exact ⟨hasCliqueSubdivision_card_le h, h⟩

lemma cliqueSubdivNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueSubdivNum G ≤ Fintype.card V := by
  apply csSup_le
  · exact ⟨0, Nat.zero_le _, hasCliqueSubdivision_zero G⟩
  · intro _ hx; exact hx.1

lemma cliqueSubdivNum_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ cliqueSubdivNum G :=
  le_cliqueSubdivNum (hasCliqueSubdivision_one G)

lemma hasCliqueSubdivision_cliqueSubdivNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasCliqueSubdivision G (cliqueSubdivNum G) := by
  have hne : { p : ℕ | p ≤ Fintype.card V ∧ HasCliqueSubdivision G p }.Nonempty :=
    ⟨0, Nat.zero_le _, hasCliqueSubdivision_zero G⟩
  have hbdd : BddAbove { p : ℕ | p ≤ Fintype.card V ∧ HasCliqueSubdivision G p } :=
    ⟨Fintype.card V, fun _ hx => hx.1⟩
  exact (Nat.sSup_mem hne hbdd).2

lemma cliqueSubdivNum_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    cliqueSubdivNum (G.induce (S : Set V)) ≤ cliqueSubdivNum G :=
  le_cliqueSubdivNum (hasCliqueSubdivision_of_induce (hasCliqueSubdivision_cliqueSubdivNum _))

lemma hasCliqueSubdivision_of_isClique {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsClique (S : Set V)) : HasCliqueSubdivision G S.card := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨{
    branch := fun i => (e i).val
    branch_inj := fun i j hij => e.injective (Subtype.ext hij)
    path := fun i j hij =>
      Walk.cons (hS (e i).prop (e j).prop (fun h => by
        have := e.injective (Subtype.ext h)
        exact ne_of_lt hij this)) Walk.nil
    path_isPath := fun i j hij => by
      refine Walk.IsPath.cons Walk.IsPath.nil ?_
      simp only [Walk.support_nil, List.mem_singleton]
      intro h
      exact ne_of_lt hij (e.injective (Subtype.ext h))
    internal_disjoint_branch := fun i j hij v hv hvi hvj => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact False.elim (hvi rfl)
      · exact False.elim (hvj rfl)
    internal_disjoint := fun i₁ j₁ h₁ i₂ j₂ h₂ _ v hv₁ _ => by
      rcases hv₁ with ⟨hv₁, h1i, h1j⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv₁
      rcases hv₁ with rfl | rfl
      · exact h1i rfl
      · exact h1j rfl
  }⟩

lemma chromaticNum_eq_cast {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (chromaticNum G : ℕ∞) = G.chromaticNumber := by
  unfold chromaticNum
  have hfin : G.chromaticNumber ≠ ⊤ := by
    intro htop
    have hle : G.chromaticNumber ≤ Fintype.card V := by
      have hc : G.Colorable (Fintype.card V) := by
        refine ⟨⟨Fintype.equivFin V, ?_⟩⟩
        intro u v huv heq
        exact G.ne_of_adj huv ((Fintype.equivFin V).injective heq)
      exact hc.chromaticNumber_le
    rw [htop] at hle
    exact (ENat.coe_lt_top (Fintype.card V)).not_ge hle
  exact ENat.coe_toNat hfin

lemma chromaticNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    chromaticNum G ≤ Fintype.card V := by
  have hc : G.Colorable (Fintype.card V) := by
    refine ⟨⟨Fintype.equivFin V, ?_⟩⟩
    intro u v huv heq
    exact G.ne_of_adj huv ((Fintype.equivFin V).injective heq)
  have hle : G.chromaticNumber ≤ Fintype.card V := hc.chromaticNumber_le
  rw [← chromaticNum_eq_cast] at hle
  exact Nat.cast_le.mp hle

lemma chromaticNum_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ chromaticNum G := by
  by_contra h
  have h0 : chromaticNum G = 0 := by omega
  have hle : G.chromaticNumber ≤ 0 := by
    rw [← chromaticNum_eq_cast, h0]; simp
  have hc : G.Colorable 0 := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  rcases hc with ⟨C⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact Fin.elim0 (C v₀)

lemma card_le_chromaticNum_mul_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ chromaticNum G * indepNumNat G := by
  have hle : G.chromaticNumber ≤ chromaticNum G := by rw [chromaticNum_eq_cast]
  have hc : G.Colorable (chromaticNum G) := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  rcases hc with ⟨C⟩
  have hpart : Fintype.card V = ∑ c : Fin (chromaticNum G), (Finset.univ.filter (fun v => C v = c)).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  rw [hpart]
  calc ∑ c : Fin (chromaticNum G), (Finset.univ.filter (fun v => C v = c)).card
      ≤ ∑ _c : Fin (chromaticNum G), indepNumNat G := by
        apply Finset.sum_le_sum
        intro c _
        have hind : G.IsIndepSet (Finset.univ.filter (fun v => C v = c) : Set V) := by
          intro u hu v hv huv hadj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          exact C.valid hadj (hu.trans hv.symm)
        exact hind.card_le_indepNum
    _ = chromaticNum G * indepNumNat G := by simp

lemma chromaticNum_le_induce_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    chromaticNum G ≤ chromaticNum (G.induce ((Finset.univ \ I : Finset V) : Set V)) + 1 := by
  set S : Finset V := Finset.univ \ I
  set k := chromaticNum (G.induce (S : Set V))
  have hle : (G.induce (S : Set V)).chromaticNumber ≤ k := by rw [chromaticNum_eq_cast]
  have hc : (G.induce (S : Set V)).Colorable k := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  rcases hc with ⟨C⟩
  have hcG : G.Colorable (k + 1) := by
    refine ⟨⟨fun v => if hv : v ∈ S then (C ⟨v, hv⟩).castSucc else Fin.last k, ?_⟩⟩
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [dif_pos hu, dif_pos hv]
      intro heq
      have hadjS : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact C.valid hadjS (Fin.castSucc_injective k heq)
    · simp only [dif_pos hu, dif_neg hv]
      exact Fin.castSucc_ne_last _
    · simp only [dif_neg hu, dif_pos hv]
      exact (Fin.castSucc_ne_last _).symm
    · have huI : u ∈ I := by simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu; exact hu
      have hvI : v ∈ I := by simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv; exact hv
      exact False.elim (hI huI hvI (G.ne_of_adj huv) huv)
  have hcg : G.chromaticNumber ≤ (k + 1 : ℕ) := hcG.chromaticNumber_le
  rw [← chromaticNum_eq_cast] at hcg
  exact Nat.cast_le.mp hcg

lemma exists_max_indepSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = indepNumNat G := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨I, hI.1, hI.2⟩

end Erdos718
