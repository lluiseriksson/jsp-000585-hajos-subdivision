import Jsp000585.Defs
import Jsp000585.Menger
import Jsp000585.LinkageCore
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Thomas–Wollan (2005) Linkage Theorem, Mader's Theorem (1972), and Bollobás–Thomason (1998)

Self-contained proofs of:
1. `thomas_wollan_massed`: Every `(100 * k)`-massed pair `(G, X)` with `|X| ≤ 2 * k` (`k ≥ 1`)
   is `X`-linked (Thomas–Wollan 2005, Theorem 1.4 + our `100k` Subgraph Linkage Lemma).
2. `thomas_wollan_2k_conn`: Every `2k`-connected graph on `n` vertices with `> 100 * k * n`
   edges is `k`-linked (`IsKLinkedOn G univ k`).
3. `mader_dense_connected`: Every graph on `n` vertices with `≥ 400 * k * n` edges (`k ≥ 1`, `n ≥ 1`)
   contains an induced subgraph `H` that is `2k`-connected, has `> 100 * k * |H|` edges,
   and has minimum degree `> 200 * k`.
4. `bollobas_thomason`: Every graph on `n ≥ 1` vertices with `≥ 400 * t^2 * n` edges
   contains a `K_t`-subdivision (`HasCliqueSubdivision G t`).
-/

open scoped Classical BigOperators

namespace Erdos718

open SimpleGraph

/-! ### 1. Induced-Subset Primitives (`subEdges`, `rhoIn`, `IsSepIn`, `IsMassedIn`) -/

/-- Number of edges of `G` with both endpoints in `S`. -/
noncomputable def subEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card

/-- Number of edges of `G` inside `B` with at least one endpoint in `S`. -/
noncomputable def rhoIn {V : Type*} [Fintype V] (G : SimpleGraph V) (B S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∈ B) ∧ ∃ v ∈ S, v ∈ e)).card

/-- A separation `(L, R)` of `G[B]`. -/
def IsSepIn {V : Type*} (G : SimpleGraph V) (B L R : Finset V) : Prop :=
  L ∪ R = B ∧ ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → (u ∈ L ∧ v ∈ L) ∨ (u ∈ R ∧ v ∈ R)

/-- `lam`-massedness of `(G[B], Y)` inside vertex subset `B`. -/
def IsMassedIn {V : Type*} [Fintype V] (G : SimpleGraph V) (B Y : Finset V) (lam : ℕ) : Prop :=
  Y ⊆ B ∧ lam * (B \ Y).card < rhoIn G B (B \ Y) ∧
  ∀ C D : Finset V, IsSepIn G B C D → Y ⊆ C → (C ∩ D).card < Y.card →
    rhoIn G B (D \ C) ≤ lam * (D \ C).card

lemma rhoIn_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    rhoIn G Finset.univ S = rho G S := by
  unfold rhoIn rho
  congr 1; ext e; simp

lemma isSepIn_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (L R : Finset V) :
    IsSepIn G Finset.univ L R ↔ IsSep G L R := by
  unfold IsSepIn IsSep; simp

lemma isMassedIn_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) (lam : ℕ) :
    IsMassedIn G Finset.univ X lam ↔ IsMassed G X lam := by
  unfold IsMassedIn IsMassed
  simp only [Finset.subset_univ, true_and, rhoIn_univ, isSepIn_univ]

lemma isLinkedIn_mono_terminals {V : Type*} {G : SimpleGraph V} {B X Y : Finset V}
    (hXY : X ⊆ Y) (h : IsLinkedIn G B Y) : IsLinkedIn G B X := by
  intro l s t hs ht hsinj htinj hdisj
  obtain ⟨P, hpath, hB, hPdisj, hY⟩ :=
    h l s t (fun i => hXY (hs i)) (fun i => hXY (ht i)) hsinj htinj hdisj
  exact ⟨P, hpath, hB, hPdisj, fun i v hv hvX => hY i v hv (hXY hvX)⟩

/-- Helper: `subEdges G S ≤ S.card * (S.card - 1) / 2`, or more simply `2 * subEdges G S ≤ S.card * (S.card - 1)`. -/
lemma two_mul_subEdges_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    2 * subEdges G S ≤ S.card * (S.card - 1) := by
  have h1 : 2 * subEdges G S = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
    have hord : 2 * subEdges G S = ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
      unfold subEdges
      let E := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
      have hfib : ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
          ∑ e ∈ E, (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).filter (fun p => s(p.1, p.2) = e)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨a, b⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, E, mem_edgeFinset]
          constructor
          · rintro ⟨⟨ha, hb⟩, hadj⟩
            refine ⟨s(a, b), ⟨hadj, fun v hv => by
              rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩,
              ⟨⟨ha, hb⟩, hadj⟩, rfl⟩
          · rintro ⟨_, _, ⟨⟨ha, hb⟩, hadj⟩, _⟩
            exact ⟨⟨ha, hb⟩, hadj⟩
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [hfib]
      have heach : ∀ e ∈ E,
          (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).filter (fun p => s(p.1, p.2) = e)).card = 2 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp heG
          have hne : a ≠ b := G.ne_of_adj hab
          have ha : a ∈ S := heS a (Sym2.mem_mk_left a b)
          have hb : b ∈ S := heS b (Sym2.mem_mk_right a b)
          have hpair : ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).filter (fun p => s(p.1, p.2) = s(a, b)) =
              {(a, b), (b, a)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq, Sym2.eq_iff]
            constructor
            · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; left; exact ⟨rfl, rfl⟩; right; exact ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hpair, Finset.card_pair]
          intro h; exact hne (congrArg Prod.fst h)
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hord, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h1]
  calc ∑ v ∈ S, (S.filter (G.Adj v)).card
      ≤ ∑ _v ∈ S, (S.card - 1) := by
        apply Finset.sum_le_sum; intro v hv
        have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hwS⟩
        calc (S.filter (G.Adj v)).card ≤ (S.erase v).card := Finset.card_le_card hsub
          _ = S.card - 1 := Finset.card_erase_of_mem hv
    _ = S.card * (S.card - 1) := by simp

/-- Partitioning `rhoIn G B (B \ X)` across a separation `(C, D)` of `G[B]` with `X ⊆ C`. -/
lemma rhoIn_sep_add {V : Type*} [Fintype V] (G : SimpleGraph V) (B C D X : Finset V)
    (hsep : IsSepIn G B C D) (hXC : X ⊆ C) :
    rhoIn G B (B \ X) = rhoIn G C (C \ X) + rhoIn G B (D \ C) := by
  have hCB : C ⊆ B := by rw [← hsep.1]; exact Finset.subset_union_left
  have hDB : D ⊆ B := by rw [← hsep.1]; exact Finset.subset_union_right
  unfold rhoIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨heG, ⟨haB, hbB⟩, v, hvBX, hv⟩
        rcases hv with hva | hvb
        · rw [hva] at hvBX
          by_cases hDC : a ∈ D \ C ∨ b ∈ D \ C
          · right
            rcases hDC with haDC | hbDC
            · exact ⟨heG, ⟨haB, hbB⟩, a, haDC, Or.inl rfl⟩
            · exact ⟨heG, ⟨haB, hbB⟩, b, hbDC, Or.inr rfl⟩
          · push Not at hDC
            have haC : a ∈ C := by
              rw [← hsep.1, Finset.mem_union] at haB
              rcases haB with h | h; exact h; exact by_contra (fun hc => hDC.1 (Finset.mem_sdiff.mpr ⟨h, hc⟩))
            have hbC : b ∈ C := by
              rw [← hsep.1, Finset.mem_union] at hbB
              rcases hbB with h | h; exact h; exact by_contra (fun hc => hDC.2 (Finset.mem_sdiff.mpr ⟨h, hc⟩))
            left
            exact ⟨heG, ⟨haC, hbC⟩, a, Finset.mem_sdiff.mpr ⟨haC, (Finset.mem_sdiff.mp hvBX).2⟩, Or.inl rfl⟩
        · rw [hvb] at hvBX
          by_cases hDC : a ∈ D \ C ∨ b ∈ D \ C
          · right
            rcases hDC with haDC | hbDC
            · exact ⟨heG, ⟨haB, hbB⟩, a, haDC, Or.inl rfl⟩
            · exact ⟨heG, ⟨haB, hbB⟩, b, hbDC, Or.inr rfl⟩
          · push Not at hDC
            have haC : a ∈ C := by
              rw [← hsep.1, Finset.mem_union] at haB
              rcases haB with h | h; exact h; exact by_contra (fun hc => hDC.1 (Finset.mem_sdiff.mpr ⟨h, hc⟩))
            have hbC : b ∈ C := by
              rw [← hsep.1, Finset.mem_union] at hbB
              rcases hbB with h | h; exact h; exact by_contra (fun hc => hDC.2 (Finset.mem_sdiff.mpr ⟨h, hc⟩))
            left
            exact ⟨heG, ⟨haC, hbC⟩, b, Finset.mem_sdiff.mpr ⟨hbC, (Finset.mem_sdiff.mp hvBX).2⟩, Or.inr rfl⟩
      · rintro (⟨heG, ⟨haC, hbC⟩, v, hvCX, hv⟩ | ⟨heG, ⟨haB, hbB⟩, v, hvDC, hv⟩)
        · rcases hv with hva | hvb
          · rw [hva] at hvCX; exact ⟨heG, ⟨hCB haC, hCB hbC⟩, a, Finset.mem_sdiff.mpr ⟨hCB haC, (Finset.mem_sdiff.mp hvCX).2⟩, Or.inl rfl⟩
          · rw [hvb] at hvCX; exact ⟨heG, ⟨hCB haC, hCB hbC⟩, b, Finset.mem_sdiff.mpr ⟨hCB hbC, (Finset.mem_sdiff.mp hvCX).2⟩, Or.inr rfl⟩
        · rcases hv with hva | hvb
          · rw [hva] at hvDC; exact ⟨heG, ⟨haB, hbB⟩, a, Finset.mem_sdiff.mpr ⟨haB, fun h => (Finset.mem_sdiff.mp hvDC).2 (hXC h)⟩, Or.inl rfl⟩
          · rw [hvb] at hvDC; exact ⟨heG, ⟨haB, hbB⟩, b, Finset.mem_sdiff.mpr ⟨hbB, fun h => (Finset.mem_sdiff.mp hvDC).2 (hXC h)⟩, Or.inr rfl⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_filter.mp he1 with ⟨_, heC, _⟩
    rcases Finset.mem_filter.mp he2 with ⟨_, _, v, hvDC, hve⟩
    exact (Finset.mem_sdiff.mp hvDC).2 (heC v hve)

/-- For a separation `(C, D)` of `G[B]`, edges of `G[B]` touching `D \ C` are the same as edges of `G[D]` touching `D \ C`. -/
lemma rhoIn_sep_right {V : Type*} [Fintype V] (G : SimpleGraph V) (B C D : Finset V)
    (hsep : IsSepIn G B C D) :
    rhoIn G B (D \ C) = rhoIn G D (D \ C) := by
  have hDB : D ⊆ B := by rw [← hsep.1]; exact Finset.subset_union_right
  unfold rhoIn
  congr 1; ext e
  simp only [Finset.mem_filter]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨heG, ⟨haB, hbB⟩, v, hvDC, hv⟩
      have hadj : G.Adj a b := mem_edgeFinset.mp heG
      rcases hsep.2 a haB b hbB hadj with ⟨haC, hbC⟩ | ⟨haD, hbD⟩
      · rcases hv with rfl | rfl
        · exact False.elim ((Finset.mem_sdiff.mp hvDC).2 haC)
        · exact False.elim ((Finset.mem_sdiff.mp hvDC).2 hbC)
      · exact ⟨heG, ⟨haD, hbD⟩, v, hvDC, hv⟩
    · rintro ⟨heG, ⟨haD, hbD⟩, v, hvDC, hv⟩
      exact ⟨heG, ⟨hDB haD, hDB hbD⟩, v, hvDC, hv⟩

/-- Finite vertex type of cardinality `n` without a computable `DecidableEq` instance,
ensuring `Classical.propDecidable` is uniquely used across all `Finset` operations. -/
structure FinV (n : ℕ) where
  val : Fin n

noncomputable instance instFintypeFinV (n : ℕ) : Fintype (FinV n) :=
  Fintype.ofEquiv (Fin n) ⟨FinV.mk, FinV.val, fun _ => rfl, fun _ => rfl⟩

lemma card_finV (n : ℕ) : Fintype.card (FinV n) = n := by
  have h : Fintype.card (FinV n) = Fintype.card (Fin n) :=
    Fintype.card_congr ⟨FinV.val, FinV.mk, fun _ => rfl, fun _ => rfl⟩
  rw [h, Fintype.card_fin]

/-- Transfer `IsMassedIn G B Y lam` to an equivalent graph on `FinV B.card`. -/
lemma transfer_to_fin {V : Type*} [Fintype V] (G : SimpleGraph V) (B Y : Finset V) (lam : ℕ)
    (hM : IsMassedIn G B Y lam) :
    ∃ (G' : SimpleGraph (FinV B.card)) (Y' : Finset (FinV B.card)),
      Y'.card = Y.card ∧ IsMassed G' Y' lam ∧ (IsXLinked G' Y' → IsLinkedIn G B Y) := by
  let e : FinV B.card ≃ ↥B :=
    ⟨fun i => B.equivFin.symm i.val, fun x => ⟨B.equivFin x⟩, fun ⟨i⟩ => by simp, fun x => by simp⟩
  let G' : SimpleGraph (FinV B.card) := {
    Adj := fun i j => G.Adj (e i).val (e j).val
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun i h => G.loopless.irrefl _ h⟩
  }
  let Y' : Finset (FinV B.card) := Finset.univ.filter (fun i => (e i).val ∈ Y)
  have hYB : Y ⊆ B := hM.1
  have hY'_card : Y'.card = Y.card := by
    apply Finset.card_bij (fun i _ => (e i).val)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq; exact e.injective (Subtype.ext heq)
    · intro y hy
      refine ⟨e.symm ⟨y, hYB hy⟩, ?_, by simp⟩
      simp [Y', hy]
  -- Edge bijection helper for any S' ⊆ univ corresponding to S := S'.image (fun i => (e i).val) ⊆ B
  have hrho_eq : ∀ S' : Finset (FinV B.card),
      rho G' S' = rhoIn G B (S'.image (fun i => (e i).val)) := by
    intro S'
    unfold rho rhoIn
    apply Finset.card_bij (fun ed _ => ed.map (fun i => (e i).val))
    · intro ed hed
      rcases Finset.mem_filter.mp hed with ⟨hedG', i, hiS', hied⟩
      induction ed using Sym2.ind with
      | _ a b =>
        have hab : G.Adj (e a).val (e b).val := mem_edgeFinset.mp hedG'
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab, ?_, ?_⟩
        · intro v hv; simp only [Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl; exact (e a).prop; exact (e b).prop
        · refine ⟨(e i).val, Finset.mem_image_of_mem _ hiS', ?_⟩
          simp only [Sym2.map_mk, Sym2.mem_iff]
          rw [Sym2.mem_iff] at hied
          rcases hied with rfl | rfl; left; rfl; right; rfl
    · intro ed₁ _ ed₂ _ heq
      induction ed₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction ed₂ using Sym2.ind with
        | _ a₂ b₂ =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨e.injective (Subtype.ext h1), e.injective (Subtype.ext h2)⟩
          · right; exact ⟨e.injective (Subtype.ext h1), e.injective (Subtype.ext h2)⟩
    · intro ed hed
      rcases Finset.mem_filter.mp hed with ⟨hedG, hedB, v, hvS, hved⟩
      induction ed using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := mem_edgeFinset.mp hedG
        have haB : a ∈ B := hedB a (Sym2.mem_mk_left a b)
        have hbB : b ∈ B := hedB b (Sym2.mem_mk_right a b)
        let ia := e.symm ⟨a, haB⟩
        let ib := e.symm ⟨b, hbB⟩
        have hia : (e ia).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, haB⟩)
        have hib : (e ib).val = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hbB⟩)
        have hadj' : G'.Adj ia ib := by dsimp [G']; rwa [hia, hib]
        refine ⟨s(ia, ib), ?_, by simp [hia, hib]⟩
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj', ?_⟩
        rcases Finset.mem_image.mp hvS with ⟨i₀, hi₀S', hi₀v⟩
        rw [Sym2.mem_iff] at hved
        rcases hved with rfl | rfl
        · refine ⟨ia, ?_, Sym2.mem_mk_left _ _⟩
          have : ia = i₀ := e.injective (Subtype.ext (hia.trans hi₀v.symm))
          rwa [this]
        · refine ⟨ib, ?_, Sym2.mem_mk_right _ _⟩
          have : ib = i₀ := e.injective (Subtype.ext (hib.trans hi₀v.symm))
          rwa [this]
  have himg_inj : Function.Injective (fun i : FinV B.card => (e i).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have himg_sdiff : (Finset.univ \ Y').image (fun i => (e i).val) = B \ Y := by
    ext v; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Y',
      Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(e i).prop, hi⟩
    · rintro ⟨hvB, hvY⟩
      refine ⟨e.symm ⟨v, hvB⟩, ?_, by simp⟩
      simp [hvY]
  refine ⟨G', Y', hY'_card, ⟨?_, ?_⟩, ?_⟩
  · -- Condition (1) of IsMassed G' Y' lam
    rw [hrho_eq, himg_sdiff]
    have hcard_eq : (Finset.univ \ Y').card = (B \ Y).card := by
      rw [← himg_sdiff, Finset.card_image_of_injective _ himg_inj]
    rw [hcard_eq]
    exact hM.2.1
  · -- Condition (2) of IsMassed G' Y' lam
    intro A' B' hsep' hY'A' hAB'lt
    let C : Finset V := A'.image (fun i => (e i).val)
    let D : Finset V := B'.image (fun i => (e i).val)
    have hCD_sep : IsSepIn G B C D := by
      refine ⟨?_, ?_⟩
      · ext v; simp only [Finset.mem_union, C, D, Finset.mem_image]
        constructor
        · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact (e i).prop
        · intro hvB
          have hmem : e.symm ⟨v, hvB⟩ ∈ A' ∪ B' := by rw [hsep'.1]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hmem with h1 | h2
          · left; exact ⟨e.symm ⟨v, hvB⟩, h1, by simp⟩
          · right; exact ⟨e.symm ⟨v, hvB⟩, h2, by simp⟩
      · intro u huB v hvB huv
        let iu := e.symm ⟨u, huB⟩
        let iv := e.symm ⟨v, hvB⟩
        have hadj' : G'.Adj iu iv := by dsimp [G', iu, iv]; simpa using huv
        rcases hsep'.2 iu iv hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨Finset.mem_image.mpr ⟨iu, h1, by simp [iu]⟩, Finset.mem_image.mpr ⟨iv, h2, by simp [iv]⟩⟩
        · right; exact ⟨Finset.mem_image.mpr ⟨iu, h1, by simp [iu]⟩, Finset.mem_image.mpr ⟨iv, h2, by simp [iv]⟩⟩
    have hYC : Y ⊆ C := by
      intro y hy
      have hi : e.symm ⟨y, hYB hy⟩ ∈ Y' := by simp [Y', hy]
      exact Finset.mem_image.mpr ⟨e.symm ⟨y, hYB hy⟩, hY'A' hi, by simp⟩
    have hCD_inter : C ∩ D = (A' ∩ B').image (fun i => (e i).val) :=
      (Finset.image_inter _ _ himg_inj).symm
    have hCD_sdiff : D \ C = (B' \ A').image (fun i => (e i).val) :=
      (Finset.image_sdiff _ _ himg_inj).symm
    have hCD_lt : (C ∩ D).card < Y.card := by
      rw [hCD_inter, Finset.card_image_of_injective _ himg_inj, ← hY'_card]; exact hAB'lt
    have hbound := hM.2.2 C D hCD_sep hYC hCD_lt
    rw [hrho_eq, ← hCD_sdiff]
    have hcard_s : (B' \ A').card = (D \ C).card := by
      rw [hCD_sdiff, Finset.card_image_of_injective _ himg_inj]
    rw [hcard_s]
    exact hbound
  · -- Lift IsXLinked G' Y' to IsLinkedIn G B Y
    intro hlink l s t hs ht hsinj htinj hdisj
    let s' : Fin l → FinV B.card := fun i => e.symm ⟨s i, hYB (hs i)⟩
    let t' : Fin l → FinV B.card := fun i => e.symm ⟨t i, hYB (ht i)⟩
    have hs' : ∀ i, s' i ∈ Y' := fun i => by simp [Y', s', hs i]
    have ht' : ∀ i, t' i ∈ Y' := fun i => by simp [Y', t', ht i]
    have hs'inj : Function.Injective s' := fun i j h => hsinj (congrArg Subtype.val (e.symm.injective h))
    have ht'inj : Function.Injective t' := fun i j h => htinj (congrArg Subtype.val (e.symm.injective h))
    have hst' : ∀ i j, s' i ≠ t' j := fun i j h => hdisj i j (congrArg Subtype.val (e.symm.injective h))
    obtain ⟨P, hPpath, _, hPdisj, hPY'⟩ := hlink l s' t' hs' ht' hs'inj ht'inj hst'
    let hom : G' →g G := ⟨fun i => (e i).val, fun h => h⟩
    have hsrc : ∀ i, hom (s' i) = s i := fun i => by simp [hom, s']
    have hdst : ∀ i, hom (t' i) = t i := fun i => by simp [hom, t']
    let Q (i : Fin l) : G.Walk (s i) (t i) := (P i).map hom |>.copy (hsrc i) (hdst i)
    have hQsup : ∀ i, (Q i).support = (P i).support.map (fun j => (e j).val) := fun i => by
      simp [Q, hom, Walk.support_copy, Walk.support_map]
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Walk.IsPath.mk' ?_
      rw [hQsup i]
      exact (hPpath i).support_nodup.map himg_inj
    · intro i v hv
      rw [hQsup i, List.mem_map] at hv
      rcases hv with ⟨j, _, rfl⟩
      exact (e j).prop
    · intro i j hij v hv1 hv2
      rw [hQsup i, List.mem_map] at hv1
      rw [hQsup j, List.mem_map] at hv2
      rcases hv1 with ⟨a, ha, rfl⟩
      rcases hv2 with ⟨b, hb, hba⟩
      have hab : a = b := himg_inj hba.symm
      exact hPdisj i j hij ha (hab ▸ hb)
    · intro i v hv hvY
      rw [hQsup i, List.mem_map] at hv
      rcases hv with ⟨j, hj, rfl⟩
      have hjY' : j ∈ Y' := by simp [Y', hvY]
      rcases hPY' i j hj hjY' with rfl | rfl
      · left; exact hsrc i
      · right; exact hdst i

/-- Helper: apply `linked_lift_clique` on any subset `A ∪ B` (without requiring `A ∪ B = univ`). -/
lemma linked_lift_clique_sub {V : Type*} [Fintype V] (G : SimpleGraph V) (A B X : Finset V)
    (hXA : X ⊆ A) (hBlink : IsLinkedIn G B (A ∩ B))
    (hAlink : IsLinkedIn (addClique G (A ∩ B)) A X) :
    IsLinkedIn G (A ∪ B) X := by
  let U := A ∪ B
  let e : FinV U.card ≃ ↥U :=
    ⟨fun i => U.equivFin.symm i.val, fun x => ⟨U.equivFin x⟩, fun ⟨i⟩ => by simp, fun x => by simp⟩
  have himg_inj : Function.Injective (fun i : FinV U.card => (e i).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  -- Restrict G to U (keeping only edges inside U, or simply transfer via e)
  let Gu : SimpleGraph (FinV U.card) := {
    Adj := fun i j => G.Adj (e i).val (e j).val
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun i h => G.loopless.irrefl _ h⟩
  }
  let Au : Finset (FinV U.card) := Finset.univ.filter (fun i => (e i).val ∈ A)
  let Bu : Finset (FinV U.card) := Finset.univ.filter (fun i => (e i).val ∈ B)
  let Xu : Finset (FinV U.card) := Finset.univ.filter (fun i => (e i).val ∈ X)
  have hAuBu : Au ∪ Bu = Finset.univ := by
    ext i; simp only [Au, Bu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp (e i).prop
  -- Notice: linked_lift_clique takes `hsep : IsSep Gu' Au Bu`, so keep edges in Au or Bu!
  let Gu' : SimpleGraph (FinV U.card) := {
    Adj := fun i j => Gu.Adj i j ∧ ((i ∈ Au ∧ j ∈ Au) ∨ (i ∈ Bu ∧ j ∈ Bu))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩)⟩⟩
    loopless := ⟨fun i ⟨h1, _⟩ => Gu.loopless.irrefl i h1⟩
  }
  have hsep : IsSep Gu' Au Bu := ⟨hAuBu, fun _ _ h => h.2⟩
  have hXuAu : Xu ⊆ Au := fun i hi => by
    simp only [Xu, Au, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hXA hi
  have hABu_eq : ∀ i, i ∈ Au ∩ Bu ↔ (e i).val ∈ A ∩ B := fun i => by
    simp [Au, Bu]
  -- Transfer hBlink to Gu' on Bu
  have hBlink' : IsLinkedIn Gu' Bu (Au ∩ Bu) := by
    intro l s t hs ht hsinj htinj hdisj
    let sV := fun i => (e (s i)).val
    let tV := fun i => (e (t i)).val
    obtain ⟨P, hPpath, hPB, hPdisj, hPS⟩ := hBlink l sV tV
      (fun i => (hABu_eq _).mp (hs i)) (fun i => (hABu_eq _).mp (ht i))
      (himg_inj.comp hsinj) (himg_inj.comp htinj)
      (fun i j h => hdisj i j (himg_inj h))
    -- Lift any G-walk in B to Gu'-walk in Bu
    have hwalk_lift : ∀ {u v : V} (w : G.Walk u v), (∀ z ∈ w.support, z ∈ B) →
        ∀ (iu iv : FinV U.card), (e iu).val = u → (e iv).val = v →
        ∃ w' : Gu'.Walk iu iv, w'.support.map (fun j => (e j).val) = w.support := by
      intro u v w
      induction w with
      | nil =>
        intro _ iu iv hu hv
        have heq : iu = iv := himg_inj (hu.trans hv.symm)
        subst heq
        exact ⟨Walk.nil, by simp [hu]⟩
      | @cons a c b hadj tail ih =>
        intro hB iu iv ha hb
        have haB : a ∈ B := hB a (Walk.start_mem_support _)
        have hcB : c ∈ B := hB c (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _))
        let ic : FinV U.card := e.symm ⟨c, Finset.mem_union_right _ hcB⟩
        have hic : (e ic).val = c := by simp [ic]
        have hadj' : Gu'.Adj iu ic := by
          refine ⟨by dsimp [Gu]; rwa [ha, hic], Or.inr ⟨?_, ?_⟩⟩
          · simp [Bu, ha, haB]
          · simp [Bu, hic, hcB]
        obtain ⟨wt, hwt⟩ := ih (fun z hz => hB z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)) ic iv hic hb
        exact ⟨Walk.cons hadj' wt, by simp [Walk.support_cons, ha, hwt]⟩
    have hex : ∀ i, ∃ w' : Gu'.Walk (s i) (t i), w'.support.map (fun j => (e j).val) = (P i).support :=
      fun i => hwalk_lift (P i) (hPB i) (s i) (t i) rfl rfl
    choose Q hQsup using hex
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Walk.IsPath.mk' ?_
      have hnd := (hPpath i).support_nodup
      rw [← hQsup i] at hnd
      exact List.Nodup.of_map _ hnd
    · intro i j hj
      have : (e j).val ∈ (P i).support := by rw [← hQsup i]; exact List.mem_map_of_mem hj
      simp [Bu, hPB i _ this]
    · intro i j hij x hx1 hx2
      have h1 : (e x).val ∈ (P i).support := by rw [← hQsup i]; exact List.mem_map_of_mem hx1
      have h2 : (e x).val ∈ (P j).support := by rw [← hQsup j]; exact List.mem_map_of_mem hx2
      exact hPdisj i j hij h1 h2
    · intro i x hx hxS
      have h1 : (e x).val ∈ (P i).support := by rw [← hQsup i]; exact List.mem_map_of_mem hx
      rcases hPS i _ h1 ((hABu_eq x).mp hxS) with h | h
      · left; exact himg_inj h
      · right; exact himg_inj h
  -- Transfer hAlink to addClique Gu' (Au ∩ Bu) on Au
  have hAlink' : IsLinkedIn (addClique Gu' (Au ∩ Bu)) Au Xu := by
    intro l s t hs ht hsinj htinj hdisj
    let sV := fun i => (e (s i)).val
    let tV := fun i => (e (t i)).val
    obtain ⟨P, hPpath, hPA, hPdisj, hPX⟩ := hAlink l sV tV
      (fun i => (Finset.mem_filter.mp (hs i)).2) (fun i => (Finset.mem_filter.mp (ht i)).2)
      (himg_inj.comp hsinj) (himg_inj.comp htinj)
      (fun i j h => hdisj i j (himg_inj h))
    have hwalk_lift : ∀ {u v : V} (w : (addClique G (A ∩ B)).Walk u v), (∀ z ∈ w.support, z ∈ A) →
        ∀ (iu iv : FinV U.card), (e iu).val = u → (e iv).val = v →
        ∃ w' : (addClique Gu' (Au ∩ Bu)).Walk iu iv, w'.support.map (fun j => (e j).val) = w.support := by
      intro u v w
      induction w with
      | nil =>
        intro _ iu iv hu hv
        have heq : iu = iv := himg_inj (hu.trans hv.symm)
        subst heq
        exact ⟨Walk.nil, by simp [hu]⟩
      | @cons a c b hadj tail ih =>
        intro hA iu iv ha hb
        have haA : a ∈ A := hA a (Walk.start_mem_support _)
        have hcA : c ∈ A := hA c (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _))
        let ic : FinV U.card := e.symm ⟨c, Finset.mem_union_left _ hcA⟩
        have hic : (e ic).val = c := by simp [ic]
        have hadj' : (addClique Gu' (Au ∩ Bu)).Adj iu ic := by
          rcases hadj with hG | ⟨hne, haS, hcS⟩
          · left; refine ⟨by dsimp [Gu]; rwa [ha, hic], Or.inl ⟨?_, ?_⟩⟩
            · simp [Au, ha, haA]
            · simp [Au, hic, hcA]
          · right; refine ⟨fun h => hne (ha.symm.trans (congrArg (fun j => (e j).val) h |>.trans hic)), ?_, ?_⟩
            · exact (hABu_eq iu).mpr (ha ▸ haS)
            · exact (hABu_eq ic).mpr (hic ▸ hcS)
        obtain ⟨wt, hwt⟩ := ih (fun z hz => hA z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)) ic iv hic hb
        exact ⟨Walk.cons hadj' wt, by simp [Walk.support_cons, ha, hwt]⟩
    have hex : ∀ i, ∃ w' : (addClique Gu' (Au ∩ Bu)).Walk (s i) (t i),
        w'.support.map (fun j => (e j).val) = (P i).support :=
      fun i => hwalk_lift (P i) (hPA i) (s i) (t i) rfl rfl
    choose Q hQsup using hex
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro i; refine Walk.IsPath.mk' ?_
      have hnd := (hPpath i).support_nodup; rw [← hQsup i] at hnd; exact List.Nodup.of_map _ hnd
    · intro i j hj
      have : (e j).val ∈ (P i).support := by rw [← hQsup i]; exact List.mem_map_of_mem hj
      simp [Au, hPA i _ this]
    · intro i j hij x hx1 hx2
      exact hPdisj i j hij (by rw [← hQsup i]; exact List.mem_map_of_mem hx1)
        (by rw [← hQsup j]; exact List.mem_map_of_mem hx2)
    · intro i x hx hxX
      have h1 : (e x).val ∈ (P i).support := by rw [← hQsup i]; exact List.mem_map_of_mem hx
      rcases hPX i _ h1 (Finset.mem_filter.mp hxX).2 with h | h
      · left; exact himg_inj h
      · right; exact himg_inj h
  -- Apply linked_lift_clique on Gu' and map back to G on A ∪ B!
  have hlift := linked_lift_clique Gu' Au Bu Xu hsep hXuAu hBlink' hAlink'
  intro l s t hs ht hsinj htinj hdisj
  let s' : Fin l → FinV U.card := fun i => e.symm ⟨s i, Finset.mem_union_left _ (hXA (hs i))⟩
  let t' : Fin l → FinV U.card := fun i => e.symm ⟨t i, Finset.mem_union_left _ (hXA (ht i))⟩
  obtain ⟨P, hPpath, _, hPdisj, hPX⟩ := hlift l s' t'
    (fun i => by simp [Xu, s', hs i]) (fun i => by simp [Xu, t', ht i])
    (fun i j h => hsinj (congrArg Subtype.val (e.symm.injective h)))
    (fun i j h => htinj (congrArg Subtype.val (e.symm.injective h)))
    (fun i j h => hdisj i j (congrArg Subtype.val (e.symm.injective h)))
  let hom : Gu' →g G := ⟨fun i => (e i).val, fun h => h.1⟩
  have hsrc : ∀ i, hom (s' i) = s i := fun i => by simp [hom, s']
  have hdst : ∀ i, hom (t' i) = t i := fun i => by simp [hom, t']
  let Q (i : Fin l) : G.Walk (s i) (t i) := (P i).map hom |>.copy (hsrc i) (hdst i)
  have hQsup : ∀ i, (Q i).support = (P i).support.map (fun j => (e j).val) := fun i => by
    simp [Q, hom, Walk.support_copy, Walk.support_map]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro i; refine Walk.IsPath.mk' ?_; rw [hQsup i]; exact (hPpath i).support_nodup.map himg_inj
  · intro i v hv; rw [hQsup i, List.mem_map] at hv; rcases hv with ⟨j, _, rfl⟩; exact (e j).prop
  · intro i j hij v hv1 hv2
    rw [hQsup i, List.mem_map] at hv1; rw [hQsup j, List.mem_map] at hv2
    rcases hv1 with ⟨a, ha, rfl⟩; rcases hv2 with ⟨b, hb, hba⟩
    exact hPdisj i j hij ha ((himg_inj hba.symm) ▸ hb)
  · intro i v hv hvX
    rw [hQsup i, List.mem_map] at hv; rcases hv with ⟨j, hj, rfl⟩
    rcases hPX i j hj (by simp [Xu, hvX]) with rfl | rfl
    · left; exact hsrc i
    · right; exact hdst i

/-- Helper: trimming `menger_or_min_sep` on an induced subgraph `G[A]`. -/
lemma menger_or_min_sep_in {V : Type*} [Fintype V] (G : SimpleGraph V) (A X Y : Finset V)
    (hXA : X ⊆ A) (hYA : Y ⊆ A) (k : ℕ) :
    (∃ P : Fin k → ABPath G X Y,
      (∀ i j : Fin k, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support) ∧
      (∀ i : Fin k, ∀ v ∈ (P i).walk.support, v ∈ A) ∧
      (∀ i : Fin k, ∀ v ∈ (P i).walk.support, v ∈ X → v = (P i).src) ∧
      (∀ i : Fin k, ∀ v ∈ (P i).walk.support, v ∈ Y → v = (P i).dst)) ∨
    (∃ L R : Finset V, IsSepIn G A L R ∧ X ⊆ L ∧ Y ⊆ R ∧ (L ∩ R).card < k ∧
      ∃ P : Fin (L ∩ R).card → ABPath G (L ∩ R) Y,
        (∀ i j, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support) ∧
        (∀ i, ∀ v ∈ (P i).walk.support, v ∈ R) ∧
        (∀ i, ∀ v ∈ (P i).walk.support, v ∈ L ∩ R → v = (P i).src) ∧
        (∀ i, ∀ v ∈ (P i).walk.support, v ∈ Y → v = (P i).dst)) := by
  let e : FinV A.card ≃ ↥A :=
    ⟨fun i => A.equivFin.symm i.val, fun x => ⟨A.equivFin x⟩, fun ⟨i⟩ => by simp, fun x => by simp⟩
  have himg_inj : Function.Injective (fun i : FinV A.card => (e i).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  let Ga : SimpleGraph (FinV A.card) := {
    Adj := fun i j => G.Adj (e i).val (e j).val
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun i h => G.loopless.irrefl _ h⟩
  }
  let hom : Ga →g G := ⟨fun i => (e i).val, fun h => h⟩
  let Xa : Finset (FinV A.card) := Finset.univ.filter (fun i => (e i).val ∈ X)
  let Ya : Finset (FinV A.card) := Finset.univ.filter (fun i => (e i).val ∈ Y)
  rcases menger_or_min_sep Ga Xa Ya k with ⟨P, hPdisj, hPX, hPY⟩ | ⟨La, Ra, hLR, hXLa, hYRa, hLRlt, hmin⟩
  · left
    let Q (i : Fin k) : ABPath G X Y := {
      src := (e (P i).src).val
      dst := (e (P i).dst).val
      src_mem := (Finset.mem_filter.mp (P i).src_mem).2
      dst_mem := (Finset.mem_filter.mp (P i).dst_mem).2
      walk := (P i).walk.map hom
      isPath := Walk.IsPath.mk' (by rw [Walk.support_map]; exact (P i).isPath.support_nodup.map himg_inj)
    }
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro i j hij v hv1 hv2
      simp only [Q, Walk.support_map, List.mem_map] at hv1 hv2
      rcases hv1 with ⟨a, ha, rfl⟩; rcases hv2 with ⟨b, hb, hba⟩
      exact hPdisj i j hij ha ((himg_inj hba.symm) ▸ hb)
    · intro i v hv
      simp only [Q, Walk.support_map, List.mem_map] at hv
      rcases hv with ⟨a, _, rfl⟩; exact (e a).prop
    · intro i v hv hvX
      simp only [Q, Walk.support_map, List.mem_map] at hv
      rcases hv with ⟨a, ha, rfl⟩
      exact congrArg (fun j => (e j).val) (hPX i a ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩))
    · intro i v hv hvY
      simp only [Q, Walk.support_map, List.mem_map] at hv
      rcases hv with ⟨a, ha, rfl⟩
      exact congrArg (fun j => (e j).val) (hPY i a ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩))
  · right
    -- Get |La ∩ Ra| disjoint trimmed (La ∩ Ra)-Ya paths in Ga (automatically staying in Ra!)
    obtain ⟨P, hPdisj, hPLR, hPY⟩ := menger_trimmed Ga (La ∩ Ra) Ya (La ∩ Ra).card hmin
    have hP_in_Ra : ∀ i, ∀ a ∈ (P i).walk.support, a ∈ Ra := by
      intro i a ha
      -- Walk starts at src ∈ La ∩ Ra, ends at dst ∈ Ya ⊆ Ra, and hits La ∩ Ra only at src!
      by_contra haRa
      -- Take suffix from a to dst: it starts outside Ra and ends in Ra, so it crosses La ∩ Ra!
      let suf := (P i).walk.dropUntil a ha
      have hsuf_sub : ∀ z ∈ suf.support, z ∈ (P i).walk.support :=
        fun z hz => Walk.support_dropUntil_subset_support _ ha hz
      -- Find an edge in suf leaving La \ Ra into Ra (actually any walk from a ∉ Ra to dst ∈ Ra hits La ∩ Ra!)
      have hhit : ∃ z ∈ suf.support, z ∈ La ∩ Ra := by
        have hwalk_cross : ∀ {u v : FinV A.card} (w : Ga.Walk u v), u ∉ Ra → v ∈ Ra →
            ∃ z ∈ w.support, z ∈ La ∩ Ra := by
          intro u v w
          induction w with
          | nil => intro h1 h2; exact False.elim (h1 h2)
          | @cons u c v hadj tail ih =>
            intro hu hv
            by_cases hc : c ∈ Ra
            · -- u ∉ Ra and c ∈ Ra with Ga.Adj u c ⇒ u, c ∈ La, so c ∈ La ∩ Ra!
              rcases hLR.2 u c hadj with ⟨_, hcLa⟩ | ⟨huRa, _⟩
              · exact ⟨c, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _),
                  Finset.mem_inter.mpr ⟨hcLa, hc⟩⟩
              · exact False.elim (hu huRa)
            · obtain ⟨z, hz, hzLR⟩ := ih hc hv
              exact ⟨z, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz, hzLR⟩
        exact hwalk_cross suf haRa (hYRa (P i).dst_mem)
      obtain ⟨z, hz_suf, hzLR⟩ := hhit
      have hz_eq : z = (P i).src := hPLR i z (hsuf_sub z hz_suf) hzLR
      -- Wait: a ≠ src (since src ∈ Ra and a ∉ Ra), yet src ∈ (dropUntil a).support, contradicting Nodup!
      have ha_ne : a ≠ (P i).src := fun h => haRa (h ▸ (Finset.mem_inter.mp (P i).src_mem).2)
      have htake := Walk.take_spec (P i).walk ha
      have hnd := (P i).isPath.support_nodup
      rw [← htake, Walk.support_append, List.nodup_append] at hnd
      have hsrc_in_take : (P i).src ∈ ((P i).walk.takeUntil a ha).support := Walk.start_mem_support _
      have hsrc_in_tail : (P i).src ∈ suf.support.tail := by
        have hmem : (P i).src ∈ suf.support := hz_eq ▸ hz_suf
        rw [← Walk.cons_tail_support suf, List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · exact False.elim (ha_ne h1.symm)
        · exact h2
      exact hnd.2.2 _ hsrc_in_take _ hsrc_in_tail rfl
    let L : Finset V := La.image (fun i => (e i).val)
    let R : Finset V := Ra.image (fun i => (e i).val)
    have hLR_inter : L ∩ R = (La ∩ Ra).image (fun i => (e i).val) :=
      (Finset.image_inter _ _ himg_inj).symm
    have hLR_card : (L ∩ R).card = (La ∩ Ra).card := by
      rw [hLR_inter, Finset.card_image_of_injective _ himg_inj]
    refine ⟨L, R, ?_, ?_, ?_, by rw [hLR_card]; exact hLRlt, ?_⟩
    · refine ⟨?_, ?_⟩
      · ext v; simp only [Finset.mem_union, L, R, Finset.mem_image]
        constructor
        · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact (e i).prop
        · intro hvA
          have : e.symm ⟨v, hvA⟩ ∈ La ∪ Ra := by rw [hLR.1]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h1 | h2
          · left; exact ⟨e.symm ⟨v, hvA⟩, h1, by simp⟩
          · right; exact ⟨e.symm ⟨v, hvA⟩, h2, by simp⟩
      · intro u huA v hvA huv
        let iu := e.symm ⟨u, huA⟩; let iv := e.symm ⟨v, hvA⟩
        rcases hLR.2 iu iv (by dsimp [Ga, iu, iv]; simpa using huv) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨Finset.mem_image.mpr ⟨iu, h1, by simp [iu]⟩, Finset.mem_image.mpr ⟨iv, h2, by simp [iv]⟩⟩
        · right; exact ⟨Finset.mem_image.mpr ⟨iu, h1, by simp [iu]⟩, Finset.mem_image.mpr ⟨iv, h2, by simp [iv]⟩⟩
    · intro x hx; exact Finset.mem_image.mpr ⟨e.symm ⟨x, hXA hx⟩, hXLa (by simp [Xa, hx]), by simp⟩
    · intro y hy; exact Finset.mem_image.mpr ⟨e.symm ⟨y, hYA hy⟩, hYRa (by simp [Ya, hy]), by simp⟩
    · let Q (i : Fin (L ∩ R).card) : ABPath G (L ∩ R) Y :=
        let i' : Fin (La ∩ Ra).card := Fin.cast hLR_card i
        { src := (e (P i').src).val
          dst := (e (P i').dst).val
          src_mem := by rw [hLR_inter]; exact Finset.mem_image_of_mem _ (P i').src_mem
          dst_mem := (Finset.mem_filter.mp (P i').dst_mem).2
          walk := (P i').walk.map hom
          isPath := Walk.IsPath.mk' (by rw [Walk.support_map]; exact (P i').isPath.support_nodup.map himg_inj) }
      refine ⟨Q, ?_, ?_, ?_, ?_⟩
      · intro i j hij v hv1 hv2
        simp only [Q, Walk.support_map, List.mem_map] at hv1 hv2
        rcases hv1 with ⟨a, ha, rfl⟩; rcases hv2 with ⟨b, hb, hba⟩
        have hij' : Fin.cast hLR_card i ≠ Fin.cast hLR_card j := fun h => hij (Fin.cast_injective _ h)
        exact hPdisj _ _ hij' ha ((himg_inj hba.symm) ▸ hb)
      · intro i v hv
        simp only [Q, Walk.support_map, List.mem_map] at hv
        rcases hv with ⟨a, ha, rfl⟩
        exact Finset.mem_image_of_mem _ (hP_in_Ra _ a ha)
      · intro i v hv hvLR
        simp only [Q, Walk.support_map, List.mem_map] at hv
        rcases hv with ⟨a, ha, rfl⟩
        rw [hLR_inter, Finset.mem_image] at hvLR
        rcases hvLR with ⟨a', ha', heq⟩
        have haa' : a = a' := himg_inj heq.symm
        exact congrArg (fun j => (e j).val) (hPLR _ a ha (haa' ▸ ha'))
      · intro i v hv hvY
        simp only [Q, Walk.support_map, List.mem_map] at hv
        rcases hv with ⟨a, ha, rfl⟩
        exact congrArg (fun j => (e j).val) (hPY _ a ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩))

/-! ### 2. Thomas–Wollan (2005) Theorem (`lam = 100 * k`) -/

/-- Add a single edge `u v` (`u ≠ v`) to `G`. -/
def addSingleEdge {V : Type*} (G : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm)
    (fun h2 => h2.elim (fun ⟨a, b⟩ => Or.inr (Or.inr ⟨b, a⟩)) (fun ⟨a, b⟩ => Or.inr (Or.inl ⟨b, a⟩)))⟩
  loopless := ⟨fun a h => h.elim (G.loopless.irrefl a)
    (fun h2 => h2.elim (fun ⟨h1, h2⟩ => huv (h1.symm.trans h2)) (fun ⟨h1, h2⟩ => huv (h2.symm.trans h1)))⟩

set_option maxHeartbeats 800000 in
/-- Thomas–Wollan Theorem (`lam = 100 * k`) on `FinV n`:
Every `(100 * k)`-massed pair `(G, X)` with `k ≥ 1` and `X.card ≤ 2 * k` is `X`-linked. -/
theorem thomas_wollan_massed_fin (k : ℕ) (hk : 1 ≤ k) :
    ∀ (n : ℕ) (G : SimpleGraph (FinV n)) (X : Finset (FinV n)),
      IsMassed G X (100 * k) → X.card ≤ 2 * k → IsXLinked G X := by
  set lam : ℕ := 100 * k
  -- Proof by contradiction using a minimal counterexample (min n, then min rho, then max subEdges G X)!
  by_contra hnot
  push Not at hnot
  let HasCexN (n : ℕ) : Prop :=
    ∃ (G : SimpleGraph (FinV n)) (X : Finset (FinV n)),
      IsMassed G X lam ∧ X.card ≤ 2 * k ∧ ¬ IsXLinked G X
  have hexN : ∃ n, HasCexN n := by
    rcases hnot with ⟨n, G, X, hM, hX, hnl⟩; exact ⟨n, G, X, hM, hX, hnl⟩
  let n : ℕ := Nat.find hexN
  have ih_n : ∀ m < n, ∀ (G' : SimpleGraph (FinV m)) (X' : Finset (FinV m)),
      IsMassed G' X' lam → X'.card ≤ 2 * k → IsXLinked G' X' := by
    intro m hm G' X' hM' hX'
    by_contra hnl'
    exact Nat.find_min hexN hm ⟨G', X', hM', hX', hnl'⟩
  -- Helper: any subset B of FinV n with B.card < n and IsMassedIn G' B Y lam (|Y| ≤ 2k) is linked!
  have ih_sub : ∀ (G' : SimpleGraph (FinV n)) (B Y : Finset (FinV n)),
      B.card < n → Y.card ≤ 2 * k → IsMassedIn G' B Y lam → IsLinkedIn G' B Y := by
    intro G' B Y hBlt hYle hM'
    obtain ⟨Gb, Yb, hYb_card, hMb, hlift⟩ := transfer_to_fin G' B Y lam hM'
    exact hlift (ih_n B.card hBlt Gb Yb hMb (hYb_card ▸ hYle))
  -- Now minimize rho G (univ \ X) at vertex count n
  let HasCexRho (r : ℕ) : Prop :=
    ∃ (G : SimpleGraph (FinV n)) (X : Finset (FinV n)),
      IsMassed G X lam ∧ X.card ≤ 2 * k ∧ ¬ IsXLinked G X ∧ rho G (Finset.univ \ X) = r
  have hexRho : ∃ r, HasCexRho r := by
    obtain ⟨G, X, hM, hX, hnl⟩ := Nat.find_spec hexN
    exact ⟨rho G (Finset.univ \ X), G, X, hM, hX, hnl, rfl⟩
  let r₀ : ℕ := Nat.find hexRho
  have ih_rho : ∀ (G' : SimpleGraph (FinV n)) (X' : Finset (FinV n)),
      IsMassed G' X' lam → X'.card ≤ 2 * k → rho G' (Finset.univ \ X') < r₀ → IsXLinked G' X' := by
    intro G' X' hM' hX' hrlt
    by_contra hnl'
    exact Nat.find_min hexRho hrlt ⟨G', X', hM', hX', hnl', rfl⟩
  -- Finally maximize subEdges G X (equivalently minimize n * n - subEdges G X)
  let HasCexGap (g : ℕ) : Prop :=
    ∃ (G : SimpleGraph (FinV n)) (X : Finset (FinV n)),
      IsMassed G X lam ∧ X.card ≤ 2 * k ∧ ¬ IsXLinked G X ∧
      rho G (Finset.univ \ X) = r₀ ∧ n * n - subEdges G X = g
  have hexGap : ∃ g, HasCexGap g := by
    obtain ⟨G, X, hM, hX, hnl, hr⟩ := Nat.find_spec hexRho
    exact ⟨n * n - subEdges G X, G, X, hM, hX, hnl, hr, rfl⟩
  let g₀ : ℕ := Nat.find hexGap
  obtain ⟨G, X, hM, hXcard, hNotLinked, hrho_eq, hgap_eq⟩ := Nat.find_spec hexGap
  have ih_edges : ∀ (G' : SimpleGraph (FinV n)),
      IsMassed G' X lam → rho G' (Finset.univ \ X) = r₀ → subEdges G X < subEdges G' X →
      IsXLinked G' X := by
    intro G' hM' hr' hlt
    by_contra hnl'
    have hsub_le : subEdges G' X ≤ n * n := by
      have h1 := two_mul_subEdges_le G' X
      have h2 : X.card ≤ n := by simpa [card_finV] using Finset.card_le_univ X
      have h3 : X.card * (X.card - 1) ≤ n * n := Nat.mul_le_mul h2 (le_trans (Nat.sub_le _ _) h2)
      omega
    have hglt : n * n - subEdges G' X < g₀ := by omega
    exact Nat.find_min hexGap hglt ⟨G', X, hM', hXcard, hnl', hr', rfl⟩

  -- Note: X is nonempty (otherwise IsXLinked G ∅ holds trivially!)
  have hX_ne : X.Nonempty := by
    by_contra hXemp
    rw [Finset.not_nonempty_iff_eq_empty] at hXemp
    apply hNotLinked
    intro l s t hs _ _ _ _
    cases l with
    | zero =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ l' => exact False.elim (by simpa [hXemp] using hs 0)

  -- #### Helper: Minimality of B inside any `G'` for Condition (2) failure
  have min_bad_sep : ∀ (G' : SimpleGraph (FinV n)) (U : Finset (FinV n)),
      X ⊆ U →
      (∃ C D : Finset (FinV n), IsSepIn G' U C D ∧ X ⊆ C ∧ (C ∩ D).card < X.card ∧
        lam * (D \ C).card < rhoIn G' U (D \ C)) →
      ∃ C D : Finset (FinV n), IsSepIn G' U C D ∧ X ⊆ C ∧ (C ∩ D).card < X.card ∧
        lam * (D \ C).card < rhoIn G' U (D \ C) ∧ (D \ C).Nonempty ∧
        IsMassedIn G' D (C ∩ D) lam := by
    intro G' U hXU hex
    let P (m : ℕ) : Prop :=
      ∃ C D : Finset (FinV n), IsSepIn G' U C D ∧ X ⊆ C ∧ (C ∩ D).card < X.card ∧
        lam * (D \ C).card < rhoIn G' U (D \ C) ∧ D.card = m
    have hexP : ∃ m, P m := by rcases hex with ⟨C, D, h1, h2, h3, h4⟩; exact ⟨D.card, C, D, h1, h2, h3, h4, rfl⟩
    obtain ⟨C, D, hCD_sep, hXC, hCD_lt, hCD_rho, hD_card⟩ := Nat.find_spec hexP
    have hDC_ne : (D \ C).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : rhoIn G' U (D \ C) = 0 := by unfold rhoIn; simp [hemp]
      omega
    refine ⟨C, D, hCD_sep, hXC, hCD_lt, hCD_rho, hDC_ne, Finset.inter_subset_right, ?_, ?_⟩
    · -- Condition (1) on (G'[D], C ∩ D)
      have hsdiff : D \ (C ∩ D) = D \ C := by ext z; simp
      rw [hsdiff, ← rhoIn_sep_right G' U C D hCD_sep]
      exact hCD_rho
    · -- Condition (2) on (G'[D], C ∩ D) by minimality of D.card
      intro C' D' hsep' hCDC' hCD'lt
      by_contra hbad; push Not at hbad
      have hC'D : C' ⊆ D := by rw [← hsep'.1]; exact Finset.subset_union_left
      have hD'D : D' ⊆ D := by rw [← hsep'.1]; exact Finset.subset_union_right
      have hCU : C ⊆ U := by rw [← hCD_sep.1]; exact Finset.subset_union_left
      have hDU : D ⊆ U := by rw [← hCD_sep.1]; exact Finset.subset_union_right
      -- Form separation (C ∪ C', D') of G'[U]
      have hsep_big : IsSepIn G' U (C ∪ C') D' := by
        refine ⟨?_, ?_⟩
        · rw [Finset.union_assoc, hsep'.1, hCD_sep.1]
        · intro u huU v hvU huv
          rcases hCD_sep.2 u huU v hvU huv with ⟨huC, hvC⟩ | ⟨huD, hvD⟩
          · left; exact ⟨Finset.mem_union_left _ huC, Finset.mem_union_left _ hvC⟩
          · rcases hsep'.2 u huD v hvD huv with ⟨huC', hvC'⟩ | ⟨huD', hvD'⟩
            · left; exact ⟨Finset.mem_union_right _ huC', Finset.mem_union_right _ hvC'⟩
            · right; exact ⟨huD', hvD'⟩
      have hinter_eq : (C ∪ C') ∩ D' = C' ∩ D' := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hzC | hzC', hzD'⟩
          · exact ⟨hCDC' (Finset.mem_inter.mpr ⟨hzC, hD'D hzD'⟩), hzD'⟩
          · exact ⟨hzC', hzD'⟩
        · rintro ⟨hzC', hzD'⟩; exact ⟨Or.inr hzC', hzD'⟩
      have hsdiff_eq : D' \ (C ∪ C') = D' \ C' := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        constructor
        · rintro ⟨hzD', _, hzC'⟩; exact ⟨hzD', hzC'⟩
        · rintro ⟨hzD', hzC'⟩
          exact ⟨hzD', fun hzC => hzC' (hCDC' (Finset.mem_inter.mpr ⟨hzC, hD'D hzD'⟩)), hzC'⟩
      have hD'_lt : D'.card < D.card := by
        have hle := Finset.card_le_card hD'D
        by_contra hge
        have heq_set : D' = D := Finset.eq_of_subset_of_card_le hD'D (by omega)
        have hsub_inter : C ∩ D ⊆ C' ∩ D' := Finset.subset_inter hCDC' (heq_set.symm ▸ Finset.inter_subset_right)
        have := Finset.card_le_card hsub_inter
        omega
      have hrho_big : rhoIn G' U (D' \ (C ∪ C')) = rhoIn G' D (D' \ C') := by
        rw [rhoIn_sep_right G' U (C ∪ C') D' hsep_big, hsdiff_eq, ← rhoIn_sep_right G' D C' D' hsep']
      exact Nat.find_min hexP (hD_card ▸ hD'_lt)
        ⟨C ∪ C', D', hsep_big, hXC.trans Finset.subset_union_left,
          by rw [hinter_eq]; exact lt_trans hCD'lt hCD_lt,
          by rw [hrho_big, hsdiff_eq]; exact hbad, rfl⟩

  -- #### Claim 2.1: No rigid separation `(A, B)` of `(G, X)` with `(A ∩ B).card < X.card`
  have claim21 : ∀ A B : Finset (FinV n), IsRigidSep G X A B → ¬ (A ∩ B).card < X.card := by
    by_contra hEx; push Not at hEx
    let P (m : ℕ) : Prop :=
      ∃ A B : Finset (FinV n), IsRigidSep G X A B ∧ (A ∩ B).card < X.card ∧ A.card = m
    have hexP : ∃ m, P m := by rcases hEx with ⟨A, B, hR, hlt⟩; exact ⟨A.card, A, B, hR, hlt, rfl⟩
    obtain ⟨A, B, ⟨hAB_sep, hXA, hBA_ne, hBlink⟩, hAB_lt, hA_card⟩ := Nat.find_spec hexP
    set S : Finset (FinV n) := A ∩ B
    set G₀ : SimpleGraph (FinV n) := addClique G S
    have hA_lt_n : A.card < n := by
      obtain ⟨b₀, hb₀⟩ := hBA_ne
      have hsub : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => (Finset.mem_sdiff.mp hb₀).2 (h.symm ▸ Finset.mem_univ b₀)⟩
      simpa [card_finV] using Finset.card_lt_card hsub
    -- Condition (1) holds for (G₀[A], X)
    have hcond1 : lam * (A \ X).card < rhoIn G₀ A (A \ X) := by
      have hpart := rhoIn_sep_add G Finset.univ A B X ((isSepIn_univ G A B).mpr hAB_sep) hXA
      rw [rhoIn_univ, rhoIn_univ] at hpart
      have hBA_le : rho G (B \ A) ≤ lam * (B \ A).card := hM.2 A B hAB_sep hXA hAB_lt
      have hcard_part : (Finset.univ \ X).card = (A \ X).card + (B \ A).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext z
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hzX
            have : z ∈ A ∪ B := by rw [hAB_sep.1]; exact Finset.mem_univ z
            by_cases hzA : z ∈ A
            · left; exact ⟨hzA, hzX⟩
            · right; rcases Finset.mem_union.mp this with h | h
              · exact False.elim (hzA h)
              · exact ⟨h, hzA⟩
          · rintro (⟨_, hzX⟩ | ⟨_, hzA⟩); exact hzX; exact fun hzX => hzA (hXA hzX)
        · rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hGA_gt : lam * (A \ X).card < rhoIn G A (A \ X) := by
        have hM1 := hM.1; rw [hpart, hcard_part, Nat.mul_add] at hM1; omega
      have hmono : rhoIn G A (A \ X) ≤ rhoIn G₀ A (A \ X) := by
        unfold rhoIn
        apply Finset.card_le_card
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, heA, heAX⟩
        refine Finset.mem_filter.mpr ⟨?_, heA, heAX⟩
        induction e using Sym2.ind with
        | _ u v => exact mem_edgeFinset.mpr (Or.inl (mem_edgeFinset.mp heG))
      omega
    -- (G₀[A], X) cannot be lam-massed, else minimality of n + linked_lift_clique gives IsXLinked G X!
    have hnotM₀ : ¬ IsMassedIn G₀ A X lam := by
      intro hM₀
      have hAlink : IsLinkedIn G₀ A X := ih_sub G₀ A X hA_lt_n hXcard hM₀
      have hGlink : IsLinkedIn G (A ∪ B) X := linked_lift_clique G A B X hAB_sep hXA hBlink hAlink
      rw [hAB_sep.1] at hGlink
      exact hNotLinked hGlink
    -- Hence (G₀[A], X) fails Condition (2)!
    have hfail2 : ∃ C D : Finset (FinV n), IsSepIn G₀ A C D ∧ X ⊆ C ∧ (C ∩ D).card < X.card ∧
        lam * (D \ C).card < rhoIn G₀ A (D \ C) := by
      unfold IsMassedIn at hnotM₀
      push Not at hnotM₀
      exact hnotM₀ hXA hcond1
    obtain ⟨C, D, hCD_sep, hXC, hCD_lt, hCD_rho, hDC_ne, hMD⟩ := min_bad_sep G₀ A hXA hfail2
    have hCA : C ⊆ A := by rw [← hCD_sep.1]; exact Finset.subset_union_left
    have hDA : D ⊆ A := by rw [← hCD_sep.1]; exact Finset.subset_union_right
    have hSA : S ⊆ A := Finset.inter_subset_left
    -- Since S is a clique in G₀ and S ⊆ A = C ∪ D, either S ⊆ C or S ⊆ D!
    have hS_split : S ⊆ C ∨ S ⊆ D := by
      by_contra hboth; push Not at hboth
      rw [Finset.not_subset, Finset.not_subset] at hboth
      rcases hboth with ⟨⟨s₁, hs₁S, hs₁C⟩, ⟨s₂, hs₂S, hs₂D⟩⟩
      have hs₁D : s₁ ∈ D := by
        rcases Finset.mem_union.mp (hCD_sep.1.symm ▸ hSA hs₁S) with h | h
        · exact False.elim (hs₁C h)
        · exact h
      have hs₂C : s₂ ∈ C := by
        rcases Finset.mem_union.mp (hCD_sep.1.symm ▸ hSA hs₂S) with h | h
        · exact h
        · exact False.elim (hs₂D h)
      have hne : s₁ ≠ s₂ := fun h => hs₁C (h ▸ hs₂C)
      have hadj : G₀.Adj s₁ s₂ := Or.inr ⟨hne, hs₁S, hs₂S⟩
      rcases hCD_sep.2 s₁ (hSA hs₁S) s₂ (hSA hs₂S) hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hs₁C h1
      · exact hs₂D h2
    rcases hS_split with hSC | hSD
    · -- Subcase S ⊆ C: (C ∪ B, D) violates Condition (2) of IsMassed G X lam!
      have hsepCB : IsSep G (C ∪ B) D := by
        refine ⟨?_, ?_⟩
        · rw [Finset.union_right_comm, hCD_sep.1, hAB_sep.1]
        · intro u v huv
          rcases hAB_sep.2 u v huv with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
          · rcases hCD_sep.2 u huA v hvA (Or.inl huv) with ⟨huC, hvC⟩ | ⟨huD, hvD⟩
            · left; exact ⟨Finset.mem_union_left _ huC, Finset.mem_union_left _ hvC⟩
            · right; exact ⟨huD, hvD⟩
          · left; exact ⟨Finset.mem_union_right _ huB, Finset.mem_union_right _ hvB⟩
      have hinter : (C ∪ B) ∩ D = C ∩ D := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hzC | hzB, hzD⟩
          · exact ⟨hzC, hzD⟩
          · exact ⟨hSC (Finset.mem_inter.mpr ⟨hDA hzD, hzB⟩), hzD⟩
        · rintro ⟨hzC, hzD⟩; exact ⟨Or.inl hzC, hzD⟩
      have hsdiff : D \ (C ∪ B) = D \ C := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        constructor
        · rintro ⟨hzD, hzC, _⟩; exact ⟨hzD, hzC⟩
        · rintro ⟨hzD, hzC⟩
          exact ⟨hzD, hzC, fun hzB => hzC (hSC (Finset.mem_inter.mpr ⟨hDA hzD, hzB⟩))⟩
      have hrho_eq_G : rhoIn G₀ A (D \ C) = rho G (D \ (C ∪ B)) := by
        rw [hsdiff]; unfold rhoIn rho
        congr 1; ext e; simp only [Finset.mem_filter]
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          constructor
          · rintro ⟨he₀, ⟨huA, hvA⟩, w, hwDC, hw⟩
            have hadjG : G.Adj u v := by
              rcases mem_edgeFinset.mp he₀ with hG | ⟨_, huS, hvS⟩
              · exact hG
              · rcases hw with rfl | rfl
                · exact False.elim ((Finset.mem_sdiff.mp hwDC).2 (hSC huS))
                · exact False.elim ((Finset.mem_sdiff.mp hwDC).2 (hSC hvS))
            exact ⟨mem_edgeFinset.mpr hadjG, w, hwDC, hw⟩
          · rintro ⟨heG, w, hwDC, hw⟩
            have hadjG : G.Adj u v := mem_edgeFinset.mp heG
            have hDuv : u ∈ D ∧ v ∈ D := by
              rcases hsepCB.2 u v hadjG with ⟨huCB, hvCB⟩ | ⟨huD, hvD⟩
              · rcases hw with rfl | rfl
                · exfalso; rcases Finset.mem_union.mp huCB with huC | huB
                  · exact (Finset.mem_sdiff.mp hwDC).2 huC
                  · exact (Finset.mem_sdiff.mp hwDC).2 (hSC (Finset.mem_inter.mpr ⟨hDA (Finset.mem_sdiff.mp hwDC).1, huB⟩))
                · exfalso; rcases Finset.mem_union.mp hvCB with hvC | hvB
                  · exact (Finset.mem_sdiff.mp hwDC).2 hvC
                  · exact (Finset.mem_sdiff.mp hwDC).2 (hSC (Finset.mem_inter.mpr ⟨hDA (Finset.mem_sdiff.mp hwDC).1, hvB⟩))
              · exact ⟨huD, hvD⟩
            exact ⟨mem_edgeFinset.mpr (Or.inl hadjG), ⟨hDA hDuv.1, hDA hDuv.2⟩, w, hwDC, hw⟩
      have hviol := hM.2 (C ∪ B) D hsepCB (hXC.trans Finset.subset_union_left) (by rw [hinter]; exact hCD_lt)
      rw [← hrho_eq_G, hsdiff] at hviol
      omega
    · -- Subcase S ⊆ D: (C, D ∪ B) is a rigid separation of (G, X) with C.card < A.card!
      have hD_lt_n : D.card < n := lt_of_le_of_lt (Finset.card_le_card hDA) hA_lt_n
      have hDlink : IsLinkedIn G₀ D (C ∩ D) := ih_sub G₀ D (C ∩ D) hD_lt_n (by omega) hMD
      have hDB_inter : D ∩ B = S := by
        ext z; simp only [Finset.mem_inter, S]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hDA h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hSD (Finset.mem_inter.mpr ⟨h1, h2⟩), h2⟩⟩
      have hDBlink : IsLinkedIn G (D ∪ B) (C ∩ D) := by
        apply linked_lift_clique_sub G D B (C ∩ D) Finset.inter_subset_right
        · rw [hDB_inter]; exact hBlink
        · rw [hDB_inter]; exact hDlink
      have hsepDB : IsSep G C (D ∪ B) := by
        refine ⟨?_, ?_⟩
        · rw [← Finset.union_assoc, hCD_sep.1, hAB_sep.1]
        · intro u v huv
          rcases hAB_sep.2 u v huv with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
          · rcases hCD_sep.2 u huA v hvA (Or.inl huv) with ⟨huC, hvC⟩ | ⟨huD, hvD⟩
            · left; exact ⟨huC, hvC⟩
            · right; exact ⟨Finset.mem_union_left _ huD, Finset.mem_union_left _ hvD⟩
          · right; exact ⟨Finset.mem_union_right _ huB, Finset.mem_union_right _ hvB⟩
      have hinterDB : C ∩ (D ∪ B) = C ∩ D := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hzC, hzD | hzB⟩
          · exact ⟨hzC, hzD⟩
          · exact ⟨hzC, hSD (Finset.mem_inter.mpr ⟨hCA hzC, hzB⟩)⟩
        · rintro ⟨hzC, hzD⟩; exact ⟨hzC, Or.inl hzD⟩
      have hDB_sdiff_ne : ((D ∪ B) \ C).Nonempty := by
        obtain ⟨d₀, hd₀⟩ := hDC_ne
        exact ⟨d₀, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hd₀).1, (Finset.mem_sdiff.mp hd₀).2⟩⟩
      have hC_lt_A : C.card < A.card := by
        obtain ⟨d₀, hd₀⟩ := hDC_ne
        have hss : C ⊂ A := Finset.ssubset_iff_subset_ne.mpr
          ⟨hCA, fun h => (Finset.mem_sdiff.mp hd₀).2 (h.symm ▸ hDA (Finset.mem_sdiff.mp hd₀).1)⟩
        exact Finset.card_lt_card hss
      exact Nat.find_min hexP (hA_card ▸ hC_lt_A)
        ⟨C, D ∪ B, ⟨hsepDB, hXC, hDB_sdiff_ne, by rw [hinterDB]; exact hDBlink⟩,
          by rw [hinterDB]; exact hCD_lt, rfl⟩

  -- #### Claim 2.2: No rigid separation `(A, B)` of `(G, X)` with `(A ∩ B).card = X.card`
  have claim22 : ∀ A B : Finset (FinV n), IsRigidSep G X A B → (A ∩ B).card ≠ X.card := by
    intro A B ⟨hAB_sep, hXA, hBA_ne, hBlink⟩ hAB_eq
    set S : Finset (FinV n) := A ∩ B
    rcases menger_or_min_sep_in G A X S hXA Finset.inter_subset_left X.card with
      ⟨P, hPdisj, hPA, hPX, hPS⟩ | ⟨L, R, hLR_sep, hXL, hSR, hLR_lt, P, hPdisj, hPR, hPLR, hPS⟩
    · -- |X| disjoint trimmed X-S paths in G[A] + IsLinkedIn G B S ⇒ IsXLinked G X!
      have hGlink : IsLinkedIn G (A ∪ B) X :=
        linked_via_disjoint_paths G X S A B
          ⟨P, hPdisj, hPA, hPX, fun i v hv hvB => hPS i v hv (Finset.mem_inter.mpr ⟨hPA i v hv, hvB⟩)⟩
          (fun T hTS _ => isLinkedIn_mono_terminals hTS hBlink)
      rw [hAB_sep.1] at hGlink
      exact hNotLinked hGlink
    · -- Separation (L, R ∪ B) is rigid of order |L ∩ R| < |X|, contradicting Claim 2.1!
      have hLA : L ⊆ A := by rw [← hLR_sep.1]; exact Finset.subset_union_left
      have hRA : R ⊆ A := by rw [← hLR_sep.1]; exact Finset.subset_union_right
      have hRBlink : IsLinkedIn G (R ∪ B) (L ∩ R) :=
        linked_via_disjoint_paths G (L ∩ R) S R B
          ⟨P, hPdisj, hPR, hPLR, fun i v hv hvB => hPS i v hv (Finset.mem_inter.mpr ⟨hRA (hPR i v hv), hvB⟩)⟩
          (fun T hTS _ => isLinkedIn_mono_terminals hTS hBlink)
      have hsepRB : IsSep G L (R ∪ B) := by
        refine ⟨?_, ?_⟩
        · rw [← Finset.union_assoc, hLR_sep.1, hAB_sep.1]
        · intro u v huv
          rcases hAB_sep.2 u v huv with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
          · rcases hLR_sep.2 u huA v hvA huv with ⟨huL, hvL⟩ | ⟨huR, hvR⟩
            · left; exact ⟨huL, hvL⟩
            · right; exact ⟨Finset.mem_union_left _ huR, Finset.mem_union_left _ hvR⟩
          · right; exact ⟨Finset.mem_union_right _ huB, Finset.mem_union_right _ hvB⟩
      have hinterRB : L ∩ (R ∪ B) = L ∩ R := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hzL, hzR | hzB⟩
          · exact ⟨hzL, hzR⟩
          · exact ⟨hzL, hSR (Finset.mem_inter.mpr ⟨hLA hzL, hzB⟩)⟩
        · rintro ⟨hzL, hzR⟩; exact ⟨hzL, Or.inl hzR⟩
      have hRB_ne : ((R ∪ B) \ L).Nonempty := by
        obtain ⟨b₀, hb₀⟩ := hBA_ne
        exact ⟨b₀, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hb₀).1,
          fun h => (Finset.mem_sdiff.mp hb₀).2 (hLA h)⟩⟩
      exact claim21 L (R ∪ B) ⟨hsepRB, hXL, hRB_ne, by rw [hinterRB]; exact hRBlink⟩
        (by rw [hinterRB]; exact hLR_lt)

  -- #### Maximality of `subEdges G X`: every `u ∈ X` has at most one non-neighbor in `X \ {u}`
  have at_most_one_nonadj_in_X : ∀ u ∈ X,
      (X.filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).card ≤ 1 := by
    -- Pick a single failing linkage request (l, s₀, t₀) in (G, X)!
    have hfail := hNotLinked
    unfold IsXLinked IsLinkedIn at hfail
    push Not at hfail
    rcases hfail with ⟨l, s₀, t₀, hs₀, ht₀, hs₀inj, ht₀inj, hst₀disj, hno_paths⟩
    -- Any non-edge {u, w} in X MUST equal {s₀ i, t₀ i} for some i!
    have hnonedge_pair : ∀ u ∈ X, ∀ w ∈ X, u ≠ w → ¬ G.Adj u w →
        ∃ i : Fin l, (u = s₀ i ∧ w = t₀ i) ∨ (u = t₀ i ∧ w = s₀ i) := by
      intro u huX w hwX huw hnotadj
      let G' := addSingleEdge G u w huw
      have hrho_same : ∀ S : Finset (FinV n), Disjoint S X → rho G' S = rho G S := by
        intro S hdisj
        unfold rho; congr 1; ext e; simp only [Finset.mem_filter]
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
          constructor
          · rintro ⟨h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, z, hzS, rfl | rfl⟩
            · exact ⟨h1, z, hzS, Or.inl rfl⟩
            · exact ⟨h1, z, hzS, Or.inr rfl⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj hzS huX)
            · exact False.elim (Finset.disjoint_left.mp hdisj hzS hwX)
            · exact False.elim (Finset.disjoint_left.mp hdisj hzS hwX)
            · exact False.elim (Finset.disjoint_left.mp hdisj hzS huX)
          · rintro ⟨h1, z, hzS, hz⟩
            exact ⟨Or.inl h1, z, hzS, hz⟩
      have hrho' : rho G' (Finset.univ \ X) = r₀ := by
        rw [hrho_same _ Finset.sdiff_disjoint, hrho_eq]
      have hM' : IsMassed G' X lam := by
        refine ⟨?_, ?_⟩
        · rw [hrho', ← hrho_eq]; exact hM.1
        · intro A B hsep' hXA hABlt
          have hsepG : IsSep G A B := ⟨hsep'.1, fun a b hab => hsep'.2 a b (Or.inl hab)⟩
          have hdisj : Disjoint (B \ A) X := by
            rw [Finset.disjoint_left]; intro z hz1 hz2; exact (Finset.mem_sdiff.mp hz1).2 (hXA hz2)
          rw [hrho_same _ hdisj]
          exact hM.2 A B hsepG hXA hABlt
      have hsub_gt : subEdges G X < subEdges G' X := by
        unfold subEdges
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun heq => ?_⟩
        · rcases Finset.mem_filter.mp he with ⟨heG, heX⟩
          refine Finset.mem_filter.mpr ⟨?_, heX⟩
          induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (Or.inl (mem_edgeFinset.mp heG))
        · have hmem : s(u, w) ∈ G'.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ X) := by
            refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
            intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
          rw [← heq] at hmem
          exact hnotadj (mem_edgeFinset.mp (Finset.mem_filter.mp hmem).1)
      have hlink' : IsXLinked G' X := ih_edges G' hM' hrho' hsub_gt
      obtain ⟨P, hPpath, _, hPdisj, hPX⟩ := hlink' l s₀ t₀ hs₀ ht₀ hs₀inj ht₀inj hst₀disj
      -- Some path P i MUST use the added edge {u, w}!
      have huses : ∃ i : Fin l, u ∈ (P i).support ∧ w ∈ (P i).support := by
        by_contra hnone; push Not at hnone
        -- Every P i avoids {u, w} as an edge, so it is a walk in G!
        have hlift_G : ∀ i : Fin l, ∃ q : G.Walk (s₀ i) (t₀ i), q.support = (P i).support := by
          intro i
          have hwalk_G : ∀ {a b : FinV n} (p : G'.Walk a b),
              (¬ (u ∈ p.support ∧ w ∈ p.support)) → ∃ q : G.Walk a b, q.support = p.support := by
            intro a b p
            induction p with
            | nil => intro _; exact ⟨Walk.nil, rfl⟩
            | @cons a c b hadj tail ih =>
              intro hno
              have hadjG : G.Adj a c := by
                rcases hadj with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hG
                · exfalso; exact hno ⟨Walk.start_mem_support _, by rw [Walk.support_cons]; right; exact Walk.start_mem_support _⟩
                · exfalso; exact hno ⟨by rw [Walk.support_cons]; right; exact Walk.start_mem_support _, Walk.start_mem_support _⟩
              have hno' : ¬ (u ∈ tail.support ∧ w ∈ tail.support) := fun ⟨h1, h2⟩ =>
                hno ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
              obtain ⟨qt, hqt⟩ := ih hno'
              exact ⟨Walk.cons hadjG qt, by simp [hqt]⟩
          exact hwalk_G (P i) (fun ⟨hu, hw⟩ => hnone i hu hw)
        choose Q hQsup using hlift_G
        obtain ⟨i, v, hv, hvX, hns, hnt⟩ := hno_paths Q
          (fun i => Walk.IsPath.mk' (by rw [hQsup i]; exact (hPpath i).support_nodup))
          (fun _ _ _ => Finset.mem_univ _)
          (fun i j hij v h1 h2 => hPdisj i j hij (hQsup i ▸ h1) (hQsup j ▸ h2))
        rcases hPX i v (hQsup i ▸ hv) hvX with h | h
        · exact hns h
        · exact hnt h
      rcases huses with ⟨i, hui, hwi⟩
      rcases hPX i u hui huX with rfl | rfl <;> rcases hPX i w hwi hwX with h2 | h2
      · exact False.elim (huw h2.symm)
      · exact ⟨i, Or.inl ⟨rfl, h2⟩⟩
      · exact ⟨i, Or.inr ⟨rfl, h2⟩⟩
      · exact False.elim (huw h2.symm)
    intro u huX
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    rcases Finset.mem_filter.mp hw₁ with ⟨hw₁X, hw₁ne, hw₁na⟩
    rcases Finset.mem_filter.mp hw₂ with ⟨hw₂X, hw₂ne, hw₂na⟩
    obtain ⟨i₁, hi₁⟩ := hnonedge_pair u huX w₁ hw₁X hw₁ne.symm hw₁na
    obtain ⟨i₂, hi₂⟩ := hnonedge_pair u huX w₂ hw₂X hw₂ne.symm hw₂na
    rcases hi₁ with ⟨h1u, h1w⟩ | ⟨h1u, h1w⟩ <;> rcases hi₂ with ⟨h2u, h2w⟩ | ⟨h2u, h2w⟩
    · have : i₁ = i₂ := hs₀inj (h1u.symm.trans h2u)
      rw [h1w, h2w, this]
    · exact False.elim (hst₀disj i₁ i₂ (h1u.symm.trans h2u))
    · exact False.elim (hst₀disj i₂ i₁ (h2u.symm.trans h1u))
    · have : i₁ = i₂ := ht₀inj (h1u.symm.trans h2u)
      rw [h1w, h2w, this]

  -- #### Claim 2.3: Every edge `u v` with `v ∉ X` has `≥ lam - 1` common neighbors
  have claim23 : ∀ u v : FinV n, G.Adj u v → v ∉ X →
      lam - 1 ≤ (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card := by
    intro u v huv hvX
    set V' : Finset (FinV n) := Finset.univ.erase v
    set Gc : SimpleGraph (FinV n) := contractEdgeGraph G u v
    have hV'_lt : V'.card < n := by
      have : V'.card = n - 1 := by simp [V', card_finV]
      have hn_pos : 0 < n := by rw [← card_finV n]; exact Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    have hXV' : X ⊆ V' := fun x hx => Finset.mem_erase.mpr ⟨fun h => hvX (h ▸ hx), Finset.mem_univ x⟩
    have hu_ne_v : u ≠ v := G.ne_of_adj huv
    -- (Gc[V'], X) cannot be linked (else linked_lift_contract gives IsXLinked G X)!
    have hnot_link_c : ¬ IsLinkedIn Gc V' X := by
      intro hlc
      have hGlink := linked_lift_contract G u v V' X huv hvX (Finset.notMem_erase v Finset.univ) hlc
      have hins : insert v V' = Finset.univ := Finset.insert_erase (Finset.mem_univ v)
      rw [hins] at hGlink
      exact hNotLinked hGlink
    -- Hence (Gc[V'], X) is NOT lam-massed!
    have hnotM_c : ¬ IsMassedIn Gc V' X lam := fun hMc =>
      hnot_link_c (ih_sub Gc V' X hV'_lt hXcard hMc)
    -- Show (Gc[V'], X) MUST satisfy Condition (2)!
    have hcond2_c : ∀ C D : Finset (FinV n), IsSepIn Gc V' C D → X ⊆ C → (C ∩ D).card < X.card →
        rhoIn Gc V' (D \ C) ≤ lam * (D \ C).card := by
      by_contra hfail2; push Not at hfail2
      obtain ⟨C, D, hCD_sep, hXC, hCD_lt, hCD_rho, hDC_ne, hMD⟩ := min_bad_sep Gc V' hXV' hfail2
      have hCV' : C ⊆ V' := by rw [← hCD_sep.1]; exact Finset.subset_union_left
      have hDV' : D ⊆ V' := by rw [← hCD_sep.1]; exact Finset.subset_union_right
      have hD_lt_n : D.card < n := lt_of_le_of_lt (Finset.card_le_card hDV') hV'_lt
      have hDlink : IsLinkedIn Gc D (C ∩ D) := ih_sub Gc D (C ∩ D) hD_lt_n (by omega) hMD
      have hvC : v ∉ C := fun h => (Finset.mem_erase.mp (hCV' h)).1 rfl
      have hvD : v ∉ D := fun h => (Finset.mem_erase.mp (hDV' h)).1 rfl
      by_cases huD : u ∈ D
      · by_cases huC : u ∈ C
        · -- Subcase u ∈ C ∩ D: lift to separation (insert v C, insert v D) of G!
          let Astar := insert v C
          let Bstar := insert v D
          have hsepAB : IsSep G Astar Bstar := by
            refine ⟨?_, ?_⟩
            · ext z; simp only [Astar, Bstar, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
              by_cases hz : z = v
              · left; left; exact hz
              · have : z ∈ C ∪ D := by rw [hCD_sep.1]; exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
                rcases Finset.mem_union.mp this with h1 | h2
                · left; right; exact h1
                · right; right; exact h2
            · intro a b hab
              by_cases ha : a = v
              · subst a
                have hb_ne : b ≠ v := (G.ne_of_adj hab).symm
                by_cases hbu : b = u
                · subst b; left; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem huC⟩
                · have hadjc : Gc.Adj u b := ⟨hu_ne_v, hb_ne, Ne.symm hbu, Or.inr (Or.inl ⟨rfl, hab⟩)⟩
                  have huV' : u ∈ V' := Finset.mem_erase.mpr ⟨hu_ne_v, Finset.mem_univ _⟩
                  have hbV' : b ∈ V' := Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩
                  rcases hCD_sep.2 u huV' b hbV' hadjc with ⟨_, hbC⟩ | ⟨_, hbD⟩
                  · left; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hbC⟩
                  · right; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hbD⟩
              · by_cases hb : b = v
                · subst b
                  by_cases hau : a = u
                  · subst a; left; exact ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_self _ _⟩
                  · have hadjc : Gc.Adj u a := ⟨hu_ne_v, ha, Ne.symm hau, Or.inr (Or.inl ⟨rfl, hab.symm⟩)⟩
                    have huV' : u ∈ V' := Finset.mem_erase.mpr ⟨hu_ne_v, Finset.mem_univ _⟩
                    have haV' : a ∈ V' := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
                    rcases hCD_sep.2 u huV' a haV' hadjc with ⟨_, haC⟩ | ⟨_, haD⟩
                    · left; exact ⟨Finset.mem_insert_of_mem haC, Finset.mem_insert_self _ _⟩
                    · right; exact ⟨Finset.mem_insert_of_mem haD, Finset.mem_insert_self _ _⟩
                · have hadjc : Gc.Adj a b := ⟨ha, hb, G.ne_of_adj hab, Or.inl hab⟩
                  rcases hCD_sep.2 a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
                    b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) hadjc with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
                  · right; exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
          have hinterAB : Astar ∩ Bstar = insert v (C ∩ D) := by
            ext z; simp only [Astar, Bstar, Finset.mem_inter, Finset.mem_insert]; tauto
          have hAB_le_X : (Astar ∩ Bstar).card ≤ X.card := by
            rw [hinterAB, Finset.card_insert_of_notMem (fun h => hvC (Finset.mem_inter.mp h).1)]
            omega
          have hBA_eq : Bstar \ Astar = D \ C := by
            ext z; simp only [Astar, Bstar, Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨rfl | hzD, hnv, hzC⟩
              · exact False.elim (hnv rfl)
              · exact ⟨hzD, hzC⟩
            · rintro ⟨hzD, hzC⟩
              exact ⟨Or.inr hzD, fun h => hvD (h ▸ hzD), hzC⟩
          -- Every Gc-edge touching D \ C comes from at least one G-edge touching D \ C!
          have hrho_le : rhoIn Gc V' (D \ C) ≤ rho G (Bstar \ Astar) := by
            rw [hBA_eq]; unfold rhoIn rho
            -- Inject each e ∈ E_c(D \ C) into E_G(D \ C): if G-edge keep it, else e = s(u, d) with d ∈ D \ C and G.Adj v d ⇒ map to s(v, d)!
            let Ec := Gc.edgeFinset.filter (fun e => (∀ z ∈ e, z ∈ V') ∧ ∃ z ∈ D \ C, z ∈ e)
            let Eg := G.edgeFinset.filter (fun e => ∃ z ∈ D \ C, z ∈ e)
            let mapE (e : Sym2 (FinV n)) : Sym2 (FinV n) :=
              if e ∈ G.edgeFinset then e
              else if h : ∃ d ∈ D \ C, e = s(u, d) then s(v, Classical.choose h) else e
            apply Finset.card_le_card_of_injOn mapE
            · intro e he
              simp only [Finset.mem_coe, Finset.mem_filter] at he ⊢
              rcases he with ⟨hec, _, d, hdDC, hde⟩
              dsimp only [mapE]
              by_cases hG : e ∈ G.edgeFinset
              · rw [if_pos hG]; exact ⟨hG, d, hdDC, hde⟩
              · rw [if_neg hG]
                -- Since e ∈ Gc.edgeFinset \ G.edgeFinset and d ∈ e ∩ (D \ C), e must be s(u, d)!
                have hex_d : ∃ d' ∈ D \ C, e = s(u, d') := by
                  induction e using Sym2.ind with
                  | _ a b =>
                    have hadjc : Gc.Adj a b := mem_edgeFinset.mp hec
                    have hnotG : ¬ G.Adj a b := fun h => hG (mem_edgeFinset.mpr h)
                    rcases hadjc.2.2.2 with h | ⟨rfl, hvb⟩ | ⟨rfl, hva⟩
                    · exact False.elim (hnotG h)
                    · rw [Sym2.mem_iff] at hde
                      rcases hde with rfl | rfl
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                      · exact ⟨d, hdDC, rfl⟩
                    · rw [Sym2.mem_iff] at hde
                      rcases hde with rfl | rfl
                      · exact ⟨d, hdDC, Sym2.eq_swap⟩
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                rw [dif_pos hex_d]
                set d' := Classical.choose hex_d
                have hd'_spec := Classical.choose_spec hex_d
                have hvd' : G.Adj v d' := by
                  have h' : Gc.Adj u d' := by
                    have := mem_edgeFinset.mp hec; rwa [hd'_spec.2] at this
                  have hnotG' : ¬ G.Adj u d' := fun h => hG (hd'_spec.2 ▸ mem_edgeFinset.mpr h)
                  rcases h'.2.2.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
                  · exact False.elim (hnotG' h1)
                  · exact h2
                  · exact False.elim (h'.2.2.1 h3.symm)
                exact ⟨mem_edgeFinset.mpr hvd', d', hd'_spec.1, Sym2.mem_mk_right v d'⟩
            · intro e₁ he₁ e₂ he₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
              dsimp only [mapE] at heq
              by_cases hG1 : e₁ ∈ G.edgeFinset <;> by_cases hG2 : e₂ ∈ G.edgeFinset
              · rw [if_pos hG1, if_pos hG2] at heq; exact heq
              · -- mapE e₁ = e₁ has no v (since ∀ z ∈ e₁, z ∈ V'), while mapE e₂ = s(v, d') contains v!
                exfalso
                rw [if_pos hG1, if_neg hG2] at heq
                have hex2 : ∃ d' ∈ D \ C, e₂ = s(u, d') := by
                  rcases he₂ with ⟨hec, _, d, hdDC, hde⟩
                  induction e₂ using Sym2.ind with
                  | _ a b =>
                    rcases (mem_edgeFinset.mp hec).2.2.2 with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact False.elim (hG2 (mem_edgeFinset.mpr h))
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                      · exact ⟨d, hdDC, rfl⟩
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact ⟨d, hdDC, Sym2.eq_swap⟩
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                rw [dif_pos hex2] at heq
                have hv_in : v ∈ e₁ := heq.symm ▸ Sym2.mem_mk_left v _
                exact (Finset.mem_erase.mp (he₁.2.1 v hv_in)).1 rfl
              · exfalso
                rw [if_neg hG1, if_pos hG2] at heq
                have hex1 : ∃ d' ∈ D \ C, e₁ = s(u, d') := by
                  rcases he₁ with ⟨hec, _, d, hdDC, hde⟩
                  induction e₁ using Sym2.ind with
                  | _ a b =>
                    rcases (mem_edgeFinset.mp hec).2.2.2 with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact False.elim (hG1 (mem_edgeFinset.mpr h))
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                      · exact ⟨d, hdDC, rfl⟩
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact ⟨d, hdDC, Sym2.eq_swap⟩
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                rw [dif_pos hex1] at heq
                have hv_in : v ∈ e₂ := heq ▸ Sym2.mem_mk_left v _
                exact (Finset.mem_erase.mp (he₂.2.1 v hv_in)).1 rfl
              · rw [if_neg hG1, if_neg hG2] at heq
                have hex1 : ∃ d' ∈ D \ C, e₁ = s(u, d') := by
                  rcases he₁ with ⟨hec, _, d, hdDC, hde⟩
                  induction e₁ using Sym2.ind with
                  | _ a b =>
                    rcases (mem_edgeFinset.mp hec).2.2.2 with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact False.elim (hG1 (mem_edgeFinset.mpr h))
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                      · exact ⟨d, hdDC, rfl⟩
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact ⟨d, hdDC, Sym2.eq_swap⟩
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                have hex2 : ∃ d' ∈ D \ C, e₂ = s(u, d') := by
                  rcases he₂ with ⟨hec, _, d, hdDC, hde⟩
                  induction e₂ using Sym2.ind with
                  | _ a b =>
                    rcases (mem_edgeFinset.mp hec).2.2.2 with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact False.elim (hG2 (mem_edgeFinset.mpr h))
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                      · exact ⟨d, hdDC, rfl⟩
                    · rw [Sym2.mem_iff] at hde; rcases hde with rfl | rfl
                      · exact ⟨d, hdDC, Sym2.eq_swap⟩
                      · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 huC)
                rw [dif_pos hex1, dif_pos hex2] at heq
                set d₁ := Classical.choose hex1; set d₂ := Classical.choose hex2
                have h1 := Classical.choose_spec hex1; have h2 := Classical.choose_spec hex2
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hd12⟩ | ⟨hv1, _⟩
                · have hd12' : Classical.choose hex1 = Classical.choose hex2 := hd12
                  rw [h1.2, h2.2, hd12']
                · exact False.elim (hvD (hv1 ▸ (Finset.mem_sdiff.mp h2.1).1))
          have hrho_gt : lam * (Bstar \ Astar).card < rho G (Bstar \ Astar) := by
            rw [hBA_eq]; exact lt_of_lt_of_le hCD_rho (hBA_eq ▸ hrho_le)
          -- Check: Bstar.card < n! Otherwise Bstar = univ ⇒ X ⊆ Astar = Astar ∩ Bstar, contradicting |Astar ∩ Bstar| ≤ |X| with v ∈ Astar ∩ Bstar \ X!
          have hBstar_lt : Bstar.card < n := by
            by_contra hge
            have hBuniv : Bstar = Finset.univ := Finset.eq_univ_of_card Bstar (by
              have := Finset.card_le_univ Bstar; rw [card_finV] at this ⊢; omega)
            have hXsub : X ⊆ Astar ∩ Bstar := Finset.subset_inter (hXC.trans (Finset.subset_insert v C))
              (by rw [hBuniv]; exact Finset.subset_univ _)
            have hv_in : v ∈ (Astar ∩ Bstar) \ X :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hvX⟩
            have hss : X ⊂ Astar ∩ Bstar := Finset.ssubset_iff_subset_ne.mpr
              ⟨hXsub, fun h => hvX (h ▸ (Finset.mem_sdiff.mp hv_in).1)⟩
            have := Finset.card_lt_card hss
            omega
          -- (G[Bstar], Astar ∩ Bstar) IS lam-massed!
          have hMBstar : IsMassedIn G Bstar (Astar ∩ Bstar) lam := by
            refine ⟨Finset.inter_subset_right, ?_, ?_⟩
            · have hsdiff : Bstar \ (Astar ∩ Bstar) = Bstar \ Astar := by ext z; simp
              rw [hsdiff, ← rhoIn_sep_right G Finset.univ Astar Bstar ((isSepIn_univ G Astar Bstar).mpr hsepAB),
                rhoIn_univ]
              exact hrho_gt
            · intro C' D' hsep' hAB_C' hCD'lt
              have hD'B : D' ⊆ Bstar := by rw [← hsep'.1]; exact Finset.subset_union_right
              have hsep_big : IsSep G (Astar ∪ C') D' := by
                refine ⟨?_, ?_⟩
                · rw [Finset.union_assoc, hsep'.1, hsepAB.1]
                · intro a b hab
                  rcases hsepAB.2 a b hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
                  · rcases hsep'.2 a h1 b h2 hab with ⟨h3, h4⟩ | ⟨h3, h4⟩
                    · left; exact ⟨Finset.mem_union_right _ h3, Finset.mem_union_right _ h4⟩
                    · right; exact ⟨h3, h4⟩
              have hinter_big : (Astar ∪ C') ∩ D' = C' ∩ D' := by
                ext z; simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨hzA | hzC', hzD'⟩
                  · exact ⟨hAB_C' (Finset.mem_inter.mpr ⟨hzA, hD'B hzD'⟩), hzD'⟩
                  · exact ⟨hzC', hzD'⟩
                · rintro ⟨hzC', hzD'⟩; exact ⟨Or.inr hzC', hzD'⟩
              have hsdiff_big : D' \ (Astar ∪ C') = D' \ C' := by
                ext z; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
                constructor
                · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
                · rintro ⟨h1, h3⟩; exact ⟨h1, fun hzA => h3 (hAB_C' (Finset.mem_inter.mpr ⟨hzA, hD'B h1⟩)), h3⟩
              have hrho_eq' : rhoIn G Bstar (D' \ C') = rho G (D' \ (Astar ∪ C')) := by
                rw [rhoIn_sep_right G Bstar C' D' hsep', ← hsdiff_big,
                  ← rhoIn_sep_right G Finset.univ (Astar ∪ C') D' ((isSepIn_univ G _ _).mpr hsep_big), rhoIn_univ]
              rw [hrho_eq', ← hsdiff_big]
              exact hM.2 (Astar ∪ C') D' hsep_big
                (hXC.trans ((Finset.subset_insert v C).trans Finset.subset_union_left))
                (by rw [hinter_big]; exact lt_of_lt_of_le hCD'lt hAB_le_X)
          have hBstar_link : IsLinkedIn G Bstar (Astar ∩ Bstar) :=
            ih_sub G Bstar (Astar ∩ Bstar) hBstar_lt (le_trans hAB_le_X hXcard) hMBstar
          have hrig : IsRigidSep G X Astar Bstar :=
            ⟨hsepAB, hXC.trans (Finset.subset_insert v C), by rw [hBA_eq]; exact hDC_ne, hBstar_link⟩
          rcases lt_or_eq_of_le hAB_le_X with hlt | heq
          · exact claim21 Astar Bstar hrig hlt
          · exact claim22 Astar Bstar hrig heq
        · -- Subcase u ∈ D \ C: (C, insert v D) is rigid of order |C ∩ D| < |X|, contradicting Claim 2.1!
          let Bstar := insert v D
          have hsepCB : IsSep G C Bstar := by
            refine ⟨?_, ?_⟩
            · ext z; simp only [Bstar, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
              by_cases hz : z = v
              · right; left; exact hz
              · have : z ∈ C ∪ D := by rw [hCD_sep.1]; exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
                rcases Finset.mem_union.mp this with h1 | h2; left; exact h1; right; right; exact h2
            · intro a b hab
              by_cases ha : a = v
              · subst a
                have hb_ne : b ≠ v := (G.ne_of_adj hab).symm
                by_cases hbu : b = u
                · subst b; right; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem huD⟩
                · have hadjc : Gc.Adj u b := ⟨hu_ne_v, hb_ne, Ne.symm hbu, Or.inr (Or.inl ⟨rfl, hab⟩)⟩
                  rcases hCD_sep.2 u (hDV' huD) b (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩) hadjc with
                    ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact False.elim (huC h1)
                  · right; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h2⟩
              · by_cases hb : b = v
                · subst b
                  by_cases hau : a = u
                  · subst a; right; exact ⟨Finset.mem_insert_of_mem huD, Finset.mem_insert_self _ _⟩
                  · have hadjc : Gc.Adj u a := ⟨hu_ne_v, ha, Ne.symm hau, Or.inr (Or.inl ⟨rfl, hab.symm⟩)⟩
                    rcases hCD_sep.2 u (hDV' huD) a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩) hadjc with
                      ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact False.elim (huC h1)
                    · right; exact ⟨Finset.mem_insert_of_mem h2, Finset.mem_insert_self _ _⟩
                · have hadjc : Gc.Adj a b := ⟨ha, hb, G.ne_of_adj hab, Or.inl hab⟩
                  rcases hCD_sep.2 a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
                    b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) hadjc with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨h1, h2⟩
                  · right; exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
          have hinterCB : C ∩ Bstar = C ∩ D := by
            ext z; simp only [Bstar, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hzC, rfl | hzD⟩; exact False.elim (hvC hzC); exact ⟨hzC, hzD⟩
            · rintro ⟨hzC, hzD⟩; exact ⟨hzC, Or.inr hzD⟩
          have hlift := linked_lift_contract G u v D (C ∩ D) huv (fun h => hvC (Finset.mem_inter.mp h).1) hvD hDlink
          have hBC_ne : (Bstar \ C).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hvC⟩⟩
          exact claim21 C Bstar ⟨hsepCB, hXC, hBC_ne, by rw [hinterCB]; exact hlift⟩ (by rw [hinterCB]; exact hCD_lt)
      · -- Subcase u ∉ D (so u ∈ C \ D): (insert v C, D) violates Condition (2) of IsMassed G X lam!
        have huC : u ∈ C := by
          have : u ∈ C ∪ D := by rw [hCD_sep.1]; exact Finset.mem_erase.mpr ⟨hu_ne_v, Finset.mem_univ _⟩
          rcases Finset.mem_union.mp this with h1 | h2; exact h1; exact False.elim (huD h2)
        let Astar := insert v C
        have hsepAD : IsSep G Astar D := by
          refine ⟨?_, ?_⟩
          · ext z; simp only [Astar, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
            by_cases hz : z = v
            · left; left; exact hz
            · have : z ∈ C ∪ D := by rw [hCD_sep.1]; exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
              rcases Finset.mem_union.mp this with h1 | h2; left; right; exact h1; right; exact h2
          · intro a b hab
            by_cases ha : a = v
            · subst a
              have hb_ne : b ≠ v := (G.ne_of_adj hab).symm
              by_cases hbu : b = u
              · subst b; left; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem huC⟩
              · have hadjc : Gc.Adj u b := ⟨hu_ne_v, hb_ne, Ne.symm hbu, Or.inr (Or.inl ⟨rfl, hab⟩)⟩
                rcases hCD_sep.2 u (hCV' huC) b (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩) hadjc with
                  ⟨_, h2⟩ | ⟨h1, _⟩
                · left; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h2⟩
                · exact False.elim (huD h1)
            · by_cases hb : b = v
              · subst b
                by_cases hau : a = u
                · subst a; left; exact ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_self _ _⟩
                · have hadjc : Gc.Adj u a := ⟨hu_ne_v, ha, Ne.symm hau, Or.inr (Or.inl ⟨rfl, hab.symm⟩)⟩
                  rcases hCD_sep.2 u (hCV' huC) a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩) hadjc with
                    ⟨_, h2⟩ | ⟨h1, _⟩
                  · left; exact ⟨Finset.mem_insert_of_mem h2, Finset.mem_insert_self _ _⟩
                  · exact False.elim (huD h1)
              · have hadjc : Gc.Adj a b := ⟨ha, hb, G.ne_of_adj hab, Or.inl hab⟩
                rcases hCD_sep.2 a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
                  b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) hadjc with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
                · right; exact ⟨h1, h2⟩
        have hinterAD : Astar ∩ D = C ∩ D := by
          ext z; simp only [Astar, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzC, hzD⟩; exact False.elim (hvD hzD); exact ⟨hzC, hzD⟩
          · rintro ⟨hzC, hzD⟩; exact ⟨Or.inr hzC, hzD⟩
        have hsdiffAD : D \ Astar = D \ C := by
          ext z; simp only [Astar, Finset.mem_sdiff, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨hzD, _, hzC⟩; exact ⟨hzD, hzC⟩
          · rintro ⟨hzD, hzC⟩; exact ⟨hzD, fun h => hvD (h ▸ hzD), hzC⟩
        have hrho_eq' : rhoIn Gc V' (D \ C) ≤ rho G (D \ Astar) := by
          rw [hsdiffAD]; unfold rhoIn rho
          apply Finset.card_le_card
          intro e he
          rcases Finset.mem_filter.mp he with ⟨hec, _, d, hdDC, hde⟩
          refine Finset.mem_filter.mpr ⟨?_, d, hdDC, hde⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hadjc : Gc.Adj a b := mem_edgeFinset.mp hec
            have hadjG : G.Adj a b := by
              rcases hadjc.2.2.2 with h1 | ⟨hau, _⟩ | ⟨hbu, _⟩
              · exact h1
              · subst a
                rcases hCD_sep.2 u (hCV' huC) b (Finset.mem_erase.mpr ⟨hadjc.2.1, Finset.mem_univ _⟩) hadjc with
                  ⟨_, hbC⟩ | ⟨h1, _⟩
                · rw [Sym2.mem_iff] at hde; rcases hde with hdu | hdb
                  · exact False.elim (huD (hdu ▸ (Finset.mem_sdiff.mp hdDC).1))
                  · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 (hdb ▸ hbC))
                · exact False.elim (huD h1)
              · subst b
                rcases hCD_sep.2 a (Finset.mem_erase.mpr ⟨hadjc.1, Finset.mem_univ _⟩) u (hCV' huC) hadjc with
                  ⟨haC, _⟩ | ⟨_, h1⟩
                · rw [Sym2.mem_iff] at hde; rcases hde with hda | hdu
                  · exact False.elim ((Finset.mem_sdiff.mp hdDC).2 (hda ▸ haC))
                  · exact False.elim (huD (hdu ▸ (Finset.mem_sdiff.mp hdDC).1))
                · exact False.elim (huD h1)
            exact mem_edgeFinset.mpr hadjG
        have hviol := hM.2 Astar D hsepAD (hXC.trans (Finset.subset_insert v C)) (by rw [hinterAD]; exact hCD_lt)
        rw [hsdiffAD] at hrho_eq' hviol
        omega
    -- Therefore (Gc[V'], X) MUST FAIL Condition (1)!
    have hfail1_c : rhoIn Gc V' (V' \ X) ≤ lam * (V' \ X).card := by
      by_contra hgt; push Not at hgt
      exact hnotM_c ⟨hXV', hgt, hcond2_c⟩
    -- Compare rho G (univ \ X) with rhoIn Gc V' (V' \ X)!
    have hcard_sdiff : (V' \ X).card + 1 = (Finset.univ \ X).card := by
      have h1 : insert v (V' \ X) = Finset.univ \ X := by
        ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, V', Finset.mem_erase, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro (rfl | ⟨_, hzX⟩); exact hvX; exact hzX
        · intro hzX; by_cases hz : z = v; left; exact hz; right; exact ⟨hz, hzX⟩
      rw [← h1, Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)]
    have hdiff_lb : lam + 1 ≤ rho G (Finset.univ \ X) - rhoIn Gc V' (V' \ X) := by
      have hM1 := hM.1; rw [← hcard_sdiff, Nat.mul_add, mul_one] at hM1; omega
    -- Upper bound rho G (univ \ X) - rhoIn Gc V' (V' \ X) by |CN| + 2!
    let Eg := G.edgeFinset.filter (fun e => ∃ z ∈ Finset.univ \ X, z ∈ e)
    let Ec := Gc.edgeFinset.filter (fun e => (∀ z ∈ e, z ∈ V') ∧ ∃ z ∈ V' \ X, z ∈ e)
    let CN := Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)
    let BadX := if u ∈ X then X.filter (fun w => w ≠ u ∧ ¬ G.Adj u w) else ∅
    have hBadX_le : BadX.card ≤ 1 := by
      dsimp only [BadX]; split_ifs with huX; exact at_most_one_nonadj_in_X u huX; simp
    let Lost := insert u (CN ∪ BadX)
    have hLost_le : Lost.card ≤ CN.card + 2 := by
      have h1 : Lost.card ≤ (CN ∪ BadX).card + 1 := Finset.card_insert_le u (CN ∪ BadX)
      have h2 := Finset.card_union_le CN BadX
      omega
    -- Every edge e ∈ Eg \ Ec either contains v with other endpoint in Lost, OR maps injectively to a new edge s(u, w) ∈ Ec \ Eg!
    -- Even cleaner: partition Eg into Eg_keep (v ∉ e), Eg_new (e = s(v, w), w ∉ Lost), Eg_lost (e = s(v, w), w ∈ Lost)!
    -- Eg_keep ⊆ Ec and image(Eg_new) ⊆ Ec \ Eg_keep are disjoint inside Ec, so |Eg_keep| + |Eg_new| ≤ |Ec|!
    let Eg_keep := Eg.filter (fun e => v ∉ e)
    let Eg_v := Eg.filter (fun e => v ∈ e)
    let Eg_new := Eg_v.filter (fun e => ∀ w ∈ Lost, e ≠ s(v, w))
    let Eg_lost := Eg_v.filter (fun e => ∃ w ∈ Lost, e = s(v, w))
    have hEg_split : Eg.card = Eg_keep.card + Eg_new.card + Eg_lost.card := by
      have h1 : Eg.card = Eg_keep.card + Eg_v.card := by
        rw [add_comm]; exact (Finset.card_filter_add_card_filter_not (fun e => v ∈ e)).symm
      have h2 : Eg_v.card = Eg_lost.card + Eg_new.card := by
        have h := (Finset.card_filter_add_card_filter_not (s := Eg_v) (fun e => ∃ w ∈ Lost, e = s(v, w))).symm
        have heq_new : Eg_v.filter (fun e => ¬ ∃ w ∈ Lost, e = s(v, w)) = Eg_new := by
          ext e; simp only [Eg_new, Finset.mem_filter]; push Not; rfl
        rw [heq_new] at h; exact h
      omega
    have hLost_card_bound : Eg_lost.card ≤ Lost.card := by
      calc Eg_lost.card ≤ (Lost.image (fun w => s(v, w))).card := by
            apply Finset.card_le_card; intro e he
            rcases (Finset.mem_filter.mp he).2 with ⟨w, hwL, rfl⟩
            exact Finset.mem_image_of_mem _ hwL
        _ ≤ Lost.card := Finset.card_image_le
    -- Map Eg_keep ∪ Eg_new injectively into Ec!
    have hKeep_sub : Eg_keep ⊆ Ec := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heEg, hnv⟩
      simp only [Eg, Finset.mem_filter] at heEg
      rcases heEg with ⟨heG, z, hzX, hze⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := mem_edgeFinset.mp heG
        have ha : a ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_left _ _)
        have hb : b ≠ v := fun h => hnv (h ▸ Sym2.mem_mk_right _ _)
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ⟨ha, hb, G.ne_of_adj hab, Or.inl hab⟩, ?_, ?_⟩
        · intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
          · exact Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩
        · refine ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hnv (h ▸ hze), Finset.mem_univ _⟩,
            (Finset.mem_sdiff.mp hzX).2⟩, hze⟩
    -- Define image of Eg_new in Ec \ Eg_keep!
    let NewW := Finset.univ.filter (fun w => G.Adj v w ∧ w ∉ Lost)
    have hEg_new_le : Eg_new.card ≤ NewW.card := by
      calc Eg_new.card ≤ (NewW.image (fun w => s(v, w))).card := by
            apply Finset.card_le_card; intro e he
            rcases Finset.mem_filter.mp he with ⟨heV, hnotL⟩
            rcases Finset.mem_filter.mp heV with ⟨heEg, hve⟩
            simp only [Eg, Finset.mem_filter] at heEg
            have heG := heEg.1
            induction e using Sym2.ind with
            | _ a b =>
              have hab : G.Adj a b := mem_edgeFinset.mp heG
              rw [Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, fun h => hnotL b h rfl⟩, rfl⟩
              · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm, fun h => hnotL a h Sym2.eq_swap⟩, Sym2.eq_swap⟩
        _ ≤ NewW.card := Finset.card_image_le
    let NewEc := NewW.image (fun w => s(u, w))
    have hNewEc_card : NewEc.card = NewW.card := by
      apply Finset.card_image_of_injective
      intro w₁ w₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hNewEc_sub : NewEc ⊆ Ec := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hvw, hwnL⟩
      have hwu : w ≠ u := fun h => hwnL (h ▸ Finset.mem_insert_self u _)
      have hwv : w ≠ v := (G.ne_of_adj hvw).symm
      have hnot_adj : ¬ G.Adj u w := fun hadj =>
        hwnL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hvw⟩)))
      have huw_notX : u ∉ X ∨ w ∉ X := by
        by_contra hboth; push Not at hboth
        apply hwnL
        apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
        simp only [BadX, if_pos hboth.1, Finset.mem_filter]
        exact ⟨hboth.2, hwu, hnot_adj⟩
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ⟨hu_ne_v, hwv, hwu.symm, Or.inr (Or.inl ⟨rfl, hvw⟩)⟩, ?_, ?_⟩
      · intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hu_ne_v, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩
      · rcases huw_notX with huX' | hwX'
        · exact ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne_v, Finset.mem_univ _⟩, huX'⟩, Sym2.mem_mk_left _ _⟩
        · exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩, hwX'⟩, Sym2.mem_mk_right _ _⟩
    have hNewEc_disj : Disjoint Eg_keep NewEc := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hvw, hwnL⟩
      have heEg := (Finset.mem_filter.mp he1).1
      simp only [Eg, Finset.mem_filter] at heEg
      have hadj : G.Adj u w := mem_edgeFinset.mp heEg.1
      exact hwnL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hvw⟩)))
    have hEc_lb : Eg_keep.card + Eg_new.card ≤ Ec.card := by
      calc Eg_keep.card + Eg_new.card ≤ Eg_keep.card + NewEc.card := by omega
        _ = (Eg_keep ∪ NewEc).card := (Finset.card_union_of_disjoint hNewEc_disj).symm
        _ ≤ Ec.card := Finset.card_le_card (Finset.union_subset hKeep_sub hNewEc_sub)
    -- Put it all together!
    have hEg_eq : Eg.card = rho G (Finset.univ \ X) := by
      unfold rho; congr 1; ext e; simp [Eg]
    have hEc_eq : Ec.card = rhoIn Gc V' (V' \ X) := rfl
    change lam - 1 ≤ CN.card
    omega

  -- #### Every `v ∉ X` has degree ≥ 1, hence ≥ lam = 100 * k
  have hdeg_lb : ∀ v ∈ Finset.univ \ X, lam ≤ (Finset.univ.filter (G.Adj v)).card := by
    intro v hv
    have hvX : v ∉ X := (Finset.mem_sdiff.mp hv).2
    -- First show v has at least one neighbor (else G[univ.erase v] is lam-massed, contradicting minimality of n!)
    have hhas_nbr : ∃ u, G.Adj u v := by
      by_contra hno; push Not at hno
      set V' := Finset.univ.erase v
      have hV'_lt : V'.card < n := by
        have : V'.card = n - 1 := by simp [V', card_finV]
        have : 0 < n := by rw [← card_finV n]; exact Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      have hXV' : X ⊆ V' := fun x hx => Finset.mem_erase.mpr ⟨fun h => hvX (h ▸ hx), Finset.mem_univ x⟩
      have hM' : IsMassedIn G V' X lam := by
        refine ⟨hXV', ?_, ?_⟩
        · have hrho_eq' : rhoIn G V' (V' \ X) = rho G (Finset.univ \ X) := by
            unfold rhoIn rho; congr 1; ext e; simp only [Finset.mem_filter]
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
              constructor
              · rintro ⟨heG, _, w, hwX, hw⟩
                rcases hw with hwa | hwb
                · rw [hwa] at hwX
                  exact ⟨heG, a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hwX).2⟩, Or.inl rfl⟩
                · rw [hwb] at hwX
                  exact ⟨heG, b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hwX).2⟩, Or.inr rfl⟩
              · rintro ⟨heG, w, hwX, hw⟩
                have hab : G.Adj a b := mem_edgeFinset.mp heG
                have ha : a ≠ v := fun h => hno b (h ▸ hab.symm)
                have hb : b ≠ v := fun h => hno a (h ▸ hab)
                rcases hw with hwa | hwb
                · rw [hwa] at hwX
                  exact ⟨heG, ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩,
                    Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩,
                    a, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, (Finset.mem_sdiff.mp hwX).2⟩, Or.inl rfl⟩
                · rw [hwb] at hwX
                  exact ⟨heG, ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩,
                    Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩,
                    b, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, (Finset.mem_sdiff.mp hwX).2⟩, Or.inr rfl⟩
          rw [hrho_eq']
          have hle : (V' \ X).card ≤ (Finset.univ \ X).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _))
          have hM1 := hM.1
          have := Nat.mul_le_mul_left lam hle
          omega
        · intro C D hsep hXC hCDlt
          have hvD : v ∉ D := fun h => (Finset.mem_erase.mp ((by rw [← hsep.1]; exact Finset.subset_union_right : D ⊆ V') h)).1 rfl
          have hsepG : IsSep G (insert v C) D := by
            refine ⟨?_, ?_⟩
            · ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
              by_cases hz : z = v; left; left; exact hz
              have : z ∈ C ∪ D := by rw [hsep.1]; exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩
              rcases Finset.mem_union.mp this with h1 | h2; left; right; exact h1; right; exact h2
            · intro a b hab
              have ha : a ≠ v := fun h => hno b (h ▸ hab.symm)
              have hb : b ≠ v := fun h => hno a (h ▸ hab)
              rcases hsep.2 a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
                b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
              · right; exact ⟨h1, h2⟩
          have hinter : (insert v C) ∩ D = C ∩ D := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h1, h2⟩; exact False.elim (hvD h2); exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          have hsdiff : D \ insert v C = D \ C := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => hvD (h ▸ h1), h2⟩
          have hle : rhoIn G V' (D \ C) ≤ rho G (D \ insert v C) := by
            rw [hsdiff]; unfold rhoIn rho
            exact Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩)
          calc rhoIn G V' (D \ C) ≤ rho G (D \ insert v C) := hle
            _ ≤ lam * (D \ insert v C).card := hM.2 (insert v C) D hsepG (hXC.trans (Finset.subset_insert _ _)) (by rw [hinter]; exact hCDlt)
            _ = lam * (D \ C).card := by rw [hsdiff]
      have hlink' := ih_sub G V' X hV'_lt hXcard hM'
      exact hNotLinked (isLinkedIn_mono_set (Finset.subset_univ _) hlink')
    obtain ⟨u, huv⟩ := hhas_nbr
    have hcn := claim23 u v huv hvX
    have hsub : insert u (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)) ⊆ Finset.univ.filter (G.Adj v) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | ⟨_, h2⟩; exact huv.symm; exact h2
    have hu_not : u ∉ Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not] at hcard
    omega

  -- #### Claim 2.4: `∃ v ∈ univ \ X, deg_G(v) < 2 * lam`
  have claim24 : ∃ v ∈ Finset.univ \ X, (Finset.univ.filter (G.Adj v)).card < 2 * lam := by
    -- Pick an edge e₀ = s(u₀, v₀) with v₀ ∉ X (exists since rho G (univ \ X) > 0)!
    have hrho_pos : 0 < rho G (Finset.univ \ X) := by have := hM.1; omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hrho_pos
    rcases Finset.mem_filter.mp he₀ with ⟨he₀G, v₀, hv₀X, hv₀e⟩
    have hv₀_notX : v₀ ∉ X := (Finset.mem_sdiff.mp hv₀X).2
    -- Extract the other endpoint u₀ of e₀
    have hex_u₀ : ∃ u₀, G.Adj u₀ v₀ ∧ e₀ = s(u₀, v₀) := by
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := mem_edgeFinset.mp he₀G
        rw [Sym2.mem_iff] at hv₀e
        rcases hv₀e with rfl | rfl
        · exact ⟨b, hab.symm, Sym2.eq_swap⟩
        · exact ⟨a, hab, rfl⟩
    obtain ⟨u₀, hu₀v₀, he₀_eq⟩ := hex_u₀
    -- Delete e₀ from G: G' = G.deleteEdges {e₀}
    set G' : SimpleGraph (FinV n) := G.deleteEdges {e₀}
    have hG'_le : G' ≤ G := deleteEdges_le {e₀}
    have hrho'_eq : rho G' (Finset.univ \ X) + 1 = rho G (Finset.univ \ X) := by
      unfold rho
      have heq_set : (G'.edgeFinset.filter (fun e => ∃ v ∈ Finset.univ \ X, v ∈ e)).card =
          ((G.edgeFinset.filter (fun e => ∃ v ∈ Finset.univ \ X, v ∈ e)).erase e₀).card := by
        apply Finset.card_bij (fun e _ => e)
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_erase, mem_edgeFinset, edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, G'] at he ⊢
          exact ⟨he.1.2, he.1.1, he.2⟩
        · intro _ _ _ _ h; exact h
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_erase, mem_edgeFinset, edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, G'] at he ⊢
          exact ⟨e, ⟨⟨he.2.1, he.1⟩, he.2.2⟩, rfl⟩
      convert Finset.card_erase_add_one he₀ using 2
      convert heq_set
    -- (G', X) cannot be lam-massed (else minimality of rho gives IsXLinked G' X ⇒ IsXLinked G X)!
    have hnotM' : ¬ IsMassed G' X lam := by
      intro hM'
      have hlink' := ih_rho G' X hM' hXcard (by omega)
      exact hNotLinked (isLinkedIn_mono_graph hG'_le hlink')
    -- (G', X) satisfies Condition (2) (by Claim 2.3: u₀, v₀ have ≥ lam - 1 ≥ 2k common neighbors!)
    have hcond2' : ∀ A B : Finset (FinV n), IsSep G' A B → X ⊆ A → (A ∩ B).card < X.card →
        rho G' (B \ A) ≤ lam * (B \ A).card := by
      intro A B hsep' hXA hABlt
      by_cases hsepG : IsSep G A B
      · calc rho G' (B \ A) ≤ rho G (B \ A) := by
              unfold rho
              apply Finset.card_le_card_of_injOn id
              · intro e he
                simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at he ⊢
                exact ⟨edgeSet_mono hG'_le he.1, he.2⟩
              · intro _ _ _ _ h; exact h
          _ ≤ lam * (B \ A).card := hM.2 A B hsepG hXA hABlt
      · -- Since G' = G - {e₀} and (A, B) is a sep of G' but NOT of G, u₀ and v₀ are on opposite sides!
        exfalso
        have hopp : ¬ ((u₀ ∈ A ∧ v₀ ∈ A) ∨ (u₀ ∈ B ∧ v₀ ∈ B)) := by
          intro hsame
          apply hsepG
          refine ⟨hsep'.1, fun a b hab => ?_⟩
          by_cases he : s(a, b) = e₀
          · rw [he₀_eq, Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hsame
            · exact hsame.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
          · exact hsep'.2 a b (by rw [deleteEdges_adj]; exact ⟨hab, by simp [he]⟩)
        -- Every common neighbor w of u₀ and v₀ is adjacent in G' to both u₀ and v₀, hence w ∈ A ∩ B!
        have hCN_sub : Finset.univ.filter (fun w => G.Adj u₀ w ∧ G.Adj v₀ w) ⊆ A ∩ B := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨_, huw, hvw⟩
          have hwu : w ≠ u₀ := (G.ne_of_adj huw).symm
          have hwv : w ≠ v₀ := (G.ne_of_adj hvw).symm
          have huw' : G'.Adj u₀ w := by
            rw [deleteEdges_adj]; refine ⟨huw, ?_⟩
            simp only [Set.mem_singleton_iff, he₀_eq, Sym2.eq_iff, not_or, not_and]
            exact ⟨fun _ => hwv, fun _ h => hwu h⟩
          have hvw' : G'.Adj v₀ w := by
            rw [deleteEdges_adj]; refine ⟨hvw, ?_⟩
            simp only [Set.mem_singleton_iff, he₀_eq, Sym2.eq_iff, not_or, not_and]
            exact ⟨fun h _ => (G.ne_of_adj hu₀v₀) h.symm, fun _ => hwu⟩
          have huAB : u₀ ∈ A ∪ B := by rw [hsep'.1]; exact Finset.mem_univ _
          have hvAB : v₀ ∈ A ∪ B := by rw [hsep'.1]; exact Finset.mem_univ _
          rcases hsep'.2 u₀ w huw' with ⟨huA, hwA⟩ | ⟨huB, hwB⟩ <;>
          rcases hsep'.2 v₀ w hvw' with ⟨hvA, hwA'⟩ | ⟨hvB, hwB'⟩
          · exact False.elim (hopp (Or.inl ⟨huA, hvA⟩))
          · exact Finset.mem_inter.mpr ⟨hwA, hwB'⟩
          · exact Finset.mem_inter.mpr ⟨hwA', hwB⟩
          · exact False.elim (hopp (Or.inr ⟨huB, hvB⟩))
        have hcn_lb := claim23 u₀ v₀ hu₀v₀ hv₀_notX
        have hle := Finset.card_le_card hCN_sub
        omega
    -- Hence (G', X) fails Condition (1), so rho G (univ \ X) ≤ lam * |univ \ X| + 1!
    have hrho_ub : rho G (Finset.univ \ X) ≤ lam * (Finset.univ \ X).card + 1 := by
      have hfail1 : rho G' (Finset.univ \ X) ≤ lam * (Finset.univ \ X).card := by
        by_contra hgt; push Not at hgt; exact hnotM' ⟨hgt, hcond2'⟩
      omega
    -- For every x ∈ X, f(x) = |(univ \ X).filter (G.Adj x)| ≥ 3!
    let f (x : FinV n) : ℕ := ((Finset.univ \ X).filter (G.Adj x)).card
    have hf_ge3 : ∀ x ∈ X, 3 ≤ f x := by
      intro x hxX
      have hf_pos : ∃ v ∈ Finset.univ \ X, G.Adj x v := by
        by_contra hnone; push Not at hnone
        -- (X, univ.erase x) is a separation of G of order |X| - 1 < |X|, violating Condition (2)!
        have hsepX : IsSep G X (Finset.univ.erase x) := by
          refine ⟨?_, ?_⟩
          · ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
            by_cases hz : z = x; left; exact hz ▸ hxX; right; exact hz
          · intro a b hab
            by_cases ha : a = x
            · subst ha
              have hbX : b ∈ X := by
                by_contra hnb; exact hnone b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩) hab
              left; exact ⟨hxX, hbX⟩
            · by_cases hb : b = x
              · subst hb
                have haX : a ∈ X := by
                  by_contra hna; exact hnone a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩) hab.symm
                left; exact ⟨haX, hxX⟩
              · right; exact ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩,
                  Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
        have hinter : (X ∩ Finset.univ.erase x).card < X.card := by
          have : X ∩ Finset.univ.erase x = X.erase x := by ext z; simp [and_comm]
          rw [this]; exact Finset.card_erase_lt_of_mem hxX
        have hsdiff : Finset.univ.erase x \ X = Finset.univ \ X := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun hz => h (hz ▸ hxX), h⟩⟩
        have hviol := hM.2 X (Finset.univ.erase x) hsepX (Finset.Subset.refl X) hinter
        rw [hsdiff] at hviol
        have hM1 := hM.1; omega
      obtain ⟨v, hv, hxv⟩ := hf_pos
      have hv_notX : v ∉ X := (Finset.mem_sdiff.mp hv).2
      have hcn := claim23 x v hxv hv_notX
      let CN := Finset.univ.filter (fun w => G.Adj x w ∧ G.Adj v w)
      have hsub : CN \ X ⊆ (Finset.univ \ X).filter (G.Adj x) := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hwCN, hwX⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwX⟩, (Finset.mem_filter.mp hwCN).2.1⟩
      have hcard_sdiff : CN.card ≤ (CN \ X).card + X.card := by
        have h1 : CN ⊆ (CN \ X) ∪ X := fun z hz => by
          by_cases h : z ∈ X; exact Finset.mem_union_right _ h
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
        exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have hle := Finset.card_le_card hsub
      have hcn' : lam - 1 ≤ CN.card := hcn
      dsimp only [f]
      omega
    -- Handshaking: 2 * rho G (univ \ X) = ∑_{v ∈ univ \ X} deg(v) + ∑_{x ∈ X} f(x)!
    have hhandshake : 2 * rho G (Finset.univ \ X) =
        ∑ v ∈ Finset.univ \ X, (Finset.univ.filter (G.Adj v)).card + ∑ x ∈ X, f x := by
      let Eg := G.edgeFinset.filter (fun e => ∃ z ∈ Finset.univ \ X, z ∈ e)
      let Ord := (Finset.univ ×ˢ Finset.univ).filter (fun p : FinV n × FinV n => G.Adj p.1 p.2 ∧ (p.1 ∉ X ∨ p.2 ∉ X))
      have hEg_card : Eg.card = rho G (Finset.univ \ X) := by
        unfold rho; congr 1; ext e; simp [Eg]
      have h2rho : 2 * rho G (Finset.univ \ X) = Ord.card := by
        rw [← hEg_card]
        have hfib : Ord.card = ∑ e ∈ Eg, (Ord.filter (fun p => s(p.1, p.2) = e)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨a, b⟩
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and, Eg, Ord, mem_edgeFinset, Finset.mem_sdiff]
            constructor
            · rintro ⟨hab, ha | hb⟩
              · exact ⟨s(a, b), ⟨hab, a, ha, Sym2.mem_mk_left _ _⟩, ⟨hab, Or.inl ha⟩, rfl⟩
              · exact ⟨s(a, b), ⟨hab, b, hb, Sym2.mem_mk_right _ _⟩, ⟨hab, Or.inr hb⟩, rfl⟩
            · rintro ⟨_, _, h, _⟩; exact h
          · intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have heach : ∀ e ∈ Eg, (Ord.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
          intro e he
          simp only [Eg, Finset.mem_filter] at he
          rcases he with ⟨heG, z, hzX, hze⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := mem_edgeFinset.mp heG
            have hne : a ≠ b := G.ne_of_adj hab
            have hab_notX : a ∉ X ∨ b ∉ X := by
              rw [Sym2.mem_iff] at hze; rcases hze with rfl | rfl
              · left; exact (Finset.mem_sdiff.mp hzX).2
              · right; exact (Finset.mem_sdiff.mp hzX).2
            have hpair : Ord.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
              ext ⟨x, y⟩
              simp only [Ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
              constructor
              · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; left; exact ⟨rfl, rfl⟩; right; exact ⟨rfl, rfl⟩
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨hab, hab_notX⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨hab.symm, hab_notX.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hpair, Finset.card_pair (fun h => hne (congrArg Prod.fst h))]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h2rho]
      -- Split Ord by whether p.1 ∈ univ \ X or p.1 ∈ X!
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      have hsplit := (Finset.sum_sdiff (s₁ := X) (s₂ := Finset.univ) (Finset.subset_univ X)
        (f := fun a => ∑ b : FinV n, if G.Adj a b ∧ (a ∉ X ∨ b ∉ X) then 1 else 0)).symm
      rw [hsplit]
      congr 1
      · apply Finset.sum_congr rfl; intro v hv
        have hvX : v ∉ X := (Finset.mem_sdiff.mp hv).2
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _; simp [hvX]
      · apply Finset.sum_congr rfl; intro x hx
        dsimp only [f]
        have hfx : ((Finset.univ \ X).filter (G.Adj x)).card =
            (Finset.univ.filter (fun w => w ∉ X ∧ G.Adj x w)).card := by
          congr 1; ext w; simp [and_comm]
        rw [hfx, Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        by_cases hwX : w ∈ X <;> simp [hx, hwX]
    by_contra hall; push Not at hall
    have hsum1 : 2 * lam * (Finset.univ \ X).card ≤
        ∑ v ∈ Finset.univ \ X, (Finset.univ.filter (G.Adj v)).card := by
      calc 2 * lam * (Finset.univ \ X).card
          = ∑ _v ∈ Finset.univ \ X, (2 * lam) := by simp [mul_comm]
        _ ≤ ∑ v ∈ Finset.univ \ X, (Finset.univ.filter (G.Adj v)).card := Finset.sum_le_sum hall
    have hsum2 : 3 * X.card ≤ ∑ x ∈ X, f x := by
      calc 3 * X.card = ∑ _x ∈ X, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ X, f x := Finset.sum_le_sum hf_ge3
    have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hX_ne
    have hlam_mul : 2 * (lam * (Finset.univ \ X).card) = 2 * lam * (Finset.univ \ X).card := by ring
    omega

  -- #### Finale: Construct `L = {v} ∪ N(v)`, extract `k`-linked `L' ⊆ L`, route from `X` via Menger!
  obtain ⟨v, hv, hv_deg_lt⟩ := claim24
  have hv_notX : v ∉ X := (Finset.mem_sdiff.mp hv).2
  let L : Finset (FinV n) := insert v (Finset.univ.filter (G.Adj v))
  have hL_ne : L.Nonempty := ⟨v, Finset.mem_insert_self v _⟩
  have hL_ub : L.card ≤ 200 * k := by
    have hv_not_N : v ∉ Finset.univ.filter (G.Adj v) := by simp
    rw [Finset.card_insert_of_notMem hv_not_N]
    omega
  have hL_minDeg : ∀ w ∈ L, 98 * k ≤ (L.filter (G.Adj w)).card := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwv | hwN
    · rw [hwv]
      have heq : L.filter (G.Adj v) = Finset.univ.filter (G.Adj v) := by
        ext z; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]; tauto
      rw [heq]
      have := hdeg_lb v hv; omega
    · have hvw : G.Adj v w := (Finset.mem_filter.mp hwN).2
      have hcn := claim23 w v hvw.symm hv_notX
      have hsub : insert v (Finset.univ.filter (fun z => G.Adj w z ∧ G.Adj v z)) ⊆ L.filter (G.Adj w) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, L] at hz ⊢
        rcases hz with rfl | ⟨hwz, hvz⟩
        · exact ⟨Or.inl rfl, hvw.symm⟩
        · exact ⟨Or.inr hvz, hwz⟩
      have hv_not : v ∉ Finset.univ.filter (fun z => G.Adj w z ∧ G.Adj v z) := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not] at hle
      omega
  obtain ⟨L', _, hL'klink⟩ := exists_klinked_subgraph_100k G L k hk hL_ne hL_ub hL_minDeg
  -- Route from X to L' using Menger!
  rcases menger_or_min_sep_in G Finset.univ X L' (Finset.subset_univ _) (Finset.subset_univ _) X.card with
    ⟨P, hPdisj, _, hPX, hPL'⟩ | ⟨A, B, hAB_sep', hXA, hL'B, hAB_lt, P, hPdisj, hPB, hPAB, hPL'⟩
  · -- |X| disjoint trimmed X-L' paths + IsKLinkedOn G L' k ⇒ IsXLinked G X!
    have hlink := linked_via_disjoint_paths G X L' Finset.univ L'
      ⟨P, hPdisj, fun _ _ _ => Finset.mem_univ _, hPX, hPL'⟩
      (fun S hSL' hSle => hL'klink.2 S hSL' (le_trans hSle hXcard))
    rw [Finset.union_eq_left.mpr (Finset.subset_univ _)] at hlink
    exact hNotLinked hlink
  · -- Separation (A, B) is rigid of order |A ∩ B| < |X|, contradicting Claim 2.1!
    have hAB_sep : IsSep G A B := (isSepIn_univ G A B).mp hAB_sep'
    have hBlink : IsLinkedIn G B (A ∩ B) := by
      have h := linked_via_disjoint_paths G (A ∩ B) L' B L'
        ⟨P, hPdisj, hPB, hPAB, hPL'⟩
        (fun S hSL' hSle => hL'klink.2 S hSL' (by omega))
      rwa [Finset.union_eq_left.mpr hL'B] at h
    have hBA_ne : (B \ A).Nonempty := by
      -- L' ⊆ B and |L'| ≥ 2k ≥ |X| > |A ∩ B|, so L' \ A ⊆ B \ A is nonempty!
      have hsub : L' \ A ⊆ B \ A := Finset.sdiff_subset_sdiff hL'B (Finset.Subset.refl _)
      have hcard : 0 < (L' \ A).card := by
        have h1 : L' ∩ A ⊆ A ∩ B := fun z hz =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, hL'B (Finset.mem_inter.mp hz).1⟩
        have h2 := Finset.card_le_card h1
        have h3 : (L' \ A).card + (L' ∩ A).card = L'.card := by
          have : L' \ A = L' \ (L' ∩ A) := by ext z; simp
          rw [this]; exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
        have hL'card := hL'klink.1
        omega
      exact Finset.Nonempty.mono hsub (Finset.card_pos.mp hcard)
    exact claim21 A B ⟨hAB_sep, hXA, hBA_ne, hBlink⟩ hAB_lt

/-! ### 3. Thomas–Wollan `2k`-Connected Corollary & Mader's Theorem (1972) -/

/-- A graph `G` is `m`-connected on vertex subset `H` if `|H| ≥ m + 1` and every separation
`(A, B)` of `G[H]` with both `A \ B` and `B \ A` nonempty has `|A ∩ B| ≥ m`. -/
def IsMConnectedOn {V : Type*} (G : SimpleGraph V) (H : Finset V) (m : ℕ) : Prop :=
  m + 1 ≤ H.card ∧
  ∀ A B : Finset V, IsSepIn G H A B → (A \ B).Nonempty → (B \ A).Nonempty → m ≤ (A ∩ B).card

/-- Thomas–Wollan `2k`-connected corollary:
If `k ≥ 1`, `G` is `2k`-connected on `H`, and `100 * k * H.card < subEdges G H`,
then `G` is `k`-linked on `H` (`IsKLinkedOn G H k`). -/
theorem thomas_wollan_2k_conn {V : Type*} [Fintype V] (G : SimpleGraph V) (H : Finset V) (k : ℕ)
    (hk : 1 ≤ k) (hconn : IsMConnectedOn G H (2 * k))
    (hedges : 100 * k * H.card < subEdges G H) :
    IsKLinkedOn G H k := by
  refine ⟨by have := hconn.1; omega, fun X hXH hXcard => ?_⟩
  -- Show (G[H], X) is (100 * k)-massed!
  have hM : IsMassedIn G H X (100 * k) := by
    refine ⟨hXH, ?_, ?_⟩
    · -- Condition (1): subEdges G H = rhoIn G H (H \ X) + subEdges G X, and subEdges G X ≤ 100 * k * X.card!
      have hpart : subEdges G H = rhoIn G H (H \ X) + subEdges G X := by
        unfold subEdges rhoIn
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
            constructor
            · rintro ⟨heG, haH, hbH⟩
              by_cases h : a ∈ X ∧ b ∈ X
              · right; exact ⟨heG, h⟩
              · left; refine ⟨heG, ⟨haH, hbH⟩, ?_⟩
                by_cases haX : a ∈ X
                · exact ⟨b, Finset.mem_sdiff.mpr ⟨hbH, fun hbX => h ⟨haX, hbX⟩⟩, Or.inr rfl⟩
                · exact ⟨a, Finset.mem_sdiff.mpr ⟨haH, haX⟩, Or.inl rfl⟩
            · rintro (⟨heG, hH, _⟩ | ⟨heG, haX, hbX⟩)
              · exact ⟨heG, hH⟩
              · exact ⟨heG, hXH haX, hXH hbX⟩
        · rw [Finset.disjoint_left]; intro e h1 h2
          rcases Finset.mem_filter.mp h1 with ⟨_, _, v, hv, hve⟩
          exact (Finset.mem_sdiff.mp hv).2 ((Finset.mem_filter.mp h2).2 v hve)
      have hsubX : subEdges G X ≤ 100 * k * X.card := by
        have h1 := two_mul_subEdges_le G X
        have h2 : X.card * (X.card - 1) ≤ 2 * (100 * k * X.card) := by
          have : X.card - 1 ≤ 200 * k := by omega
          calc X.card * (X.card - 1) ≤ X.card * (200 * k) := Nat.mul_le_mul_left _ this
            _ = 2 * (100 * k * X.card) := by ring
        omega
      have hcard_sdiff : (H \ X).card + X.card = H.card := Finset.card_sdiff_add_card_eq_card hXH
      rw [← hcard_sdiff, Nat.mul_add] at hedges
      omega
    · -- Condition (2): by 2k-connectivity, any separation (C, D) with X ⊆ C and |C ∩ D| < |X| ≤ 2k has D \ C = ∅!
      intro C D hsep hXC hCDlt
      have hDC_emp : D \ C = ∅ := by
        by_contra hne
        have hDC_ne : (D \ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hCD_ne : (C \ D).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have hsub : X ⊆ C ∩ D := Finset.subset_inter hXC (hXC.trans hemp)
          have := Finset.card_le_card hsub; omega
        have := hconn.2 C D hsep hCD_ne hDC_ne
        omega
      have h0 : rhoIn G H (D \ C) = 0 := by unfold rhoIn; simp [hDC_emp]
      omega
  obtain ⟨Gh, Xh, hXh_card, hMh, hlift⟩ := transfer_to_fin G H X (100 * k) hM
  exact hlift (thomas_wollan_massed_fin k hk H.card Gh Xh hMh (hXh_card ▸ hXcard))

/-- Mader's Theorem (1972) with constant `400 * k`:
If `k ≥ 1`, `0 < Fintype.card V`, and `400 * k * Fintype.card V ≤ G.edgeFinset.card`,
then there exists `H : Finset V` such that:
- `IsMConnectedOn G H (2 * k)` (`2k`-connected),
- `100 * k * H.card < subEdges G H`, and
- every `v ∈ H` has `200 * k < (H.filter (G.Adj v)).card`. -/
theorem mader_dense_connected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hn : 0 < Fintype.card V)
    (hedges : 400 * k * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ H : Finset V,
      IsMConnectedOn G H (2 * k) ∧
      100 * k * H.card < subEdges G H ∧
      ∀ v ∈ H, 200 * k < (H.filter (G.Adj v)).card := by
  set n := Fintype.card V
  have hsub_univ : subEdges G Finset.univ = G.edgeFinset.card := by
    unfold subEdges; simp
  -- First note n > 800 * k ≥ 4 * k!
  have hn_gt : 4 * k < n := by
    have h2 := two_mul_subEdges_le G Finset.univ
    rw [hsub_univ, Finset.card_univ] at h2
    -- 800 * k * n ≤ 2 * e(G) ≤ n * (n - 1)
    have h3 : 800 * k * n ≤ n * (n - 1) := by
      have hmul : 800 * k * n = 2 * (400 * k * n) := by ring
      have hed' : 400 * k * n ≤ G.edgeFinset.card := hedges
      have h2' : 2 * G.edgeFinset.card ≤ n * (n - 1) := h2
      omega
    have h4 : 800 * k ≤ n - 1 := by
      have : n * (800 * k) ≤ n * (n - 1) := by linarith
      exact Nat.le_of_mul_le_mul_left this hn
    omega
  -- Choose H minimizing H.card subject to: 4 * k ≤ H.card ∧ 200 * k * (H.card - 2 * k) < subEdges G H
  let P (m : ℕ) : Prop :=
    ∃ H : Finset V, H.card = m ∧ 4 * k ≤ H.card ∧ 200 * k * (H.card - 2 * k) < subEdges G H
  have hexP : ∃ m, P m := by
    refine ⟨n, Finset.univ, Finset.card_univ, by rw [Finset.card_univ]; omega, ?_⟩
    rw [hsub_univ, Finset.card_univ]
    have h1 : 200 * k * (n - 2 * k) < 400 * k * n := by
      have hle : n - 2 * k ≤ n := Nat.sub_le n (2 * k)
      have hmul : 200 * k * (n - 2 * k) ≤ 200 * k * n := Nat.mul_le_mul_left _ hle
      have hpos : 0 < 200 * k * n := by positivity
      have h400 : 400 * k * n = 200 * k * n + 200 * k * n := by ring
      omega
    exact lt_of_lt_of_le h1 hedges
  obtain ⟨H, hHcard, hH4k, hHdense⟩ := Nat.find_spec hexP
  -- Cannot have H.card = 4 * k (since subEdges ≤ 2k*(4k-1) < 400 k^2)!
  have hH_gt_4k : 4 * k < H.card := by
    by_contra hle
    have hEq : H.card = 4 * k := by omega
    have h2 := two_mul_subEdges_le G H
    rw [hEq] at h2 hHdense
    have hsub : 4 * k - 2 * k = 2 * k := by omega
    rw [hsub] at hHdense
    have hquad : 4 * k * (4 * k - 1) ≤ 16 * (k * k) := by
      calc 4 * k * (4 * k - 1) ≤ 4 * k * (4 * k) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 16 * (k * k) := by ring
    have hbig : 2 * (200 * k * (2 * k)) = 800 * (k * k) := by ring
    have hk2 : 1 ≤ k * k := by nlinarith
    have hlt : 2 * (200 * k * (2 * k)) < 2 * subEdges G H := Nat.mul_lt_mul_of_pos_left hHdense (by norm_num)
    omega
  -- Minimum degree > 200 * k!
  have hminDeg : ∀ v ∈ H, 200 * k < (H.filter (G.Adj v)).card := by
    intro v hv
    by_contra hle; push Not at hle
    let H' := H.erase v
    have hH'card : H'.card = H.card - 1 := Finset.card_erase_of_mem hv
    -- subEdges G H = subEdges G H' + (H.filter (G.Adj v)).card
    have hsplit : subEdges G H = subEdges G H' + (H.filter (G.Adj v)).card := by
      unfold subEdges
      let E_H := G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ H)
      have hpart := (Finset.card_filter_add_card_filter_not (s := E_H) (fun e => v ∈ e)).symm
      rw [add_comm] at hpart
      rw [hpart]
      congr 1
      · congr 1; ext e; simp only [E_H, H', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨heG, heH⟩, hnv⟩; exact ⟨heG, fun z hz => ⟨fun h => hnv (h ▸ hz), heH z hz⟩⟩
        · rintro ⟨heG, heH'⟩; exact ⟨⟨heG, fun z hz => (heH' z hz).2⟩, fun h => (heH' v h).1 rfl⟩
      · apply Finset.card_bij (fun e _ => by
          exact if h : ∃ w ∈ H, e = s(v, w) then Classical.choose h else v)
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heEH, hve⟩
          rcases Finset.mem_filter.mp heEH with ⟨heG, heH⟩
          have hexw : ∃ w ∈ H, e = s(v, w) := by
            induction e using Sym2.ind with
            | _ a b =>
              rw [Sym2.mem_iff] at hve; rcases hve with rfl | rfl
              · exact ⟨b, heH b (Sym2.mem_mk_right _ _), rfl⟩
              · exact ⟨a, heH a (Sym2.mem_mk_left _ _), Sym2.eq_swap⟩
          rw [dif_pos hexw]
          set w := Classical.choose hexw
          have hw := Classical.choose_spec hexw
          have hvw : G.Adj v w := by have := mem_edgeFinset.mp heG; rwa [hw.2] at this
          exact Finset.mem_filter.mpr ⟨hw.1, hvw⟩
        · intro e₁ he₁ e₂ he₂ heq
          rcases Finset.mem_filter.mp he₁ with ⟨he1, hv1⟩
          rcases Finset.mem_filter.mp he₂ with ⟨he2, hv2⟩
          have hex1 : ∃ w ∈ H, e₁ = s(v, w) := by
            induction e₁ using Sym2.ind with
            | _ a b =>
              rw [Sym2.mem_iff] at hv1; rcases hv1 with rfl | rfl
              · exact ⟨b, (Finset.mem_filter.mp he1).2 b (Sym2.mem_mk_right _ _), rfl⟩
              · exact ⟨a, (Finset.mem_filter.mp he1).2 a (Sym2.mem_mk_left _ _), Sym2.eq_swap⟩
          have hex2 : ∃ w ∈ H, e₂ = s(v, w) := by
            induction e₂ using Sym2.ind with
            | _ a b =>
              rw [Sym2.mem_iff] at hv2; rcases hv2 with rfl | rfl
              · exact ⟨b, (Finset.mem_filter.mp he2).2 b (Sym2.mem_mk_right _ _), rfl⟩
              · exact ⟨a, (Finset.mem_filter.mp he2).2 a (Sym2.mem_mk_left _ _), Sym2.eq_swap⟩
          rw [dif_pos hex1, dif_pos hex2] at heq
          rw [(Classical.choose_spec hex1).2, (Classical.choose_spec hex2).2, heq]
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwH, hvw⟩
          refine ⟨s(v, w), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hvw, ?_⟩, Sym2.mem_mk_left _ _⟩
            intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
          · have hexw : ∃ w' ∈ H, s(v, w) = s(v, w') := ⟨w, hwH, rfl⟩
            rw [dif_pos hexw]
            have hspec := (Classical.choose_spec hexw).2
            rw [Sym2.eq_iff] at hspec
            rcases hspec with ⟨_, h⟩ | ⟨_, h2⟩
            · exact h.symm
            · exact False.elim (G.ne_of_adj hvw h2.symm)
    have hH'dense : 200 * k * (H'.card - 2 * k) < subEdges G H' := by
      have h1 : H.card - 2 * k = (H'.card - 2 * k) + 1 := by omega
      rw [h1, Nat.mul_add, mul_one] at hHdense
      omega
    exact Nat.find_min hexP (by omega : H'.card < Nat.find hexP) ⟨H', rfl, by omega, hH'dense⟩
  -- 100 * k * H.card < subEdges G H!
  have h100 : 100 * k * H.card < subEdges G H := by
    have h1 : 100 * k * H.card ≤ 200 * k * (H.card - 2 * k) := by
      have h2 : H.card ≤ 2 * (H.card - 2 * k) := by omega
      calc 100 * k * H.card ≤ 100 * k * (2 * (H.card - 2 * k)) := Nat.mul_le_mul_left _ h2
        _ = 200 * k * (H.card - 2 * k) := by ring
    omega
  -- 2k-connectivity of G[H]!
  have hconn : IsMConnectedOn G H (2 * k) := by
    refine ⟨by omega, fun A B hsep hAB_ne hBA_ne => ?_⟩
    by_contra hlt; push Not at hlt
    have hAH : A ⊆ H := by rw [← hsep.1]; exact Finset.subset_union_left
    have hBH : B ⊆ H := by rw [← hsep.1]; exact Finset.subset_union_right
    -- Both A and B have cardinality > 200 * k ≥ 4 * k and < H.card!
    have hA4k : 4 * k ≤ A.card := by
      obtain ⟨a, ha⟩ := hAB_ne
      have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
      have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
      have hsub : H.filter (G.Adj a) ⊆ A := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwH, haw⟩
        rcases hsep.2 a (hAH haA) w hwH haw with ⟨_, hwA⟩ | ⟨haB', _⟩
        · exact hwA
        · exact False.elim (haB haB')
      have hdeg := hminDeg a (hAH haA)
      have := Finset.card_le_card hsub
      omega
    have hB4k : 4 * k ≤ B.card := by
      obtain ⟨b, hb⟩ := hBA_ne
      have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
      have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
      have hsub : H.filter (G.Adj b) ⊆ B := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwH, hbw⟩
        rcases hsep.2 b (hBH hbB) w hwH hbw with ⟨hbA', _⟩ | ⟨_, hwB⟩
        · exact False.elim (hbA hbA')
        · exact hwB
      have hdeg := hminDeg b (hBH hbB)
      have := Finset.card_le_card hsub
      omega
    have hA_lt : A.card < H.card := by
      obtain ⟨b, hb⟩ := hBA_ne
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hAH, fun h => (Finset.mem_sdiff.mp hb).2 (h.symm ▸ hBH (Finset.mem_sdiff.mp hb).1)⟩)
    have hB_lt : B.card < H.card := by
      obtain ⟨a, ha⟩ := hAB_ne
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hBH, fun h => (Finset.mem_sdiff.mp ha).2 (h.symm ▸ hAH (Finset.mem_sdiff.mp ha).1)⟩)
    -- By minimality of H, both A and B fail the density inequality!
    have hAdense : subEdges G A ≤ 200 * k * (A.card - 2 * k) := by
      by_contra hgt; push Not at hgt
      exact Nat.find_min hexP (hHcard ▸ hA_lt) ⟨A, rfl, hA4k, hgt⟩
    have hBdense : subEdges G B ≤ 200 * k * (B.card - 2 * k) := by
      by_contra hgt; push Not at hgt
      exact Nat.find_min hexP (hHcard ▸ hB_lt) ⟨B, rfl, hB4k, hgt⟩
    -- subEdges G H ≤ subEdges G A + subEdges G B!
    have hcov : subEdges G H ≤ subEdges G A + subEdges G B := by
      unfold subEdges
      calc (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ H)).card
          ≤ ((G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ A)) ∪
             (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ B))).card := by
            apply Finset.card_le_card; intro e he
            rcases Finset.mem_filter.mp he with ⟨heG, heH⟩
            induction e using Sym2.ind with
            | _ u v =>
              have huv : G.Adj u v := mem_edgeFinset.mp heG
              rcases hsep.2 u (heH u (Sym2.mem_mk_left _ _)) v (heH v (Sym2.mem_mk_right _ _)) huv with
                ⟨huA, hvA⟩ | ⟨huB, hvB⟩
              · apply Finset.mem_union_left
                refine Finset.mem_filter.mpr ⟨heG, fun z hz => ?_⟩
                rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
              · apply Finset.mem_union_right
                refine Finset.mem_filter.mpr ⟨heG, fun z hz => ?_⟩
                rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
        _ ≤ _ := Finset.card_union_le _ _
    have hunion := Finset.card_union_add_card_inter A B
    rw [hsep.1] at hunion
    have hsum_sub : (A.card - 2 * k) + (B.card - 2 * k) ≤ H.card - 2 * k := by omega
    have hmul : 200 * k * (A.card - 2 * k) + 200 * k * (B.card - 2 * k) ≤ 200 * k * (H.card - 2 * k) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsum_sub
    omega
  exact ⟨H, hconn, h100, hminDeg⟩

/-! ### 4. Bollobás–Thomason (1998) / Komlós–Szemerédi (1996) Theorem (`C_BT = 400`) -/

/-- **Bollobás–Thomason Theorem** (constant `400`):
Every graph `G` on `n ≥ 1` vertices with at least `400 * t^2 * n` edges
contains a subdivision of the complete graph `K_t`. -/
theorem bollobas_thomason {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hn : 0 < Fintype.card V)
    (hedges : 400 * t ^ 2 * Fintype.card V ≤ G.edgeFinset.card) :
    HasCliqueSubdivision G t := by
  by_cases ht0 : t = 0
  · subst ht0; exact hasCliqueSubdivision_zero G
  have hk : 1 ≤ t ^ 2 := by
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    nlinarith
  obtain ⟨H, hconn, h100, hminDeg⟩ := mader_dense_connected G (t ^ 2) hk hn hedges
  have hklink : IsKLinkedOn G H (t ^ 2) := thomas_wollan_2k_conn G H (t ^ 2) hk hconn h100
  exact hasCliqueSubdivision_of_klinked G H t hklink (fun v hv => by have := hminDeg v hv; omega)

end Erdos718
