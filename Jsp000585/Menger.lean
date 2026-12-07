import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Vertex Menger's Theorem (Contraction-Free Edge-Deletion Proof)

Self-contained finite-graph proof of Vertex Menger's Theorem (`menger`, `menger_trimmed`)
and its separation duality (`menger_or_min_sep`), proved by strong induction on
`G.edgeSet.ncard` using only single-edge deletion `G.deleteEdges {e}` (no graph contractions).
-/

open scoped Classical

namespace Erdos718

open SimpleGraph

/-- A vertex set `S` separates `A` from `B` in `G` if every walk from `A` to `B` meets `S`. -/
def IsABSep {V : Type*} (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ∃ v ∈ w.support, v ∈ S

/-- A separation `(L, R)` of `G` (`L ∪ R = univ`, no edge between `L \ R` and `R \ L`). -/
def IsSep {V : Type*} [Fintype V] (G : SimpleGraph V) (L R : Finset V) : Prop :=
  L ∪ R = Finset.univ ∧ ∀ u v : V, G.Adj u v → (u ∈ L ∧ v ∈ L) ∨ (u ∈ R ∧ v ∈ R)

/-- A simple path in `G` starting in `A` and ending in `B`. -/
structure ABPath {V : Type*} (G : SimpleGraph V) (A B : Finset V) where
  src : V
  dst : V
  src_mem : src ∈ A
  dst_mem : dst ∈ B
  walk : G.Walk src dst
  isPath : walk.IsPath

/-- A walk avoids `S` if no vertex in its support belongs to `S`. -/
def WalkAvoids {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (S : Finset V) : Prop :=
  ∀ x ∈ w.support, x ∉ S

/-- Trim a walk `w` from `a` to `b` to its prefix ending at the FIRST vertex in `X`.
Every vertex before the endpoint (`support.dropLast`) is strictly outside `X`. -/
noncomputable def prefixToFirst {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (X : Finset V) (h : ∃ v ∈ w.support, v ∈ X) :
    Σ x : V, { p : G.Walk a x // x ∈ X ∧ (∀ u ∈ p.support, u ∈ w.support) ∧
      (∀ u ∈ p.support.dropLast, u ∉ X) ∧
      (∀ u ∈ p.support, u ∈ X → u = x) } := by
  induction w with
  | nil =>
    rename_i a
    have ha : a ∈ X := by
      rcases h with ⟨v, hv, hvX⟩
      simp only [Walk.support_nil, List.mem_singleton] at hv
      rwa [← hv]
    exact ⟨a, Walk.nil, ha, fun _ hu => hu,
      fun _ hu => by simp at hu,
      fun u hu _ => by simp only [Walk.support_nil, List.mem_singleton] at hu; exact hu⟩
  | @cons a c b hadj tail ih =>
    by_cases ha : a ∈ X
    · exact ⟨a, Walk.nil, ha, fun u hu => by
        simp only [Walk.support_nil, List.mem_singleton] at hu
        rw [hu]; exact Walk.start_mem_support _,
        fun _ hu => by simp at hu,
        fun u hu _ => by simp only [Walk.support_nil, List.mem_singleton] at hu; exact hu⟩
    · have htail : ∃ v ∈ tail.support, v ∈ X := by
        rcases h with ⟨v, hv, hvX⟩
        simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact False.elim (ha hvX)
        · exact ⟨v, hv', hvX⟩
      obtain ⟨x, p, hxX, hpsup, hpdrop, hpfirst⟩ := ih htail
      refine ⟨x, Walk.cons hadj p, hxX, ?_, ?_, ?_⟩
      · intro u hu
        simp only [Walk.support_cons, List.mem_cons] at hu ⊢
        rcases hu with rfl | hu'
        · left; rfl
        · right; exact hpsup u hu'
      · intro u hu
        have hpne : p.support ≠ [] := Walk.support_ne_nil p
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hpne, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact ha
        · exact hpdrop u hu'
      · intro u hu huX
        simp only [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact False.elim (ha huX)
        · exact hpfirst u hu' huX

/-- Trim a walk `w` from `a` to `b` to its suffix starting at the LAST vertex in `Y`.
Every vertex after the start (`support.tail`) is strictly outside `Y`. -/
noncomputable def suffixFromLast {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (Y : Finset V) (h : ∃ v ∈ w.support, v ∈ Y) :
    Σ y : V, { q : G.Walk y b // y ∈ Y ∧ (∀ u ∈ q.support, u ∈ w.support) ∧
      (∀ u ∈ q.support.tail, u ∉ Y) ∧
      (∀ u ∈ q.support, u ∈ Y → u = y) } := by
  have hrev : ∃ v ∈ w.reverse.support, v ∈ Y := by
    rcases h with ⟨v, hv, hvY⟩
    exact ⟨v, by rwa [Walk.support_reverse, List.mem_reverse], hvY⟩
  obtain ⟨y, p, hyY, hpsup, hpdrop, hpfirst⟩ := prefixToFirst w.reverse Y hrev
  refine ⟨y, p.reverse, hyY, ?_, ?_, ?_⟩
  · intro u hu
    rw [Walk.support_reverse, List.mem_reverse] at hu
    have := hpsup u hu
    rwa [Walk.support_reverse, List.mem_reverse] at this
  · intro u hu
    rw [Walk.support_reverse] at hu
    have htail_eq : p.support.reverse.tail = p.support.dropLast.reverse := by
      cases hp : p.support using List.reverseRecOn with
      | nil => exact False.elim (Walk.support_ne_nil p hp)
      | append_singleton l z => simp
    rw [htail_eq, List.mem_reverse] at hu
    exact hpdrop u hu
  · intro u hu huY
    rw [Walk.support_reverse, List.mem_reverse] at hu
    exact hpfirst u hu huY

/-- Helper: `support` of `Walk.mapLe` equals the original walk's `support`. -/
lemma support_mapLe {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) {u v : V}
    (w : G₁.Walk u v) : (w.mapLe h).support = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, ih]

/-- Lift a walk in `G` that avoids an edge `e` into `G.deleteEdges {e}`. -/
def walkToDeleteEdge {V : Type*} {G : SimpleGraph V} {e : Sym2 V} :
    ∀ {u v : V} (w : G.Walk u v), e ∉ w.edges → (G.deleteEdges {e}).Walk u v
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := b) hadj tail, he =>
    have h1 : s(a, b) ≠ e := fun h => he (by rw [Walk.edges_cons, List.mem_cons]; left; exact h.symm)
    have h2 : e ∉ tail.edges := fun h => he (by rw [Walk.edges_cons, List.mem_cons]; right; exact h)
    .cons (deleteEdges_adj.mpr ⟨hadj, fun hm => h1 (Set.mem_singleton_iff.mp hm)⟩)
      (walkToDeleteEdge tail h2)

lemma walkToDeleteEdge_support {V : Type*} {G : SimpleGraph V} {e : Sym2 V} :
    ∀ {u v : V} (w : G.Walk u v) (he : e ∉ w.edges),
      (walkToDeleteEdge w he).support = w.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ tail, he => by
    simp only [walkToDeleteEdge, Walk.support_cons]
    congr 1
    exact walkToDeleteEdge_support tail _

/-- A walk in `G` avoiding `S` that cannot be replaced in `G.deleteEdges {s(x, y)}` splits
into a walk from `a` to `x` (or `y`) and a walk from `y` (or `x`) to `b` in `G.deleteEdges {s(x, y)}`
avoiding `S`. -/
lemma split_walk_at_edge {V : Type*} {G : SimpleGraph V} {x y a b : V} {S : Finset V}
    (w : G.Walk a b) (hwS : WalkAvoids w S)
    (hsep : ∀ w' : (G.deleteEdges {s(x, y)}).Walk a b, ¬ WalkAvoids w' S) :
    ((∃ w₁ : (G.deleteEdges {s(x, y)}).Walk a x, WalkAvoids w₁ S) ∧
     (∃ w₂ : (G.deleteEdges {s(x, y)}).Walk y b, WalkAvoids w₂ S)) ∨
    ((∃ w₁ : (G.deleteEdges {s(x, y)}).Walk a y, WalkAvoids w₁ S) ∧
     (∃ w₂ : (G.deleteEdges {s(x, y)}).Walk x b, WalkAvoids w₂ S)) := by
  suffices ∀ n (a b : V) (w : G.Walk a b), w.length ≤ n → WalkAvoids w S →
      (∀ w' : (G.deleteEdges {s(x, y)}).Walk a b, ¬ WalkAvoids w' S) →
      ((∃ w₁ : (G.deleteEdges {s(x, y)}).Walk a x, WalkAvoids w₁ S) ∧
       (∃ w₂ : (G.deleteEdges {s(x, y)}).Walk y b, WalkAvoids w₂ S)) ∨
      ((∃ w₁ : (G.deleteEdges {s(x, y)}).Walk a y, WalkAvoids w₁ S) ∧
       (∃ w₂ : (G.deleteEdges {s(x, y)}).Walk x b, WalkAvoids w₂ S)) by
    exact this w.length a b w le_rfl hwS hsep
  intro n
  induction n with
  | zero =>
    intro a b w hlen hwS hsep'
    cases w with
    | nil => exact False.elim (hsep' Walk.nil (fun u hu => hwS u hu))
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a b w hlen hwS hsep'
    by_cases he : s(x, y) ∈ w.edges
    · cases w with
      | nil => simp at he
      | @cons a c b hadj tail =>
        have htail_len : tail.length ≤ n := by simp at hlen; omega
        have htailS : WalkAvoids tail S := fun u hu => hwS u (List.mem_cons_of_mem a hu)
        have haS : a ∉ S := hwS a (Walk.start_mem_support _)
        by_cases hhead : s(a, c) = s(x, y)
        · have hxy : (a = x ∧ c = y) ∨ (a = y ∧ c = x) := Sym2.eq_iff.mp hhead
          by_cases htail_del : ∃ w' : (G.deleteEdges {s(x, y)}).Walk c b, WalkAvoids w' S
          · rcases htail_del with ⟨w₂, hw₂S⟩
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; exact ⟨⟨Walk.nil, fun u hu => by
                simp only [Walk.support_nil, List.mem_singleton] at hu; rwa [hu]⟩, ⟨w₂, hw₂S⟩⟩
            · right; exact ⟨⟨Walk.nil, fun u hu => by
                simp only [Walk.support_nil, List.mem_singleton] at hu; rwa [hu]⟩, ⟨w₂, hw₂S⟩⟩
          · push Not at htail_del
            have hrec := ih c b tail htail_len htailS htail_del
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hrec with ⟨_, hw₂⟩ | ⟨_, ⟨w₂, hw₂S⟩⟩
              · left; exact ⟨⟨Walk.nil, fun u hu => by
                  simp only [Walk.support_nil, List.mem_singleton] at hu; rwa [hu]⟩, hw₂⟩
              · exact False.elim (hsep' w₂ hw₂S)
            · rcases hrec with ⟨_, ⟨w₂, hw₂S⟩⟩ | ⟨_, hw₂⟩
              · exact False.elim (hsep' w₂ hw₂S)
              · right; exact ⟨⟨Walk.nil, fun u hu => by
                  simp only [Walk.support_nil, List.mem_singleton] at hu; rwa [hu]⟩, hw₂⟩
        · have hadj' : (G.deleteEdges {s(x, y)}).Adj a c :=
            deleteEdges_adj.mpr ⟨hadj, fun hm => hhead (Set.mem_singleton_iff.mp hm)⟩
          have htail_sep : ∀ w' : (G.deleteEdges {s(x, y)}).Walk c b, ¬ WalkAvoids w' S := by
            intro w' hw'S
            apply hsep' (Walk.cons hadj' w')
            intro u hu
            simp only [Walk.support_cons, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · exact haS
            · exact hw'S u hu'
          rcases ih c b tail htail_len htailS htail_sep with ⟨⟨w₁, hw₁S⟩, hw₂⟩ | ⟨⟨w₁, hw₁S⟩, hw₂⟩
          · left
            refine ⟨⟨Walk.cons hadj' w₁, ?_⟩, hw₂⟩
            intro u hu
            simp only [Walk.support_cons, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · exact haS
            · exact hw₁S u hu'
          · right
            refine ⟨⟨Walk.cons hadj' w₁, ?_⟩, hw₂⟩
            intro u hu
            simp only [Walk.support_cons, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · exact haS
            · exact hw₁S u hu'
    · exfalso
      apply hsep' (walkToDeleteEdge w he)
      intro u hu
      rw [walkToDeleteEdge_support] at hu
      exact hwS u hu

/-- Helper: if a walk `p : G.Walk u z` has `∀ v ∈ p.support.dropLast, v ∉ insert x₀ S`
and `s(x₀, y₀) ∈ p.edges` (with `y₀ ∉ S`), then there is a walk from `u` to `y₀` in
`G.deleteEdges {s(x₀, y₀)}` avoiding `S`. -/
lemma walk_to_y_of_edge_in_prefix {V : Type*} {G : SimpleGraph V} {x₀ y₀ z : V} {S : Finset V}
    (hy₀S : y₀ ∉ S) :
    ∀ {u : V} (p : G.Walk u z),
      (∀ v ∈ p.support.dropLast, v ∉ insert x₀ S) →
      s(x₀, y₀) ∈ p.edges →
      ∃ r : (G.deleteEdges {s(x₀, y₀)}).Walk u y₀, WalkAvoids r S := by
  intro u p
  induction p with
  | nil => intro _ h; simp at h
  | @cons u c z hadj tail ih =>
    intro hdrop he
    have htne : tail.support ≠ [] := Walk.support_ne_nil tail
    have hu_notX : u ∉ insert x₀ S := by
      apply hdrop u
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil htne]
      exact List.mem_cons_self
    have htail_drop : ∀ v ∈ tail.support.dropLast, v ∉ insert x₀ S := by
      intro v hv
      apply hdrop v
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil htne]
      exact List.mem_cons_of_mem u hv
    by_cases hhead : s(u, c) = s(x₀, y₀)
    · have huc : (u = x₀ ∧ c = y₀) ∨ (u = y₀ ∧ c = x₀) := Sym2.eq_iff.mp hhead
      rcases huc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hu_notX (Finset.mem_insert_self u S))
      · refine ⟨Walk.nil, fun v hv => ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hv
        rwa [hv]
    · simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with h | htail
      · exact False.elim (hhead h.symm)
      · obtain ⟨r, hrS⟩ := ih htail_drop htail
        have hadj' : (G.deleteEdges {s(x₀, y₀)}).Adj u c :=
          deleteEdges_adj.mpr ⟨hadj, fun hm => hhead (Set.mem_singleton_iff.mp hm)⟩
        refine ⟨Walk.cons hadj' r, fun v hv => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact fun huS => hu_notX (Finset.mem_insert_of_mem huS)
        · exact hrS v hv'

/-- Vertex Menger's Theorem: if every `A`-`B` vertex separator in `G` has size at least `k`,
then there exist `k` pairwise vertex-disjoint simple paths in `G` from `A` to `B`. -/
theorem menger {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, IsABSep G A B S → k ≤ S.card) :
    ∃ P : Fin k → ABPath G A B,
      ∀ i j : Fin k, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support := by
  suffices ∀ m (G : SimpleGraph V) (A B : Finset V) (k : ℕ),
      G.edgeSet.ncard ≤ m →
      (∀ S : Finset V, IsABSep G A B S → k ≤ S.card) →
      ∃ P : Fin k → ABPath G A B,
        ∀ i j : Fin k, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support by
    exact this G.edgeSet.ncard G A B k le_rfl hsep
  intro m
  induction m with
  | zero =>
    intro G A B k hm hsep'
    have hE0 : G.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite G.edgeSet)).mp (Nat.eq_zero_of_le_zero hm)
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := by
      intro u v hadj
      have : s(u, v) ∈ G.edgeSet := hadj
      rw [hE0] at this; exact this
    have hABsep : IsABSep G A B (A ∩ B) := by
      intro a ha b hb w
      cases w with
      | nil => exact ⟨a, Walk.start_mem_support _, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
      | cons hadj _ => exact False.elim (hno_adj _ _ hadj)
    have hk : k ≤ (A ∩ B).card := hsep' (A ∩ B) hABsep
    let e : Fin (A ∩ B).card ≃ ↥(A ∩ B) := (A ∩ B).equivFin.symm
    refine ⟨fun i =>
      let v := e (Fin.castLE hk i)
      { src := v.val
        dst := v.val
        src_mem := (Finset.mem_inter.mp v.prop).1
        dst_mem := (Finset.mem_inter.mp v.prop).2
        walk := Walk.nil
        isPath := Walk.IsPath.nil }, ?_⟩
    intro i j hij u hu₁ hu₂
    simp only [Walk.support_nil, List.mem_singleton] at hu₁ hu₂
    have heq : e (Fin.castLE hk i) = e (Fin.castLE hk j) := Subtype.ext (hu₁.symm.trans hu₂)
    have hfin := e.injective heq
    exact hij (Fin.ext (by simpa using congrArg Fin.val hfin))
  | succ m ih =>
    intro G A B k hm hsep'
    by_cases hE0 : G.edgeSet.ncard ≤ m
    · exact ih G A B k hE0 hsep'
    · have hEpos : 0 < G.edgeSet.ncard := by omega
      obtain ⟨e, he_mem⟩ := (Set.ncard_pos (Set.toFinite G.edgeSet)).mp hEpos
      induction e using Sym2.ind with
      | _ x y =>
        have hxy_adj : G.Adj x y := he_mem
        set G' := G.deleteEdges {s(x, y)}
        have hG'_le : G' ≤ G := deleteEdges_le _
        have hG'_card : G'.edgeSet.ncard ≤ m := by
          have hsub : G'.edgeSet = G.edgeSet \ {s(x, y)} := edgeSet_deleteEdges {s(x, y)}
          rw [hsub, Set.ncard_sdiff_singleton_of_mem he_mem]
          omega
        by_cases hG'_sep : ∀ S : Finset V, IsABSep G' A B S → k ≤ S.card
        · obtain ⟨P, hPdisj⟩ := ih G' A B k hG'_card hG'_sep
          refine ⟨fun i => {
            src := (P i).src
            dst := (P i).dst
            src_mem := (P i).src_mem
            dst_mem := (P i).dst_mem
            walk := (P i).walk.mapLe hG'_le
            isPath := Walk.IsPath.mk' (by
              rw [support_mapLe]; exact (P i).isPath.support_nodup)
          }, ?_⟩
          intro i j hij u hu₁ hu₂
          rw [support_mapLe] at hu₁ hu₂
          exact hPdisj i j hij hu₁ hu₂
        · push Not at hG'_sep
          obtain ⟨S, hS_sep', hS_lt⟩ := hG'_sep
          have hS_not_sep : ¬ IsABSep G A B S := fun h => by
            have := hsep' S h; omega
          unfold IsABSep at hS_not_sep
          push Not at hS_not_sep
          obtain ⟨a₀, ha₀, b₀, hb₀, w₀, hw₀S⟩ := hS_not_sep
          have hno_del : ∀ w' : G'.Walk a₀ b₀, ¬ WalkAvoids w' S := by
            intro w' hw'S
            obtain ⟨v, hv, hvS⟩ := hS_sep' a₀ ha₀ b₀ hb₀ w'
            exact hw'S v hv hvS
          have hsplit := split_walk_at_edge (x := x) (y := y) w₀ hw₀S hno_del
          suffices hmain : ∀ (x₀ y₀ : V), G.Adj x₀ y₀ → G' = G.deleteEdges {s(x₀, y₀)} →
              (∃ w₁ : G'.Walk a₀ x₀, WalkAvoids w₁ S) →
              (∃ w₂ : G'.Walk y₀ b₀, WalkAvoids w₂ S) →
              ∃ P : Fin k → ABPath G A B,
                ∀ i j : Fin k, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support by
            rcases hsplit with ⟨hw₁, hw₂⟩ | ⟨hw₁, hw₂⟩
            · exact hmain x y hxy_adj rfl hw₁ hw₂
            · exact hmain y x hxy_adj.symm (by simp [G', Sym2.eq_swap]) hw₁ hw₂
          intro x₀ y₀ hxy₀ hG'_eq ⟨wx, hwxS⟩ ⟨wy, hwyS⟩
          have hx₀S : x₀ ∉ S := hwxS x₀ (Walk.end_mem_support _)
          have hy₀S : y₀ ∉ S := hwyS y₀ (Walk.start_mem_support _)
          have hle_fwd : G.deleteEdges {s(x₀, y₀)} ≤ G' := by rw [hG'_eq]
          have hle_sym : G.deleteEdges {s(y₀, x₀)} ≤ G' := by rw [hG'_eq, Sym2.eq_swap]
          have hno_Ay : ∀ a ∈ A, ∀ w : G'.Walk a y₀, ¬ WalkAvoids w S := by
            intro a ha w hwS
            have hcat : WalkAvoids (w.append wy) S := by
              intro u hu
              rw [Walk.support_append] at hu
              rcases List.mem_append.mp hu with hu1 | hu2
              · exact hwS u hu1
              · exact hwyS u (List.mem_of_mem_tail hu2)
            obtain ⟨v, hv, hvS⟩ := hS_sep' a ha b₀ hb₀ (w.append wy)
            exact hcat v hv hvS
          have hno_xB : ∀ b ∈ B, ∀ w : G'.Walk x₀ b, ¬ WalkAvoids w S := by
            intro b hb w hwS
            have hcat : WalkAvoids (wx.append w) S := by
              intro u hu
              rw [Walk.support_append] at hu
              rcases List.mem_append.mp hu with hu1 | hu2
              · exact hwxS u hu1
              · exact hwS u (List.mem_of_mem_tail hu2)
            obtain ⟨v, hv, hvS⟩ := hS_sep' a₀ ha₀ b hb (wx.append w)
            exact hcat v hv hvS
          set X : Finset V := insert x₀ S
          set Y : Finset V := insert y₀ S
          have hX_sepG : IsABSep G A B X := by
            intro a ha b hb w
            by_contra hno
            push Not at hno
            have hwS : WalkAvoids w S := fun u hu huS => hno u hu (Finset.mem_insert_of_mem huS)
            have hwx₀ : x₀ ∉ w.support := fun hx => hno x₀ hx (Finset.mem_insert_self x₀ S)
            have hno_edge : s(x₀, y₀) ∉ w.edges := fun hed =>
              hwx₀ (Walk.fst_mem_support_of_mem_edges w hed)
            let w' : G'.Walk a b := (walkToDeleteEdge w hno_edge).mapLe hle_fwd
            obtain ⟨v, hv, hvS⟩ := hS_sep' a ha b hb w'
            rw [support_mapLe, walkToDeleteEdge_support] at hv
            exact hwS v hv hvS
          have hY_sepG : IsABSep G A B Y := by
            intro a ha b hb w
            by_contra hno
            push Not at hno
            have hwS : WalkAvoids w S := fun u hu huS => hno u hu (Finset.mem_insert_of_mem huS)
            have hwy₀ : y₀ ∉ w.support := fun hy => hno y₀ hy (Finset.mem_insert_self y₀ S)
            have hno_edge : s(x₀, y₀) ∉ w.edges := fun hed =>
              hwy₀ (Walk.snd_mem_support_of_mem_edges w hed)
            let w' : G'.Walk a b := (walkToDeleteEdge w hno_edge).mapLe hle_fwd
            obtain ⟨v, hv, hvS⟩ := hS_sep' a ha b hb w'
            rw [support_mapLe, walkToDeleteEdge_support] at hv
            exact hwS v hv hvS
          have hX_card : X.card = k := by
            have h1 : k ≤ X.card := hsep' X hX_sepG
            have h2 : X.card = S.card + 1 := Finset.card_insert_of_notMem hx₀S
            omega
          have hY_card : Y.card = k := by
            have h1 : Y.card = S.card + 1 := Finset.card_insert_of_notMem hy₀S
            have h2 : X.card = S.card + 1 := Finset.card_insert_of_notMem hx₀S
            omega
          -- Every A-X separator in G' has size ≥ k
          have hAX_sep : ∀ T : Finset V, IsABSep G' A X T → k ≤ T.card := by
            intro T hT
            apply hsep' T
            intro a ha b hb w
            obtain ⟨z, p, hzX, hpsup, hpdrop, _⟩ := prefixToFirst w X (hX_sepG a ha b hb w)
            have hp_no_edge : s(x₀, y₀) ∉ p.edges := by
              intro hed
              obtain ⟨r, hrS⟩ := walk_to_y_of_edge_in_prefix hy₀S p hpdrop hed
              apply hno_Ay a ha (r.mapLe hle_fwd)
              intro u hu
              rw [support_mapLe] at hu
              exact hrS u hu
            let p' : G'.Walk a z := (walkToDeleteEdge p hp_no_edge).mapLe hle_fwd
            obtain ⟨v, hv, hvT⟩ := hT a ha z hzX p'
            rw [support_mapLe, walkToDeleteEdge_support] at hv
            exact ⟨v, hpsup v hv, hvT⟩
          -- Every Y-B separator in G' has size ≥ k
          have hYB_sep : ∀ T : Finset V, IsABSep G' Y B T → k ≤ T.card := by
            intro T hT
            apply hsep' T
            intro a ha b hb w
            obtain ⟨z, q, hzY, hqsup, hqtail, _⟩ := suffixFromLast w Y (hY_sepG a ha b hb w)
            have hq_no_edge : s(x₀, y₀) ∉ q.edges := by
              intro hed
              have hrev_ed : s(y₀, x₀) ∈ q.reverse.edges := by
                rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact hed
              have hrev_drop : ∀ v ∈ q.reverse.support.dropLast, v ∉ insert y₀ S := by
                intro v hv
                have htail_eq : q.reverse.support.dropLast = q.support.tail.reverse := by
                  rw [Walk.support_reverse]
                  cases hq : q.support with
                  | nil => exact False.elim (Walk.support_ne_nil q hq)
                  | cons u l => simp
                rw [htail_eq, List.mem_reverse] at hv
                exact hqtail v hv
              obtain ⟨r, hrS⟩ := walk_to_y_of_edge_in_prefix hx₀S q.reverse hrev_drop hrev_ed
              apply hno_xB b hb (r.reverse.mapLe hle_sym)
              intro u hu
              rw [support_mapLe, Walk.support_reverse, List.mem_reverse] at hu
              exact hrS u hu
            let q' : G'.Walk z b := (walkToDeleteEdge q hq_no_edge).mapLe hle_fwd
            obtain ⟨v, hv, hvT⟩ := hT z hzY b hb q'
            rw [support_mapLe, walkToDeleteEdge_support] at hv
            exact ⟨v, hqsup v hv, hvT⟩
          -- Apply IH twice on G'
          obtain ⟨P₀, hP₀disj⟩ := ih G' A X k hG'_card hAX_sep
          obtain ⟨Q₀, hQ₀disj⟩ := ih G' Y B k hG'_card hYB_sep
          let Ptrim (i : Fin k) :=
            prefixToFirst (P₀ i).walk X ⟨(P₀ i).dst, Walk.end_mem_support _, (P₀ i).dst_mem⟩
          let Qtrim (j : Fin k) :=
            suffixFromLast (Q₀ j).walk Y ⟨(Q₀ j).src, Walk.start_mem_support _, (Q₀ j).src_mem⟩
          have hPdst_inj : Function.Injective (fun i : Fin k => (⟨(Ptrim i).1, (Ptrim i).2.prop.1⟩ : X)) := by
            intro i₁ i₂ heq
            by_contra hne
            have hv : (Ptrim i₁).1 = (Ptrim i₂).1 := congrArg Subtype.val heq
            have h1 : (Ptrim i₁).1 ∈ (P₀ i₁).walk.support :=
              (Ptrim i₁).2.prop.2.1 _ (Walk.end_mem_support _)
            have h2 : (Ptrim i₁).1 ∈ (P₀ i₂).walk.support := by
              rw [hv]; exact (Ptrim i₂).2.prop.2.1 _ (Walk.end_mem_support _)
            exact hP₀disj i₁ i₂ hne h1 h2
          have hQsrc_inj : Function.Injective (fun j : Fin k => (⟨(Qtrim j).1, (Qtrim j).2.prop.1⟩ : Y)) := by
            intro j₁ j₂ heq
            by_contra hne
            have hv : (Qtrim j₁).1 = (Qtrim j₂).1 := congrArg Subtype.val heq
            have h1 : (Qtrim j₁).1 ∈ (Q₀ j₁).walk.support :=
              (Qtrim j₁).2.prop.2.1 _ (Walk.start_mem_support _)
            have h2 : (Qtrim j₁).1 ∈ (Q₀ j₂).walk.support := by
              rw [hv]; exact (Qtrim j₂).2.prop.2.1 _ (Walk.start_mem_support _)
            exact hQ₀disj j₁ j₂ hne h1 h2
          have hQsrc_bij : Function.Bijective (fun j : Fin k => (⟨(Qtrim j).1, (Qtrim j).2.prop.1⟩ : Y)) :=
            (Fintype.bijective_iff_injective_and_card _).mpr ⟨hQsrc_inj, by simp [hY_card]⟩
          let eQ : Fin k ≃ Y := Equiv.ofBijective _ hQsrc_bij
          let ψ : X → Y := fun v =>
            if h : v.val ∈ S then ⟨v.val, Finset.mem_insert_of_mem h⟩
            else ⟨y₀, Finset.mem_insert_self y₀ S⟩
          have hψ_inj : Function.Injective ψ := by
            intro v₁ v₂ heq
            dsimp only [ψ] at heq
            by_cases h1 : v₁.val ∈ S <;> by_cases h2 : v₂.val ∈ S
            · simp only [dif_pos h1, dif_pos h2] at heq
              exact Subtype.ext (Subtype.mk.inj heq)
            · simp only [dif_pos h1, dif_neg h2] at heq
              have hv1 : v₁.val = y₀ := Subtype.mk.inj heq
              exact False.elim (hy₀S (hv1 ▸ h1))
            · simp only [dif_neg h1, dif_pos h2] at heq
              have hv2 : y₀ = v₂.val := Subtype.mk.inj heq
              exact False.elim (hy₀S (hv2.symm ▸ h2))
            · have hv1 : v₁.val = x₀ := by
                rcases Finset.mem_insert.mp v₁.prop with h | h
                · exact h
                · exact False.elim (h1 h)
              have hv2 : v₂.val = x₀ := by
                rcases Finset.mem_insert.mp v₂.prop with h | h
                · exact h
                · exact False.elim (h2 h)
              exact Subtype.ext (hv1.trans hv2.symm)
          let matchJ (i : Fin k) : Fin k := eQ.symm (ψ ⟨(Ptrim i).1, (Ptrim i).2.prop.1⟩)
          have hmatchJ_inj : Function.Injective matchJ := fun i₁ i₂ h =>
            hPdst_inj (hψ_inj (eQ.symm.injective h))
          have hmatchJ_src : ∀ i : Fin k, (Qtrim (matchJ i)).1 = (ψ ⟨(Ptrim i).1, (Ptrim i).2.prop.1⟩).val := by
            intro i
            exact congrArg Subtype.val (eQ.apply_symm_apply (ψ ⟨(Ptrim i).1, (Ptrim i).2.prop.1⟩))
          have hPQ_only_S : ∀ (i j : Fin k) (v : V),
              v ∈ (Ptrim i).2.val.support → v ∈ (Qtrim j).2.val.support → v ∈ S := by
            intro i j v hvP hvQ
            by_contra hvS
            let p₁ := (Ptrim i).2.val.takeUntil v hvP
            let q₁ := (Qtrim j).2.val.dropUntil v hvQ
            have hp₁_avoids : WalkAvoids p₁ S := by
              intro u hu huS
              have huX : u ∈ X := Finset.mem_insert_of_mem huS
              have hne : u ≠ v := fun h => hvS (h ▸ huS)
              have hspec := Walk.take_spec (Ptrim i).2.val hvP
              have hsup_eq : (Ptrim i).2.val.support =
                  p₁.support.dropLast ++ ((Ptrim i).2.val.dropUntil v hvP).support := by
                have h1 : (Ptrim i).2.val.support = (p₁.append ((Ptrim i).2.val.dropUntil v hvP)).support :=
                  congrArg Walk.support hspec.symm
                have hp1_eq : p₁.support = p₁.support.dropLast ++ [v] := by
                  have := List.dropLast_append_getLast (Walk.support_ne_nil p₁)
                  rw [Walk.getLast_support] at this
                  exact this.symm
                calc (Ptrim i).2.val.support
                    = p₁.support ++ ((Ptrim i).2.val.dropUntil v hvP).support.tail := by
                      rw [h1, Walk.support_append]
                  _ = (p₁.support.dropLast ++ [v]) ++ ((Ptrim i).2.val.dropUntil v hvP).support.tail := by
                      rw [← hp1_eq]
                  _ = p₁.support.dropLast ++ ([v] ++ ((Ptrim i).2.val.dropUntil v hvP).support.tail) :=
                      List.append_assoc _ _ _
                  _ = p₁.support.dropLast ++ ((Ptrim i).2.val.dropUntil v hvP).support := by
                      rw [List.singleton_append, Walk.cons_tail_support]
              have hu_p1drop : u ∈ p₁.support.dropLast := by
                have hp1_eq : p₁.support = p₁.support.dropLast ++ [v] := by
                  have := List.dropLast_append_getLast (Walk.support_ne_nil p₁)
                  rw [Walk.getLast_support] at this
                  exact this.symm
                rw [hp1_eq, List.mem_append, List.mem_singleton] at hu
                rcases hu with h | h
                · exact h
                · exact False.elim (hne h)
              have hu_drop : u ∈ (Ptrim i).2.val.support.dropLast := by
                rw [hsup_eq, List.dropLast_append_of_ne_nil (Walk.support_ne_nil _)]
                exact List.mem_append_left _ hu_p1drop
              exact (Ptrim i).2.prop.2.2.1 u hu_drop huX
            have hq₁_avoids : WalkAvoids q₁ S := by
              intro u hu huS
              have huY : u ∈ Y := Finset.mem_insert_of_mem huS
              have hne : u ≠ v := fun h => hvS (h ▸ huS)
              have hspec := Walk.take_spec (Qtrim j).2.val hvQ
              have hsup_eq : (Qtrim j).2.val.support =
                  ((Qtrim j).2.val.takeUntil v hvQ).support ++ q₁.support.tail := by
                have h1 : (Qtrim j).2.val.support = (((Qtrim j).2.val.takeUntil v hvQ).append q₁).support :=
                  congrArg Walk.support hspec.symm
                rw [h1, Walk.support_append]
              have hu_q1tail : u ∈ q₁.support.tail := by
                cases hq : q₁.support with
                | nil => exact False.elim (Walk.support_ne_nil _ hq)
                | cons w l =>
                  have hw : w = v := by
                    have hhd := Walk.head_support q₁
                    simp only [hq, List.head_cons] at hhd; exact hhd
                  rw [hq, List.mem_cons] at hu
                  rcases hu with rfl | hu'
                  · exact False.elim (hne hw)
                  · simpa [hq] using hu'
              have hu_tail : u ∈ (Qtrim j).2.val.support.tail := by
                rw [hsup_eq]
                cases ht : ((Qtrim j).2.val.takeUntil v hvQ).support with
                | nil => exact False.elim (Walk.support_ne_nil _ ht)
                | cons w l =>
                  simp only [List.cons_append, List.tail_cons]
                  exact List.mem_append_right _ hu_q1tail
              exact (Qtrim j).2.prop.2.2.1 u hu_tail huY
            let hcat := p₁.append q₁
            obtain ⟨z, hz, hzS⟩ := hS_sep' (P₀ i).src (P₀ i).src_mem (Q₀ j).dst (Q₀ j).dst_mem hcat
            rw [Walk.support_append] at hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact hp₁_avoids z hz1 hzS
            · exact hq₁_avoids z (List.mem_of_mem_tail hz2) hzS
          -- Glue (Ptrim i) with (Qtrim (matchJ i)) in G using Walk.mapLe hG'_le
          let gluedWalk (i : Fin k) : G.Walk (P₀ i).src (Q₀ (matchJ i)).dst :=
            if h : (Ptrim i).1 ∈ S then
              have heq : (Ptrim i).1 = (Qtrim (matchJ i)).1 := by
                rw [hmatchJ_src i]; simp [ψ, h]
              ((Ptrim i).2.val.mapLe hG'_le).append
                ((heq ▸ (Qtrim (matchJ i)).2.val).mapLe hG'_le)
            else
              have hx : (Ptrim i).1 = x₀ := by
                rcases Finset.mem_insert.mp (Ptrim i).2.prop.1 with h' | h'
                · exact h'
                · exact False.elim (h h')
              have hy : (Qtrim (matchJ i)).1 = y₀ := by
                rw [hmatchJ_src i]; simp [ψ, h]
              ((Ptrim i).2.val.mapLe hG'_le).append
                (Walk.cons (hx.symm ▸ hy.symm ▸ hxy₀)
                  ((Qtrim (matchJ i)).2.val.mapLe hG'_le))
          have hglued_sup' : ∀ (i : Fin k) (v : V), v ∈ (gluedWalk i).support →
              v ∈ (Ptrim i).2.val.support ∨ v ∈ (Qtrim (matchJ i)).2.val.support := by
            intro i v hv
            dsimp only [gluedWalk] at hv
            split_ifs at hv with h
            · rw [Walk.support_append, List.mem_append] at hv
              rcases hv with h1 | h2
              · left; rwa [support_mapLe] at h1
              · right
                have h2' := List.mem_of_mem_tail h2
                rw [support_mapLe] at h2'
                have hcast : ∀ {a b : V} (he : a = b) (qw : G'.Walk b (Q₀ (matchJ i)).dst),
                    (he ▸ qw).support = qw.support := by
                  rintro a _ rfl qw; rfl
                have heq : (Ptrim i).1 = (Qtrim (matchJ i)).1 := by
                  rw [hmatchJ_src i]; simp [ψ, h]
                rwa [hcast heq] at h2'
            · rw [Walk.support_append, Walk.support_cons, List.tail_cons,
                  support_mapLe, support_mapLe, List.mem_append] at hv
              exact hv
          refine ⟨fun i => {
            src := (P₀ i).src
            dst := (Q₀ (matchJ i)).dst
            src_mem := (P₀ i).src_mem
            dst_mem := (Q₀ (matchJ i)).dst_mem
            walk := (gluedWalk i).toPath.val
            isPath := (gluedWalk i).toPath.prop
          }, ?_⟩
          intro i₁ i₂ hne v hv₁ hv₂
          have hv₁' := hglued_sup' i₁ v (Walk.support_toPath_subset_support _ hv₁)
          have hv₂' := hglued_sup' i₂ v (Walk.support_toPath_subset_support _ hv₂)
          rcases hv₁' with h1P | h1Q <;> rcases hv₂' with h2P | h2Q
          · exact hP₀disj i₁ i₂ hne ((Ptrim i₁).2.prop.2.1 v h1P) ((Ptrim i₂).2.prop.2.1 v h2P)
          · have hvS : v ∈ S := hPQ_only_S i₁ (matchJ i₂) v h1P h2Q
            have hv1 : v = (Ptrim i₁).1 :=
              (Ptrim i₁).2.prop.2.2.2 v h1P (Finset.mem_insert_of_mem hvS)
            have hv2 : v = (Qtrim (matchJ i₂)).1 :=
              (Qtrim (matchJ i₂)).2.prop.2.2.2 v h2Q (Finset.mem_insert_of_mem hvS)
            have hEq : ψ ⟨(Ptrim i₁).1, (Ptrim i₁).2.prop.1⟩ =
                ψ ⟨(Ptrim i₂).1, (Ptrim i₂).2.prop.1⟩ := by
              apply Subtype.ext
              rw [← hmatchJ_src i₂, ← hv2]
              dsimp only [ψ]
              rw [dif_pos (hv1 ▸ hvS)]
              exact hv1.symm
            exact hne (hPdst_inj (hψ_inj hEq))
          · have hvS : v ∈ S := hPQ_only_S i₂ (matchJ i₁) v h2P h1Q
            have hv2 : v = (Ptrim i₂).1 :=
              (Ptrim i₂).2.prop.2.2.2 v h2P (Finset.mem_insert_of_mem hvS)
            have hv1 : v = (Qtrim (matchJ i₁)).1 :=
              (Qtrim (matchJ i₁)).2.prop.2.2.2 v h1Q (Finset.mem_insert_of_mem hvS)
            have hEq : ψ ⟨(Ptrim i₂).1, (Ptrim i₂).2.prop.1⟩ =
                ψ ⟨(Ptrim i₁).1, (Ptrim i₁).2.prop.1⟩ := by
              apply Subtype.ext
              rw [← hmatchJ_src i₁, ← hv1]
              dsimp only [ψ]
              rw [dif_pos (hv2 ▸ hvS)]
              exact hv2.symm
            exact hne (hPdst_inj (hψ_inj hEq)).symm
          · exact hQ₀disj (matchJ i₁) (matchJ i₂) (fun h => hne (hmatchJ_inj h))
              ((Qtrim (matchJ i₁)).2.prop.2.1 v h1Q) ((Qtrim (matchJ i₂)).2.prop.2.1 v h2Q)

/-- Trimmed Menger's Theorem: the `k` disjoint `A`-`B` paths have no internal vertices in `A ∪ B`. -/
theorem menger_trimmed {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, IsABSep G A B S → k ≤ S.card) :
    ∃ P : Fin k → ABPath G A B,
      (∀ i j : Fin k, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support) ∧
      (∀ i : Fin k, ∀ u ∈ (P i).walk.support, u ∈ A → u = (P i).src) ∧
      (∀ i : Fin k, ∀ u ∈ (P i).walk.support, u ∈ B → u = (P i).dst) := by
  obtain ⟨P, hPdisj⟩ := menger G A B k hsep
  let P₁ (i : Fin k) := suffixFromLast (P i).walk A ⟨(P i).src, Walk.start_mem_support _, (P i).src_mem⟩
  let P₂ (i : Fin k) := prefixToFirst (P₁ i).2.val B ⟨(P i).dst, Walk.end_mem_support _, (P i).dst_mem⟩
  refine ⟨fun i => {
    src := (P₁ i).1
    dst := (P₂ i).1
    src_mem := (P₁ i).2.prop.1
    dst_mem := (P₂ i).2.prop.1
    walk := (P₂ i).2.val.toPath.val
    isPath := (P₂ i).2.val.toPath.prop
  }, ?_, ?_, ?_⟩
  · intro i j hij v hv₁ hv₂
    have h1 := (P₁ i).2.prop.2.1 v ((P₂ i).2.prop.2.1 v (Walk.support_toPath_subset_support _ hv₁))
    have h2 := (P₁ j).2.prop.2.1 v ((P₂ j).2.prop.2.1 v (Walk.support_toPath_subset_support _ hv₂))
    exact hPdisj i j hij h1 h2
  · intro i u hu huA
    have hu1 := (P₂ i).2.prop.2.1 u (Walk.support_toPath_subset_support _ hu)
    exact (P₁ i).2.prop.2.2.2 u hu1 huA
  · intro i u hu huB
    have hu2 := Walk.support_toPath_subset_support _ hu
    exact (P₂ i).2.prop.2.2.2 u hu2 huB

/-- Convert an `A`-`B` vertex separator `S` into a graph separation `(L, R)` with
`A ⊆ L`, `B ⊆ R`, and `L ∩ R = S`. -/
lemma sep_of_isABSep {V : Type*} [Fintype V] {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsABSep G A B S) :
    ∃ L R : Finset V, IsSep G L R ∧ A ⊆ L ∧ B ⊆ R ∧ L ∩ R = S := by
  let L : Finset V := Finset.univ.filter (fun v =>
    v ∈ S ∨ ∃ a ∈ A, ∃ w : G.Walk a v, WalkAvoids w S)
  let R : Finset V := (Finset.univ \ L) ∪ S
  have hSL : S ⊆ L := fun v hv => by simp [L, hv]
  refine ⟨L, R, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, R, Finset.mem_sdiff]
    by_cases hv : v ∈ L
    · left; exact hv
    · right; left; exact ⟨trivial, hv⟩
  · intro u v huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · left; exact ⟨hu, hv⟩
    · have huS : u ∈ S := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with h | ⟨a, ha, w, hwS⟩
        · exact h
        · exfalso
          apply hv
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
          right
          refine ⟨a, ha, w.append (Walk.cons huv Walk.nil), ?_⟩
          intro z hz
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hz1 | hz2
          · exact hwS z hz1
          · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
            rw [hz2]
            exact fun hvS => hv (hSL hvS)
      right
      exact ⟨Finset.mem_union_right _ huS, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩
    · have hvS : v ∈ S := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with h | ⟨a, ha, w, hwS⟩
        · exact h
        · exfalso
          apply hu
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
          right
          refine ⟨a, ha, w.append (Walk.cons huv.symm Walk.nil), ?_⟩
          intro z hz
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hz1 | hz2
          · exact hwS z hz1
          · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
            rw [hz2]
            exact fun huS => hu (hSL huS)
      right
      exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩), Finset.mem_union_right _ hvS⟩
    · right
      exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩),
             Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩
  · intro a ha
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases haS : a ∈ S
    · left; exact haS
    · right; exact ⟨a, ha, Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
  · intro b hb
    by_cases hbS : b ∈ S
    · exact Finset.mem_union_right _ hbS
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩
      intro hbL
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hbL
      rcases hbL with h | ⟨a, ha, w, hwS⟩
      · exact hbS h
      · obtain ⟨v, hv, hvS⟩ := hS a ha b hb w
        exact hwS v hv hvS
  · ext v
    simp only [Finset.mem_inter, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvL, hnvL | hvS⟩
      · exact False.elim (hnvL hvL)
      · exact hvS
    · intro hvS
      exact ⟨hSL hvS, Or.inr hvS⟩

/-- Menger separation duality: either there exist `k` disjoint trimmed `A`-`B` paths in `G`,
or there exists a separation `(L, R)` of `G` with `A ⊆ L`, `B ⊆ R`, and `(L ∩ R).card < k`,
such that every `(L ∩ R)`-`B` separator in `G` has size at least `(L ∩ R).card`. -/
theorem menger_or_min_sep {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ) :
    (∃ P : Fin k → ABPath G A B,
      (∀ i j : Fin k, i ≠ j → List.Disjoint (P i).walk.support (P j).walk.support) ∧
      (∀ i : Fin k, ∀ u ∈ (P i).walk.support, u ∈ A → u = (P i).src) ∧
      (∀ i : Fin k, ∀ u ∈ (P i).walk.support, u ∈ B → u = (P i).dst)) ∨
    (∃ L R : Finset V, IsSep G L R ∧ A ⊆ L ∧ B ⊆ R ∧ (L ∩ R).card < k ∧
      ∀ T : Finset V, IsABSep G (L ∩ R) B T → (L ∩ R).card ≤ T.card) := by
  by_cases hsep : ∀ S : Finset V, IsABSep G A B S → k ≤ S.card
  · left; exact menger_trimmed G A B k hsep
  · right
    push Not at hsep
    let P_sep : ℕ → Prop := fun m => ∃ S : Finset V, IsABSep G A B S ∧ S.card = m
    have hex : ∃ m, P_sep m := by
      rcases hsep with ⟨S, hS, _⟩
      exact ⟨S.card, S, hS, rfl⟩
    let m₀ := Nat.find hex
    obtain ⟨S₀, hS₀_sep, hS₀_card⟩ := Nat.find_spec hex
    have hm₀_lt : m₀ < k := by
      rcases hsep with ⟨S, hS, hSlt⟩
      exact lt_of_le_of_lt (Nat.find_min' hex ⟨S, hS, rfl⟩) hSlt
    obtain ⟨L, R, hLR_sep, hAL, hBR, hLR_eq⟩ := sep_of_isABSep hS₀_sep
    refine ⟨L, R, hLR_sep, hAL, hBR, ?_, ?_⟩
    · rwa [hLR_eq, hS₀_card]
    · intro T hT
      have hT_AB : IsABSep G A B T := by
        intro a ha b hb w
        have hhit : ∃ v ∈ w.support, v ∈ L ∩ R := by
          rw [hLR_eq]; exact hS₀_sep a ha b hb w
        obtain ⟨z, q, hzLR, hqsup, _, _⟩ := suffixFromLast w (L ∩ R) hhit
        obtain ⟨v, hv, hvT⟩ := hT z hzLR b hb q
        exact ⟨v, hqsup v hv, hvT⟩
      rw [hLR_eq, hS₀_card]
      exact Nat.find_min' hex ⟨T, hT_AB, rfl⟩

end Erdos718
