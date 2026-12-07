# JSP-000585 — Chromatic Number vs. Clique Subdivisions (Erdős Problem #718 · Hajós's Conjecture)

[![Lean 4](https://img.shields.io/badge/Lean-v4.31.0-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.31.0-green)](https://github.com/leanprover-community/mathlib4)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

A **clean-room, zero-sorry, kernel-verified Lean 4 (`v4.31.0`) formalization** of the tight asymptotic resolution of the **Erdős–Fajtlowicz Conjecture on Hajós's Conjecture** (**Erdős Problem #718** / **`JSP-000585`** in [TheJustinSunPrize/awards](https://github.com/TheJustinSunPrize/awards)):

$$\max_{|V(G)| = n} \frac{\chi(G)}{\sigma(G)} = \Theta\!\left(\frac{\sqrt{n}}{\log n}\right),$$

where $\chi(G)$ is the chromatic number of a finite simple graph $G$ and $\sigma(G)$ is the maximum order $p$ such that $G$ contains a subdivision of the complete graph $K_p$ (a topological $K_p$).

## Main Theorem (`Erdos718.erdos_718_main`)

Defined and proved in `Jsp000585/Main.lean` (combining `Jsp000585/FLSMain.lean` and `Jsp000585/LowerBound.lean`):

```lean
theorem erdos_718_main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
        (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ) ≤ C * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n),
        c * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (chromaticNum G : ℝ) / (cliqueSubdivNum G : ℝ))
```

## Self-Contained Proof Architecture

Every classical graph-theoretic and extremal-combinatorial pillar required for the proof is formalized **from scratch** on top of official `mathlib` `v4.31.0` alone (no external Lean packages, no `sorry`, no `admit`, no `native_decide`, no custom axioms):

| Module | Contents | Classical Source |
|---|---|---|
| `Jsp000585/Defs.lean` | `CliqueSubdivision`, `HasCliqueSubdivision`, `cliqueSubdivNum` ($\sigma$), `chromaticNum` ($\chi$), `indepNumNat` ($\alpha$), `edgeDensity`, monotonicity & coloring lemmas | — |
| `Jsp000585/Menger.lean` | Contraction-free edge-deletion proof of **Vertex Menger's Theorem** (`menger`, `menger_trimmed`) and separation duality (`menger_or_min_sep`) | Menger (1927) |
| `Jsp000585/LinkageCore.lean` | `IsLinkedIn`, `IsXLinked`, `IsKLinkedOn`, `IsMassed`, `IsRigidSep`, `klinked_of_common_neighbors`, our `100k` Subgraph Linkage Lemma (`exists_klinked_subgraph_100k`), clique & contraction lifting, and `hasCliqueSubdivision_of_klinked` | Thomas–Wollan (2005) |
| `Jsp000585/Linkage.lean` | Full proof of **Thomas–Wollan's Linkage Theorem** (`thomas_wollan_massed_fin`, `thomas_wollan_2k_conn`), **Mader's Theorem** (`mader_dense_connected`), and the **Bollobás–Thomason Clique Subdivision Theorem** (`bollobas_thomason`, $e(G) \ge 400 t^2 n \implies \sigma(G) \ge t$) | Mader (1972); Komlós–Szemerédi (1996); Bollobás–Thomason (1998); Thomas–Wollan (2005) |
| `Jsp000585/FLSTools.lean` | Turán density (`turan_density`), binomial bound (`choose_le_exp_pow`), Erdős–Szekeres-type independent-set reduction (`es_lemma`), `snlem`, finite double-counting **Dependent Random Choice** (`drc_lemma`), and greedy length-4 path routing (`greedy_subdivision_of_len4`) | Fox–Lee–Sudakov (2013), §3 |
| `Jsp000585/LowerBound.lean` | Measure-theory-free finite probabilistic counting proof of the **Erdős–Fajtlowicz lower bound** (`erdos_718_lower`) | Erdős–Fajtlowicz (1981) |
| `Jsp000585/FLSMain.lean` | Calculus-free analytic inequalities, Dense Lemma (`fls_dense_i`, `fls_dense_ii`), Sparse Induction Lemma (`fls_sparse`), **Theorem 1.2** (`fls_indep_subdiv`), and **Theorem 1.1** (`erdos_718_upper`) | Fox–Lee–Sudakov (2013), §§2, 4 |
| `Jsp000585/Main.lean` | Combined headline theorem `Erdos718.erdos_718_main` | Erdős–Fajtlowicz (1981); Fox–Lee–Sudakov (2013) |
| `Jsp000585/Audit.lean` | `#print axioms` verification for all nine headline theorems | — |

## Verification & Kernel Axiom Audit

```bash
lake build
lake env lean Jsp000585/Audit.lean
```

Every headline theorem (`menger`, `thomas_wollan_2k_conn`, `mader_dense_connected`, `bollobas_thomason`, `drc_lemma`, `fls_indep_subdiv`, `erdos_718_upper`, `erdos_718_lower`, `erdos_718_main`) compiles with **0 errors**, **0 warnings**, and depends strictly on Lean's three standard kernel axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Mathematical Attribution

- **Original Conjecture (1981):** P. Erdős and S. Fajtlowicz, *"On the conjecture of Hajós"*, *Combinatorica* 1 (1981), 141–143 (disproving Hajós's 1961 conjecture for almost all graphs via the $\Omega(\sqrt{n}/\log n)$ lower bound and conjecturing its tightness).
- **Resolution (2013):** J. Fox, C. Lee, and B. Sudakov, *"Chromatic number, clique subdivisions, and the conjectures of Hajós and Erdős–Fajtlowicz"*, *Combinatorica* 33 (2013), 181–197 ([arXiv:1107.1920](https://arxiv.org/abs/1107.1920)).
- **Supporting Graph Linkage & Subdivision Theorems:**
  - K. Menger (1927), *Zur allgemeinen Kurventheorie*, Fund. Math. 10, 96–115.
  - W. Mader (1972), *Existenz $n$-fach zusammenhängender Teilgraphen in Graphen genügend großer Kantendichte*, Abh. Math. Sem. Univ. Hamburg 37, 86–97.
  - J. Komlós and E. Szemerédi (1996), *Topological cliques in graphs II*, Combin. Probab. Comput. 5, 79–90.
  - B. Bollobás and A. Thomason (1998), *Proof of a conjecture of Mader, Erdős and Hajnal on topological complete subgraphs*, European J. Combin. 19, 883–887.
  - R. Thomas and P. Wollan (2005), *An improved linear edge bound for graph linkages*, European J. Combin. 26, 309–324.
- **Historical Context:** G. A. Dirac (1952), P. A. Catlin (1974), Erdős Problem #718 ([erdosproblems.com/718](https://www.erdosproblems.com/718)).

## Author & AI Assistance Disclosure

- **Author:** Lluis Eriksson (`@lluiseriksson`), Independent Researcher, Östersund, Sweden (`editor@airr.science`).
- **AI Assistance:** Formalized with assistance from Google Antigravity (clean-room Lean 4 proof engineering and remote Linux kernel verification). All mathematical claims are machine-checked by the Lean `v4.31.0` kernel.
- **License:** Code under MIT (`LICENSE`); documentation under CC-BY-4.0.
